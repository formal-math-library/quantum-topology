/-
The trace of an associative algebra in a symmetric monoidal infinity-category.
-/
import Canon.AlgebraicTopology.Quasicategory.Algebra.Circle
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.CommutativeModules
import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.RegularBimodule
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.InfinityCat.KanExtension.Cone

/-!
# The trace of an associative algebra

The trace, or Hochschild homology, of an associative algebra `T` in a symmetric monoidal
infinity-category is `T ⊗_{T ⊗ T^op} T`, the tensor product of `T` with itself as a bimodule.  It is
the colimit of a two-sided bar construction, the simplicial object with the families
`(T, T ⊗ T^op, …, T ⊗ T^op, T)`.

Joining the ends of the double `[2 n + 1]` of `[n]` gives a circle with `2 n + 2` cells: the closing
cell `m`, the cells `x₁, …, xₙ` of `[n]`, the middle cell `m'` and the mirror images `yₙ, …, y₁`.
The values of `T` at these circles are families of `2 n + 2` copies of `T`, and maps of intervals
multiply neighbours on the circle.  Putting mirrored cells together gives the families of the bar
construction.  In the pairs `xᵢ ⊗ yᵢ` the multiplication runs forwards in the first factor and
backwards in the second one, the first face is `y₁ m x₁` and the last one `xₙ m' yₙ`: the algebra
`T ⊗ T^op` acts on one copy of `T` from the right and on the other one from the left.

## Main definitions

* `InfinityCat.DeltaN.doubleCircle`, `InfinityCat.DeltaN.circleFolding`: the circles and the
  folding that puts mirrored cells together.
* `InfinityCat.underlyingAssociative q H`: a commutative algebra as an associative one.
* `InfinityCat.IsHochschildTrace q T c`: the cone `c` exhibits its apex as the trace of `T`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory HigherCat SimplexCategory.Circle

namespace InfinityCat

namespace DeltaN

variable {a b : SimplexCategory}

/-- The values of the map of two-sided bar constructions. -/
theorem barMap_val (f : a ⟶ b) (i : Fin (a.len + 2 + 1)) :
    ((barMap f).toOrderHom i : ℕ) =
      if (i : ℕ) = 0 then 0 else if (i : ℕ) ≤ a.len + 1 then valFn f (i - 1) + 1
        else b.len + 2 := by
  change (barFun f.toOrderHom i : ℕ) = _
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [if_neg (by simp)]
    induction i using Fin.lastCases with
    | last =>
      rw [if_neg (by simp)]
      exact congrArg Fin.val (barFun_last _)
    | cast i =>
      rw [if_pos (by simpa using i.is_le), barFun_mid]
      exact congrArg (· + 1) (valFn_eq f i).symm

/-- The circle made from the double of `[n]` has `2 n + 2` cells.  The cell `c` goes to the smaller
one of `c` and `2 n + 2 - c`, a cell of `[n + 2]`. -/
def foldCell (n c : ℕ) : Fin (n + 2) :=
  ⟨min c (2 * n + 2 - c), by omega⟩

/-- A cell that covers another on the circles covers it after folding. -/
theorem covers_foldCell (f : a ⟶ b) (c : Fin (2 * b.len + 1 + 1)) :
    (barMap f).toOrderHom (foldCell a.len (cutIndex (doubleMap f).toOrderHom c)).castSucc ≤
        (foldCell b.len c).castSucc ∧
      (foldCell b.len c).succ ≤
        (barMap f).toOrderHom (foldCell a.len (cutIndex (doubleMap f).toOrderHom c)).succ := by
  have hle := valFn_le f
  have hx : ∀ x, x < 2 * a.len + 1 + 1 →
      ((if x ≤ a.len then valFn f x else 2 * b.len + 1 - valFn f (2 * a.len + 1 - x)) < c ↔
        x < (Finset.univ.filter fun i => (doubleMap f).toOrderHom i < c).card) :=
    fun x h => (iff_of_eq (congrArg (· < (c : ℕ)) (doubleMap_val f ⟨x, h⟩).symm)).trans
      (lt_iff_val_lt_card (doubleMap f).toOrderHom c ⟨x, h⟩)
  suffices h : ∀ d : ℕ, d = cutIndex (doubleMap f).toOrderHom c →
      ((barMap f).toOrderHom (foldCell a.len d).castSucc : ℕ) ≤ min (c : ℕ) (2 * b.len + 2 - c) ∧
      min (c : ℕ) (2 * b.len + 2 - c) + 1 ≤
        ((barMap f).toOrderHom (foldCell a.len d).succ : ℕ) from h _ rfl
  intro d hd
  rw [barMap_val, barMap_val, Fin.val_castSucc, Fin.val_succ]
  change (if min d (2 * a.len + 2 - d) = 0 then 0 else if min d (2 * a.len + 2 - d) ≤ _ then
      valFn f (min d (2 * a.len + 2 - d) - 1) + 1 else _) ≤ _ ∧
    _ ≤ if min d (2 * a.len + 2 - d) + 1 = 0 then 0 else
      if min d (2 * a.len + 2 - d) + 1 ≤ _ then valFn f (min d (2 * a.len + 2 - d)) + 1 else _
  have hc := c.2
  have hlen : (⦋2 * a.len + 1⦌ : SimplexCategory).len = 2 * a.len + 1 := rfl
  rcases val_cutIndex (doubleMap f).toOrderHom c with ⟨ht, hdt⟩ | ⟨ht, hdt⟩
  · rw [← hdt, ← hd] at hx ht
    have h₁ := hx (d - 1) (by omega)
    have h₂ := hx d (by omega)
    rcases (by omega : d = 0 ∨ (1 ≤ d ∧ d ≤ a.len) ∨ d = a.len + 1 ∨ a.len + 2 ≤ d) with
      h | h | h | h
    · subst h
      have := hle 0
      rw [if_pos (by omega)] at h₂
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega),
        show min 0 (2 * a.len + 2 - 0) = 0 by omega]
      omega
    · have := hle d
      have := hle (d - 1)
      rw [if_pos (by omega)] at h₁ h₂
      rw [show min d (2 * a.len + 2 - d) = d by omega, if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_pos (by omega)]
      omega
    · subst h
      have := hle a.len
      rw [if_pos (by omega), Nat.add_sub_cancel] at h₁
      rw [if_neg (by omega), show 2 * a.len + 1 - (a.len + 1) = a.len by omega] at h₂
      rw [show min (a.len + 1) (2 * a.len + 2 - (a.len + 1)) = a.len + 1 by omega,
        if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        Nat.add_sub_cancel]
      omega
    · have := hle (2 * a.len + 2 - d)
      have := hle (2 * a.len + 1 - d)
      rw [if_neg (by omega), show 2 * a.len + 1 - (d - 1) = 2 * a.len + 2 - d by omega] at h₁
      rw [if_neg (by omega)] at h₂
      rw [show min d (2 * a.len + 2 - d) = 2 * a.len + 2 - d by omega,
        if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
        show 2 * a.len + 2 - d - 1 = 2 * a.len + 1 - d by omega]
      omega
  · have := hle 0
    have h₁ := hx (2 * a.len + 1) (by omega)
    rw [if_neg (by omega), Nat.sub_self] at h₁
    rw [hd, hdt, if_pos (by omega), if_neg (by omega), if_pos (by omega),
      show min 0 (2 * a.len + 2 - 0) = 0 by omega]
    omega

/-- The cells of the circles made from the doubles of intervals. -/
def doubleCircle : (DeltaN.{u} 1)ᵒᵖ ⥤ Assoc :=
  double.op ⋙ AssociativeCut.toSimplexOp ⋙ SimplexCategory.circleFunctor

/-- The natural map of pointed sets from the cells of the circle to those of `[n + 2]` that puts
mirrored cells together. -/
def circleFolding : doubleCircle.{u} ⋙ AssociativeCut.forgetOrders ⟶
    (bar.{u} ⋙ (cellular two).ι ⋙ Over.forget _).op ⋙ cut 1 where
  app X := fun c => some (cellEquiv (fun _ => ⦋(X.unop.shape 0).len + 2⦌) fun _ =>
    foldCell (X.unop.shape 0).len c)
  naturality X Y f := funext fun c =>
    ((cut_map_eq_some_iff ((bar ⋙ (cellular two).ι ⋙ Over.forget _).map f.unop)
      (fun _ => foldCell (X.unop.shape 0).len c) (fun _ => foldCell (Y.unop.shape 0).len
        (cutIndex (doubleMap (f.unop 0)).toOrderHom c))).2 fun _ => covers_foldCell _ c).symm

end DeltaN

end InfinityCat

namespace InfinityCat

variable {V : SSet.{u}}

/-- The *associative algebra underlying a commutative algebra* `H` in a symmetric monoidal
infinity-category `q`: its composite with the map from the associative to the commutative ∞-operad,
which forgets the order of the factors.

See more: lurie-ha p.592
Convention: an associative algebra is a map from the associative ∞-operad; `q` may be any map to `N(Fin_*)`. -/
noncomputable def underlyingAssociative (q : V ⟶ NFin.{u}) (H : (commutativeAlgebras q) _⦋0⦌) :
    assNerve.{u} ⟶ V :=
  AssociativeCut.forgetMap ≫ algebraSection q H

/-- The nerve of the functor of circles. -/
def doubleCircleMap : NDelta.{u} 1 ⟶ assNerve.{u} where
  app _ := ↾fun x => ULift.up (x ⋙ DeltaN.doubleCircle)

/-- A cone `c` *exhibits its apex as the trace*, or Hochschild homology, of the associative algebra
`T` in the symmetric monoidal infinity-category `q`: the apex is `T ⊗_{T ⊗ T^op} T`, the tensor
product of `T` with itself as a bimodule.  The cone is a colimit cone on the two-sided bar
construction, the simplicial object with the families `(T, T ⊗ T^op, …, T ⊗ T^op, T)`, and its legs
tensor the members of these families.

See more: ben-zvi-francis-nadler-integral-transforms p.5 ; ben-zvi-francis-nadler-integral-transforms p.13 ; ben-zvi-francis-nadler-integral-transforms p.36
Convention: as on p. 13, q is any symmetric monoidal infinity-category: the trace uses no internal homs, so q need not be closed; an associative algebra is a map from the associative ∞-operad; the trace is given by its colimit cone, so it is fixed up to equivalence. -/
structure IsHochschildTrace (q : V ⟶ NFin.{u}) (T : assNerve.{u} ⟶ V)
    (c : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ V) : Prop where
  /-- The infinity-category is symmetric monoidal. -/
  isSymmetricMonoidal : IsSymmetricMonoidal q
  /-- The map from the associative ∞-operad is an algebra. -/
  isOperadMap : IsOperadMap AssociativeCut.forgetMap q T
  /-- The diagram of the cone is the two-sided bar construction: coCartesian edges over the folding
  carry the values of the algebra at the circles to it. -/
  exists_folding : ∃ k : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V,
    k ≫ q = nerveHomotopy DeltaN.circleFolding ∧ ι₀ ≫ k = doubleCircleMap ≫ T ∧
      ι₁ ≫ k = nerveMap (Join.inclLeft _ _) ≫ c ∧
      ∀ x : (NDelta.{u} 1) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k))
  /-- The apex is one object, and the legs forget no member of a family. -/
  exists_legs : ∃ γ : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{u}, c ≫ q = nerveMap γ ∧
    (γ.obj (.right 0)).card = 1 ∧ ∀ x i, γ.map (Join.edge x 0) i ≠ none
  /-- The cone is a colimit cone. -/
  isColimitOver : NerveCone.IsColimitOver q c

end InfinityCat
