/-
Tests of the bimodule of an algebra over itself.
-/
import Canon.InfinityCat.RegularBimodule
import Canon.InfinityCat.LeftModuleObject.Sanity
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Existence
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Invariance
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Uniqueness
import Canon.Models.FoundationalLemmas.RegularBimodule.OneSided
import Canon.Models.FoundationalLemmas.RegularBimoduleMonoid
import Canon.Models.FoundationalLemmas.RegularBimoduleOpposite
import Canon.Models.FoundationalLemmas.RegularBimoduleUnderlying

/-!
# Tests of the bimodule of an algebra over itself

The pairing puts the first cell of the double of `[1]` with the last one and marks the middle
one.  In the types with the disjoint union every type `W` is an algebra in one way; its bimodule
over itself is `W` with an action of `W ⊕ W`, so it differs from the left module `W` over `W`.
In the sets with the cartesian product every monoid, commutative or not, is an algebra; in its
bimodule the pair `(a, b)` acts by `x ↦ a * x * b`, the algebra is that of `M × Mᵐᵒᵖ`, and the
one-sided module over the same pairs is not the bimodule.  In general the bimodule exists and
is unique up to equivalence.
-/

namespace InfinityCat.RegularBimoduleSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open LeftModuleObjectSanity (types isDeltaMonoidal_types)

attribute [local instance] isDeltaMonoidal_types

/-! ### Abbreviations -/

section Abbreviations

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The algebras in `q`. -/
abbrev Algebras :=
  {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
    IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}

/-- The left modules in `q`. -/
abbrev Modules [hq : IsSymmetricMonoidal q] :=
  {M : NDelta.{u} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u}) //
    haveI := isDeltaMonoidal_of_isPullback_cut
      (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) hq
    IsLeftModuleObject (pullback.snd q (NDelta.cut.{u} 1)) (M ≫ selfTensored.toOperad _) M}

/-- The values of an algebra in `V`. -/
noncomputable abbrev algValues (A : Algebras q) : NDelta.{u} 1 ⟶ V :=
  A.1 ≫ pullback.fst q (NDelta.cut.{u} 1)

/-- The values of a left module in `V`. -/
noncomputable abbrev modValues [IsSymmetricMonoidal q] (M : Modules q) : NDelta.{u} 1 ⟶ V :=
  M.1 ≫ selfTensored.source _ ≫ pullback.fst q (NDelta.cut.{u} 1)

/-- A transformation of functors from the intervals to `V`. -/
abbrev Transformations (V : SSet.{u}) := nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V

/-- The edge of a transformation at a point. -/
noncomputable abbrev edgeAt (k : Transformations V) (x : (NDelta.{u} 1) _⦋0⦌) : V _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k)

/-- The interval `[n]`. -/
abbrev interval (n : ℕ) : (DeltaN.{u} 1)ᵒᵖ :=
  op (DeltaN.of fun _ => ⦋n⦌)

/-- The cells of the double of an interval. -/
abbrev DoubleCell (x : (DeltaN.{u} 1)ᵒᵖ) :=
  Fin ((DeltaN.double.op ⋙ DeltaN.cut.{u} 1).obj x).card

/-- The cells of an interval with the marked one added. -/
abbrev MarkedCell (x : (DeltaN.{u} 1)ᵒᵖ) :=
  Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{u} 1).obj x).card

end Abbreviations

/-! ### The doubling and the pairing -/

/-- The double of `[n]` has `2 n + 1` intervals. -/
theorem double_obj (n : ℕ) :
    (((DeltaN.double.{u}).obj (DeltaN.of fun _ => ⦋n⦌)).shape 0).len = 2 * n + 1 :=
  rfl

/-- The double of the inner vertex inclusion `[1] → [2]` that skips `1` skips `1` and its mirror
image `4`. -/
theorem doubleMap_δ_one :
    ∀ i : Fin 4, ((DeltaN.doubleMap (SimplexCategory.δ (1 : Fin 3))).toOrderHom i : ℕ) =
      ![0, 2, 3, 5] i := by
  decide

/-- The double of the inclusion of `[0]` at the first vertex of `[1]` is the active map
`[1] → [3]`, the product of three factors. -/
theorem doubleMap_δ_one_zero :
    ∀ i : Fin 2, ((DeltaN.doubleMap (SimplexCategory.δ (1 : Fin 2))).toOrderHom i : ℕ) =
      ![0, 3] i := by
  decide

/-- In the double of `[2]` the first cell is paired with the last, the second with the last but
one, and the middle one is marked. -/
theorem pairCell_two : ∀ i : Fin 5, (DeltaN.pairCell 2 i : ℕ) = ![0, 1, 2, 1, 0] i := by
  decide

/-- Every entry other than the marked one receives two distinct cells: two factors. -/
theorem pairing_two_factors :
    ∀ (x : (DeltaN.{1} 1)ᵒᵖ) (j : Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj x).card),
      (j : ℕ) < (x.unop.shape 0).len →
        ∃ i i', i ≠ i' ∧ DeltaN.pairing.{1}.app x i = some j ∧
          DeltaN.pairing.{1}.app x i' = some j := by
  intro x j hj
  have hlt : (x.unop.shape 0).len < 2 * (x.unop.shape 0).len + 1 := by omega
  let c : ℕ → DeltaN.Cell (DeltaN.double.obj x.unop).shape := fun v k =>
    ⟨min v (2 * (x.unop.shape k).len), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have key : ∀ v, v ≤ 2 * (x.unop.shape 0).len →
      min v (2 * (x.unop.shape 0).len - v) = (j : ℕ) →
      DeltaN.pairing.{1}.app x (DeltaN.cellEquiv _ (c v)) = some j := fun v hv hm => by
    refine congrArg some (Fin.ext ?_)
    refine (DeltaN.cellEquiv_one _ _).trans ?_
    change (DeltaN.pairCell _ (((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ (c v))) 0) : ℕ) = _
    erw [Equiv.symm_apply_apply]
    change min (min v _) (2 * (x.unop.shape 0).len - min v _) = _
    rw [min_eq_left hv]
    exact hm
  refine ⟨DeltaN.cellEquiv _ (c j), DeltaN.cellEquiv _ (c (2 * (x.unop.shape 0).len - j)),
    fun h => ?_, key _ (by omega) (by omega), key _ (by omega) (by omega)⟩
  have e := congrArg Fin.val (congrFun ((DeltaN.cellEquiv _).injective h) 0)
  change min (j : ℕ) (2 * (x.unop.shape 0).len) =
    min (2 * (x.unop.shape 0).len - (j : ℕ)) (2 * (x.unop.shape 0).len) at e
  omega

/-- The doubling that repeats a map forwards in the second half, which would give `A ⊗ A` in
place of `A ⊗ A^op`. -/
def forwardMap {a b : SimplexCategory} (f : a ⟶ b) :
    (⦋2 * a.len + 1⦌ : SimplexCategory) ⟶ ⦋2 * b.len + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i : Fin (2 * a.len + 1 + 1) =>
        if (i : ℕ) ≤ a.len then ⟨DeltaN.valFn f i, by have := DeltaN.valFn_le f i; omega⟩
        else ⟨b.len + 1 + DeltaN.valFn f (i - (a.len + 1)),
          by have := DeltaN.valFn_le f (i - (a.len + 1)); omega⟩
      monotone' := fun i j hij => by
        have hij' : (i : ℕ) ≤ j := hij
        have hm : ∀ p q, p ≤ q → DeltaN.valFn f p ≤ DeltaN.valFn f q := fun p q h =>
          f.toOrderHom.monotone (show min p _ ≤ min q _ from min_le_min_right _ h)
        dsimp only
        split_ifs with hi hj hj <;> rw [Fin.mk_le_mk]
        · exact hm _ _ hij'
        · have := DeltaN.valFn_le f i
          omega
        · omega
        · have := hm _ _ (show (i : ℕ) - (a.len + 1) ≤ j - (a.len + 1) by omega)
          omega }

/-- The values of the doubling that repeats a map forwards. -/
theorem forwardMap_val {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (2 * a.len + 1 + 1)) :
    ((forwardMap f).toOrderHom i : ℕ) = if (i : ℕ) ≤ a.len then DeltaN.valFn f i
      else b.len + 1 + DeltaN.valFn f (i - (a.len + 1)) := by
  change ((if (i : ℕ) ≤ a.len then (⟨DeltaN.valFn f i, _⟩ : Fin (2 * b.len + 1 + 1))
    else ⟨b.len + 1 + DeltaN.valFn f (i - (a.len + 1)), _⟩ : Fin _) : ℕ) = _
  split_ifs <;> rfl

/-- The doubling that repeats the intervals forwards, as a functor. -/
def forwardDouble : DeltaN.{1} 1 ⥤ DeltaN.{1} 1 where
  obj X := DeltaN.of fun k => ⦋2 * (X.shape k).len + 1⦌
  map f := fun k => forwardMap (f k)
  map_id X := funext fun k => by
    ext i : 3
    refine Fin.ext ?_
    have hi : (i : ℕ) < 2 * (X.shape k).len + 1 + 1 := i.2
    refine (forwardMap_val _ i).trans ?_
    change (if (i : ℕ) ≤ (X.shape k).len then min (i : ℕ) (X.shape k).len
      else (X.shape k).len + 1 + min ((i : ℕ) - ((X.shape k).len + 1)) (X.shape k).len) = i
    split_ifs <;> omega
  map_comp {X Y Z} f g := funext fun k => by
    ext i : 3
    refine Fin.ext ?_
    have hc : ∀ j, DeltaN.valFn (f k ≫ g k) j = DeltaN.valFn (g k) (DeltaN.valFn (f k) j) :=
      fun j => (DeltaN.valFn_eq (g k) _).symm
    change ((forwardMap (f k ≫ g k)).toOrderHom i : ℕ) =
      ((forwardMap (g k)).toOrderHom ((forwardMap (f k)).toOrderHom i) : ℕ)
    rw [forwardMap_val, forwardMap_val (g k), forwardMap_val (f k), hc, hc]
    by_cases h : (i : ℕ) ≤ (X.shape k).len
    · rw [if_pos h, if_pos h, if_pos (DeltaN.valFn_le _ _)]
    · rw [if_neg h, if_neg h, if_neg (by omega), Nat.add_sub_cancel_left]

/-- The inclusion of `[0]` at the first or at the last vertex of `[1]`, in `Δᵒᵖ`. -/
def endArrow (e : Fin 2) : (op (DeltaN.of fun _ => ⦋1⦌) : (DeltaN.{1} 1)ᵒᵖ) ⟶
    op (DeltaN.of fun _ => ⦋0⦌) :=
  Quiver.Hom.op fun _ => SimplexCategory.δ e

/-- The map of cells along an inclusion in the forward doubling. -/
noncomputable abbrev forwardCut (e : Fin 2) :=
  (DeltaN.cut.{1} 1).map (forwardDouble.map (endArrow e).unop).op

/-- Where the two inclusions send the right hand cell of the forward doubling, and the cells of
`[2]` with the marked last one. -/
theorem forward_cells :
    forwardCut 1
        (DeltaN.cellEquiv (forwardDouble.obj (DeltaN.of fun _ => ⦋1⦌)).shape fun _ => (2 : Fin 3)) =
        none ∧
      forwardCut 0
          (DeltaN.cellEquiv (forwardDouble.obj (DeltaN.of fun _ => ⦋1⦌)).shape fun _ =>
              (2 : Fin 3)) =
        some (DeltaN.cellEquiv (forwardDouble.obj (DeltaN.of fun _ => ⦋0⦌)).shape
          fun _ => (0 : Fin 1)) ∧
      ∀ i, (DeltaN.cut.{1} 1).map (DeltaN.addMarked.map (endArrow 1).unop).op i ≠ none := by
  refine ⟨?_, ?_, ?_⟩
  · refine (DeltaN.cut_map_eq_none_iff (forwardDouble.map (endArrow 1).unop) _).2 fun d h => ?_
    have h' := (h 0).2
    revert h'
    revert d
    decide +kernel
  · refine (DeltaN.cut_map_eq_some_iff (forwardDouble.map (endArrow 0).unop) _ _).2 fun k => ?_
    revert k
    decide +kernel
  · intro i hi
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective i
    refine (DeltaN.cut_map_eq_none_iff (DeltaN.addMarked.map (endArrow 1).unop) c).1 hi
      (fun _ => (0 : Fin 1)) fun k => ?_
    revert c k
    decide +kernel

/-- **The mirror is forced**: out of the doubling that repeats the intervals forwards every
natural pairing forgets the middle cell, which would be the underlying object of the module. So
there is no left module `A` over `A ⊗ A` of this kind. -/
theorem forward_double_no_pairing
    (τ : forwardDouble.op ⋙ DeltaN.cut.{1} 1 ⟶ DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1) :
    τ.app (op (DeltaN.of fun _ => ⦋0⦌)) (DeltaN.cellEquiv _ fun _ => (0 : Fin 1)) = none := by
  obtain ⟨h₁, h₀, hne⟩ := forward_cells
  let c : Fin ((forwardDouble.op ⋙ DeltaN.cut.{1} 1).obj (op (DeltaN.of fun _ => ⦋1⦌))).card :=
    DeltaN.cellEquiv (forwardDouble.obj (DeltaN.of fun _ => ⦋1⦌)).shape fun _ => (2 : Fin 3)
  have n₁ : Option.bind (forwardCut 1 c)
      (τ.app (op (DeltaN.of fun _ => ⦋0⦌))) = Option.bind (τ.app (op (DeltaN.of fun _ => ⦋1⦌)) c)
        ((DeltaN.cut.{1} 1).map (DeltaN.addMarked.map (endArrow 1).unop).op) :=
    congrFun (τ.naturality (endArrow 1)) c
  have n₀ : Option.bind (forwardCut 0 c)
      (τ.app (op (DeltaN.of fun _ => ⦋0⦌))) = Option.bind (τ.app (op (DeltaN.of fun _ => ⦋1⦌)) c)
        ((DeltaN.cut.{1} 1).map (DeltaN.addMarked.map (endArrow 0).unop).op) :=
    congrFun (τ.naturality (endArrow 0)) c
  rw [h₁] at n₁
  rw [h₀] at n₀
  cases hτ : τ.app (op (DeltaN.of fun _ => ⦋1⦌)) c with
  | none =>
    rw [hτ] at n₀
    exact n₀
  | some i =>
    rw [hτ] at n₁
    exact absurd n₁.symm (hne i)

/-- The second half of a double is the mirror image of the map: read from right to left it is
the map itself, so the algebra runs backwards there. -/
theorem doubleMap_mirror {a b : SimplexCategory} (f : a ⟶ b) (j : Fin (a.len + 1))
    (i : Fin (2 * a.len + 1 + 1)) (hi : (i : ℕ) + j = 2 * a.len + 1) :
    ((DeltaN.doubleMap f).toOrderHom i : ℕ) + (f.toOrderHom j : ℕ) = 2 * b.len + 1 := by
  have hj := j.is_le
  have h := (f.toOrderHom j).is_le
  rw [DeltaN.doubleMap_val_of_lt f (show a.len < (i : ℕ) by omega)]
  have e : (⟨2 * a.len + 1 - i, by omega⟩ : Fin (a.len + 1)) = j :=
    Fin.ext (show 2 * a.len + 1 - (i : ℕ) = j by omega)
  rw [e]
  omega

/-- In every symmetric monoidal infinity-category the value of an algebra at the doubles has a
pairing by coCartesian edges. -/
theorem exists_pairing {V : SSet.{u}} (q : V ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q]
    (A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1))
    (hA : IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A) :
    ∃ k : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V, k ≫ q = nerveHomotopy DeltaN.pairing ∧
      ι₀ ≫ k = nerveMap DeltaN.double.op ≫ A ≫ pullback.fst q (NDelta.cut.{u} 1) ∧
      ∀ x : (NDelta.{u} 1) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k)) := by
  refine hq.isCoCartesianFibration.exists_coCartesian_homotopy
    (nerveMap DeltaN.double.op ≫ A ≫ pullback.fst q (NDelta.cut.{u} 1))
    (nerveHomotopy DeltaN.pairing) ?_
  refine (ι₀_nerveHomotopy _).trans ?_
  have h : (A ≫ pullback.fst q (NDelta.cut.{u} 1)) ≫ q = NDelta.cut.{u} 1 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hA.1, Category.id_comp]
  exact ((congrArg (nerveMap DeltaN.double.{u}.op ≫ ·) h).symm.trans
    (Category.assoc _ _ _).symm)

/-! ### The bimodule of a type over itself -/

section Types

/-- The cells of the doubled intervals. -/
noncomputable abbrev doubleCells : (DeltaN.{1} 1)ᵒᵖ ⥤ FinPtd.{1} :=
  DeltaN.double.op ⋙ DeltaN.cut 1

variable (W : Type)

/-- A type as an algebra. -/
noncomputable def typeAlg :
    {A : NDelta.{1} 1 ⟶ pullback TypeFam.proj (NDelta.cut.{1} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd TypeFam.proj (NDelta.cut.{1} 1)) A} :=
  ⟨TypeFam.constMap (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) W (𝟭 _),
    TypeFam.isDeltaAlg_constMap (TypeFam.isPullback_deltaProj 1) W (𝟭 _)⟩

/-- **Every type is a bimodule over itself.** -/
theorem exists_regularBimodule : ∃ M, IsRegularBimodule TypeFam.proj (typeAlg W) M :=
  FoundationalLemmas.RegularBimodule.exists_regularBimodule TypeFam.proj (typeAlg W)

/-- At `[1]` the pairing of a bimodule of a type over itself is a morphism of families over the
pairing with bijective partial map. -/
theorem exists_pairingHom {M : Modules TypeFam.proj}
    (h : IsRegularBimodule TypeFam.proj (typeAlg W) M) {X : TypeFam}
    (hX : (TypeFam.deltaFst 1).app _ ((selfTensored.source types).app _
      (M.1.app _ (NDelta.pt fun _ => ⦋1⦌))) = nerveEquiv.symm X) :
    ∃ f : (TypeFam.constFam doubleCells W).obj (interval 1) ⟶ X,
      (∀ y : X.total, ∃! x, f.1.2 x = some y) ∧
        ∀ c, (f.1.1 c).map Fin.val =
          (DeltaN.pairing.{1}.app (interval 1) c).map Fin.val := by
  obtain ⟨k, hkq, hk₀, hk₁, hk⟩ := h
  let z : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋1⦌)
  let e : (nerve TypeFam) _⦋1⦌ :=
    SSet.yonedaEquiv (lift (SSet.const (NDelta.pt fun _ => ⦋1⦌)) (𝟙 Δ[1]) ≫ k)
  have hcc : IsCoCartesianEdge TypeFam.proj e := hk _
  have hp : TypeFam.proj.app _ e = ComposableArrows.mk₁ (DeltaN.pairing.{1}.app z) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hkq))).trans ?_
    exact component_nerveHomotopy _ z
  have h₀ : (nerve TypeFam).δ 1 e =
      nerveEquiv.symm ((TypeFam.constFam doubleCells W).obj z) := by
    refine (δ_one_component k (NDelta.pt fun _ => ⦋1⦌)).trans ?_
    rw [hk₀]
    have hfst : (typeAlg W).1 ≫ pullback.fst TypeFam.proj (NDelta.cut.{1} 1) =
        nerveMap (𝟭 _ ⋙ TypeFam.constFam (DeltaN.cut.{1} 1) W) :=
      TypeFam.constMap_fst (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) W (𝟭 _)
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋1⦌))
      (congrArg (nerveMap DeltaN.double.{1}.op ≫ ·) hfst)).trans
      ((congrArg ((nerveMap (𝟭 _ ⋙ TypeFam.constFam (DeltaN.cut.{1} 1) W)).app (op ⦋0⦌))
        (nerveMap_app_mk₀ DeltaN.double.{1}.op z)).trans (nerveMap_app_mk₀ _ _))
  have h₁ : (nerve TypeFam).δ 0 e = nerveEquiv.symm X := by
    refine (δ_zero_component k (NDelta.pt fun _ => ⦋1⦌)).trans ?_
    rw [hk₁]
    exact hX
  obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective e
  rw [hf] at hcc hp h₀ h₁
  have ha : a = (TypeFam.constFam doubleCells W).obj z :=
    congrArg (fun s : ComposableArrows TypeFam 0 => s.obj 0) h₀
  have hb : b = X := congrArg (fun s : ComposableArrows TypeFam 0 => s.obj 0) h₁
  subst ha hb
  have hp' : (ComposableArrows.mk₁ (TypeFam.index.map f) : ComposableArrows FinPtd.{1} 1) =
      ComposableArrows.mk₁ (DeltaN.pairing.{1}.app z) :=
    (nerveMap_app_mk₁ TypeFam.index f).symm.trans hp
  obtain ⟨m, mem⟩ := b
  obtain rfl : m = ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj z).card :=
    congrArg (fun s : ComposableArrows FinPtd.{1} 1 => (s.obj 1).card) hp'
  have hi : f.1.1 = DeltaN.pairing.{1}.app z := by
    have h := Functor.congr_hom hp' (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    have h' : TypeFam.index.map f = 𝟙 _ ≫ DeltaN.pairing.{1}.app z ≫ 𝟙 _ := h
    exact h'.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨f, (TypeFam.isCoCartesianEdge_mk₁_iff f).1 hcc, fun c => by rw [hi]⟩

/-- The bimodule of the empty type has no elements. -/
theorem isEmpty_of_isRegularBimodule {M : Modules TypeFam.proj}
    (h : IsRegularBimodule TypeFam.proj (typeAlg PEmpty) M) {X : TypeFam}
    (hX : (TypeFam.deltaFst 1).app _ ((selfTensored.source types).app _
      (M.1.app _ (NDelta.pt fun _ => ⦋1⦌))) = nerveEquiv.symm X) : IsEmpty X.total := by
  obtain ⟨f, hf, -⟩ := exists_pairingHom PEmpty h hX
  exact ⟨fun a => (hf a).exists.choose.2.elim⟩

/-- In a bimodule of an algebra over itself, two copies of the algebra in mirrored places give
two elements of the pair. -/
theorem exists_ne_of_isRegularBimodule [hW : Nonempty W] {M : Modules TypeFam.proj}
    (h : IsRegularBimodule TypeFam.proj (typeAlg W) M) {X : TypeFam}
    (hX : (TypeFam.deltaFst 1).app _ ((selfTensored.source types).app _
      (M.1.app _ (NDelta.pt fun _ => ⦋1⦌))) = nerveEquiv.symm X) :
    ∃ a b : X.total, a ≠ b ∧ (a.1 : ℕ) = 0 ∧ (b.1 : ℕ) = 0 := by
  obtain ⟨w⟩ := hW
  let z : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋1⦌)
  obtain ⟨f, hf, hi⟩ := exists_pairingHom W h hX
  have key : ∀ c : Fin (doubleCells.obj z).card,
      ∃ a : X.total, f.1.2 ⟨c, w⟩ = some a ∧
        (DeltaN.pairing.{1}.app z c).map Fin.val = some (a.1 : ℕ) := fun c => by
    have h2 := congrArg (Option.map Fin.val) (f.2 ⟨c, w⟩)
    rw [hi] at h2
    cases hv : f.1.2 ⟨c, w⟩ with
    | none => rw [hv] at h2; cases h2
    | some a =>
      rw [hv] at h2
      exact ⟨a, rfl, h2.symm⟩
  let c₀ : DeltaN.Cell (DeltaN.double.{1}.obj z.unop).shape := fun _ => (0 : Fin 3)
  let c₂ : DeltaN.Cell (DeltaN.double.{1}.obj z.unop).shape := fun _ => (2 : Fin 3)
  obtain ⟨a₀, ha₀, hp₀⟩ := key (DeltaN.cellEquiv _ c₀)
  obtain ⟨a₂, ha₂, hp₂⟩ := key (DeltaN.cellEquiv _ c₂)
  have hzero : ∀ (c : DeltaN.Cell (DeltaN.double.{1}.obj z.unop).shape) (a : X.total),
      min (c 0 : ℕ) (2 - c 0) = 0 →
      (DeltaN.pairing.{1}.app z (DeltaN.cellEquiv _ c)).map Fin.val =
          some (a.1 : ℕ) → (a.1 : ℕ) = 0 := by
    intro c a hc hpc
    have e1 := (Option.some.inj hpc).symm
    refine e1.trans ?_
    refine (DeltaN.cellEquiv_one _ _).trans ?_
    change (DeltaN.pairCell _ (((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ c)) 0) : ℕ) = 0
    rw [Equiv.symm_apply_apply]
    exact hc
  refine ⟨a₀, a₂, fun hne => ?_, hzero c₀ a₀ rfl hp₀, hzero c₂ a₂ rfl hp₂⟩
  obtain ⟨x, -, hx⟩ := hf a₀
  have e2 := (hx _ ha₀).trans (hx _ (hne ▸ ha₂)).symm
  have e3 := congrFun ((DeltaN.cellEquiv _).injective (congrArg Sigma.fst e2)) 0
  exact absurd e3 (show ((0 : Fin 3)) ≠ 2 by decide)

/-- Multiplying all copies in a pair, without forming their disjoint union. -/
noncomputable def foldPairs : TypeFam.constFam doubleCells W ⟶
    TypeFam.constFam (DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1) W where
  app x := ⟨(DeltaN.pairing.{1}.app x, fun z => (DeltaN.pairing.{1}.app x z.1).map
      fun i => (⟨i, z.2⟩ : Σ _ : Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj x).card, W)),
    fun z => by
      dsimp only
      generalize DeltaN.pairing.{1}.app x z.1 = o
      cases o <;> rfl⟩
  naturality x y f := TypeFam.hom_ext (DeltaN.pairing.{1}.naturality f) (funext fun z => by
    obtain ⟨j, w⟩ := z
    refine (TypeFam.comp_snd _ _ _).trans (Eq.trans ?_ (TypeFam.comp_snd _ _ _).symm)
    have h : (doubleCells.map f j).bind (DeltaN.pairing.{1}.app y) =
        (DeltaN.pairing.{1}.app x j).bind ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).map f) :=
      congrFun (DeltaN.pairing.{1}.naturality f) j
    change ((doubleCells.map f j).map fun i =>
        (⟨i, w⟩ : Σ _ : Fin (doubleCells.obj y).card, W)).bind
        (fun a => (DeltaN.pairing.{1}.app y a.1).map fun i =>
          (⟨i, a.2⟩ : Σ _ : Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj y).card, W)) =
      ((DeltaN.pairing.{1}.app x j).map fun i =>
        (⟨i, w⟩ : Σ _ : Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj x).card, W)).bind
        fun a => ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).map f a.1).map fun i =>
          (⟨i, a.2⟩ : Σ _ : Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj y).card, W)
    cases hp : doubleCells.map f j with
    | none =>
      rw [hp] at h
      cases hq : DeltaN.pairing.{1}.app x j with
      | none => rfl
      | some i =>
        rw [hq] at h
        change none = (DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).map f i at h
        change none = ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).map f i).map _
        rw [← h]
        rfl
    | some k =>
      rw [hp] at h
      cases hq : DeltaN.pairing.{1}.app x j with
      | none =>
        rw [hq] at h
        change DeltaN.pairing.{1}.app y k = none at h
        simp only [Option.map_some, Option.map_none, Option.bind_some, Option.bind_none]
        exact (congrArg (Option.map _) h).trans rfl
      | some i =>
        rw [hq] at h
        change DeltaN.pairing.{1}.app y k = (DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).map f i at h
        simp only [Option.map_some, Option.bind_some]
        exact congrArg (Option.map _) h)

/-- A type over itself by multiplication from the left alone is not its bimodule, and the
multiplication of mirrored copies is then not coCartesian. -/
theorem exists_oneSided :
    ∃ M : Modules TypeFam.proj, ¬ IsRegularBimodule TypeFam.proj (typeAlg PUnit) M ∧
      M.1 ≫ selfTensored.source _ = NDelta.addMarked ≫ (typeAlg PUnit).1 ∧
      ∃ k : Transformations (nerve TypeFam),
        k ≫ TypeFam.proj = nerveHomotopy DeltaN.pairing ∧
        ι₀ ≫ k = nerveMap DeltaN.double.op ≫ algValues TypeFam.proj (typeAlg PUnit) ∧
        ι₁ ≫ k = modValues TypeFam.proj M ∧
        IsCoCartesianEdge TypeFam.proj (edgeAt k (NDelta.pt fun _ => ⦋0⦌)) := by
  obtain ⟨M, hM, hs, -, -⟩ := LeftModuleObjectSanity.exists_regular_module (p := types)
    (typeAlg PUnit).2
  have hM' : IsLeftModuleObject types (M ≫ selfTensored.toOperad types) M :=
    hM.comp_toOperad.symm ▸ hM
  have hsrc : M ≫ selfTensored.source types ≫ TypeFam.deltaFst 1 =
      nerveMap (DeltaN.addMarked.{1}.op ⋙ TypeFam.constFam (DeltaN.cut.{1} 1) PUnit) := by
    rw [← Category.assoc, hs]
    exact (Category.assoc _ _ _).trans ((congrArg (NDelta.addMarked.{1} ≫ ·)
      (TypeFam.constMap_fst (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) PUnit
        (𝟭 _))).trans rfl)
  refine ⟨⟨M, hM'⟩, fun h => ?_, hs, nerveHomotopy (foldPairs PUnit), ?_, ?_, ?_, ?_⟩
  · let z : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋1⦌)
    obtain ⟨a, b, hab, ha, hb⟩ := exists_ne_of_isRegularBimodule PUnit h
      ((congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋1⦌)) hsrc).trans
        (nerveMap_app_mk₀ _ z))
    obtain ⟨i, w⟩ := a
    obtain ⟨i', w'⟩ := b
    obtain rfl : i = i' := Fin.ext (ha.trans hb.symm)
    exact hab rfl
  · exact (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ TypeFam.index).trans rfl
  · exact (ι₀_nerveHomotopy _).trans (congrArg (nerveMap DeltaN.double.{1}.op ≫ ·)
      (TypeFam.constMap_fst (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) PUnit
        (𝟭 _))).symm
  · exact (ι₁_nerveHomotopy _).trans hsrc.symm
  · refine Eq.mpr (congrArg (IsCoCartesianEdge TypeFam.proj)
      (component_nerveHomotopy (foldPairs PUnit) (op (DeltaN.of fun _ => ⦋0⦌))))
      (TypeFam.isCoCartesianEdge_of_bijective _ ?_)
    rintro ⟨i, w⟩
    refine ⟨⟨DeltaN.cellEquiv _ fun _ => (0 : Fin 1), w⟩, ?_, fun a _ => ?_⟩
    · refine congrArg some (Sigma.ext (Fin.ext ?_) HEq.rfl)
      have : (i : ℕ) <
          DeltaN.numCells (DeltaN.addMarked.{1}.obj (DeltaN.of fun _ => ⦋0⦌)).shape := i.is_lt
      have e : DeltaN.numCells (DeltaN.addMarked.{1}.obj (DeltaN.of fun _ => ⦋0⦌)).shape = 1 :=
        Fin.prod_univ_one _
      refine Eq.trans ?_ (show (0 : ℕ) = i by omega)
      exact (DeltaN.cellEquiv_one _ _).trans (Nat.lt_one_iff.1 (Fin.is_lt _))
    · obtain ⟨a, w'⟩ := a
      refine Sigma.ext (Fin.ext ?_) HEq.rfl
      have : (a : ℕ) <
          DeltaN.numCells (DeltaN.double.{1}.obj (DeltaN.of fun _ => ⦋0⦌)).shape := a.is_lt
      have e : DeltaN.numCells (DeltaN.double.{1}.obj (DeltaN.of fun _ => ⦋0⦌)).shape = 1 :=
        Fin.prod_univ_one _
      refine Eq.trans (show (a : ℕ) = 0 by omega) ?_
      exact (DeltaN.cellEquiv_one _ fun _ => (0 : Fin 1)).symm

/-- Bimodules of different types differ. -/
theorem not_isRegularBimodule_of_empty {M : Modules TypeFam.proj}
    (h : IsRegularBimodule TypeFam.proj (typeAlg PEmpty) M) :
    ¬ IsRegularBimodule TypeFam.proj (typeAlg PUnit) M := fun h' => by
  obtain ⟨X, hX⟩ := (nerveEquiv (C := TypeFam)).symm.surjective
    ((TypeFam.deltaFst 1).app _ ((selfTensored.source types).app _
      (M.1.app _ (NDelta.pt fun _ => ⦋1⦌))))
  obtain ⟨a, -, -, -, -⟩ := exists_ne_of_isRegularBimodule PUnit h' hX.symm
  exact (isEmpty_of_isRegularBimodule h hX.symm).false a

end Types

/-! ### The bimodule of a monoid over itself -/

section General

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q]

/-- The underlying object of the bimodule of `A` over itself receives a coCartesian edge, over
the pairing of the one cell, from the value of `A` at `[1]`. -/
theorem exists_underlying_edge {A : Algebras q} {M : Modules q}
    (h : IsRegularBimodule q A M) :
    ∃ e : V _⦋1⦌, IsCoCartesianEdge q e ∧
      q.app _ e = ComposableArrows.mk₁ (DeltaN.pairing.{u}.app (interval 0)) ∧
      V.δ 1 e = (algValues q A).app _ (NDelta.pt fun _ => ⦋1⦌) ∧
      V.δ 0 e = (pullback.fst q (NDelta.cut.{u} 1)).app _
        (leftModuleUnderlying (pullback.snd q (NDelta.cut.{u} 1)) M.1) := by
  obtain ⟨k, hq', h₀, h₁, hk⟩ := h
  let z : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  refine ⟨SSet.yonedaEquiv (lift (SSet.const (ComposableArrows.mk₀ z)) (𝟙 Δ[1]) ≫ k),
    hk _, ?_, ?_, ?_⟩
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hq'))).trans ?_
    exact component_nerveHomotopy _ z
  · refine (δ_one_component k (ComposableArrows.mk₀ z)).trans ?_
    rw [h₀]
    exact congrArg ((A.1 ≫ pullback.fst q (NDelta.cut.{u} 1)).app (op ⦋0⦌))
      (nerveMap_app_mk₀ DeltaN.double.{u}.op z)
  · refine (δ_zero_component k (ComposableArrows.mk₀ z)).trans ?_
    rw [h₁]
    rfl

/-- **Every algebra in every symmetric monoidal infinity-category is a bimodule over itself.** -/
theorem exists_regularBimodule_general
    (A : Algebras q) :
    ∃ M, IsRegularBimodule q A M :=
  FoundationalLemmas.RegularBimodule.exists_regularBimodule q A

/-- **Two bimodules of one algebra over itself are equivalent over the base.** -/
theorem regularBimodules_equivalent
    (A : Algebras q) {M M' : Modules q}
    (h : IsRegularBimodule q A M) (h' : IsRegularBimodule q A M') :
    ∃ T : NDelta.{u} 1 ⊗ Δ[1] ⟶
        (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u}),
      ι₀ ≫ T = M.1 ∧ ι₁ ≫ T = M'.1 ∧
        T ≫ selfTensored.toBase _ = fst _ _ ∧ IsInvertibleTransformation T :=
  FoundationalLemmas.RegularBimodule.exists_invertible_between_regularBimodules q A h h'

/-- **The bimodules of an algebra over itself form one class up to equivalence**: a left module
joined over the base to one of them by an invertible transformation is one. -/
theorem isRegularBimodule_of_equivalent {A : Algebras q} {M M' : Modules q}
    (h : IsRegularBimodule q A M)
    (T : NDelta.{u} 1 ⊗ Δ[1] ⟶
      (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u}))
    (h₀ : ι₀ ≫ T = M.1) (h₁ : ι₁ ≫ T = M'.1) (hT : T ≫ selfTensored.toBase _ = fst _ _)
    (hinv : IsInvertibleTransformation T) : IsRegularBimodule q A M' :=
  FoundationalLemmas.RegularBimodule.isRegularBimodule_of_invertible q h T h₀ h₁ hT hinv

/-- **The bimodule depends on the algebra only up to equivalence**: a regular bimodule of `A` is
one of every algebra joined to `A` over the base by an invertible transformation. -/
theorem isRegularBimodule_of_equivalent_algebra {A A' : Algebras q} {M : Modules q}
    (h : IsRegularBimodule q A M) (T : NDelta.{u} 1 ⊗ Δ[1] ⟶ pullback q (NDelta.cut.{u} 1))
    (h₀ : ι₀ ≫ T = A'.1) (h₁ : ι₁ ≫ T = A.1) (hT : T ≫ pullback.snd _ _ = fst _ _)
    (hinv : IsInvertibleTransformation T) : IsRegularBimodule q A' M :=
  FoundationalLemmas.RegularBimodule.isRegularBimodule_of_invertible_algebra q h T h₀ h₁ hT hinv

/-- **The underlying object is that of the algebra**: an invertible edge joins the two. -/
theorem underlying_equivalent {A : Algebras q} {M : Modules q}
    (h : IsRegularBimodule q A M) :
    ∃ e : V _⦋1⦌, V.IsInvertibleEdge e ∧
      V.δ 1 e = (algValues q A).app _ (NDelta.pt fun _ => ⦋1⦌) ∧
      V.δ 0 e = (pullback.fst q (NDelta.cut.{u} 1)).app _
        (leftModuleUnderlying (pullback.snd q (NDelta.cut.{u} 1)) M.1) :=
  FoundationalLemmas.RegularBimodule.exists_invertible_underlying q h

/-- **Two factors in every pair**: in a bimodule of an algebra over itself each entry other than
the marked one is, by a coCartesian edge, the tensor product of the values of the algebra at two
distinct cells of the double. -/
theorem regularBimodule_two_factors :
    ∀ (x : (DeltaN.{1} 1)ᵒᵖ) (j : MarkedCell x), (j : ℕ) < (x.unop.shape 0).len →
      ∃ i i' : DoubleCell x, i ≠ i' ∧ DeltaN.pairing.{1}.app x i = some j ∧
        DeltaN.pairing.{1}.app x i' = some j ∧
        ∀ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
          (M : Modules q), IsRegularBimodule q A M → ∃ e : V _⦋1⦌, IsCoCartesianEdge q e ∧
            q.app _ e = ComposableArrows.mk₁ (DeltaN.pairing.{1}.app x) ∧
            V.δ 1 e = (algValues q A).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (DeltaN.double.op.obj x)) ∧
            V.δ 0 e = (modValues q M).app (op ⦋0⦌) (ComposableArrows.mk₀ x) := by
  intro x j hj
  obtain ⟨i, i', hne, hi, hi'⟩ := pairing_two_factors x j hj
  refine ⟨i, i', hne, hi, hi', fun V q _ A M h => ?_⟩
  obtain ⟨k, hq', h₀, h₁, hk⟩ := h
  refine ⟨SSet.yonedaEquiv (lift (SSet.const (ComposableArrows.mk₀ x)) (𝟙 Δ[1]) ≫ k),
    hk _, ?_, ?_, ?_⟩
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hq'))).trans ?_
    exact component_nerveHomotopy _ x
  · refine (δ_one_component k (ComposableArrows.mk₀ x)).trans ?_
    rw [h₀]
    exact congrArg ((A.1 ≫ pullback.fst q (NDelta.cut.{1} 1)).app (op ⦋0⦌))
      (nerveMap_app_mk₀ DeltaN.double.{1}.op x)
  · refine (δ_zero_component k (ComposableArrows.mk₀ x)).trans ?_
    rw [h₁]
    rfl

end General

section Monoids

open FoundationalLemmas hiding doubledCells

attribute [local instance] TypeProd.isSymmetricMonoidal_proj isDeltaMonoidal_prodTypes

/-- The element in entry `j` to which `f` carries the values `w` at the cells of a double. -/
noncomputable abbrev carried {M : Type} [Monoid M] {x : (DeltaN.{1} 1)ᵒᵖ} {Y : TypeProd}
    (f : (doubledFamily M).obj x ⟶ Y) (w : ℕ → M) (j : Fin Y.card) : Y.mem j :=
  f.map j fun i _ => w i

/-- Where the pair and the middle cell of `[1]` act. -/
noncomputable abbrev acted {M : Type} [Monoid M] {S : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd}
    (η : doubledFamily M ⟶ S) (w : ℕ → M) (j : Fin (S.obj (interval 0)).card) :=
  carried (η.app (interval 1) ≫ S.map actionArrow) w j

/-- Where the two pairs of `[2]` are multiplied. -/
noncomputable abbrev multiplied {M : Type} [Monoid M] {S : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd}
    (η : doubledFamily M ⟶ S) (w : ℕ → M) (j : Fin (S.obj (interval 1)).card) :=
  carried (η.app (interval 2) ≫ S.map FoundationalLemmas.mulArrow) w j

/-- Every monoid, commutative or not, is a bimodule over itself in sets with the cartesian
product. -/
theorem exists_regularBimodule_of_monoid (M : Type) [Monoid M] :
    ∃ B, IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B :=
  exists_regularBimodule_monoid M

/-- **Left and right multiplication**: in every bimodule of a monoid over itself the pair
`(a, b)` sends `x` to `a * x * b`, and the pairs multiply forwards in the first factor and
backwards in the second.  The values are read along the edges of the pairing, which identify the
pairs with two copies of the monoid. -/
theorem action_and_product {M : Type} [Monoid M] {B : Modules TypeProd.proj}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) :
    ∃ (S : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd) (η : doubledFamily M ⟶ S),
      nerveMap S = modValues TypeProd.proj B ∧
        (∀ x, HEq (TypeProd.index.map (η.app x)) (DeltaN.pairing.{1}.app x)) ∧
        (∀ x j, Function.Bijective ((η.app x).map j)) ∧
        (∀ (w : ℕ → M) (j : Fin (S.obj (interval 0)).card), acted η w j =
          carried (η.app (interval 0)) (fun _ => w 0 * w 1 * w 2) j) ∧
        ∀ (w : ℕ → M) (j : Fin (S.obj (interval 1)).card), multiplied η w j =
          carried (η.app (interval 1)) (fun c => [w 0 * w 1, w 2, w 3 * w 4].getD c 1) j := by
  obtain ⟨S, η, hS, -, hi, hb, hact, hmul⟩ := exists_act_mul M h
  exact ⟨S, η, hS, hi, hb, hact, hmul⟩

/-- In the permutations of three points the pair `(a, b)` does not send `1` to `b * a`, so left
and right are not exchanged, and the second factors do not multiply forwards. -/
theorem permutations_act_ne {B : Modules TypeProd.proj}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg (Equiv.Perm (Fin 3))) B) :
    ∃ (S : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd) (η : doubledFamily (Equiv.Perm (Fin 3)) ⟶ S)
      (a b : Equiv.Perm (Fin 3)),
      nerveMap S = modValues TypeProd.proj B ∧
        (∃ j, acted η (fun i => [a, 1, b].getD i 1) j ≠
          carried (η.app (interval 0)) (fun _ => b * a) j) ∧
        ∃ j, multiplied η (fun i => [1, 1, 1, a, b].getD i 1) j ≠
          carried (η.app (interval 1)) (fun c => [1, 1, b * a].getD c 1) j := by
  obtain ⟨S, η, hS, hact, hmul⟩ := exists_act_ne _ h
    (a := Equiv.swap (0 : Fin 3) 1) (b := Equiv.swap 1 2) (by decide)
  exact ⟨S, η, _, _, hS, hact, hmul⟩

/-- **The algebra is `A ⊗ A^op`**: every bimodule of a monoid `M` over itself is a module over an
algebra isomorphic to that of the monoid `M × Mᵐᵒᵖ`. -/
theorem algebra_prod_op {M : Type} [Monoid M] {B : Modules TypeProd.proj}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) :
    ∃ T : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd,
      nerveMap T = B.1 ≫ selfTensored.toOperad _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
        Nonempty (T ≅ monoidFamily (M × Mᵐᵒᵖ)) :=
  exists_iso_monoidFamily_prod_op h

/-- It is not `A ⊗ A`: for the maps of a type with two elements to itself the algebra is not
isomorphic to that of `M × M`. -/
theorem algebra_not_prod {B : Modules TypeProd.proj}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg (Function.End Bool)) B) :
    ¬ ∃ T : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd,
      nerveMap T = B.1 ≫ selfTensored.toOperad _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
        Nonempty (T ≅ monoidFamily (Function.End Bool × Function.End Bool)) :=
  not_iso_monoidFamily_prod h

/-- **The underlying object is the monoid**: a family with one member, in bijection with `M`. -/
theorem underlying_monoid {M : Type} [Monoid M] {B : Modules TypeProd.proj}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) :
    ∃ X : TypeProd, (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app _
        (leftModuleUnderlying prodTypes B.1) = nerveEquiv.symm X ∧
      X.card = 1 ∧ ∀ j, Nonempty (M ≃ X.mem j) :=
  exists_underlying_equiv h

/-- The left action alone, over the same algebra of pairs and on the same families, is no
bimodule structure: the second factor has to act, from the right. -/
theorem exists_not_objectwise :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
      (M : Modules q),
      ¬ IsRegularBimodule q A M ∧ ∀ x : (NDelta.{1} 1) _⦋0⦌, ∃ e : V _⦋1⦌,
        q.app _ e = edgeAt (nerveHomotopy DeltaN.pairing) x ∧
          V.δ 1 e = (nerveMap DeltaN.double.op ≫ algValues q A).app _ x ∧
          V.δ 0 e = (modValues q M).app _ x ∧
          IsCoCartesianEdge q e := by
  obtain ⟨B, B', hB, hB', -, hobj⟩ := FoundationalLemmas.RegularBimodule.exists_oneSided_not_regular
  obtain ⟨k, hkq, h₀, h₁, hk⟩ := hB
  refine ⟨_, TypeProd.proj, inferInstance, _, B', hB', fun x =>
    ⟨SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k), ?_, ?_, ?_, hk x⟩⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hkq)))
  · exact (δ_one_component k x).trans (congrArg (fun φ => φ.app (op ⦋0⦌) x) h₀)
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
    exact (δ_zero_component k (nerveEquiv.symm y)).trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm y)) h₁).trans (hobj y).symm)

/-- A left module over the algebra of the bimodule need not be the bimodule. -/
theorem exists_not_algebraOnly :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
      (M M' : Modules q),
      ¬ IsRegularBimodule q A M ∧ IsRegularBimodule q A M' ∧
        (M'.1 ≫ selfTensored.toOperad _) ≫ pullback.fst q (NDelta.cut 1) =
          (M.1 ≫ selfTensored.toOperad _) ≫ pullback.fst q (NDelta.cut 1) := by
  obtain ⟨B, B', hB, hB', he, -⟩ := FoundationalLemmas.RegularBimodule.exists_oneSided_not_regular
  exact ⟨_, TypeProd.proj, inferInstance, _, B', B, hB', hB, he.symm⟩

end Monoids

/-! ### The conditions are independent -/

section Independence

/-- A left module with a map over the pairing out of the doubled algebra need not be the
bimodule. -/
theorem exists_not_coCartesian :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
      (M : Modules q),
      ¬ IsRegularBimodule q A M ∧ ∃ k : Transformations V,
        k ≫ q = nerveHomotopy DeltaN.pairing ∧
        ι₀ ≫ k = nerveMap DeltaN.double.op ≫ algValues q A ∧
        ι₁ ≫ k = modValues q M := by
  obtain ⟨M, h, -, k, hq, h₀, h₁, -⟩ := exists_oneSided
  exact ⟨_, TypeFam.proj, inferInstance, _, M, h, k, hq, h₀, h₁⟩

/-- A left module with the right underlying object need not be the bimodule: its algebra has to
be the tensor product of the algebra and the opposite one. -/
theorem exists_not_underlyingOnly :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
      (M : Modules q),
      ¬ IsRegularBimodule q A M ∧ ∃ k : Transformations V,
        k ≫ q = nerveHomotopy DeltaN.pairing ∧
        ι₀ ≫ k = nerveMap DeltaN.double.op ≫ algValues q A ∧
        ι₁ ≫ k = modValues q M ∧
        IsCoCartesianEdge q (edgeAt k (NDelta.pt fun _ => ⦋0⦌)) := by
  obtain ⟨M, h, -, hk⟩ := exists_oneSided
  exact ⟨_, TypeFam.proj, inferInstance, _, M, h, hk⟩

/-- The edges have to lie over the pairing: over the map to the base point they lead from every
algebra to the bimodule of the empty one. -/
theorem exists_not_overPairing :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
      (M : Modules q),
      ¬ IsRegularBimodule q A M ∧ ∃ k : Transformations V,
        ι₀ ≫ k = nerveMap DeltaN.double.op ≫ algValues q A ∧
        ι₁ ≫ k = modValues q M ∧
        ∀ x : (NDelta.{1} 1) _⦋0⦌,
          IsCoCartesianEdge q (edgeAt k x) := by
  obtain ⟨M, hM⟩ := exists_regularBimodule PEmpty
  have hne := not_isRegularBimodule_of_empty hM
  obtain ⟨k, -, h₀, h₁, hk⟩ := hM
  obtain ⟨F, S, β, rfl⟩ := exists_eq_nerveHomotopy k
  rw [ι₀_nerveHomotopy] at h₀
  rw [ι₁_nerveHomotopy] at h₁
  have hconst : ∀ W : Type, nerveMap DeltaN.double.{1}.op ≫ (typeAlg W).1 ≫
      pullback.fst TypeFam.proj (NDelta.cut.{1} 1) =
        nerveMap (TypeFam.constFam doubleCells W) := fun W =>
    congrArg (nerveMap DeltaN.double.{1}.op ≫ ·)
      (TypeFam.constMap_fst (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) W (𝟭 _))
  have hF : F = TypeFam.constFam doubleCells PEmpty :=
    NerveCone.nerveMap_injective (h₀.trans (hconst PEmpty))
  subst hF
  have hempty : ∀ x, IsEmpty (S.obj x).total := fun x => ⟨fun a => by
    obtain ⟨z, -⟩ := (TypeFam.isCoCartesianEdge_mk₁_iff (β.app x)).1
      (Eq.mp (congrArg (IsCoCartesianEdge TypeFam.proj) (component_nerveHomotopy β x))
        (hk (ComposableArrows.mk₀ x))) a
    exact z.2.elim⟩
  let γ : TypeFam.constFam doubleCells PUnit ⟶ S :=
    { app := fun x => ⟨(fun _ => none, fun _ => none), fun _ => rfl⟩
      naturality := fun x y f => TypeFam.hom_ext
        (funext fun i => by
          change (doubleCells.map f i).bind (fun _ => none) = none
          cases doubleCells.map f i <;> rfl)
        (funext fun z => by
          refine (TypeFam.comp_snd _ _ _).trans (Eq.trans ?_ (TypeFam.comp_snd _ _ _).symm)
          exact Option.eq_none_iff_forall_ne_some.2 fun a _ => (hempty y).false a) }
  refine ⟨_, TypeFam.proj, inferInstance, typeAlg PUnit, M, hne, nerveHomotopy γ, ?_, ?_,
    fun x => ?_⟩
  · exact (ι₀_nerveHomotopy γ).trans (hconst PUnit).symm
  · exact (ι₁_nerveHomotopy γ).trans h₁
  · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact Eq.mpr (congrArg (IsCoCartesianEdge TypeFam.proj) (component_nerveHomotopy γ x))
      (TypeFam.isCoCartesianEdge_of_bijective _ fun a => (hempty x).false a |>.elim)

/-- The bimodule of one algebra over itself is not that of another. -/
theorem exists_not_otherAlgebra :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A A' : Algebras q)
      (M : Modules q),
      ¬ IsRegularBimodule q A M ∧ IsRegularBimodule q A' M := by
  obtain ⟨M, hM⟩ := exists_regularBimodule PEmpty
  exact ⟨_, TypeFam.proj, inferInstance, _, _, M, not_isRegularBimodule_of_empty hM, hM⟩

/-- The pairing must start at the given algebra. -/
theorem exists_not_start :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
      (M : Modules q),
      ¬ IsRegularBimodule q A M ∧ ∃ k : Transformations V,
        k ≫ q = nerveHomotopy DeltaN.pairing ∧
        ι₁ ≫ k = modValues q M ∧
        ∀ x : (NDelta.{1} 1) _⦋0⦌,
          IsCoCartesianEdge q (edgeAt k x) := by
  obtain ⟨M, hM⟩ := exists_regularBimodule PEmpty
  have hne := not_isRegularBimodule_of_empty hM
  obtain ⟨k, hq, -, h₁, hk⟩ := hM
  exact ⟨_, TypeFam.proj, inferInstance, _, M, hne, k, hq, h₁, hk⟩

/-- The pairing must end at the given module. -/
theorem exists_not_end :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
      (M : Modules q),
      ¬ IsRegularBimodule q A M ∧ ∃ k : Transformations V,
        k ≫ q = nerveHomotopy DeltaN.pairing ∧
        ι₀ ≫ k = nerveMap DeltaN.double.op ≫ algValues q A ∧
        ∀ x : (NDelta.{1} 1) _⦋0⦌,
          IsCoCartesianEdge q (edgeAt k x) := by
  obtain ⟨M, hM⟩ := exists_regularBimodule PEmpty
  obtain ⟨M', hM'⟩ := exists_regularBimodule PUnit
  have hne := not_isRegularBimodule_of_empty hM
  obtain ⟨k, hq, h₀, -, hk⟩ := hM'
  exact ⟨_, TypeFam.proj, inferInstance, _, M, hne, k, hq, h₀, hk⟩

/-- The algebra with its multiplication from the left alone, the left module over itself, is not
the bimodule: the second factor has to act, from the right. -/
theorem exists_not_leftOnly :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (A : Algebras q)
      (M : Modules q),
      ¬ IsRegularBimodule q A M ∧
        M.1 ≫ selfTensored.source _ = NDelta.addMarked ≫ A.1 := by
  obtain ⟨M, h, hs, -⟩ := exists_oneSided
  exact ⟨_, TypeFam.proj, inferInstance, typeAlg PUnit, M, h, hs⟩

end Independence

end InfinityCat.RegularBimoduleSanity
