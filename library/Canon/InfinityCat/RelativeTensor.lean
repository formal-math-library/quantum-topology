/-
Good relative tensor products in monoidal infinity-categories.
-/
import Canon.InfinityCat.ActivePushforward
import Canon.InfinityCat.Colimit
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Good relative tensor products

A monoidal infinity-category, given as a map `p : C ⟶ N(Δᵒᵖ)`, has good relative tensor
products if the two-sided bar construction of every pair of bimodules over a common algebra
has a colimit in the underlying infinity-category that is preserved by tensoring with any
object on either side.  An infinity-category with `n` compatible tensor products has an
underlying monoidal infinity-category for each of its `n` axes, and the condition is asked of
these.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ}

namespace DeltaN

/-- The functor on the simplex category used in the coordinate `j` by the inclusion of the
`k`-th axis: the identity for `j = k`, and the constant functor at `[1]` otherwise. -/
def inclFactor (k j : Fin n) : SimplexCategory ⥤ SimplexCategory :=
  if j = k then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj ⦋1⦌

/-- The inclusion of the `k`-th axis of `Δⁿ`: it sends `[m]` to the object with `[m]` in the
coordinate `k` and `[1]` in all other coordinates. -/
def incl (k : Fin n) : DeltaN.{u} 1 ⥤ DeltaN.{u} n where
  obj X := of fun j => (inclFactor k j).obj (X.shape 0)
  map f := fun j => (inclFactor k j).map (f 0)
  map_id X := by funext j; exact (inclFactor k j).map_id _
  map_comp f g := by funext j; exact (inclFactor k j).map_comp _ _

/-- The object `[2]` of `Δ¹`. -/
abbrev two : Fin 1 → SimplexCategory := fun _ => ⦋2⦌

/-- The monotone map `{0, …, a + 2} → {0, …, b + 2}` that preserves the least and the greatest
element and is a shifted copy of `f` in between: it sends `j + 1` to `f j + 1`. -/
def barFun {a b : ℕ} (f : Fin a.succ →o Fin b.succ) : Fin (a + 3) →o Fin (b + 3) where
  toFun := Fin.cases 0 (Fin.lastCases (Fin.last _) fun l => (f l).castSucc.succ)
  monotone' := by
    intro i j h
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ j =>
        rw [Fin.succ_le_succ_iff] at h
        simp only [Fin.cases_succ]
        induction j using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd h (by simp [Fin.le_def]; omega)
          | cast i =>
            simp only [Fin.lastCases_castSucc, Fin.succ_le_succ_iff, Fin.castSucc_le_castSucc_iff]
            exact f.monotone (by simpa using h)

/-- The monotone map `{0, …, a + 2} → {0, 1, 2}` that sends the least element to `0`, the
greatest element to `2` and all other elements to `1`. -/
def barCellFun (a : ℕ) : Fin (a + 3) →o Fin 3 where
  toFun := Fin.cases 0 (Fin.lastCases 2 fun _ => 1)
  monotone' := by
    intro i j h
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ j =>
        rw [Fin.succ_le_succ_iff] at h
        simp only [Fin.cases_succ]
        induction j using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd h (by simp [Fin.le_def]; omega)
          | cast i => simp only [Fin.lastCases_castSucc, le_refl]

/-- The shifted copy of `f` preserves the least element. -/
theorem barFun_zero {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) : barFun f 0 = 0 :=
  rfl

/-- The shifted copy of `f` preserves the greatest element. -/
theorem barFun_last {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) :
    barFun f (Fin.last (a + 1)).succ = (Fin.last (b + 1)).succ := by
  change (Fin.cases 0 (Fin.lastCases (Fin.last _) fun l => (f l).castSucc.succ)
    (Fin.last (a + 1)).succ : Fin (b + 3)) = _
  rw [Fin.cases_succ, Fin.lastCases_last, Fin.succ_last]

/-- The shifted copy of `f` sends `l + 1` to `f l + 1`. -/
theorem barFun_mid {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (l : Fin (a + 1)) :
    barFun f l.castSucc.succ = (f l).castSucc.succ := by
  change (Fin.cases 0 (Fin.lastCases (Fin.last _) fun l => (f l).castSucc.succ)
    l.castSucc.succ : Fin (b + 3)) = _
  rw [Fin.cases_succ, Fin.lastCases_castSucc]

/-- The map of the bar construction sends the least element to `0`. -/
theorem barCellFun_zero (a : ℕ) : barCellFun a 0 = 0 :=
  rfl

/-- The map of the bar construction sends the greatest element to `2`. -/
theorem barCellFun_last (a : ℕ) : barCellFun a (Fin.last (a + 1)).succ = 2 := by
  change (Fin.cases 0 (Fin.lastCases 2 fun _ => 1) (Fin.last (a + 1)).succ : Fin 3) = _
  rw [Fin.cases_succ, Fin.lastCases_last]

/-- The map of the bar construction sends the elements in between to `1`. -/
theorem barCellFun_mid (a : ℕ) (l : Fin (a + 1)) : barCellFun a l.castSucc.succ = 1 := by
  change (Fin.cases 0 (Fin.lastCases 2 fun _ => 1) l.castSucc.succ : Fin 3) = _
  rw [Fin.cases_succ, Fin.lastCases_castSucc]

/-- The shifted copy of an identity is an identity. -/
theorem barFun_id (a : ℕ) : barFun (OrderHom.id : Fin (a + 1) →o Fin (a + 1)) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last => exact barFun_last _
    | cast i => exact barFun_mid _ i

/-- The shifted copy of a composite is the composite of the shifted copies. -/
theorem barFun_comp {a b c : ℕ} (f : Fin (a + 1) →o Fin (b + 1))
    (g : Fin (b + 1) →o Fin (c + 1)) : barFun (g.comp f) = (barFun g).comp (barFun f) := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      show _ = barFun g (barFun f _)
      rw [barFun_last, barFun_last, barFun_last]
    | cast i =>
      show _ = barFun g (barFun f _)
      rw [barFun_mid, barFun_mid, barFun_mid]
      rfl

/-- The shifted copy of `f` is compatible with the maps of the bar construction. -/
theorem barCellFun_comp_barFun {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) :
    (barCellFun b).comp (barFun f) = barCellFun a := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      show barCellFun b (barFun f _) = _
      rw [barFun_last, barCellFun_last, barCellFun_last]
    | cast i =>
      show barCellFun b (barFun f _) = _
      rw [barFun_mid, barCellFun_mid, barCellFun_mid]

/-- The morphism `[a + 2] ⟶ [b + 2]` of the simplex category induced by `f : [a] ⟶ [b]`: it
preserves the least and the greatest element and is a shifted copy of `f` in between. -/
def barMap {a b : SimplexCategory} (f : a ⟶ b) : ⦋a.len + 2⦌ ⟶ ⦋b.len + 2⦌ :=
  SimplexCategory.mkHom (barFun f.toOrderHom)

/-- The cellular morphism `[a + 2] ⟶ [2]` that sends the least element to `0`, the greatest
element to `2` and all other elements to `1`. -/
def barCell (a : SimplexCategory) : ⦋a.len + 2⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkHom (barCellFun a.len)

/-- The shifted copy of an identity is an identity. -/
theorem barMap_id (a : SimplexCategory) : barMap (𝟙 a) = 𝟙 _ :=
  SimplexCategory.Hom.ext _ _ (barFun_id a.len)

/-- The shifted copy of a composite is the composite of the shifted copies. -/
theorem barMap_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    barMap (f ≫ g) = barMap f ≫ barMap g :=
  SimplexCategory.Hom.ext _ _ (barFun_comp f.toOrderHom g.toOrderHom)

/-- The shifted copy of a morphism is compatible with the cellular morphisms to `[2]`. -/
theorem barMap_comp_barCell {a b : SimplexCategory} (f : a ⟶ b) :
    barMap f ≫ barCell b = barCell a :=
  SimplexCategory.Hom.ext _ _ (barCellFun_comp_barFun f.toOrderHom)

/-- The morphism `[a + 2] ⟶ [2]` of the bar construction is cellular. -/
theorem isCellularMap_barCell (a : SimplexCategory) : IsCellularMap (barCell a) := by
  intro i
  have h2 : ∀ x : Fin 3, (x : ℕ) ≤ 2 := fun x => by omega
  induction i using Fin.cases with
  | zero =>
    have h : ((barCell a).toOrderHom (Fin.castSucc 0) : ℕ) = 0 := rfl
    have h' : (barCell a).toOrderHom (Fin.succ 0) = 1 := barCellFun_mid a.len 0
    rw [h, h']
    decide
  | succ i =>
    have h : (barCell a).toOrderHom (Fin.castSucc (Fin.succ i)) = 1 := by
      rw [← Fin.succ_castSucc]
      exact barCellFun_mid a.len i
    have := h2 ((barCell a).toOrderHom (Fin.succ (Fin.succ i)))
    rw [h]
    exact this

/-- The value of the two-sided bar construction at `[a]`: the morphism `[a + 2] ⟶ [2]` with
values `(0, 1, …, 1, 2)`, as an object over `[2]`. -/
def barOverObj (X : DeltaN.{u} 1) : Over (of.{u} two) :=
  Over.mk (show (of.{u} fun _ => ⦋(X.shape 0).len + 2⦌) ⟶ of.{u} two from
    fun _ => barCell (X.shape 0))

/-- The two-sided bar construction as a functor from `Δ` to the objects over `[2]`: it sends
`[a]` to the morphism `[a + 2] ⟶ [2]` with values `(0, 1, …, 1, 2)`. -/
def barOver : DeltaN.{u} 1 ⥤ Over (of.{u} two) where
  obj X := barOverObj X
  map {X Y} f := Over.homMk (show (of.{u} fun _ => ⦋(X.shape 0).len + 2⦌) ⟶
      (of.{u} fun _ => ⦋(Y.shape 0).len + 2⦌) from fun _ => barMap (f 0))
    (by funext j; exact barMap_comp_barCell _)
  map_id X := by ext; funext j; exact barMap_id _
  map_comp f g := by ext; funext j; exact barMap_comp _ _

/-- The property of an object of `Δⁿ` over `I` that its morphism to `I` is cellular. -/
def cellular (I : Fin n → SimplexCategory) : ObjectProperty (Over (of.{u} I)) :=
  fun X => IsCellular X.hom

/-- The category of cellular objects of `Δⁿ` over `I`: the full subcategory of the objects
over `I` on the cellular morphisms to `I`. -/
abbrev CellOver (I : Fin n → SimplexCategory) : Type u :=
  (cellular.{u} I).FullSubcategory

/-- The two-sided bar construction as a functor from `Δ` to the cellular objects over `[2]`. -/
def bar : DeltaN.{u} 1 ⥤ CellOver.{u} two :=
  (cellular.{u} two).lift barOver fun X _ => isCellularMap_barCell (X.shape 0)

end DeltaN

namespace NDelta

/-- The inclusion of the `k`-th axis into the nerve of the opposite of `Δⁿ`. -/
def incl (k : Fin n) : NDelta.{u} 1 ⟶ NDelta.{u} n :=
  nerveMap (DeltaN.incl.{u} k).op

/-- The nerve of the opposite of the category of cellular objects of `Δⁿ` over `I`. -/
abbrev cellOver (I : Fin n → SimplexCategory) : SSet.{u} :=
  nerve (DeltaN.CellOver.{u} I)ᵒᵖ

/-- The projection from the nerve of the opposite of the cellular objects over `I` to the
nerve of the opposite of `Δⁿ`. -/
def cellOverProj (I : Fin n → SimplexCategory) : cellOver.{u} I ⟶ NDelta.{u} n :=
  nerveMap ((DeltaN.cellular.{u} I).ι ⋙ Over.forget (DeltaN.of.{u} I)).op

/-- The two-sided bar construction as a map from the nerve of the opposite of `Δ` to the nerve
of the opposite of the cellular objects over `[2]`. -/
def bar : NDelta.{u} 1 ⟶ cellOver.{u} DeltaN.two :=
  nerveMap DeltaN.bar.{u}.op

/-- The edge of the nerve of the opposite of `Δ` from `[2]` to `[1]` given by the active
morphism `[1] ⟶ [2]`, whose functor is the tensor product. -/
def mulEdge : SSet.Edge (pt.{u} DeltaN.two) (corolla 1) :=
  nerve.edgeMk (Quiver.Hom.op
    (fun _ => SimplexCategory.δ 1 : DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two))

end NDelta

variable {C : SSet.{u}}

/-- A map `r : D ⟶ N(Δᵒᵖ)` *is the `k`-th underlying monoidal infinity-category* of
`p : C ⟶ N((Δⁿ)ᵒᵖ)` if `p` is an infinity-category with `n` compatible tensor products and `r`
is a pullback of `p` along the inclusion of the `k`-th axis, the map `N(Δᵒᵖ) ⟶ N((Δⁿ)ᵒᵖ)` that
puts an object of the simplex category in the place `k` and `[1]` in the other places.  So the
fibre of `r` over `[m]` is the fibre of `p` over `([1], …, [m], …, [1])`, and the tensor
product of `r` is the `k`-th tensor product of `p`.

Convention: a predicate on maps to the base, satisfied by every pullback of p along the inclusion of the axis, so that no pullback is chosen; any two such maps are isomorphic over the base. It is false when p does not have n compatible tensor products.

See more: haugseng-higher-morita p.62 -/
def IsUnderlyingMonoidal (p : C ⟶ NDelta.{u} n) (k : Fin n) {D : SSet.{u}}
    (r : D ⟶ NDelta.{u} 1) : Prop :=
  IsDeltaMonoidal n p ∧ ∃ t : D ⟶ C, IsPullback t r p (NDelta.incl.{u} k)

/-- A map `G` from the underlying infinity-category of `p : C ⟶ N(Δᵒᵖ)` to itself is a
*tensor product of the maps `A` and `B`* if `G = L ≫ T` where `T`, from the fibre over `[2]`
to the underlying infinity-category, is a functor associated to the edge given by the active
morphism `[1] ⟶ [2]`, and `L` is a map from the underlying infinity-category to the fibre
over `[2]` whose two coordinates, taken with functors associated to the edges of the two cells
of `[2]`, are naturally equivalent to `A` for the cell `{0, 1}` and to `B` for the cell
`{1, 2}`.  So `G` sends an object `x` to the tensor product of `A x` on the left and `B x` on
the right. -/
def IsBinaryTensor (p : C ⟶ NDelta.{u} 1)
    (A B G : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p) : Prop :=
  ∃ (F : Fin 2 → ((fibre p (NDelta.pt DeltaN.two) : SSet.{u}) ⟶ deltaUnderlying 1 p))
    (T : (fibre p (NDelta.pt DeltaN.two) : SSet.{u}) ⟶ deltaUnderlying 1 p)
    (L : (deltaUnderlying 1 p : SSet.{u}) ⟶ fibre p (NDelta.pt DeltaN.two)),
    (∀ i, IsAssociatedFunctor p (NDelta.cellEdge DeltaN.two fun _ => i) (F i)) ∧
      IsAssociatedFunctor p NDelta.mulEdge T ∧ G = L ≫ T ∧
        AreNaturallyEquivalent (L ≫ F 0) A ∧ AreNaturallyEquivalent (L ≫ F 1) B

/-- A map `p : C ⟶ N(Δᵒᵖ)` *has good relative tensor products* if it is a monoidal
infinity-category and for every algebra `A` over the cellular objects over `[2]`, that is for
every pair of bimodules over a common algebra, every simplicial object `d` of the underlying
infinity-category obtained from the two-sided bar construction of `A` by an active pushforward
has a colimit, and every functor given by tensoring with an object on the right or on the left
carries each colimit cocone under `d` to a colimit cocone.

Convention: Haugseng's notion by his Lemma 4.19, equivalent there to his definition: colimits of two-sided bar constructions only, modules being the case of trivial outer algebras. Lurie's goodness (small sifted colimits, preserved by ⊗) is stronger and is not asked. False if p is not monoidal.

See more: haugseng-higher-morita p.36 -/
def HasGoodRelativeTensorProducts (p : C ⟶ NDelta.{u} 1) : Prop :=
  IsDeltaMonoidal 1 p ∧ ∀ (A : NDelta.cellOver.{u} DeltaN.two ⟶ C)
    (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C),
    IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p A → IsActivePushforward p G →
      ι₀ ≫ G = NDelta.bar ≫ A → ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι →
        (∃ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u}))
          (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌), ι₀ ≫ h = d ∧ IsColimitCocone h x) ∧
          ∀ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u}))
            (x y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
            (T : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p),
            ι₀ ≫ h = d → IsColimitCocone h x →
              IsBinaryTensor p (𝟙 _) (const y) T ∨ IsBinaryTensor p (const y) (𝟙 _) T →
                IsColimitCocone (h ≫ T) (T.app _ x)

end InfinityCat
