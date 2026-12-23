import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.LoopCells
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Loops
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.MoritaLoops

/-!
# Following the objects of loops along equivalences

An equivalence from a simplicial space to a fibrant one, of which one knows the objects to which
the objects of the source go, can be moved along levelwise weak equivalences in both directions.
In this way the loops of the composite algebras are compared with a quasicategory so that the
object of a loop is read off from its cell.

## Main results

* `HigherBord.IsTracked`, `HigherBord.IsTracked.precomp`, `HigherBord.IsTracked.postcomp`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (objMap)
open Canon (IsLevelwiseWeakEquivalence mapSpace)

namespace HigherBord

section Tracked

variable {E : Type v} {N T T' : NUpleSimplicialSpace.{u} 1} {κ : E → N.Obj}

/-- A levelwise weak equivalence to `N` sends every object `t`, up to a path, to the object `κ x`
for some `x` related to `t`. -/
def IsTracked (κ : E → N.Obj) (R : T.Obj → E → Prop) : Prop :=
  ∃ f : T ⟶ N, IsLevelwiseWeakEquivalence f ∧
    ∀ t, ∃ x, R t x ∧ SSet.π₀.mk (objMap f t) = SSet.π₀.mk (κ x)

/-- Tracked objects can be pulled back along a levelwise weak equivalence. -/
theorem IsTracked.precomp {R : T.Obj → E → Prop} (h : IsTracked κ R) {s : T' ⟶ T}
    (hs : IsLevelwiseWeakEquivalence s) {R' : T'.Obj → E → Prop}
    (hR : ∀ t x, R (objMap s t) x → R' t x) : IsTracked κ R' := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨s ≫ f, fun K => (hs K).comp (hf K), fun t => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h (objMap s t)
  exact ⟨x, hR t x hx, hx'⟩

/-- A levelwise weak equivalence to a fibrant space extends along one. -/
theorem exists_extension_objMap (hN : Canon.IsInjectivelyFibrant N) {s : T ⟶ T'}
    (hs : IsLevelwiseWeakEquivalence s) {f : T ⟶ N} (hf : IsLevelwiseWeakEquivalence f) :
    ∃ f' : T' ⟶ N, IsLevelwiseWeakEquivalence f' ∧
      ∀ t, SSet.π₀.mk (objMap f' (objMap s t)) = SSet.π₀.mk (objMap f t) := by
  obtain ⟨f', hf'⟩ := mapSpace.exists_comp_eq_of_levelwise hN hs f
  exact ⟨f', fun K => (Canon.IsWeakEquivalence.comp_iff_right (hs K)).1
      ((hf K).congr_isHomotopic (mapSpace.isHomotopic_app_of_π₀_eq hN hf' K).symm),
    fun t => (mapSpace.isHomotopic_app_of_π₀_eq hN hf' _).π₀_mk_eq t⟩

/-- Tracked objects can be pushed forward along a levelwise weak equivalence. -/
theorem IsTracked.postcomp {R : T.Obj → E → Prop} (h : IsTracked κ R)
    (hN : Canon.IsInjectivelyFibrant N) {s : T ⟶ T'} (hs : IsLevelwiseWeakEquivalence s)
    {R' : T'.Obj → E → Prop}
    (hR : ∀ t x t', R t x → SSet.π₀.mk (objMap s t) = SSet.π₀.mk t' → R' t' x) :
    IsTracked κ R' := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf', hc⟩ := exists_extension_objMap hN hs hf
  refine ⟨f', hf', fun t' => ?_⟩
  obtain ⟨c, hc'⟩ := (hs _).bijective_mapπ₀.2 (SSet.π₀.mk t')
  obtain ⟨t, rfl⟩ := c.mk_surjective
  obtain ⟨x, hx, hx'⟩ := h t
  refine ⟨x, hR t x t' hx hc', ?_⟩
  exact (π₀_mk_app_eq (f'.app _) hc').symm.trans ((hc t).trans hx')

end Tracked

end HigherBord
