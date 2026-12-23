import Canon.HigherCat.SegalCondition
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Canon.AlgebraicTopology.LoopSpace.Recognition.Sanity
import Canon.Lemmas.Topology.DeltaGeneratedWeakEquiv

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite
open scoped unitInterval

section

variable {A' A B : Type u} [TopologicalSpace A'] [TopologicalSpace A] [TopologicalSpace B]

/-- A map `g` is a weak homotopy equivalence as soon as its composite with a surjective weak
homotopy equivalence is one. -/
theorem isWeakHomotopyEquiv_of_comp_surjective {g : C(A, B)} {c : C(A', A)}
    (hc : c.IsWeakHomotopyEquiv) (hs : Function.Surjective c)
    (h : (g.comp c).IsWeakHomotopyEquiv) : g.IsWeakHomotopyEquiv := by
  rw [WeakHomotopyEquivSanity.iff_bijective] at hc h ⊢
  refine ⟨?_, fun n x => ?_⟩
  · have h₀ := h.1
    rw [WeakHomotopyEquivSanity.zerothHomotopyMap_comp] at h₀
    exact (Function.Bijective.of_comp_iff _ hc.1).1 h₀
  · obtain ⟨a, rfl⟩ := hs x
    have h₁ := h.2 n a
    rw [WeakHomotopyEquivSanity.homotopyGroupMap_comp] at h₁
    exact (Function.Bijective.of_comp_iff _ (hc.2 n a)).1 h₁

/-- The Δ-generated replacement of a continuous map is a weak equivalence of Δ-generated spaces
exactly when the map is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_toDeltaGenerated_map_iff (f : C(A, B)) :
    DeltaGenerated.weakHomotopyEquivalences
        (TopCat.toDeltaGenerated.map (TopCat.ofHom f)) ↔ f.IsWeakHomotopyEquiv := by
  have e : (DeltaGeneratedSpace.counitMap B).comp
      (TopCat.toDeltaGenerated.map (TopCat.ofHom f)).hom.hom =
        f.comp (DeltaGeneratedSpace.counitMap A) := rfl
  constructor
  · intro h
    have h' : ((TopCat.toDeltaGenerated.map (TopCat.ofHom f)).hom.hom).IsWeakHomotopyEquiv := h
    have h₂ := WeakHomotopyEquivSanity.comp
      (DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap (Y := B)) h'
    rw [e] at h₂
    exact isWeakHomotopyEquiv_of_comp_surjective
      (DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap (Y := A))
      Topology.WithGeneratedByTopology.equiv.surjective h₂
  · intro h
    have h₂ := WeakHomotopyEquivSanity.comp h
      (DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap (Y := A))
    rw [← e] at h₂
    exact WeakHomotopyEquivSanity.of_comp_left
      (DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap (Y := B)) h₂

end

variable (X : SimplicialObject TopCat.{u})

/-- The space of chains, with the target and the source of an arrow written as the faces `d₀`
and `d₁`. -/
def chainSpaceFaceHomeomorph (m : ℕ) :
    SatisfiesSegalCondition.ChainSpace X m ≃ₜ
      {e : (Fin (m + 1) → X _⦋1⦌) × (Fin m → C(I, X _⦋0⦌)) //
        ∀ i : Fin m, e.2 i 0 = X.δ 0 (e.1 i.castSucc) ∧ e.2 i 1 = X.δ 1 (e.1 i.succ)} :=
  Homeomorph.subtype (Homeomorph.refl _) fun c => by
    have h₀ : ∀ f : X _⦋1⦌, SatisfiesSegalCondition.target X f = X.δ 0 f := fun f =>
      congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => (X.map g.op).hom f)
        SimplexCategory.δ_zero_eq_const.symm
    have h₁ : ∀ f : X _⦋1⦌, SatisfiesSegalCondition.source X f = X.δ 1 f := fun f =>
      congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => (X.map g.op).hom f)
        SimplexCategory.δ_one_eq_const.symm
    exact forall_congr' fun i => by rw [h₀, h₁]; rfl

theorem chainSpaceFaceHomeomorph_comp_segalMap (m : ℕ) :
    ((chainSpaceFaceHomeomorph X m : C(_, _)).comp (SatisfiesSegalCondition.segalMap X m)) =
      X.homotopySegalMap m := by
  refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  refine congrArg (ContinuousMap.const I) ?_
  change (X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i.succ.castSucc).op).hom x =
    (X.map (SimplexCategory.δ 0).op).hom ((X.map (SimplexCategory.mkOfSucc i.castSucc).op).hom x)
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, SimplexCategory.δ_zero_mkOfSucc,
    Fin.succ_castSucc]

/-- The Segal map of level `m + 1` is a weak homotopy equivalence exactly when the Δ-generated
replacement of `X.homotopySegalMap m` is a weak equivalence of Δ-generated spaces. -/
theorem isWeakHomotopyEquiv_segalMap_iff (m : ℕ) :
    (SatisfiesSegalCondition.segalMap X m).IsWeakHomotopyEquiv ↔
      DeltaGenerated.weakHomotopyEquivalences
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.homotopySegalMap m))) := by
  rw [weakHomotopyEquivalences_toDeltaGenerated_map_iff, ← chainSpaceFaceHomeomorph_comp_segalMap]
  exact ⟨fun h => WeakHomotopyEquivSanity.comp (WeakHomotopyEquivSanity.homeomorph _) h,
    fun h => WeakHomotopyEquivSanity.of_comp_left (WeakHomotopyEquivSanity.homeomorph _) h⟩

end HigherCat
