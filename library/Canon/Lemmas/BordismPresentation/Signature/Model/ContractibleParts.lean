/-
Spaces whose parts are contractible have no first cohomology.
-/
import Canon.Bordism.SignatureCircle
import Canon.Lemmas.BordismPresentation.Signature.Model.Good
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.TotallyDisconnected
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Mathlib.Analysis.Convex.Contractible

/-!
# Spaces with contractible parts

The bounding surface of a tensor power of the circle is a union of discs.  Such a surface, and
the cylinder over it, is homotopy equivalent to a discrete space, so that no class of degree one
of the cylinder restricts to its boundary: signature weights add along it.

## Main definitions

* `BordismPresentation.Signature.HasContractibleParts S`.

## Main results

* `HasContractibleParts.of_isDiscBounded`: the bounding surface of the circle object.
-/

open Set Function Topology AlgebraicTopology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

/-- The space is split by a continuous map to a discrete space into contractible parts. -/
def HasContractibleParts (S : Type) [TopologicalSpace S] : Prop :=
  ∃ (J : Type) (_ : TopologicalSpace J) (_ : DiscreteTopology J) (ℓ : S → J),
    Continuous ℓ ∧ ∀ j, ContractibleSpace (ℓ ⁻¹' {j})

namespace HasContractibleParts

variable {S T X : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace X]

/-- A contractible space has one part. -/
theorem of_contractibleSpace [ContractibleSpace S] : HasContractibleParts S :=
  ⟨PUnit, ⊥, discreteTopology_bot _, fun _ => .unit, continuous_const, fun _ =>
    ((Homeomorph.setCongr (by ext; simp)).trans (Homeomorph.Set.univ S)).contractibleSpace⟩

/-- An empty space has no parts. -/
theorem of_isEmpty [IsEmpty S] : HasContractibleParts S :=
  ⟨PEmpty, ⊥, discreteTopology_bot _, isEmptyElim, continuous_of_discreteTopology, isEmptyElim⟩

/-- Having contractible parts is invariant under homeomorphisms. -/
theorem of_homeomorph (h : HasContractibleParts S) (e : T ≃ₜ S) : HasContractibleParts T := by
  obtain ⟨J, _, _, ℓ, hℓ, hfib⟩ := h
  exact ⟨J, _, inferInstance, ℓ ∘ e, hℓ.comp e.continuous, fun j =>
    have := hfib j
    (e.sets (s := e ⁻¹' (ℓ ⁻¹' {j})) (t := ℓ ⁻¹' {j}) rfl).contractibleSpace⟩

/-- A disjoint union of two spaces with contractible parts has contractible parts. -/
theorem of_disjointUnion (hS : HasContractibleParts S) (hT : HasContractibleParts T)
    {e : S → X} {e' : T → X} (he : IsClosedEmbedding e) (he' : IsClosedEmbedding e')
    (hc : IsCompl (range e) (range e')) : HasContractibleParts X := by
  obtain ⟨J, _, _, ℓ, hℓ, hfib⟩ := hS
  obtain ⟨K, _, _, m, hm, hfib'⟩ := hT
  obtain ⟨w, hw, hwe, hwe'⟩ := exists_continuous_of_images (b := id) he he' continuous_id
    (fun x => hc.sup_eq_top.ge (mem_univ x)) (u := fun p => (Sum.inl (ℓ p) : J ⊕ K))
    (v := fun q => Sum.inr (m q)) (continuous_inl.comp hℓ) (continuous_inr.comp hm)
    fun p q hpq => (disjoint_left.1 hc.disjoint ⟨p, rfl⟩ ⟨q, hpq.symm⟩).elim
  refine ⟨J ⊕ K, _, inferInstance, w, hw, fun j => ?_⟩
  have hfib_eq : ∀ x, w x = j →
      (∃ p, x = e p ∧ Sum.inl (ℓ p) = j) ∨ ∃ q, x = e' q ∧ Sum.inr (m q) = j := fun x hx => by
    rcases hc.sup_eq_top.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    exacts [Or.inl ⟨p, rfl, (hwe _ p rfl).symm.trans hx⟩,
      Or.inr ⟨q, rfl, (hwe' _ q rfl).symm.trans hx⟩]
  cases j with
  | inl j =>
    have := hfib j
    have h : w ⁻¹' {Sum.inl j} = e '' (ℓ ⁻¹' {j}) := by
      ext x
      constructor
      · intro hx
        rcases hfib_eq x hx with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
        exacts [⟨p, Sum.inl_injective hp, rfl⟩, (Sum.inr_ne_inl hq).elim]
      · rintro ⟨p, hp, rfl⟩
        exact (hwe _ p rfl).trans (congrArg Sum.inl hp)
    exact ((Homeomorph.setCongr h).trans (he.isEmbedding.homeomorphImage _).symm).contractibleSpace
  | inr k =>
    have := hfib' k
    have h : w ⁻¹' {Sum.inr k} = e' '' (m ⁻¹' {k}) := by
      ext x
      constructor
      · intro hx
        rcases hfib_eq x hx with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
        exacts [(Sum.inl_ne_inr hp).elim, ⟨q, Sum.inr_injective hq, rfl⟩]
      · rintro ⟨q, hq, rfl⟩
        exact (hwe' _ q rfl).trans (congrArg Sum.inr hq)
    exact ((Homeomorph.setCongr h).trans (he'.isEmbedding.homeomorphImage _).symm).contractibleSpace

/-- A space with contractible parts has no cohomology in positive degrees. -/
theorem subsingleton_singularCohomologyB (h : HasContractibleParts S) {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (singularCohomologyB ℝ S ℝ n) := by
  obtain ⟨J, _, _, ℓ, hℓ, hfib⟩ := h
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_contractibleSpace_fibres hℓ hfib
  have := subsingleton_singularCohomology_of_totallyDisconnectedSpace ℝ J ℝ hn
  exact (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ n e).symm.toEquiv.subsingleton

/-- A bounding surface which is a disc has one part. -/
theorem of_isDiscBounded {A : CSig.Obj}
    (h : Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid.IsDiscBounded A) :
    HasContractibleParts A.bounding.carrier := by
  obtain ⟨e⟩ := h
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact (of_contractibleSpace (S := Metric.closedBall (0 : ℂ) 1)).of_homeomorph e

end HasContractibleParts

end BordismPresentation.Signature
