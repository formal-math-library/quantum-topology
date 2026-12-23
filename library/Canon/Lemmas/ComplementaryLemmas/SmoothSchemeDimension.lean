import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.RingTheory.AffineDimension.BaseChange

/-!
# The dimension of a smooth scheme over a field

A non-empty scheme that is smooth of relative dimension `n` over a field has topological Krull
dimension `n`.

## Main results

* `ComplementaryLemmas.SmoothSchemeDimension.ringKrullDim_eq`: the dimension of a standard smooth algebra.
* `ComplementaryLemmas.SmoothSchemeDimension.topologicalKrullDim_eq`: the dimension of a smooth scheme.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace ComplementaryLemmas.SmoothSchemeDimension

/-- A non-zero algebra that is standard smooth of relative dimension `n` over a field has Krull
dimension `n`. -/
theorem ringKrullDim_eq (k : Type u) [Field k] (n : ℕ) {A : Type u} [CommRing A] [Algebra k A]
    [Nontrivial A] [Algebra.IsStandardSmoothOfRelativeDimension n k A] : ringKrullDim A = n := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k) (S := A)
  rw [← Algebra.FiniteType.ringKrullDim_baseChange k (AlgebraicClosure k) A]
  exact Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension (AlgebraicClosure k) n

/-- A non-empty scheme that is smooth of relative dimension `n` over a field has dimension `n`. -/
theorem topologicalKrullDim_eq {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (n : ℕ) [SmoothOfRelativeDimension n f] [hX : Nonempty X] : topologicalKrullDim X = n := by
  choose U hU V hV hx e hf using fun x ↦
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  have hdim (x : X) : topologicalKrullDim (V x) = n := by
    have htop : U x = ⊤ := top_le_iff.1 fun y _ ↦ Subsingleton.elim (f x) y ▸ e x (hx x)
    rw [(hV x).isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, V x)).trans ?_
    let E : k ≃+* Γ(Spec (CommRingCat.of k), U x) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).symm ≪≫ (Spec (CommRingCat.of k)).presheaf.mapIso
        (eqToIso htop).op).commRingCatIsoToRingEquiv
    let ψ : k →+* Γ(X, V x) := (f.appLE (U x) (V x) (e x)).hom.comp E.toRingHom
    let : Algebra k Γ(X, V x) := ψ.toAlgebra
    have : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X, V x) :=
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _ E (hf x)
    have : Nonempty (V x) := ⟨⟨x, hx x⟩⟩
    exact ringKrullDim_eq k n
  refine le_antisymm (topologicalKrullDim_le_of_isOpenEmbedding_cover
    (fun x ↦ ((↑) : V x → X)) (fun x ↦ (V x).2.isOpenEmbedding_subtypeVal)
    (fun y ↦ ⟨y, ⟨y, hx y⟩, rfl⟩) fun x ↦ (hdim x).le) ?_
  obtain ⟨x⟩ := hX
  exact (hdim x).ge.trans Topology.IsInducing.subtypeVal.topologicalKrullDim_le

end ComplementaryLemmas.SmoothSchemeDimension
