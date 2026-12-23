/-
The index of a realised operator in terms of good unknowns and right-hand sides.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# The index of a realised operator

A map of good unknowns that is realised by a Fredholm operator has the kernel and the cokernel of
this operator.

## Main results

* `FloerAnalysis.Orientation.Realisation.index_eq`: the two indices are equal.
* `FloerAnalysis.Orientation.Realisation.exists_functional_eq`: functionals on good right-hand sides
  that kill the range are continuous.
-/

open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)
  {D : U → T} {L : W →L[ℝ] E} {D₀ : U0 →ₗ[ℝ] T0}

/-- The good solutions are the solutions. -/
theorem exists_kerEquiv (hR : R.Realises D L) (hD : ∀ u, (D₀ u : T) = D u) :
    Nonempty (D₀.ker ≃ₗ[ℝ] L.ker) := by
  have hc (u : U0) : L (R.emb u) = R.tgt (D₀ u) :=
    (hR.comm u).trans (congrArg R.tgt (Subtype.ext (hD u).symm))
  let f : D₀.ker →ₗ[ℝ] L.ker := (R.emb ∘ₗ D₀.ker.subtype).codRestrict _ fun u => by
    change L (R.emb u) = 0
    rw [hc, u.2, map_zero]
  refine ⟨.ofBijective f ⟨fun u u' h => ?_, fun w => ?_⟩⟩
  · exact Subtype.ext (R.emb_injective (congrArg Subtype.val h))
  · obtain ⟨u, hu⟩ := hR.regular w 0 (by rw [map_zero]; exact w.2)
    refine ⟨⟨u, R.tgt_injective ?_⟩, Subtype.ext hu⟩
    rw [← hc, hu, map_zero]
    exact w.2

/-- The good right-hand sides up to the range are all right-hand sides up to the range. -/
theorem exists_cokerEquiv (hR : R.Realises D L) (hL : IsFredholm L) (hD : ∀ u, (D₀ u : T) = D u) :
    ∃ e : (T0 ⧸ D₀.range) ≃ₗ[ℝ] (E ⧸ L.range), ∀ f, e (D₀.range.mkQ f) = L.range.mkQ (R.tgt f) := by
  have hc (u : U0) : L (R.emb u) = R.tgt (D₀ u) :=
    (hR.comm u).trans (congrArg R.tgt (Subtype.ext (hD u).symm))
  have := hL.finite_coker
  have := hL.isClosed_range
  let g : (T0 ⧸ D₀.range) →ₗ[ℝ] (E ⧸ L.range) := D₀.range.mapQ L.range R.tgt (by
    rintro _ ⟨u, rfl⟩
    exact ⟨R.emb u, hc u⟩)
  refine ⟨.ofBijective g ⟨(injective_iff_map_eq_zero g).2 fun f => ?_, ?_⟩, fun f => rfl⟩
  · obtain ⟨f, rfl⟩ := D₀.range.mkQ_surjective f
    intro h
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨u, rfl⟩ := hR.regular w f hw
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, R.tgt_injective ((hc u).symm.trans hw)⟩
  · have h1 : DenseRange (L.range.mkQ ∘ₗ R.tgt) :=
      (Submodule.Quotient.mk_surjective L.range).denseRange.comp R.denseRange_tgt continuous_quot_mk
    have h2 := (LinearMap.range (L.range.mkQ ∘ₗ R.tgt)).closed_of_finiteDimensional
    intro z
    obtain ⟨f, hf⟩ : z ∈ LinearMap.range (L.range.mkQ ∘ₗ R.tgt) :=
      (h2.closure_subset_iff.2 le_rfl) (by simpa [LinearMap.coe_range] using h1 z)
    exact ⟨D₀.range.mkQ f, hf⟩

/-- **The index of a realised operator** is the index of the map of good unknowns. -/
theorem index_eq (hR : R.Realises D L) (hL : IsFredholm L) (hD : ∀ u, (D₀ u : T) = D u) :
    L.toLinearMap.index = D₀.index := by
  obtain ⟨e⟩ := R.exists_kerEquiv hR hD
  obtain ⟨e', -⟩ := R.exists_cokerEquiv hR hL hD
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, e.finrank_eq, e'.finrank_eq]

/-- A functional on good right-hand sides that kills the range is continuous. -/
theorem exists_functional_eq (hR : R.Realises D L) (hL : IsFredholm L)
    (hD : ∀ u, (D₀ u : T) = D u) {φ : T0 →ₗ[ℝ] ℝ} (hφ : ∀ u, φ (D₀ u) = 0) :
    ∃ ℓ : E →L[ℝ] ℝ, ∀ f, ℓ (R.tgt f) = φ f := by
  obtain ⟨e, he⟩ := R.exists_cokerEquiv hR hL hD
  have := hL.finite_coker
  have := hL.isClosed_range
  let ψ : (E ⧸ L.range) →ₗ[ℝ] ℝ := D₀.range.liftQ φ (by
    rintro _ ⟨u, rfl⟩
    exact hφ u) ∘ₗ e.symm.toLinearMap
  refine ⟨⟨ψ ∘ₗ L.range.mkQ, (LinearMap.continuous_of_finiteDimensional ψ).comp
    continuous_quot_mk⟩, fun f => ?_⟩
  change ψ (L.range.mkQ (R.tgt f)) = φ f
  rw [← he]
  simp [ψ]

end FloerAnalysis.Orientation.Realisation
