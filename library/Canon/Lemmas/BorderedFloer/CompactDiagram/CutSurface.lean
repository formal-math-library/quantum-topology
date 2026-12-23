/-
Pieces of a surface charted on the complex plane, cut out by regular inequalities.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.RegularCut
import Canon.Manifold.ModelChangeEuclidean

/-!
# Cutting a surface charted on the complex plane

A subset of a smooth surface charted on `ℂ` which near each of its points is everything or the set
where a regular function is nonnegative is a surface with boundary.

## Main results

* `BorderedFloer.exists_cutSurface`: the surface with boundary and its inclusion.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer

/-- A smooth surface charted on `ℂ` is diffeomorphic to one charted on the half-plane, which has no
boundary. -/
theorem exists_diffeomorph_halfSpace (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ X] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M) (_ : BoundarylessManifold (𝓡∂ 2) M),
      Nonempty (X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡∂ 2⟯ M) := by
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ x : X, chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ X h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' X h
  exact ⟨Manifold.OverHalfSpace 2 (Manifold.ModelChange ψ X h), inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨(Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' X h).trans
      (Manifold.OverHalfSpace.diffeomorph 2 _ ∞)⟩⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]

/-- **Cutting a surface charted on the complex plane.** -/
theorem exists_cutSurface {K : Set X}
    (hK : ∀ x ∈ K, K ∈ 𝓝 x ∨ ∃ (h : X → ℝ) (O : Set X), O ∈ 𝓝 x ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h O ∧ h x = 0 ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h x ≠ 0 ∧
      ∀ y ∈ O, y ∈ K ↔ 0 ≤ h y) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (Φ : S → X), IsEmbedding Φ ∧ range Φ = K ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Φ ∧ (∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x)) ∧
      (∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔ K ∉ 𝓝 (Φ x)) ∧
      ∀ {E' H' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
        {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y] {f : Y → S}
        {s : Set Y} {y : Y}, ContMDiffWithinAt J 𝓘(ℝ, ℂ) ∞ (Φ ∘ f) s y →
          ContMDiffWithinAt J (𝓡∂ 2) ∞ f s y := by
  obtain ⟨M, _, _, _, _, ⟨d⟩⟩ := exists_diffeomorph_halfSpace X
  have hd : ∀ x, d.symm (d x) = x := d.symm_apply_apply
  have hd' : ∀ y, d (d.symm y) = y := d.apply_symm_apply
  have hn : ∀ y, d.symm ⁻¹' K ∈ 𝓝 y ↔ K ∈ 𝓝 (d.symm y) := fun y =>
    ⟨fun h => by
      have h1 := (d.continuous.continuousAt (x := d.symm y)).preimage_mem_nhds ((hd' y).symm ▸ h)
      rwa [← preimage_comp, show d.symm ∘ d = id from funext hd, preimage_id] at h1,
      fun h => d.symm.continuous.continuousAt.preimage_mem_nhds h⟩
  have hbij : ∀ y, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) d.symm y) := fun y =>
    (d.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective
  obtain ⟨_, _, hv, hvb, hb, hlift⟩ := Manifold.exists_manifold_cut (K := d.symm ⁻¹' K)
      fun y hy => by
    refine (hK _ hy).imp (hn y).2 ?_
    rintro ⟨h, O, hO, hh, h0, hne, hmem⟩
    refine ⟨BoundarylessManifold.isInteriorPoint, h ∘ d.symm, d.symm ⁻¹' O,
      d.symm.continuous.continuousAt.preimage_mem_nhds hO,
      hh.comp d.symm.contMDiff.contMDiffOn (mapsTo_preimage _ _), h0, fun h1 => hne ?_,
      fun z hz => hmem _ hz⟩
    rw [mfderiv_comp y ((hh.contMDiffAt hO).mdifferentiableAt (by simp))
      (d.symm.contMDiff.mdifferentiable (by simp) y)] at h1
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (hbij y).2 v
    exact DFunLike.congr_fun h1 w
  refine ⟨d.symm ⁻¹' K, inferInstance, inferInstance, inferInstance, d.symm ∘ Subtype.val,
    d.symm.toHomeomorph.isEmbedding.comp .subtypeVal, ?_, d.symm.contMDiff.comp hv, fun x => ?_,
    fun x => ?_, fun {E' H' Y} _ _ _ J _ _ f s y hf => hlift ?_⟩
  · rw [range_comp, Subtype.range_coe]
    exact image_preimage_eq _ d.symm.surjective
  · rw [mfderiv_comp x (d.symm.contMDiff.mdifferentiable (by simp) _)
      (hv.mdifferentiable (by simp) x)]
    exact (hbij _).comp (hvb x)
  · rw [hb, hn, or_iff_right]
    · rfl
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        BoundarylessManifold.isInteriorPoint
  · refine ((d.contMDiff _).comp_contMDiffWithinAt y hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (hd' _).symm) (hd' _).symm

end BorderedFloer
