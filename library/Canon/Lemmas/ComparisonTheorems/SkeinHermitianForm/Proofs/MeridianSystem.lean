/-
Systems of meridians of the first handlebody of a Heegaard splitting along any surface.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.MeridianSystem
import Canon.Lemmas.FurtherNotions.QuantumAction.ClosedSurface
import Canon.Lemmas.WRT.SplittingTransport

/-!
# Systems of meridians on any copy of the surface

A splitting along any surface is carried to one along a copy of it charted over the plane, and
systems of meridians correspond.

## Main result

* `ComparisonTheorems.SkeinHermitianForm.exists_isMeridianSystem`: every splitting has a system of
  meridians.
-/

open Set Metric WRT
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {G₁ : Type*} [TopologicalSpace G₁] {J' : ModelWithCorners ℝ E₁ G₁}
  {F' : Type*} [TopologicalSpace F'] [T2Space F'] [ChartedSpace G₁ F'] [IsManifold J' ∞ F']
  {oF' : Manifold.Orientation J' F'} {s : HeegaardSplitting oF g} {t : HeegaardSplitting oF' g}

/-- Systems of meridians of the same splitting along two copies of the surface correspond. -/
theorem isMeridianSystem_image (e : F ≃ₘ^∞⟮J, J'⟯ F') (hl : t.lower = s.lower)
    (hb : ∀ q, t.bicollar (e q.1, q.2) = s.bicollar q) {γ : Fin g → Set F}
    (h : s.IsMeridianSystem γ) : t.IsMeridianSystem fun i => e '' γ i := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun i => ?_, fun i j hij => (disjoint_image_iff e.injective).2 (h₂ hij), ?_, fun i => ?_⟩
  · obtain ⟨δ, hδ, hi, hd, hr⟩ := h₁ i
    refine ⟨e ∘ δ, e.contMDiff.comp hδ, e.injective.comp hi, fun z => ?_,
      (range_comp e δ).trans (congrArg (e '' ·) hr)⟩
    rw [mfderiv_comp z (e.mdifferentiable (by simp) _) (hδ.mdifferentiable (by simp) z)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hd z)
  · rw [← image_iUnion, ← image_compl_eq (f := e) e.bijective]
    exact h₃.image e e.continuous.continuousOn
  · obtain ⟨D, hD, hDu, hDi, hDr⟩ := h₄ i
    refine ⟨D, hD, fun w hw => ?_, hDi, ?_⟩
    · rw [t.mem_upper_iff, hl, ← s.mem_upper_iff]
      exact hDu w hw
    · rw [hDr, image_image]
      exact image_congr fun x _ => (hb (x, 0)).symm

variable (s) in
omit [T2Space F] in
/-- A splitting along a copy of the surface charted over the plane. -/
theorem exists_planarSplitting : ∃ (S : BordismB.ClosedOrientedManifold 2)
    (e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier) (t : HeegaardSplitting S.orientation g),
      oF.Preserves S.orientation e ∧ t.lower = s.lower ∧ t.orientation = s.orientation ∧
      ∀ q, t.bicollar (e q.1, q.2) = s.bicollar q := by
  obtain ⟨S, e, he⟩ := s.exists_closedOrientedManifold
  obtain ⟨t, hl, ho, hb⟩ := s.exists_splitting_of_diffeomorph e.symm he.diffeomorph_symm
  exact ⟨S, e, t, he, hl, ho, fun q => by rw [hb, e.symm_apply_apply]⟩

variable (s) in
/-- Every splitting has a system of meridians. -/
theorem exists_isMeridianSystem : ∃ γ, s.IsMeridianSystem γ := by
  obtain ⟨S, e, t, -, hl, -, hb⟩ := exists_planarSplitting s
  obtain ⟨γ, hγ⟩ := t.exists_isMeridianSystem
  exact ⟨_, isMeridianSystem_image e.symm hl.symm
    (fun q => by rw [← hb, e.apply_symm_apply]) hγ⟩

end ComparisonTheorems.SkeinHermitianForm

end
