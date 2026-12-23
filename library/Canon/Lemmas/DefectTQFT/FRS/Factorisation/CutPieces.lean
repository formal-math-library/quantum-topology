/-
The pieces of a world sheet cut along a circle are local diffeomorphisms.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Extended
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.FRS.RoundCap
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryInverseOn
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The pieces of a cut world sheet

The rest of a world sheet cut along a circle and the caps, read on the round sphere, are local
diffeomorphisms onto open parts of the cut sheet.

## Main results

* `DefectTQFT.FRS.CircleCut.isLocalDiffeomorphAt_rest`,
  `DefectTQFT.FRS.CircleCut.isLocalDiffeomorphAt_cap`: the pieces.
-/

open CategoryTheory RibbonGraphB Set Function
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The inclusion of the sphere undoes the differential of the radial projection on vectors
tangent to the sphere. -/
theorem mfderiv_spacePoint_ofSpace {p v : ℝ × ℝ × ℝ} (hp : sqLength p = 1)
    (hv : p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) spacePoint (ofSpace p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p v) = v := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p :=
    (contMDiffAt_ofSpace (hp ▸ one_pos)).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p :=
    (contMDiffAt_spaceMap (hp ▸ one_pos)).mdifferentiableAt (by simp)
  have e : spacePoint ∘ ofSpace = coord ∘ spaceMap :=
    funext fun q => (congrArg spacePoint (toSheet.symm_apply_apply (ofSpace q))).symm
  refine (mfderiv_comp_apply p (contMDiff_spacePoint.mdifferentiable (by simp) _) hd v).symm.trans ?_
  rw [e]
  exact (mfderiv_comp_apply p (contMDiff_coord.mdifferentiable (by simp) _) hd' v).trans
    (mfderiv_coord_spaceMap hp hv)

/-- Two tangent vectors of the sphere, positive with their point. -/
theorem exists_det3_pos {p : ℝ × ℝ × ℝ} (hp : sqLength p = 1) : ∃ v w : ℝ × ℝ × ℝ,
    p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0 ∧
    p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0 ∧ 0 < det3 p v w := by
  have h1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp
  by_cases h : p.1 = 0 ∧ p.2.1 = 0
  · refine ⟨(1, 0, 0), (0, p.2.2, 0), by simp [h.1], by simp [h.2], ?_⟩
    simp [det3, h.1, h.2] at h1 ⊢
    rcases h1 with h1 | h1 <;> simp [h1]
  · refine ⟨(-p.2.1, p.1, 0), (-(p.1 * p.2.2), -(p.2.1 * p.2.2), p.1 ^ 2 + p.2.1 ^ 2),
      by ring, by ring, ?_⟩
    have hpos : 0 < p.1 ^ 2 + p.2.1 ^ 2 := by
      rcases not_and_or.1 h with h | h <;> positivity
    simp [det3]
    nlinarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

/-- The circle that is cut is closed. -/
theorem IsCircleCollar.isClosed_circle (hf : IsCircleCollar X f ε) :
    IsClosed (f '' equator) := by
  have hsub : equator ⊆ equatorialAnnulus ε := fun p hp =>
    ⟨hp.1, by rw [hp.2, abs_zero]; exact hf.width.1⟩
  have hcpt : IsCompact equator := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := 1)).subset fun p hp => ?_)
    · exact IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
        (isClosed_eq (by fun_prop) continuous_const)
    · obtain ⟨h1, -⟩ := hp
      have h1' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := h1
      simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
      refine ⟨?_, ?_, ?_⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;> nlinarith
  obtain ⟨O, -, hO, hs⟩ := hf.contMDiffOn
  exact (hcpt.image_of_continuousOn (hs.continuousOn.mono (hsub.trans hO))).isClosed

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ')

/-- The rest is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_rest (hf : IsCircleCollar X f ε) {x : X.carrier}
    (hx : x ∉ f '' equator) : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Y.rest x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_on hf.isClosed_circle.isOpen_compl hx
    (fun y hy => (Y.rest_smooth y hy).1) ?_ fun y hy hb => ((Y.rest_smooth y hy).2.2).2 hb
  obtain ⟨A, hA, -⟩ := (Y.rest_smooth x hx).2.1
  exact (funext hA : ⇑A = _) ▸ A.bijective

/-- The points of the sphere in a cap are a neighbourhood of each of them. -/
theorem eventually_mem_sphereCap (b : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap ε b) :
    ∀ᶠ y in 𝓝 (ofSpace p), spacePoint y ∈ sphereCap ε b := by
  have ho : IsOpen (spacePoint ⁻¹' {q | -ε < side b * q.2.2}) :=
    (isOpen_lt continuous_const (by fun_prop)).preimage contMDiff_spacePoint.continuous
  exact Filter.mem_of_superset
    (ho.mem_nhds (show -ε < side b * (spacePoint (ofSpace p)).2.2 by
      rw [spacePoint_ofSpace hp.1]; exact hp.2))
    fun y hy => ⟨sqLength_spacePoint y, hy⟩

/-- A cap is smooth where it is used, read on the round sphere. -/
theorem eventually_contMDiffAt_cap (b : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap ε b) :
    ∀ᶠ y in 𝓝 (ofSpace p), ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (Y.cap b ∘ spacePoint) y := by
  obtain ⟨O, hO, hOsub, hs⟩ := Y.cap_smooth b
  exact (eventually_mem_sphereCap b hp).mono fun y hy =>
    (hs.contMDiffAt (hO.mem_nhds (hOsub hy))).comp y contMDiff_spacePoint.contMDiffAt

/-- The differential of a cap on the sphere. -/
theorem mfderiv_cap (b : Bool) {p v : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap ε b)
    (hv : p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0) :
    (mfderiv (𝓡 2) (𝓡∂ 2) (Y.cap b ∘ spacePoint) (ofSpace p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p v) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap b) p v := by
  obtain ⟨O, hO, hOsub, hs⟩ := Y.cap_smooth b
  refine (mfderiv_comp_apply (ofSpace p) ?_
    (contMDiff_spacePoint.mdifferentiable (by simp) _) _).trans ?_
  · rw [spacePoint_ofSpace hp.1]
    exact (hs.contMDiffAt (hO.mem_nhds (hOsub hp))).mdifferentiableAt (by simp)
  · rw [mfderiv_spacePoint_ofSpace hp.1 hv, spacePoint_ofSpace hp.1]

/-- A cap, read on the round sphere, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cap (b : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap ε b) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (Y.cap b ∘ spacePoint) (ofSpace p) := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Y.eventually_contMDiffAt_cap b hp) ?_
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (Y.cap b ∘ spacePoint) (ofSpace p)
  obtain ⟨v, w, hv, hw, hdet⟩ := exists_det3_pos (show sqLength p = 1 from hp.1)
  obtain ⟨β, hβ, -⟩ := (Y.cap_positive b p hp).2 v w hv hw hdet
  have hsub : Submodule.span ℝ (range β) ≤
      (L.toLinearMap.range : Submodule ℝ (TangentSpace (𝓡∂ 2) (Y.cap b p))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    rw [hβ]
    generalize Fin.cast _ l = l'
    fin_cases l'
    exacts [⟨_, Y.mfderiv_cap b hp hv⟩, ⟨_, Y.mfderiv_cap b hp hw⟩]
  have hsurj : Surjective L := fun y => by
    obtain ⟨z, hz⟩ := hsub (β.mem_span (show TangentSpace (𝓡∂ 2) (Y.cap b p) from y))
    exact ⟨z, hz⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).2 hsurj, hsurj⟩

end CircleCut

end DefectTQFT.FRS

end
