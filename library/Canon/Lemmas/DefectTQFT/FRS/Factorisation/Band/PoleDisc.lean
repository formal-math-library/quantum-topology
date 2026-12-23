/-
A disc at a pole of a cut sheet in the polar coordinates of its half-disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapPolarMap
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Implant
import Canon.Lemmas.DefectTQFT.FRS.Net.Boundary
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.Manifold.InjOnPart
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# A half disc at a pole

In the coordinates of twice the distance from the circle and the angle a half-disc contains the
half disc of a chart around its pole which reaches along the circle nearly to the diameter; a set
which meets the half-disc only in the boundary is a star of two straight rays there.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_poleDisc`: the disc.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Metric
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open FlatDisc
open Net (Plane Disc lineAngles)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- The polar points of angles in the half turn lie in the half-disc. -/
theorem capPolarMap_mem_capRegion (b : Bool) {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1)
    (hφ : p.2 ∈ Icc 0 π) : Y.capPolarMap b p ∈ Y.capRegion 0 b := by
  refine mem_image_of_mem _
    ⟨capPolar_mem_disc b _ ⟨by linarith [hp.2], by linarith [hp.1]⟩, ?_⟩
  rw [side_mul_capPolar_snd, neg_zero]
  exact mul_nonneg (by linarith [hp.2]) (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)

/-- **A half disc at the pole**, in twice the distance from the circle and the angle. -/
theorem exists_poleDisc (hε : ε ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    ∃ W : Disc Y.sheet.carrier, W.centre = !₂[0, π / 2] ∧ W.radius = π / 2 - 1 / 200 ∧
      W.carrier ⊆ Y.capRegion 0 b ∧ W.centrePt = Y.cap b (0, side b) ∧
      W.openPart ∈ 𝓝 (Y.cap b (0, side b)) ∧
      ∀ z ∈ closedBall W.centre W.radius ∩ Net.upper,
        W.coord.symm z = Y.capPolarMap b (z 0 / 2, z 1) := by
  set s : Set (EuclideanHalfSpace 2) := {z | z.1 0 < 19 / 10 ∧ z.1 1 ∈ Ioo 0 π} with hs
  set T : EuclideanHalfSpace 2 → ℝ × ℝ := fun z => (z.1 0 / 2, z.1 1) with hT
  set g : EuclideanHalfSpace 2 → Y.sheet.carrier := Y.capPolarMap b ∘ T with hg
  have hso : IsOpen s :=
    (isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) continuous_const).inter
      (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))
  have hmem : ∀ z ∈ s, T z ∈ capStrip ε := fun z hz =>
    ⟨⟨by have := z.2; simp only [hT]; linarith, by simp only [hT]; linarith [hz.1]⟩,
      ⟨by linarith [hz.2.1, hε.1], by linarith [hz.2.2, hε.1]⟩⟩
  let L : Plane →L[ℝ] ℝ × ℝ := ((1 / 2 : ℝ) • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).prod
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)
  have hTL : T = L ∘ (𝓡∂ 2) := by
    funext z
    show (z.1 0 / 2, z.1 1) = ((1 / 2 : ℝ) * z.1 0, z.1 1)
    rw [div_eq_mul_one_div, mul_comm]
  have hTs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ T := by
    rw [hTL]
    exact L.contMDiff.comp (𝓡∂ 2).contMDiff
  have hgs : ∀ z ∈ s, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ g z := fun z hz =>
    (((Y.contMDiffOn_capPolarMap hε.1 b).comp hTs.contMDiffOn fun w hw => hmem w hw) z
      hz).contMDiffAt (hso.mem_nhds hz)
  have hbd : ∀ z ∈ s, g z ∈ (𝓡∂ 2).boundary Y.sheet.carrier ↔ z.1 0 = 0 := fun z hz =>
    (Y.capPolarMap_mem_boundary_iff hε.1 b (hmem z hz)).trans ⟨fun h => by
      simp only [hT] at h; linarith, fun h => by simp only [hT, h, zero_div]⟩
  have hloc : ∀ z ∈ s, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g z := fun z hz => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_on hso hz hgs ?_ fun w hw hwb =>
      (hbd w hw).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff w).1 hwb)
    have h1 : HasMFDerivWithinAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T s z L := by
      rw [hTL]
      exact (L.hasMFDerivAt.comp z (𝓡∂ 2).hasMFDerivAt).hasMFDerivWithinAt
    have h2 := ((Y.contMDiffOn_capPolarMap hε.1 b).mdifferentiableOn (by simp) _
      (hmem z hz)).hasMFDerivWithinAt.comp z h1 fun w hw => hmem w hw
    have h3 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) g z _ := h2.hasMFDerivAt (hso.mem_nhds hz)
    rw [h3.mfderiv]
    let D : Plane →L[ℝ] Plane := (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.capPolarMap b)
      (capStrip ε) (T z)).comp L
    have hL : Function.Injective L := fun v v' h => by
      obtain ⟨e0, e1⟩ := Prod.mk.inj h
      ext i
      fin_cases i
      · exact mul_left_cancel₀ (show (1 / 2 : ℝ) ≠ 0 by norm_num) e0
      · exact e1
    have hD : Function.Injective D :=
      (Y.injective_mfderivWithin_capPolarMap hε b (hmem z hz)).comp hL
    exact ⟨hD, LinearMap.surjective_of_injective (f := D.toLinearMap) hD⟩
  have hinj : InjOn g s := fun z hz z' hz' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Y.capPolarMap_injective hε (hmem z hz) (hmem z' hz') h).2
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact (div_left_inj' (by norm_num)).1 h1
    · exact h2
  obtain ⟨φ, hsrc, htgt, hφ, hd, hd'⟩ := DefectTQFT.exists_openPartialHomeomorph_of_injOn hso
    hloc hinj
  have hball : ∀ z ∈ closedBall (!₂[0, π / 2] : Plane) (π / 2 - 1 / 200) ∩ Net.upper,
      ∃ h : 0 ≤ z 0, (⟨z, h⟩ : EuclideanHalfSpace 2) ∈ s := fun z hz => by
    have hd := mem_closedBall.1 hz.1
    have h0 := (PiLp.dist_apply_le (p := 2) z (!₂[0, π / 2] : Plane) 0).trans hd
    have h1 := (PiLp.dist_apply_le (p := 2) z (!₂[0, π / 2] : Plane) 1).trans hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero, abs_le] at h0 h1
    exact ⟨hz.2, by
      show z 0 < 19 / 10
      linarith [Real.pi_lt_d2], ⟨by linarith, by linarith⟩⟩
  let W : Disc Y.sheet.carrier :=
    { chart := φ.symm
      chart_mem := φ.symm.mem_maximalAtlas_of_contMDiffOn hd' hd
      centre := !₂[0, π / 2]
      centre_mem := by simp
      radius := π / 2 - 1 / 200
      radius_pos := by linarith [Real.two_le_pi]
      subset_target := fun z hz => by
        obtain ⟨h, hzs⟩ := hball z hz
        rw [OpenPartialHomeomorph.extend_target, φ.symm_target, hsrc]
        refine ⟨?_, by rw [Net.range_model]; exact hz.2⟩
        show (𝓡∂ 2).symm z ∈ s
        rwa [show (𝓡∂ 2).symm z = (⟨z, h⟩ : EuclideanHalfSpace 2) from
          (𝓡∂ 2).left_inv ⟨z, h⟩]
      centred := Or.inl rfl }
  have hcoord : ∀ z ∈ closedBall W.centre W.radius ∩ Net.upper,
      W.coord.symm z = Y.capPolarMap b (z 0 / 2, z 1) := fun z hz => by
    obtain ⟨h, -⟩ := hball z hz
    show φ ((𝓡∂ 2).symm z) = _
    rw [show (𝓡∂ 2).symm z = (⟨z, h⟩ : EuclideanHalfSpace 2) from (𝓡∂ 2).left_inv ⟨z, h⟩, hφ]
    rfl
  have hcen : W.centrePt = Y.cap b (0, side b) := by
    refine (hcoord _ ⟨mem_closedBall_self W.radius_pos.le, W.centre_mem⟩).trans ?_
    show Y.cap b (capPolar b (1 - 0 / 2) (π / 2)) = _
    simp [capPolar]
  refine ⟨W, rfl, rfl, ?_, hcen, hcen ▸ W.isOpen_openPart.mem_nhds W.centrePt_mem_openPart, hcoord⟩
  rw [W.carrier_eq_image]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h, hzs⟩ := hball z hz
  rw [hcoord z hz]
  exact Y.capPolarMap_mem_capRegion b ⟨by linarith [show (0 : ℝ) ≤ z 0 from h],
    by linarith [show z 0 < 19 / 10 from hzs.1]⟩ (Ioo_subset_Icc_self hzs.2)

end IntervalCut

end DefectTQFT.FRS

end
