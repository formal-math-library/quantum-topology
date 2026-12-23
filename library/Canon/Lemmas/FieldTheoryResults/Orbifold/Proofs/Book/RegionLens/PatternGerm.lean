/-
The triangles of a region pattern at their middles.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.RegionEdges
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A region pattern at the middles of its triangles

About the middle of a triangle the chart of a region does not depend on the height, so there it is
a smooth map of the plane with positive Jacobian that carries the triangle of the pattern to the
straight one.  Hence the triangle of the pattern is smooth at its middle with a Jacobian of the
sign of the straight triangle.

## Main definitions

* `FieldTheoryResults.Orbifold.centreMap`: a triangle of the plane about its middle.

## Main results

* `FieldTheoryResults.Orbifold.exists_hasFDerivAt_centreMap`: the derivative at the middle.
-/

open Set Filter Function
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (slots rowStage turnover anticlockwise anticlockwise_rowTable)
open Canon.HandlebodyProfile (edge edge_pos)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-- The barycentric weights near the middle, in two coordinates. -/
def centreWeights (z : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + z.1, 1 / 3 + z.2, 1 / 3 - z.1 - z.2]

/-- A triangle of the plane, in coordinates about its middle. -/
def centreMap (τ : C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) (z : ℝ × ℝ) : ℝ × ℝ :=
  open scoped Classical in
  if h : centreWeights z ∈ stdSimplex ℝ (Fin 3) then τ ⟨_, h⟩ else τ (stdSimplex.vertex 0)

/-- The determinant of a linear map of the plane. -/
theorem det_plane (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
    (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- Near the middle the weights are positive. -/
theorem eventually_centreWeights :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∃ hz : centreWeights z ∈ stdSimplex ℝ (Fin 3),
      ∀ l, 0 < (⟨_, hz⟩ : stdSimplex ℝ (Fin 3)) l := by
  have hc : Continuous centreWeights := by
    unfold centreWeights
    fun_prop
  have h0 : ∀ l, 0 < centreWeights 0 l := fun l => by fin_cases l <;> simp [centreWeights]
  filter_upwards [eventually_all.2 fun l => ((continuous_apply l).comp hc).continuousAt.eventually
    (eventually_gt_nhds (h0 l))] with z hz
  refine ⟨⟨fun l => (hz l).le, ?_⟩, hz⟩
  simp [centreWeights, Fin.sum_univ_three]
  ring

/-- A triangle is continuous about its middle, where it has the image of the barycentre. -/
theorem continuousAt_centreMap (τ : C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) :
    ContinuousAt (centreMap τ) 0 ∧ centreMap τ 0 = τ stdSimplex.barycenter := by
  have hc : Continuous centreWeights := by
    unfold centreWeights
    fun_prop
  obtain ⟨W, hW, hWo, h0⟩ := eventually_nhds_iff.1 eventually_centreWeights
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.continuousAt ?_ (hWo.mem_nhds h0)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (τ.continuous.comp ((hc.comp continuous_subtype_val).subtype_mk
      fun z : W => (hW z z.2).1)).congr fun z => ?_
    simp [centreMap, (hW z z.2).1]
  · rw [centreMap, dif_pos (hW 0 h0).1]
    refine congrArg τ (Subtype.ext (funext fun l => ?_))
    fin_cases l <;> simp [centreWeights]

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ}

/-- The straight triangle has the sign of its increasing order. -/
theorem area_regionCorner_sign (x : RegionIndex g) :
    0 < (bif !regionClockwise x then 1 else -1) *
      cross (position (slots (g + 2)) (regionCorner x 0))
        (position (slots (g + 2)) (regionCorner x 1))
        (position (slots (g + 2)) (regionCorner x 2)) := by
  have h₀ : 1 + g ≤ g + 2 := by omega
  have hpos := (triangulates_first (n := g + 2) []).area_pos (regionTri h₀ x)
  have e : ∀ m, rowStage (g + 2) (regionTri h₀ x) m =
      regionCorner x (turnover (regionClockwise x) m) := fun m => by
    rw [← anticlockwise_rowTable, anticlockwise, comp_apply, rowTable_regionTri_snd,
      rowTable_regionCorner]
  simp only [List.take_zero, Stages.after, List.foldl_nil, anticlockwise_rowTable, area, e] at hpos
  cases hc : regionClockwise x <;>
    simp only [hc, turnover, cond_true, cond_false, Bool.not_true, Bool.not_false,
      Equiv.Perm.coe_one, id, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide)
        (show (0 : Fin 3) ≠ 2 by decide)]
      at hpos ⊢
  · simpa using hpos
  · unfold cross at hpos ⊢
    linarith

/-- The chart read in the plane. -/
def planeChart (K : ℝ × ℝ × ℝ → ℂ) (u : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (K (u.1, u.2, 0))

/-- Over the flat part the chart read in the plane is smooth with positive Jacobian. -/
theorem IsRegionChart.planeChart_regular {n a : ℕ} {h : a + g ≤ n} (hK : IsRegionChart h δ K)
    {u : ℝ × ℝ}
    (hu : planeProfile g u = edge) : ContDiffAt ℝ ∞ (planeChart K) u ∧
      0 < LinearMap.det (fderiv ℝ (planeChart K) u : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  let J : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have hp : (u.1, u.2, (0 : ℝ)) ∈ openRounded g := by
    show (0 : ℝ) ^ 2 < planeProfile g (u.1, u.2)
    rw [Prod.mk.eta, hu]
    simpa using edge_pos
  have hs : ContDiffAt ℝ ∞ K (u.1, u.2, 0) :=
    hK.contDiffOn.contDiffAt ((isOpen_openRounded g).mem_nhds hp)
  have hd : HasFDerivAt (planeChart K)
      ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp ((fderiv ℝ K (u.1, u.2, 0)).comp J)) u :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp u
      (((hs.differentiableAt (by simp)).hasFDerivAt).comp u J.hasFDerivAt)
  refine ⟨(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt.comp u
    (hs.comp u J.contDiff.contDiffAt), ?_⟩
  rw [hd.fderiv, det_plane]
  simpa [J] using hK.cross_pos _ hp

/-- About the middle the plane chart carries the triangle of the pattern to the straight one. -/
theorem IsRegionChart.planeChart_centreMap {n a : ℕ} {h : a + g ≤ n} (hδ : IsRegionPattern g δ)
    (hK : IsRegionChart h δ K) (x : RegionIndex g) :
    ∀ᶠ z in 𝓝 0, planeChart K (centreMap (δ x) z) = ∑ l, centreWeights z l •
      Complex.equivRealProdCLM (position (slots n) ((Stages.rowTable n (regionTri h x)).1 l)) := by
  obtain ⟨hcont, hzero⟩ := continuousAt_centreMap (δ x)
  have hm := hcont.tendsto
  rw [hzero] at hm
  replace hm := hm.eventually ((hδ.flat x).and (hK.middle x))
  filter_upwards [eventually_centreWeights, hm] with z ⟨hz, _⟩ ⟨hflat, hmid⟩
  set u := centreMap (δ x) z
  have hu : u = δ x ⟨_, hz⟩ := dif_pos hz
  have e : K (u.1, u.2, √edge) = regionPoint h x ⟨_, hz⟩ := by
    rw [hu] at hflat ⊢
    exact hK.boundary x _ _ (by rw [Real.sq_sqrt edge_pos.le, hflat])
  rw [planeChart, hmid 0 (by simpa using edge_pos.le), e, regionPoint, point, map_sum]
  simp
  rfl

/-- **The triangle of a pattern at its middle**: smooth, with a Jacobian of the sign of the
straight triangle. -/
theorem exists_hasFDerivAt_centreMap (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K)
    (x : RegionIndex g) : ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (centreMap (δ x)) z) ∧
      HasFDerivAt (centreMap (δ x)) D 0 ∧
      0 < (bif !regionClockwise x then 1 else -1) * LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  obtain ⟨hcont, hzero⟩ := continuousAt_centreMap (δ x)
  set b := δ x stdSimplex.barycenter
  have hb : planeProfile g b = edge := (hδ.flat x).self_of_nhds
  obtain ⟨hFb, hdet⟩ := hK.planeChart_regular hb
  let P : Fin 3 → ℝ × ℝ := fun l =>
    Complex.equivRealProdCLM (position (slots (g + 2)) (regionCorner x l))
  let A : ℝ × ℝ → ℝ × ℝ := fun z => ∑ l, centreWeights z l • P l
  let LA : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (P 0 - P 2) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P 1 - P 2)
  have hA : A = fun z => (1 / 3 : ℝ) • (P 0 + P 1 + P 2) + LA z := funext fun z => by
    simp [A, LA, centreWeights, Fin.sum_univ_three]
    module
  have hdA : HasFDerivAt A LA 0 := hA ▸ LA.hasFDerivAt.const_add _
  have hkey : ∀ᶠ z in 𝓝 0, planeChart K (centreMap (δ x) z) = A z := by
    filter_upwards [hK.planeChart_centreMap hδ x] with z hz
    rw [hz]
    simp [A, P, rowTable_regionCorner]
  let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearMap.equivOfDetNeZero _ hdet.ne').toContinuousLinearEquiv
  have hFd : HasFDerivAt (planeChart K) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) b := by
    exact (hFb.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  let φ := hFb.toOpenPartialHomeomorph (planeChart K) hFd (by simp)
  have hsrc : b ∈ φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hev : ∀ᶠ z in 𝓝 0, centreMap (δ x) z = φ.symm (A z) ∧ A z ∈ φ.target ∧
      planeProfile g (φ.symm (A z)) = edge := by
    have hm := hcont.tendsto
    rw [hzero] at hm
    replace hm := hm.eventually ((φ.open_source.eventually_mem hsrc).and (hδ.flat x))
    filter_upwards [hkey, hm] with z hz ⟨hs, hflat⟩
    have e : φ.symm (A z) = centreMap (δ x) z := hz ▸ φ.left_inv hs
    exact ⟨e.symm, hz ▸ φ.map_source hs, by rw [e]; exact hflat⟩
  have hsm : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (centreMap (δ x)) z := by
    filter_upwards [hev.eventually_nhds] with z hz
    obtain ⟨-, hmem, hflat⟩ := hz.self_of_nhds
    obtain ⟨hF, hdet'⟩ := hK.planeChart_regular hflat
    let E' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (LinearMap.equivOfDetNeZero _ hdet'.ne').toContinuousLinearEquiv
    have hd' : HasFDerivAt φ (E' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (φ.symm (A z)) := by
      exact (hF.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => rfl)
    refine ContDiffAt.congr_of_eventuallyEq ((φ.contDiffAt_symm hmem hd' hF).comp z ?_)
      (hz.mono fun y hy => hy.1)
    rw [hA]
    exact contDiffAt_const.add LA.contDiff.contDiffAt
  have hd := (hsm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, hsm, hd, ?_⟩
  have hFd' := (hFb.differentiableAt (by simp)).hasFDerivAt
  rw [← hzero] at hFd'
  have hcomp := (hFd'.comp (0 : ℝ × ℝ) hd).congr_of_eventuallyEq (EventuallyEq.symm hkey)
  rw [hzero] at hcomp
  have hmul := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hcomp.unique hdA)
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_plane LA] at hmul
  have hsgn := area_regionCorner_sign x
  have harea : (LA (1, 0)).1 * (LA (0, 1)).2 - (LA (1, 0)).2 * (LA (0, 1)).1 =
      cross (position (slots (g + 2)) (regionCorner x 0))
        (position (slots (g + 2)) (regionCorner x 1))
        (position (slots (g + 2)) (regionCorner x 2)) := by
    simp [LA, P, cross]
    ring
  rw [harea] at hmul
  rw [← hmul, mul_left_comm] at hsgn
  exact pos_of_mul_pos_right hsgn hdet.le

end FieldTheoryResults.Orbifold

end
