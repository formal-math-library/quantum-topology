/-
Maps of the plane which are radial near the points they move, and the pair of pants.
-/
import Canon.Lemmas.Bordism.CircleBalanceTwists
import Canon.Lemmas.Bordism.PlanarIsotopyClass
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Manifold.CapDomain

/-!
# Radial isomorphisms of the legs of a pair of pants

A diffeomorphism of the plane which, near each point that it moves, slides the points along the
rays from a centre is joined to the identity by the straight segments: along a ray both the
radial and the transversal derivative of each member of the segment are positive.  So an
isomorphism of a pair of pants which is the identity outside the legs and carries each collar
line of a leg into itself has the class of the cylinder.

## Main results

* `BordismPresentation.Model.exists_isotopy_of_radial`: the isotopy of the plane.
* `BordismPresentation.Model.ofDiffeo_eq_id_of_legLines`: the class of the cylinder.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold (complexCross complexCross_map)

noncomputable section

namespace BordismPresentation.Model

open BordismB
open TwoBordism (Class)

/-- A linear map `A` of positive determinant which keeps the ray through `v` and multiplies the
areas against `v` by a positive number has, together with the identity, a segment of maps of
positive determinant. -/
theorem det_segment_pos {A : ℂ →L[ℝ] ℂ} {v : ℂ} {μ σ : ℝ} (hv : v ≠ 0) (hμ : 0 < μ)
    (h : ∀ w, complexCross v (A w) = μ * complexCross v w) (hA : 0 < A.det)
    (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    0 < (ContinuousLinearMap.id ℝ ℂ + σ • (A - ContinuousLinearMap.id ℝ ℂ)).det := by
  set L := ContinuousLinearMap.id ℝ ℂ + σ • (A - ContinuousLinearMap.id ℝ ℂ) with hL
  have hN : 0 < v.re * v.re + v.im * v.im := Complex.normSq_pos.2 hv
  have e1 := h v
  have e2 := h (Complex.I * v)
  have e3 := complexCross_map A v (Complex.I * v)
  have e4 := complexCross_map L v (Complex.I * v)
  simp only [hL, complexCross, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul,
    zero_mul, one_mul, zero_sub, zero_add] at e1 e2 e3 e4
  obtain ⟨a, b⟩ := v
  generalize A ⟨a, b⟩ = P at e1 e2 e3 e4
  generalize A (Complex.I * ⟨a, b⟩) = Q at e1 e2 e3 e4
  obtain ⟨p₁, p₂⟩ := P
  obtain ⟨q₁, q₂⟩ := Q
  simp only at e1 e2 e3 e4 hN
  have hpar : a * p₂ - b * p₁ = 0 := by linarith
  have hdot : 0 < a * p₁ + b * p₂ := by
    have key : (a * p₁ + b * p₂) * (a * q₂ - b * q₁) = (a * a + b * b) * (p₁ * q₂ - p₂ * q₁) := by
      linear_combination (a * q₁ + b * q₂) * hpar
    have h2 : 0 < a * q₂ - b * q₁ := by
      rw [e2]
      nlinarith
    have h3 : 0 < p₁ * q₂ - p₂ * q₁ := by
      rw [e3]
      exact mul_pos hA (by nlinarith)
    exact (pos_iff_pos_of_mul_pos (key ▸ mul_pos hN h3)).2 h2
  have h2 : 0 < a * q₂ - b * q₁ := by
    rw [e2]
    nlinarith
  have h3 : 0 < p₁ * q₂ - p₂ * q₁ := by
    rw [e3]
    exact mul_pos hA (by nlinarith)
  have hpos : 0 < L.det * (a * a + b * b) := by
    have e : L.det * (a * a + b * b) = σ ^ 2 * (p₁ * q₂ - p₂ * q₁) +
        σ * (1 - σ) * ((a * p₁ + b * p₂) + (a * q₂ - b * q₁)) +
        (1 - σ) ^ 2 * (a * a + b * b) := by linear_combination -e4
    rw [e]
    have hs : 0 ≤ σ * (1 - σ) * ((a * p₁ + b * p₂) + (a * q₂ - b * q₁)) :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
    rcases h1.lt_or_eq with hlt | rfl
    · have : 0 < (1 - σ) ^ 2 * (a * a + b * b) :=
        mul_pos (pow_pos (by linarith) 2) hN
      nlinarith [sq_nonneg σ]
    · linarith [show (1 : ℝ) ^ 2 * (p₁ * q₂ - p₂ * q₁) = p₁ * q₂ - p₂ * q₁ by ring]
  exact (pos_iff_pos_of_mul_pos hpos).2 hN

/-- The derivative of a map which slides the points near `z` along the rays from `c`. -/
theorem complexCross_fderiv_of_radial {D : ℂ → ℂ} {c z : ℂ} (hD : DifferentiableAt ℝ D z) {μ : ℝ}
    (hμ : D z - c = μ • (z - c))
    (h : ∀ᶠ y in 𝓝 z, ∃ ν : ℝ, D y - c = ν • (y - c)) (w : ℂ) :
    complexCross (z - c) (fderiv ℝ D z w) = μ * complexCross (z - c) w := by
  have hv : HasFDerivAt (fun y => y - c) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const c
  have hW : HasFDerivAt (fun y => D y - c) (fderiv ℝ D z) z := hD.hasFDerivAt.sub_const c
  have hvr : HasFDerivAt (fun y => (y - c).re) (Complex.reCLM.comp (ContinuousLinearMap.id ℝ ℂ))
      z := Complex.reCLM.hasFDerivAt.comp z hv
  have hvi : HasFDerivAt (fun y => (y - c).im) (Complex.imCLM.comp (ContinuousLinearMap.id ℝ ℂ))
      z := Complex.imCLM.hasFDerivAt.comp z hv
  have hWr : HasFDerivAt (fun y => (D y - c).re) (Complex.reCLM.comp (fderiv ℝ D z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hW
  have hWi : HasFDerivAt (fun y => (D y - c).im) (Complex.imCLM.comp (fderiv ℝ D z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hW
  have hF := (hvr.mul hWi).sub (hvi.mul hWr)
  have h0 := hF.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq ?_)
  · have e := DFunLike.congr_fun h0 w
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, zero_apply] at e
    simp only [hμ, Complex.smul_re, Complex.smul_im, smul_eq_mul] at e
    simp only [complexCross]
    linarith
  · filter_upwards [h] with y hy
    obtain ⟨ν, hν⟩ := hy
    simp only [Pi.sub_apply, Pi.mul_apply, hν, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

/-- **A diffeomorphism of the plane which is radial near the points that it moves is joined to
the identity** by an isotopy which fixes the points that it fixes. -/
theorem exists_isotopy_of_radial {D Di : ℂ → ℂ} (hD : ContDiff ℝ ∞ D) (hDi : Differentiable ℝ Di)
    (hl : LeftInverse Di D) {R : ℝ} (hR : ∀ z, R < ‖z‖ → D z = z)
    (hloc : ∀ z, (∀ᶠ y in 𝓝 z, D y = y) ∨
      ∃ c, z ≠ c ∧ ∀ᶠ y in 𝓝 z, ∃ μ : ℝ, 0 < μ ∧ D y - c = μ • (y - c)) :
    ∃ K K' : ℝ × ℂ → ℂ, ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ K' ∧
      (∀ s z, K' (s, K (s, z)) = z ∧ K (s, K' (s, z)) = z) ∧
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = D z) ∧ ∀ s z, D z = z → K (s, z) = z := by
  have hd : ∀ z, HasFDerivAt D (fderiv ℝ D z) z := fun z =>
    (hD.differentiable (by simp) z).hasFDerivAt
  have hne : ∀ z, (fderiv ℝ D z).det ≠ 0 := fun z h => by
    have e : (fderiv ℝ Di (D z)).comp (fderiv ℝ D z) = ContinuousLinearMap.id ℝ ℂ :=
      (((hDi (D z)).hasFDerivAt).comp z (hd z)).unique
        ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall hl))
    have e' := congrArg (fun A : ℂ →L[ℝ] ℂ => LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) e
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at e'
    rw [ContinuousLinearMap.det] at h
    rw [h, mul_zero] at e'
    exact zero_ne_one e'
  have hid : ∀ z, (∀ᶠ y in 𝓝 z, D y = y) → fderiv ℝ D z = ContinuousLinearMap.id ℝ ℂ :=
    fun z hz => (Filter.EventuallyEq.fderiv_eq (f := id) hz).trans fderiv_id
  have hpos : ∀ z, 0 < (fderiv ℝ D z).det := fun z => by
    by_contra hz
    let z₀ : ℂ := ((|R| + 1 : ℝ) : ℂ)
    have hz₀ : (fderiv ℝ D z₀).det = 1 := by
      rw [hid z₀ ?_]
      · simp [ContinuousLinearMap.det]
      · refine mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (show R < ‖z₀‖ from ?_)) hR
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [le_abs_self R]
    have hc : Continuous fun y => (fderiv ℝ D y).det :=
      ContinuousLinearMap.continuous_det.comp (hD.continuous_fderiv (by simp))
    obtain ⟨y, hy⟩ := intermediate_value_univ z z₀ hc
      (show (0 : ℝ) ∈ Icc (fderiv ℝ D z).det (fderiv ℝ D z₀).det from
        ⟨not_lt.1 hz, hz₀ ▸ zero_le_one⟩)
    exact hne y hy
  let Φ : ℝ → ℂ → ℂ := fun σ z => z + σ • (D z - z)
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × ℂ => Φ q.1 q.2 :=
    contDiff_snd.add (contDiff_fst.smul ((hD.comp contDiff_snd).sub contDiff_snd))
  have h0 : ∀ p, Φ 0 p = p := fun p => by simp [Φ]
  have hfix : ∀ σ p, D p = p → Φ σ p = p := fun σ p hp => by simp [Φ, hp]
  have hfix' : ∀ σ p, p ∉ Metric.closedBall (0 : ℂ) R → Φ σ p = p := fun σ p hp =>
    hfix σ p (hR p (by simpa using hp))
  have hdet : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p, 0 < (fderiv ℝ (Φ σ) p).det := fun σ hσ p => by
    have e : HasFDerivAt (Φ σ)
        (ContinuousLinearMap.id ℝ ℂ + σ • (fderiv ℝ D p - ContinuousLinearMap.id ℝ ℂ)) p :=
      (hasFDerivAt_id p).add (((hd p).sub (hasFDerivAt_id p)).const_smul σ)
    rw [e.fderiv]
    rcases hloc p with hp | ⟨c, hpc, hp⟩
    · rw [hid p hp, sub_self, smul_zero, add_zero]
      simp [ContinuousLinearMap.det]
    · obtain ⟨μ, hμ, hμp⟩ := hp.self_of_nhds
      exact det_segment_pos (sub_ne_zero.2 hpc) hμ
        (complexCross_fderiv_of_radial (hd p).differentiableAt hμp
          (hp.mono fun y ⟨ν, _, hν⟩ => ⟨ν, hν⟩)) (hpos p) hσ.1 hσ.2
  have hC := isCompact_closedBall (0 : ℂ) R
  obtain ⟨hI, hI1⟩ := CompactFamily.exists_isIsotopy hΦ h0 hC hfix' fun σ hσ =>
    ⟨CompactFamily.bijective hΦ hC hfix' h0 (fun u hu p => (hdet u hu p).ne') hσ, hdet σ hσ⟩
  refine ⟨fun q => Φ (Real.smoothTransition q.1) q.2,
    fun q => invFun (Φ (Real.smoothTransition q.1)) q.2, hI.contDiff, hI.inverse.contDiff,
    fun s z => ⟨leftInverse_invFun (hI.bijective s).1 z, rightInverse_invFun (hI.bijective s).2 z⟩,
    hI.zero, fun z => ?_, fun s z hz => hfix _ z hz⟩
  refine (hI1 z).trans ?_
  simp [Φ]

/-- The radius at height `t` of the collar of a leg. -/
theorem legRadius_mem (t : EuclideanHalfSpace 1) :
    1 / 12 ≤ (1 + Real.arctan (t.1 0) / Real.pi) / 12 ∧
      (1 + Real.arctan (t.1 0) / Real.pi) / 12 < 1 / 8 := by
  have h1 : 0 ≤ Real.arctan (t.1 0) / Real.pi :=
    div_nonneg (Real.arctan_nonneg.2 (Manifold.halfLineCoord_nonneg t)) Real.pi_pos.le
  have h2 : Real.arctan (t.1 0) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two (t.1 0)]
  constructor <;> linarith

/-- Every radius of a leg is the radius at some height of the collar. -/
theorem exists_legRadius {r : ℝ} (h0 : 1 / 12 ≤ r) (h1 : r < 1 / 8) :
    ∃ t : EuclideanHalfSpace 1, (1 + Real.arctan (t.1 0) / Real.pi) / 12 = r := by
  have a0 : 0 ≤ Real.pi * (12 * r - 1) := mul_nonneg Real.pi_pos.le (by linarith)
  have a1 : Real.pi * (12 * r - 1) < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have ht : 0 ≤ Real.tan (Real.pi * (12 * r - 1)) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two a0 a1.le
  refine ⟨Manifold.halfLineMk (Real.tan (Real.pi * (12 * r - 1))), ?_⟩
  rw [show (Manifold.halfLineMk (Real.tan (Real.pi * (12 * r - 1)))).1 0 = _ from
    Manifold.halfLineCoord_mk_of_nonneg ht, Real.arctan_tan (by linarith [Real.pi_pos]) a1]
  field_simp
  ring

variable {m : BordismB (circle.sum circle) circle} {ι : m.carrier → ℂ}

/-- The points of a pair of pants near a leg are points of its collar. -/
theorem exists_legPoint (hs : IsStandardPants m ι) {x : m.carrier} {c : ℂ}
    (hc : c = -1 / 4 ∨ c = 1 / 4) (hx : ‖ι x - c‖ < 1 / 8) :
    ∃ (t : EuclideanHalfSpace 1) (y : (circle.sum circle).carrier) (w : Circle),
      x = m.inCollar (t, y) ∧ ∀ s : EuclideanHalfSpace 1, ι (m.inCollar (s, y)) =
        c + (((1 + Real.arctan (s.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ) := by
  have hr : 1 / 12 ≤ ‖ι x - c‖ := by
    have hmem : ι x ∈ range ι := mem_range_self x
    rw [hs.2.1] at hmem
    rcases hc with rfl | rfl
    · rw [show ι x - -1 / 4 = ι x + 1 / 4 by ring]; exact hmem.2.1
    · exact hmem.2.2
  obtain ⟨t, ht⟩ := exists_legRadius hr hx
  obtain ⟨w, hw⟩ := exists_eq_centre_add c (ι x)
  rw [← ht] at hw
  rcases hc with rfl | rfl
  · exact ⟨t, Sum.inl w, w, hs.1.1 (hw.trans (hs.2.2.1 (t, w)).symm), fun s => hs.2.2.1 (s, w)⟩
  · exact ⟨t, Sum.inr w, w, hs.1.1 (hw.trans (hs.2.2.2.1 (t, w)).symm),
      fun s => hs.2.2.2.1 (s, w)⟩

/-- An isomorphism of a pair of pants which fixes the points outside the legs, read in the plane
and continued by the identity. -/
theorem exists_planeMap_of_offLegs (hs : IsStandardPants m ι) (δ : CollarDiffeo m m)
    (hoff : ∀ x, 1 / 8 ≤ ‖ι x + 1 / 4‖ → 1 / 8 ≤ ‖ι x - 1 / 4‖ → δ x = x) :
    ∃ (D : ℂ → ℂ) (r : ℝ), 1 / 12 < r ∧ r < 1 / 8 ∧ ContDiff ℝ ∞ D ∧
      (∀ x, D (ι x) = ι (δ x)) ∧ (∀ z, z ∉ range ι → D z = z) ∧
      (∀ z, 1 / 8 ≤ ‖z - -1 / 4‖ → 1 / 8 ≤ ‖z - 1 / 4‖ → D z = z) ∧
      ∀ c, c = -1 / 4 ∨ c = 1 / 4 → ∀ z, ‖z - c‖ < r → D z = z := by
  classical
  have hne : Nonempty m.carrier := ⟨m.inCollar (Manifold.halfLineMk 0, Sum.inl (1 : Circle))⟩
  let D : ℂ → ℂ := fun z => if z ∈ range ι then ι (δ (invFun ι z)) else z
  have hDι : ∀ x, D (ι x) = ι (δ x) := fun x => by
    simp only [D, if_pos (mem_range_self x), leftInverse_invFun hs.1.1 x]
  have hDo : ∀ z, z ∉ range ι → D z = z := fun z hz => by simp only [D, if_neg hz]
  have hfar : ∀ z, 1 / 8 ≤ ‖z - -1 / 4‖ → 1 / 8 ≤ ‖z - 1 / 4‖ → D z = z := fun z h1 h2 => by
    by_cases hz : z ∈ range ι
    · obtain ⟨x, rfl⟩ := hz
      rw [show ι x - -1 / 4 = ι x + 1 / 4 by ring] at h1
      rw [hDι, hoff x h1 h2]
    · exact hDo z hz
  obtain ⟨ε, hε, hin⟩ := δ.inCollar
  set r := (1 + Real.arctan ε / Real.pi) / 12 with hr
  have hε0 : 0 < Real.arctan ε / Real.pi := div_pos (Real.arctan_pos.2 hε) Real.pi_pos
  have hr8 : r < 1 / 8 := by
    have : Real.arctan ε / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith [Real.arctan_lt_pi_div_two ε]
    linarith
  have hnear : ∀ c, c = -1 / 4 ∨ c = 1 / 4 → ∀ z, ‖z - c‖ < r → D z = z := fun c hc z hz => by
    by_cases hm : z ∈ range ι
    · obtain ⟨x, rfl⟩ := hm
      obtain ⟨t, y, w, rfl, hy⟩ := exists_legPoint hs hc (hz.trans hr8)
      rw [hy t, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(legRadius_mem t).1]), hr] at hz
      have htε : t.1 0 < ε := by
        refine Real.arctan_strictMono.lt_iff_lt.1 ?_
        have hπ := Real.pi_pos
        have : Real.arctan (t.1 0) / Real.pi < Real.arctan ε / Real.pi := by linarith
        exact (div_lt_div_iff_of_pos_right hπ).1 this
      rw [hDι, hin (t, y) htε]
    · exact hDo z hm
  refine ⟨D, r, by linarith, hr8, contDiff_iff_contDiffAt.2 fun z => ?_, hDι, hDo, hfar, hnear⟩
  by_cases h8 : 1 / 8 < ‖z - -1 / 4‖ ∧ 1 / 8 < ‖z - 1 / 4‖
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have e1 : Continuous fun y : ℂ => ‖y - -1 / 4‖ := by fun_prop
    have e2 : Continuous fun y : ℂ => ‖y - 1 / 4‖ := by fun_prop
    filter_upwards [(isOpen_lt continuous_const e1).mem_nhds h8.1,
      (isOpen_lt continuous_const e2).mem_nhds h8.2] with y a b
    exact hfar y (le_of_lt a) (le_of_lt b)
  obtain ⟨c, hc, hzc⟩ : ∃ c : ℂ, (c = -1 / 4 ∨ c = 1 / 4) ∧ ‖z - c‖ ≤ 1 / 8 := by
    rcases not_and_or.1 h8 with h | h
    · exact ⟨_, Or.inl rfl, not_lt.1 h⟩
    · exact ⟨_, Or.inr rfl, not_lt.1 h⟩
  have e : Continuous fun y : ℂ => ‖y - c‖ := by fun_prop
  by_cases hzr : ‖z - c‖ < r
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt e continuous_const).mem_nhds hzr] with y hy
    exact hnear c hc y hy
  have hev : ∀ᶠ y in 𝓝 z, y ∈ range ι := by
    filter_upwards [(isOpen_lt e continuous_const).mem_nhds
        (show ‖z - c‖ < 1 / 6 by linarith),
      (isOpen_lt continuous_const e).mem_nhds (show 1 / 12 < ‖z - c‖ by linarith)] with y a b
    replace a : ‖y - c‖ < 1 / 6 := a
    replace b : 1 / 12 < ‖y - c‖ := b
    rw [hs.2.1]
    have hcn : ‖c‖ = 1 / 4 := PlanarBalance.norm_centre hc
    have h2 : ‖(2 : ℂ) * c‖ = 1 / 2 := by rw [norm_mul, hcn, Complex.norm_ofNat]; norm_num
    have hy := norm_add_le c (y - c)
    rw [add_sub_cancel, hcn] at hy
    have hy' := norm_sub_norm_le ((2 : ℂ) * c) (-(y - c))
    rw [norm_neg, h2] at hy'
    refine ⟨by linarith, ?_⟩
    rcases hc with rfl | rfl
    · rw [show y + 1 / 4 = y - -1 / 4 by ring]
      rw [show (2 : ℂ) * (-1 / 4) - -(y - -1 / 4) = y - 1 / 4 by ring] at hy'
      exact ⟨b.le, by linarith⟩
    · rw [show (2 : ℂ) * (1 / 4) - -(y - 1 / 4) = y + 1 / 4 by ring] at hy'
      exact ⟨by linarith, b.le⟩
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (invFun ι) z :=
    hs.1.2.2.1 _ _ z (contMDiffAt_id.congr_of_eventuallyEq (hev.mono fun y hy => invFun_eq hy))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => ι (δ (invFun ι y))) z :=
    (hs.1.2.1 _).comp z ((δ.toDiffeomorph.contMDiff _).comp z hinv)
  exact (contMDiffAt_iff_contDiffAt.1 hcomp).congr_of_eventuallyEq
    (hev.mono fun y hy => by simp only [D, if_pos hy])

/-- **An isomorphism of a pair of pants which fixes the points outside the legs and carries each
collar line of a leg into itself has the class of the cylinder.** -/
theorem ofDiffeo_eq_id_of_legLines (hs : IsStandardPants m ι) (δ : CollarDiffeo m m)
    (hoff : ∀ x, 1 / 8 ≤ ‖ι x + 1 / 4‖ → 1 / 8 ≤ ‖ι x - 1 / 4‖ → δ x = x)
    (hline : ∀ t y, ∃ t', δ (m.inCollar (t, y)) = m.inCollar (t', y)) :
    Class.ofDiffeo δ = Class.id m := by
  obtain ⟨D, r, hr, hr8, hDd, hDι, hDo, hfar, hnear⟩ := exists_planeMap_of_offLegs hs δ hoff
  obtain ⟨Di, -, -, -, hDid, hDiι, hDio, -, -⟩ := exists_planeMap_of_offLegs hs δ.symm
    fun x h1 h2 => (congrArg δ.symm (hoff x h1 h2).symm).trans (δ.symm_apply_apply x)
  have hl : LeftInverse Di D := fun z => by
    by_cases hz : z ∈ range ι
    · obtain ⟨x, rfl⟩ := hz
      rw [hDι, hDiι, δ.symm_apply_apply]
    · rw [hDo z hz, hDio z hz]
  have hcompl : ∀ z, 1 < ‖z‖ → D z = z := fun z hz => hDo z fun h => by
    rw [hs.2.1] at h
    exact absurd h.1 (not_le.2 hz)
  obtain ⟨K, K', hK, hK', hinv, hK0, hK1, hKfix⟩ :=
    exists_isotopy_of_radial hDd (hDid.differentiable (by simp)) hl hcompl fun z => by
      by_cases h8 : 1 / 8 < ‖z - -1 / 4‖ ∧ 1 / 8 < ‖z - 1 / 4‖
      · left
        have e1 : Continuous fun y : ℂ => ‖y - -1 / 4‖ := by fun_prop
        have e2 : Continuous fun y : ℂ => ‖y - 1 / 4‖ := by fun_prop
        filter_upwards [(isOpen_lt continuous_const e1).mem_nhds h8.1,
          (isOpen_lt continuous_const e2).mem_nhds h8.2] with y a b
        exact hfar y (le_of_lt a) (le_of_lt b)
      obtain ⟨c, hc, hzc⟩ : ∃ c : ℂ, (c = -1 / 4 ∨ c = 1 / 4) ∧ ‖z - c‖ ≤ 1 / 8 := by
        rcases not_and_or.1 h8 with h | h
        · exact ⟨_, Or.inl rfl, not_lt.1 h⟩
        · exact ⟨_, Or.inr rfl, not_lt.1 h⟩
      have e : Continuous fun y : ℂ => ‖y - c‖ := by fun_prop
      by_cases hzr : ‖z - c‖ < r
      · left
        filter_upwards [(isOpen_lt e continuous_const).mem_nhds hzr] with y hy
        exact hnear c hc y hy
      refine Or.inr ⟨c, fun h => ?_, ?_⟩
      · rw [h, sub_self, norm_zero] at hzr
        linarith
      filter_upwards [(isOpen_lt e continuous_const).mem_nhds
        (show ‖z - c‖ < 1 / 4 by linarith)] with y hy
      replace hy : ‖y - c‖ < 1 / 4 := hy
      by_cases hy8 : ‖y - c‖ < 1 / 8 ∧ y ∈ range ι
      · obtain ⟨hy8, x, rfl⟩ := hy8
        obtain ⟨t, p, w, rfl, hp⟩ := exists_legPoint hs hc hy8
        obtain ⟨t', ht'⟩ := hline t p
        have h0 := (legRadius_mem t).1
        have h0' := (legRadius_mem t').1
        refine ⟨((1 + Real.arctan (t'.1 0) / Real.pi) / 12) /
          ((1 + Real.arctan (t.1 0) / Real.pi) / 12), div_pos (by linarith) (by linarith), ?_⟩
        rw [hDι, ht', hp t, hp t', add_sub_cancel_left, add_sub_cancel_left, Complex.real_smul,
          ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith)]
      · refine ⟨1, one_pos, ?_⟩
        rw [one_smul]
        congr 1
        rcases not_and_or.1 hy8 with h | h
        · have h2 : ‖(2 : ℂ) * c‖ = 1 / 2 := by
            rw [norm_mul, PlanarBalance.norm_centre hc, Complex.norm_ofNat]; norm_num
          have h' := norm_sub_norm_le ((2 : ℂ) * c) (-(y - c))
          rw [norm_neg, h2] at h'
          rcases hc with rfl | rfl
          · rw [show (2 : ℂ) * (-1 / 4) - -(y - -1 / 4) = y - 1 / 4 by ring] at h'
            exact hfar y (not_lt.1 h) (by linarith)
          · rw [show (2 : ℂ) * (1 / 4) - -(y - 1 / 4) = y - -1 / 4 by ring] at h'
            exact hfar y (by linarith) (not_lt.1 h)
        · exact hDo y h
  obtain ⟨ε₁, hε₁, hin⟩ := δ.inCollar
  obtain ⟨ε₂, hε₂, hout⟩ := δ.outCollar
  rw [← Class.ofDiffeo_refl]
  exact hs.1.ofDiffeo_eq_of_isotopy (p := CollarDiffeo.refl m) (q := δ) hK hK' hinv
    (fun x => (hK0 _).symm) (fun x => ((hK1 _).trans (hDι x)).symm)
    (fun s z hz => hKfix s z (hDo z hz)) (lt_min hε₁ hε₂)
    (fun s t x ht => hKfix s _ (by rw [hDι, hin _ (ht.trans_le (min_le_left _ _))]))
    fun s t x ht => hKfix s _ (by rw [hDι, hout _ (ht.trans_le (min_le_right _ _))])

end BordismPresentation.Model
