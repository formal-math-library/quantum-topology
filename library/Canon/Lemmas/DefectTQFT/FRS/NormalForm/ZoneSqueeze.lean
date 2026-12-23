/-
Squeezing a zone of a surface onto a smaller concentric one.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Move
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.RadialSqueeze

/-!
# Squeezing zones

An interior disc is squeezed onto the concentric disc of `k` times its radius by an isotopy which
is linear near the disc, radial, and supported in any given neighbourhood of it.  Clean cuts of
the circle go to clean cuts of the smaller circle.

## Main results

* `DefectTQFT.Net.Disc.exists_enlarge`: a larger concentric disc in a neighbourhood.
* `DefectTQFT.Net.IsZoneSqueeze Z k ψ`: the isotopies.
* `DefectTQFT.Net.Disc.exists_zoneSqueeze`: their existence.
* `DefectTQFT.Net.IsZoneSqueeze.zone`: the squeezed disc.
* `DefectTQFT.Net.IsZoneSqueeze.cutsCleanly`: clean cuts.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- An interior disc lies in a larger concentric one inside any neighbourhood of it. -/
theorem Disc.exists_enlarge (Z : Disc X) (hZ : Z.radius < Z.centre 0) {U : Set X} (hU : IsOpen U)
    (hZU : Z.carrier ⊆ U) :
    ∃ (D : Disc X) (hle : Z.radius ≤ D.radius), Z = D.shrink Z.radius Z.radius_pos hle ∧
      Z.radius < D.radius ∧ D.radius < D.centre 0 ∧ D.carrier ⊆ U := by
  set W : Set Plane := ((𝓡∂ 2).symm ⁻¹' Z.chart.target ∩ {z | 0 < z 0}) ∩ Z.coord.symm ⁻¹' U
  have hsub : (𝓡∂ 2).symm ⁻¹' Z.chart.target ∩ {z : Plane | 0 < z 0} ⊆ Z.coord.target := by
    intro z hz
    rw [Disc.coord, Z.chart.extend_target, range_model]
    exact ⟨hz.1, show 0 ≤ z 0 from le_of_lt hz.2⟩
  have hW : IsOpen W := (Z.chart.continuousOn_extend_symm.mono hsub).isOpen_inter_preimage
    ((Z.chart.open_target.preimage (𝓡∂ 2).continuous_symm).inter
      (isOpen_lt continuous_const (by fun_prop))) hU
  have hpos : ∀ z ∈ closedBall Z.centre Z.radius, 0 < z 0 := fun z hz => by
    have h := PiLp.dist_apply_le (p := 2) z Z.centre 0
    rw [Real.dist_eq] at h
    linarith [(abs_le.1 h).1, mem_closedBall.1 hz]
  have hball : closedBall Z.centre Z.radius ⊆ W := fun z hz => by
    have hup : z ∈ upper := show 0 ≤ z 0 from (hpos z hz).le
    have ht := Z.mem_target hz hup
    have ht' := ht
    rw [Disc.coord, Z.chart.extend_target, range_model] at ht'
    refine ⟨⟨ht'.1, hpos z hz⟩, hZU ?_⟩
    rw [Z.carrier_eq_image]
    exact mem_image_of_mem _ ⟨hz, hup⟩
  obtain ⟨ε, hε, hεW⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open hW hball
  rw [cthickening_closedBall hε.le Z.radius_pos.le] at hεW
  set R := min (ε + Z.radius) ((Z.radius + Z.centre 0) / 2)
  have hR : Z.radius < R := lt_min (by linarith) (by linarith)
  have hRc : R < Z.centre 0 := (min_le_right _ _).trans_lt (by linarith)
  have hRW : closedBall Z.centre R ⊆ W :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hεW
  refine ⟨⟨Z.chart, Z.chart_mem, Z.centre, Z.centre_mem, R, Z.radius_pos.trans hR,
    fun z hz => hsub (hRW hz.1).1, Or.inr hRc⟩, hR.le, rfl, hR, hRc, ?_⟩
  rintro x ⟨hx, hxR⟩
  have h := (hRW hxR).2
  have e : Z.coord.symm (Z.coord x) = x := Z.coord.left_inv (by rw [Z.coord_source]; exact hx)
  exact mem_of_eq_of_mem e.symm h

/-- The isotopy `ψ` squeezes the disc `Z` onto `k` times its radius: near `Z` it is linear in the
coordinates, outside `Z` nothing enters the image of `Z`, and it is radial beyond. -/
structure IsZoneSqueeze (Z : Disc X) (k : ℝ) (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X) : Prop where
  pos : 0 < k
  le_one : k ≤ 1
  linear : ∃ r₁ > Z.radius, closedBall Z.centre r₁ ⊆ Z.coord.target ∧
    ∀ s, ∀ z ∈ closedBall Z.centre r₁, ψ.toFun s (Z.coord.symm z) =
      Z.coord.symm (Z.centre + (1 + Real.smoothTransition s * (k - 1)) • (z - Z.centre))
  outside : ∀ s, ∀ x ∉ Z.carrier, ψ.toFun s x ∈ Z.chart.source →
    (1 + Real.smoothTransition s * (k - 1)) * Z.radius <
      dist (Z.coord (ψ.toFun s x)) Z.centre
  radial : ∃ (g : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ g ∧ Z.radius < R ∧
    closedBall Z.centre R ⊆ Z.coord.target ∧
    ψ.support = Z.coord.symm '' closedBall Z.centre R ∧
    (∀ ρ, R ≤ ρ → g ρ = ρ) ∧
    ∀ ρ ∈ Icc (k * Z.radius) R, g ρ ∈ Icc Z.radius R ∧
      ∀ t, ψ.toFun 1 (Z.coord.symm (polar Z.centre (g ρ) t)) =
        Z.coord.symm (polar Z.centre ρ t)

/-- **Zone squeezes exist.** -/
theorem Disc.exists_zoneSqueeze [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] (Z : Disc X)
    (hZ : Z.radius < Z.centre 0) {U : Set X} (hU : IsOpen U) (hZU : Z.carrier ⊆ U) {k : ℝ}
    (hk0 : 0 < k) (hk : k ≤ 1) :
    ∃ ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X, ψ.support ⊆ U ∧ IsZoneSqueeze Z k ψ := by
  obtain ⟨D, hle, hZD, hlt, hD, hDU⟩ := Z.exists_enlarge hZ hU hZU
  set r := Z.radius with hrdef
  set r₁ := (2 * r + D.radius) / 3 with hr₁
  set R := (r + 2 * D.radius) / 3 with hR
  have hr : 0 < r := Z.radius_pos
  have h₁ : r < r₁ := by rw [hr₁]; linarith
  have h₂ : r₁ < R := by rw [hr₁, hR]; linarith
  have h₃ : R < D.radius := by rw [hR]; linarith
  obtain ⟨ψ, hψs, hψ⟩ := D.exists_squeeze hD (hr.trans h₁) h₂ h₃ hk0 hk
  obtain ⟨-, ht, -⟩ := D.parametrisation hD
  have hc : Z.centre = D.centre := by rw [hZD]; rfl
  have hcoord : Z.coord = D.coord := by rw [hZD]; rfl
  have hchart : Z.chart = D.chart := by rw [hZD]; rfl
  have hlin : ∀ s, ∀ z ∈ closedBall D.centre r₁, squeeze D.centre r₁ R k s z =
      D.centre + (1 + Real.smoothTransition s * (k - 1)) • (z - D.centre) := fun s z hz => by
    rw [squeeze, squeezeFactor_of_le (pow_lt_pow_left₀ h₂ (hr.trans h₁).le two_ne_zero)]
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 hz) 2
  have hsupp : ψ.support ⊆ U := by
    rw [hψs]
    refine Subset.trans ?_ hDU
    rw [D.carrier_eq_image]
    refine image_mono fun z hz => ⟨closedBall_subset_closedBall h₃.le hz, ?_⟩
    have hb : z ∈ ball D.centre D.radius := closedBall_subset_ball h₃ hz
    exact D.coord.right_inv (ht hb) ▸ D.coord_nonneg (D.coord_source ▸ D.coord.map_target (ht hb))
  -- the inverse profile
  have hGout : ∀ s ρ, ρ ∉ closedBall (0 : ℝ) R → squeezeFactor r₁ R k s (ρ ^ 2) * ρ = ρ := by
    intro s ρ hρ
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hρ
    have : R ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
    rw [squeezeFactor, Real.smoothTransition.one_of_one_le
      ((one_le_div (by nlinarith)).2 (by linarith)), sub_self, mul_zero, add_zero, one_mul]
  have hGinj : ∀ s, Function.Injective fun ρ => squeezeFactor r₁ R k s (ρ ^ 2) * ρ := by
    intro s
    have hm := strictMonoOn_squeezedDist (hr.trans h₁) h₂ hk0 hk s
    have hp : ∀ ρ : ℝ, 0 < squeezeFactor r₁ R k s (ρ ^ 2) := fun ρ =>
      hk0.trans_le (le_squeezeFactor hk s _)
    intro a b h
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · exact hm.injOn ha hb h
    · obtain rfl : a = 0 := by
        by_contra hne
        nlinarith [hp a, hp b, lt_of_le_of_ne ha (Ne.symm hne)]
      simp only [mul_zero] at h
      exact ((mul_eq_zero.1 h.symm).resolve_left (hp b).ne').symm
    · obtain rfl : b = 0 := by
        by_contra hne
        nlinarith [hp a, hp b, lt_of_le_of_ne hb (Ne.symm hne)]
      simp only [mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (hp a).ne'
    · exact neg_injective (hm.injOn (neg_nonneg.2 ha) (neg_nonneg.2 hb) (by
        simp only [neg_sq, mul_neg]
        exact congrArg Neg.neg h))
  have hGder : ∀ s ρ, Function.Injective
      (fderiv ℝ (fun σ => squeezeFactor r₁ R k s (σ ^ 2) * σ) ρ) := by
    intro s ρ
    set m := squeezeFactor r₁ R k s
    have hm : HasDerivAt m (deriv m (ρ ^ 2)) (ρ ^ 2) :=
      ((contDiff_squeezeFactor.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt
    have hm0 : 0 ≤ deriv m (ρ ^ 2) :=
      (monotone_squeezeFactor (hr.trans h₁) h₂ hk s).deriv_nonneg
    have hd := (HasDerivAt.comp (h := fun σ : ℝ => σ ^ 2) ρ hm (hasDerivAt_pow 2 ρ)).mul
      (hasDerivAt_id ρ)
    have hd' : HasDerivAt (fun σ => m (σ ^ 2) * σ)
        (2 * ρ ^ 2 * deriv m (ρ ^ 2) + m (ρ ^ 2)) ρ := by
      refine hd.congr_deriv ?_
      simp only [id, Function.comp_apply]
      push_cast
      ring
    have hne : 2 * ρ ^ 2 * deriv m (ρ ^ 2) + m (ρ ^ 2) ≠ 0 :=
      (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hm0)
        (hk0.trans_le (le_squeezeFactor hk s _))).ne'
    rw [hd'.hasFDerivAt.fderiv]
    exact (injective_iff_map_eq_zero _).2 fun v hv =>
      (mul_eq_zero.1 (by simpa using hv)).resolve_right hne
  obtain ⟨G, -, hG⟩ := Clasper.SupportedIsotopy.exists_ofFamily
    (κ := fun s ρ => squeezeFactor r₁ R k s (ρ ^ 2) * ρ)
    ((contDiff_squeezeFactor.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))).mul contDiff_snd)
    (isCompact_closedBall (0 : ℝ) R)
    (fun ρ => by simp [squeezeFactor, Real.smoothTransition.zero_of_nonpos le_rfl])
    hGout hGinj hGder
  refine ⟨ψ, hsupp, hk0, hk, ⟨r₁, h₁, ?_, fun s z hz => ?_⟩, fun s x hx hsx => ?_,
    G.invFun 1, R, G.contMDiff_inv 1 |>.contDiff, h₁.trans h₂, ?_, ?_, fun ρ hρ => ?_,
    fun ρ hρ => ?_⟩
  · rw [hc, hcoord]
    exact (closedBall_subset_ball (h₂.trans h₃)).trans ht
  · rw [hc] at hz ⊢
    rw [hcoord, hψ s z (closedBall_subset_ball (h₂.trans h₃) hz), hlin s z hz]
  · -- points outside stay outside
    rw [hc, hcoord]
    set σ := 1 + Real.smoothTransition s * (k - 1)
    have hσ1 : σ ≤ 1 := by
      nlinarith [mul_nonneg (Real.smoothTransition.nonneg s) (sub_nonneg.2 hk)]
    by_cases hxs : x ∈ ψ.support
    · obtain ⟨z, hz, rfl⟩ := hψs ▸ hxs
      have hzb : z ∈ ball D.centre D.radius := closedBall_subset_ball h₃ hz
      have hrz : r < dist z D.centre := by
        by_contra hle'
        push Not at hle'
        refine hx ⟨hchart ▸ D.coord_source ▸ D.coord.map_target (ht hzb), ?_⟩
        rw [mem_preimage, hcoord, D.coord.right_inv (ht hzb), hc, mem_closedBall]
        exact hle'
      have hd := dist_squeeze (c := D.centre) (r := r₁) (R := R) hk0 hk s z
      have hwb : squeeze D.centre r₁ R k s z ∈ ball D.centre D.radius := by
        rcases le_or_gt R (dist z D.centre) with h | h
        · rwa [squeeze_of_le (hr.trans h₁) h₂ s h]
        · have := strictMonoOn_squeezedDist (hr.trans h₁) h₂ hk0 hk s (mem_Ici.2 dist_nonneg)
            (mem_Ici.2 ((hr.trans h₁).trans h₂).le) h
          simp only at this
          rw [mem_ball, hd]
          refine (this.trans_le ?_).trans h₃
          rw [squeezeFactor, Real.smoothTransition.one_of_one_le
            ((one_le_div (by nlinarith)).2 le_rfl), sub_self, mul_zero, add_zero, one_mul]
      rw [hψ s z hzb, D.coord.right_inv (ht hwb), hd]
      have hmono := strictMonoOn_squeezedDist (hr.trans h₁) h₂ hk0 hk s (mem_Ici.2 hr.le)
        (mem_Ici.2 dist_nonneg) hrz
      simp only at hmono
      rwa [squeezeFactor_of_le (pow_lt_pow_left₀ h₂ (hr.trans h₁).le two_ne_zero)
        (pow_le_pow_left₀ hr.le h₁.le 2)] at hmono
    · rw [ψ.fixed s x hxs] at hsx ⊢
      have hrz : r < dist (D.coord x) D.centre := by
        by_contra hle'
        push Not at hle'
        exact hx ⟨hsx, by rwa [mem_preimage, hcoord, hc, mem_closedBall]⟩
      nlinarith
  · rw [hc, hcoord]
    exact (closedBall_subset_ball h₃).trans ht
  · rw [hψs, hc, hcoord]
  · have e : G.toFun 1 ρ = ρ := by
      rw [hG, squeezeFactor, Real.smoothTransition.one_of_one_le
        ((one_le_div (by nlinarith)).2 (by nlinarith)), sub_self, mul_zero, add_zero, one_mul]
    calc G.invFun 1 ρ = G.invFun 1 (G.toFun 1 ρ) := by rw [e]
      _ = ρ := G.left_inv 1 ρ
  · rw [hc, hcoord]
    set g := G.invFun 1 ρ
    have hgρ : squeezeFactor r₁ R k 1 (g ^ 2) * g = ρ := (hG 1 g).symm.trans (G.right_inv 1 ρ)
    have hpos : 0 < squeezeFactor r₁ R k 1 (g ^ 2) := hk0.trans_le (le_squeezeFactor hk _ _)
    have hρ0 : 0 < ρ := (mul_pos hk0 hr).trans_le hρ.1
    have hg0 : 0 < g := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hm := strictMonoOn_squeezedDist (hr.trans h₁) h₂ hk0 hk 1
    have hgr : r ≤ g := (hm.le_iff_le (mem_Ici.2 hr.le) (mem_Ici.2 hg0.le)).1 (by
      rw [hgρ, squeezeFactor_of_le (pow_lt_pow_left₀ h₂ (hr.trans h₁).le two_ne_zero)
        (pow_le_pow_left₀ hr.le h₁.le 2), Real.smoothTransition.one_of_one_le le_rfl]
      linarith [hρ.1])
    have hgR : g ≤ R := (hm.le_iff_le (mem_Ici.2 hg0.le) (mem_Ici.2 (hr.le.trans (h₁.trans h₂).le))).1
      (by
        rw [hgρ, squeezeFactor, Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ)),
          Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).2 le_rfl)]
        linarith [hρ.2])
    refine ⟨⟨hgr, hgR⟩, fun t => ?_⟩
    have hzb : polar D.centre g t ∈ ball D.centre D.radius := by
      rw [mem_ball, dist_polar, abs_of_pos hg0]
      linarith
    rw [hψ 1 _ hzb]
    congr 1
    rw [squeeze, show polar D.centre g t - D.centre = g • dir t by simp [polar], norm_smul,
      norm_dir, mul_one, Real.norm_eq_abs, sq_abs, smul_smul, hgρ]
    rfl

namespace IsZoneSqueeze

variable {Z : Disc X} {k : ℝ} {ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X} (h : IsZoneSqueeze Z k ψ)

/-- The squeezed disc. -/
def zone : Disc X :=
  Z.shrink (k * Z.radius) (mul_pos h.pos Z.radius_pos)
    (mul_le_of_le_one_left Z.radius_pos.le h.le_one)

/-- The squeezed disc lies in the disc. -/
theorem zone_carrier_subset : h.zone.carrier ⊆ Z.carrier :=
  Z.carrier_shrink_subset _ _

include h

/-- The factor lies between `k` and `1`. -/
theorem factor_mem (s : ℝ) : 1 + Real.smoothTransition s * (k - 1) ∈ Icc k 1 := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have hk := h.le_one
  constructor <;> nlinarith

/-- Points of the disc move linearly. -/
theorem apply_of_mem (s : ℝ) {x : X} (hx : x ∈ Z.carrier) :
    ψ.toFun s x ∈ Z.chart.source ∧ Z.coord (ψ.toFun s x) =
      Z.centre + (1 + Real.smoothTransition s * (k - 1)) • (Z.coord x - Z.centre) := by
  obtain ⟨r₁, hr₁, ht, hlin⟩ := h.linear
  obtain ⟨hm0, hm1⟩ := h.factor_mem s
  have hz : Z.coord x ∈ closedBall Z.centre r₁ := closedBall_subset_closedBall hr₁.le hx.2
  have hw : Z.centre + (1 + Real.smoothTransition s * (k - 1)) • (Z.coord x - Z.centre) ∈
      Z.coord.target := by
    refine ht (mem_closedBall.2 ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (h.pos.trans_le hm0), ← dist_eq_norm]
    nlinarith [mem_closedBall.1 hz, dist_nonneg (x := Z.coord x) (y := Z.centre)]
  have he : ψ.toFun s x = Z.coord.symm
      (Z.centre + (1 + Real.smoothTransition s * (k - 1)) • (Z.coord x - Z.centre)) := by
    rw [← hlin s _ hz, Z.coord.left_inv (by rw [Z.coord_source]; exact hx.1)]
  rw [he]
  exact ⟨Z.coord_source ▸ Z.coord.map_target hw, Z.coord.right_inv hw⟩

/-- The centre does not move. -/
theorem apply_centrePt (s : ℝ) : ψ.toFun s Z.centrePt = Z.centrePt := by
  obtain ⟨h1, h2⟩ := h.apply_of_mem s (Z.openPart_subset_carrier Z.centrePt_mem_openPart)
  refine Z.coord.injOn (by rw [Z.coord_source]; exact h1)
    (by rw [Z.coord_source]; exact Z.centrePt_mem_source) ?_
  rw [h2, Z.coord_centrePt, sub_self, smul_zero, add_zero]

/-- The moved distance from the centre of a point of the disc. -/
theorem dist_apply (s : ℝ) {x : X} (hx : x ∈ Z.carrier) :
    dist (Z.coord (ψ.toFun s x)) Z.centre =
      (1 + Real.smoothTransition s * (k - 1)) * dist (Z.coord x) Z.centre := by
  rw [(h.apply_of_mem s hx).2, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (h.pos.trans_le (h.factor_mem s).1), ← dist_eq_norm]

/-- What enters the squeezed disc comes from the disc. -/
theorem mem_carrier_of_apply_mem (s : ℝ) {x : X} (hx : ψ.toFun s x ∈ h.zone.carrier) :
    x ∈ Z.carrier := by
  by_contra hn
  have h1 : dist (Z.coord (ψ.toFun s x)) Z.centre ≤ k * Z.radius := mem_closedBall.1 hx.2
  nlinarith [h.outside s x hn hx.1, (h.factor_mem s).1, Z.radius_pos]

/-- What enters the open squeezed disc comes from the open disc. -/
theorem mem_openPart_of_apply_mem (s : ℝ) {x : X} (hx : ψ.toFun s x ∈ h.zone.openPart) :
    x ∈ Z.openPart := by
  have hc := h.mem_carrier_of_apply_mem s (h.zone.openPart_subset_carrier hx)
  have h1 : dist (Z.coord (ψ.toFun s x)) Z.centre < k * Z.radius := mem_ball.1 hx.2
  rw [h.dist_apply s hc] at h1
  refine ⟨hc.1, mem_ball.2 ?_⟩
  nlinarith [(h.factor_mem s).1, h.pos, dist_nonneg (x := Z.coord x) (y := Z.centre)]

/-- At time one the open disc goes into the open squeezed disc. -/
theorem apply_one_mem_openPart {x : X} (hx : x ∈ Z.openPart) :
    ψ.toFun 1 x ∈ h.zone.openPart := by
  have hc := Z.openPart_subset_carrier hx
  refine ⟨(h.apply_of_mem 1 hc).1, mem_ball.2 ?_⟩
  show dist (Z.coord (ψ.toFun 1 x)) Z.centre < k * Z.radius
  rw [h.dist_apply 1 hc, Real.smoothTransition.one_of_one_le le_rfl]
  nlinarith [mem_ball.1 hx.2, h.pos]

/-- The open squeezed disc stays in itself. -/
theorem apply_mem_openPart (s : ℝ) {x : X} (hx : x ∈ h.zone.openPart) :
    ψ.toFun s x ∈ h.zone.openPart := by
  have hc : x ∈ Z.carrier := h.zone_carrier_subset (h.zone.openPart_subset_carrier hx)
  refine ⟨(h.apply_of_mem s hc).1, mem_ball.2 ?_⟩
  show dist (Z.coord (ψ.toFun s x)) Z.centre < k * Z.radius
  rw [h.dist_apply s hc]
  exact (mul_le_of_le_one_left dist_nonneg (h.factor_mem s).2).trans_lt (mem_ball.1 hx.2)

/-- At time one the circle goes onto the squeezed circle, and nothing else does. -/
theorem apply_one_mem_rim_iff (x : X) : ψ.toFun 1 x ∈ h.zone.rim ↔ x ∈ Z.rim := by
  have h1 : 1 + Real.smoothTransition 1 * (k - 1) = k := by
    rw [Real.smoothTransition.one_of_one_le le_rfl]; ring
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hc := h.mem_carrier_of_apply_mem 1 (h.zone.rim_subset_carrier hx)
    have h2 : dist (Z.coord (ψ.toFun 1 x)) Z.centre = k * Z.radius := mem_sphere.1 hx.2
    rw [h.dist_apply 1 hc, h1] at h2
    exact ⟨hc.1, mem_sphere.2 (mul_left_cancel₀ h.pos.ne' h2)⟩
  · have hc := Z.rim_subset_carrier hx
    refine ⟨(h.apply_of_mem 1 hc).1, mem_sphere.2 ?_⟩
    show dist (Z.coord (ψ.toFun 1 x)) Z.centre = k * Z.radius
    rw [h.dist_apply 1 hc, h1, mem_sphere.1 hx.2]

/-- **Clean cuts go to clean cuts.** -/
theorem cutsCleanly {G : Set X} (hG : CutsCleanly ∅ G Z) :
    CutsCleanly ∅ (ψ.toFun 1 '' G) h.zone := by
  have hrim : ψ.toFun 1 '' G ∩ h.zone.rim = ψ.toFun 1 '' (G ∩ Z.rim) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact mem_image_of_mem _ ⟨hx, (h.apply_one_mem_rim_iff x).1 hy⟩
    · rintro ⟨x, ⟨hx, hxr⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hx, (h.apply_one_mem_rim_iff x).2 hxr⟩
  refine ⟨hrim ▸ hG.finite.image _, fun _ _ => notMem_empty _, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hrim ▸ hp
  obtain ⟨E, θ, hEc, hEq, hstar, hout, hin⟩ := hG.crossing q hq
  obtain ⟨r₁, hr₁, ht, hlin⟩ := h.linear
  have hk := h.pos
  have hEcoord : E.coord = Z.coord := by unfold Disc.coord; rw [hEc]
  have hEcen : E.centre = Z.coord q := by rw [← hEq, ← hEcoord, E.coord_centrePt]
  have hqd : dist E.centre Z.centre = Z.radius := hEcen ▸ mem_sphere.1 hq.2.2
  set e := min E.radius ((r₁ - Z.radius) / 2) with he
  have he0 : 0 < e := lt_min E.radius_pos (by linarith)
  have heE : e ≤ E.radius := min_le_left _ _
  have her : Z.radius + e < r₁ := by linarith [min_le_right E.radius ((r₁ - Z.radius) / 2)]
  set L : Plane → Plane := fun z => Z.centre + k • (z - Z.centre) with hL
  have hball : ∀ z, dist z E.centre ≤ e → z ∈ closedBall Z.centre r₁ := fun z hz =>
    mem_closedBall.2 (by linarith [dist_triangle z E.centre Z.centre])
  have hLball : ∀ w, dist w (L E.centre) ≤ k * e → w ∈ closedBall Z.centre r₁ := fun w hw => by
    refine mem_closedBall.2 ((dist_triangle w (L E.centre) Z.centre).trans ?_)
    have : dist (L E.centre) Z.centre = k * Z.radius := by
      rw [dist_eq_norm, hL, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
        ← dist_eq_norm, hqd]
    nlinarith [h.le_one, Z.radius_pos]
  have hψL : ∀ z, dist z E.centre ≤ e →
      ψ.toFun 1 (Z.coord.symm z) = Z.coord.symm (L z) := fun z hz => by
    rw [hlin 1 z (hball z hz), Real.smoothTransition.one_of_one_le le_rfl]
    simp [hL]
  have hdist : ∀ z, dist (L z) (L E.centre) = k * dist z E.centre := fun z => by
    rw [dist_eq_norm, hL, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hk, ← dist_eq_norm]
  have hup : ∀ w ∈ closedBall Z.centre r₁, w ∈ upper := fun w hw =>
    extend_target_subset Z.chart (ht hw)
  have hc0 : r₁ ≤ Z.centre 0 := by
    have hw : Z.centre - r₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ closedBall Z.centre r₁ :=
      mem_closedBall.2 (by simp [norm_smul, abs_of_pos (Z.radius_pos.trans hr₁)])
    have := hup _ hw
    simp only [upper, mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul] at this
    simpa using this
  have hcen : k * e < L E.centre 0 := by
    have h2 := PiLp.dist_apply_le (p := 2) E.centre Z.centre 0
    rw [Real.dist_eq, hqd] at h2
    show k * e < Z.centre 0 + k * (E.centre 0 - Z.centre 0)
    nlinarith [(abs_le.1 h2).1, h.le_one, Z.radius_pos]
  let E' : Disc X :=
    { chart := Z.chart
      chart_mem := Z.chart_mem
      centre := L E.centre
      centre_mem := hup _ (hLball _ (by rw [dist_self]; positivity))
      radius := k * e
      radius_pos := mul_pos hk he0
      subset_target := fun w hw => ht (hLball w hw.1)
      centred := Or.inr hcen }
  have hqp : Z.coord (ψ.toFun 1 q) = L E.centre := by
    rw [(h.apply_of_mem 1 (Z.rim_subset_carrier hq.2)).2, hEcen,
      Real.smoothTransition.one_of_one_le le_rfl]
    simp [hL]
  have hstar' := hstar.shrink he0 heE
  refine ⟨E', fun j ρ => θ j (ρ / k), rfl, ?_, ⟨hstar.pos, fun j => ?_, fun j => ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · show Z.coord.symm (L E.centre) = _
    rw [← hqp, Z.coord.left_inv]
    rw [Z.coord_source]
    exact (h.apply_of_mem 1 (Z.rim_subset_carrier hq.2)).1
  · exact (hstar.continuous j).comp (continuous_id.div_const k)
  · refine (hstar'.smooth j).comp (contDiff_id.div_const k).contDiffOn fun ρ hρ => ?_
    exact ⟨div_nonneg hρ.1 hk.le, (div_le_iff₀ hk).2 (hρ.2.trans_eq (mul_comm k e))⟩
  · intro ρ hρ i j hij
    exact hstar'.separated (ρ / k)
      ⟨div_nonneg hρ.1 hk.le, (div_le_iff₀ hk).2 (hρ.2.trans_eq (mul_comm k e))⟩ hij
  · have hrays : rays (L E.centre) (fun j ρ => θ j (ρ / k)) (k * e) =
        L '' rays E.centre θ e := by
      have hLpolar : ∀ ρ a, L (polar E.centre ρ a) = polar (L E.centre) (k * ρ) a := fun ρ a => by
        simp only [hL, polar, smul_sub, smul_add, smul_smul]
        abel
      ext w
      simp only [rays, mem_insert_iff, mem_iUnion, mem_image]
      constructor
      · rintro (rfl | ⟨j, ρ, hρ, rfl⟩)
        · exact ⟨E.centre, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr ⟨j, ρ / k, ⟨div_nonneg hρ.1 hk.le,
            (div_le_iff₀ hk).2 (hρ.2.trans_eq (mul_comm k e))⟩, rfl⟩,
            (hLpolar _ _).trans (by rw [mul_div_cancel₀ _ hk.ne'])⟩
      · rintro ⟨z, rfl | ⟨j, ρ, hρ, rfl⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, k * ρ, ⟨mul_nonneg hk.le hρ.1, by nlinarith [hρ.2]⟩,
            by rw [hLpolar, mul_div_cancel_left₀ _ hk.ne']⟩
    show Z.coord '' (ψ.toFun 1 '' G ∩ E'.carrier) = _
    rw [show rays E'.centre (fun j ρ => θ j (ρ / k)) E'.radius = L '' rays E.centre θ e from hrays,
      show rays E.centre θ e = E.coord '' (G ∩ (E.shrink e he0 heE).carrier) from
        hstar'.image_eq.symm, image_image, hEcoord]
    ext w
    constructor
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hy, hyd⟩, rfl⟩
      have hyd' : dist (Z.coord (ψ.toFun 1 x)) (L E.centre) ≤ k * e := mem_closedBall.1 hyd
      set z := Z.centre + k⁻¹ • (Z.coord (ψ.toFun 1 x) - Z.centre)
      have hLz : L z = Z.coord (ψ.toFun 1 x) := by
        simp [hL, z, smul_smul, mul_inv_cancel₀ hk.ne']
      have hzd : dist z E.centre ≤ e := by
        rw [← hLz, hdist] at hyd'
        exact le_of_mul_le_mul_left hyd' hk
      have hxz : x = Z.coord.symm z := (Function.LeftInverse.injective (ψ.left_inv 1))
        (by rw [hψL z hzd, hLz, Z.coord.left_inv (by rw [Z.coord_source]; exact hy)])
      have hzt := ht (hball z hzd)
      refine ⟨x, ⟨hx, ?_, ?_⟩, ?_⟩
      · show x ∈ E.chart.source
        rw [hEc, hxz, ← Z.coord_source]
        exact Z.coord.map_target hzt
      · show E.coord x ∈ closedBall E.centre e
        rw [hEcoord, hxz, Z.coord.right_inv hzt]
        exact mem_closedBall.2 hzd
      · show L (Z.coord x) = _
        rw [hxz, Z.coord.right_inv hzt, hLz, ← hxz]
    · rintro ⟨x, ⟨hx, hxs, hxd⟩, rfl⟩
      have hxd' : dist (Z.coord x) E.centre ≤ e := hEcoord ▸ mem_closedBall.1 hxd
      have hxs' : x ∈ Z.chart.source := hEc ▸ hxs
      have hwd : dist (L (Z.coord x)) (L E.centre) ≤ k * e :=
        (hdist _).trans_le (mul_le_mul_of_nonneg_left hxd' hk.le)
      have hwt := ht (hLball (L (Z.coord x)) hwd)
      have hx1 : ψ.toFun 1 x = Z.coord.symm (L (Z.coord x)) := by
        rw [← hψL _ hxd', Z.coord.left_inv (by rw [Z.coord_source]; exact hxs')]
      refine ⟨ψ.toFun 1 x, ⟨mem_image_of_mem _ hx, ?_, ?_⟩, ?_⟩
      · show ψ.toFun 1 x ∈ Z.chart.source
        rw [hx1, ← Z.coord_source]
        exact Z.coord.map_target hwt
      · show Z.coord (ψ.toFun 1 x) ∈ closedBall (L E.centre) (k * e)
        rw [hx1, Z.coord.right_inv hwt, mem_closedBall, hdist]
        exact mul_le_mul_of_nonneg_left hxd' hk.le
      · show Z.coord (ψ.toFun 1 x) = _
        rw [hx1, Z.coord.right_inv hwt]
  all_goals
    show _ < _
    rw [show h.zone.coord = Z.coord from rfl, show h.zone.centre = Z.centre from rfl, hqp, hEcen]
    simp only [hL, add_sub_cancel_left, inner_smul_right, zero_div]
  · exact mul_pos hk hout
  · exact mul_neg_of_pos_of_neg hk hin

end IsZoneSqueeze

end DefectTQFT.Net

end
