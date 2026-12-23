/-
The centres of the section of a height function: crossings and critical points.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionHeight
import Canon.Lemmas.FloerAnalysis.IND.RegionRepair
import Canon.Lemmas.FloerAnalysis.IND.RegionSquare

/-!
# Centres

At a crossing the height is the product of the squares of the two defining functions, and at a
critical point it is quadratic in a chart.  In both cases the section of the height is, near the
centre, a positive function times the fourth power of a linear field, of index `-1` at a crossing
and the product of the two signs at a critical point.  Along a curve the section is continuous,
and at crossings a continuous phase compares it with the second family.

## Main results

* `FloerAnalysis.RegionIndex.exists_centre_crossing`,
  `FloerAnalysis.RegionIndex.exists_centre_critical`: the two kinds of centre.
* `FloerAnalysis.RegionIndex.exists_phase`: the phase.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter Metric
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The exchange of the two coordinates of the plane. -/
def swapEquiv : ℂ ≃L[ℝ] ℂ :=
  Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm)

/-- The exchange in coordinates. -/
theorem swapEquiv_apply (z : ℂ) : swapEquiv z = ⟨z.im, z.re⟩ := by
  apply Complex.ext <;> simp [swapEquiv]

/-- The exchange is an involution. -/
theorem swapEquiv_symm_apply (z : ℂ) : swapEquiv.symm z = ⟨z.im, z.re⟩ := by
  apply Complex.ext <;> simp [swapEquiv]

/-- A chart with the coordinates exchanged. -/
def swapChart (w : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph S ℂ :=
  w.transHomeomorph swapEquiv.toHomeomorph

variable [RiemannSurface S]

/-- A smooth chart with exchanged coordinates is smooth. -/
theorem swapChart_mem {w : OpenPartialHomeomorph S ℂ}
    (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) :
    swapChart w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := by
  refine (swapChart w).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact swapEquiv.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hw)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hw).comp
      swapEquiv.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz

/-- The gradient of a product of two squares. -/
theorem gradient_sq_mul_sq {k h T T' : S → ℝ} {p : S}
    (hT : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 T p) (hT' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 T' p)
    (he : ∀ᶠ q in 𝓝 p, h q = T q ^ 2 * T' q ^ 2) :
    gradient k h p = ((2 * T p * T' p : ℝ) : ℂ) *
      ((T' p : ℂ) * gradient k T p + (T p : ℂ) * gradient k T' p) := by
  rw [gradient_sq_mul (H := fun q => T' q * T' q) hT (hT'.mul hT')
    (he.mono fun q hq => hq.trans (by ring)), gradient_mul hT' hT']
  push_cast
  ring

/-- **The section along a curve** is a quartic section. -/
theorem isQuartic_edge {k h T H : S → ℝ} (hk : IsConformalFactor k) {V : Set S} (hV : IsOpen V)
    (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 T V) (hH : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 H V)
    (he : ∀ q ∈ V, h q = T q ^ 2 * H q) (h0 : ∀ q ∈ V, H q ≠ 0) {σ : S → ℂ}
    (h1 : ∀ q ∈ V, T q = 0 → σ q = ((16 * H q ^ 2 : ℝ) : ℂ) * gradient k T q ^ 4)
    (h2 : ∀ q ∈ V, T q ≠ 0 → σ q = (((h q ^ 2)⁻¹ : ℝ) : ℂ) * gradient k h q ^ 4) :
    IsQuartic σ V := by
  have h2H : ContinuousOn (fun q => 2 * H q) V := continuousOn_const.mul hH.continuousOn
  have hinv : ContinuousOn (fun q => (H q ^ 2)⁻¹) V :=
    (hH.continuousOn.pow 2).inv₀ fun q hq => pow_ne_zero 2 (h0 q hq)
  refine IsQuartic.congr ((((isField_gradient hk hV hT).real_mul h2H).add
    ((isField_gradient hk hV hH).real_mul hT.continuousOn)).quartic hinv) fun q hq => ?_
  have hev : ∀ᶠ x in 𝓝 q, h x = T x ^ 2 * H x := by
    filter_upwards [hV.mem_nhds hq] with x hx using he x hx
  obtain ⟨hz, hn⟩ := square_formula (k := k) (hT.contMDiffAt (hV.mem_nhds hq))
    (hH.contMDiffAt (hV.mem_nhds hq)) hev (h0 q hq)
  rcases eq_or_ne (T q) 0 with hq0 | hq0
  · exact (h1 q hq hq0).trans (hz hq0)
  · exact (h2 q hq hq0).trans (hn hq0)

/-- Near a curve the height has no critical points off the curves. -/
theorem eventually_gradient_edge {k h T H : S → ℝ} (hk : IsConformalFactor k) {V : Set S}
    (hV : IsOpen V) (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 T V)
    (hH : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 H V) (he : ∀ q ∈ V, h q = T q ^ 2 * H q) {p : S}
    (hp : p ∈ V) (hp0 : T p = 0) (hHp : H p ≠ 0) (hg : chartGradient T p ≠ 0) :
    ∀ᶠ q in 𝓝 p, T q ≠ 0 → chartGradient h q ≠ 0 := by
  have h2H : ContinuousOn (fun q => 2 * H q) V := continuousOn_const.mul hH.continuousOn
  have hf := ((isField_gradient hk hV hT).real_mul h2H).add
    ((isField_gradient hk hV hH).real_mul hT.continuousOn)
  have h0 := hf.eventually_ne_zero hV hp (by
    simp [hp0, hHp, gradient, hg, (hk.1 p).ne'])
  filter_upwards [h0, hV.mem_nhds hp] with q hq hqV hq0 hzero
  have hg' := gradient_sq_mul (k := k) (hT.contMDiffAt (hV.mem_nhds hqV))
    (hH.contMDiffAt (hV.mem_nhds hqV))
    (by filter_upwards [hV.mem_nhds hqV] with x hx using he x hx)
  rw [gradient, hzero, mul_zero] at hg'
  exact hq ((mul_eq_zero.1 hg'.symm).resolve_left (Complex.ofReal_ne_zero.2 hq0))

/-- Near a crossing of two defining functions that are coordinates, their product of squares has
no critical points off their zeros. -/
theorem gradient_crossing {k h T T' : S → ℝ} (hk : IsConformalFactor k)
    {w : OpenPartialHomeomorph S ℂ} (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hcoord : ∀ x ∈ w.source, (w x).re = T x ∧ (w x).im = T' x) {p : S} (hp : p ∈ w.source)
    (hev : ∀ᶠ q in 𝓝 p, h q = T q ^ 2 * T' q ^ 2) :
    gradient k h p = ((2 * T p * T' p : ℝ) : ℂ) *
        ((T' p : ℂ) * gradient k T p + (T p : ℂ) * gradient k T' p) ∧
      (conj (gradient k T p) * gradient k T' p).im ≠ 0 ∧
      (T p ≠ 0 → T' p ≠ 0 → chartGradient h p ≠ 0) := by
  have hT : (fun x => (w x).re) =ᶠ[𝓝 p] T := by
    filter_upwards [w.open_source.mem_nhds hp] with x hx using (hcoord x hx).1
  have hT' : (fun x => (w x).im) =ᶠ[𝓝 p] T' := by
    filter_upwards [w.open_source.mem_nhds hp] with x hx using (hcoord x hx).2
  obtain ⟨hsx, hsy⟩ := contMDiffOn_coordinates hw
  have hcT := ((hsx.contMDiffAt (w.open_source.mem_nhds hp)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    |>.congr_of_eventuallyEq hT.symm
  have hcT' := ((hsy.contMDiffAt (w.open_source.mem_nhds hp)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    |>.congr_of_eventuallyEq hT'.symm
  have hind : (conj (gradient k T p) * gradient k T' p).im ≠ 0 := by
    rw [im_conj_gradient, ← chartGradient_congr hT, ← chartGradient_congr hT']
    exact mul_ne_zero (pow_ne_zero 2 (hk.1 p).ne') (im_conj_chartGradient_ne_zero hw hp)
  have hg := gradient_sq_mul_sq (k := k) hcT hcT' hev
  refine ⟨hg, hind, fun h1 h2 hzero => ?_⟩
  rw [gradient, hzero, mul_zero] at hg
  have h3 := (mul_eq_zero.1 hg.symm).resolve_left
    (Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2))
  have h4 := congrArg (fun z => (conj (gradient k T p) * z).im) h3
  simp only [mul_add, mul_zero, Complex.zero_im, Complex.add_im,
    mul_left_comm (conj (gradient k T p)) (T' p : ℂ),
    mul_left_comm (conj (gradient k T p)) (T p : ℂ),
    Complex.im_ofReal_mul, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, zero_add] at h4
  exact mul_ne_zero h1 hind h4

/-- **A crossing is a centre** of index `-1`. -/
theorem exists_centre_crossing {k h T T' : S → ℝ} (hk : IsConformalFactor k)
    {w : OpenPartialHomeomorph S ℂ} (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {c : S}
    (hc : c ∈ w.source) (h0 : w c = 0) {r : ℝ} (hr : 0 < r) (hball : closedBall 0 r ⊆ w.target)
    (hcoord : ∀ x ∈ w.source, (w x).re = T x ∧ (w x).im = T' x)
    (he : ∀ q ∈ chartDisc w r, h q = T q ^ 2 * T' q ^ 2) {P : S → ℂ}
    (h1 : ∀ q ∈ chartDisc w r, T q = 0 → T' q ≠ 0 →
      P q = ((16 * (T' q ^ 2) ^ 2 : ℝ) : ℂ) * gradient k T q ^ 4)
    (h2 : ∀ q ∈ chartDisc w r, T' q = 0 → T q ≠ 0 →
      P q = ((16 * (T q ^ 2) ^ 2 : ℝ) : ℂ) * gradient k T' q ^ 4)
    (h3 : ∀ q ∈ chartDisc w r, T q ≠ 0 → T' q ≠ 0 →
      P q = (((h q ^ 2)⁻¹ : ℝ) : ℂ) * gradient k h q ^ 4) :
    ∃ e : ℝ, IsLinearCentre P c w r e (-1) (fun _ => 16) (gradient k T') (gradient k T) := by
  have hD := isOpen_chartDisc w r
  obtain ⟨hsx, hsy⟩ := contMDiffOn_coordinates hw
  have hsT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 T (chartDisc w r) :=
    ((hsx.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mono inter_subset_left).congr fun q hq =>
      (hcoord q hq.1).1.symm
  have hsT' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 T' (chartDisc w r) :=
    ((hsy.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mono inter_subset_left).congr fun q hq =>
      (hcoord q hq.1).2.symm
  have hfT := isField_gradient hk hD hsT
  have hfT' := isField_gradient hk hD hsT'
  have hcross := fun q (hq : q ∈ chartDisc w r) => gradient_crossing hk hw hcoord hq.1
    (show ∀ᶠ x in 𝓝 q, h x = T x ^ 2 * T' x ^ 2 by
      filter_upwards [hD.mem_nhds hq] with x hx using he x hx)
  obtain ⟨e, hee, hepos⟩ := exists_sign hfT hfT' hD Subset.rfl
    (isPreconnected_chartDisc ((ball_subset_closedBall).trans hball)) fun q hq => (hcross q hq).2.1
  refine ⟨e, hw, hc, h0, hr, hball, hee, continuousOn_const, fun _ _ => by norm_num, hfT', hfT,
    hepos, fun q hq => ?_, fun q hq hqc => ?_⟩
  · have h := hepos q hq
    have hTq : (fun x => (w x).re) =ᶠ[𝓝 q] T := by
      filter_upwards [w.open_source.mem_nhds hq.1] with x hx using (hcoord x hx).1
    have hTq' : (fun x => (w x).im) =ᶠ[𝓝 q] T' := by
      filter_upwards [w.open_source.mem_nhds hq.1] with x hx using (hcoord x hx).2
    rw [im_conj_gradient, ← chartGradient_congr hTq, ← chartGradient_congr hTq'] at h
    set gx := chartGradient (fun x => (w x).re) q
    set gy := chartGradient (fun x => (w x).im) q
    have hflip : (conj gy * gx).im = -(conj gx * gy).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hflip]
    have := hk.1 q
    push_cast
    nlinarith [pow_pos this 2]
  · rw [(hcoord q hq.1).1, (hcoord q hq.1).2]
    rcases eq_or_ne (T q) 0 with hT0 | hT0 <;> rcases eq_or_ne (T' q) 0 with hT'0 | hT'0
    · refine absurd (w.injOn hq.1 hc ?_) hqc
      rw [h0]
      exact Complex.ext ((hcoord q hq.1).1.trans hT0) ((hcoord q hq.1).2.trans hT'0)
    · rw [h1 q hq hT0 hT'0, hT0]
      push_cast
      ring
    · rw [h2 q hq hT'0 hT0, hT'0]
      push_cast
      ring
    · have h4 : (T q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT0
      have h5 : (T' q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'0
      rw [h3 q hq hT0 hT'0, (hcross q hq).1, he q hq]
      push_cast
      field_simp
      ring

/-- **A quadratic critical point is a centre** whose index is the product of the signs. -/
theorem exists_centre_critical {k h : S → ℝ} (hk : IsConformalFactor k) {c : S}
    {w : OpenPartialHomeomorph S ℂ} {ε₁ ε₂ : ℝ} (hq : IsQuadraticAt h c w ε₁ ε₂) {n : ℤ}
    (hn : (n : ℝ) = ε₁ * ε₂) {r : ℝ} (hr : 0 < r) (hball : closedBall 0 r ⊆ w.target)
    (hh : ContinuousOn h (chartDisc w r)) (hpos : ∀ q ∈ chartDisc w r, 0 < h q) {P : S → ℂ}
    (hP : ∀ q ∈ chartDisc w r, P q = (((h q ^ 2)⁻¹ : ℝ) : ℂ) * gradient k h q ^ 4) :
    ∃ e : ℝ, IsLinearCentre P c w r e n (fun q => (h q ^ 2)⁻¹)
      (fun q => ((2 * ε₁ : ℝ) : ℂ) * gradient k (fun x => (w x).re) q)
      (fun q => ((2 * ε₂ : ℝ) : ℂ) * gradient k (fun x => (w x).im) q) := by
  obtain ⟨hw, hc, h0, hε, heq⟩ := hq
  have hD := isOpen_chartDisc w r
  obtain ⟨hsx, hsy⟩ := contMDiffOn_coordinates hw
  have hfx := isField_gradient hk hD ((hsx.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mono
    (inter_subset_left : chartDisc w r ⊆ w.source))
  have hfy := isField_gradient hk hD ((hsy.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mono
    (inter_subset_left : chartDisc w r ⊆ w.source))
  obtain ⟨o, ho, hopos⟩ := exists_sign hfx hfy hD Subset.rfl
    (isPreconnected_chartDisc ((ball_subset_closedBall).trans hball)) fun q hq => by
      rw [im_conj_gradient]
      exact mul_ne_zero (pow_ne_zero 2 (hk.1 q).ne') (im_conj_chartGradient_ne_zero hw hq.1)
  have hn1 : ε₁ * ε₂ = 1 ∨ ε₁ * ε₂ = -1 := by
    rcases hε with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> norm_num
  have hn2 : (ε₁ * ε₂) * (ε₁ * ε₂) = 1 := by rcases hn1 with h | h <;> rw [h] <;> norm_num
  refine ⟨-(ε₁ * ε₂ * o), hw, hc, h0, hr, hball, ?_, (hh.pow 2).inv₀ fun q hq => pow_ne_zero 2
    (hpos q hq).ne', fun q hq => inv_pos.2 (pow_pos (hpos q hq) 2),
    hfx.real_mul continuousOn_const, hfy.real_mul continuousOn_const, fun q hq => ?_,
    fun q hq => ?_, fun q hq _ => ?_⟩
  · rcases hn1 with h | h <;> rcases ho with rfl | rfl <;> simp [h]
  · set gx := gradient k (fun x => (w x).re) q
    set gy := gradient k (fun x => (w x).im) q
    have : -(ε₁ * ε₂ * o) * (conj (((2 * ε₂ : ℝ) : ℂ) * gy) * (((2 * ε₁ : ℝ) : ℂ) * gx)).im =
        4 * ((ε₁ * ε₂) * (ε₁ * ε₂)) * (o * (conj gx * gy).im) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [this, hn2]
    linarith [hopos q hq]
  · have h := hopos q hq
    rw [im_conj_gradient] at h
    set gx := chartGradient (fun x => (w x).re) q
    set gy := chartGradient (fun x => (w x).im) q
    have h' : 0 < o * (conj gx * gy).im := by
      refine pos_of_mul_pos_right (a := k q ^ 2) ?_ (sq_nonneg _)
      linarith
    have hflip : (conj gy * gx).im = -(conj gx * gy).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hn, hflip]
    calc 0 < (ε₁ * ε₂) * (ε₁ * ε₂) * (o * (conj gx * gy).im) := by rw [hn2, one_mul]; exact h'
      _ = _ := by ring
  · rw [hP q hq, gradient_quadratic hw hq.1 heq]

open scoped Classical in
/-- **The phase**: at finitely many disjoint discs four times the angle of the turn, zero
elsewhere; it is continuous. -/
theorem exists_phase {P : S → ℂ} {X : Finset S} {w : S → OpenPartialHomeomorph S ℂ}
    {r e : S → ℝ} {s : S → ℤ} {m : S → S → ℝ} {A B : S → S → ℂ}
    (hc : ∀ c ∈ X, IsLinearCentre P c (w c) (r c) (e c) (s c) (m c) (A c) (B c))
    (hd : ∀ c ∈ X, ∀ c' ∈ X, c ≠ c' →
      Disjoint (chartDisc (w c) (r c)) (chartDisc (w c') (r c'))) :
    ∃ ψ : S → ℝ, Continuous ψ ∧
      (∀ c ∈ X, ∀ p ∈ chartDisc (w c) (r c),
        0 < (turned (e c) (cutOff (r c) (w c p)) (A c p) (B c p) / A c p).re ∧
        ψ p = 4 * (turned (e c) (cutOff (r c) (w c p)) (A c p) (B c p) / A c p).arg) ∧
      ∀ p, (∀ c ∈ X, p ∉ chartDisc (w c) (r c)) → ψ p = 0 := by
  set D : S → Set S := fun c => chartDisc (w c) (r c)
  set q : S → S → ℂ := fun c p => turned (e c) (cutOff (r c) (w c p)) (A c p) (B c p) / A c p
    with hq
  set ψ : S → ℝ := fun p => if h : ∃ c ∈ X, p ∈ D c then 4 * (q h.choose p).arg else 0 with hψ
  have hin : ∀ c ∈ X, ∀ p ∈ D c, ψ p = 4 * (q c p).arg := fun c hcX p hp => by
    have h : ∃ c ∈ X, p ∈ D c := ⟨c, hcX, hp⟩
    simp only [hψ, dif_pos h]
    congr 2
    by_contra hne
    exact disjoint_left.1 (hd _ h.choose_spec.1 c hcX fun h' => hne (by rw [h'])) h.choose_spec.2 hp
  have hre : ∀ c ∈ X, ∀ p ∈ D c, A c p ≠ 0 ∧ 0 < (q c p).re := fun c hcX p hp => by
    have h := (hc c hcX).side p hp
    have hA : A c p ≠ 0 := fun h0 => by simp [h0] at h
    refine ⟨hA, ?_⟩
    have hn := Complex.normSq_pos.2 hA
    obtain ⟨ht0, ht1⟩ := cutOff_mem (r c) (w c p)
    simp only [hq, turned]
    set t := cutOff (r c) (w c p)
    have : ((((1 - t : ℝ) : ℂ) * A c p + ((t * e c : ℝ) : ℂ) * (Complex.I * B c p)) / A c p).re =
        (1 - t) + t * (e c * (conj (B c p) * A c p).im) / Complex.normSq (A c p) := by
      rw [add_div, Complex.add_re, mul_div_assoc, div_self hA, mul_one, Complex.ofReal_re]
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
      ring
    rw [this]
    rcases ht1.eq_or_lt with h1 | h1
    · rw [h1, sub_self, zero_add, one_mul]
      exact div_pos h hn
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h1) (div_nonneg (mul_nonneg ht0 h.le) hn.le)
  refine ⟨ψ, continuous_iff_continuousAt.2 fun p => ?_,
    fun c hcX p hp => ⟨(hre c hcX p hp).2, hin c hcX p hp⟩, fun p hp => ?_⟩
  · by_cases hp : ∃ c ∈ X, p ∈ D c
    · obtain ⟨c, hcX, hpc⟩ := hp
      have h := hc c hcX
      have hD : IsOpen (D c) := isOpen_chartDisc _ _
      have hcut : ContinuousOn (fun x => cutOff (r c) (w c x)) (D c) :=
        (continuous_cutOff _).comp_continuousOn ((w c).continuousOn.mono inter_subset_left)
      have hcq : ContinuousOn (q c) (D c) := by
        refine ContinuousOn.congr ((continuousOn_const (c := (1 : ℂ))).sub
          (Complex.continuous_ofReal.comp_continuousOn hcut) |>.add
          (((Complex.continuous_ofReal.comp_continuousOn hcut).mul
            (continuousOn_const (c := (e c : ℂ) * Complex.I))).mul
              (h.snd.continuousOn_div h.fst hD fun x hx => (hre c hcX x hx).1))) fun x hx => ?_
        simp only [hq, turned, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
        rw [add_div, mul_div_assoc, div_self (hre c hcX x hx).1]
        push_cast
        ring
      refine (((Complex.continuousAt_arg (Or.inl (hre c hcX p hpc).2)).comp
        (hcq.continuousAt (hD.mem_nhds hpc))).const_mul 4).congr ?_
      filter_upwards [hD.mem_nhds hpc] with x hx
      exact (hin c hcX x hx).symm
    · push Not at hp
      set K : Set S := ⋃ c ∈ (X : Set S), (w c).symm '' closedBall 0 (3 * r c / 4) with hK
      have hsub : ∀ c ∈ X, closedBall 0 (3 * r c / 4) ⊆ (w c).target := fun c hcX =>
        (closedBall_subset_closedBall (by linarith [(hc c hcX).radius_pos])).trans
          (hc c hcX).closedBall_subset
      have hKc : IsClosed K := X.finite_toSet.isClosed_biUnion fun c hcX =>
        ((isCompact_closedBall _ _).image_of_continuousOn
          ((w c).continuousOn_symm.mono (hsub c hcX))).isClosed
      have hpK : p ∉ K := by
        simp only [hK, mem_iUnion₂, not_exists]
        rintro c hcX ⟨z, hz, rfl⟩
        refine hp c hcX ⟨(w c).map_target (hsub c hcX hz), ?_⟩
        rw [mem_preimage, (w c).right_inv (hsub c hcX hz), mem_ball_zero_iff]
        linarith [mem_closedBall_zero_iff.1 hz, (hc c hcX).radius_pos]
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hpK] with x hx
      by_cases hxd : ∃ c ∈ X, x ∈ D c
      · obtain ⟨c, hcX, hxc⟩ := hxd
        have hn : 3 * r c / 4 ≤ ‖w c x‖ := le_of_not_gt fun hlt => hx (mem_iUnion₂.2
          ⟨c, hcX, w c x, mem_closedBall_zero_iff.2 hlt.le, (w c).left_inv hxc.1⟩)
        rw [hin c hcX x hxc]
        simp [hq, cutOff_eq_zero (hc c hcX).radius_pos hn, turned_zero, (hre c hcX x hxc).1]
      · simp [hψ, hxd]
  · exact dif_neg fun ⟨c, hcX, hpc⟩ => hp c hcX hpc

end RegionIndex

end FloerAnalysis

end
