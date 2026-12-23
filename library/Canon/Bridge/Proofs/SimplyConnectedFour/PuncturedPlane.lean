/-
The circles round the punctures of a plane which extends over infinity have product one.
-/
import Canon.Lemmas.BranchedCover.AxisComplement
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A relation between the punctures of a sphere

For a map of a plane less finitely many points to a space, and a homomorphism of the fundamental
group of the space to a commutative group, the boundary of a rectangle has as value the product of
the values of small circles round the points inside: cut the rectangle until each piece holds one
point.  If the map extends over infinity the product over all points is one.

## Main results

* `SimplyConnectedFour.loopTransport_eq_of_homotopy`: freely homotopic curves have equal values.
* `SimplyConnectedFour.prod_circle_eq_one`: the relation.
-/

open Set Metric Canon.Skein
open scoped Real

noncomputable section

namespace SimplyConnectedFour

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X} {G : Type*} [CommGroup G]
  {ρ : FundamentalGroup X x₀ →* G}

/-- Freely homotopic closed curves have equal values in a commutative group. -/
theorem loopTransport_eq_of_homotopy (F : C(ℝ × ℝ, X)) (hF : ∀ s, F (s, 1) = F (s, 0))
    {c c' : C(ℝ, X)} (h₀ : ∀ t, c t = F (0, t)) (h₁ : ∀ t, c' t = F (1, t)) :
    transport ρ c 0 1 = transport ρ c' 0 1 := by
  let P : Path (0 : ℝ) 1 := ⟨⟨fun u => (u : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  have hs : transport ρ F (0, 1) (1, 1) = transport ρ F (0, 0) (1, 0) := by
    rw [transport_eq F (P.map (f := fun s => (s, (1 : ℝ))) (by fun_prop)),
      transport_eq F (P.map (f := fun s => (s, (0 : ℝ))) (by fun_prop))]
    exact pathValue_congr ρ _ _ fun t => hF _
  rw [show c = F.comp ⟨fun t => (0, t), by fun_prop⟩ from ContinuousMap.ext h₀,
    show c' = F.comp ⟨fun t => (1, t), by fun_prop⟩ from ContinuousMap.ext h₁, transport_comp,
    transport_comp]
  simp only [ContinuousMap.coe_mk]
  have h := (transport_mul (ρ := ρ) F (0, 0) (0, 1) (1, 1)).trans
    (transport_mul F (0, 0) (1, 0) (1, 1)).symm
  rw [hs, mul_comm] at h
  exact mul_left_cancel h

variable {U : Set ℂ} {f : C(U, X)}

/-- A segment as a path in a set which contains it. -/
def segmentPath {a b : ℂ} (h : segment ℝ a b ⊆ U) :
    Path (⟨a, h (left_mem_segment ℝ a b)⟩ : U) ⟨b, h (right_mem_segment ℝ a b)⟩ where
  toFun t := ⟨Path.segment a b t, h (by rw [← Path.range_segment]; exact mem_range_self t)⟩
  continuous_toFun := (Path.segment a b).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment a b).source
  target' := Subtype.ext (Path.segment a b).target

theorem segmentPath_mem {a b : ℂ} (h : segment ℝ a b ⊆ U) (t : unitInterval) :
    (segmentPath h t : ℂ) ∈ segment ℝ a b := by
  rw [← Path.range_segment]
  exact mem_range_self t

open Classical in
/-- The value on a segment, or one if it is not in the set. -/
def segmentValue (ρ : FundamentalGroup X x₀ →* G) (f : C(U, X)) (a b : ℂ) : G :=
  if h : segment ℝ a b ⊆ U then pathValue ρ (.mk ((segmentPath h).map f.continuous)) else 1

/-- Paths in a convex subset with the same ends have the same value. -/
theorem pathValue_eq_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hKU : K ⊆ U) {a b : U}
    (p q : Path a b) (hp : ∀ t, (p t : ℂ) ∈ K) (hq : ∀ t, (q t : ℂ) ∈ K) :
    pathValue ρ (.mk (p.map f.continuous)) = pathValue ρ (.mk (q.map f.continuous)) :=
  congrArg (pathValue ρ) (Quotient.sound ((Path.homotopic_of_segment_subset p q fun t =>
    (hK.segment_subset (hp t) (hq t)).trans hKU).map f))

/-- The segments along a broken line in a convex subset. -/
theorem segmentValue_mul {K : Set ℂ} (hK : Convex ℝ K) (hKU : K ⊆ U) {a b c : ℂ} (ha : a ∈ K)
    (hb : b ∈ K) (hc : c ∈ K) :
    segmentValue ρ f a b * segmentValue ρ f b c = segmentValue ρ f a c := by
  have hs : ∀ {u v : ℂ}, u ∈ K → v ∈ K → segment ℝ u v ⊆ U := fun hu hv =>
    (hK.segment_subset hu hv).trans hKU
  have hm : ∀ {u v : ℂ}, u ∈ K → v ∈ K → ∀ (h : segment ℝ u v ⊆ U) t,
      (segmentPath h t : ℂ) ∈ K := fun {u v} hu hv h t =>
    hK.segment_subset hu hv (segmentPath_mem h t)
  rw [segmentValue, segmentValue, segmentValue, dif_pos (hs ha hb), dif_pos (hs hb hc),
    dif_pos (hs ha hc), ← pathValue_trans, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
  refine pathValue_eq_of_convex hK hKU _ _ (fun t => ?_) (hm ha hc _)
  rw [Path.trans_apply]
  split_ifs
  · exact hm ha hb _ _
  · exact hm hb hc _ _

/-- A point gives one. -/
theorem segmentValue_self {a : ℂ} (ha : a ∈ U) : segmentValue ρ f a a = 1 :=
  mul_eq_right.1 (segmentValue_mul (convex_singleton a) (singleton_subset_iff.2 ha) rfl rfl rfl)

/-- A segment reversed. -/
theorem segmentValue_symm {a b : ℂ} (h : segment ℝ a b ⊆ U) :
    segmentValue ρ f a b * segmentValue ρ f b a = 1 := by
  rw [segmentValue_mul (convex_segment a b) h (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    (left_mem_segment ℝ a b), segmentValue_self (h (left_mem_segment ℝ a b))]

/-- A curve in a convex subset has the value of the segment between its ends. -/
theorem transport_eq_segmentValue {K : Set ℂ} (hK : Convex ℝ K) (hKU : K ⊆ U) (γ : C(ℝ, U))
    (a b : ℝ) (h : ∀ t ∈ segment ℝ a b, (γ t : ℂ) ∈ K) :
    transport ρ (f.comp γ) a b = segmentValue ρ f (γ a) (γ b) := by
  have ha := h a (left_mem_segment ℝ a b)
  have hb := h b (right_mem_segment ℝ a b)
  rw [segmentValue, dif_pos ((hK.segment_subset ha hb).trans hKU),
    transport_eq _ (Path.segment a b)]
  refine Eq.trans (b := pathValue ρ (.mk (((Path.segment a b).map γ.continuous).map f.continuous)))
    (pathValue_congr ρ _ _ fun t => rfl) ?_
  exact pathValue_eq_of_convex hK hKU _ _
    (fun t => h _ (by rw [← Path.range_segment]; exact mem_range_self t))
    (fun t => hK.segment_subset ha hb (segmentPath_mem _ t))

/-- The point with given coordinates. -/
def corner (x y : ℝ) : ℂ := ⟨x, y⟩

/-- The four sides of a rectangle. -/
def rectBoundary (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z | (z.re ∈ uIcc x₀ x₁ ∧ (z.im = y₀ ∨ z.im = y₁)) ∨ (z.im ∈ uIcc y₀ y₁ ∧ (z.re = x₀ ∨ z.re = x₁))}

/-- The value on the boundary of a rectangle, run through anticlockwise. -/
def rectValue (ρ : FundamentalGroup X x₀ →* G) (f : C(U, X)) (a b c d : ℝ) : G :=
  segmentValue ρ f (corner a c) (corner b c) * segmentValue ρ f (corner b c) (corner b d) *
    (segmentValue ρ f (corner b d) (corner a d) * segmentValue ρ f (corner a d) (corner a c))

theorem segment_hor (a b c : ℝ) :
    segment ℝ (corner a c) (corner b c) ⊆ {z | z.re ∈ uIcc a b ∧ z.im = c} := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨?_, by simp [corner, ← add_mul, hst]⟩
  simpa [corner] using (convex_uIcc a b) left_mem_uIcc right_mem_uIcc hs ht hst

theorem segment_vert (a c d : ℝ) :
    segment ℝ (corner a c) (corner a d) ⊆ {z | z.im ∈ uIcc c d ∧ z.re = a} := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨?_, by simp [corner, ← add_mul, hst]⟩
  simpa [corner] using (convex_uIcc c d) left_mem_uIcc right_mem_uIcc hs ht hst

/-- A vertical cut. -/
theorem rectValue_cut_re {a m b c d : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (h : rectBoundary a b c d ⊆ U) (hm : ∀ z : ℂ, z.re = m → z.im ∈ uIcc c d → z ∈ U) :
    rectValue ρ f a b c d = rectValue ρ f a m c d * rectValue ρ f m b c d := by
  have hsub : ∀ y, y = c ∨ y = d → segment ℝ (corner a y) (corner b y) ⊆ U := fun y hy z hz => by
    obtain ⟨h1, h2⟩ := segment_hor a b y hz
    exact h (Or.inl ⟨h1, h2 ▸ hy⟩)
  have hmem : ∀ y, corner m y ∈ segment ℝ (corner a y) (corner b y) := fun y => by
    have hms : m ∈ segment ℝ a b := by
      rw [segment_eq_Icc (ham.trans hmb)]
      exact ⟨ham, hmb⟩
    obtain ⟨s, t, hs, ht, hst, e⟩ := hms
    refine ⟨s, t, hs, ht, hst, Complex.ext ?_ ?_⟩ <;> simp [corner, ← add_mul, hst]
    simpa using e
  have hcol : ∀ y, y = c ∨ y = d → ∀ {u v w : ℂ}, u ∈ segment ℝ (corner a y) (corner b y) →
      v ∈ segment ℝ (corner a y) (corner b y) → w ∈ segment ℝ (corner a y) (corner b y) →
      segmentValue ρ f u v * segmentValue ρ f v w = segmentValue ρ f u w :=
    fun y hy _ _ _ => segmentValue_mul (convex_segment _ _) (hsub y hy)
  have e := segmentValue_symm (ρ := ρ) (f := f) (a := corner m c) (b := corner m d) fun z hz => by
    obtain ⟨h1, h2⟩ := segment_vert m c d hz
    exact hm z h2 h1
  simp only [rectValue]
  rw [← hcol c (Or.inl rfl) (left_mem_segment ℝ _ _) (hmem c) (right_mem_segment ℝ _ _),
    ← hcol d (Or.inr rfl) (right_mem_segment ℝ _ _) (hmem d) (left_mem_segment ℝ _ _)]
  generalize segmentValue ρ f (corner a c) (corner m c) = A
  generalize segmentValue ρ f (corner m c) (corner b c) = A'
  generalize segmentValue ρ f (corner b c) (corner b d) = B
  generalize segmentValue ρ f (corner b d) (corner m d) = C'
  generalize segmentValue ρ f (corner m d) (corner a d) = C
  generalize segmentValue ρ f (corner a d) (corner a c) = D
  calc A * A' * B * (C' * C * D)
      = A * A' * B * (C' * C * D) * (segmentValue ρ f (corner m c) (corner m d) *
          segmentValue ρ f (corner m d) (corner m c)) := by rw [e, mul_one]
    _ = _ := by ac_rfl

/-- A horizontal cut. -/
theorem rectValue_cut_im {a b c m d : ℝ} (hcm : c ≤ m) (hmd : m ≤ d)
    (h : rectBoundary a b c d ⊆ U) (hm : ∀ z : ℂ, z.im = m → z.re ∈ uIcc a b → z ∈ U) :
    rectValue ρ f a b c d = rectValue ρ f a b c m * rectValue ρ f a b m d := by
  have hsub : ∀ x, x = a ∨ x = b → segment ℝ (corner x c) (corner x d) ⊆ U := fun x hx z hz => by
    obtain ⟨h1, h2⟩ := segment_vert x c d hz
    exact h (Or.inr ⟨h1, h2 ▸ hx⟩)
  have hmem : ∀ x, corner x m ∈ segment ℝ (corner x c) (corner x d) := fun x => by
    have hms : m ∈ segment ℝ c d := by
      rw [segment_eq_Icc (hcm.trans hmd)]
      exact ⟨hcm, hmd⟩
    obtain ⟨s, t, hs, ht, hst, e⟩ := hms
    refine ⟨s, t, hs, ht, hst, Complex.ext ?_ ?_⟩ <;> simp [corner, ← add_mul, hst]
    simpa using e
  have hcol : ∀ x, x = a ∨ x = b → ∀ {u v w : ℂ}, u ∈ segment ℝ (corner x c) (corner x d) →
      v ∈ segment ℝ (corner x c) (corner x d) → w ∈ segment ℝ (corner x c) (corner x d) →
      segmentValue ρ f u v * segmentValue ρ f v w = segmentValue ρ f u w :=
    fun x hx _ _ _ => segmentValue_mul (convex_segment _ _) (hsub x hx)
  have e := segmentValue_symm (ρ := ρ) (f := f) (a := corner a m) (b := corner b m) fun z hz => by
    obtain ⟨h1, h2⟩ := segment_hor a b m hz
    exact hm z h2 h1
  simp only [rectValue]
  rw [← hcol b (Or.inr rfl) (left_mem_segment ℝ _ _) (hmem b) (right_mem_segment ℝ _ _),
    ← hcol a (Or.inl rfl) (right_mem_segment ℝ _ _) (hmem a) (left_mem_segment ℝ _ _)]
  generalize segmentValue ρ f (corner a c) (corner b c) = A
  generalize segmentValue ρ f (corner b c) (corner b m) = B
  generalize segmentValue ρ f (corner b m) (corner b d) = B'
  generalize segmentValue ρ f (corner b d) (corner a d) = C
  generalize segmentValue ρ f (corner a d) (corner a m) = D'
  generalize segmentValue ρ f (corner a m) (corner a c) = D
  calc A * (B * B') * (C * (D' * D))
      = A * (B * B') * (C * (D' * D)) * (segmentValue ρ f (corner a m) (corner b m) *
          segmentValue ρ f (corner b m) (corner a m)) := by rw [e, mul_one]
    _ = _ := by ac_rfl

/-- An empty rectangle gives one. -/
theorem rectValue_eq_one {a b c d : ℝ}
    (h : ∀ z : ℂ, z.re ∈ uIcc a b → z.im ∈ uIcc c d → z ∈ U) : rectValue ρ f a b c d = 1 := by
  have hK : Convex ℝ (uIcc a b ×ℂ uIcc c d) :=
    ((convex_uIcc a b).linear_preimage Complex.reLm).inter
      ((convex_uIcc c d).linear_preimage Complex.imLm)
  have hKU : uIcc a b ×ℂ uIcc c d ⊆ U := fun z hz => h z hz.1 hz.2
  have hc : ∀ {x y}, x ∈ uIcc a b → y ∈ uIcc c d → corner x y ∈ uIcc a b ×ℂ uIcc c d :=
    fun hx hy => ⟨hx, hy⟩
  rw [rectValue, segmentValue_mul hK hKU (hc left_mem_uIcc left_mem_uIcc)
      (hc right_mem_uIcc left_mem_uIcc) (hc right_mem_uIcc right_mem_uIcc),
    segmentValue_mul hK hKU (hc right_mem_uIcc right_mem_uIcc) (hc left_mem_uIcc right_mem_uIcc)
      (hc left_mem_uIcc left_mem_uIcc),
    segmentValue_mul hK hKU (hc left_mem_uIcc left_mem_uIcc) (hc right_mem_uIcc right_mem_uIcc)
      (hc left_mem_uIcc left_mem_uIcc), segmentValue_self (hKU (hc left_mem_uIcc left_mem_uIcc))]

/-- The circle round `p` of radius `r`, from direction `-3π/4`. -/
def circleCurve (p : ℂ) (r : ℝ) : C(ℝ, ℂ) :=
  ⟨fun t => p + r * Complex.exp (((2 * π * t - 3 * π / 4 : ℝ) : ℂ) * Complex.I), by fun_prop⟩

/-- The circle of radius `√2 s` lies in a ball of radius `2 r` and misses its centre. -/
theorem circleCurve_mem {p : ℂ} {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (t : ℝ) :
    circleCurve p (√2 * s) t ∈ closedBall p (2 * r) ∧ circleCurve p (√2 * s) t ≠ p := by
  have hr0 : 0 < √2 := Real.sqrt_pos.2 two_pos
  refine ⟨?_, fun h => ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    simp only [circleCurve, ContinuousMap.coe_mk, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, abs_of_pos hs]
    nlinarith [Real.sqrt_le_iff.2 (⟨by norm_num, by norm_num⟩ : (0:ℝ) ≤ 2 ∧ (2:ℝ) ≤ 2 ^ 2)]
  · simp [circleCurve, hs.ne', hr0.ne'] at h

/-- A rectangle round a single puncture is worth the circle round it. -/
theorem rectValue_eq_circle {p : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ closedBall p (2 * s), z ≠ p → z ∈ U) (c : C(ℝ, U))
    (hc : ∀ t, (c t : ℂ) = circleCurve p (√2 * s) t) :
    rectValue ρ f (p.re - s) (p.re + s) (p.im - s) (p.im + s) = transport ρ (f.comp c) 0 1 := by
  have hr0 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hre : ∀ t, (c t : ℂ).re = p.re + √2 * s * Real.cos (2 * π * t - 3 * π / 4) ∧
      (c t : ℂ).im = p.im + √2 * s * Real.sin (2 * π * t - 3 * π / 4) := fun t => by
    rw [hc]
    constructor <;> simp only [circleCurve, ContinuousMap.coe_mk, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  have hball : ∀ t, (c t : ℂ) ∈ closedBall p (2 * s) := fun t =>
    (hc t).symm ▸ (circleCurve_mem hs le_rfl t).1
  have hcs : ∀ (θ : ℝ), θ ∈ Icc (-(π / 4)) (π / 4) → 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  -- the quarters: below, right, above, left
  have hquarter : ∀ (L : ℂ →L[ℝ] ℝ) (a b : ℝ), a ≤ b → (∀ t ∈ Icc a b, 0 < L ((c t : ℂ) - p)) →
      segmentValue ρ f (c a) (c b) = transport ρ (f.comp c) a b := by
    intro L a b hab hpos
    refine (transport_eq_segmentValue (K := closedBall p (2 * s) ∩ {z | L p < L z})
      ((convex_closedBall p _).inter (convex_halfSpace_gt L.isBoundedLinearMap.toIsLinearMap _))
      (fun z hz => h z hz.1 fun he => lt_irrefl _ (he ▸ hz.2 : L p < L p)) c a b fun t ht => ?_).symm
    rw [segment_eq_Icc hab] at ht
    refine ⟨hball t, ?_⟩
    have := hpos t ht
    rw [map_sub, sub_pos] at this
    exact this
  have ev : ∀ (t : ℝ) (x y : ℝ), Real.cos (2 * π * t - 3 * π / 4) = x / √2 →
      Real.sin (2 * π * t - 3 * π / 4) = y / √2 →
      (c t : ℂ) = corner (p.re + s * x) (p.im + s * y) := fun t x y hx hy =>
    Complex.ext (by rw [(hre t).1, hx]; simp [corner]; field_simp)
      (by rw [(hre t).2, hy]; simp [corner]; field_simp)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have c₀ := ev 0 (-1) (-1)
    (by rw [show 2 * π * 0 - 3 * π / 4 = -(π - π / 4) by ring, Real.cos_neg, Real.cos_pi_sub,
      Real.cos_pi_div_four]; field_simp; linarith)
    (by rw [show 2 * π * 0 - 3 * π / 4 = -(π - π / 4) by ring, Real.sin_neg, Real.sin_pi_sub,
      Real.sin_pi_div_four]; field_simp; linarith)
  have c₁ := ev (1 / 4) 1 (-1)
    (by rw [show 2 * π * (1 / 4) - 3 * π / 4 = -(π / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]; field_simp; linarith)
    (by rw [show 2 * π * (1 / 4) - 3 * π / 4 = -(π / 4) by ring, Real.sin_neg,
      Real.sin_pi_div_four]; field_simp; linarith)
  have c₂ := ev (1 / 2) 1 1
    (by rw [show 2 * π * (1 / 2) - 3 * π / 4 = π / 4 by ring, Real.cos_pi_div_four]; field_simp;
        linarith)
    (by rw [show 2 * π * (1 / 2) - 3 * π / 4 = π / 4 by ring, Real.sin_pi_div_four]; field_simp;
        linarith)
  have c₃ := ev (3 / 4) (-1) 1
    (by rw [show 2 * π * (3 / 4) - 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]; field_simp; linarith)
    (by rw [show 2 * π * (3 / 4) - 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]; field_simp; linarith)
  have c₄ : (c 1 : ℂ) = c 0 := by
    rw [hc, hc]
    simp only [circleCurve, ContinuousMap.coe_mk]
    rw [show ((2 * π * 1 - 3 * π / 4 : ℝ) : ℂ) * Complex.I =
      ((2 * π * 0 - 3 * π / 4 : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have q₁ := hquarter (-Complex.imCLM) 0 (1 / 4) (by norm_num) fun t ht => by
    have := hcs (2 * π * t - π / 4) ⟨by nlinarith [ht.1, Real.pi_pos],
      by nlinarith [ht.2, Real.pi_pos]⟩
    rw [show 2 * π * t - π / 4 = 2 * π * t - 3 * π / 4 + π / 2 by ring, Real.cos_add_pi_div_two]
      at this
    simp only [neg_apply, Complex.imCLM_apply, Complex.sub_im, (hre t).2]
    nlinarith [mul_pos hr0 hs]
  have q₂ := hquarter Complex.reCLM (1 / 4) (1 / 2) (by norm_num) fun t ht => by
    have := hcs (2 * π * t - 3 * π / 4) ⟨by nlinarith [ht.1, Real.pi_pos],
      by nlinarith [ht.2, Real.pi_pos]⟩
    simp only [Complex.reCLM_apply, Complex.sub_re, (hre t).1]
    nlinarith [mul_pos hr0 hs]
  have q₃ := hquarter Complex.imCLM (1 / 2) (3 / 4) (by norm_num) fun t ht => by
    have := hcs (2 * π * t - 3 * π / 4 - π / 2) ⟨by nlinarith [ht.1, Real.pi_pos],
      by nlinarith [ht.2, Real.pi_pos]⟩
    rw [Real.cos_sub_pi_div_two] at this
    simp only [Complex.imCLM_apply, Complex.sub_im, (hre t).2]
    nlinarith [mul_pos hr0 hs]
  have q₄ := hquarter (-Complex.reCLM) (3 / 4) 1 (by norm_num) fun t ht => by
    have := hcs (2 * π * t - 3 * π / 4 - π) ⟨by nlinarith [ht.1, Real.pi_pos],
      by nlinarith [ht.2, Real.pi_pos]⟩
    rw [Real.cos_sub_pi] at this
    simp only [neg_apply, Complex.reCLM_apply, Complex.sub_re, (hre t).1]
    nlinarith [mul_pos hr0 hs]
  rw [c₄] at q₄
  rw [c₀, c₁] at q₁
  rw [c₁, c₂] at q₂
  rw [c₂, c₃] at q₃
  rw [c₃, c₀] at q₄
  simp only [← sub_eq_add_neg, mul_neg, mul_one] at q₁ q₂ q₃ q₄
  rw [rectValue, q₁, q₂, q₃, q₄, transport_mul, transport_mul, transport_mul]

/-- A rectangle round a single puncture has the value of any small circle round it. -/
theorem rectValue_eq_circle_of_single {p : ℂ} {a b u v r : ℝ} (hr : 0 < r)
    (hball : ∀ z ∈ closedBall p (2 * r), z ≠ p → z ∈ U) (ha : a < p.re) (hb : p.re < b)
    (hu : u < p.im) (hv : p.im < v)
    (hfree : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc u v → z ≠ p → z ∈ U) (c : C(ℝ, U))
    (hc : ∀ t, (c t : ℂ) = circleCurve p (√2 * r) t) :
    rectValue ρ f a b u v = transport ρ (f.comp c) 0 1 := by
  obtain ⟨s, hs, hsr, hs'⟩ : ∃ s, 0 < s ∧ s ≤ r ∧ (a < p.re - s ∧ p.re + s < b) ∧
      u < p.im - s ∧ p.im + s < v := by
    obtain ⟨m, hm, hmlt⟩ : ∃ m, 0 < m ∧ m ≤ r ∧ m ≤ p.re - a ∧ m ≤ b - p.re ∧
        m ≤ p.im - u ∧ m ≤ v - p.im :=
      ⟨min r (min (min (p.re - a) (b - p.re)) (min (p.im - u) (v - p.im))),
        lt_min hr (lt_min (lt_min (by linarith) (by linarith))
          (lt_min (by linarith) (by linarith))),
        min_le_left _ _, by simp, by simp, by simp, by simp⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := hmlt
    exact ⟨m / 2, by linarith, by linarith, ⟨by linarith, by linarith⟩, by linarith,
      by linarith⟩
  obtain ⟨⟨sa, sb⟩, su, sv⟩ := hs'
  have hbd : rectBoundary a b u v ⊆ U := by
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [uIcc_of_le (by linarith)] at h1
      refine hfree z h1 ?_ fun he => ?_
      · rcases h2 with e | e <;> rw [e] <;> exact ⟨by linarith, by linarith⟩
      · rw [he] at h2
        rcases h2 with e | e <;> linarith
    · rw [uIcc_of_le (by linarith)] at h1
      refine hfree z ?_ h1 fun he => ?_
      · rcases h2 with e | e <;> rw [e] <;> exact ⟨by linarith, by linarith⟩
      · rw [he] at h2
        rcases h2 with e | e <;> linarith
  have huv : u ≤ v := by linarith
  have hab : a ≤ b := by linarith
  rw [rectValue_cut_re (m := p.re - s) (by linarith) (by linarith) hbd fun z hz hzi => hfree z
      (by rw [hz]; exact ⟨by linarith, by linarith⟩) (by rwa [uIcc_of_le huv] at hzi)
      fun he => by rw [he] at hz; linarith,
    rectValue_eq_one (a := a) (b := p.re - s) fun z h1 h2 => hfree z
      (by rw [uIcc_of_le (by linarith)] at h1; exact ⟨h1.1, by linarith [h1.2]⟩)
      (by rwa [uIcc_of_le huv] at h2)
      fun he => by rw [uIcc_of_le (by linarith), he] at h1; linarith [h1.2], one_mul]
  rw [rectValue_cut_re (a := p.re - s) (m := p.re + s) (b := b) (by linarith) (by linarith)
      ?bd1 fun z hz hzi => hfree z (by rw [hz]; exact ⟨by linarith, by linarith⟩)
      (by rwa [uIcc_of_le huv] at hzi) fun he => by rw [he] at hz; linarith,
    rectValue_eq_one (a := p.re + s) (b := b) fun z h1 h2 => hfree z
      (by rw [uIcc_of_le (by linarith)] at h1; exact ⟨by linarith [h1.1], h1.2⟩)
      (by rwa [uIcc_of_le huv] at h2)
      fun he => by rw [uIcc_of_le (by linarith), he] at h1; linarith [h1.1], mul_one]
  case bd1 =>
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [uIcc_of_le (by linarith)] at h1
      exact hbd (Or.inl ⟨(uIcc_of_le hab).symm ▸ ⟨by linarith [h1.1], h1.2⟩, h2⟩)
    · rw [uIcc_of_le huv] at h1
      refine hfree z ?_ h1 fun he => ?_
      · rcases h2 with e | e <;> rw [e] <;> exact ⟨by linarith, by linarith⟩
      · rw [he] at h2
        rcases h2 with e | e <;> linarith
  rw [rectValue_cut_im (c := u) (m := p.im - s) (d := v) (by linarith) (by linarith) ?bd2
      fun z hz hzr => hfree z
        (by rw [uIcc_of_le (by linarith)] at hzr
            exact ⟨by linarith [hzr.1], by linarith [hzr.2]⟩)
        (by rw [hz]; exact ⟨by linarith, by linarith⟩) fun he => by rw [he] at hz; linarith,
    rectValue_eq_one (c := u) (d := p.im - s) fun z h1 h2 => hfree z
      (by rw [uIcc_of_le (by linarith)] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (by rw [uIcc_of_le (by linarith)] at h2; exact ⟨h2.1, by linarith [h2.2]⟩)
      fun he => by rw [uIcc_of_le (by linarith), he] at h2; linarith [h2.2], one_mul]
  case bd2 =>
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [uIcc_of_le (by linarith)] at h1
      exact hbd (Or.inl ⟨(uIcc_of_le hab).symm ▸
        ⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩)
    · rw [uIcc_of_le huv] at h1
      refine hfree z ?_ h1 fun he => ?_
      · rcases h2 with e | e <;> rw [e] <;> exact ⟨by linarith, by linarith⟩
      · rw [he] at h2
        rcases h2 with e | e <;> linarith
  rw [rectValue_cut_im (c := p.im - s) (m := p.im + s) (d := v) (by linarith) (by linarith)
      ?bd3 fun z hz hzr => hfree z
        (by rw [uIcc_of_le (by linarith)] at hzr
            exact ⟨by linarith [hzr.1], by linarith [hzr.2]⟩)
        (by rw [hz]; exact ⟨by linarith, by linarith⟩) fun he => by rw [he] at hz; linarith,
    rectValue_eq_one (c := p.im + s) (d := v) fun z h1 h2 => hfree z
      (by rw [uIcc_of_le (by linarith)] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (by rw [uIcc_of_le (by linarith)] at h2; exact ⟨by linarith [h2.1], h2.2⟩)
      fun he => by rw [uIcc_of_le (by linarith), he] at h2; linarith [h2.1], mul_one]
  case bd3 =>
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [uIcc_of_le (by linarith)] at h1
      refine hfree z ⟨by linarith [h1.1], by linarith [h1.2]⟩ ?_ fun he => ?_
      · rcases h2 with e | e <;> rw [e] <;> exact ⟨by linarith, by linarith⟩
      · rw [he] at h2
        rcases h2 with e | e <;> linarith
    · rw [uIcc_of_le (by linarith)] at h1
      refine hfree z ?_ ⟨by linarith [h1.1], h1.2⟩ fun he => ?_
      · rcases h2 with e | e <;> rw [e] <;> exact ⟨by linarith, by linarith⟩
      · rw [he] at h2
        rcases h2 with e | e <;> linarith
  have hU := hball
  let cs : C(ℝ, ↥U) := ⟨fun t => ⟨circleCurve p (√2 * s) t,
      hU _ (circleCurve_mem hs hsr t).1 (circleCurve_mem hs hsr t).2⟩,
    (circleCurve p (√2 * s)).continuous.subtype_mk _⟩
  rw [rectValue_eq_circle hs (fun z hz => hU z (closedBall_subset_closedBall (by linarith) hz))
    cs fun t => rfl]
  -- concentric circles
  let R : ℝ → ℝ := fun x => s + max 0 (min 1 x) * (r - s)
  have hR : ∀ x, 0 < R x ∧ R x ≤ r := fun x => by
    have h1 : max 0 (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h2 : 0 ≤ max 0 (min 1 x) := le_max_left _ _
    constructor <;> simp only [R] <;> nlinarith
  refine loopTransport_eq_of_homotopy (f.comp ⟨fun q : ℝ × ℝ =>
    (⟨circleCurve p (√2 * R q.1) q.2, hU _ (circleCurve_mem (hR q.1).1 (hR q.1).2 q.2).1
      (circleCurve_mem (hR q.1).1 (hR q.1).2 q.2).2⟩ : ↥U), by
    refine Continuous.subtype_mk ?_ _
    simp only [circleCurve, ContinuousMap.coe_mk, R]
    fun_prop⟩) (fun x => congrArg f (Subtype.ext ?_)) (fun t => congrArg f (Subtype.ext ?_))
    fun t => congrArg f (Subtype.ext ?_)
  · simp only [circleCurve, ContinuousMap.coe_mk]
    rw [show ((2 * π * 1 - 3 * π / 4 : ℝ) : ℂ) * Complex.I =
      ((2 * π * 0 - 3 * π / 4 : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · simp [cs, R]
  · simp [hc, R]

variable {P : Finset ℂ}

/-- **A rectangle** is worth the product of the circles round the punctures inside. -/
theorem rectValue_eq_prod {f : C(↥(↑P : Set ℂ)ᶜ, X)} (r : ℂ → ℝ) (hr : ∀ p ∈ P, 0 < r p)
    (hdisj : ∀ p ∈ P, ∀ z ∈ closedBall p (2 * r p), z ≠ p → z ∉ P)
    (c : ℂ → C(ℝ, ↥(↑P : Set ℂ)ᶜ))
    (hc : ∀ p ∈ P, ∀ t, (c p t : ℂ) = circleCurve p (√2 * r p) t) :
    ∀ (S : Finset ℂ) (a b u v : ℝ), S ⊆ P →
      (∀ p ∈ P, p.re ∈ Icc a b → p.im ∈ Icc u v → p ∈ S) →
      (∀ p ∈ S, p.re ∈ Ioo a b ∧ p.im ∈ Ioo u v) → a ≤ b → u ≤ v →
      rectBoundary a b u v ⊆ (↑P : Set ℂ)ᶜ →
      rectValue ρ f a b u v = ∏ p ∈ S, transport ρ (f.comp (c p)) 0 1 := by
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro a b u v hSP hin hS hab huv hbd
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · rw [Finset.prod_empty, rectValue_eq_one]
      intro z hzr hzi hz
      rw [uIcc_of_le hab] at hzr
      rw [uIcc_of_le huv] at hzi
      exact absurd (hin z hz hzr hzi) (Finset.notMem_empty z)
    by_cases hone : ∀ q ∈ S, q = p
    · -- a single puncture
      obtain rfl : S = {p} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp, hone⟩
      obtain ⟨⟨ha, hb⟩, hu, hv⟩ := hS p (Finset.mem_singleton_self p)
      have hpP : p ∈ P := hSP (Finset.mem_singleton_self p)
      rw [Finset.prod_singleton]
      exact rectValue_eq_circle_of_single (hr p hpP) (hdisj p hpP) ha hb hu hv
        (fun z h1 h2 hne hz => hne (Finset.mem_singleton.1 (hin z hz h1 h2))) (c p) (hc p hpP)
    · push Not at hone
      obtain ⟨q, hq, hqp⟩ := hone
      have key : ∀ (g : ℂ → ℝ), g p < g q → ∃ m, g p < m ∧ m < g q ∧ ∀ z ∈ P, g z ≠ m := by
        intro g hlt
        obtain ⟨m, ⟨h1, h2⟩, h3⟩ :=
          (Ioo_infinite hlt).exists_notMem_finset (P.image g)
        exact ⟨m, h1, h2, fun z hz he => h3 (he ▸ Finset.mem_image_of_mem g hz)⟩
      wlog hlt : p.re < q.re ∨ (p.re = q.re ∧ p.im < q.im) generalizing p q
      · refine this q hq p hp hqp.symm (fun g h => ?_) ?_
        · obtain ⟨m, ⟨h1, h2⟩, h3⟩ :=
            (Ioo_infinite h).exists_notMem_finset (P.image g)
          exact ⟨m, h1, h2, fun z hz he => h3 (he ▸ Finset.mem_image_of_mem g hz)⟩
        · rw [not_or, not_and, not_lt, not_lt] at hlt
          rcases hlt.1.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, (hlt.2 h.symm).lt_of_ne fun he => hqp (Complex.ext h he)⟩
      obtain ⟨hpr, hpi⟩ := hS p hp
      obtain ⟨hqr, hqi⟩ := hS q hq
      rcases hlt with h | ⟨-, h⟩
      · obtain ⟨m, hm₁, hm₂, hm⟩ := key Complex.re h
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun z => z.re < m),
          rectValue_cut_re (m := m) (by linarith [hpr.1]) (by linarith [hqr.2]) hbd
            fun z hz _ hzP => hm z hzP hz,
          ih (S.filter fun z => z.re < m) (Finset.filter_ssubset.2 ⟨q, hq, by linarith⟩) a m u v
            ((Finset.filter_subset _ _).trans hSP) (fun z hz h1 h2 => Finset.mem_filter.2
              ⟨hin z hz ⟨h1.1, by linarith [h1.2, hqr.2]⟩ h2, h1.2.lt_of_ne (hm z hz)⟩)
            (fun z hz => ?sA) (by linarith [hpr.1]) huv ?bA,
          ih (S.filter fun z => ¬ z.re < m) (Finset.filter_ssubset.2 ⟨p, hp, by simpa⟩) m b u v
            ((Finset.filter_subset _ _).trans hSP) (fun z hz h1 h2 => Finset.mem_filter.2
              ⟨hin z hz ⟨by linarith [h1.1, hpr.1], h1.2⟩ h2, not_lt.2 h1.1⟩)
            (fun z hz => ?sB) (by linarith [hqr.2]) huv ?bB]
        case sA =>
          obtain ⟨hzS, hzm⟩ := Finset.mem_filter.1 hz
          exact ⟨⟨(hS z hzS).1.1, hzm⟩, (hS z hzS).2⟩
        case bA =>
          rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [uIcc_of_le (by linarith [hpr.1])] at h1
            exact hbd (Or.inl ⟨(uIcc_of_le hab).symm ▸ ⟨h1.1, by linarith [h1.2, hqr.2]⟩, h2⟩)
          · rcases h2 with e | e
            · exact hbd (Or.inr ⟨h1, Or.inl e⟩)
            · exact fun hzP => hm z hzP e
        case sB =>
          obtain ⟨hzS, hzm⟩ := Finset.mem_filter.1 hz
          exact ⟨⟨(not_lt.1 hzm).lt_of_ne' (hm z (hSP hzS)), (hS z hzS).1.2⟩, (hS z hzS).2⟩
        case bB =>
          rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [uIcc_of_le (by linarith [hqr.2])] at h1
            exact hbd (Or.inl ⟨(uIcc_of_le hab).symm ▸ ⟨by linarith [h1.1, hpr.1], h1.2⟩, h2⟩)
          · rcases h2 with e | e
            · exact fun hzP => hm z hzP e
            · exact hbd (Or.inr ⟨h1, Or.inr e⟩)
      · obtain ⟨m, hm₁, hm₂, hm⟩ := key Complex.im h
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun z => z.im < m),
          rectValue_cut_im (m := m) (by linarith [hpi.1]) (by linarith [hqi.2]) hbd
            fun z hz _ hzP => hm z hzP hz,
          ih (S.filter fun z => z.im < m) (Finset.filter_ssubset.2 ⟨q, hq, by linarith⟩) a b u m
            ((Finset.filter_subset _ _).trans hSP) (fun z hz h1 h2 => Finset.mem_filter.2
              ⟨hin z hz h1 ⟨h2.1, by linarith [h2.2, hqi.2]⟩, h2.2.lt_of_ne (hm z hz)⟩)
            (fun z hz => ?sA) hab (by linarith [hpi.1]) ?bA,
          ih (S.filter fun z => ¬ z.im < m) (Finset.filter_ssubset.2 ⟨p, hp, by simpa⟩) a b m v
            ((Finset.filter_subset _ _).trans hSP) (fun z hz h1 h2 => Finset.mem_filter.2
              ⟨hin z hz h1 ⟨by linarith [h2.1, hpi.1], h2.2⟩, not_lt.2 h2.1⟩)
            (fun z hz => ?sB) hab (by linarith [hqi.2]) ?bB]
        case sA =>
          obtain ⟨hzS, hzm⟩ := Finset.mem_filter.1 hz
          exact ⟨(hS z hzS).1, (hS z hzS).2.1, hzm⟩
        case bA =>
          rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases h2 with e | e
            · exact hbd (Or.inl ⟨h1, Or.inl e⟩)
            · exact fun hzP => hm z hzP e
          · rw [uIcc_of_le (by linarith [hpi.1])] at h1
            exact hbd (Or.inr ⟨(uIcc_of_le huv).symm ▸ ⟨h1.1, by linarith [h1.2, hqi.2]⟩, h2⟩)
        case sB =>
          obtain ⟨hzS, hzm⟩ := Finset.mem_filter.1 hz
          exact ⟨(hS z hzS).1, (not_lt.1 hzm).lt_of_ne' (hm z (hSP hzS)), (hS z hzS).2.2⟩
        case bB =>
          rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases h2 with e | e
            · exact fun hzP => hm z hzP e
            · exact hbd (Or.inl ⟨h1, Or.inr e⟩)
          · rw [uIcc_of_le (by linarith [hqi.2])] at h1
            exact hbd (Or.inr ⟨(uIcc_of_le huv).symm ▸ ⟨by linarith [h1.1, hpi.1], h1.2⟩, h2⟩)

/-- **The relation.**  If the map extends over infinity the circles round all punctures have
product one. -/
theorem prod_circle_eq_one {f : C(↥(↑P : Set ℂ)ᶜ, X)} (g : C(ℂ, X)) {R : ℝ} (hR : 0 < R)
    (hg : ∀ z : ↥(↑P : Set ℂ)ᶜ, R ≤ ‖(z : ℂ)‖ → f z = g (z : ℂ)⁻¹)
    (hP : ∀ p ∈ P, ‖p‖ < R) (r : ℂ → ℝ) (hr : ∀ p ∈ P, 0 < r p)
    (hdisj : ∀ p ∈ P, ∀ z ∈ closedBall p (2 * r p), z ≠ p → z ∉ P)
    (c : ℂ → C(ℝ, ↥(↑P : Set ℂ)ᶜ))
    (hc : ∀ p ∈ P, ∀ t, (c p t : ℂ) = circleCurve p (√2 * r p) t) :
    ∏ p ∈ P, transport ρ (f.comp (c p)) 0 1 = 1 := by
  have hout : ∀ z : ℂ, z ∈ rectBoundary (-R) R (-R) R → R ≤ ‖z‖ := by
    rintro z (⟨-, h | h⟩ | ⟨-, h | h⟩)
    · exact le_trans (by rw [h, abs_neg, abs_of_pos hR]) (Complex.abs_im_le_norm z)
    · exact le_trans (by rw [h, abs_of_pos hR]) (Complex.abs_im_le_norm z)
    · exact le_trans (by rw [h, abs_neg, abs_of_pos hR]) (Complex.abs_re_le_norm z)
    · exact le_trans (by rw [h, abs_of_pos hR]) (Complex.abs_re_le_norm z)
  have hbd : rectBoundary (-R) R (-R) R ⊆ (↑P : Set ℂ)ᶜ := fun z hz hzP =>
    absurd (hout z hz) (not_le.2 (hP z hzP))
  have hin : ∀ p ∈ P, p.re ∈ Ioo (-R) R ∧ p.im ∈ Ioo (-R) R := fun p hp =>
    ⟨abs_lt.1 ((Complex.abs_re_le_norm p).trans_lt (hP p hp)),
      abs_lt.1 ((Complex.abs_im_le_norm p).trans_lt (hP p hp))⟩
  rw [← rectValue_eq_prod r hr hdisj c hc P (-R) R (-R) R subset_rfl (fun p hp _ _ => hp) hin
    (by linarith) (by linarith) hbd]
  have hE : ∀ {a b : ℂ}, segment ℝ a b ⊆ rectBoundary (-R) R (-R) R →
      segmentValue ρ f a b = transport ρ g a⁻¹ b⁻¹ := fun {a b} hab => by
    have h0 : ∀ t, Path.segment a b t ≠ 0 := fun t h => by
      have := hout _ (hab (by rw [← Path.range_segment]; exact mem_range_self t))
      rw [h, norm_zero] at this
      linarith
    let γ : Path a⁻¹ b⁻¹ :=
      { toFun := fun t => (Path.segment a b t)⁻¹
        continuous_toFun := (Path.segment a b).continuous.inv₀ h0
        source' := by simp
        target' := by simp }
    rw [segmentValue, dif_pos (hab.trans hbd), transport_eq g γ]
    exact pathValue_congr ρ _ _ fun t => hg _ (hout _ (hab (segmentPath_mem _ t)))
  have hor : ∀ {a b c : ℝ}, a ∈ uIcc (-R) R → b ∈ uIcc (-R) R → c = -R ∨ c = R →
      segment ℝ (corner a c) (corner b c) ⊆ rectBoundary (-R) R (-R) R :=
    fun {a b c} ha hb hc z hz => by
      obtain ⟨h1, h2⟩ := segment_hor a b c hz
      exact Or.inl ⟨uIcc_subset_uIcc ha hb h1, h2 ▸ hc⟩
  have ver : ∀ {a b c : ℝ}, a ∈ uIcc (-R) R → b ∈ uIcc (-R) R → c = -R ∨ c = R →
      segment ℝ (corner c a) (corner c b) ⊆ rectBoundary (-R) R (-R) R :=
    fun {a b c} ha hb hc z hz => by
      obtain ⟨h1, h2⟩ := segment_vert c a b hz
      exact Or.inr ⟨uIcc_subset_uIcc ha hb h1, h2 ▸ hc⟩
  rw [rectValue, hE (hor left_mem_uIcc right_mem_uIcc (Or.inl rfl)),
    hE (ver left_mem_uIcc right_mem_uIcc (Or.inr rfl)),
    hE (hor right_mem_uIcc left_mem_uIcc (Or.inr rfl)),
    hE (ver right_mem_uIcc left_mem_uIcc (Or.inl rfl)), transport_mul, transport_mul,
    transport_mul, transport_self]

end SimplyConnectedFour
