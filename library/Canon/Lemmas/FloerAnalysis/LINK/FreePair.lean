/-
The two small circles of a free stabilisation in a holomorphic coordinate.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain

/-!
# A small pair of circles in a coordinate

Let `c` be a holomorphic coordinate with image the disc of radius four, off the circles and the
basepoints of a diagram.  For `τ ≠ 0` and a small factor `l` the preimages of `l` times the circles
`2 im e + τ (‖e‖² - 1) = 0` and `‖e‖² - 2 τ im e = 1`, of centres `- i / τ` and `τ i`, are a new
lower and a new upper circle; they meet at the preimages of `± l`, at right angles, and the centre
of the coordinate is a new basepoint in their lens.  The two centres stand for the further point
that the pair replaces.

## Main definitions

* `FloerAnalysis.Link.IsFreeScale`: the conditions on `τ` and `l`.
* `FloerAnalysis.Link.freePairData`: the two circles and the basepoint.
* `FloerAnalysis.Link.freeGenerators`: the generators, an old one and one of the two points.
* `FloerAnalysis.Link.freePointed`: the numbered diagram with one pair more.

## Main results

* `FloerAnalysis.Link.range_freeLower`, `FloerAnalysis.Link.range_freeUpper`: the circles.
* `FloerAnalysis.Link.range_inter_range`: their common points.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

/-! ### The two circles of the plane -/

/-- The radius of the circle `2 im e + τ (‖e‖² - 1) = 0`. -/
def lowerRadius (τ : ℝ) : ℝ := Real.sqrt (1 + τ ^ 2) / |τ|

/-- The radius of the circle `‖e‖² - 2 τ im e = 1`. -/
def upperRadius (τ : ℝ) : ℝ := Real.sqrt (1 + τ ^ 2)

variable {τ l : ℝ}

/-- The sphere about `- i / τ` is the first circle. -/
theorem mem_sphere_lower_iff (hτ : τ ≠ 0) {e : ℂ} :
    e ∈ sphere (-I / τ) (lowerRadius τ) ↔ 2 * e.im + τ * (normSq e - 1) = 0 := by
  have hr : 0 ≤ lowerRadius τ := by unfold lowerRadius; positivity
  have h2 : lowerRadius τ ^ 2 = (1 + τ ^ 2) / τ ^ 2 := by
    rw [lowerRadius, div_pow, Real.sq_sqrt (by positivity), sq_abs]
  have hn : ‖e - -I / τ‖ ^ 2 = normSq e + 2 * e.im / τ + 1 / τ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp [div_ofReal_re, div_ofReal_im]
    field_simp
    ring
  rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr, hn, h2]
  field_simp
  constructor <;> intro h
  · have : τ * (2 * e.im + τ * (normSq e - 1)) = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left hτ
  · linear_combination τ * h

/-- The sphere about `τ i` is the second circle. -/
theorem mem_sphere_upper_iff (τ : ℝ) {e : ℂ} :
    e ∈ sphere (τ * I) (upperRadius τ) ↔ normSq e - 2 * τ * e.im = 1 := by
  rw [mem_sphere, dist_eq_norm, upperRadius, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity)
    (norm_nonneg _), ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp
  constructor <;> intro h <;> linarith

/-- The circles meet at `± 1` only. -/
theorem mem_both_iff (hτ : τ ≠ 0) {e : ℂ} :
    e ∈ sphere (-I / τ) (lowerRadius τ) ∩ sphere (τ * I) (upperRadius τ) ↔ e = 1 ∨ e = -1 := by
  rw [mem_inter_iff, mem_sphere_lower_iff hτ, mem_sphere_upper_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have him : e.im * (1 + τ ^ 2) = 0 := by linear_combination h1 / 2 - τ / 2 * h2
    have him' : e.im = 0 := (mul_eq_zero.1 him).resolve_right (by positivity)
    rw [normSq_apply, him'] at h2
    have hre : e.re ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.1 hre with h | h
    · exact Or.inl (Complex.ext h him')
    · exact Or.inr (Complex.ext h (by simpa using him'))
  · rintro (rfl | rfl) <;> simp

/-! ### A pair in a coordinate -/

/-- The conditions on the parameters of a small pair: `0 < |τ| ≤ 1` and `4 l < |τ|`. -/
structure IsFreeScale (τ l : ℝ) : Prop where
  /-- The factor is positive. -/
  pos : 0 < l
  /-- The parameter is not zero. -/
  ne_zero : τ ≠ 0
  /-- It is at most one in absolute value. -/
  le_one : |τ| ≤ 1
  /-- The factor is small against it. -/
  small : 4 * l < |τ|

/-- The closed discs of both circles, enlarged by one half, lie in the disc of radius four. -/
theorem IsFreeScale.norm_lt (h : IsFreeScale τ l) :
    l * (‖-I / (τ : ℂ)‖ + 3 / 2 * lowerRadius τ) < 4 ∧
      l * (‖(τ : ℂ) * I‖ + 3 / 2 * upperRadius τ) < 4 ∧
      0 < lowerRadius τ ∧ 0 < upperRadius τ := by
  have ht : 0 < |τ| := abs_pos.2 h.ne_zero
  have hl := h.pos
  have hs : upperRadius τ ≤ 2 := by
    rw [upperRadius, Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_abs τ, h.le_one, abs_nonneg τ]
  have hu : 0 < upperRadius τ := Real.sqrt_pos.2 (by positivity)
  have hlow : lowerRadius τ ≤ 2 / |τ| := div_le_div_of_nonneg_right hs ht.le
  have hlow0 : 0 < lowerRadius τ := div_pos hu ht
  refine ⟨?_, ?_, hlow0, hu⟩
  · have : ‖-I / (τ : ℂ)‖ = 1 / |τ| := by simp
    calc l * (‖-I / (τ : ℂ)‖ + 3 / 2 * lowerRadius τ)
        ≤ l * (1 / |τ| + 3 / 2 * (2 / |τ|)) := by rw [this]; gcongr
      _ = 4 * l / |τ| := by field_simp; ring
      _ < 1 := (div_lt_one ht).2 h.small
      _ ≤ 4 := by norm_num
  · have : ‖(τ : ℂ) * I‖ = |τ| := by simp
    rw [this]
    nlinarith [h.small, h.le_one]

/-- A coordinate of the maximal atlas after an affine change of the plane is a disc. -/
theorem isDisc_chart_symm {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (k : ℂ) {a : ℂ}
    (ha : a ≠ 0) :
    BP.IsDisc (fun z => φ.symm (k + a * z)) {z | k + a * z ∈ φ.target} := by
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ => k + a * z :=
    fun z => (differentiableAt_id.const_mul a).const_add k |>.mdifferentiableAt
  have hr : ContDiff ℝ ∞ fun z : ℂ => k + a * z := contDiff_const.add
    (contDiff_const.mul contDiff_id)
  have hsymm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target := fun y hy =>
    ⟨(contMDiffOn_symm_of_mem_maximalAtlas hφ y hy).1,
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ y hy).2.restrict_scalars ℝ).of_le le_top⟩
  refine ⟨φ.open_target.preimage hr.continuous, hsymm.comp hr.contMDiff.contMDiffOn fun _ hz => hz,
    fun z hz z' hz' h => mul_left_cancel₀ ha (add_left_cancel (φ.symm.injOn hz hz' h)),
    fun z hz => BP.det_mfderiv_pos_of_complex ?_ ?_⟩
  · exact (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)).comp z (hc z)
  · have hm : φ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
    rw [show (fun z : ℂ => φ.symm (k + a * z)) = φ.symm ∘ fun z => k + a * z from rfl,
      mfderiv_comp z (hm.mdifferentiableAt_symm hz) (hc z)]
    refine (hm.symm.mfderiv_injective hz).comp ?_
    have hd : fderiv ℂ (fun z : ℂ => k + a * z) z = a • ContinuousLinearMap.id ℂ ℂ :=
      ((hasFDerivAt_id z).const_mul a |>.const_add k).fderiv
    have hinj : Injective (fderiv ℂ (fun z : ℂ => k + a * z) z) := fun u v huv => by
      simpa [hd, ha] using huv
    rw [mfderiv_eq_fderiv]
    exact hinj

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The preimage of `l e` in the coordinate. -/
def freePoint (c : BoundaryCoordinates X 1) (l : ℝ) (e : ℂ) : X := (c.coord 0).symm (l * e)

/-- The disc whose circle is the preimage of `l` times the circle of centre `k` and radius
`r`. -/
def freeDisc (c : BoundaryCoordinates X 1) (l r : ℝ) (k z : ℂ) : X :=
  (c.coord 0).symm (l * k + (l * r : ℝ) * z)

/-- The new lower circle. -/
def freeLower (c : BoundaryCoordinates X 1) (τ l : ℝ) : Circle → X :=
  BP.discCircle (freeDisc c l (lowerRadius τ) (-I / τ)) 0

/-- The new upper circle. -/
def freeUpper (c : BoundaryCoordinates X 1) (τ l : ℝ) : Circle → X :=
  BP.discCircle (freeDisc c l (upperRadius τ) (τ * I)) 0

/-- The image of a sphere about zero under the disc is that of the sphere about its centre. -/
theorem image_freeDisc_sphere (c : BoundaryCoordinates X 1) (l : ℝ) {r : ℝ} (hr : 0 < r) (k : ℂ)
    {s : ℝ} :
    freeDisc c l r k '' sphere 0 s = freePoint c l '' sphere k (r * s) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨k + r * z, ?_, by simp [freePoint, freeDisc, mul_add, mul_assoc]⟩
    rw [mem_sphere_zero_iff_norm] at hz
    simp [hz, abs_of_pos hr]
  · rintro ⟨e, he, rfl⟩
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    refine ⟨(e - k) / r, ?_, ?_⟩
    · rw [mem_sphere, dist_eq_norm] at he
      simp [he, abs_of_pos hr, hr.ne']
    · rw [freePoint, freeDisc]
      congr 1
      push_cast
      field_simp
      ring

/-- The circles are the preimages of the scaled circles. -/
theorem range_freeLower (c : BoundaryCoordinates X 1) (h : IsFreeScale τ l) :
    range (freeLower c τ l) = freePoint c l '' sphere (-I / τ) (lowerRadius τ) := by
  rw [freeLower, BP.range_discCircle, image_freeDisc_sphere c l h.norm_lt.2.2.1, mul_one]

/-- The upper circle is the preimage of the scaled circle. -/
theorem range_freeUpper (c : BoundaryCoordinates X 1) (h : IsFreeScale τ l) :
    range (freeUpper c τ l) = freePoint c l '' sphere (τ * I) (upperRadius τ) := by
  rw [freeUpper, BP.range_discCircle, image_freeDisc_sphere c l h.norm_lt.2.2.2, mul_one]

/-- A scaled point of an enlarged disc is in the image of the coordinate. -/
theorem mul_mem_target {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)
    (hl : 0 < l) {k : ℂ} {R : ℝ} (hR : l * (‖k‖ + R) < 4) {e : ℂ} (he : e ∈ closedBall k R) :
    (l : ℂ) * e ∈ (c.coord 0).target := by
  rw [hc, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
  rw [mem_closedBall, dist_eq_norm] at he
  have : ‖e‖ ≤ ‖k‖ + R := (norm_le_insert' e k).trans (add_le_add le_rfl he)
  exact (mul_le_mul_of_nonneg_left this hl.le).trans_lt hR

/-- The scaled points of the closed discs of the two circles are in the image. -/
theorem IsFreeScale.mem_target (h : IsFreeScale τ l) {c : BoundaryCoordinates X 1}
    (hc : (c.coord 0).target = ball 0 4) :
    (∀ e ∈ closedBall (-I / (τ : ℂ)) (3 / 2 * lowerRadius τ), (l : ℂ) * e ∈ (c.coord 0).target) ∧
      ∀ e ∈ closedBall ((τ : ℂ) * I) (3 / 2 * upperRadius τ), (l : ℂ) * e ∈ (c.coord 0).target :=
  ⟨fun _ => mul_mem_target hc h.pos h.norm_lt.1, fun _ => mul_mem_target hc h.pos h.norm_lt.2.1⟩

/-- The scaled points of the two circles are in the image. -/
theorem IsFreeScale.sphere_mem_target (h : IsFreeScale τ l) {c : BoundaryCoordinates X 1}
    (hc : (c.coord 0).target = ball 0 4) :
    (∀ e ∈ sphere (-I / (τ : ℂ)) (lowerRadius τ), (l : ℂ) * e ∈ (c.coord 0).target) ∧
      ∀ e ∈ sphere ((τ : ℂ) * I) (upperRadius τ), (l : ℂ) * e ∈ (c.coord 0).target :=
  ⟨fun _ he => (h.mem_target hc).1 _ (closedBall_subset_closedBall
      (by linarith [h.norm_lt.2.2.1]) (sphere_subset_closedBall he)),
    fun _ he => (h.mem_target hc).2 _ (closedBall_subset_closedBall
      (by linarith [h.norm_lt.2.2.2]) (sphere_subset_closedBall he))⟩

/-- **The common points** of the two circles are the preimages of `± l`. -/
theorem range_inter_range {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)
    (h : IsFreeScale τ l) :
    range (freeLower c τ l) ∩ range (freeUpper c τ l) = {freePoint c l 1, freePoint c l (-1)} := by
  rw [range_freeLower c h, range_freeUpper c h]
  ext x
  constructor
  · rintro ⟨⟨e, he, rfl⟩, e', he', hee⟩
    have := mul_left_cancel₀ (ofReal_ne_zero.2 h.pos.ne')
      ((c.coord 0).symm.injOn ((h.sphere_mem_target hc).2 _ he')
        ((h.sphere_mem_target hc).1 _ he) hee)
    subst this
    rcases (mem_both_iff h.ne_zero).1 ⟨he, he'⟩ with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨1, ((mem_both_iff h.ne_zero).2 (Or.inl rfl)).1, rfl⟩,
        1, ((mem_both_iff h.ne_zero).2 (Or.inl rfl)).2, rfl⟩
    · exact ⟨⟨-1, ((mem_both_iff h.ne_zero).2 (Or.inr rfl)).1, rfl⟩,
        -1, ((mem_both_iff h.ne_zero).2 (Or.inr rfl)).2, rfl⟩

section Diagram

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}

/-- The discs of the two circles are discs on the enlarged discs. -/
theorem isDisc_freeDisc (hl : 0 < l) {r : ℝ} (hr : 0 < r) (k : ℂ) :
    BP.IsDisc (freeDisc c l r k) {z | (l : ℂ) * k + (l * r : ℝ) * z ∈ (c.coord 0).target} :=
  isDisc_chart_symm (c.coord_mem 0) _ (ofReal_ne_zero.2 (mul_pos hl hr).ne')

/-- The enlarged disc of a circle lies in the domain of the coordinate. -/
theorem ball_subset_domain {r : ℝ} (hr : 0 < r) {k : ℂ}
    (h : ∀ e ∈ closedBall k (3 / 2 * r), (l : ℂ) * e ∈ (c.coord 0).target) :
    ball (0 : ℂ) (3 / 2) ⊆ {z | (l : ℂ) * k + (l * r : ℝ) * z ∈ (c.coord 0).target} := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have := h (k + r * z) (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hr.le]
    nlinarith)
  simpa [mul_add, mul_assoc] using this

variable (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l)

include hdis in
/-- A point of the domain of the coordinate is on no old circle and is no basepoint. -/
theorem notMem_of_mem_source {x : D.Surface} (hx : x ∈ (c.coord 0).source) :
    x ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w :=
  disjoint_left.1 hdis hx

/-- The enlarged discs lie in the domain of the coordinate. -/
theorem image_freeDisc_subset_source {r : ℝ} {k : ℂ}
    (hr : 0 < r) (hk : ∀ e ∈ closedBall k (3 / 2 * r),
      (l : ℂ) * e ∈ (c.coord 0).target) :
    freeDisc c l r k '' ball 0 (3 / 2) ⊆ (c.coord 0).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (c.coord 0).map_target (ball_subset_domain hr hk hz)

include hc h in
/-- The two circles lie in the domain of the coordinate. -/
theorem range_subset_source :
    range (freeLower c τ l) ⊆ (c.coord 0).source ∧
      range (freeUpper c τ l) ⊆ (c.coord 0).source := by
  rw [range_freeLower c h, range_freeUpper c h]
  exact ⟨image_subset_iff.2 fun e he => (c.coord 0).map_target ((h.sphere_mem_target hc).1 e he),
    image_subset_iff.2 fun e he => (c.coord 0).map_target ((h.sphere_mem_target hc).2 e he)⟩

/-- **The pair.**  The two circles and the centre of the coordinate. -/
def freePairData : BP.PairData D where
  a := freeLower c τ l
  b := freeUpper c τ l
  p := c.point 0
  a_isSmoothEmbedding := (isDisc_freeDisc h.pos h.norm_lt.2.2.1 _).isSmoothEmbedding_discCircle
    ((sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))).trans
      (ball_subset_domain h.norm_lt.2.2.1 (h.mem_target hc).1))
  b_isSmoothEmbedding := (isDisc_freeDisc h.pos h.norm_lt.2.2.2 _).isSmoothEmbedding_discCircle
    ((sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))).trans
      (ball_subset_domain h.norm_lt.2.2.2 (h.mem_target hc).2))
  a_disjoint i := disjoint_left.2 fun x hx hx' => notMem_of_mem_source hdis
    ((range_subset_source hc h).1 hx) (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx'⟩)))
  b_disjoint j := disjoint_left.2 fun x hx hx' => notMem_of_mem_source hdis
    ((range_subset_source hc h).2 hx) (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hx'⟩)))
  a_disjoint_upper j := disjoint_left.2 fun x hx hx' => notMem_of_mem_source hdis
    ((range_subset_source hc h).1 hx) (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hx'⟩)))
  transverse u v huv := by
    have hψ := isDisc_chart_symm (c.coord_mem 0) 0 (a := 1) one_ne_zero
    simp only [zero_add, one_mul, Set.ofPred_mem_eq] at hψ
    set e₁ : ℂ := -I / τ + lowerRadius τ * u with he₁
    set e₂ : ℂ := τ * I + upperRadius τ * v with he₂
    have hm₁ : e₁ ∈ sphere (-I / (τ : ℂ)) (lowerRadius τ) := by
      simp [e₁, Circle.norm_coe, abs_of_pos h.norm_lt.2.2.1]
    have hm₂ : e₂ ∈ sphere ((τ : ℂ) * I) (upperRadius τ) := by
      simp [e₂, Circle.norm_coe, abs_of_pos h.norm_lt.2.2.2]
    have ht₁ := (h.sphere_mem_target hc).1 _ hm₁
    have vel : ∀ (r : ℝ) (k : ℂ) (w : Circle), (l : ℂ) * (k + r * w) ∈ (c.coord 0).target →
        HeegaardFloer.velocity (BP.discCircle (freeDisc c l r k) 0) w =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (c.coord 0).symm z) ((l : ℂ) * (k + r * w)) :
            ℂ →L[ℝ] ℂ) (((l * r : ℝ) : ℂ) * ((w : ℂ) * I)) := by
      intro r k w hw
      have hσ : HasDerivAt (fun θ : ℝ => (l : ℂ) * k + (l * r : ℝ) * ((w * Circle.exp θ : Circle) :
          ℂ)) ((l * r : ℝ) * ((w : ℂ) * I)) 0 := by
        have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * I)) I 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
        simpa [Circle.coe_exp] using
          ((h1.const_mul (w : ℂ)).const_mul ((l * r : ℝ) : ℂ)).const_add ((l : ℂ) * k)
      have h0 : (l : ℂ) * k + (l * r : ℝ) * ((w * Circle.exp 0 : Circle) : ℂ) =
          (l : ℂ) * (k + r * w) := by simp; ring
      rw [← h0]
      exact hψ.velocity_eq (c := BP.discCircle (freeDisc c l r k) 0) (s := w)
        (by rw [h0]; exact hw) hσ
        (Filter.Eventually.of_forall fun θ => by simp [BP.discCircle, freeDisc])
    have hee : (l : ℂ) * e₁ = (l : ℂ) * e₂ := by
      refine (c.coord 0).symm.injOn ht₁ ((h.sphere_mem_target hc).2 _ hm₂) ?_
      simpa [freeLower, freeUpper, BP.discCircle, freeDisc, e₁, e₂, mul_add, mul_assoc] using huv
    have he := mul_left_cancel₀ (ofReal_ne_zero.2 h.pos.ne') hee
    show ((starRingEnd ℂ) (HeegaardFloer.velocity (BP.discCircle _ 0) u) *
      HeegaardFloer.velocity (BP.discCircle _ 0) v).im ≠ 0
    rw [vel _ _ u ht₁, vel _ _ v ((h.sphere_mem_target hc).2 _ hm₂), ← he₁, ← he₂, ← he]
    intro h00
    refine mul_ne_zero (hψ.det_pos _ ht₁).ne' (fun hzero => ?_) ((BP.im_conj_map_mul_map
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (c.coord 0).symm z) ((l : ℂ) * e₁) : ℂ →L[ℝ] ℂ)
      (((l * lowerRadius τ : ℝ) : ℂ) * ((u : ℂ) * I))
      (((l * upperRadius τ : ℝ) : ℂ) * ((v : ℂ) * I))).symm.trans h00)
    set x : ℂ := lowerRadius τ * u with hx
    set y : ℂ := upperRadius τ * v with hy
    have hxy : x - y = I * (τ + 1 / τ : ℝ) := by
      have : -I / (τ : ℂ) + x = τ * I + y := he
      push_cast
      linear_combination this
    have hnx : normSq x = (1 + τ ^ 2) / τ ^ 2 := by
      rw [hx, normSq_mul, normSq_ofReal, normSq_eq_norm_sq (u : ℂ), Circle.norm_coe, lowerRadius]
      rw [← sq, div_pow, Real.sq_sqrt (by positivity), sq_abs]
      ring
    have hny : normSq y = 1 + τ ^ 2 := by
      rw [hy, normSq_mul, normSq_ofReal, normSq_eq_norm_sq (v : ℂ), Circle.norm_coe, upperRadius,
        Real.mul_self_sqrt (by positivity)]
      ring
    have hre : (conj x * y).re = 0 := by
      have h1 := normSq_sub x y
      rw [hxy, hnx, hny, normSq_mul, normSq_I, normSq_ofReal, one_mul] at h1
      have hτ := h.ne_zero
      field_simp at h1
      simp only [mul_re, conj_re, conj_im] at h1 ⊢
      nlinarith [mul_pos (sq_pos_of_ne_zero hτ) (show (0 : ℝ) < 1 + τ ^ 2 by positivity)]
    have him : (conj x * y).im = 0 := by
      have : conj ((l * lowerRadius τ : ℝ) * ((u : ℂ) * I)) *
          ((l * upperRadius τ : ℝ) * ((v : ℂ) * I)) = (l ^ 2 : ℝ) * (conj x * y) := by
        simp only [x, y, map_mul, conj_ofReal, conj_I]
        push_cast
        linear_combination -((l : ℂ) ^ 2 * lowerRadius τ * upperRadius τ * conj (u : ℂ) * v) *
          I_mul_I
      rw [this, im_ofReal_mul] at hzero
      exact (mul_eq_zero.1 hzero).resolve_left (pow_pos h.pos 2).ne'
    have hz : normSq (conj x * y) = 0 := by rw [normSq_apply, hre, him]; ring
    rw [normSq_mul, normSq_conj, hnx, hny] at hz
    have hτ := h.ne_zero
    have : (0 : ℝ) < (1 + τ ^ 2) / τ ^ 2 * (1 + τ ^ 2) := by positivity
    linarith
  lower_transverse i s t hst := (notMem_of_mem_source hdis
    ((range_subset_source hc h).2 ⟨t, rfl⟩) (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, hst⟩)))).elim
  p_notMem := by
    have hp := notMem_of_mem_source hdis (c.point_mem 0)
    have h0 : ∀ e : ℂ, (l : ℂ) * e ∈ (c.coord 0).target → freePoint c l e = c.point 0 → e = 0 :=
      fun e he hee => by
        have := congrArg (c.coord 0) hee
        rw [freePoint, (c.coord 0).right_inv he, c.coord_point] at this
        exact (mul_eq_zero.1 this).resolve_left (ofReal_ne_zero.2 h.pos.ne')
    rintro ((hp' | hp') | hp' | hp')
    · rw [range_freeLower c h] at hp'
      obtain ⟨e, he, hee⟩ := hp'
      obtain rfl := h0 e ((h.sphere_mem_target hc).1 _ he) hee
      exact h.ne_zero (by simpa using (mem_sphere_lower_iff h.ne_zero).1 he)
    · rw [range_freeUpper c h] at hp'
      obtain ⟨e, he, hee⟩ := hp'
      obtain rfl := h0 e ((h.sphere_mem_target hc).2 _ he) hee
      simpa using (mem_sphere_upper_iff τ).1 he
    · exact hp (Or.inl (Or.inl hp'))
    · exact hp (Or.inl (Or.inr hp'))
  w_notMem m := by
    have hw : ∀ x ∈ (c.coord 0).source, x ≠ D.w m := fun x hx hxe =>
      notMem_of_mem_source hdis hx (Or.inr ⟨m, hxe.symm⟩)
    rintro (hm | hm)
    · exact hw _ ((range_subset_source hc h).1 hm) rfl
    · exact hw _ ((range_subset_source hc h).2 hm) rfl
  p_ne m hm := notMem_of_mem_source hdis (c.point_mem 0) (Or.inr ⟨m, hm.symm⟩)
  lower_component := by
    have hr := h.norm_lt.2.2.1
    have hsrc := image_freeDisc_subset_source hr (h.mem_target hc).1
    refine BP.existsUnique_mem_component_disc (isDisc_freeDisc h.pos hr _)
      (by norm_num : (1 : ℝ) < 3 / 2) (ball_subset_domain hr (h.mem_target hc).1)
      (disjoint_left.2 fun x hx hx' => notMem_of_mem_source hdis (hsrc hx) (Or.inl (Or.inl hx')))
      (fun m hm => notMem_of_mem_source hdis
        (hsrc (image_mono (closedBall_subset_ball (by norm_num)) hm)) (Or.inr ⟨m, rfl⟩))
      ⟨I / τ / (lowerRadius τ : ℂ), ?_, ?_⟩ D.lower_component
    · rw [mem_ball_zero_iff, norm_div, norm_div, norm_I, norm_real, norm_real,
        Real.norm_of_nonneg hr.le, div_lt_one hr, lowerRadius, Real.norm_eq_abs]
      refine div_lt_div_of_pos_right ?_ (abs_pos.2 h.ne_zero)
      rw [Real.lt_sqrt zero_le_one]
      nlinarith [sq_pos_of_ne_zero h.ne_zero]
    · have hr' : (lowerRadius τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
      have : (l : ℂ) * (-I / τ) + (l * lowerRadius τ : ℝ) * (I / τ / lowerRadius τ) = 0 := by
        push_cast
        field_simp
        ring
      rw [freeDisc, this]
      conv_rhs => rw [← (c.coord 0).left_inv (c.point_mem 0), c.coord_point]
  upper_component := by
    have hr := h.norm_lt.2.2.2
    have hsrc := image_freeDisc_subset_source hr (h.mem_target hc).2
    refine BP.existsUnique_mem_component_disc (isDisc_freeDisc h.pos hr _)
      (by norm_num : (1 : ℝ) < 3 / 2) (ball_subset_domain hr (h.mem_target hc).2)
      (disjoint_left.2 fun x hx hx' => notMem_of_mem_source hdis (hsrc hx) (Or.inl (Or.inr hx')))
      (fun m hm => notMem_of_mem_source hdis
        (hsrc (image_mono (closedBall_subset_ball (by norm_num)) hm)) (Or.inr ⟨m, rfl⟩))
      ⟨-(τ * I) / (upperRadius τ : ℂ), ?_, ?_⟩ D.upper_component
    · rw [mem_ball_zero_iff, norm_div, norm_neg, norm_mul, norm_I, norm_real, norm_real,
        Real.norm_of_nonneg hr.le, div_lt_one hr, upperRadius, mul_one, Real.norm_eq_abs,
        Real.lt_sqrt (abs_nonneg _), sq_abs]
      linarith
    · have hr' : (upperRadius τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
      have : (l : ℂ) * (τ * I) + (l * upperRadius τ : ℝ) * (-(τ * I) / upperRadius τ) = 0 := by
        push_cast
        field_simp
        ring
      rw [freeDisc, this]
      conv_rhs => rw [← (c.coord 0).left_inv (c.point_mem 0), c.coord_point]

/-- The common point `-1` or `1` of the two circles, `true` standing for `-1`. -/
def freeCommon (x : Bool) :
    ↥(range (freePairData hc hdis h).a ∩ range (freePairData hc hdis h).b) :=
  ⟨freePoint c l (if x then -1 else 1), by
    show _ ∈ range (freeLower c τ l) ∩ range (freeUpper c τ l)
    rw [range_inter_range hc h]
    cases x <;> simp⟩

/-- The two common points are distinct and all. -/
theorem bijective_freeCommon : Bijective (freeCommon hc hdis h) := by
  refine ⟨fun x y hxy => ?_, fun ⟨p, hp⟩ => ?_⟩
  · have hmem : ∀ x : Bool, (l : ℂ) * (if x then -1 else 1) ∈ (c.coord 0).target := fun x =>
      (h.sphere_mem_target hc).1 _ ((mem_both_iff h.ne_zero).2 (by cases x <;> simp)).1
    have := mul_left_cancel₀ (ofReal_ne_zero.2 h.pos.ne')
      ((c.coord 0).symm.injOn (hmem x) (hmem y) (congrArg Subtype.val hxy))
    cases x <;> cases y <;> first | rfl | norm_num at this
  · have hp' : p ∈ range (freeLower c τ l) ∩ range (freeUpper c τ l) := hp
    rw [range_inter_range hc h] at hp'
    rcases hp' with h1 | h1
    · exact ⟨false, Subtype.ext h1.symm⟩
    · exact ⟨true, Subtype.ext (mem_singleton_iff.1 h1).symm⟩

/-- The generators of the diagram with the pair: an old one and one of the two points, `true`
standing for `θ`, the point over `-1`, to which the lens leads. -/
def freeGenerators : D.Generator × Bool ≃ (freePairData hc hdis h).addPair.Generator :=
  ((Equiv.refl _).prodCongr (Equiv.ofBijective _ (bijective_freeCommon hc hdis h))).trans
    (freePairData hc hdis h).generatorEquiv

/-- The generator with the point appended. -/
theorem coe_freeGenerators (x : D.Generator) (b : Bool) :
    (freeGenerators hc hdis h (x, b) : SymmetricProductSpace D.Surface (D.d + 1)) =
      appendPoint ((x : SymmetricProductSpace D.Surface D.d),
        freePoint c l (if b then -1 else 1)) :=
  rfl

end Diagram

/-- The numbered diagram with the pair: the new pair is the last, its basepoint the centre of the
coordinate, and the further point `j₀` is replaced by the points over the two centres. -/
def freePointed {k : ℕ} (P : LinkPointed k) (j₀ : Fin k) {c : BoundaryCoordinates P.D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (h : IsFreeScale τ l) : LinkPointed (k + 1) where
  D := (freePairData hc hdis h).addPair
  w := Fin.snoc P.w (c.point 0)
  z := Fin.snoc (Function.update P.z j₀ (freePoint c l (-I / τ))) (freePoint c l (τ * I))
  w_injective := Fin.snoc_injective_iff.2 ⟨P.w_injective, fun hm =>
    notMem_of_mem_source hdis (c.point_mem 0) (Or.inr (P.range_w ▸ hm))⟩
  range_w := by
    show range (Fin.snoc P.w (c.point 0)) = range (Fin.cons (c.point 0) P.D.w)
    rw [Fin.range_snoc, Fin.range_cons, P.range_w]

end FloerAnalysis.Link

end
