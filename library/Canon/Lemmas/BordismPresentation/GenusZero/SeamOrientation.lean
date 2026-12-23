/-
The orientation of the triangle of standard seams under homeomorphisms.
-/
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Topology.CircleWinding
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Triangles of seams and orientation

The three standard seams bound a triangle.  A map of the triangle which is injective and has
local degree one at its centre carries the circle of seams to a loop which turns once around
the image of the centre and not at all around points outside the image.  So two such maps never
carry the seams to the same three arcs with two of them exchanged.

* `BordismPresentation.SeamOrientation.Positive`: maps of the triangle of positive orientation.
* `BordismPresentation.SeamOrientation.not_positive_swap`: no two of them differ by a transposition.
* `BordismPresentation.SeamOrientation.Positive.homeo_comp`: compactly supported homeomorphisms
  of the plane keep positivity.
-/

open Metric Set Topology unitInterval
open Surface Surface.Planar

noncomputable section

namespace BordismPresentation.SeamOrientation

/-- The number of turns of a loop in the plane about the origin. -/
def turns (f : Circle → ℂ) : ℤ :=
  open Classical in
  if h : Continuous f ∧ ∀ u, f u ≠ 0 then
    Circle.degree ⟨fun u => Circle.direction (f u) (h.2 u), Circle.continuous_direction h.1 h.2⟩
  else 0

/-- The turns of a loop without zeros are the degree of its direction. -/
theorem turns_eq {f : Circle → ℂ} (hc : Continuous f) (h0 : ∀ u, f u ≠ 0) :
    turns f = Circle.degree ⟨fun u => Circle.direction (f u) (h0 u),
      Circle.continuous_direction hc h0⟩ :=
  dif_pos ⟨hc, h0⟩

/-- Loops joined without zeros turn equally often. -/
theorem turns_eq_of_homotopy {f g : Circle → ℂ} (F : I × Circle → ℂ) (hF : Continuous F)
    (h : ∀ p, F p ≠ 0) (h0 : ∀ u, F (0, u) = f u) (h1 : ∀ u, F (1, u) = g u) :
    turns f = turns g := by
  have ef : f = fun u => F (0, u) := funext fun u => (h0 u).symm
  have eg : g = fun u => F (1, u) := funext fun u => (h1 u).symm
  rw [ef, eg, turns_eq (f := fun u => F (0, u)) (hF.comp (by fun_prop)) (fun _ => h _),
    turns_eq (f := fun u => F (1, u)) (hF.comp (by fun_prop)) fun _ => h _]
  exact Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => Circle.direction (F p) (h p),
    Circle.continuous_direction hF h⟩, fun _ => rfl, fun _ => rfl⟩⟩

/-- Loops whose segments avoid the origin turn equally often. -/
theorem turns_eq_of_segment {f g : Circle → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, (0 : ℂ) ∉ segment ℝ (f u) (g u)) : turns f = turns g := by
  refine turns_eq_of_homotopy (fun p => (1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • g p.2)
    (by fun_prop) (fun p e => ?_) (fun u => by simp) (fun u => by simp)
  exact h p.2 ⟨1 - p.1, p.1, by linarith [p.1.2.2], p.1.2.1, by ring, e⟩

/-- The round loop turns once. -/
theorem turns_coe : turns (fun u : Circle => (u : ℂ)) = 1 := by
  rw [turns_eq continuous_subtype_val fun u => u.coe_ne_zero]
  convert Circle.degree_id
  exact Circle.ext (by rw [Circle.coe_direction, Circle.norm_coe]; simp)

/-- Multiplying by a constant changes no turns. -/
theorem turns_const_mul {c : ℂ} (hc : c ≠ 0) {f : Circle → ℂ} (hf : Continuous f)
    (h0 : ∀ u, f u ≠ 0) : turns (fun u => c * f u) = turns f := by
  rw [turns_eq (f := fun u => c * f u) (by fun_prop) (fun u => mul_ne_zero hc (h0 u)),
    turns_eq hf h0]
  have := Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle (Circle.direction c hc))
    ⟨fun u => Circle.direction (f u) (h0 u), Circle.continuous_direction hf h0⟩ 1 1
  simp only [zpow_one, one_mul, Circle.degree_const, zero_add] at this
  rw [← this]
  congr 1
  ext u
  simp [Circle.coe_direction, mul_div_mul_comm]

/-- A loop which stays at one value does not turn. -/
theorem turns_const {c : ℂ} (hc : c ≠ 0) : turns (fun _ : Circle => c) = 0 := by
  rw [turns_eq continuous_const fun _ => hc]
  exact Circle.degree_const _

/-- The conjugate round loop turns backwards. -/
theorem turns_conj : turns (fun u : Circle => starRingEnd ℂ (u : ℂ)) = -1 := by
  rw [turns_eq (by fun_prop) fun u => by simp]
  convert Circle.degree_zpow (-1)
  refine Circle.ext ?_
  rw [Circle.coe_direction, Complex.norm_conj, Circle.norm_coe, zpow_neg_one,
    Circle.coe_inv_eq_conj]
  simp

/-- A loop run along a self-map of the circle. -/
theorem turns_comp {f : Circle → ℂ} (hf : Continuous f) (h0 : ∀ u, f u ≠ 0)
    (τ : C(Circle, Circle)) : turns (f ∘ τ) = turns f * Circle.degree τ := by
  rw [turns_eq (hf.comp τ.continuous) (fun u => h0 _), turns_eq hf h0, ← Circle.degree_comp]
  rfl

/-- The degree of a self-map of the circle as turns. -/
theorem turns_coe_comp (τ : C(Circle, Circle)) :
    turns (fun u => (τ u : ℂ)) = Circle.degree τ := by
  have h := turns_comp continuous_subtype_val (fun u : Circle => u.coe_ne_zero) τ
  rw [turns_coe, one_mul] at h
  exact h

/-- The three edge forms of the model triangle. -/
def form : Fin 3 → ℂ → ℝ :=
  ![fun z => z.im - 2 * z.re, fun z => z.re - 2 * z.im, fun z => z.re + z.im]

/-- The gauge of the model triangle. -/
def gauge (z : ℂ) : ℝ :=
  max (form 0 z) (max (form 1 z) (form 2 z))

theorem form_le_gauge (k : Fin 3) (z : ℂ) : form k z ≤ gauge z := by
  fin_cases k <;> simp [gauge]

theorem exists_form_eq_gauge (z : ℂ) : ∃ k, form k z = gauge z := by
  rcases max_choice (form 0 z) (max (form 1 z) (form 2 z)) with h | h
  · exact ⟨0, h.symm⟩
  rcases max_choice (form 1 z) (form 2 z) with h' | h'
  · exact ⟨1, (h.trans h').symm⟩
  · exact ⟨2, (h.trans h').symm⟩

theorem form_smul (k : Fin 3) (t : ℝ) (z : ℂ) : form k (t • z) = t * form k z := by
  fin_cases k <;> (simp [form]; try ring)

theorem form_add (k : Fin 3) (z w : ℂ) : form k (z + w) = form k z + form k w := by
  fin_cases k <;> (simp [form]; try ring)

theorem gauge_smul {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : gauge (t • z) = t * gauge z := by
  simp only [gauge, form_smul, mul_max_of_nonneg _ _ ht]

theorem gauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < gauge z := by
  by_contra h
  have h0 := (form_le_gauge 0 z).trans (not_lt.1 h)
  have h1 := (form_le_gauge 1 z).trans (not_lt.1 h)
  have h2 := (form_le_gauge 2 z).trans (not_lt.1 h)
  simp [form] at h0 h1 h2
  exact hz (Complex.ext (by norm_num; linarith) (by norm_num; linarith))

theorem gauge_nonneg (z : ℂ) : 0 ≤ gauge z := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [gauge, form]
  · exact (gauge_pos h).le

theorem continuous_gauge : Continuous gauge := by
  have h : ∀ k, Continuous (form k) := by
    intro k
    fin_cases k <;> simp [form] <;> fun_prop
  exact (h 0).max ((h 1).max (h 2))

/-- The affine map of the model triangle onto the triangle of standard seams. -/
def toPlane (z : ℂ) : ℂ :=
  ⟨-z.re, -1 + z.re / 2 - z.im⟩

/-- Its inverse. -/
def ofPlane (z : ℂ) : ℂ :=
  ⟨-z.re, -1 - z.re / 2 - z.im⟩

theorem ofPlane_toPlane (z : ℂ) : ofPlane (toPlane z) = z := by
  apply Complex.ext <;> simp [ofPlane, toPlane] <;> ring

theorem toPlane_ofPlane (z : ℂ) : toPlane (ofPlane z) = z := by
  apply Complex.ext <;> simp [ofPlane, toPlane] <;> ring

theorem continuous_toPlane : Continuous toPlane := by
  refine (show Continuous fun z : ℂ =>
    ((-z.re : ℝ) : ℂ) + ((-1 + z.re / 2 - z.im : ℝ) : ℂ) * Complex.I by fun_prop).congr fun z => ?_
  exact (Complex.mk_eq_add_mul_I _ _).symm

/-- The triangle bounded by the standard seams. -/
def triangle : Set ℂ :=
  toPlane '' {z | gauge z ≤ 1}

/-- The centre of the triangle. -/
def centre : ℂ := toPlane 0

/-- The loop of standard seams. -/
def point (u : Circle) : ℂ :=
  toPlane ((gauge u)⁻¹ • (u : ℂ))

theorem continuous_point : Continuous point :=
  continuous_toPlane.comp (((continuous_gauge.comp continuous_subtype_val).inv₀ fun u =>
    (gauge_pos (Circle.coe_ne_zero u)).ne').smul continuous_subtype_val)

theorem gauge_point_eq (u : Circle) : gauge ((gauge u)⁻¹ • (u : ℂ)) = 1 := by
  rw [gauge_smul (inv_nonneg.2 (gauge_pos u.coe_ne_zero).le),
    inv_mul_cancel₀ (gauge_pos u.coe_ne_zero).ne']

theorem point_mem_triangle (u : Circle) : point u ∈ triangle :=
  mem_image_of_mem _ (gauge_point_eq u).le

theorem injective_point : Function.Injective point := by
  intro u w e
  have h := congrArg ofPlane e
  simp only [point, ofPlane_toPlane] at h
  have hn := congrArg norm h
  simp only [norm_smul, Circle.norm_coe, mul_one, norm_inv, Real.norm_eq_abs,
    abs_of_pos (gauge_pos u.coe_ne_zero), abs_of_pos (gauge_pos w.coe_ne_zero), inv_inj] at hn
  rw [hn] at h
  exact Circle.ext (smul_right_injective ℂ (inv_ne_zero (gauge_pos w.coe_ne_zero).ne') h)

/-- The corners of the triangle, in counterclockwise order. -/
def corner : Fin 3 → ℂ :=
  ![leftPoint, outerPoint, rightPoint]

/-- The seam opposite to a corner. -/
def edge (k : Fin 3) : Set ℂ :=
  segment ℝ (corner (k + 1)) (corner (k + 2))

theorem form_ofPlane_of_mem_edge {k : Fin 3} {z : ℂ} (hz : z ∈ edge k) :
    form k (ofPlane z) = 1 ∧ gauge (ofPlane z) = 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  obtain rfl : b = (1 : ℝ) - a := by linarith
  have key : ∀ j, form j (ofPlane (a • corner (k + 1) + (1 - a) • corner (k + 2))) ≤ 1 ∧
      (j = k → form j (ofPlane (a • corner (k + 1) + (1 - a) • corner (k + 2))) = 1) := by
    intro j
    fin_cases k <;> fin_cases j <;>
      simp [form, ofPlane, corner, leftPoint, rightPoint, outerPoint] <;>
      first | constructor <;> linarith | linarith
  exact ⟨(key k).2 rfl, le_antisymm (max_le (key 0).1 (max_le (key 1).1 (key 2).1))
    (((key k).2 rfl).symm.le.trans (form_le_gauge k _))⟩

/-- Each point of a seam is on the loop, in the arc of that seam. -/
theorem exists_point_eq {k : Fin 3} {z : ℂ} (hz : z ∈ edge k) :
    ∃ u : Circle, form k u = gauge u ∧ point u = z := by
  obtain ⟨h1, h2⟩ := form_ofPlane_of_mem_edge hz
  set w := ofPlane z with hw
  have hw0 : w ≠ 0 := fun e => by
    rw [e, show gauge 0 = 0 by simp [gauge, form]] at h2
    exact zero_ne_one h2
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  let u : Circle := Circle.direction w hw0
  have hu : (u : ℂ) = ‖w‖⁻¹ • w := by
    simp [u, Circle.coe_direction, Complex.real_smul, div_eq_inv_mul]
  refine ⟨u, ?_, ?_⟩
  · rw [hu, form_smul, gauge_smul (by positivity), h1, h2]
  · rw [point, hu, gauge_smul (by positivity), h2, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul, hw, toPlane_ofPlane]

/-- In the arc of a seam the loop runs along that seam. -/
theorem point_mem_edge {k : Fin 3} {u : Circle} (hu : form k u = gauge u) : point u ∈ edge k := by
  set w := (gauge u)⁻¹ • (u : ℂ) with hw
  have hG := (gauge_pos u.coe_ne_zero).ne'
  have h1 : form k w = 1 := by rw [hw, form_smul, hu, inv_mul_cancel₀ hG]
  have hle : ∀ j, form j w ≤ 1 := fun j => gauge_point_eq u ▸ form_le_gauge j w
  have h0 := hle 0
  have hb := hle 1
  have hc := hle 2
  change toPlane w ∈ edge k
  fin_cases k <;> simp [form] at h1 h0 hb hc
  · refine ⟨w.im - w.re,
      1 - (w.im - w.re), by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;> simp [toPlane, corner, rightPoint, outerPoint] <;> nlinarith
  · refine ⟨1 - (w.re - w.im), w.re - w.im, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;> simp [toPlane, corner, leftPoint, rightPoint] <;> nlinarith
  · refine ⟨w.re, 1 - w.re, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;> simp [toPlane, corner, leftPoint, outerPoint] <;> nlinarith

theorem edge_subset (k : Fin 3) : edge k ⊆ triangle := fun z hz => by
  exact ⟨ofPlane z, (form_ofPlane_of_mem_edge hz).2.le, toPlane_ofPlane z⟩

theorem centre_mem : centre ∈ triangle :=
  mem_image_of_mem _ (by simp [gauge, form])

theorem centre_notMem_edge (k : Fin 3) : centre ∉ edge k := fun h => by
  have := (form_ofPlane_of_mem_edge h).2
  simp [centre, ofPlane_toPlane, gauge, form] at this

/-- The points between the centre and the loop are in the triangle. -/
theorem toPlane_smul_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : Circle) :
    toPlane (t • ((gauge u)⁻¹ • (u : ℂ))) ∈ triangle :=
  mem_image_of_mem _ (by
    simp only [mem_ofPred_eq]
    rw [gauge_smul ht.1, gauge_point_eq, mul_one]
    exact ht.2)

/-- A map of the triangle is *positive* if it is continuous and injective there and carries the
loop of seams to a loop which turns once around the image of the centre. -/
structure Positive (g : ℂ → ℂ) : Prop where
  /-- The map is continuous. -/
  continuousOn : ContinuousOn g triangle
  /-- The map is injective. -/
  injOn : InjOn g triangle
  /-- The loop turns once around the image of the centre. -/
  turns_centre : turns (fun u => g (point u) - g centre) = 1

theorem Positive.continuous_loop {g : ℂ → ℂ} (hg : Positive g) :
    Continuous fun u => g (point u) :=
  hg.continuousOn.comp_continuous continuous_point point_mem_triangle

/-- A positive loop turns at most once around any point off it. -/
theorem Positive.turns_eq_zero_or_one {g : ℂ → ℂ} (hg : Positive g) {z : ℂ}
    (hz : ∀ u, g (point u) ≠ z) :
    turns (fun u => g (point u) - z) = 0 ∨ turns (fun u => g (point u) - z) = 1 := by
  by_cases hin : z ∈ g '' triangle
  · obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hin
    right
    rw [← hg.turns_centre]
    have hm : ∀ t : I, toPlane ((t : ℝ) • w) ∈ triangle := fun t => mem_image_of_mem _ (by
      simp only [mem_ofPred_eq]
      rw [gauge_smul t.2.1]
      exact mul_le_one₀ t.2.2 (gauge_nonneg w) hw)
    refine (turns_eq_of_homotopy (fun p => g (point p.2) - g (toPlane ((p.1 : ℝ) • w)))
      ((hg.continuous_loop.comp continuous_snd).sub (hg.continuousOn.comp_continuous
        (continuous_toPlane.comp (by fun_prop)) fun p => hm p.1)) (fun p e => ?_)
      (fun u => by simp [centre]) fun u => by simp).symm
    have h := congrArg ofPlane (hg.injOn (point_mem_triangle _) (hm _) (sub_eq_zero.1 e))
    simp only [point, ofPlane_toPlane] at h
    have hG := congrArg gauge h
    rw [gauge_point_eq, gauge_smul p.1.2.1] at hG
    have hw1 : gauge w ≤ 1 := hw
    have hp1 : (p.1 : ℝ) = 1 := by nlinarith [p.1.2.1, p.1.2.2]
    refine hz p.2 ?_
    rw [point, h, hp1, one_smul]
  · left
    have hne : g centre - z ≠ 0 := sub_ne_zero.2 fun e => hin ⟨_, centre_mem, e⟩
    rw [← turns_const hne]
    refine turns_eq_of_homotopy
      (fun p => g (toPlane ((1 - (p.1 : ℝ)) • ((gauge p.2)⁻¹ • (p.2 : ℂ)))) - z)
      ((hg.continuousOn.comp_continuous (f := fun p : I × Circle =>
        toPlane ((1 - (p.1 : ℝ)) • ((gauge p.2)⁻¹ • (p.2 : ℂ)))) (continuous_toPlane.comp ?_)
        fun p => toPlane_smul_mem (unitInterval.symm p.1).2 p.2).sub continuous_const)
      (fun p e => hin ⟨_, toPlane_smul_mem (unitInterval.symm p.1).2 p.2, sub_eq_zero.1 e⟩)
      (fun u => by simp [point]) fun u => by simp [centre]
    exact (by fun_prop : Continuous fun p : I × Circle => (1 - (p.1 : ℝ))).smul
      ((((continuous_gauge.comp continuous_subtype_val).inv₀ fun u : Circle =>
        (gauge_pos u.coe_ne_zero).ne').smul continuous_subtype_val).comp continuous_snd)

/-- For two different corners, a linear map exchanging the forms, which turns backwards. -/
theorem exists_swap_loop {i j : Fin 3} (hij : i ≠ j) :
    ∃ S : Circle → ℂ, Continuous S ∧
      (∀ u k, form (Equiv.swap i j k) (S u) = form k u) ∧ turns S = -1 := by
  have hconj : ∀ {c : ℂ}, c ≠ 0 → turns (fun u : Circle => c * starRingEnd ℂ (u : ℂ)) = -1 :=
    fun {c} hc => (turns_const_mul hc (by fun_prop) fun u => by simp).trans turns_conj
  let S₀ : Circle → ℂ := fun u => ⟨(u : ℂ).im, (u : ℂ).re⟩
  let S₁ : Circle → ℂ := fun u => ⟨(u : ℂ).re - (u : ℂ).im, -(u : ℂ).im⟩
  let S₂ : Circle → ℂ := fun u => ⟨-(u : ℂ).re, (u : ℂ).im - (u : ℂ).re⟩
  have hcont : ∀ {a b : Circle → ℝ}, Continuous a → Continuous b →
      Continuous fun u => (⟨a u, b u⟩ : ℂ) := fun {a b} ha hb =>
    (show Continuous fun u => (a u : ℂ) + (b u : ℂ) * Complex.I by fun_prop).congr fun u =>
      (Complex.mk_eq_add_mul_I _ _).symm
  have c₀ : Continuous S₀ := hcont (by fun_prop) (by fun_prop)
  have c₁ : Continuous S₁ := hcont (by fun_prop) (by fun_prop)
  have c₂ : Continuous S₂ := hcont (by fun_prop) (by fun_prop)
  have hu : ∀ u : Circle, (u : ℂ).re = 0 → (u : ℂ).im = 0 → False := fun u a b =>
    u.coe_ne_zero (Complex.ext a b)
  have t₀ : turns S₀ = -1 := by
    rw [← hconj Complex.I_ne_zero]
    exact congrArg turns (funext fun u => Complex.ext (by simp [S₀]) (by simp [S₀]))
  have t₁ : turns S₁ = -1 := by
    rw [← turns_conj]
    refine turns_eq_of_segment c₁ (by fun_prop) fun u ⟨a, b, ha, hb, hab, e⟩ => ?_
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp [S₁] at h1 h2
    have hy : (u : ℂ).im = 0 := by nlinarith
    rw [hy] at h1
    exact hu u (by nlinarith) hy
  have t₂ : turns S₂ = -1 := by
    rw [← hconj (neg_ne_zero.2 one_ne_zero)]
    refine turns_eq_of_segment c₂ (by fun_prop) fun u ⟨a, b, ha, hb, hab, e⟩ => ?_
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp [S₂] at h1 h2
    have hx : (u : ℂ).re = 0 := by nlinarith
    rw [hx] at h2
    exact hu u hx (by nlinarith)
  have hs : ∀ (p q : Fin 3) (S : Circle → ℂ), Continuous S →
      (∀ u k, form (Equiv.swap p q k) (S u) = form k u) → turns S = -1 →
      (i = p ∧ j = q ∨ i = q ∧ j = p) → ∃ S : Circle → ℂ, Continuous S ∧
        (∀ u k, form (Equiv.swap i j k) (S u) = form k u) ∧ turns S = -1 := by
    rintro p q S hS hf ht (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨S, hS, hf, ht⟩
    · exact ⟨S, hS, by rwa [Equiv.swap_comm], ht⟩
  by_cases h0 : i ≠ 2 ∧ j ≠ 2
  · refine hs 0 1 S₀ c₀ (fun u k => ?_) t₀ (by omega)
    fin_cases k <;> simp [form, S₀, Equiv.swap_apply_def] <;> ring
  by_cases h1 : i ≠ 0 ∧ j ≠ 0
  · refine hs 1 2 S₁ c₁ (fun u k => ?_) t₁ (by omega)
    fin_cases k <;> simp [form, S₁, Equiv.swap_apply_def] <;> ring
  · refine hs 0 2 S₂ c₂ (fun u k => ?_) t₂ (by omega)
    fin_cases k <;> simp [form, S₂, Equiv.swap_apply_def] <;> ring

/-- Two positive maps do not carry the seams onto the same arcs with two exchanged. -/
theorem not_positive_swap {g g' : ℂ → ℂ} (hg : Positive g) (hg' : Positive g') {i j : Fin 3}
    (hij : i ≠ j) (h : ∀ k, g' '' edge k = g '' edge (Equiv.swap i j k)) : False := by
  have hinj : Function.Injective fun u => g (point u) := fun u w e =>
    injective_point (hg.injOn (point_mem_triangle u) (point_mem_triangle w) e)
  have harc : ∀ u k, form k (u : Circle) = gauge u → ∃ w : Circle,
      form (Equiv.swap i j k) w = gauge w ∧ g (point w) = g' (point u) := by
    intro u k hk
    obtain ⟨z, hz, he⟩ := h k ▸ mem_image_of_mem g' (point_mem_edge hk)
    obtain ⟨w, hw, rfl⟩ := exists_point_eq hz
    exact ⟨w, hw, he⟩
  have hmem : ∀ u, g' (point u) ∈ range fun w => g (point w) := fun u => by
    obtain ⟨k, hk⟩ := exists_form_eq_gauge (u : ℂ)
    obtain ⟨w, -, hw⟩ := harc u k hk
    exact ⟨w, hw⟩
  let e := (hg.continuous_loop.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  let τ : C(Circle, Circle) := ⟨fun u => e.symm ⟨_, hmem u⟩,
    e.symm.continuous.comp (hg'.continuous_loop.subtype_mk hmem)⟩
  have hτ : ∀ u, g (point (τ u)) = g' (point u) := fun u =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem u⟩)
  obtain ⟨S, hS, hSf, hSt⟩ := exists_swap_loop hij
  have hdeg : Circle.degree τ = -1 := by
    rw [← turns_coe_comp, ← hSt]
    refine turns_eq_of_segment (by fun_prop) hS fun u ⟨a, b, ha, hb, hab, he⟩ => ?_
    obtain ⟨k, hk⟩ := exists_form_eq_gauge (u : ℂ)
    obtain ⟨w, hw, hwu⟩ := harc u k hk
    have hwτ : w = τ u := hinj (hwu.trans (hτ u).symm)
    have hpos : 0 < form (Equiv.swap i j k) (τ u : ℂ) := by
      rw [← hwτ, hw]
      exact gauge_pos w.coe_ne_zero
    have hpos' : 0 < form (Equiv.swap i j k) (S u) := by
      rw [hSf, hk]
      exact gauge_pos u.coe_ne_zero
    have := congrArg (form (Equiv.swap i j k)) he
    rw [form_add, form_smul, form_smul] at this
    have h0 : form (Equiv.swap i j k) 0 = 0 := by
      have := form_smul (Equiv.swap i j k) 0 0
      simpa using this
    rw [h0] at this
    rcases ha.lt_or_eq with ha' | rfl
    · nlinarith [mul_pos ha' hpos, mul_nonneg hb hpos'.le]
    · rw [zero_add] at hab
      subst hab
      linarith
  have hoff : ∀ u, g (point u) ≠ g' centre := by
    intro u he
    obtain ⟨k, hk⟩ := exists_form_eq_gauge (u : ℂ)
    obtain ⟨q, hq, hqe⟩ : g' centre ∈ g' '' edge (Equiv.swap i j k) := by
      rw [h, Equiv.swap_apply_self, ← he]
      exact mem_image_of_mem g (point_mem_edge hk)
    exact centre_notMem_edge _ (hg'.injOn (edge_subset _ hq) centre_mem hqe ▸ hq)
  have hkey : turns (fun u => g' (point u) - g' centre) =
      turns (fun u => g (point u) - g' centre) * Circle.degree τ := by
    rw [← turns_comp (f := fun u => g (point u) - g' centre)
      (hg.continuous_loop.sub continuous_const) (fun u => sub_ne_zero.2 (hoff u))]
    exact congrArg turns (funext fun u => by rw [Function.comp_apply, hτ])
  rw [hg'.turns_centre, hdeg] at hkey
  rcases hg.turns_eq_zero_or_one hoff with h0 | h0 <;> rw [h0] at hkey <;> omega

/-- A map which is continuous and injective on the triangle and has local degree one at the
centre is positive. -/
theorem positive_of_isOrientationPreservingAt {g : ℂ → ℂ} (hc : ContinuousOn g triangle)
    (hi : InjOn g triangle) (ho : IsOrientationPreservingAt g centre) : Positive g := by
  refine ⟨hc, hi, ?_⟩
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, ⟨H⟩⟩ := ho
  let q : Circle → ℂ := fun u => (gauge u)⁻¹ • (u : ℂ)
  have hq : Continuous q := ((continuous_gauge.comp continuous_subtype_val).inv₀ fun u : Circle =>
    (gauge_pos u.coe_ne_zero).ne').smul continuous_subtype_val
  have hq0 : ∀ u, q u ≠ 0 := fun u =>
    smul_ne_zero (inv_ne_zero (gauge_pos u.coe_ne_zero).ne') u.coe_ne_zero
  obtain ⟨B, hB⟩ := (isCompact_range ((continuous_toPlane.comp hq).sub
    (continuous_const (y := centre)))).isBounded.exists_norm_le
  set s : ℝ := min 1 (ε / (2 * (|B| + 1))) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  let w : Circle → ℂ := fun u => toPlane (s • q u)
  have hlin : ∀ (t : ℝ) (z : ℂ), toPlane (t • z) - centre = t • (toPlane z - centre) := by
    intro t z
    apply Complex.ext <;> simp [toPlane, centre] <;> ring
  have hw : ∀ u, w u ∈ ball centre ε \ {centre} := by
    intro u
    refine ⟨?_, fun e => smul_ne_zero hs0.ne' (hq0 u) ?_⟩
    · rw [mem_ball_iff_norm, hlin, norm_smul, Real.norm_of_nonneg hs0.le]
      have h1 : ‖toPlane (q u) - centre‖ ≤ |B| + 1 :=
        (hB _ ⟨u, rfl⟩).trans ((le_abs_self B).trans (by linarith))
      have h2 : s * (2 * (|B| + 1)) ≤ ε := by
        rw [← le_div_iff₀ (by positivity)]
        exact min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_left h1 hs0.le]
    · have := congrArg ofPlane e
      simpa [w, centre, ofPlane_toPlane] using this
  have hwc : Continuous w := continuous_toPlane.comp (hq.const_smul s)
  calc turns (fun u => g (point u) - g centre)
      = turns (fun u => g (w u) - g centre) := by
        have hm : ∀ t : I, ((1 - (t : ℝ)) + t * s) ∈ Ioc (0 : ℝ) 1 := fun t => by
          have hs1 : s ≤ 1 := min_le_left _ _
          constructor <;> nlinarith [t.2.1, t.2.2]
        refine turns_eq_of_homotopy
          (fun p => g (toPlane (((1 - (p.1 : ℝ)) + p.1 * s) • q p.2)) - g centre)
          ((hc.comp_continuous (f := fun p : I × Circle =>
            toPlane (((1 - (p.1 : ℝ)) + p.1 * s) • q p.2))
            (continuous_toPlane.comp ((by fun_prop : Continuous fun p : I × Circle =>
              (1 - (p.1 : ℝ)) + p.1 * s).smul (hq.comp continuous_snd)))
            fun p => toPlane_smul_mem (Ioc_subset_Icc_self (hm p.1)) p.2).sub continuous_const)
          (fun p e => ?_) (fun u => by simp [point, q]) fun u => by simp [w]
        have h := congrArg ofPlane (hi (toPlane_smul_mem (Ioc_subset_Icc_self (hm p.1)) p.2)
          centre_mem (sub_eq_zero.1 e))
        simp only [centre, ofPlane_toPlane] at h
        exact smul_ne_zero (hm p.1).1.ne' (hq0 p.2) h
    _ = turns (fun u => w u - centre) := by
        refine turns_eq_of_homotopy (fun p => (H (p.1, ⟨w p.2, hw p.2⟩) : ℂ)) ?_
          (fun p => (H _).2) (fun u => ?_) fun u => ?_
        · exact continuous_subtype_val.comp (H.continuous.comp
            (continuous_fst.prodMk ((hwc.comp continuous_snd).subtype_mk _)))
        · rw [H.apply_zero, hφ]
        · rw [H.apply_one, hψ]
    _ = turns (fun u : Circle => (-1 : ℂ) * u) := by
        refine turns_eq_of_segment (hwc.sub continuous_const) (by fun_prop)
          fun u ⟨a, b, ha, hb, hab, e⟩ => ?_
        have hc' : 0 < (gauge u)⁻¹ := inv_pos.2 (gauge_pos u.coe_ne_zero)
        have h1 := congrArg Complex.re e
        have h2 := congrArg Complex.im e
        simp [w, q, toPlane, centre] at h1 h2
        have hne : 0 < a * (s * (gauge u)⁻¹) + b := by
          rcases ha.lt_or_eq with ha' | rfl
          · positivity
          · linarith
        have hx : (u : ℂ).re = 0 := by nlinarith
        rw [hx] at h2
        exact u.coe_ne_zero (Complex.ext hx (by simp; nlinarith))
    _ = 1 := (turns_const_mul (by norm_num) continuous_subtype_val
        fun u => u.coe_ne_zero).trans turns_coe

/-- A homeomorphism of the plane with compact support is joined to the identity through
injective maps. -/
theorem exists_family_of_compact_support (K : ℂ ≃ₜ ℂ) {R : ℝ}
    (hK : ∀ z, R ≤ ‖z‖ → K z = z) :
    ∃ F : ℝ × ℂ → ℂ, Continuous F ∧ (∀ z, F (0, z) = z) ∧ (∀ z, F (1, z) = K z) ∧
      ∀ t, Function.Injective fun z => F (t, z) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖K z - z‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) (max R 0)).image_of_continuousOn
      (f := fun z => K z - z) (by fun_prop)).isBounded.exists_norm_le
    refine ⟨max C 0, fun z => ?_⟩
    rcases le_or_gt ‖z‖ (max R 0) with h | h
    · exact (hC _ ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩).trans (le_max_left _ _)
    · rw [hK z ((le_max_left _ _).trans h.le), sub_self, norm_zero]
      exact le_max_right _ _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨fun p => p.2 + p.1 • (K (p.1⁻¹ • p.2) - p.1⁻¹ • p.2), continuous_iff_continuousAt.2
    fun p => continuousAt_snd.add ?_, fun z => by simp, fun z => by simp, fun t z z' e => ?_⟩
  · obtain ⟨t, z⟩ := p
    rcases eq_or_ne t 0 with rfl | ht
    · change Filter.Tendsto _ _ _
      simp only [zero_smul]
      refine squeeze_zero_norm (a := fun p : ℝ × ℂ => |p.1| * C) (fun p => ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
      · exact (continuous_fst.abs.mul continuous_const).tendsto' _ _ (by simp)
    · have hi : ContinuousAt (fun p : ℝ × ℂ => p.1⁻¹ • p.2) (t, z) :=
        (continuousAt_fst.inv₀ ht).smul continuousAt_snd
      exact continuousAt_fst.smul ((K.continuous.continuousAt.comp hi).sub hi)
  · rcases eq_or_ne t 0 with rfl | ht
    · simpa using e
    · simp only [smul_sub, smul_inv_smul₀ ht, add_sub_cancel] at e
      exact smul_right_injective ℂ (inv_ne_zero ht) (K.injective (smul_right_injective ℂ ht e))

/-- A homeomorphism of the plane with compact support keeps positivity. -/
theorem Positive.homeo_comp {g : ℂ → ℂ} (hg : Positive g) (K : ℂ ≃ₜ ℂ) {R : ℝ}
    (hK : ∀ z, R ≤ ‖z‖ → K z = z) : Positive (K ∘ g) := by
  obtain ⟨F, hF, h0, h1, hinj⟩ := exists_family_of_compact_support K hK
  refine ⟨K.continuous.comp_continuousOn hg.continuousOn,
    fun a ha b hb e => hg.injOn ha hb (K.injective e), ?_⟩
  rw [← hg.turns_centre]
  refine (turns_eq_of_homotopy (fun p => F (p.1, g (point p.2)) - F (p.1, g centre)) ?_
    (fun p e => ?_) (fun u => by simp [h0]) fun u => by simp [h1]).symm
  · exact (hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hg.continuous_loop.comp continuous_snd))).sub (hF.comp (by fun_prop))
  · have h := hg.injOn (point_mem_triangle _) centre_mem (hinj _ (sub_eq_zero.1 e))
    obtain ⟨k, hk⟩ := exists_form_eq_gauge (p.2 : ℂ)
    exact centre_notMem_edge k (h ▸ point_mem_edge hk)

/-- The identity is positive. -/
theorem positive_id : Positive id :=
  positive_of_isOrientationPreservingAt continuousOn_id (injOn_id _)
    (isOrientationPreservingAt_id _)

end BordismPresentation.SeamOrientation
