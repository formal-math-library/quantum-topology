/-
Circles over the equator on the Heegaard torus of `S² × S¹`.
-/
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.SphereCircle.WavePair
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.SphereCircleVolume
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.SeibergWitten.FrameForm

/-!
# Waves on the Heegaard torus of `S² × S¹`

For a complex number `w` the wave of `w` is the circle on the Heegaard torus of `S² × S¹` that over
the point `u` of the equator has the angle `⟨w, u⟩`.  The waves of `0` and of `i` are the two
circles of the diagram with two crossings, and any two waves at distance one are their images under
a homeomorphism that keeps the two solid tori.  So they form a diagram, whose periodic domains and
pairings are known.

## Main results

* `FloerAnalysis.SphereCircleWaves.isPointedHeegaardDiagram`: two waves at distance one.
* `FloerAnalysis.SphereCircleWaves.exists_eq_of_isPeriodicDomain`: their periodic domains.
* `FloerAnalysis.SphereCircleWaves.hasChernPairing`,
  `FloerAnalysis.SphereCircleWaves.eq_of_hasChernPairing`: the pairings.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Module Manifold3.SphereCircle HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FloerAnalysis

namespace SphereCircleWaves

open SphereCirclePair (eq_of_exp_eq equator_angle turn exp_turn turn_exp continuousAt_turn)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The inner product of `w` with the horizontal part of the point of the sphere. -/
abbrev tilt (w : ℂ) (p : Space) : ℝ :=
  w.re * (p.1 : EuclideanSpace ℝ (Fin 3)) 0 + w.im * (p.1 : EuclideanSpace ℝ (Fin 3)) 1

/-- The wave of `w`: over the point `u` of the equator it has the angle `⟨w, u⟩`. -/
abbrev wave (w : ℂ) : Fin 1 → Circle → Space := fun _ u =>
  equator (Circle.exp (w.re * (u : ℂ).re + w.im * (u : ℂ).im)) u

/-- One under the wave of `w` and zero over it, with a jump at the angle `π`. -/
abbrev under (w : ℂ) (p : Space) : ℤ := if Complex.arg p.2 < tilt w p then 1 else 0

theorem tilt_equator (w : ℂ) (a u : Circle) :
    tilt w (equator a u) = w.re * (u : ℂ).re + w.im * (u : ℂ).im := by
  simp [tilt, coe_equator_fst]

theorem continuous_tilt (w : ℂ) : Continuous (tilt w) := by fun_prop

/-- The lower and the upper circle of the diagram with two crossings are waves. -/
theorem wave_zero_and_I : wave 0 = SphereCirclePair.lowerCircle ∧
    wave Complex.I = SphereCirclePair.upperCircle := by
  constructor <;> funext _ u <;> simp [wave]

theorem abs_tilt_le {w : ℂ} (hw : ‖w‖ ≤ 1) (p : Space) : |tilt w p| ≤ 1 := by
  have h : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := Manifold3.sphere_fin_three_sq p.1
  have h1 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  have h2 : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 2)]
  rw [← sq_le_one_iff_abs_le_one]
  have h3 := sq_nonneg (w.re * (p.1 : EuclideanSpace ℝ (Fin 3)) 1 -
    w.im * (p.1 : EuclideanSpace ℝ (Fin 3)) 0)
  have h4 : (w.re ^ 2 + w.im ^ 2) * ((p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) ≤ 1 :=
    mul_le_one₀ h1 (by positivity) h2
  nlinarith

theorem mem_wave {w : ℂ} {p : Space} (hp : p ∈ lower ∩ upper) :
    p ∈ Manifold3.circleSet (wave w) ↔ p.2 = Circle.exp (tilt w p) := by
  constructor
  · intro h
    obtain ⟨_, u, rfl⟩ := Manifold3.mem_circleSet.1 h
    rw [tilt_equator, equator_snd]
  · intro h
    refine Manifold3.mem_circleSet.2 ⟨0, angle p, ?_⟩
    show equator (Circle.exp (w.re * (angle p : ℂ).re + w.im * (angle p : ℂ).im)) (angle p) = p
    rw [coe_angle hp]
    exact h.symm ▸ equator_angle hp

/-! ### The homeomorphisms -/

/-- The sphere turned about its axis. -/
def turnSphere (v : Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(v : ℂ).re * (x : EuclideanSpace ℝ (Fin 3)) 0 - (v : ℂ).im * (x : EuclideanSpace ℝ (Fin 3)) 1,
      (v : ℂ).im * (x : EuclideanSpace ℝ (Fin 3)) 0 + (v : ℂ).re * (x : EuclideanSpace ℝ (Fin 3)) 1,
      (x : EuclideanSpace ℝ (Fin 3)) 2], by
    have h := Manifold3.sphere_fin_three_sq x
    have hv := Circle.normSq_coe v
    rw [Complex.normSq_apply] at hv
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    linear_combination h + ((x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) * hv⟩

theorem continuous_turnSphere (v : Circle) : Continuous (turnSphere v) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> (simp; fun_prop)

theorem turnSphere_inv (v : Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    turnSphere v⁻¹ (turnSphere v x) = x := by
  have hv := Circle.normSq_coe v
  rw [Complex.normSq_apply] at hv
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · simp [turnSphere]
    linear_combination (x : EuclideanSpace ℝ (Fin 3)) 0 * hv
  · simp [turnSphere]
    linear_combination (x : EuclideanSpace ℝ (Fin 3)) 1 * hv
  · simp [turnSphere]

/-- The shear by the wave of `w`, followed by a turn of the sphere. -/
def move (v : Circle) (w : ℂ) : Space ≃ₜ Space where
  toFun p := (turnSphere v p.1, p.2 * Circle.exp (tilt w p))
  invFun p := (turnSphere v⁻¹ p.1, p.2 * (Circle.exp (tilt w (turnSphere v⁻¹ p.1, 1)))⁻¹)
  left_inv p := by
    refine Prod.ext (turnSphere_inv v p.1) ?_
    show p.2 * _ * (Circle.exp (tilt w (turnSphere v⁻¹ (turnSphere v p.1), 1)))⁻¹ = _
    rw [turnSphere_inv]
    exact mul_inv_cancel_right _ _
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simpa using turnSphere_inv v⁻¹ p.1
    · exact inv_mul_cancel_right _ _
  continuous_toFun := ((continuous_turnSphere v).comp continuous_fst).prodMk
    (continuous_snd.mul (Circle.exp.continuous.comp (continuous_tilt w)))
  continuous_invFun := ((continuous_turnSphere v⁻¹).comp continuous_fst).prodMk
    (continuous_snd.mul (Circle.exp.continuous.comp ((continuous_tilt w).comp
      (((continuous_turnSphere v⁻¹).comp continuous_fst).prodMk continuous_const))).inv)

theorem move_equator (v : Circle) (w : ℂ) (a u : Circle) : move v w (equator a u) =
    equator (a * Circle.exp (w.re * (u : ℂ).re + w.im * (u : ℂ).im)) (v * u) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext i
    fin_cases i
    · simp [move, turnSphere, coe_equator_fst]
    · simp [move, turnSphere, coe_equator_fst]
      ring
    · simp [move, turnSphere, coe_equator_fst]
  · show a * Circle.exp (tilt w (equator a u)) = _
    rw [tilt_equator]
    rfl

/-- The move carries the wave of `w'` to that of `v (w' + w)`. -/
theorem range_move_wave (v : Circle) (w w' : ℂ) (k : Fin 1) :
    range (move v w ∘ wave w' k) = range (wave (v * (w' + w)) k) := by
  have hv := Circle.normSq_coe v
  rw [Complex.normSq_apply] at hv
  have h : move v w ∘ wave w' k = wave (v * (w' + w)) k ∘ fun u => v * u := by
    funext u
    show move v w (equator _ u) = equator _ (v * u)
    rw [move_equator, ← Circle.exp_add]
    congr 2
    simp
    linear_combination (-(w'.re + w.re) * (u : ℂ).re - (w'.im + w.im) * (u : ℂ).im) * hv
  rw [h]
  exact (Equiv.mulLeft v).surjective.range_comp (wave (v * (w' + w)) k)

theorem image_move_lower (v : Circle) (w : ℂ) : move v w '' lower = lower := by
  ext p
  rw [(move v w).image_eq_preimage_symm]
  show (turnSphere v⁻¹ p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 ↔ _
  simp [turnSphere, lower]

theorem image_move_upper (v : Circle) (w : ℂ) : move v w '' upper = upper := by
  ext p
  rw [(move v w).image_eq_preimage_symm]
  show 0 ≤ (turnSphere v⁻¹ p.1 : EuclideanSpace ℝ (Fin 3)) 2 ↔ _
  simp [turnSphere, upper]

theorem isEmbedding_wave (w : ℂ) (k : Fin 1) : Topology.IsEmbedding (wave w k) := by
  refine (Continuous.isClosedEmbedding (continuous_equator.comp ((Circle.exp.continuous.comp
    (by fun_prop)).prodMk continuous_id)) fun u u' h => ?_).isEmbedding
  have h1 : ((wave w k u).1 : EuclideanSpace ℝ (Fin 3)) = (wave w k u').1 :=
    congrArg (fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3))) h
  refine Circle.ext (Complex.ext ?_ ?_)
  · simpa [coe_equator_fst] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h1
  · simpa [coe_equator_fst] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h1

variable {w₁ w₂ : ℂ}

/-- Two waves at distance one are images of those of `0` and `i`. -/
theorem exists_move (h : ‖w₂ - w₁‖ = 1) : ∃ (v : Circle) (w : ℂ),
    v * (0 + w) = w₁ ∧ v * (Complex.I + w) = w₂ := by
  have hv : ‖(w₂ - w₁) / Complex.I‖ = 1 := by rw [norm_div, h, Complex.norm_I, div_one]
  have h0 : (w₂ - w₁) / Complex.I ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hv⟩, w₁ / ((w₂ - w₁) / Complex.I), ?_, ?_⟩
  · show (w₂ - w₁) / Complex.I * _ = _
    rw [zero_add, mul_div_cancel₀ _ h0]
  · show (w₂ - w₁) / Complex.I * _ = _
    rw [mul_add, mul_div_cancel₀ _ h0, div_mul_cancel₀ _ Complex.I_ne_zero]
    ring

/-- The Heegaard torus off the waves of `w₁` and `w₂`. -/
abbrev offWaves (w₁ w₂ : ℂ) : Set Space :=
  (lower ∩ upper) \ (Manifold3.circleSet (wave w₁) ∪ Manifold3.circleSet (wave w₂))

theorem offWaves_zero_I : offWaves 0 Complex.I = SphereCirclePair.offCircles := by
  rw [offWaves, wave_zero_and_I.1, wave_zero_and_I.2]

theorem image_move_circleSet (v : Circle) (w w' : ℂ) :
    move v w '' Manifold3.circleSet (wave w') = Manifold3.circleSet (wave (v * (w' + w))) := by
  rw [Manifold3.circleSet, Manifold3.circleSet, image_iUnion]
  exact iUnion_congr fun k => by rw [← range_comp]; exact range_move_wave v w w' k

theorem image_move_offWaves (v : Circle) (w w' w'' : ℂ) :
    move v w '' offWaves w' w'' = offWaves (v * (w' + w)) (v * (w'' + w)) := by
  rw [offWaves, image_sdiff (move v w).injective, image_inter (move v w).injective, image_union,
    image_move_lower, image_move_upper, image_move_circleSet, image_move_circleSet]

/-- **Two waves at distance one form a pointed Heegaard diagram**, with any basepoint. -/
theorem isPointedHeegaardDiagram (h : ‖w₂ - w₁‖ = 1) {z : Space} (hz : z ∈ offWaves w₁ w₂) :
    Manifold3.IsPointedHeegaardDiagram 1 1 lower upper (wave w₁) (wave w₂) fun _ => z := by
  obtain ⟨v, w, rfl, rfl⟩ := exists_move h
  rw [← image_move_offWaves, offWaves_zero_I] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have h' := (SphereCirclePair.isPointedHeegaardDiagram hy).map_homeomorph (move v w)
  rw [image_move_lower, image_move_upper] at h'
  refine h'.congr (fun _ => isEmbedding_wave _ _) (fun _ => isEmbedding_wave _ _) (fun i => ?_)
    fun i => ?_
  · rw [← range_move_wave, wave_zero_and_I.1]
  · rw [← range_move_wave, wave_zero_and_I.2]

/-- The argument of a product with a point of the circle of small angle. -/
theorem arg_mul_exp_cases {a : Circle} {c : ℝ} (hc : |c| ≤ 1) :
    Complex.arg ((a * Circle.exp c : Circle) : ℂ) = Complex.arg a + c ∨
      Complex.arg ((a * Circle.exp c : Circle) : ℂ) = Complex.arg a + c - 2 * π ∧
        π < Complex.arg a + c ∨
      Complex.arg ((a * Circle.exp c : Circle) : ℂ) = Complex.arg a + c + 2 * π ∧
        Complex.arg a + c ≤ -π := by
  have hπ := Real.pi_gt_three
  have hl := Complex.neg_pi_lt_arg (a : ℂ)
  have hu := Complex.arg_le_pi (a : ℂ)
  rw [abs_le] at hc
  have he : a * Circle.exp c = Circle.exp (Complex.arg a + c) := by
    rw [Circle.exp_add, Circle.exp_arg]
  rcases lt_or_ge π (Complex.arg a + c) with h | h
  · refine Or.inr (Or.inl ⟨?_, h⟩)
    rw [he, ← Circle.exp_sub_two_pi]
    exact Circle.arg_exp (by linarith) (by linarith)
  rcases le_or_gt (Complex.arg a + c) (-π) with h' | h'
  · refine Or.inr (Or.inr ⟨?_, h'⟩)
    rw [he, ← Circle.exp_add_two_pi]
    exact Circle.arg_exp (by linarith) (by linarith)
  · refine Or.inl ?_
    rw [he]
    exact Circle.arg_exp h' h

theorem tilt_move (v : Circle) (w w' : ℂ) (p : Space) :
    tilt (v * (w' + w)) (move v w p) = tilt w' p + tilt w p := by
  have hv := Circle.normSq_coe v
  rw [Complex.normSq_apply] at hv
  simp [tilt, move, turnSphere]
  linear_combination ((w'.re + w.re) * (p.1 : EuclideanSpace ℝ (Fin 3)) 0 +
    (w'.im + w.im) * (p.1 : EuclideanSpace ℝ (Fin 3)) 1) * hv

/-- The domain between two waves is carried to the domain between their images. -/
theorem under_move {v : Circle} {w : ℂ} {w' w'' : ℂ} (hw : ‖w‖ ≤ 1) (h' : ‖w'‖ ≤ 1)
    (h'' : ‖w''‖ ≤ 1) (h₁ : ‖(v : ℂ) * (w' + w)‖ ≤ 1) (h₂ : ‖(v : ℂ) * (w'' + w)‖ ≤ 1) (p : Space) :
    under (v * (w' + w)) (move v w p) - under (v * (w'' + w)) (move v w p) =
      under w' p - under w'' p := by
  have hπ := Real.pi_gt_three
  have e₁ := abs_le.1 (tilt_move v w w' p ▸ abs_tilt_le h₁ (move v w p))
  have e₂ := abs_le.1 (tilt_move v w w'' p ▸ abs_tilt_le h₂ (move v w p))
  have e' := abs_le.1 (abs_tilt_le h' p)
  have e'' := abs_le.1 (abs_tilt_le h'' p)
  have hc := abs_tilt_le hw p
  have hl := Complex.neg_pi_lt_arg (p.2 : ℂ)
  have hu := Complex.arg_le_pi (p.2 : ℂ)
  simp only [under, tilt_move]
  rw [show (move v w p).2 = p.2 * Circle.exp (tilt w p) from rfl]
  rw [abs_le] at hc
  rcases arg_mul_exp_cases (a := p.2) (abs_le.2 hc) with h | ⟨h, hlt⟩ | ⟨h, hle⟩ <;> rw [h]
  · simp only [add_lt_add_iff_right]
  · rw [if_pos (by linarith), if_pos (by linarith), if_neg (by linarith), if_neg (by linarith),
      sub_self, sub_self]
  · rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith), if_pos (by linarith),
      sub_self, sub_self]

/-- The difference of the bigons lies between the waves of `0` and `i`. -/
theorem bigons_eq {p : Space} (hp : p ∈ offWaves 0 Complex.I) :
    SphereCirclePair.bigons p = under 0 p - under Complex.I p := by
  have e₀ : tilt 0 p = 0 := by simp [tilt]
  have e₁ : tilt Complex.I p = SphereCirclePair.height p := by
    simp [tilt, SphereCirclePair.height]
  have h₀ : Complex.arg p.2 ≠ 0 := fun h => hp.2 (Or.inl ((mem_wave hp.1).2 (by
    rw [e₀, ← h, Circle.exp_arg])))
  have h₁ : Complex.arg p.2 ≠ SphereCirclePair.height p := fun h => hp.2 (Or.inr
    ((mem_wave hp.1).2 (by rw [e₁, ← h, Circle.exp_arg])))
  simp only [SphereCirclePair.bigons, under, e₀, e₁]
  rcases h₀.lt_or_gt with h | h <;> rcases h₁.lt_or_gt with h' | h' <;>
    simp [h, h', h.not_gt, h'.not_gt]

/-- **The periodic domains of two waves at distance one** are the combinations of the surface and
the domain between the waves. -/
theorem exists_eq_of_isPeriodicDomain (h : ‖w₂ - w₁‖ = 1) (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1)
    {b : Set Space} {φ : Space → ℤ} (hφ : Manifold3.IsPeriodicDomain (lower ∩ upper)
      (Manifold3.circleSet (wave w₁)) (Manifold3.circleSet (wave w₂)) b φ) :
    ∃ a m : ℤ, ∀ y ∈ offWaves w₁ w₂, φ y = a + m * (under w₁ y - under w₂ y) := by
  obtain ⟨v, w, rfl, rfl⟩ := exists_move h
  have hw : ‖w‖ ≤ 1 := by rwa [zero_add, norm_mul, Circle.norm_coe, one_mul] at h₁
  rw [← image_move_lower v w, ← image_move_upper v w, ← image_inter (move v w).injective,
    ← image_move_circleSet, ← image_move_circleSet,
    ← (move v w).image_preimage b] at hφ
  have hφ' := Manifold3.IsPeriodicDomain.comp (move v w).isEmbedding hφ
  rw [wave_zero_and_I.1, wave_zero_and_I.2] at hφ'
  obtain ⟨a, m, hm⟩ := SphereCirclePair.exists_eq_of_isPeriodicDomain hφ'
  refine ⟨a, m, fun y hy => ?_⟩
  rw [← image_move_offWaves] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [under_move hw (by simp) (by simp) h₁ h₂, ← bigons_eq hx]
  exact hm x (offWaves_zero_I ▸ hx : x ∈ SphereCirclePair.offCircles)

/-! ### Duality and pairings -/

/-- The lift of the projection to the circle off the wave of `w`. -/
abbrev lift (w : ℂ) (p : Space) : ℝ :=
  (tilt w p + turn (p.2 / Circle.exp (tilt w p))) / (2 * π)

/-- Off the wave the lift is the argument, raised under the wave by one turn. -/
theorem lift_eq {w : ℂ} (hw : ‖w‖ ≤ 1) {p : Space} (hp : p.2 ≠ Circle.exp (tilt w p)) :
    lift w p = Complex.arg p.2 / (2 * π) + under w p := by
  have hπ := Real.pi_gt_three
  have hl := Complex.neg_pi_lt_arg (p.2 : ℂ)
  have hu := Complex.arg_le_pi (p.2 : ℂ)
  have hc := abs_le.1 (abs_tilt_le hw p)
  have hq : p.2 / Circle.exp (tilt w p) = Circle.exp (Complex.arg p.2 - tilt w p) := by
    rw [Circle.exp_sub, Circle.exp_arg]
  have hne : Complex.arg p.2 ≠ tilt w p := fun h => hp (by rw [← h, Circle.exp_arg])
  simp only [lift, under, hq]
  rcases hne.lt_or_gt with h | h
  · rw [if_pos h, ← Circle.exp_add_two_pi, turn_exp (by linarith) (by linarith)]
    field_simp
    push_cast
    ring
  · rw [if_neg h.not_gt, turn_exp (by linarith) (by linarith)]
    push_cast
    ring

theorem exp_lift (w : ℂ) (p : Space) : Circle.exp (2 * π * lift w p) = p.2 := by
  rw [lift, mul_div_cancel₀ _ (by positivity), Circle.exp_add, exp_turn, mul_div_cancel]

theorem continuousAt_lift {w : ℂ} {p : Space} (hp : p.2 ≠ Circle.exp (tilt w p)) :
    ContinuousAt (lift w) p :=
  ((continuous_tilt w).continuousAt.add ((continuousAt_turn fun h => hp (div_eq_one.1 h)).comp
    (f := fun q : Space => q.2 / Circle.exp (tilt w q))
    (continuous_snd.div'
      (Circle.exp.continuous.comp (continuous_tilt w))).continuousAt)).div_const _

/-- The wave of `w` bounds a disc in either solid torus, the sheared hemisphere over `1`. -/
theorem exists_disc {σ : ℝ} (hσ : σ ^ 2 = 1) {H H' : Set Space}
    (hH : ∀ p : Space, p ∈ H ↔ 0 ≤ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2)
    (hH' : ∀ p : Space, p ∈ H' ↔ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) (w : ℂ) :
    ∃ F : Fin 1 → closedBall (0 : ℂ) 1 → Space, HasChernPairing.IsDiscSystem H H' (wave w) F ∧
      ∀ p : Space, p ∈ H → (p ∈ ⋃ i, range (F i) ↔ p.2 = Circle.exp (tilt w p)) := by
  obtain ⟨F, ⟨hF, -⟩, hFm⟩ := SphereCircleModel.exists_isDiscSystem hσ hH hH' 1
  have hm : ∀ p : Space, (move 1 w p).1 = p.1 := fun p => Subtype.ext (by
    ext i; fin_cases i <;> simp [move, turnSphere])
  refine ⟨fun i => move 1 w ∘ F i, ⟨fun i => ⟨(move 1 w).isEmbedding.comp (hF i).1, ?_,
    fun z => ?_, fun z u hz => ?_⟩, fun i j hij => absurd (Subsingleton.elim i j) hij⟩,
    fun p hp => ?_⟩
  · rintro _ ⟨z, rfl⟩
    show move 1 w (F i z) ∈ H
    rw [hH, hm, ← hH]
    exact (hF i).2.1 (mem_range_self z)
  · show move 1 w (F i z) ∈ H' ↔ _
    rw [hH', hm, ← hH']
    exact (hF i).2.2.1 z
  · show move 1 w (F i z) = _
    rw [(hF i).2.2.2 z u hz, move_equator, one_mul, one_mul]
  · rw [show (⋃ i, range (move 1 w ∘ F i)) = move 1 w '' ⋃ i, range (F i) by
      rw [image_iUnion]; simp only [range_comp]]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : q ∈ H := by rwa [hH, hm, ← hH] at hp
      have h1 := (hFm q hq').1 hq
      show q.2 * Circle.exp (tilt w q) = _
      rw [h1, one_mul, tilt, tilt, hm]
    · intro h
      refine ⟨(p.1, 1), (hFm (p.1, 1) ((hH _).2 ((hH p).1 hp))).2 rfl, Prod.ext (hm _) ?_⟩
      show 1 * Circle.exp (tilt w (p.1, 1)) = _
      rw [one_mul, h]

/-- The `m`-th power of the projection to the circle is dual to the `m`-th multiple of the domain
between two waves, up to a multiple of the surface. -/
theorem isDual_circlePow (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) (a m : ℤ) {φ : Space → ℤ}
    (hφ : ∀ y ∈ offWaves w₁ w₂, φ y = a + m * (under w₁ y - under w₂ y)) :
    HasChernPairing.IsDual lower upper (wave w₁) (wave w₂) φ (SphereCircleModel.circlePow m) := by
  obtain ⟨F₁, hF₁, m₁⟩ := exists_disc (σ := -1) (by norm_num) (H := lower) (H' := upper)
    (fun p => by simp [lower]) (fun p => by simp [upper]) w₁
  obtain ⟨F₂, hF₂, m₂⟩ := exists_disc (σ := 1) (by norm_num) (H := upper) (H' := lower)
    (fun p => by simp [upper]) (fun p => by simp [lower]) w₂
  have hexp : ∀ (w : ℂ) (p : Space) (b : ℤ),
      SphereCircleModel.circlePow m p = (Circle.exp (2 * π * (b + m * lift w p)) : ℂ) := by
    intro w p b
    rw [SphereCircleModel.circlePow, ← exp_lift w p, ← Circle.exp_zsmul, zsmul_eq_mul, mul_add,
      Circle.exp_add, show (2 * π * b : ℝ) = b * (2 * π) by ring, Circle.exp_int_mul_two_pi,
      one_mul]
    congr 2
    ring
  refine ⟨F₁, F₂, fun p => a + m * lift w₁ p, fun p => (0 : ℤ) + m * lift w₂ p, hF₁, hF₂,
    fun p hp => ?_, fun p hp => ?_, fun p _ => hexp w₁ p a, fun p _ => hexp w₂ p 0, fun p hp => ?_⟩
  · exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_lift fun h =>
      hp.2 ((m₁ p hp.1).2 h)))).continuousWithinAt
  · exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_lift fun h =>
      hp.2 ((m₂ p hp.1).2 h)))).continuousWithinAt
  · show a + m * lift w₁ p - ((0 : ℤ) + m * lift w₂ p) = _
    rw [hφ p hp, lift_eq h₁ fun h => hp.2 (Or.inl ((mem_wave hp.1).2 h)),
      lift_eq h₂ fun h => hp.2 (Or.inr ((mem_wave hp.1).2 h))]
    push_cast
    ring

/-- The pairings of that domain with the class of the frame and with that of the radial field. -/
theorem hasChernPairing (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) (a m : ℤ) {φ : Space → ℤ}
    (hφ : ∀ y ∈ offWaves w₁ w₂, φ y = a + m * (under w₁ y - under w₂ y)) :
    HasChernPairing SphereCircleModel.orientation lower upper (wave w₁) (wave w₂) φ
        SphereCircleModel.frameClass 0 ∧
      HasChernPairing SphereCircleModel.orientation lower upper (wave w₁) (wave w₂) φ
        SphereCircleModel.radialClass (2 * m) := by
  borelize Space
  refine ⟨⟨SphereCircleModel.frame, SphereCircleModel.isLocalFrameOn_frame,
    SphereCircleModel.frame 0, _, _, fun _ => rfl, rfl, SphereCircleModel.contMDiff_frame 0,
    SphereCircleModel.contMDiff_circlePow m, fun p => Circle.norm_coe _,
    isDual_circlePow h₁ h₂ a m hφ, ?_⟩, SphereCircleModel.frame,
    SphereCircleModel.isLocalFrameOn_frame, SphereCircleModel.radialField, _, _, fun _ => rfl, rfl,
    SphereCircleModel.contMDiff_radialField, SphereCircleModel.contMDiff_circlePow m,
    fun p => Circle.norm_coe _, isDual_circlePow h₁ h₂ a m hφ, ?_⟩
  · unfold SeibergWitten.IsTuraevClass.degree
    rw [SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const
      SphereCircleModel.orientation SphereCircleModel.isLocalFrameOn_frame _
      (SphereCircleModel.frame 0) (Pi.single 0 1) fun y => congrFun
        (SeibergWitten.direction_frame_eq SphereCircleModel.isLocalFrameOn_frame 0) y]
    simp
  · rw [SpinAdmissible.degree_circlePow_radialField]
    push_cast
    ring

/-- For two waves at distance one these are the only values. -/
theorem eq_of_hasChernPairing (h : ‖w₂ - w₁‖ = 1) (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) {a m k : ℤ}
    {φ : Space → ℤ} (hφ : ∀ y ∈ offWaves w₁ w₂, φ y = a + m * (under w₁ y - under w₂ y))
    {z : Space} (hz : z ∈ offWaves w₁ w₂) :
    (HasChernPairing SphereCircleModel.orientation lower upper (wave w₁) (wave w₂) φ
        SphereCircleModel.frameClass k → k = 0) ∧
      (HasChernPairing SphereCircleModel.orientation lower upper (wave w₁) (wave w₂) φ
        SphereCircleModel.radialClass k → k = 2 * m) :=
  ⟨fun hk => SpinAdmissible.hasChernPairing_unique (isPointedHeegaardDiagram h hz) hk
      (hasChernPairing h₁ h₂ a m hφ).1,
    fun hk => SpinAdmissible.hasChernPairing_unique (isPointedHeegaardDiagram h hz) hk
      (hasChernPairing h₁ h₂ a m hφ).2⟩

end SphereCircleWaves

end FloerAnalysis
