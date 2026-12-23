/-
The mollified rounding of a polygonal link is ambient isotopic to the polygons.
-/
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.CornerFamily
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Topology.HomeomorphFamily
import Canon.Lemmas.Topology.ShearHomeomorph

/-!
# Rounding the corners of a polygonal link by mollification and by an ambient isotopy

Near a vertex the path around a polygon is `x ↦ V + x • A + |x| • B`, and its mollification is
`x ↦ V + x • A + f x • B` with `f` the mollification of the absolute value.  A shear along `B`
with small support moves the one corner onto the other, so the mollified link is ambient isotopic
to the polygons, and the smooth link that the diagram of a polygonal link presents has, up to
ambient isotopy, the polygons as its image.

## Main results

* `Knot.exists_corner_straighten`: the isotopy at one corner.
* `Diagram.exists_isNear_ambientIsotopic_polygonCarrier`: near links with the image of the
  polygons up to ambient isotopy.
* `Diagram.PD.IsDiagramOfPolygons.exists_isDiagramOf_ambientIsotopic`: the link diagram of a
  polygonal link is a diagram of a smooth link with image ambient isotopic to the polygons.
-/

open Set MeasureTheory

open scoped Manifold ContDiff

namespace Knot

section Corner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let `x ↦ V + x • A + |x| • B` be a corner without double points and `f` a continuous function
that is `|x|` for `r ≤ |x|` and between `|x|` and `r` elsewhere.  A family of homeomorphisms with
support in the ball of radius `4 L r` about `V`, where `‖A‖ + ‖B‖ ≤ L`, maps the part
`|x| ≤ r` of the corner onto that of `x ↦ V + x • A + f x • B` and fixes the other points of the
corner. -/
theorem exists_corner_straighten (V A B : E) {L h r : ℝ} (hr : 0 < r) (hrh : r ≤ h)
    (hL0 : 0 < L) (hL : ‖A‖ + ‖B‖ ≤ L)
    (hinj : ∀ x y : ℝ, |x| ≤ h → |y| ≤ h → x • A + |x| • B = y • A + |y| • B → x = y)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x, r ≤ |x| → f x = |x|) (hlo : ∀ x, |x| ≤ f x)
    (hup : ∀ x, |x| ≤ r → f x ≤ r) :
    ∃ Φ : unitInterval → E ≃ₜ E,
      Continuous (fun q : unitInterval × E => Φ q.1 q.2) ∧ Φ 0 = Homeomorph.refl E ∧
      (∀ t p, 4 * L * r ≤ ‖p - V‖ → Φ t p = p) ∧ (∀ t p, ‖Φ t p - p‖ ≤ L * r) ∧
      (∀ t x, r ≤ |x| → Φ t (V + x • A + |x| • B) = V + x • A + |x| • B) ∧
      (fun x : ℝ => Φ 1 (V + x • A + |x| • B)) '' Icc (-r) r =
        (fun x : ℝ => V + x • A + f x • B) '' Icc (-r) r := by
  obtain ⟨A', hA'⟩ : ∃ A' : E, A' = A - (inner ℝ A B / ‖B‖ ^ 2) • B := ⟨_, rfl⟩
  by_cases hA0 : A' = 0
  · -- the corner is straight: the two arcs are the same segment
    have hA : A = (inner ℝ A B / ‖B‖ ^ 2) • B := by rwa [hA', sub_eq_zero] at hA0
    generalize inner ℝ A B / ‖B‖ ^ 2 = μ at hA
    have hB : B ≠ 0 := by
      intro hB
      have h1 := hinj 0 r (by rw [abs_zero]; linarith) (by rwa [abs_of_pos hr])
        (by rw [hA, hB]; simp)
      linarith
    have hμ : 1 < |μ| := by
      by_contra hcon
      obtain ⟨hμ1, hμ2⟩ := abs_le.1 (not_lt.1 hcon)
      rcases eq_or_lt_of_le hμ2 with rfl | hμ2
      · have h1 := hinj (-r) 0 (by rwa [abs_neg, abs_of_pos hr])
          (by rw [abs_zero]; linarith)
          (by rw [hA, abs_neg, abs_of_pos hr]; simp)
        linarith
      · -- opposite points of the two half lines
        have hy : 0 ≤ r * (1 + μ) / 2 := by
          exact div_nonneg (mul_nonneg hr.le (by linarith)) two_pos.le
        have h1 := hinj (r * (1 - μ) / 2) (-(r * (1 + μ) / 2))
          (by rw [abs_of_nonneg (by nlinarith)]; nlinarith)
          (by rw [abs_neg, abs_of_nonneg hy]; nlinarith)
          (by
            rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ r * (1 - μ) / 2 by nlinarith),
              abs_of_nonneg hy, hA]
            match_scalars
            ring)
        nlinarith
    refine ⟨fun _ => Homeomorph.refl E, continuous_snd, rfl, fun _ _ _ => rfl,
      fun _ p => by simp [mul_nonneg hL0.le hr.le], fun _ _ _ => rfl, ?_⟩
    have key : ∀ g : ℝ → ℝ, Continuous g → g r = r → g (-r) = r →
        (∀ x, |x| ≤ r → |x| ≤ g x ∧ g x ≤ r) →
        (fun x : ℝ => μ * x + g x) '' Icc (-r) r = uIcc (μ * -r + r) (μ * r + r) := by
      intro g hg h1 h2 hb
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨h3, h4⟩ := hb x (abs_le.2 ⟨hx.1, hx.2⟩)
        rcases lt_abs.1 hμ with h | h
        · rw [uIcc_of_le (by nlinarith)]
          constructor
          · rcases le_total 0 x with h0 | h0
            · rw [abs_of_nonneg h0] at h3
              nlinarith
            · rw [abs_of_nonpos h0] at h3
              nlinarith [mul_nonneg (sub_nonneg.2 h.le) (show 0 ≤ x + r by linarith [hx.1])]
          · nlinarith [mul_nonneg (show (0 : ℝ) ≤ μ by linarith) (sub_nonneg.2 hx.2)]
        · rw [uIcc_of_ge (by nlinarith)]
          constructor
          · rcases le_total 0 x with h0 | h0
            · rw [abs_of_nonneg h0] at h3
              nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(μ + 1) by linarith) (sub_nonneg.2 hx.2)]
            · rw [abs_of_nonpos h0] at h3
              nlinarith
          · nlinarith [mul_nonneg (show (0 : ℝ) ≤ -μ by linarith)
              (show 0 ≤ x + r by linarith [hx.1])]
      · have := intermediate_value_uIcc (a := -r) (b := r)
          (f := fun x : ℝ => μ * x + g x) (by fun_prop)
        rwa [h1, h2, uIcc_of_le (show -r ≤ r by linarith)] at this
    have e : ∀ g : ℝ → ℝ, (fun x : ℝ => V + x • A + g x • B) =
        (fun u : ℝ => V + u • B) ∘ fun x => μ * x + g x := fun g => funext fun x => by
      simp only [Function.comp, hA]
      module
    simp only [Homeomorph.refl_apply, id]
    rw [e fun x => |x|, e f, image_comp, image_comp,
      key (fun x => |x|) continuous_abs (abs_of_pos hr) (by rw [abs_neg, abs_of_pos hr])
        (fun x hx => ⟨le_rfl, hx⟩),
      key f hf (by rw [hf0 r (le_abs_self r), abs_of_pos hr])
        (by rw [hf0 (-r) (by rw [abs_neg]; exact le_abs_self r), abs_neg, abs_of_pos hr])
        (fun x hx => ⟨hlo x, hup x hx⟩)]
  -- the coordinate along `A` that does not see `B`
  have hBA : inner ℝ B A' = 0 := by
    rcases eq_or_ne B 0 with hB | hB
    · rw [hB, inner_zero_left]
    rw [hA', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hB)), real_inner_comm A B, sub_self]
  have hAA : inner ℝ A A' = ‖A'‖ ^ 2 := by
    have e : A = A' + (inner ℝ A B / ‖B‖ ^ 2) • B := by rw [hA']; abel
    conv_lhs => rw [e]
    rw [inner_add_left, real_inner_smul_left, hBA, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hA2 : inner ℝ A A' ≠ 0 := by
    rw [hAA]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hA0)
  set ξ : E → ℝ := fun p => inner ℝ (p - V) A' / inner ℝ A A' with hξ
  set cut : ℝ → ℝ := fun u => max 0 (min 1 (2 - u)) with hcut
  set κ : ℝ → ℝ := fun x => |x| - f x with hκ
  set a : E → ℝ := fun p => κ (ξ p) * cut (‖p - V‖ / (2 * L * r)) with ha
  have hLr : 0 < 2 * L * r := by positivity
  have hac : Continuous a := by
    simp only [ha, hκ, hcut, hξ]
    fun_prop
  have hκr : ∀ x, |κ x| ≤ r := fun x => by
    simp only [hκ]
    rcases le_total |x| r with h1 | h1
    · rw [abs_le]
      constructor <;> linarith [hlo x, hup x h1, abs_nonneg x]
    · rw [hf0 x h1, sub_self, abs_zero]
      exact hr.le
  have hcut0 : ∀ u, |cut u| ≤ 1 := fun u => by
    simp only [hcut]
    rw [abs_le]
    exact ⟨le_trans (by norm_num) (le_max_left _ _), max_le zero_le_one (min_le_left _ _)⟩
  have har : ∀ p, |a p| ≤ r := fun p => by
    simp only [ha, abs_mul]
    exact (mul_le_mul (hκr _) (hcut0 _) (abs_nonneg _) hr.le).trans (mul_one r).le
  have hasupp : ∀ p, 4 * L * r ≤ ‖p - V‖ → a p = 0 := fun p hp => by
    have h1 : 2 ≤ ‖p - V‖ / (2 * L * r) := by
      rw [le_div_iff₀ hLr]
      linarith
    simp only [ha, hcut]
    rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
  have hBL : ‖B‖ ≤ L := by linarith [norm_nonneg A]
  have halip : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (p : E) (τ : ℝ),
      |s * a (p + τ • B) - s * a p| ≤ |τ| / 2 := by
    intro s hs0 hs1 p τ
    have hξB : ξ (p + τ • B) = ξ p := by
      simp only [hξ]
      rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, hBA, mul_zero, add_zero]
    have h1 : |cut (‖p + τ • B - V‖ / (2 * L * r)) - cut (‖p - V‖ / (2 * L * r))| ≤
        |τ| * ‖B‖ / (2 * L * r) := by
      simp only [hcut]
      refine (abs_max_min_sub_le _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hLr]
      refine div_le_div_of_nonneg_right ?_ hLr.le
      have h3 := abs_norm_sub_norm_le (p + τ • B - V) (p - V)
      rwa [show p + τ • B - V - (p - V) = τ • B by abel, norm_smul, Real.norm_eq_abs] at h3
    have h2 : r * (|τ| * ‖B‖ / (2 * L * r)) ≤ |τ| / 2 := by
      rw [show r * (|τ| * ‖B‖ / (2 * L * r)) = |τ| * ‖B‖ / (2 * L) by field_simp,
        div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg τ, mul_le_mul_of_nonneg_left hBL (abs_nonneg τ)]
    have h3 := (mul_le_mul (hκr (ξ p)) h1 (abs_nonneg _) hr.le).trans h2
    simp only [ha, hξB]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hs0]
    exact (mul_le_mul hs1 h3 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans
      (one_mul _).le
  have hex : ∀ t : unitInterval, ∃ Φ : E ≃ₜ E, ∀ p, Φ p = p - ((t : ℝ) * a p) • B := fun t =>
    Homeomorph.exists_sub_smul (a := fun p => (t : ℝ) * a p) B (continuous_const.mul hac) V
      (4 * L * r) (fun p hp => by rw [hasupp p hp, mul_zero]) (halip t t.2.1 t.2.2)
  choose Φ hΦ using hex
  have hξx : ∀ x : ℝ, ξ (V + x • A + |x| • B) = x := fun x => by
    simp only [hξ]
    rw [show V + x • A + |x| • B - V = x • A + |x| • B by abel, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hBA, mul_zero, add_zero,
      mul_div_assoc, div_self hA2, mul_one]
  refine ⟨Φ, ?_, Homeomorph.ext fun p => by simp [hΦ], fun t p hp => by simp [hΦ, hasupp p hp],
    fun t p => ?_, fun t x hx => ?_, image_congr fun x hx => ?_⟩
  · simp only [hΦ]
    fun_prop
  · rw [hΦ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg t.2.1, mul_comm L r]
    exact mul_le_mul ((mul_le_mul t.2.2 (har p) (abs_nonneg _) zero_le_one).trans (one_mul r).le)
      hBL (norm_nonneg B) hr.le
  · simp [hΦ, ha, hκ, hξx, hf0 x hx]
  · have hx' : |x| ≤ r := abs_le.2 ⟨hx.1, hx.2⟩
    have h1 : ‖V + x • A + |x| • B - V‖ / (2 * L * r) ≤ 1 := by
      rw [div_le_one hLr, show V + x • A + |x| • B - V = x • A + |x| • B by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, ← mul_add]
      nlinarith [mul_le_mul hx' hL (add_nonneg (norm_nonneg A) (norm_nonneg B)) hr.le,
        mul_pos hL0 hr]
    rw [hΦ, Set.Icc.coe_one, one_mul]
    simp only [ha, hκ, hξx, hcut]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    module

end Corner

/-- The mollification of a path that is a corner on the support of the bump about `a + x` is the
corner with the absolute value mollified. -/
theorem mollify_eq_of_corner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (φ : ContDiffBump (0 : ℝ)) {q : ℝ → F} {a x h : ℝ}
    {V A B : F} (hcorner : ∀ y, |y| ≤ h → q (a + y) = V + y • A + |y| • B)
    (hx : |x| + φ.rOut ≤ h) :
    mollify φ q (a + x) = V + x • A + mollify φ (fun y => |y|) x • B := by
  have hI : Integrable (fun t : ℝ => t * φ.normed volume t) :=
    (continuous_id.mul φ.continuous_normed).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_left)
  have hJ := integrable_mollify φ (continuous_abs (G := ℝ)) x
  have e : ∀ t, φ.normed volume t • q (a + x - t) =
      φ.normed volume t • (V + x • A) - (t * φ.normed volume t) • A +
        (φ.normed volume t • |x - t|) • B := by
    intro t
    by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [add_sub_assoc, hcorner (x - t) (by linarith [abs_sub x t]), smul_eq_mul]
      module
    · have h0 : φ.normed volume t = 0 := by
        by_contra h0
        exact ht (φ.support_normed_eq (μ := volume) ▸ h0)
      simp [h0]
  rw [mollify_apply, mollify_apply, integral_congr_ae (Filter.Eventually.of_forall e)]
  erw [integral_add ((φ.integrable_normed.smul_const _).sub (hI.smul_const A)) (hJ.smul_const B)]
  simp only [Pi.sub_apply]
  rw [
    integral_sub (φ.integrable_normed.smul_const _) (hI.smul_const A), integral_smul_const,
    integral_smul_const, integral_smul_const, φ.integral_normed, integral_mul_normed_eq_zero]
  simp

/-- The mollified absolute value: it is `|x|` off the support of the bump, and lies between `|x|`
and `|x| + rOut` everywhere. -/
theorem mollify_abs_spec (φ : ContDiffBump (0 : ℝ)) (x : ℝ) :
    (φ.rOut ≤ |x| → mollify φ (fun y : ℝ => |y|) x = |x|) ∧
      |x| ≤ mollify φ (fun y : ℝ => |y|) x ∧
        mollify φ (fun y : ℝ => |y|) x ≤ |x| + φ.rOut := by
  have hc : Continuous fun y : ℝ => |y| := continuous_abs
  refine ⟨fun hx => ?_, ?_, ?_⟩
  · rcases le_abs.1 hx with h | h
    · refine mollify_eq_of_affine (u := (1 : ℝ)) φ fun y hy => ?_
      have := abs_le.1 hy
      rw [abs_of_nonneg (show 0 ≤ y by linarith),
        abs_of_nonneg (show 0 ≤ x by linarith [φ.rOut_pos]), smul_eq_mul]
      ring
    · refine mollify_eq_of_affine (u := (-1 : ℝ)) φ fun y hy => ?_
      have := abs_le.1 hy
      rw [abs_of_nonpos (show y ≤ 0 by linarith),
        abs_of_nonpos (show x ≤ 0 by linarith [φ.rOut_pos]), smul_eq_mul]
      ring
  · have hI : Integrable (fun t : ℝ => t * φ.normed volume t) :=
      (continuous_id.mul φ.continuous_normed).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.mul_left)
    have h1 : ∫ t, φ.normed volume t * (x - t) = x := by
      rw [show (fun t => φ.normed volume t * (x - t)) =
          fun t => x * φ.normed volume t - t * φ.normed volume t from funext fun t => by ring,
        integral_sub (φ.integrable_normed.const_mul x) hI, integral_const_mul,
        φ.integral_normed, integral_mul_normed_eq_zero, mul_one, sub_zero]
    rw [mollify_apply]
    conv_lhs => rw [← h1]
    refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
    exact Filter.Eventually.of_forall fun t => by
      simp only [abs_mul, abs_of_nonneg (φ.nonneg_normed t), smul_eq_mul]
  · have := norm_mollify_sub_le φ hc (x := x) (ε := φ.rOut) fun y hy =>
      (Real.norm_eq_abs _).trans_le ((abs_abs_sub_abs_le_abs_sub y x).trans hy.le)
    rw [Real.norm_eq_abs] at this
    linarith [(abs_le.1 this).2]

end Knot

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- Near a vertex the path around a polygon is a corner. -/
theorem polygonLoop_corner {n : ℕ} (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (z : ℤ) :
    ∃ V A B : EuclideanSpace ℝ (Fin 3), ∀ x : ℝ, |x| ≤ 2 * Real.pi / (n + 1) →
      polygonLoop w (polygonAngle n z + x) = V + x • A + |x| • B := by
  have hh : (0 : ℝ) < 2 * Real.pi / (n + 1) := by positivity
  generalize hh' : 2 * Real.pi / ((n : ℝ) + 1) = h at hh
  refine ⟨polygonRun w z, (2 * h)⁻¹ • (polygonRun w (z + 1) - polygonRun w (z - 1)),
    (2 * h)⁻¹ • (polygonRun w (z + 1) + polygonRun w (z - 1) - 2 • polygonRun w z),
    fun x hx => ?_⟩
  have e : polygonAngle n z + x = polygonAngle n (z + x / h) := by
    have h1 := polygonAngle_sub n (z + x / h) z
    rw [hh', show (z : ℝ) + x / h - z = x / h by ring, mul_div_cancel₀ _ hh.ne'] at h1
    linarith
  rw [e, polygonLoop_polygonAngle]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢
    have hfree : ∀ u : ℤ, ¬ ((z : ℝ) < u ∧ (u : ℝ) < z + 1) := by
      rintro u ⟨h1, h2⟩
      have h3 : u < z + 1 := by exact_mod_cast h2
      have h4 : z < u := by exact_mod_cast h1
      omega
    rw [polygonRun_affine w (a := (z : ℝ)) (b := z + 1) (by linarith) hfree
      ⟨by linarith [div_nonneg h0 hh.le], by linarith [(div_le_one hh).2 hx]⟩]
    match_scalars <;> field_simp <;> ring
  · rw [abs_of_nonpos h0] at hx ⊢
    have hfree : ∀ u : ℤ, ¬ ((z : ℝ) - 1 < u ∧ (u : ℝ) < z) := by
      rintro u ⟨h1, h2⟩
      have h3 : u < z := by exact_mod_cast h2
      have h4 : z - 1 < u := by exact_mod_cast h1
      omega
    rw [polygonRun_affine w (a := (z : ℝ) - 1) (b := (z : ℝ)) (by linarith) hfree
      ⟨by linarith [show -1 ≤ x / h by rw [le_div_iff₀ hh]; linarith],
        by linarith [div_nonpos_of_nonpos_of_nonneg h0 hh.le]⟩]
    match_scalars <;> field_simp <;> ring

/-- Off the windows about the vertices a mollified polygon runs along the polygon. -/
theorem mollify_polygonLoop_eq_of_far {n : ℕ} (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (φ : ContDiffBump (0 : ℝ)) {θ : ℝ}
    (h : ∀ z : ℤ, φ.rOut ≤ |θ - polygonAngle n z|) :
    Knot.mollify φ (polygonLoop w) θ = polygonLoop w θ := by
  have ht := polygonAngle_mul_div n θ
  generalize θ * ((n : ℝ) + 1) / (2 * Real.pi) = t at ht
  subst ht
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < 2 * Real.pi / (n + 1) := by positivity
  have hfl := Int.floor_add_fract t
  refine mollify_polygonLoop_eq φ w le_rfl ⟨?_, ?_⟩
  · have h1 := h ⌊t⌋
    rw [polygonAngle_sub, show t - (⌊t⌋ : ℝ) = Int.fract t by linarith, abs_mul, abs_of_pos hc,
      abs_of_nonneg (Int.fract_nonneg t)] at h1
    rw [div_le_iff₀ Real.two_pi_pos]
    calc φ.rOut * ((n : ℝ) + 1) ≤ 2 * Real.pi / (n + 1) * Int.fract t * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 hn.le
      _ = Int.fract t * (2 * Real.pi) := by field_simp
  · have h1 := h (⌊t⌋ + 1)
    push_cast at h1
    rw [polygonAngle_sub, show t - ((⌊t⌋ : ℝ) + 1) = -(1 - Int.fract t) by linarith, abs_mul,
      abs_of_pos hc, abs_neg, abs_of_nonneg (sub_nonneg.2 (Int.fract_lt_one t).le)] at h1
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ Real.two_pi_pos]
    calc φ.rOut * ((n : ℝ) + 1)
        ≤ 2 * Real.pi / (n + 1) * (1 - Int.fract t) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 hn.le
      _ = (1 - Int.fract t) * (2 * Real.pi) := by field_simp

/-- The angle of a whole time is the angle of a vertex up to whole periods. -/
theorem exists_polygonAngle_fin (n : ℕ) (z : ℤ) :
    ∃ (i : Fin (n + 1)) (w : ℤ),
      polygonAngle n z = polygonAngle n (i : ℕ) + w * (2 * Real.pi) := by
  have h1 := Int.emod_nonneg z (show ((n : ℤ) + 1) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos z (show (0 : ℤ) < (n : ℤ) + 1 by omega)
  refine ⟨⟨(z % ((n : ℤ) + 1)).toNat, by omega⟩, z / ((n : ℤ) + 1), ?_⟩
  rw [← polygonAngle_add_int_mul]
  congr 1
  have h3 : ((((z % ((n : ℤ) + 1)).toNat : ℤ) : ℝ)) = ((z % ((n : ℤ) + 1) : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg h1]
  have h4 := congrArg (fun u : ℤ => (u : ℝ)) (Int.emod_add_mul_ediv z ((n : ℤ) + 1))
  push_cast at h3 h4 ⊢
  linarith

/-- Two vertices of one polygon are an edge apart, at all periods. -/
theorem le_abs_polygonAngle_sub {n : ℕ} {i i' : Fin (n + 1)} (hne : i ≠ i') (w : ℤ) :
    2 * Real.pi / (n + 1) ≤
      |polygonAngle n (i : ℕ) - polygonAngle n (i' : ℕ) - w * (2 * Real.pi)| := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sub_sub, ← polygonAngle_add_int_mul, polygonAngle_sub, abs_mul,
    abs_of_pos (div_pos Real.two_pi_pos hn)]
  refine le_mul_of_one_le_right (div_pos Real.two_pi_pos hn).le ?_
  have h : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((i' : ℕ) + w * ((n : ℤ) + 1))| := by
    refine Int.one_le_abs fun h0 => hne (Fin.ext ?_)
    have hi := i.isLt
    have hi' := i'.isLt
    rcases lt_trichotomy w 0 with hw | hw | hw
    · nlinarith
    · subst hw
      omega
    · nlinarith
  exact_mod_cast h

/-- Near the polygons of a polygonal link, at every scale, there is a smooth link whose image is
ambient isotopic to the union of the polygons. -/
theorem exists_isNear_ambientIsotopic_polygonCarrier
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
      Knot.IsNear (fun j => polygonLoop (v j)) ρ ε L ∧
        Knot.AmbientIsotopic (polygonCarrier v) L.carrier := by
  classical
  set p : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) := fun j => polygonLoop (v j) with hp
  have hc : ∀ j, Continuous (p j) := fun j => continuous_polygonLoop (v j)
  have hper : ∀ j, Function.Periodic (p j) (2 * Real.pi) := fun j => polygonLoop_periodic (v j)
  have hinj : ∀ i j s t, p i s = p j t → i = j ∧ ∃ z : ℤ, s - t = z * (2 * Real.pi) :=
    polygonLoop_injective hv
  -- the spacing `h j` of the vertices and a lower bound `h₀`
  set h : Fin k → ℝ := fun j => 2 * Real.pi / ((m j : ℝ) + 1) with hh
  have hhpos : ∀ j, 0 < h j := fun j => by simp only [hh]; positivity
  have hh2π : ∀ j, h j ≤ 2 * Real.pi := fun j =>
    div_le_self Real.two_pi_pos.le (by linarith [(m j).cast_nonneg (α := ℝ)])
  obtain ⟨h₀, hh₀, hh₀le⟩ := Knot.exists_pos_forall_le_of_finite h hhpos
  -- the vertices and their corners
  let ι := Σ j : Fin k, Fin (m j + 1)
  set a : ι → ℝ := fun c => polygonAngle (m c.1) (c.2 : ℕ) with ha
  have hVAB : ∀ c : ι, ∃ V A B : EuclideanSpace ℝ (Fin 3), ∀ x : ℝ, |x| ≤ h c.1 →
      p c.1 (a c + x) = V + x • A + |x| • B := fun c => by
    have := polygonLoop_corner (v c.1) ((c.2 : ℕ) : ℤ)
    push_cast at this
    exact this
  choose V A B hcorner using hVAB
  have hV : ∀ c, p c.1 (a c) = V c := fun c => by
    simpa using hcorner c 0 (by rw [abs_zero]; exact (hhpos _).le)
  obtain ⟨Lip, hLip0, hLip⟩ : ∃ Lip : ℝ, 0 < Lip ∧ ∀ c : ι, ‖A c‖ + ‖B c‖ ≤ Lip :=
    ⟨1 + ∑ c, (‖A c‖ + ‖B c‖), by positivity, fun c => le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun c _ => add_nonneg (norm_nonneg (A c)) (norm_nonneg (B c)))
        (Finset.mem_univ c))⟩
  -- separation and advance of the polygons
  obtain ⟨δ', hδ', hloc⟩ := exists_locDir_polygonLoop hv
  obtain ⟨c₁, hc₁, hfar⟩ := Knot.exists_farSep (K := Unit) (fun _ => p)
    (fun i => (hc i).comp continuous_snd) (fun _ => hper) (fun _ => hinj) (half_pos hδ')
  obtain ⟨c₂, hc₂, hfar₂⟩ := Knot.exists_farSep (K := Unit) (fun _ => p)
    (fun i => (hc i).comp continuous_snd) (fun _ => hper) (fun _ => hinj)
    (show (0 : ℝ) < h₀ / 2 by linarith)
  have hρ₁ : 0 < min ρ (δ' / 4) := lt_min hρ (by linarith)
  have hε₁ : 0 < min ε (c₁ / 3) := lt_min hε (by linarith)
  obtain ⟨η, hη, Hη⟩ := Knot.exists_forall_norm_mollify_sub_le hc hper hε₁
  -- the size of the rounding
  obtain ⟨R, hR, hRρ, hRη, hRh, hRc, hRh'⟩ : ∃ R : ℝ, 0 < R ∧ R < min ρ (δ' / 4) ∧ R ≤ η ∧
      8 * R ≤ h₀ ∧ 10 * Lip * R ≤ c₂ ∧ 8 * R ≤ Real.pi := by
    refine ⟨min (min (min ρ (δ' / 4) / 2) η) (min (min (h₀ / 8) (Real.pi / 8)) (c₂ / (10 * Lip))),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := Real.pi_pos
      exact lt_min (lt_min (half_pos hρ₁) hη)
        (lt_min (lt_min (by linarith) (by linarith)) (by positivity))
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₁)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · linarith [(min_le_right (min (min ρ (δ' / 4) / 2) η) _).trans
        ((min_le_left _ (c₂ / (10 * Lip))).trans (min_le_left (h₀ / 8) (Real.pi / 8)))]
    · have := (min_le_right (min (min ρ (δ' / 4) / 2) η) _).trans
        (min_le_right (min (h₀ / 8) (Real.pi / 8)) (c₂ / (10 * Lip)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    · linarith [(min_le_right (min (min ρ (δ' / 4) / 2) η) _).trans
        ((min_le_left _ (c₂ / (10 * Lip))).trans (min_le_right (h₀ / 8) (Real.pi / 8)))]
  let φ : ContDiffBump (0 : ℝ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hn : Knot.IsNear p (min ρ (δ' / 4)) (min ε (c₁ / 3)) fun i => Knot.mollify φ (p i) :=
    Knot.isNear_mollify φ hc hRρ (Hη φ hRη)
  obtain ⟨M, hM⟩ := Knot.Link.exists_of_isNear (half_pos hδ')
    (show δ' / 2 + 2 * min ρ (δ' / 4) ≤ δ' by linarith [min_le_right ρ (δ' / 4)]) (hfar ()) hloc
    (show min ε (c₁ / 3) < c₁ / 2 by linarith [min_le_right ε (c₁ / 3)])
    (fun i => Knot.contDiff_mollify φ (hc i)) (fun i => Knot.periodic_mollify φ (hper i)) hn
  refine ⟨M, ?_, ?_⟩
  · rw [show (M : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) = fun i => Knot.mollify φ (p i) from
      funext fun i => funext (hM i)]
    exact hn.mono (min_le_left _ _) (min_le_left _ _)
  -- the rounded absolute value and the isotopies at the vertices
  set f : ℝ → ℝ := Knot.mollify φ (fun y => |y|) with hf
  set r : ℝ := 2 * R with hr
  have hf0 : ∀ x, r ≤ |x| → f x = |x| := fun x hx =>
    (Knot.mollify_abs_spec φ x).1 (show R ≤ |x| by linarith)
  have hup : ∀ x, |x| ≤ r → f x ≤ r := fun x hx => by
    have hu : f x ≤ |x| + R := (Knot.mollify_abs_spec φ x).2.2
    rcases le_total R |x| with h1 | h1
    · rw [show f x = |x| from (Knot.mollify_abs_spec φ x).1 h1]
      exact hx
    · linarith
  have hround : ∀ (c : ι) x, |x| ≤ r → M c.1 (a c + x) = V c + x • A c + f x • B c := by
    intro c x hx
    rw [hM]
    exact Knot.mollify_eq_of_corner φ (hcorner c)
      (show |x| + R ≤ h c.1 by linarith [hh₀le c.1])
  have hex : ∀ c : ι, ∃ Φ : unitInterval → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin 3) => Φ q.1 q.2) ∧
      Φ 0 = Homeomorph.refl _ ∧
      (∀ t q, 4 * Lip * r ≤ ‖q - V c‖ → Φ t q = q) ∧ (∀ t q, ‖Φ t q - q‖ ≤ Lip * r) ∧
      (∀ t x, r ≤ |x| → Φ t (V c + x • A c + |x| • B c) = V c + x • A c + |x| • B c) ∧
      (fun x : ℝ => Φ 1 (V c + x • A c + |x| • B c)) '' Icc (-r) r =
        (fun x : ℝ => V c + x • A c + f x • B c) '' Icc (-r) r := by
    intro c
    refine Knot.exists_corner_straighten (V c) (A c) (B c) (h := r) (by linarith) le_rfl hLip0
      (hLip c) (fun x y hx hy hxy => ?_) f (Knot.contDiff_mollify φ continuous_abs).continuous hf0
      (fun x => (Knot.mollify_abs_spec φ x).2.1) hup
    have h1 : p c.1 (a c + x) = p c.1 (a c + y) := by
      rw [hcorner c x (by linarith [hh₀le c.1]), hcorner c y (by linarith [hh₀le c.1]), add_assoc,
        hxy, ← add_assoc]
    obtain ⟨-, z, hz⟩ := hinj _ _ _ _ h1
    have h2 : |((z : ℤ) : ℝ)| < 1 := by
      have h4 : |((z : ℤ) : ℝ) * (2 * Real.pi)| ≤ 2 * r := by
        rw [← hz, show a c + x - (a c + y) = x - y by ring]
        linarith [abs_sub x y]
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h4
      by_contra h5
      nlinarith [Real.pi_pos, not_lt.1 h5]
    have h3 : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    subst h3
    push_cast at hz
    linarith
  choose Φ hΦc hΦ0 hΦsupp hΦmove hΦfix hΦim using hex
  -- away from its own window the isotopy at a vertex fixes the polygons
  have hlong : 5 * Lip * r ≤ c₂ := by linarith
  have hkeep : ∀ (c : ι) (j : Fin k) (θ : ℝ),
      (j = c.1 → ∀ w : ℤ, r ≤ |θ - a c - w * (2 * Real.pi)|) → ∀ t, Φ c t (p j θ) = p j θ := by
    intro c j θ hθ t
    by_cases hnear : j = c.1 ∧ ∃ w : ℤ, |θ - a c - w * (2 * Real.pi)| < h₀ / 2
    · obtain ⟨rfl, w, hw⟩ := hnear
      have e : p c.1 θ = p c.1 (a c + (θ - a c - w * (2 * Real.pi))) := by
        rw [show θ = a c + (θ - a c - w * (2 * Real.pi)) + w * (2 * Real.pi) by ring,
          (hper c.1).int_mul w]
        congr 1
        ring
      rw [e, hcorner c _ (by linarith [hh₀le c.1]), hΦfix c t _ (hθ rfl w)]
    · refine hΦsupp c t _ ?_
      have := hfar₂ () j c.1 θ (a c) (by
        by_cases hj : j = c.1
        · exact Or.inr fun w => not_lt.1 fun hw => hnear ⟨hj, w, hw⟩
        · exact Or.inl hj)
      rw [hV c] at this
      linarith [mul_pos hLip0 (show (0 : ℝ) < r by linarith)]
  -- the other isotopies do not move a window and its rounding
  have hother : ∀ (c d : ι), d ≠ c → ∀ x : ℝ, |x| ≤ r → ∀ t,
      Φ d t (p c.1 (a c + x)) = p c.1 (a c + x) ∧
      Φ d t (Φ c 1 (p c.1 (a c + x))) = Φ c 1 (p c.1 (a c + x)) := by
    intro c d hdc x hx t
    have hsep : c.1 = d.1 → ∀ w : ℤ, h c.1 - r ≤ |a c + x - a d - w * (2 * Real.pi)| := by
      obtain ⟨j, i⟩ := c
      obtain ⟨j', i'⟩ := d
      rintro (rfl : j = j') w
      have hne : i ≠ i' := fun e => hdc (by rw [e])
      have h1 := le_abs_polygonAngle_sub hne w
      simp only [ha, hh] at h1 ⊢
      have h2 := abs_sub_abs_le_abs_sub
        (polygonAngle (m j) (i : ℕ) - polygonAngle (m j) (i' : ℕ) - w * (2 * Real.pi)) (-x)
      rw [abs_neg] at h2
      rw [show polygonAngle (m j) (i : ℕ) + x - polygonAngle (m j) (i' : ℕ) - w * (2 * Real.pi) =
        polygonAngle (m j) (i : ℕ) - polygonAngle (m j) (i' : ℕ) - w * (2 * Real.pi) - -x by ring]
      linarith
    refine ⟨hkeep d _ _ (fun hj w => ?_) t, hΦsupp d t _ ?_⟩
    · linarith [hsep hj w, hh₀le c.1]
    · have h1 := hfar₂ () c.1 d.1 (a c + x) (a d) (by
        by_cases hj : c.1 = d.1
        · exact Or.inr fun w => by linarith [hsep hj w, hh₀le c.1]
        · exact Or.inl hj)
      rw [hV d] at h1
      have h2 := hΦmove c 1 (p c.1 (a c + x))
      have h3 := norm_sub_le_norm_sub_add_norm_sub (p c.1 (a c + x)) (Φ c 1 (p c.1 (a c + x)))
        (V d)
      rw [norm_sub_rev (p c.1 (a c + x)) (Φ c 1 (p c.1 (a c + x)))] at h3
      linarith
  obtain ⟨Ψ, hΨc, hΨ0, hΨfix, hΨone⟩ := Homeomorph.exists_family_comp (Fintype.card ι)
    (fun i => Φ ((Fintype.equivFin ι).symm i)) (fun _ => hΦc _) (fun _ => hΦ0 _)
  have hwin : ∀ (c : ι) x, |x| ≤ r → Ψ 1 (p c.1 (a c + x)) = Φ c 1 (p c.1 (a c + x)) := by
    intro c x hx
    have h1 := hΨone (Fintype.equivFin ι c) (p c.1 (a c + x))
      (fun d hd => (hother c _ (fun e => hd (by rw [← e, Equiv.apply_symm_apply])) x hx 1).1)
      (fun d hd => by
        simp only [Equiv.symm_apply_apply]
        exact (hother c _ (fun e => hd (by rw [← e, Equiv.apply_symm_apply])) x hx 1).2)
    simpa using h1
  -- every point of a component lies in a window or is fixed
  have hcases : ∀ (j : Fin k) (θ : ℝ),
      (∃ (i : Fin (m j + 1)) (x : ℝ), |x| ≤ r ∧ p j θ = p j (a ⟨j, i⟩ + x) ∧
        M j θ = M j (a ⟨j, i⟩ + x)) ∨
      (Ψ 1 (p j θ) = p j θ ∧ M j θ = p j θ) := by
    intro j θ
    by_cases hw : ∃ (i : Fin (m j + 1)) (w : ℤ), |θ - a ⟨j, i⟩ - w * (2 * Real.pi)| ≤ r
    · obtain ⟨i, w, hw⟩ := hw
      refine Or.inl ⟨i, θ - a ⟨j, i⟩ - w * (2 * Real.pi), hw, ?_, ?_⟩ <;>
        rw [show a ⟨j, i⟩ + (θ - a ⟨j, i⟩ - w * (2 * Real.pi)) = θ - w * (2 * Real.pi) by ring]
      · exact ((hper j).sub_int_mul_eq w).symm
      · exact ((M.periodic j).sub_int_mul_eq w).symm
    · push Not at hw
      refine Or.inr ⟨hΨfix 1 _ fun d => ?_, ?_⟩
      · refine hkeep _ j θ (fun hj w => ?_) 1
        generalize (Fintype.equivFin ι).symm d = c at hj ⊢
        obtain ⟨j', i⟩ := c
        obtain rfl : j = j' := hj
        exact (hw i w).le
      · rw [hM]
        refine mollify_polygonLoop_eq_of_far (v j) φ fun z => ?_
        obtain ⟨i, w, hz⟩ := exists_polygonAngle_fin (m j) z
        have h1 := hw i w
        rw [hz, ← sub_sub]
        show R ≤ _
        simp only [ha] at h1
        linarith
  have hcar : polygonCarrier v = ⋃ j, range (p j) := by
    ext y
    simp only [polygonCarrier, mem_image, mem_iUnion, mem_range, hp]
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      refine ⟨q.1.1, polygonAngle (m q.1.1) (polygonPlace q), ?_⟩
      rw [polygonLoop_polygonAngle_eq_polygonPoint, polygonPosition_polygonPlace hq]
    · rintro ⟨j, θ, rfl⟩
      refine ⟨polygonPosition m j (θ * ((m j : ℝ) + 1) / (2 * Real.pi)), polygonPosition_mem _ _,
        ?_⟩
      rw [← polygonLoop_polygonAngle_eq_polygonPoint, polygonAngle_mul_div]
  refine ⟨Ψ, hΨc, hΨ0, ?_⟩
  ext y
  rw [hcar]
  simp only [Knot.Link.carrier, mem_image, mem_iUnion, mem_range]
  have him : ∀ c : ι, (fun x : ℝ => Ψ 1 (p c.1 (a c + x))) '' Icc (-r) r =
      (fun x : ℝ => M c.1 (a c + x)) '' Icc (-r) r := by
    intro c
    have habs : ∀ x ∈ Icc (-r) r, |x| ≤ r := fun x hx => abs_le.2 ⟨hx.1, hx.2⟩
    rw [image_congr fun x hx => hround c x (habs x hx), ← hΦim c]
    exact image_congr fun x hx => by
      rw [hwin c x (habs x hx), hcorner c x (by linarith [habs x hx, hh₀le c.1])]
  constructor
  · rintro ⟨_, ⟨j, θ, rfl⟩, rfl⟩
    rcases hcases j θ with ⟨i, x, hx, hpx, -⟩ | ⟨h1, h2⟩
    · obtain ⟨x', -, hx'⟩ : Ψ 1 (p j θ) ∈ (fun x : ℝ => M j (a ⟨j, i⟩ + x)) '' Icc (-r) r :=
        him ⟨j, i⟩ ▸ ⟨x, abs_le.1 hx, by rw [hpx]⟩
      exact ⟨j, a ⟨j, i⟩ + x', hx'⟩
    · exact ⟨j, θ, h2.trans h1.symm⟩
  · rintro ⟨j, θ, rfl⟩
    rcases hcases j θ with ⟨i, x, hx, -, hMx⟩ | ⟨h1, h2⟩
    · obtain ⟨x', -, hx'⟩ : M j θ ∈ (fun x : ℝ => Ψ 1 (p j (a ⟨j, i⟩ + x))) '' Icc (-r) r :=
        (him ⟨j, i⟩).symm ▸ ⟨x, abs_le.1 hx, by rw [hMx]⟩
      exact ⟨_, ⟨j, a ⟨j, i⟩ + x', rfl⟩, hx'⟩
    · exact ⟨_, ⟨j, θ, rfl⟩, h1.trans h2.symm⟩

variable {D : PD}

/-- The link diagram of a polygonal link is, suitably directed, a diagram of a smooth link whose
image is ambient isotopic to the polygons. -/
theorem PD.IsDiagramOfPolygons.exists_isDiagramOf_ambientIsotopic (hD : D.IsDiagramOfPolygons v) :
    ∃ (o : D.Orientation)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      D.IsDiagramOf o L ∧ Knot.AmbientIsotopic (polygonCarrier v) L.carrier := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := exists_forall_isotopic_of_isNear_polygonLoop hD.1
  obtain ⟨o, L, ho, hL⟩ := hD.exists_isDiagramOf hρ hε
  obtain ⟨M, hM, hiso⟩ := exists_isNear_ambientIsotopic_polygonCarrier hD.1 hρ hε
  exact ⟨o, L, ho, hiso.trans (H M L hM hL).ambientIsotopic_carrier⟩

end Diagram
