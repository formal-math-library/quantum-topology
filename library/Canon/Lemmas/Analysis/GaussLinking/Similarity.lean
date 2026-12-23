/-
Invariance of the Gauss linking integral under changes of the curves that do not make them meet:
images under a family of injective maps of space, reparametrisations, translations, positive
scalings, linear changes of the parameter, and monotone rescalings of two coordinates.
-/
import Canon.Lemmas.Analysis.GaussLinking

/-!
# Changes of curves that preserve the Gauss linking integral

All statements are consequences of `GaussLinking.gaussLinking_eq_of_smooth_family` or of the
homogeneity of the integrand:

* `GaussLinking.gaussLinking_comp_eq_of_family`: the images of two disjoint closed curves under a
  `C²` family of injective maps of space have a Gauss integral independent of the parameter;
* `GaussLinking.gaussLinking_comp_reparam`: reparametrisation of both curves by lifts of
  degree-one maps of the circle;
* `GaussLinking.gaussLinking_add_const`, `GaussLinking.gaussLinking_const_smul`: translations and
  positive scalings of space;
* `GaussLinking.gaussLinking_comp_mul_left`: a linear change of the parameter with the matching
  change of the period;
* `GaussLinking.gaussLinking_rescale`: the map `(x, y, z) ↦ (f x, y, g z)` with `f`, `g` strictly
  increasing.
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

/-! ### Families of injective maps and reparametrisations -/

/-- The Gauss linking integral of the images of two disjoint closed curves under a `C²` family of
injective maps of space does not depend on the parameter of the family. -/
theorem gaussLinking_comp_eq_of_family {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ}
    (hΦ : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2))
    (hinj : ∀ u, Function.Injective (Φ u))
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : ∀ s, c₁ (s + T) = c₁ s) (hp₂ : ∀ t, c₂ (t + T) = c₂ t)
    (hne : ∀ s t, c₁ s ≠ c₂ t) (u u' : ℝ) :
    gaussLinking T (fun s => Φ u (c₁ s)) (fun t => Φ u (c₂ t)) =
      gaussLinking T (fun s => Φ u' (c₁ s)) (fun t => Φ u' (c₂ t)) := by
  refine gaussLinking_eq_of_smooth_family (g₁ := fun u s => Φ u (c₁ s))
    (g₂ := fun u t => Φ u (c₂ t)) ?_ ?_ ?_ ?_ ?_ u u'
  · exact hΦ.comp (contDiff_fst.prodMk (h₁.comp contDiff_snd))
  · exact hΦ.comp (contDiff_fst.prodMk (h₂.comp contDiff_snd))
  · intro u s; simp only [hp₁]
  · intro u t; simp only [hp₂]
  · intro u s t h
    exact hne s t (hinj u h)

/-- The Gauss linking integral does not change when the two curves are reparametrised by maps
`φ` of the line with `φ (s + T) = φ s + T` (lifts of degree-one self-maps of the circle). -/
theorem gaussLinking_comp_reparam {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {φ₁ φ₂ : ℝ → ℝ} {T : ℝ}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : ∀ s, c₁ (s + T) = c₁ s) (hp₂ : ∀ t, c₂ (t + T) = c₂ t)
    (hne : ∀ s t, c₁ s ≠ c₂ t)
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂)
    (hs₁ : ∀ s, φ₁ (s + T) = φ₁ s + T) (hs₂ : ∀ t, φ₂ (t + T) = φ₂ t + T) :
    gaussLinking T (fun s => c₁ (φ₁ s)) (fun t => c₂ (φ₂ t)) = gaussLinking T c₁ c₂ := by
  have key := gaussLinking_eq_of_smooth_family (T := T)
    (g₁ := fun u s => c₁ (s + u * (φ₁ s - s))) (g₂ := fun u t => c₂ (t + u * (φ₂ t - t)))
    ?_ ?_ ?_ ?_ ?_ 1 0
  · simpa using key
  · exact h₁.comp (contDiff_snd.add (contDiff_fst.mul ((hφ₁.comp contDiff_snd).sub contDiff_snd)))
  · exact h₂.comp (contDiff_snd.add (contDiff_fst.mul ((hφ₂.comp contDiff_snd).sub contDiff_snd)))
  · intro u s
    have : s + T + u * (φ₁ (s + T) - (s + T)) = s + u * (φ₁ s - s) + T := by rw [hs₁]; ring
    simp only [this, hp₁]
  · intro u t
    have : t + T + u * (φ₂ (t + T) - (t + T)) = t + u * (φ₂ t - t) + T := by rw [hs₂]; ring
    simp only [this, hp₂]
  · intro u s t
    exact hne _ _

/-! ### Translations, scalings and linear changes of the parameter -/

/-- The Gauss linking integral is invariant under a translation of space. -/
theorem gaussLinking_add_const (T : ℝ) (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    gaussLinking T (fun s => c₁ s + v) (fun t => c₂ t + v) = gaussLinking T c₁ c₂ := by
  simp only [gaussLinking, deriv_add_const, add_sub_add_right_eq_sub]

/-- The Gauss integrand is homogeneous of degree zero under a positive scaling of all three
arguments. -/
theorem gaussIntegrand_smul_pos {k : ℝ} (hk : 0 < k) (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand (k • a) (k • b) (k • d) = gaussIntegrand a b d := by
  have h1 : dot3 (k • d) (k • d) = k ^ 2 * dot3 d d := by
    simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have h2 : det3 (k • a) (k • b) (k • d) = k ^ 3 * det3 a b d := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have h3 : Real.sqrt (k ^ 2 * dot3 d d) = k * Real.sqrt (dot3 d d) := by
    rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [gaussIntegrand, gaussIntegrand, h1, h2, h3, mul_pow]
  rw [mul_div_mul_left _ _ (pow_pos hk 3).ne']

/-- The Gauss integrand is bilinear in its first two arguments: scaling both by `ω` multiplies it
by `ω²`. -/
theorem gaussIntegrand_smul_smul (ω : ℝ) (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand (ω • a) (ω • b) d = ω ^ 2 * gaussIntegrand a b d := by
  have h2 : det3 (ω • a) (ω • b) d = ω ^ 2 * det3 a b d := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [gaussIntegrand, gaussIntegrand, h2, mul_div_assoc]

/-- The Gauss linking integral is invariant under a positive scaling of space. -/
theorem gaussLinking_const_smul {k : ℝ} (hk : 0 < k) (T : ℝ) (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) :
    gaussLinking T (fun s => k • c₁ s) (fun t => k • c₂ t) = gaussLinking T c₁ c₂ := by
  have hd : ∀ (c : ℝ → ℝ × ℝ × ℝ) (s : ℝ), deriv (fun s => k • c s) s = k • deriv c s := by
    intro c s
    by_cases hc : DifferentiableAt ℝ c s
    · exact deriv_const_smul k hc
    · have hc' : ¬ DifferentiableAt ℝ (fun s => k • c s) s := by
        intro h
        apply hc
        have e : (k⁻¹ • fun s => k • c s) = c := by
          funext x
          simp [smul_smul, inv_mul_cancel₀ hk.ne']
        have := h.const_smul k⁻¹
        rwa [e] at this
      rw [deriv_zero_of_not_differentiableAt hc, deriv_zero_of_not_differentiableAt hc', smul_zero]
  simp only [gaussLinking, hd, ← smul_sub, gaussIntegrand_smul_pos hk]

/-- The Gauss linking integral is invariant under a linear change of the parameter of both
curves, the period being changed accordingly. -/
theorem gaussLinking_comp_mul_left {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) :
    gaussLinking (T / ω) (fun s => c₁ (ω * s)) (fun t => c₂ (ω * t)) = gaussLinking T c₁ c₂ := by
  have hd : ∀ (c : ℝ → ℝ × ℝ × ℝ) (s : ℝ), deriv (fun s => c (ω * s)) s = ω • deriv c (ω * s) :=
    fun c s => deriv_comp_mul_left ω c s
  simp only [gaussLinking, hd, gaussIntegrand_smul_smul, intervalIntegral.integral_const_mul]
  have e1 : ∀ s : ℝ, (∫ t in (0:ℝ)..T / ω, gaussIntegrand (deriv c₁ (ω * s)) (deriv c₂ (ω * t))
      (c₁ (ω * s) - c₂ (ω * t))) = ω⁻¹ * ∫ t in (0:ℝ)..T,
        gaussIntegrand (deriv c₁ (ω * s)) (deriv c₂ t) (c₁ (ω * s) - c₂ t) := by
    intro s
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := T / ω)
      (fun t => gaussIntegrand (deriv c₁ (ω * s)) (deriv c₂ t) (c₁ (ω * s) - c₂ t)) hω
    simpa [mul_div_cancel₀ T hω] using this
  simp only [e1, intervalIntegral.integral_const_mul]
  have e2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := T / ω)
      (fun s => ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t)) hω
  simp only [mul_zero, mul_div_cancel₀ T hω, smul_eq_mul] at e2
  rw [e2]
  field_simp

/-! ### Monotone rescalings of two coordinates -/

/-- A convex combination of the identity and a strictly increasing function is strictly
increasing. -/
theorem strictMono_add_mul_sub {f : ℝ → ℝ} (hf : StrictMono f) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    StrictMono fun x => x + l * (f x - x) := by
  intro x y hxy
  have hfxy := hf hxy
  show x + l * (f x - x) < y + l * (f y - y)
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy), mul_nonneg h0 (sub_nonneg.mpr hfxy.le)]
  · subst h
    linarith

/-- The Gauss linking integral of two disjoint closed curves is invariant under a rescaling
`(x, y, z) ↦ (f x, y, g z)` of space by strictly increasing `C²` functions `f` and `g`. -/
theorem gaussLinking_rescale {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfm : StrictMono f) (hgm : StrictMono g) {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : ∀ s, c₁ (s + T) = c₁ s) (hp₂ : ∀ t, c₂ (t + T) = c₂ t)
    (hne : ∀ s t, c₁ s ≠ c₂ t) :
    gaussLinking T (fun s => (f (c₁ s).1, (c₁ s).2.1, g (c₁ s).2.2))
      (fun t => (f (c₂ t).1, (c₂ t).2.1, g (c₂ t).2.2)) = gaussLinking T c₁ c₂ := by
  have hσ : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have key := gaussLinking_comp_eq_of_family (T := T) (c₁ := c₁) (c₂ := c₂)
    (Φ := fun u p => (p.1 + Real.smoothTransition u * (f p.1 - p.1), p.2.1,
      p.2.2 + Real.smoothTransition u * (g p.2.2 - p.2.2))) ?_ ?_ h₁ h₂ hp₁ hp₂ hne 1 0
  · simpa [Real.smoothTransition.one, Real.smoothTransition.zero] using key
  · have hx : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
    have hy : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.1 :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hz : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.2 :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have hu : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => Real.smoothTransition p.1 :=
      hσ.comp contDiff_fst
    exact (hx.add (hu.mul ((hf.comp hx).sub hx))).prodMk
      (hy.prodMk (hz.add (hu.mul ((hg.comp hz).sub hz))))
  · intro u p q hpq
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hx, hy, hz⟩ := hpq
    have ex := (strictMono_add_mul_sub hfm h0 h1).injective hx
    have ez := (strictMono_add_mul_sub hgm h0 h1).injective hz
    exact Prod.ext ex (Prod.ext hy ez)

end GaussLinking
