/-
The knot types of simple closed curves on the Clifford torus.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.TorusKnot
import Canon.Lemmas.Knot.TorusKnotCurve
import Canon.Lemmas.Manifold3.CliffordCurveComplements
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Bridge.Proofs.Export.Knot.FlatDiscUnknot

/-!
# The knot types of curves on the Clifford torus

A simple closed curve on the Clifford torus that is null-homotopic there bounds a flat disc and
is an unknot; every other one is moved by a homeomorphism of the sphere onto a standard torus
knot.  So a smooth torus knot either is the unknot or is coarsely equivalent to a torus knot
`T(a, b)` with `|a|, |b| ≥ 2`.

## Main results

* `Knot.isUnknotInSphere_image_cliffordMap_of_nullhomotopic`
* `Knot.IsTorusKnot.isotopicB_unknot_or_exists_coarseEquivalent`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold

namespace Knot

/-- A subset that a homeomorphism of the sphere carries onto an unknot is an unknot. -/
theorem CoarseEquivalent.isUnknotInSphere
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : CoarseEquivalent A B)
    (hB : Canon.IsUnknotInSphere B) : Canon.IsUnknotInSphere A := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, hg⟩ := (isUnknotInSphere_iff.1 hB).coarseEquivalent
  refine Canon.AreHomeoEquivalent.isUnknotInSphere ⟨f.trans g.symm, ?_⟩
  change (g.symm ∘ f) '' A = sphereUnknot
  rw [image_comp, ← hg, ← image_comp, Homeomorph.symm_comp_self, image_id]

/-- The square root of `1 + a ^ 2` divides to the sum one. -/
private theorem sum_sq_chart (a b c : ℝ) :
    (Real.exp c / (√(1 + a ^ 2) * √(Real.exp c ^ 2 + 1))) ^ 2 +
      (a * Real.exp c / (√(1 + a ^ 2) * √(Real.exp c ^ 2 + 1))) ^ 2 +
      (1 / (√(1 + b ^ 2) * √(Real.exp c ^ 2 + 1))) ^ 2 +
      (b / (√(1 + b ^ 2) * √(Real.exp c ^ 2 + 1))) ^ 2 = 1 := by
  simp only [div_pow, mul_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- A product chart of the sphere around a quarter of the Clifford torus: an open embedding of
`ℂ × ℝ` that carries the plane `ℂ × {0}` onto the part of the torus where both angles have
positive real part, the point over the angles `u`, `v` having the coordinates `u.im / u.re` and
`v.im / v.re`. -/
theorem exists_isOpenEmbedding_cliffordMap_plane :
    ∃ Q : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding Q ∧
      ∀ u v : Circle, 0 < (u : ℂ).re → 0 < (v : ℂ).re →
        Q (⟨(u : ℂ).im / (u : ℂ).re, (v : ℂ).im / (v : ℂ).re⟩, 0) = cliffordMap u v := by
  set V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {x | 0 < x.1 0 ∧ 0 < x.1 2} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const (continuous_apply_sphere 0)).inter
    (isOpen_lt continuous_const (continuous_apply_sphere 2))
  let Q : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    sphereMk _ _ _ _ (sum_sq_chart p.1.re p.1.im p.2)
  have hQc : Continuous Q := by
    have hA : ∀ p : ℂ × ℝ, √(1 + p.1.re ^ 2) * √(Real.exp p.2 ^ 2 + 1) ≠ 0 := fun p => by
      positivity
    have hB : ∀ p : ℂ × ℝ, √(1 + p.1.im ^ 2) * √(Real.exp p.2 ^ 2 + 1) ≠ 0 := fun p => by
      positivity
    refine continuous_sphereMk ?_ ?_ ?_ ?_ fun p : ℂ × ℝ => sum_sq_chart p.1.re p.1.im p.2 <;>
      exact Continuous.div (by fun_prop) (by fun_prop) (by first | exact hA | exact hB)
  have hQV : ∀ p, Q p ∈ V := fun p => by
    simp only [hV, mem_ofPred_eq, Q, sphereMk_apply_zero, sphereMk_apply_two]
    constructor <;> positivity
  let e : ℂ × ℝ ≃ₜ V :=
    { toFun := fun p => ⟨Q p, hQV p⟩
      invFun := fun x => (⟨x.1.1 1 / x.1.1 0, x.1.1 3 / x.1.1 2⟩,
        Real.log ((x.1.1 0 ^ 2 + x.1.1 1 ^ 2) / (x.1.1 2 ^ 2 + x.1.1 3 ^ 2)) / 2)
      left_inv := fun p => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_
        · simp only [Q, sphereMk_apply_zero, sphereMk_apply_one]
          field_simp
        · simp only [Q, sphereMk_apply_two, sphereMk_apply_three]
          field_simp
        · simp only [Q, sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two,
            sphereMk_apply_three, div_pow, mul_pow]
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          have : (Real.exp p.2 ^ 2 / ((1 + p.1.re ^ 2) * (Real.exp p.2 ^ 2 + 1)) +
              p.1.re ^ 2 * Real.exp p.2 ^ 2 / ((1 + p.1.re ^ 2) * (Real.exp p.2 ^ 2 + 1))) /
              (1 ^ 2 / ((1 + p.1.im ^ 2) * (Real.exp p.2 ^ 2 + 1)) +
                p.1.im ^ 2 / ((1 + p.1.im ^ 2) * (Real.exp p.2 ^ 2 + 1))) =
              Real.exp p.2 ^ 2 := by
            field_simp
          rw [this, Real.log_pow, Real.log_exp]
          push_cast
          ring
      right_inv := fun ⟨x, h0, h2⟩ => Subtype.ext <| by
        have hsum := sum_sq_apply_sphere x
        have he : Real.exp (Real.log ((x.1 0 ^ 2 + x.1 1 ^ 2) /
            (x.1 2 ^ 2 + x.1 3 ^ 2)) / 2) =
            √(x.1 0 ^ 2 + x.1 1 ^ 2) / √(x.1 2 ^ 2 + x.1 3 ^ 2) := by
          rw [Real.exp_half, Real.exp_log (by positivity), Real.sqrt_div (by positivity)]
        have hA : √(1 + (x.1 1 / x.1 0) ^ 2) = √(x.1 0 ^ 2 + x.1 1 ^ 2) / x.1 0 := by
          rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow,
            Real.sq_sqrt (by positivity)]
          field_simp
        have hB : √(1 + (x.1 3 / x.1 2) ^ 2) = √(x.1 2 ^ 2 + x.1 3 ^ 2) / x.1 2 := by
          rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow,
            Real.sq_sqrt (by positivity)]
          field_simp
        have hN : √((√(x.1 0 ^ 2 + x.1 1 ^ 2) / √(x.1 2 ^ 2 + x.1 3 ^ 2)) ^ 2 + 1) =
            1 / √(x.1 2 ^ 2 + x.1 3 ^ 2) := by
          rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp
          linarith
        have ha : 0 < √(x.1 0 ^ 2 + x.1 1 ^ 2) := by positivity
        have hb : 0 < √(x.1 2 ^ 2 + x.1 3 ^ 2) := by positivity
        apply sphere_ext_apply <;>
          simp only [Q, sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two,
            sphereMk_apply_three, he, hA, hB, hN] <;>
          field_simp
      continuous_toFun := hQc.subtype_mk _
      continuous_invFun := by
        have hc : ∀ i, Continuous fun x : V => x.1.1 i := fun i =>
          (continuous_apply_sphere i).comp continuous_subtype_val
        have hd : ∀ x : V, 0 < x.1.1 2 ^ 2 + x.1.1 3 ^ 2 := fun x => by
          have := x.2.2
          positivity
        have hn : ∀ x : V, 0 < x.1.1 0 ^ 2 + x.1.1 1 ^ 2 := fun x => by
          have := x.2.1
          positivity
        exact (Complex.equivRealProdCLM.symm.continuous.comp
          (((hc 1).div (hc 0) fun x => x.2.1.ne').prodMk
            ((hc 3).div (hc 2) fun x => x.2.2.ne'))).prodMk
          (((((hc 0).pow 2).add ((hc 1).pow 2)).div (((hc 2).pow 2).add ((hc 3).pow 2))
            fun x => (hd x).ne').log (fun x => (div_pos (hn x) (hd x)).ne') |>.div_const 2) }
  refine ⟨Q, (hVo.isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding, fun u v hu hv => ?_⟩
  have hA : ∀ w : Circle, 0 < (w : ℂ).re → √(1 + ((w : ℂ).im / (w : ℂ).re) ^ 2) =
      1 / (w : ℂ).re := fun w hw => by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    have h1 : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
    linear_combination h1
  apply sphere_ext_apply <;>
    simp only [Q, cliffordMap, sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two,
      sphereMk_apply_three, hA u hu, hA v hv, Real.exp_zero, cliffordRadius] <;>
    norm_num <;>
    field_simp

/-- A simple closed curve of the Clifford torus that is null-homotopic on the torus is an unknot
of the sphere. -/
theorem isUnknotInSphere_image_cliffordMap_of_nullhomotopic {γ : C(Circle, Circle × Circle)}
    (hγ : IsEmbedding γ) (hnull : γ.Nullhomotopic) :
    Canon.IsUnknotInSphere ((fun p : Circle × Circle => cliffordMap p.1 p.2) '' range γ) := by
  obtain ⟨⟨a, b⟩, hx₀⟩ := Surface.TorusEven.exists_isotopic_subset_of_boundsDisk
    (Surface.IsContractibleCurve.boundsDisk_torus ⟨γ, hγ, rfl, hnull⟩)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  -- turning the torus carries the point to `(1, 1)`
  let τ : unitInterval → Circle × Circle ≃ₜ Circle × Circle := fun r =>
    Homeomorph.mulLeft (Circle.exp (-((r : ℝ) * s)), Circle.exp (-((r : ℝ) * t)))
  have hτc : Continuous fun p : unitInterval × (Circle × Circle) => τ p.1 p.2 := by
    show Continuous fun p : unitInterval × (Circle × Circle) =>
      (Circle.exp (-((p.1 : ℝ) * s)), Circle.exp (-((p.1 : ℝ) * t))) * p.2
    fun_prop
  have hτ0 : τ 0 = Homeomorph.refl _ := by
    ext p <;> simp [τ]
  set U : Set (Circle × Circle) := {p | 0 < (p.1 : ℂ).re ∧ 0 < (p.2 : ℂ).re}
  have hU : IsOpen U :=
    (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun p : Circle × Circle => (p.1 : ℂ).re)
      continuous_const (by fun_prop)).inter
    (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun p : Circle × Circle => (p.2 : ℂ).re)
      continuous_const (by fun_prop))
  obtain ⟨β, hβ, hβU⟩ := hx₀ (τ 1 ⁻¹' U) ((hU.preimage (τ 1).continuous).mem_nhds (by
    show 0 < (((τ 1) (Circle.exp s, Circle.exp t)).1 : ℂ).re ∧
      0 < (((τ 1) (Circle.exp s, Circle.exp t)).2 : ℂ).re
    simp [τ]))
  have hiso : AmbientIsotopic (range γ) (τ 1 '' β) :=
    hβ.ambientIsotopic.trans (AmbientIsotopic.of_family τ hτc hτ0 β)
  obtain ⟨f, hf⟩ := hiso.exists_homeomorph
  obtain ⟨Φ, hΦ⟩ := Manifold3.exists_homeomorph_image_cliffordMap hiso
  refine CoarseEquivalent.isUnknotInSphere ⟨Φ, hΦ⟩ ?_
  have hmem : ∀ ζ, f (γ ζ) ∈ U := fun ζ => by
    obtain ⟨p, hp, hpf⟩ : f (γ ζ) ∈ τ 1 '' β := hf ▸ mem_image_of_mem f (mem_range_self ζ)
    rw [← hpf]
    exact hβU hp
  -- the curve is a Jordan curve of the plane of the chart
  set w : Circle → ℂ := fun ζ => ⟨((f (γ ζ)).1 : ℂ).im / ((f (γ ζ)).1 : ℂ).re,
    ((f (γ ζ)).2 : ℂ).im / ((f (γ ζ)).2 : ℂ).re⟩ with hw
  obtain ⟨Q, hQ, hQval⟩ := exists_isOpenEmbedding_cliffordMap_plane
  have hQw : ∀ ζ, Q (w ζ, 0) = cliffordMap (f (γ ζ)).1 (f (γ ζ)).2 := fun ζ =>
    hQval _ _ (hmem ζ).1 (hmem ζ).2
  have hwc : Continuous w := by
    have hc1 : Continuous fun ζ => (((f (γ ζ)).1 : Circle) : ℂ) := by fun_prop
    have hc2 : Continuous fun ζ => (((f (γ ζ)).2 : Circle) : ℂ) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((Complex.continuous_im.comp hc1).div (Complex.continuous_re.comp hc1)
        fun ζ => (hmem ζ).1.ne').prodMk
        ((Complex.continuous_im.comp hc2).div (Complex.continuous_re.comp hc2)
          fun ζ => (hmem ζ).2.ne'))
  have hwinj : Injective w := fun x y hxy => by
    have h := (hQw x).symm.trans ((congrArg (fun v => Q (v, 0)) hxy).trans (hQw y))
    obtain ⟨h1, h2⟩ := cliffordMap_injective h
    exact hγ.injective (f.injective (Prod.ext h1 h2))
  obtain ⟨R, hR0, hwR⟩ := (isCompact_range hwc).isBounded.subset_ball_lt 0 0
  have hJ : Jordan.IsJordanCurve (range w) := ⟨w, hwc, hwinj, rfl⟩
  obtain ⟨K, -, -, hK1, -⟩ := Jordan.isotopicIn_of_subset_inside hJ
    (Jordan.isJordanCurve_sphere hR0) (Jordan.inside_sphere hR0 ▸ hwR) isOpen_univ (subset_univ _)
  let scale : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (R : ℂ) (Complex.ofReal_ne_zero.2 hR0.ne')
  have hscale : scale '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) R := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp [scale, mem_sphere_zero_iff_norm.1 hy, abs_of_pos hR0]
    · intro hz
      refine ⟨(R : ℂ)⁻¹ * z, ?_, ?_⟩
      · simp [mem_sphere_zero_iff_norm.1 hz, abs_of_pos hR0, hR0.ne']
      · simp [scale, hR0.ne']
  have key : ((fun p : Circle × Circle => cliffordMap p.1 p.2) '' (τ 1 '' β)) =
      (fun z => (Q ∘ ((scale.trans (K 1)).prodCongr (Homeomorph.refl ℝ))) (z, 0)) ''
        sphere (0 : ℂ) 1 := by
    calc (fun p : Circle × Circle => cliffordMap p.1 p.2) '' (τ 1 '' β)
        = range fun ζ => Q (w ζ, 0) := by
          rw [← hf, ← range_comp, ← range_comp]
          exact congrArg range (funext fun ζ => (hQw ζ).symm)
      _ = (fun v => Q (v, 0)) '' (K 1 '' (scale '' sphere (0 : ℂ) 1)) := by
          rw [hscale, hK1, ← range_comp]
          rfl
      _ = _ := by
          rw [image_image, image_image]
          rfl
  rw [key]
  exact Export.isUnknotInSphere_flatRim (hQ.comp (Homeomorph.isOpenEmbedding _))

/-- **The torus knots up to homeomorphism.**  A knot whose image is a torus knot either is
isotopic to the unknot or is carried by a homeomorphism of the sphere onto a torus knot `T(a, b)`
with `|a|, |b| ≥ 2`. -/
theorem IsTorusKnot.isotopicB_unknot_or_exists_coarseEquivalent
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsTorusKnot K.carrier) :
    K.IsotopicB unknot.toSphere ∨ ∃ (a b : ℤ) (h : Int.gcd a b = 1),
      2 ≤ |a| ∧ 2 ≤ |b| ∧ CoarseEquivalent K.carrier (torusKnot a b h).carrier := by
  obtain ⟨γ, hγ, hsub, hiso⟩ := hK
  obtain ⟨Φ₀, hΦ₀⟩ := hiso.exists_homeomorph
  have hex : ∀ z, ∃ x : Circle × Circle, cliffordMap x.1 x.2 = γ z := fun z =>
    let ⟨u, v, h⟩ := exists_cliffordMap_eq _ (hsub (mem_range_self z))
    ⟨(u, v), h⟩
  choose δ hδ using hex
  have hδe : IsEmbedding δ := by
    refine IsEmbedding.of_comp ?_ isEmbedding_cliffordMap.continuous ?_
    · exact isEmbedding_cliffordMap.continuous_iff.2 (by simpa [Function.comp_def, hδ] using
        hγ.continuous)
    · simpa [Function.comp_def, hδ] using hγ
  have hrange : range γ = (fun x : Circle × Circle => cliffordMap x.1 x.2) '' range δ := by
    rw [← range_comp]
    exact congrArg range (funext fun z => (hδ z).symm)
  by_cases hnull : (⟨δ, hδe.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic
  · refine Or.inl (Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2
      (CoarseEquivalent.isUnknotInSphere ⟨Φ₀, hΦ₀⟩ ?_))
    rw [hrange]
    exact isUnknotInSphere_image_cliffordMap_of_nullhomotopic
      (γ := ⟨δ, hδe.continuous⟩) hδe hnull
  · obtain ⟨p, q, hpq, hpq'⟩ := Canon.exists_areAmbientIsotopic_torusCurve
      ⟨⟨δ, hδe.continuous⟩, hδe, rfl, hnull⟩
    obtain ⟨Φ, hΦ⟩ := Manifold3.exists_homeomorph_image_cliffordMap hpq'.ambientIsotopic
    have hg : Int.gcd p q = 1 := Int.isCoprime_iff_gcd_eq_one.1 hpq
    have hce : CoarseEquivalent K.carrier (torusKnot p q hg).carrier := by
      refine ⟨Φ₀.trans Φ, ?_⟩
      rw [carrier_torusKnot_eq_range_cliffordCurve]
      change (Φ ∘ Φ₀) '' K.carrier = _
      rw [image_comp, hΦ₀, hrange]
      refine hΦ.trans ?_
      rw [← range_comp]
      rfl
    by_cases h2 : 2 ≤ |p| ∧ 2 ≤ |q|
    · exact Or.inr ⟨p, q, hg, h2.1, h2.2, hce⟩
    · refine Or.inl (Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2
        (hce.isUnknotInSphere (Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.1
          (torusKnot_isotopic_unknot_of_dvd p q hg ?_))))
      have hdvd : ∀ x y : ℤ, Int.gcd x y = 1 → |x| < 2 → x ∣ y ∨ y ∣ x := by
        intro x y hxy hx
        obtain rfl | hu : x = 0 ∨ IsUnit x := by
          rw [Int.isUnit_iff]
          rcases abs_lt.1 hx with ⟨h1, h2⟩
          omega
        · exact Or.inr (dvd_zero y)
        · exact Or.inl hu.dvd
      rcases not_and_or.1 h2 with h | h
      · exact hdvd p q hg (not_le.1 h)
      · exact (hdvd q p (Int.gcd_comm p q ▸ hg) (not_le.1 h)).symm

end Knot
