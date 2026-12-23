/-
The winding of a transverse field along a disc from the zeros of a quartic section.
-/
import Canon.Lemmas.FloerAnalysis.IND.Maslov
import Canon.Lemmas.FloerAnalysis.IND.PointWinding
import Canon.Lemmas.FloerAnalysis.IND.SectionUnit
import Canon.Lemmas.FloerAnalysis.IND.Split

/-!
# The winding of a field along a disc

Let `u` be a Whitney disc of two crossing families of curves, `V` a field nowhere tangent to the
curves and `σ` a section of the fourth power of the tangent bundle with simple zeros off the
curves, a positive multiple of the fourth power of the velocity on the first family and such a
multiple times `exp (i ψ)` on the second, `ψ` being `2 π` minus four times the angle of the
curves at the crossings.  The product of `σ` over the points of `u` winds as often as the
products about the zeros say, and on either arc it differs from the fourth power of the product
of `V` by a factor whose argument is made of angles between `V` and the curves.

## Main results

* `FloerAnalysis.IND.four_mul_winding_field`: four times the winding of the field is the signed
  sum of the windings about the zeros less twice the change of the counts of turns.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.ClassMaslov
  HeegaardFloer.CurveFamily SymmetricProductSpace TransverseField
open scoped Manifold ContDiff Topology Real ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {V σ : S → ℂ} {ψ : S → ℝ}

/-- The identity or the conjugation multiplies a winding by the sign. -/
theorem hasWinding_signedFactor {g : ℂ → ℂ} {n e : ℤ} (hg : HasWinding g n)
    (he : e = 1 ∨ e = -1) : HasWinding (fun z => signedFactor e (g z)) (e * n) := by
  rcases he with rfl | rfl
  · simpa [signedFactor] using hg
  · simpa [signedFactor] using hg.conj

/-- The direction of the ratio of the fourth power of a field to a multiple of that of a
velocity. -/
theorem exp_eq_direction {v τ : ℂ} (hv : v ≠ 0) (hτ : τ ≠ 0) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    Complex.exp (((-(4 * lineAngle v τ + φ) : ℝ) : ℂ) * I) =
      v ^ 4 / (r * τ ^ 4 * Complex.exp (φ * I)) /
        ‖v ^ 4 / (r * τ ^ 4 * Complex.exp (φ * I))‖ := by
  have h2 := exp_two_mul_lineAngle hv hτ
  rw [turn] at h2
  have h4 : Complex.exp (((4 * lineAngle v τ : ℝ) : ℂ) * I) = (τ / v / ‖τ / v‖) ^ 4 := by
    rw [show ((4 * lineAngle v τ : ℝ) : ℂ) * I = (2 : ℕ) * (((2 * lineAngle v τ : ℝ) : ℂ) * I) by
      push_cast; ring, Complex.exp_nat_mul, h2, ← pow_mul]
  rw [show ((-(4 * lineAngle v τ + φ) : ℝ) : ℂ) * I =
    -(((4 * lineAngle v τ : ℝ) : ℂ) * I) + -((φ : ℂ) * I) by push_cast; ring, Complex.exp_add,
    Complex.exp_neg, Complex.exp_neg, h4]
  have hn : ‖Complex.exp ((φ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have e1 : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hτ
  have e2 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  have e3 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e4 := Complex.exp_ne_zero ((φ : ℂ) * I)
  simp only [norm_div, norm_mul, norm_pow, hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, ofReal_div, ofReal_mul, ofReal_pow]
  field_simp

variable [RiemannSurface S]

/-- Along an arc the direction of the fourth power of the field turns as that of the section
together with minus four times the angles from the field to the curves and the phases. -/
theorem four_mul_increase {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hV : IsContinuousField V) (hVc : ∀ k t, (conj (velocity (c k) t) * V (c k t)).im ≠ 0)
    (hψ : ∀ k, Continuous fun t => ψ (c k t))
    (hσc : ∀ k t, ∃ r : ℝ, 0 < r ∧
      σ (c k t) = r * velocity (c k) t ^ 4 * Complex.exp (ψ (c k t) * I))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    {v : Fin d → ℝ → ℝ} (hv : IsBoundaryLift c u t₀ t₁ v) {H Hσ : ℂ → ℂ} {θ η : ℝ → ℝ}
    (hθc : ContinuousOn θ (Icc t₀ t₁)) (hηc : ContinuousOn η (Icc t₀ t₁))
    (hθ : ∀ t ∈ Icc t₀ t₁, Complex.exp (θ t * I) =
      H (Complex.exp (t * I)) / ‖H (Complex.exp (t * I))‖)
    (hη : ∀ t ∈ Icc t₀ t₁, Complex.exp (η t * I) =
      Hσ (Complex.exp (t * I)) / ‖Hσ (Complex.exp (t * I))‖)
    (hrel : ∀ t ∈ Icc t₀ t₁, ∀ p : Fin d → S, mk p = diskExtension u (Complex.exp (t * I)) →
      (∀ k, σ (p k) ≠ 0) →
      H (Complex.exp (t * I)) ^ 4 = Hσ (Complex.exp (t * I)) * ∏ k, V (p k) ^ 4 / σ (p k)) :
    4 * (θ t₁ - θ t₀) = η t₁ - η t₀ +
      ((∑ k, -(4 * lineAngle (V (c k (Circle.exp (v k t₁))))
          (velocity (c k) (Circle.exp (v k t₁))) + ψ (c k (Circle.exp (v k t₁))))) -
        ∑ k, -(4 * lineAngle (V (c k (Circle.exp (v k t₀))))
          (velocity (c k) (Circle.exp (v k t₀))) + ψ (c k (Circle.exp (v k t₀))))) := by
  set A : ℝ → ℝ := fun t => ∑ k, -(4 * lineAngle (V (c k (Circle.exp (v k t))))
    (velocity (c k) (Circle.exp (v k t))) + ψ (c k (Circle.exp (v k t)))) with hA
  have hAc : ContinuousOn A (Icc t₀ t₁) := continuousOn_finsetSum _ fun k _ =>
    (((continuous_const.mul (Index.continuous_lineAngle_field hc hV k (hVc k))).add
      (hψ k)).neg.comp Circle.exp.continuous).comp_continuousOn (hv.1 k)
  have key := sub_eq_sub_of_exp_eq h01
    (ϑ := fun t => (4 : ℝ) * θ t) (continuousOn_const.mul hθc) (hηc.add hAc) fun t ht => ?_
  · simp only [Pi.add_apply, hA] at key
    linarith
  set z := Complex.exp (t * I)
  have hτ : ∀ k, velocity (c k) (Circle.exp (v k t)) ≠ 0 := fun k => hc.velocity_ne_zero k _
  have hVne : ∀ k, V (c k (Circle.exp (v k t))) ≠ 0 := fun k e =>
    hVc k (Circle.exp (v k t)) (by simp [e])
  have hne : ∀ k, σ (c k (Circle.exp (v k t))) ≠ 0 := fun k => by
    obtain ⟨r, hr, e⟩ := hσc k (Circle.exp (v k t))
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') (pow_ne_zero _ (hτ k)))
      (Complex.exp_ne_zero _)
  have hR : Complex.exp (A t * I) =
      ∏ k, V (c k (Circle.exp (v k t))) ^ 4 / σ (c k (Circle.exp (v k t))) /
        ‖V (c k (Circle.exp (v k t))) ^ 4 / σ (c k (Circle.exp (v k t)))‖ := by
    rw [hA, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨r, hr, e⟩ := hσc k (Circle.exp (v k t))
    rw [e]
    exact exp_eq_direction (hVne k) (hτ k) hr _
  have h4 : Complex.exp (((4 * θ t : ℝ) : ℂ) * I) = H z ^ 4 / ‖H z ^ 4‖ := by
    rw [show ((4 * θ t : ℝ) : ℂ) * I = (4 : ℕ) * ((θ t : ℂ) * I) by push_cast; ring,
      Complex.exp_nat_mul, hθ t ht, div_pow, norm_pow, ofReal_pow]
  rw [h4, hrel t ht _ (hv.2 t ht) hne]
  simp only [Pi.add_apply]
  rw [ofReal_add, add_mul, Complex.exp_add, hη t ht, hR, norm_mul, norm_prod, ofReal_mul,
    ofReal_prod, mul_div_mul_comm]
  congr 1
  exact (Finset.prod_div_distrib _ _).symm

omit [RiemannSurface S] in
/-- At a common point of two tori the difference of the two angle sums is made of whole turns and
the count of turns. -/
theorem angles_at_corner {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0)
    (hψX : ∀ i j s t, a i s = b j t →
      ψ (b j t) = 2 * π - 4 * lineAngle (velocity (a i) s) (velocity (b j) t))
    {x : SymmetricProductSpace S d} {sa sb : Fin d → Circle} (hsa : mk (fun k => a k (sa k)) = x)
    (hsb : mk (fun k => b k (sb k)) = x) {px : Fin d → S} (hpx : mk px = x) :
    (∑ k, -(4 * lineAngle (V (a k (sa k))) (velocity (a k) (sa k)))) -
        ∑ k, -(4 * lineAngle (V (b k (sb k))) (velocity (b k) (sb k)) + ψ (b k (sb k))) =
      2 * π * d - 4 * π * ∑ k, (Index.turnTerm a b V (px k) : ℝ) := by
  classical
  obtain ⟨ρ, hρ⟩ := (mk_eq_mk_iff _ _).1 (hsa.trans hsb.symm)
  obtain ⟨ρ', hρ'⟩ := (mk_eq_mk_iff _ _).1 (hsa.trans hpx.symm)
  have hb' : ∀ k, b (ρ.symm k) (sb (ρ.symm k)) = a k (sa k) := fun k => by
    simpa using congrFun hρ (ρ.symm k)
  have hsum : ∑ k, (Index.turnTerm a b V (px k) : ℝ) =
      ∑ k, (Index.turnTerm a b V (a k (sa k)) : ℝ) := by
    rw [hρ']
    exact Equiv.sum_comp ρ' fun k => (Index.turnTerm a b V (a k (sa k)) : ℝ)
  rw [hsum, ← Equiv.sum_comp ρ.symm fun k =>
    -(4 * lineAngle (V (b k (sb k))) (velocity (b k) (sb k)) + ψ (b k (sb k))),
    ← Finset.sum_sub_distrib, Finset.mul_sum,
    show 2 * π * (d : ℝ) = ∑ _k : Fin d, 2 * π by
      simp [mul_comm], ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := hψX k (ρ.symm k) _ _ (hb' k).symm
  have hva : (velocity (a k) (sa k) / V (a k (sa k))).im ≠ 0 :=
    (Index.im_div_ne_zero (hVa k (sa k))).1
  have hvb : (velocity (b (ρ.symm k)) (sb (ρ.symm k)) / V (a k (sa k))).im ≠ 0 :=
    hb' k ▸ (Index.im_div_ne_zero (hVb _ (sb (ρ.symm k)))).1
  have hvab : (velocity (b (ρ.symm k)) (sb (ρ.symm k)) / velocity (a k) (sa k)).im ≠ 0 :=
    (Index.im_div_ne_zero (hab k _ _ _ (hb' k).symm)).2
  have h := Index.lineAngle_add_lineAngle_sub hva hvb hvab
  rw [e, hb' k, Index.turnTerm_eq ha hb V rfl (hb' k)]
  split_ifs at h ⊢ <;> push_cast <;> linarith

variable [Nonempty S]

/-- Along a disc the product of a section over the points, with the trivialisation of the fourth
power of the bundle of the field, winds as the windings about its zeros say. -/
theorem exists_winding_section {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {sH : Chart S → ℂ → ℂ}
    (hH : ∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sH φ) (closedBall 0 1) c ∧ sH φ c ≠ 0)
    (hHg : ∀ φ ψ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      c ∈ pointsIn (diskExtension u) ψ → sH φ c = sH ψ c *
        pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u c))
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    {C : Set S} (hC : IsClosed C) (hCZ : ∀ q ∈ Z, q ∉ C)
    (huC : ∀ z : ℂ, ‖z‖ = 1 → ∀ x ∈ points (diskExtension u z), x ∈ C) {f : S → ℤ}
    (hf : ∀ q ∈ Z, HasWindingAt q u (f q)) :
    ∃ Hσ : ℂ → ℂ, HasWinding Hσ (∑ q ∈ Z, sgn q * f q) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ φ : Chart S, z ∈ pointsIn (diskExtension u) φ ∧
        Hσ z = sH φ z ^ 4 * pointsProd (quarticComponent σ φ.1) (diskExtension u z) := by
  classical
  obtain ⟨G, hG, hGt⟩ := exists_zeroFree hσ hzero hsgn hC hCZ
  have hu := MultiplicityUnique.continuousOn_diskExtension u
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ closedBall (0 : ℂ) 1 :=
    fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht
  choose F _hFc hF using fun q : S => exists_isGlued_resultant (isCompact_closedBall (0 : ℂ) 1)
    hball hu (continuousOn_const (c := (mk fun _ : Fin 1 => q : SymmetricProductSpace S 1)))
  choose s hs hsg hFs using hF
  -- charts around the points of a tuple and the zeros
  set Good : ℂ → Chart S → Prop := fun z φ =>
    z ∈ pointsIn (diskExtension u) φ ∧ (Z : Set S) ⊆ φ.1.source with hGood
  have hdom : ∀ z φ, Good z φ → ∀ q ∈ Z,
      z ∈ chartDomain (diskExtension u) (fun _ => mk fun _ : Fin 1 => q) φ := fun z φ h q hq =>
    ⟨h.1, fun x hx => by
      obtain ⟨i, rfl⟩ := mem_points_mk.1 hx
      exact h.2 hq⟩
  have hex : ∀ z, ∃ φ, Good z φ := fun z => by
    obtain ⟨φ, hφ, h⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
      (n := ω) (M := S) (F := {x | x ∈ points (diskExtension u z)} ∪ Z)
      ((Multiset.finite_toSet _).union Z.finite_toSet)
    exact ⟨⟨φ, hφ⟩, fun x hx => h (Or.inl hx), fun x hx => h (Or.inr hx)⟩
  choose i₀ hi₀ using hex
  set U : Chart S → ℂ → ℂ := fun φ z => sH φ z ^ 4 * pointsProd (G φ.1) (diskExtension u z) /
    ∏ q ∈ Z, signedFactor (sgn q) (s q φ z) with hU
  have hden : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ φ, Good z φ →
      ∏ q ∈ Z, signedFactor (sgn q) (s q φ z) ≠ 0 := fun z hz φ h =>
    Finset.prod_ne_zero_iff.2 fun q hq => (map_ne_zero _).2 (hs q φ z hz (hdom z φ h q hq)).2
  have hUeq : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ φ χ, Good z φ → Good z χ → U φ z = U χ z := by
    intro z hz φ χ h h'
    obtain ⟨p, hp⟩ := mk_surjective (diskExtension u z)
    have hmem : ∀ {φ : Chart S}, Good z φ → ∀ k, p k ∈ φ.1.source := fun h k =>
      h.1 _ (hp ▸ mem_points_mk.2 ⟨k, rfl⟩)
    have hsq : ∀ q ∈ Z, signedFactor (sgn q) (s q φ z) = signedFactor (sgn q) (s q χ z) *
        ∏ k, signedFactor (sgn q) (chartSlope φ.1 χ.1 (p k) q) := fun q hq => by
      rw [hsg q φ χ z hz (hdom z φ h q hq) (hdom z χ h' q hq), map_mul, pairSlope, ← hp,
        pairProd_mk, map_prod]
      simp only [Fin.prod_univ_one]
    have hGp : (∏ k, G χ.1 (p k)) * ∏ k, ∏ q ∈ Z, signedFactor (sgn q)
        (chartSlope φ.1 χ.1 (p k) q) = (∏ k, chartSlope φ.1 χ.1 (p k) (p k)) ^ 4 *
          ∏ k, G φ.1 (p k) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ =>
        hGt φ.1 φ.2 χ.1 χ.2 h.2 h'.2 (p k) (hmem h k) (hmem h' k)
    simp only [hU, ← hp, pointsProd_mk]
    rw [hHg φ χ z hz h.1 h'.1, ← hp, pointsProd_mk, Finset.prod_congr rfl hsq,
      Finset.prod_mul_distrib, Finset.prod_comm, mul_pow, mul_assoc, ← hGp]
    have h1 : (∏ k, ∏ q ∈ Z, signedFactor (sgn q) (chartSlope φ.1 χ.1 (p k) q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => Finset.prod_ne_zero_iff.2 fun q hq =>
        (map_ne_zero _).2 (chartSlope_ne_zero φ.2 χ.2 (hmem h k) (hmem h' k) (h.2 hq) (h'.2 hq))
    rw [← mul_assoc, mul_div_mul_right _ _ h1]
  have hUc : ContinuousOn (fun z => U (i₀ z) z) (closedBall 0 1) := by
    intro z hz
    set φ := i₀ z
    have h1 : ContinuousWithinAt (U φ) (closedBall 0 1) z := by
      refine ((((hH φ z hz (hi₀ z).1).1.pow 4).mul (continuousWithinAt_comp_points hu
        φ.1.open_source (continuousOn_pointsProd φ.1.open_source
          (hG φ.1 φ.2 (hi₀ z).2).1) hz (hi₀ z).1)).div
          (tendsto_finsetProd _ fun q hq => ((continuous_signedFactor _).continuousAt.tendsto.comp
            (hs q φ z hz (hdom z φ (hi₀ z) q hq)).1)) (hden z hz φ (hi₀ z)))
    refine h1.congr_of_eventuallyEq ?_ rfl
    filter_upwards [eventually_mem_nhdsWithin, pointsIn_mem_nhdsWithin hu φ hz (hi₀ z).1]
      with y hy hyφ
    exact hUeq y hy _ φ (hi₀ y) ⟨hyφ, (hi₀ z).2⟩
  have hU0 : ∀ z ∈ closedBall (0 : ℂ) 1, U (i₀ z) z ≠ 0 := fun z hz => by
    refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (hH _ z hz (hi₀ z).1).2) ?_)
      (hden z hz _ (hi₀ z))
    simp only [pointsProd, ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map, not_exists, not_and]
    exact fun x hx => (hG _ (i₀ z).2 (hi₀ z).2).2.1 x ((hi₀ z).1 x hx)
  refine ⟨fun z => U (i₀ z) z * ∏ q ∈ Z, signedFactor (sgn q) (F q z),
    Index.hasWinding_congr_unit (Index.hasWinding_prod Z fun q hq => hasWinding_signedFactor
      ((hasWindingAt_iff_of_isGlued ⟨s q, hs q, hsg q, hFs q⟩).1 (hf q hq)) (hsgn q hq).1)
      hUc hU0 fun z _ => rfl, fun z hz => ⟨i₀ z, (hi₀ z).1, ?_⟩⟩
  have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  obtain ⟨p, hp⟩ := mk_surjective (diskExtension u z)
  have hFq : ∀ q ∈ Z, signedFactor (sgn q) (F q z) = signedFactor (sgn q) (s q (i₀ z) z) *
      ∏ k, signedFactor (sgn q) ((i₀ z).1 q - (i₀ z).1 (p k)) := fun q hq => by
    rw [hFs q (i₀ z) z hzK (hdom z _ (hi₀ z) q hq), map_mul]
    simp only [resultant, ← hp, pairProd_mk, map_prod, Fin.prod_univ_one]
  have hq : pointsProd (quarticComponent σ (i₀ z).1) (diskExtension u z) =
      pointsProd (G (i₀ z).1) (diskExtension u z) *
        ∏ k, zeroFactor Z sgn (i₀ z).1 (p k) := by
    rw [← hp, pointsProd_mk, pointsProd_mk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk : p k ∈ points (diskExtension u z) := hp ▸ mem_points_mk.2 ⟨k, rfl⟩
    exact ((hG _ (i₀ z).2 (hi₀ z).2).2.2 _ ((hi₀ z).1 _ hk) (huC z hz _ hk)).symm
  show U (i₀ z) z * ∏ q ∈ Z, signedFactor (sgn q) (F q z) = _
  rw [Finset.prod_congr rfl hFq, Finset.prod_mul_distrib, Finset.prod_comm, hq]
  simp only [hU, zeroFactor]
  have := hden z hzK _ (hi₀ z)
  field_simp

/-- **The winding of the field.** -/
theorem four_mul_winding_field {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hV : IsContinuousField V)
    (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0)
    {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u)
    {px py : Fin d → S} (hpx : mk px = x) (hpy : mk py = y) {FH : ℂ → ℂ}
    {sH : Chart S → ℂ → ℂ}
    (hH : ∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sH φ) (closedBall 0 1) c ∧ sH φ c ≠ 0)
    (hHg : ∀ φ ψ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      c ∈ pointsIn (diskExtension u) ψ → sH φ c = sH ψ c *
        pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u c))
    (hFH : ∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      FH c = sH φ c * fieldProd V φ.1 (diskExtension u c))
    {nH : ℤ} (hnH : HasWinding FH nH)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hσa : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ (a k t) = r * velocity (a k) t ^ 4)
    (hψ : ∀ k, Continuous fun t => ψ (b k t))
    (hσb : ∀ k t, ∃ r : ℝ, 0 < r ∧
      σ (b k t) = r * velocity (b k) t ^ 4 * Complex.exp (ψ (b k t) * I))
    (hψX : ∀ i j s t, a i s = b j t →
      ψ (b j t) = 2 * π - 4 * lineAngle (velocity (a i) s) (velocity (b j) t))
    {f : S → ℤ} (hf : ∀ q ∈ Z, HasWindingAt q u (f q)) :
    4 * nH = ∑ q ∈ Z, sgn q * f q -
      2 * (∑ k, Index.turnTerm a b V (py k) - ∑ k, Index.turnTerm a b V (px k)) := by
  classical
  set C : Set S := (⋃ k, range (a k)) ∪ ⋃ k, range (b k) with hCdef
  have hC : IsClosed C := (isClosed_iUnion_of_finite fun k =>
    (isCompact_range (ha.continuous k)).isClosed).union
      (isClosed_iUnion_of_finite fun k => (isCompact_range (hb.continuous k)).isClosed)
  have hCZ : ∀ q ∈ Z, q ∉ C := by
    rintro q hq (h | h)
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
      obtain ⟨r, hr, e⟩ := hσa k t
      rw [(hzero _).2 hq] at e
      exact (mul_ne_zero (by exact_mod_cast hr.ne') (pow_ne_zero _ (ha.velocity_ne_zero k t))) e.symm
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
      obtain ⟨r, hr, e⟩ := hσb k t
      rw [(hzero _).2 hq] at e
      exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne')
        (pow_ne_zero _ (hb.velocity_ne_zero k t))) (Complex.exp_ne_zero _)) e.symm
  have hball : ∀ t : ℝ, Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hval : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), diskExtension u z = u ⟨z, hz⟩ := fun z hz => by
    rw [diskExtension, dif_pos hz]
  have hcos : ∀ t : ℝ, (Complex.exp (t * I)).re = Real.cos t := Complex.exp_ofReal_mul_I_re
  have huC : ∀ z : ℂ, ‖z‖ = 1 → ∀ x ∈ points (diskExtension u z), x ∈ C := fun z hz x hx => by
    have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [hval z hzK] at hx
    rcases le_total 0 z.re with h | h
    · obtain ⟨p, hp, hpu⟩ := hu.2.2.1 ⟨z, hzK⟩ hz h
      rw [← hpu] at hx
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
      exact Or.inl (mem_iUnion.2 ⟨k, hp k⟩)
    · obtain ⟨p, hp, hpu⟩ := hu.2.2.2 ⟨z, hzK⟩ hz h
      rw [← hpu] at hx
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
      exact Or.inr (mem_iUnion.2 ⟨k, hp k⟩)
  obtain ⟨Hσ, ⟨η₁, η₂, d₁, d₂, e₁, e₂, e⟩, hHσ⟩ :=
    exists_winding_section hH hHg hσ hzero hsgn hC hCZ huC hf
  obtain ⟨θ₁, θ₂, c₁, c₂, h₁, h₂, h⟩ := hnH
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha (u := u) (t₀ := -(π / 2)) (t₁ := π / 2) fun t ht => by
    rw [hval _ (hball t)]
    exact hu.2.2.1 _ (Complex.norm_exp_ofReal_mul_I t)
      (by show 0 ≤ (Complex.exp (t * I)).re; rw [hcos]; exact Real.cos_nonneg_of_mem_Icc ht)
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb (u := u) (t₀ := π / 2) (t₁ := 3 * π / 2)
    fun t ht => by
    rw [hval _ (hball t)]
    exact hu.2.2.2 _ (Complex.norm_exp_ofReal_mul_I t) (by
      show (Complex.exp (t * I)).re ≤ 0
      rw [hcos]; exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  -- the two products differ by a chart-free factor
  have hrel : ∀ t : ℝ, ∀ p : Fin d → S, mk p = diskExtension u (Complex.exp (t * I)) →
      (∀ k, σ (p k) ≠ 0) →
      FH (Complex.exp (t * I)) ^ 4 =
        Hσ (Complex.exp (t * I)) * ∏ k, V (p k) ^ 4 / σ (p k) := fun t p hp hp0 => by
    obtain ⟨φ, hφ, hH'⟩ := hHσ _ (Complex.norm_exp_ofReal_mul_I t)
    rw [hH', hFH φ _ (hball t) hφ, ← hp, fieldProd, pointsProd_mk, pointsProd_mk, mul_pow,
      mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
    rw [component, quarticComponent, mul_pow, mul_assoc, mul_div_cancel₀ _ (hp0 k)]
  have hA := four_mul_increase (ψ := fun _ => 0) ha hV hVa (fun _ => continuous_const)
    (fun k t => by simpa using hσa k t) neg_pi_div_two_le_pi_div_two hva c₁ d₁ h₁ e₁
    fun t _ => hrel t
  have hB := four_mul_increase hb hV hVb hψ hσb pi_div_two_le_three_pi_div_two hvb c₂ d₂ h₂ e₂
    fun t _ => hrel t
  simp only [add_zero] at hA
  have hxu : diskExtension u (-I) = x := by rw [hval _ (by simp)]; exact hu.1 _ rfl
  have hyu : diskExtension u I = y := by rw [hval _ (by simp)]; exact hu.2.1 _ rfl
  have hxa := hva.2 _ (left_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hya := hva.2 _ (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hyb := hvb.2 _ (left_mem_Icc.2 pi_div_two_le_three_pi_div_two)
  have hxb := hvb.2 _ (right_mem_Icc.2 pi_div_two_le_three_pi_div_two)
  rw [HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I, hxu] at hxa
  rw [exp_pi_div_two_mul_I', hyu] at hya hyb
  rw [exp_three_pi_div_two_mul_I, hxu] at hxb
  have hCx := angles_at_corner ha hb hab hVa hVb hψX hxa hxb hpx
  have hCy := angles_at_corner ha hb hab hVa hVb hψX hya hyb hpy
  have key : 2 * π * ((4 * nH : ℤ) : ℝ) = 2 * π * ((∑ q ∈ Z, sgn q * f q -
      2 * (∑ k, Index.turnTerm a b V (py k) - ∑ k, Index.turnTerm a b V (px k)) : ℤ) : ℝ) := by
    push_cast at e ⊢
    linarith
  exact_mod_cast mul_left_cancel₀ (by positivity) key

end IND

end FloerAnalysis
