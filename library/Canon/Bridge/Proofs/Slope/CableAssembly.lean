import Canon.Bridge.Proofs.Slope.CableAnnulus
import Canon.Bridge.Proofs.Slope.CableDegrees

/-!
# The slope conjectures under cabling from surfaces in the cable exterior

A transfer of essential surfaces from the exterior of a knot to that of its cable, multiplying the
slope by `q ^ 2`, gives both slope conjectures for the cable from those for the knot and the two
degree quasi-polynomials, with the cabling annulus for the other branches.

## Main results

* `QuadraticQuasiPolynomial.coeff_eq_of_eventually_eval_eq`.
* `Knot.IsCable.satisfiesSlopeConjecture_of_transfer`.
* `Knot.IsCable.hasDegreeSurfaces_of_transfer`.
-/

noncomputable section

open scoped Manifold
open Filter

namespace QuadraticQuasiPolynomial

/-- Quasi-polynomials with the same values for large colours have the same slopes and linear
terms. -/
theorem coeff_eq_of_eventually_eval_eq {P Q : QuadraticQuasiPolynomial}
    (h : ∀ᶠ n in atTop, P.eval n = Q.eval n) (n : ℕ) : P.a n = Q.a n ∧ P.b n = Q.b n := by
  obtain ⟨s, hs, hPa, hPb, hPc⟩ := P.exists_period
  obtain ⟨t, ht, hQa, hQb, hQc⟩ := Q.exists_period
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have key : ∀ k : ℕ, N ≤ k → (P.a n - Q.a n) * ((n + k * t * s : ℕ) : ℚ) ^ 2 +
      (P.b n - Q.b n) * (n + k * t * s : ℕ) + (P.c n - Q.c n) = 0 := by
    intro k hk
    have hle : N ≤ n + k * t * s := by
      have : k * 1 * 1 ≤ k * t * s := Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hs
      omega
    have := hN _ hle
    simp only [eval] at this
    have ea : P.a (n + k * t * s) = P.a n := by simpa using hPa.nat_mul (k * t) n
    have eb : P.b (n + k * t * s) = P.b n := by simpa using hPb.nat_mul (k * t) n
    have ec : P.c (n + k * t * s) = P.c n := by simpa using hPc.nat_mul (k * t) n
    have fa : Q.a (n + k * t * s) = Q.a n := by
      simpa [show n + k * s * t = n + k * t * s by ring] using hQa.nat_mul (k * s) n
    have fb : Q.b (n + k * t * s) = Q.b n := by
      simpa [show n + k * s * t = n + k * t * s by ring] using hQb.nat_mul (k * s) n
    have fc : Q.c (n + k * t * s) = Q.c n := by
      simpa [show n + k * s * t = n + k * t * s by ring] using hQc.nat_mul (k * s) n
    rw [ea, eb, ec, fa, fb, fc] at this
    linear_combination this
  have h0 := key N le_rfl
  have h1 := key (N + 1) (by omega)
  have h2 := key (N + 2) (by omega)
  push_cast at h0 h1 h2
  have hts : (t : ℚ) * s ≠ 0 := by positivity
  have ha : P.a n - Q.a n = 0 := by
    have : (P.a n - Q.a n) * (2 * ((t : ℚ) * s) ^ 2) = 0 := by
      linear_combination h0 - 2 * h1 + h2
    simpa [hts] using this
  rw [ha, zero_mul, zero_add] at h0 h1
  have hb : (P.b n - Q.b n) * ((t : ℚ) * s) = 0 := by linear_combination h1 - h0
  exact ⟨sub_eq_zero.1 ha, sub_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right hts)⟩

end QuadraticQuasiPolynomial

namespace Diagram.PD.IsDiagramOfSphere

variable {D : PD} {o : D.Orientation}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The slopes of the unreduced degrees are those of the branches of the highest degree. -/
theorem degreeSlopes_eq_range (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) :
    Slope.degreeSlopes D o = Set.range fun n : ℕ => ((4 * P.a n : ℚ) : ℝ) := by
  refine Eq.trans ?_ (hD.jonesSlopes_eq_range hP)
  refine Eq.trans ?_ (Slope.clusterSlopes_maxQDegree_coloredJones D o fun n hn =>
    LinkPoly.coloredJones_ne_zero_of_knot D o hD.card_component hn)
  simp only [Slope.degreeSlopes, Slope.clusterSlopes, div_mul_eq_mul_div]

/-- The slopes of the unreduced degrees are those of the branches of the lowest degree. -/
theorem lowerDegreeSlopes_eq_range (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) :
    Slope.lowerDegreeSlopes D o = Set.range fun n : ℕ => ((4 * P.a n : ℚ) : ℝ) := by
  refine Eq.trans ?_ (hD.lowerJonesSlopes_eq_range hP)
  refine Eq.trans ?_ (Slope.clusterSlopes_minQDegree_coloredJones D o fun n hn =>
    LinkPoly.coloredJones_ne_zero_of_knot D o hD.card_component hn)
  simp only [Slope.lowerDegreeSlopes, Slope.clusterSlopes, div_mul_eq_mul_div]

end Diagram.PD.IsDiagramOfSphere

namespace Knot

/-- A boundary slope may be written in lowest terms. -/
theorem IsBoundarySlope.num_den
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {a b : ℤ} (h : IsBoundarySlope o K a b) (hb : b ≠ 0) {r : ℚ} (hr : r = (a : ℚ) / b) :
    IsBoundarySlope o K r.num r.den := by
  obtain ⟨-, α, β, hαβ, he, hS⟩ := h
  refine ⟨.inr (Int.natCast_ne_zero.2 r.den_nz), α, β, hαβ, mul_left_cancel₀ hb ?_, hS⟩
  have h1 : (a : ℚ) * r.den = b * r.num := by
    have h' : (r.num : ℚ) / r.den = a / b := r.num_div_den.trans hr
    rw [div_eq_div_iff (Nat.cast_ne_zero.2 r.den_nz) (Int.cast_ne_zero.2 hb)] at h'
    linarith
  have h2 : a * (r.den : ℤ) = b * r.num := by exact_mod_cast h1
  linear_combination (r.den : ℤ) * he - β * h2

variable {K C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}
  (hC : IsCable p q K C) (hq : 1 < |q|) {D E : Diagram.PD} {o : D.Orientation}
  {u : E.Orientation} (hD : D.IsDiagramOfSphere o K) (hE : E.IsDiagramOfSphere u C)
  {P Q : QuadraticQuasiPolynomial}
  (hP : ∀ᶠ n : ℕ in atTop,
    LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n)
  (hQ : ∀ᶠ n : ℕ in atTop,
    LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n)
  (hP2 : P.period ≤ 2) (hQ2 : Q.period ≤ 2)
  (hp : ∀ n : ℕ, (p : ℚ) / q ≠ 4 * P.a n) (hp' : ∀ n : ℕ, (p : ℚ) / q ≠ 4 * Q.a n)

/-- The Jones slopes of a cable are `p q` or `q ^ 2` times those of the knot. -/
theorem IsCable.jonesSlopes_subset (hC : IsCable p q K C) (hq : 1 < |q|)
    (hD : D.IsDiagramOfSphere o K) (hE : E.IsDiagramOfSphere u C) (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n)
    (hP2 : P.period ≤ 2) (hp : ∀ n : ℕ, (p : ℚ) / q ≠ 4 * P.a n) :
    Slope.jonesSlopes E u ⊆
      (fun s : ℝ => (q : ℝ) ^ 2 * s) '' Slope.jonesSlopes D o ∪ {(p : ℝ) * q} := by
  obtain ⟨P', -, hP', hk⟩ := hC.exists_maxQDegree hq hD hE P hP2 hP hp
  rw [hE.jonesSlopes_eq_range hP', hD.jonesSlopes_eq_range hP]
  rintro _ ⟨n, rfl⟩
  rcases hk n with ⟨h, -⟩ | ⟨m, h, -⟩
  · exact .inr (by simp only [h, Set.mem_singleton_iff]; push_cast; rfl)
  · exact .inl ⟨_, ⟨m, rfl⟩, by simp only [h]; push_cast; rfl⟩

/-- The lower Jones slopes of a cable are `p q` or `q ^ 2` times those of the knot. -/
theorem IsCable.lowerJonesSlopes_subset (hC : IsCable p q K C) (hq : 1 < |q|)
    (hD : D.IsDiagramOfSphere o K) (hE : E.IsDiagramOfSphere u C) (hQ : ∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n)
    (hQ2 : Q.period ≤ 2) (hp' : ∀ n : ℕ, (p : ℚ) / q ≠ 4 * Q.a n) :
    Slope.lowerJonesSlopes E u ⊆
      (fun s : ℝ => (q : ℝ) ^ 2 * s) '' Slope.lowerJonesSlopes D o ∪ {(p : ℝ) * q} := by
  obtain ⟨Q', -, hQ', hk⟩ := hC.exists_minQDegree hq hD hE Q hQ2 hQ hp'
  rw [hE.lowerJonesSlopes_eq_range hQ', hD.lowerJonesSlopes_eq_range hQ]
  rintro _ ⟨n, rfl⟩
  rcases hk n with ⟨h, -⟩ | ⟨m, h, -⟩
  · exact .inr (by simp only [h, Set.mem_singleton_iff]; push_cast; rfl)
  · exact .inl ⟨_, ⟨m, rfl⟩, by simp only [h]; push_cast; rfl⟩

include hC hq hD hP hQ hP2 hQ2 hp hp' in
/-- If boundary slopes of a knotted companion pass to the cable multiplied by `q ^ 2`, the slope
conjecture passes to the cable. -/
theorem IsCable.satisfiesSlopeConjecture_of_transfer
    (ht : ¬ K.IsotopicB unknot.toSphere → ∀ r : ℚ, (p : ℚ) / q ≠ r →
      IsBoundarySlope (Manifold.sphereOrientation 3) K r.num r.den →
      IsBoundarySlope (Manifold.sphereOrientation 3) C ((q : ℚ) ^ 2 * r).num
        ((q : ℚ) ^ 2 * r).den)
    (hK : SatisfiesSlopeConjecture K) : SatisfiesSlopeConjecture C := by
  by_cases hu : K.IsotopicB unknot.toSphere
  · exact (hC.slopeConjectures_of_trivial hq hu).1
  intro E' u' hE' x hx
  have hann := hC.exists_isBoundarySlope_annulus hq hu
  have hstep : ∀ r : ℚ, (p : ℚ) / q ≠ r → (r : ℝ) ∈ Slope.degreeSlopes D o ∪
      Slope.lowerDegreeSlopes D o → ∃ a b : ℤ, b ≠ 0 ∧ (((q : ℚ) ^ 2 * r : ℚ) : ℝ) = a / b ∧
        IsBoundarySlope (Manifold.sphereOrientation 3) C a b := by
    intro r hr hmem
    obtain ⟨a, b, hb, hab, hs⟩ := hK D o hD r hmem
    have hab' : r = (a : ℚ) / b := by exact_mod_cast hab
    refine ⟨_, _, Int.natCast_ne_zero.2 (((q : ℚ) ^ 2 * r)).den_nz, ?_,
      ht hu r hr (hs.num_den hb hab')⟩
    have e := congrArg (Rat.cast : ℚ → ℝ) (((q : ℚ) ^ 2 * r)).num_div_den
    push_cast at e ⊢
    exact e.symm
  obtain ⟨P', -, hP', hk⟩ := hC.exists_maxQDegree hq hD hE' P hP2 hP hp
  obtain ⟨Q', -, hQ', hk'⟩ := hC.exists_minQDegree hq hD hE' Q hQ2 hQ hp'
  rcases hx with hx | hx
  · rw [hE'.degreeSlopes_eq_range hP'] at hx
    obtain ⟨n, rfl⟩ := hx
    simp only
    rcases hk n with ⟨h, -⟩ | ⟨m, h, -⟩
    · obtain ⟨a, b, hb, e, hs⟩ := hann
      exact ⟨a, b, hb, by rw [h, e]; push_cast; rfl, hs⟩
    · rw [h]
      exact hstep _ (hp m) (.inl (hD.degreeSlopes_eq_range hP ▸ ⟨m, rfl⟩))
  · rw [hE'.lowerDegreeSlopes_eq_range hQ'] at hx
    obtain ⟨n, rfl⟩ := hx
    simp only
    rcases hk' n with ⟨h, -⟩ | ⟨m, h, -⟩
    · obtain ⟨a, b, hb, e, hs⟩ := hann
      exact ⟨a, b, hb, by rw [h, e]; push_cast; rfl, hs⟩
    · rw [h]
      exact hstep _ (hp' m) (.inr (hD.lowerDegreeSlopes_eq_range hQ ▸ ⟨m, rfl⟩))

include hC hq hD hP hQ hP2 hQ2 hp hp' in
/-- If surfaces of a knotted companion pass to the cable with slope times `q ^ 2` and ratio
`|q| x - (|q| - 1) |p - q r|`, surfaces for every branch pass to the cable. -/
theorem IsCable.hasDegreeSurfaces_of_transfer
    (ht : ¬ K.IsotopicB unknot.toSphere → ∀ r x : ℚ, (p : ℚ) / q ≠ r → HasJonesSurface K r x →
      HasJonesSurface C ((q : ℚ) ^ 2 * r)
        (|(q : ℚ)| * x - (|(q : ℚ)| - 1) * |(p : ℚ) - q * r|))
    (hmax : HasMaxDegreeSurfaces K) (hmin : HasMinDegreeSurfaces K) :
    HasMaxDegreeSurfaces C ∧ HasMinDegreeSurfaces C := by
  by_cases hu : K.IsotopicB unknot.toSphere
  · exact (hC.slopeConjectures_of_trivial hq hu).2
  obtain ⟨R, hR, hRS⟩ := hmax D o hD
  obtain ⟨R', hR', hRS'⟩ := hmin D o hD
  have hann := hC.hasJonesSurface_annulus hq hu
  refine ⟨fun E' u' hE' => ?_, fun E' u' hE' => ?_⟩
  · obtain ⟨P', -, hP', hk⟩ := hC.exists_maxQDegree hq hD hE' P hP2 hP hp
    refine ⟨P', hP', fun n => ?_⟩
    rcases hk n with ⟨h, hb⟩ | ⟨m, h, hb⟩
    · rwa [h, hb, mul_zero]
    · obtain ⟨ea, eb⟩ := QuadraticQuasiPolynomial.coeff_eq_of_eventually_eval_eq
        ((hR.and hP).mono fun k hk => hk.1.symm.trans hk.2) m
      rw [h, hb]
      exact ht hu _ _ (hp m) (ea ▸ eb ▸ hRS m)
  · obtain ⟨Q', -, hQ', hk⟩ := hC.exists_minQDegree hq hD hE' Q hQ2 hQ hp'
    refine ⟨Q', hQ', fun n => ?_⟩
    rcases hk n with ⟨h, hb⟩ | ⟨m, h, hb⟩
    · show HasJonesSurface C _ (-(2 * Q'.b n))
      rwa [h, hb, mul_zero, neg_zero]
    · obtain ⟨ea, eb⟩ := QuadraticQuasiPolynomial.coeff_eq_of_eventually_eval_eq
        ((hR'.and hQ).mono fun k hk => hk.1.symm.trans hk.2) m
      show HasJonesSurface C _ (-(2 * Q'.b n))
      rw [h, ← neg_mul, hb, neg_mul]
      exact ht hu _ _ (hp' m) (ea ▸ eb ▸ hRS' m)

end Knot

end
