/-
The intersection number of two model ends.
-/
import Canon.Lemmas.EmbeddedContact.Index.CylinderPoint
import Canon.Lemmas.EmbeddedContact.Index.Homotopy
import Canon.Lemmas.EmbeddedContact.Index.OrderLog
import Canon.Lemmas.EmbeddedContact.Index.PuncturedDisc
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The intersection number of two model ends

Two surfaces near the cylinder over a closed orbit: one in the cylinder, the other one beside it,
with a coordinate across the cylinder that has `N` simple zeros.

## Main results

* `EmbeddedContact.IsOrbitTube.hasIntersectionNumber_model`: their intersection number, from the
  common points.
-/

open BorderedFloer.Strips.Adjunction (windingModel)
open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- A number other than zero has `m` roots of order `m`. -/
theorem exists_finset_pow_eq {m : ℕ} (hm : m ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    ∃ S : Finset ℂ, S.card = m ∧ ∀ x, x ∈ S ↔ x ^ m = c := by
  have h1 := Complex.isPrimitiveRoot_exp m hm
  refine ⟨(Polynomial.nthRoots m c).toFinset, ?_, fun x => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (h1.nthRoots_nodup hc), h1.card_nthRoots, if_pos]
    exact IsAlgClosed.exists_pow_nat_eq c hm.bot_lt
  · rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hm.bot_lt]

/-- A number other than zero has `|n|` roots of order `n`. -/
theorem exists_finset_zpow_eq {n : ℤ} (hn : n ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    ∃ S : Finset ℂ, S.card = n.natAbs ∧ ∀ x, x ∈ S ↔ x ^ n = c := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using exists_finset_pow_eq (by simpa using hn) hc
  · obtain ⟨S, h1, h2⟩ := exists_finset_pow_eq (m := m) (by simpa using hn) (inv_ne_zero hc)
    refine ⟨S, by simpa using h1, fun x => ?_⟩
    rw [h2, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]

/-- The identity of the plane for `s = 1` and the reflection for `s = -1`. -/
def reflect (s : ℤˣ) : ℂ →L[ℝ] ℂ :=
  if s = 1 then ContinuousLinearMap.id ℝ ℂ else (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem norm_reflect (s : ℤˣ) (z : ℂ) : ‖reflect s z‖ = ‖z‖ := by
  rw [reflect]
  split_ifs
  · rfl
  · exact Complex.norm_conj z

theorem reflect_eq_zero_iff {s : ℤˣ} {z : ℂ} : reflect s z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_reflect, norm_eq_zero]

theorem re_reflect (s : ℤˣ) (z : ℂ) : (reflect s z).re = z.re := by
  rw [reflect]
  split_ifs <;> rfl

theorem im_reflect (s : ℤˣ) (z : ℂ) : (reflect s z).im = (s : ℤ) * z.im := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [reflect]
  · simp [reflect, show (-1 : ℤˣ) ≠ 1 by decide]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {Ψ : ℝ × ℂ → M}

/-- The derivative of a surface given by coordinates along the cylinder. -/
theorem hasMFDerivAt_comp_cylinderPoint (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hΨ1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {f : D → ℂ × ℂ} {L : ℂ →L[ℝ] ℂ × ℂ} {z : D}
    (hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) f z L) (h0 : (f z).1 ≠ 0) (h : ℂ) :
    pairDeriv (fun z => cylinderPoint Ψ (f z)) z h = cylinderDeriv Ψ (f z) (L h) := by
  have h1 := (hasMFDerivAt_cylinderPoint hΨ hΨ1 h0).comp z hf
  rw [pairDeriv_eq_mfderiv (g := fun z => cylinderPoint Ψ (f z)) h1.mdifferentiableAt]
  exact DFunLike.congr_fun h1.mfderiv h

/-- Surfaces with continuous coordinates along the cylinder are continuous. -/
theorem continuousOn_cylinderPoint {X : Type*} [TopologicalSpace X]
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (hΨ1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {f : X → ℂ × ℂ}
    {S : Set X} (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, (f x).1 ≠ 0) :
    ContinuousOn (fun x => cylinderPoint Ψ (f x)) S := fun x hx =>
  (contMDiffAt_cylinderPoint hΨ hΨ1 (h0 x hx)).continuousAt.comp_continuousWithinAt (hf x hx)

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {γ : ℝ → M} {T : ℝ}

/-- The sign of a common point of a surface in the cylinder with another surface. -/
theorem IsOrbitTube.intersectionSign_eq (h : IsOrbitTube α γ T Ψ) {f : D → ℂ × ℂ} {f' : D' → ℂ × ℂ}
    {A : ℂ} (hA : A ≠ 0) {L : ℂ →L[ℝ] ℂ × ℂ} {z : D} {w : D'}
    (hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) f z ((A • ContinuousLinearMap.id ℝ ℂ).prod 0))
    (hf' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) f' w L) (he : f z = f' w) (h1 : (f z).1 ≠ 0)
    (h2 : (f z).2 = 0) :
    intersectionSign α (fun z => cylinderPoint Ψ (f z)) (fun w => cylinderPoint Ψ (f' w)) z w =
      SignType.sign ((L 1).2.re * (L Complex.I).2.im - (L 1).2.im * (L Complex.I).2.re) := by
  have h3 : f z = ((f z).1, 0) := Prod.ext rfl h2
  obtain ⟨r, hr, hvol⟩ := h.exists_volume_cylinderDeriv h1
  have h4 := hvol A (L 1).1 (L 1).2 (L Complex.I).1 (L Complex.I).2
  rw [← h3] at h4
  rw [intersectionSign, hasMFDerivAt_comp_cylinderPoint h.contMDiff h.map_add_one hf h1,
    hasMFDerivAt_comp_cylinderPoint h.contMDiff h.map_add_one hf h1,
    hasMFDerivAt_comp_cylinderPoint h.contMDiff h.map_add_one hf' (he ▸ h1),
    hasMFDerivAt_comp_cylinderPoint h.contMDiff h.map_add_one hf' (he ▸ h1), ← he]
  have e1 : ((A • ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)) 1 = (A, 0) := by simp
  have e2 : ((A • ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)) Complex.I =
    (A * Complex.I, 0) := by simp
  rw [e1, e2]
  refine congrArg (fun s : SignType => (s : ℤ)) ((congrArg SignType.sign h4).trans ?_)
  rw [sign_mul, sign_mul, sign_pos hr, sign_pos (Complex.normSq_pos.2 hA), one_mul, one_mul]

/-- **The intersection number of two model ends**: one in the cylinder over the orbit, the other one
near it, with `N` zeros of the coordinate across the cylinder. -/
theorem IsOrbitTube.hasIntersectionNumber_model [T2Space D] [T2Space D'] [IsManifold 𝓘(ℂ) ω D]
    [IsManifold 𝓘(ℂ) ω D'] (h : IsOrbitTube α γ T Ψ) {ρ δ : ℝ}
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ}) (hδ : 0 < δ) (hδρ : 5 * δ < ρ)
    {φ : D → ℂ} {U : Set D} (hφ : IsPuncturedDisc φ U) {φ' : D' → ℂ} {U' : Set D'}
    (hφ' : IsPuncturedDisc φ' U') {n n' : ℤ} (hn : 0 < n * n') (N : ℕ) (s : ℤˣ) :
    HasIntersectionNumber α (U ×ˢ U') (fun z => cylinderPoint Ψ (φ z ^ n, 0))
      (fun w => cylinderPoint Ψ
        (Complex.exp (-n) * φ' w ^ n', δ * reflect s (windingModel N (2 * φ' w))))
      (s * N * n.natAbs) := by
  let f (z : D) : ℂ × ℂ := (φ z ^ n, 0)
  let f' (w : D') : ℂ × ℂ :=
    (Complex.exp (-n) * φ' w ^ n', δ * reflect s (windingModel N (2 * φ' w)))
  have hφ0 {z : D} (hz : z ∈ U) : φ z ≠ 0 := (hφ.bijOn.mapsTo hz).1
  have hφ0' {w : D'} (hw : w ∈ U') : φ' w ≠ 0 := (hφ'.bijOn.mapsTo hw).1
  have hz0 (w : D') : (f' w).2 = 0 ↔ windingModel N (2 * φ' w) = 0 := by
    simp [f', hδ.ne', reflect_eq_zero_iff]
  -- the common points
  have hcom (r : D × D') (hr : r ∈ U ×ˢ U') : cylinderPoint Ψ (f r.1) = cylinderPoint Ψ (f' r.2) ↔
      windingModel N (2 * φ' r.2) = 0 ∧ φ r.1 ^ n = Complex.exp (-n) * φ' r.2 ^ n' := by
    have h1 : f r.1 ∈ {q : ℂ × ℂ | q.1 ≠ 0 ∧ ‖q.2‖ < ρ} :=
      ⟨zpow_ne_zero _ (hφ0 hr.1), by simpa [f] using (by positivity : 0 < 5 * δ).trans hδρ⟩
    have h2 : f' r.2 ∈ {q : ℂ × ℂ | q.1 ≠ 0 ∧ ‖q.2‖ < ρ} := by
      refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (hφ0' hr.2)), ?_⟩
      have h3 := BorderedFloer.Strips.Adjunction.norm_windingModel_le N (2 * φ' r.2)
      simp only [f', norm_mul, norm_reflect, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      nlinarith
    rw [hinj.eq_iff h1 h2, Prod.ext_iff, and_comm, ← hz0 r.2, eq_comm (a := (f r.1).2)]
  -- their number
  let Z : Set (D × D') := (U ×ˢ U') ∩ {r | cylinderPoint Ψ (f r.1) = cylinderPoint Ψ (f' r.2)}
  have hfin : Z.Finite ∧ Z.ncard = N * n.natAbs := by
    obtain ⟨S', hS', hmem'⟩ : ∃ S : Finset ℂ, S.card = N ∧ ∀ x, x ∈ S ↔ x ^ N = 2 := by
      rcases eq_or_ne N 0 with rfl | hN
      · exact ⟨∅, rfl, fun x => by norm_num⟩
      · exact exists_finset_pow_eq hN two_ne_zero
    have hx0 {x : ℂ} (hx : x ^ N = 2) : x ≠ 0 ∧ ‖(2 * x)⁻¹‖ < 1 := by
      have h1 : 1 < ‖x‖ := by
        by_contra h1
        have h2 := pow_le_one₀ (n := N) (norm_nonneg x) (not_lt.1 h1)
        rw [← norm_pow, hx, Complex.norm_ofNat] at h2
        norm_num at h2
      refine ⟨norm_pos_iff.1 (zero_lt_one.trans h1), ?_⟩
      rw [norm_inv, norm_mul, Complex.norm_ofNat]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hS (x : ℂ) : ∃ S : Finset ℂ, x ≠ 0 → S.card = n.natAbs ∧
        ∀ ζ, ζ ∈ S ↔ ζ ^ n = Complex.exp (-n) * (2 * x)⁻¹ ^ n' := by
      by_cases hx : x = 0
      · exact ⟨∅, fun h => absurd hx h⟩
      · obtain ⟨S, hS⟩ := exists_finset_zpow_eq (left_ne_zero_of_mul hn.ne')
          (mul_ne_zero (Complex.exp_ne_zero (-n)) (zpow_ne_zero n'
            (inv_ne_zero (mul_ne_zero two_ne_zero hx))))
        exact ⟨S, fun _ => hS⟩
    choose S hS using hS
    let t : Finset (Σ _ : ℂ, ℂ) := S'.sigma S
    let j (r : D × D') : Σ _ : ℂ, ℂ := ⟨(2 * φ' r.2)⁻¹, φ r.1⟩
    have hinv (y : ℂ) : (2 * (2 * y)⁻¹)⁻¹ = y := by
      rw [mul_inv, inv_inv, inv_mul_cancel_left₀ two_ne_zero]
    have hj : BijOn j Z t := by
      refine ⟨fun r hr => ?_, fun r hr r' hr' he => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := (hcom r hr.1).1 hr.2
        rw [BorderedFloer.Strips.Adjunction.windingModel_eq_zero_iff] at h1
        refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨(hmem' _).2 h1, ((hS _ (hx0 h1).1).2 _).2 ?_⟩)
        exact h2.trans (by rw [hinv])
      · obtain ⟨h1, h2⟩ := Sigma.mk.inj he
        exact Prod.ext (hφ.bijOn.injOn hr.1.1 hr'.1.1 (eq_of_heq h2))
          (hφ'.bijOn.injOn hr.1.2 hr'.1.2 (mul_left_cancel₀ two_ne_zero (inv_injective h1)))
      · rintro ⟨x, ζ⟩ hx
        obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
        rw [hmem'] at h1
        obtain ⟨hx1, hx2⟩ := hx0 h1
        have hx3 : (2 * x)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hx1)
        have h3 : ζ ^ n = Complex.exp (-n) * (2 * x)⁻¹ ^ n' := ((hS x hx1).2 ζ).1 h2
        obtain ⟨w, hw, hwx⟩ := hφ'.bijOn.surjOn ⟨hx3, hx2⟩
        have hζ : ζ ≠ 0 := by
          rintro rfl
          rw [zero_zpow _ (left_ne_zero_of_mul hn.ne')] at h3
          exact mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ hx3) h3.symm
        have hζ1 : ‖ζ‖ < 1 := by
          have h4 : n * Real.log ‖ζ‖ = -n + n' * Real.log ‖(2 * x)⁻¹‖ := by
            rw [← Real.log_zpow, ← norm_zpow, h3, norm_mul, norm_zpow, Complex.norm_exp,
              Real.log_mul (Real.exp_pos _).ne' (zpow_ne_zero _ (norm_ne_zero_iff.2 hx3)),
              Real.log_exp, Real.log_zpow]
            simp
          have h5 : Real.log ‖(2 * x)⁻¹‖ < 0 := Real.log_neg (norm_pos_iff.2 hx3) hx2
          by_contra h6
          have h7 : 0 ≤ Real.log ‖ζ‖ := Real.log_nonneg (not_lt.1 h6)
          have h8 : (0 : ℝ) < n * n' := by exact_mod_cast hn
          have h9 := congrArg ((n : ℝ) * ·) h4
          nlinarith [mul_neg_of_pos_of_neg h8 h5, mul_nonneg (mul_self_nonneg (n : ℝ)) h7,
            mul_self_nonneg (n : ℝ)]
        obtain ⟨z, hz, hzζ⟩ := hφ.bijOn.surjOn ⟨hζ, hζ1⟩
        refine ⟨(z, w), ⟨⟨hz, hw⟩, (hcom _ ⟨hz, hw⟩).2 ⟨?_, ?_⟩⟩, ?_⟩
        · rw [BorderedFloer.Strips.Adjunction.windingModel_eq_zero_iff, hwx, hinv, h1]
        · rw [hzζ, hwx, h3]
        · simp only [j, hwx, hzζ]
          rw [hinv]
    have hcard : t.card = N * n.natAbs := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun x hx => (hS x (hx0 ((hmem' x).1 hx)).1).1,
        Finset.sum_const, hS', smul_eq_mul]
    exact ⟨Finite.of_finite_image (hj.image_eq ▸ t.finite_toSet) hj.injOn, by
      rw [← hcard, ← ncard_coe_finset, ← hj.image_eq, hj.injOn.ncard_image]⟩
  have hsign (r : D × D') (hr : r ∈ Z) : intersectionSign α (fun z => cylinderPoint Ψ (f z))
      (fun w => cylinderPoint Ψ (f' w)) r.1 r.2 = s := by
    obtain ⟨h1, h2⟩ := (hcom r hr.1).1 hr.2
    obtain ⟨a, ha, hφa⟩ := hφ.exists_hasMFDerivAt hr.1.1
    obtain ⟨b, hb, hφb⟩ := hφ'.exists_hasMFDerivAt hr.1.2
    obtain ⟨-, -, c, hc, hwc⟩ :=
      BorderedFloer.Strips.Adjunction.exists_hasDerivAt_windingModel h1
    have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 (left_ne_zero_of_mul hn.ne')
    have e1 : HasFDerivAt (fun x : ℂ => ((x ^ n, 0) : ℂ × ℂ))
        (((n * φ r.1 ^ (n - 1)) • (1 : ℂ →L[ℝ] ℂ)).prod 0) (φ r.1) :=
      (hasDerivAt_zpow n _ (.inl (hφ0 hr.1.1))).complexToReal_fderiv.prodMk (hasFDerivAt_const _ _)
    have e2 : HasFDerivAt (fun y : ℂ => ((Complex.exp (-n) * y ^ n',
        δ * reflect s (windingModel N (2 * y))) : ℂ × ℂ))
        ((Complex.exp (-n) • (n' * φ' r.2 ^ (n' - 1)) • (1 : ℂ →L[ℝ] ℂ)).prod
          ((δ : ℂ) • (reflect s).comp ((c * 2) • (1 : ℂ →L[ℝ] ℂ)))) (φ' r.2) := by
      have h3 : HasDerivAt (fun y => windingModel N (2 * y)) (c * 2) (φ' r.2) := by
        have h4 : HasDerivAt (fun y : ℂ => 2 * y) 2 (φ' r.2) := by
          simpa using (hasDerivAt_id (φ' r.2)).const_mul (2 : ℂ)
        exact hwc.comp (φ' r.2) h4
      exact ((hasDerivAt_zpow n' _ (.inl (hφ0' hr.1.2))).complexToReal_fderiv.const_mul _).prodMk
        (((reflect s).hasFDerivAt.comp _ h3.complexToReal_fderiv).const_mul _)
    have e3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) f r.1
        ((((n * φ r.1 ^ (n - 1)) * a) • ContinuousLinearMap.id ℝ ℂ).prod 0) := by
      refine (e1.hasMFDerivAt.comp r.1 hφa).congr_mfderiv (ContinuousLinearMap.ext fun x => ?_)
      exact Prod.ext (mul_assoc _ _ _).symm rfl
    have hz := hφ0 hr.1.1
    have e4 := h.intersectionSign_eq (mul_ne_zero (mul_ne_zero hn0 (zpow_ne_zero _ hz)) ha) e3
      (f' := f') (e2.hasMFDerivAt.comp r.2 hφb) (Prod.ext h2 ((hz0 _).2 h1).symm)
      (zpow_ne_zero _ hz) rfl
    refine e4.trans ?_
    have h3 (x : ℂ) : (((((Complex.exp (-n) • (n' * φ' r.2 ^ (n' - 1)) • (1 : ℂ →L[ℝ] ℂ)).prod
        ((δ : ℂ) • (reflect s).comp ((c * 2) • (1 : ℂ →L[ℝ] ℂ)))).comp
          (b • ContinuousLinearMap.id ℝ ℂ)) x).2 : ℂ) = δ * reflect s (c * 2 * (b * x)) := rfl
    have h4 : c * 2 * b ≠ 0 := mul_ne_zero (mul_ne_zero hc two_ne_zero) hb
    have h5 : ((δ * reflect s (c * 2 * (b * 1)) : ℂ).re *
        (δ * reflect s (c * 2 * (b * Complex.I)) : ℂ).im -
        (δ * reflect s (c * 2 * (b * 1)) : ℂ).im *
          (δ * reflect s (c * 2 * (b * Complex.I)) : ℂ).re) =
        (s : ℤ) * (δ ^ 2 * Complex.normSq (c * 2 * b)) := by
      rw [mul_one, ← mul_assoc (c * 2) b Complex.I]
      generalize c * 2 * b = x
      simp only [Complex.ofReal_re, Complex.ofReal_im, re_reflect, im_reflect, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
      ring
    refine (congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ)) h5).trans ?_
    have h6 : 0 < δ ^ 2 * Complex.normSq (c * 2 * b) :=
      mul_pos (pow_pos hδ 2) (Complex.normSq_pos.2 h4)
    rw [sign_mul, sign_pos h6]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hnum : intersectionCount α (fun z => cylinderPoint Ψ (f z)) (fun w => cylinderPoint Ψ (f' w))
      (U ×ˢ U') = s * N * n.natAbs := by
    rw [intersectionCount, finsum_mem_congr rfl hsign, finsum_mem_eq_finite_toFinset_sum _ hfin.1,
      Finset.sum_const, ← ncard_eq_toFinset_card _ hfin.1, hfin.2, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [← hnum]
  refine hasIntersectionNumber_of_transverse (hφ.isOpen.prod hφ'.isOpen) ?_ hfin.1.isCompact
    (fun r hr h0 => ?_) fun r hr h0 => ?_
  · have h1 : ContinuousOn f U := (hφ.contMDiffOn.continuousOn.zpow₀ n fun z hz =>
      .inl (hφ0 hz)).prodMk continuousOn_const
    have h2 : ContinuousOn f' U' := by
      refine (continuousOn_const.mul (hφ'.contMDiffOn.continuousOn.zpow₀ n' fun w hw =>
        .inl (hφ0' hw))).prodMk (continuousOn_const.mul ((reflect s).continuous.comp_continuousOn
          fun w hw => ?_))
      exact (BorderedFloer.Strips.Adjunction.continuousAt_windingModel N
        (mul_ne_zero two_ne_zero (hφ0' hw))).comp_continuousWithinAt (f := fun w => 2 * φ' w)
          (continuousWithinAt_const.mul (hφ'.contMDiffOn.continuousOn w hw))
    have h3 := continuousOn_cylinderPoint h.contMDiff h.map_add_one h1 fun z hz =>
      zpow_ne_zero _ (hφ0 hz)
    have h4 := continuousOn_cylinderPoint h.contMDiff h.map_add_one h2 fun w hw =>
      mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (hφ0' hw))
    exact (h3.comp continuousOn_fst fun r hr => hr.1).prodMk
      (h4.comp continuousOn_snd fun r hr => hr.2)
  · have h1 := (hcom r hr).1 h0
    have h2 := (BorderedFloer.Strips.Adjunction.exists_hasDerivAt_windingModel h1.1).2.1
    have h3 : ContinuousAt (fun w => 2 * φ' w) r.2 :=
      continuousAt_const.mul (hφ'.contMDiffOn.continuousOn.continuousAt
        (hφ'.isOpen.mem_nhds hr.2))
    have hpow (k : ℤ) {x : ℂ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun x : ℂ => x ^ k) x := by
      have h4 : AnalyticAt ℂ (fun x : ℂ => x ^ k) x := analyticAt_id.fun_zpow hx
      exact h4.contDiffAt.restrict_scalars ℝ
    constructor
    · filter_upwards [hφ.isOpen.mem_nhds hr.1] with z hz
      refine (contMDiffAt_cylinderPoint h.contMDiff h.map_add_one
        (zpow_ne_zero n (hφ0 hz) : (f z).1 ≠ 0)).comp z ?_
      have h4 : ContDiffAt ℝ ∞ (fun x : ℂ => ((x ^ n, 0) : ℂ × ℂ)) (φ z) :=
        (hpow n (hφ0 hz)).prodMk contDiffAt_const
      exact h4.contMDiffAt.comp z (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds hz))
    · filter_upwards [hφ'.isOpen.mem_nhds hr.2, h3.eventually h2.eventually_nhds] with w hw hw'
      refine (contMDiffAt_cylinderPoint h.contMDiff h.map_add_one
        (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (hφ0' hw)) : (f' w).1 ≠ 0)).comp w ?_
      have h4 : ContDiffAt ℂ ∞ (fun y => windingModel N (2 * y)) (φ' w) :=
        (Complex.analyticAt_iff_eventually_differentiableAt.2 hw').contDiffAt.comp (φ' w)
          (contDiffAt_const.mul contDiffAt_id)
      have h5 : ContDiffAt ℝ ∞ (fun y : ℂ => ((Complex.exp (-n) * y ^ n',
          δ * reflect s (windingModel N (2 * y))) : ℂ × ℂ)) (φ' w) :=
        (contDiffAt_const.mul (hpow n' (hφ0' hw))).prodMk (contDiffAt_const.mul
          ((reflect s).contDiff.contDiffAt.comp (φ' w) (h4.restrict_scalars ℝ)))
      exact h5.contMDiffAt.comp w (hφ'.contMDiffOn.contMDiffAt (hφ'.isOpen.mem_nhds hw))
  · rw [hsign r ⟨hr, h0⟩]
    exact Int.isUnit_iff.1 s.isUnit |>.elim (by rintro h; simp [h]) (by rintro h; simp [h])

end EmbeddedContact
