/-
The linking signs of the circles over oriented two-bridge links.
-/
import Canon.Bridge.Proofs.Knot.TwoBridgeNecessity
import Canon.Lemmas.Knot.StereoIsotopy
import Canon.Lemmas.TwoBridgeCover.CurveDirection
import Canon.Lemmas.TwoBridgeCover.LevelCircles
import Canon.Lemmas.TwoBridgeCover.OrientationSign

/-!
# Lens spaces tell oriented two-bridge links apart

Over a plat with odd `q` lie, in the sphere of `ℂ²`, the great circles of the indices `j`.  A link
that crosses the equator like the plat directs all of them by one rule.  The degree one lift of a
homeomorphism between two oriented links carries the circles to circles with that rule, so it
keeps the sign of linking of two of them, which determines `q` modulo `2 p`.

## Main results

* `Knot.TwoBridgeCover.IsPlatCover.exists_directed_param`: the direction of the circles.
* `Knot.TwoBridgeCover.eq_and_modEq_two_mul_of_crossesLikePlat`: necessity of the congruence modulo
  `2 p`.
-/

open scoped Manifold Real Topology
open Metric Set Function Filter Canon Canon.PlatModel
open Manifold3

noncomputable section

namespace Knot.TwoBridgeCover

/-- The unit sphere of `ℂ²`. -/
private abbrev 𝕊 : Type := ↥(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev 𝕊₃ : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- An inverse of `q` modulo `2 p`, congruent to every inverse of `q` modulo `p`. -/
theorem exists_inverse_two_mul {p : ℕ} {q m : ℤ} (hq : Odd q) (hpq : IsCoprime (p : ℤ) q)
    (hm : m * q ≡ 1 [ZMOD p]) :
    ∃ m₁ : ℤ, m₁ * q ≡ 1 [ZMOD 2 * p] ∧ Odd m₁ ∧ IsCoprime (p : ℤ) m₁ ∧
      m₁ ≡ m [ZMOD p] := by
  obtain ⟨c, rfl⟩ := hq
  obtain ⟨a, b, hab⟩ : IsCoprime (2 * (p : ℤ)) (2 * c + 1) :=
    IsCoprime.mul_left ⟨-c, 1, by ring⟩ hpq
  have h2 : b * (2 * c + 1) ≡ 1 [ZMOD 2 * p] := Int.modEq_iff_dvd.2 ⟨a, by linarith⟩
  refine ⟨b, h2, ?_, ⟨a * 2, 2 * c + 1, by linarith⟩, ?_⟩
  · by_contra h
    obtain ⟨d, rfl⟩ := Int.not_odd_iff_even.1 h
    obtain ⟨e, he⟩ := Int.modEq_iff_dvd.1 h2
    have : (2 : ℤ) ∣ 1 := ⟨p * e + d * (2 * c + 1), by linarith⟩
    omega
  · have hp : b * (2 * c + 1) ≡ 1 [ZMOD p] := h2.of_dvd ⟨2, by ring⟩
    calc b = b * 1 := (mul_one b).symm
      _ ≡ b * (m * (2 * c + 1)) [ZMOD p] := hm.symm.mul_left b
      _ = m * (b * (2 * c + 1)) := by ring
      _ ≡ m * 1 [ZMOD p] := hp.mul_left m
      _ = m := mul_one m

/-- The generators of the deck group as half rotations. -/
theorem rot_eq_halfRot {p : ℕ} {m m₁ : ℤ} (hp : 0 < p) (h : m₁ ≡ m [ZMOD p]) (i : ℤ) :
    ComplexSphere.rot (Circle.exp (2 * π / p) ^ i) (Circle.exp (2 * π / p) ^ (m * i)) =
      halfRot p m₁ (2 * i) := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.1 h
  rw [halfRot, ← exp_pi_div_zpow_two_mul, ← exp_pi_div_zpow_two_mul, hc,
    show 2 * ((m₁ + p * c) * i) = m₁ * (2 * i) + ((2 * p : ℕ) : ℤ) * (c * i) by push_cast; ring,
    zpow_add, zpow_mul _ ((2 * p : ℕ) : ℤ), zpow_natCast,
    (isPrimitiveRoot_exp_pi_div hp).pow_eq_one, one_zpow, mul_one]

/-- Powers of half rotations. -/
theorem halfRot_pow_apply (p : ℕ) (m i : ℤ) (k : ℕ) (x : 𝕊) :
    (halfRot p m i ^ k) x = halfRot p m (k * i) x := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, halfRot_zero]
    rfl
  | succ k ih =>
    rw [pow_succ', show (halfRot p m i * halfRot p m i ^ k) x =
        halfRot p m i ((halfRot p m i ^ k) x) from rfl, ih, halfRot_halfRot,
      show i + (k : ℤ) * i = ((k + 1 : ℕ) : ℤ) * i by push_cast; ring]

variable {p : ℕ} {q m : ℤ} {Ψ : LensSpace p m → 𝕊₃} {B : Set 𝕊₃}

/-- The translation of the torus map of a plat covering has sign `± 1` in its first entry, which
gives the sign of the first coordinate over the diagonal of every circle. -/
theorem IsPlatCover.exists_sign (hp : 0 < p) (hc : IsPlatCover q m Ψ B) {m₁ : ℤ}
    (hm₁ : m₁ * q ≡ 1 [ZMOD 2 * p]) :
    ∃ σ : ℝ, ∀ j : ℤ,
      (Ψ (LensSpace.mk p m (levelLoop p m₁ j (Circle.exp (π / 4))))).1 2 = 0 ∧
        0 < σ * (Ψ (LensSpace.mk p m (levelLoop p m₁ j (Circle.exp (π / 4))))).1 0 := by
  obtain ⟨s, s', ht⟩ := hc.torus
  have h2 : (√2 / 2 : ℝ) ^ 2 + (√2 / 2) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num
  -- the sign
  have hs : (s : ℂ).im = 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Circle, (i : ℂ) = Complex.I :=
      ⟨⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩, rfl⟩
    let x : 𝕊 := ComplexSphere.mk ((√2 / 2 : ℝ) * (i : ℂ)) ((√2 / 2 : ℝ) : ℂ) (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact h2)
    have hx0 : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = √2 / 2 := by
      show ‖((√2 / 2 : ℝ) : ℂ) * (i : ℂ)‖ = _
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hx1 : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = √2 / 2 := by
      show ‖((√2 / 2 : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have e1 := ht x 1 i (by rw [hx0, hx1]) (by rw [hx0]; rfl)
      (by rw [hx1, Circle.coe_one, mul_one]; rfl)
    have e2 := ht (conjBoth x) 1 i⁻¹
      (by rw [conjBoth_zero, conjBoth_one, RCLike.norm_conj, RCLike.norm_conj, hx0, hx1])
      (by rw [conjBoth_zero, RCLike.norm_conj, hx0, Circle.coe_inv_eq_conj,
        show (x : EuclideanSpace ℂ (Fin 2)) 0 = ((√2 / 2 : ℝ) : ℂ) * (i : ℂ) from rfl, map_mul,
        Complex.conj_ofReal])
      (by rw [conjBoth_one, RCLike.norm_conj, hx1, Circle.coe_one, mul_one,
        show (x : EuclideanSpace ℂ (Fin 2)) 1 = ((√2 / 2 : ℝ) : ℂ) from rfl, Complex.conj_ofReal])
    rw [(hc.eq_iff (conjBoth x) x).2 (Or.inr (by rw [conjBoth_conjBoth]))] at e2
    have e := equator_injective (e1.symm.trans e2)
    simp only [one_zpow, mul_one, one_pow, pillow_eq_iff, Prod.mk.injEq] at e
    rcases e with ⟨e, -⟩ | ⟨e, -⟩
    · have h := congrArg (fun z : Circle => (z : ℂ)) (mul_left_cancel e)
      simp [hi] at h
      exact absurd (congrArg Complex.im h) (by norm_num)
    · rw [mul_inv] at e
      have h := congrArg (fun z : Circle => (z : ℂ).im) (mul_right_cancel e)
      simp only [circle_inv_im] at h
      linarith
  have hre : (s : ℂ).re ≠ 0 := fun h => Circle.coe_ne_zero s (Complex.ext h hs)
  refine ⟨(s : ℂ).re, fun j => ?_⟩
  set η := Circle.exp (π / p)
  set x := levelLoop p m₁ j (Circle.exp (π / 4))
  have hre45 : ((Circle.exp (π / 4) : Circle) : ℂ).re = √2 / 2 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  have him45 : ((Circle.exp (π / 4) : Circle) : ℂ).im = √2 / 2 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
  have hx0 : (x : EuclideanSpace ℂ (Fin 2)) 0 = (η ^ j : Circle) * ((√2 / 2 : ℝ) : ℂ) := by
    rw [← hre45]; rfl
  have hx1 : (x : EuclideanSpace ℂ (Fin 2)) 1 = (η ^ (m₁ * j) : Circle) * ((√2 / 2 : ℝ) : ℂ) := by
    rw [← him45]; rfl
  have hnorm : ∀ i, ‖(x : EuclideanSpace ℂ (Fin 2)) i‖ = √2 / 2 :=
    Fin.forall_fin_two.2 ⟨by rw [hx0, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)],
      by rw [hx1, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]⟩
  have hv : (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) * (η ^ j : Circle) =
      (x : EuclideanSpace ℂ (Fin 2)) 0 := by
    rw [hnorm, hx0, mul_comm]
  have hu : (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) * (η ^ (m₁ * j) : Circle) =
      (x : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [hnorm, hx1, mul_comm]
  rw [ht x _ _ (by rw [hnorm, hnorm]) hv hu]
  have h1 : η ^ j * (η ^ (m₁ * j)) ^ (-q) = 1 := by
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hm₁
    rw [← zpow_mul, ← zpow_add, show j + m₁ * j * -q = ((2 * p : ℕ) : ℤ) * (c * j) by
      push_cast; linear_combination j * hc, zpow_mul, zpow_natCast,
      (isPrimitiveRoot_exp_pi_div hp).pow_eq_one, one_zpow]
  rw [h1, mul_one]
  refine ⟨by simp [equator], ?_⟩
  have hpos : 0 < ‖pillowVec s (s' * (η ^ (m₁ * j)) ^ p)‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (pillowVec_ne_zero _ _))
  simp only [equator, coe_pillow, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul]
  rw [show pillowVec s (s' * (η ^ (m₁ * j)) ^ p) 0 = (s : ℂ).re from rfl]
  nlinarith [mul_pos hpos (mul_self_pos.2 hre)]

/-- **The direction of the circles over an oriented plat.**  If the link `h ∘ K` lies on the
branch set of a plat covering with odd `q` and crosses the equator like a plat, then each circle
over it follows one component, in a sense that is the same for all circles. -/
theorem IsPlatCover.exists_directed_param (hp : 0 < p) (hc : IsPlatCover q m Ψ B) {m₁ : ℤ}
    (hm₁ : m₁ * q ≡ 1 [ZMOD 2 * p]) (hodd : Odd m₁) (hpm : IsCoprime (p : ℤ) m₁)
    (hmm : m₁ ≡ m [ZMOD p]) {n : ℕ} {K : Link (𝓡 3) 𝕊₃ n} (h : 𝕊₃ ≃ₜ 𝕊₃)
    (hB : h '' K.carrier = B) (hK : CrossesLikePlat fun i t => h (K i t)) :
    ∃ σ : ℝ, ∀ j : ℤ, ∃ (i : Fin n) (A : ℝ → ℝ), Continuous A ∧ (StrictMono fun t => σ * A t) ∧
      ∀ t, Ψ (LensSpace.mk p m (levelLoop p m₁ j (Circle.exp t))) = h (K i (A t)) := by
  obtain ⟨σ, hσ⟩ := hc.exists_sign hp hm₁
  refine ⟨σ, fun j => ?_⟩
  set c : ℝ → 𝕊₃ := fun t => Ψ (LensSpace.mk p m (levelLoop p m₁ j (Circle.exp t)))
  have hcc : Continuous c := hc.proj.continuous.comp
    ((levelLoop p m₁ j).continuous.comp Circle.exp.continuous)
  obtain ⟨i, hi⟩ : ∃ i, range (fun t => h.symm (c t)) ⊆ range (K i) :=
    K.exists_subset_range_of_subset_carrier (isPreconnected_range (h.symm.continuous.comp hcc))
      (range_nonempty _) (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨y, hy, e⟩ : c t ∈ h '' K.carrier :=
          hB ▸ (hc.mem_iff _).2 (mk_conjBoth_levelLoop hp hmm j _)
        show h.symm (c t) ∈ _
        rwa [← e, h.symm_apply_apply])
  obtain ⟨A, hA, hcA⟩ := exists_continuous_param (h.symm.continuous.comp hcc)
    (K.contMDiff i).continuous (K.periodic i) (fun s t e => (K.injective e).2) hi
  have hcA' : ∀ t, c t = h (K i (A t)) := fun t => by rw [← hcA]; simp
  refine ⟨i, A, hA, strictMono_mul_of_crossesLikePlat (i := i) hK hA Real.pi_pos
    (fun x y hxy hlt e => ?_) (t₀ := π / 4) ?_ ?_ ?_, hcA'⟩
  · have he : c x = c y := by rw [hcA', hcA', e]
    have hmk : LensSpace.mk p m (levelLoop p m₁ j (Circle.exp x)) =
        LensSpace.mk p m (levelLoop p m₁ j (Circle.exp y)) := by
      rcases (hc.eq_iff _ _).1 he with h' | h'
      · exact h'.symm
      · exact (h'.trans (mk_conjBoth_levelLoop hp hmm j _)).symm
    obtain ⟨l, hl⟩ := eq_or_eq_mul_exp_pi_of_mk_eq hp hodd hpm hmm hmk
    rw [← Circle.exp_intCast_mul, ← Circle.exp_add, Circle.exp_eq_exp] at hl
    obtain ⟨N, hN⟩ := hl
    have h0 : ((l + 2 * N : ℤ) : ℝ) * π = y - x := by push_cast; linarith
    have h1 : (0 : ℤ) < l + 2 * N := by
      have : (0 : ℝ) < ((l + 2 * N : ℤ) : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have h3 : (1 : ℝ) ≤ ((l + 2 * N : ℤ) : ℝ) := by exact_mod_cast h1
    nlinarith [Real.pi_pos]
  · rw [← hcA']
    exact (hσ j).1
  · rw [← hcA']
    exact (hσ j).2
  · filter_upwards [Ioo_mem_nhdsGT (show π / 4 < π / 2 by linarith [Real.pi_pos])] with t ht
    rw [← hcA']
    refine hc.upper _ ?_
    simp only [levelLoop, greatLoop_zero, greatLoop_one, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hp' := Real.pi_pos
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2.le⟩),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : (0 : ℝ) ≤ π / 4)
      (by linarith [ht.2] : t ≤ π) ht.1.le
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π / 2) ≤ π / 4) ht.2.le
      ht.1.le
    rw [Real.cos_pi_div_four] at hcos
    rw [Real.sin_pi_div_four] at hsin
    linarith

/-- A homeomorphism that carries one great circle into another acts on it by a map of the
circle. -/
theorem exists_circleMap_of_mapsTo (H : C(𝕊, 𝕊)) {a b : C(Circle, 𝕊)} (hb : Injective b)
    (h : ∀ u, H (a u) ∈ range b) : ∃ f : C(Circle, Circle), ∀ u, H (a u) = b (f u) := by
  choose f hf using h
  refine ⟨⟨f, ?_⟩, fun u => (hf u).symm⟩
  rw [(b.continuous.isClosedEmbedding hb).isInducing.continuous_iff,
    show (b : Circle → 𝕊) ∘ f = H ∘ a from funext hf]
  exact H.continuous.comp a.continuous

/-- **Linking signs of plat coverings.**  If a homeomorphism homotopic to the identity carries an
oriented link that crosses the equator like a plat on the branch set of one plat covering with
odd `q` onto such a link for another with odd `q'`, then `q' ≡ q` or `q q' ≡ 1` modulo `2 p`. -/
theorem modEq_two_mul_of_isPlatCover (hp : 0 < p) (hq : Odd q) (hc : IsPlatCover q m Ψ B)
    {q' m' : ℤ} {Ψ' : LensSpace p m' → 𝕊₃} {B' : Set 𝕊₃} (hq' : Odd q')
    (hc' : IsPlatCover q' m' Ψ' B') {G : 𝕊₃ ≃ₜ 𝕊₃}
    (hG : (G : C(𝕊₃, 𝕊₃)).Homotopic (ContinuousMap.id _)) (hGB : G '' B = B')
    (φ : LensSpace p m ≃ₜ LensSpace p m') (hφ : ∀ e, Ψ' (φ e) = G (Ψ e))
    {n : ℕ} {K K' : Link (𝓡 3) 𝕊₃ n} (h h' : 𝕊₃ ≃ₜ 𝕊₃) (hB : h '' K.carrier = B)
    (hB' : h' '' K'.carrier = B') (hK : CrossesLikePlat fun i t => h (K i t))
    (hK' : CrossesLikePlat fun i t => h' (K' i t)) (τ : Fin n → Fin n) (θ : Fin n → ℝ ≃o ℝ)
    (hGK : ∀ i t, G (h (K i t)) = h' (K' (τ i) (θ i t))) :
    q' ≡ q [ZMOD 2 * p] ∨ q * q' ≡ 1 [ZMOD 2 * p] := by
  rcases Nat.lt_or_ge p 2 with hp2 | hp2
  · obtain rfl : p = 1 := by omega
    obtain ⟨a, rfl⟩ := hq
    obtain ⟨b, rfl⟩ := hq'
    exact Or.inl (Int.modEq_iff_dvd.2 ⟨a - b, by push_cast; ring⟩)
  have hpq : ∀ {q m : ℤ}, m * q ≡ 1 [ZMOD p] → IsCoprime (p : ℤ) q := fun {q m} e => by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 e
    exact ⟨t, m, by linarith⟩
  obtain ⟨m₁, hm₁, hodd, hpm, hmm⟩ := exists_inverse_two_mul hq (hpq hc.modEq) hc.modEq
  obtain ⟨m₂, hm₂, hodd', hpm', hmm'⟩ := exists_inverse_two_mul hq' (hpq hc'.modEq) hc'.modEq
  obtain ⟨H, k, hH, hrot, hdeg, ⟨i₀, hconj⟩, hk⟩ := exists_lift hp hc hc' hG hGB φ hφ
  -- the circles go to circles
  have hconj' : ∀ x, H (conjBoth x) = halfRot p m₂ (2 * i₀) (conjBoth (H x)) := fun x => by
    rw [hconj, rot_eq_halfRot hp hmm']
  have hrot' : ∀ x, H (halfRot p m₁ 2 x) = halfRot p m₂ (2 * k) (H x) := fun x => by
    have h2 : ∀ {m m₁ : ℤ}, m₁ ≡ m [ZMOD p] →
        ComplexSphere.rot (Circle.exp (2 * π / p)) (Circle.exp (2 * π / p) ^ m) =
          halfRot p m₁ 2 := fun {m m₁} e => by
      have := rot_eq_halfRot hp e 1
      rwa [zpow_one, mul_one, mul_one] at this
    have := hrot x
    rwa [h2 hmm, h2 hmm', halfRot_pow_apply, mul_comm (k : ℤ) 2] at this
  have hiff₀ : ∀ x, H x ∈ range (levelLoop p m₂ i₀) ↔ x ∈ range (levelLoop p m₁ 0) := fun x => by
    rw [mem_range_levelLoop_iff, mem_range_levelLoop_iff, ← hconj', H.injective.eq_iff, mul_zero,
      halfRot_zero]
  have hiff₁ : ∀ x, H x ∈ range (levelLoop p m₂ (k + i₀)) ↔ x ∈ range (levelLoop p m₁ 1) :=
    fun x => by
      rw [mem_range_levelLoop_iff, mem_range_levelLoop_iff, mul_add, ← halfRot_halfRot, ← hconj',
        ← hrot', H.injective.eq_iff, mul_one]
  obtain ⟨b₀, hb₀⟩ := exists_circleMap_of_mapsTo (H : C(𝕊, 𝕊)) (a := levelLoop p m₁ 0)
    (b := levelLoop p m₂ i₀) (greatLoop_injective _ _) fun u => (hiff₀ _).2 ⟨u, rfl⟩
  obtain ⟨b₁, hb₁⟩ := exists_circleMap_of_mapsTo (H : C(𝕊, 𝕊)) (a := levelLoop p m₁ 1)
    (b := levelLoop p m₂ (k + i₀)) (greatLoop_injective _ _) fun u => (hiff₁ _).2 ⟨u, rfl⟩
  -- the degrees on the circles
  obtain ⟨σ, hσ⟩ := hc.exists_directed_param hp hm₁ hodd hpm hmm h hB hK
  obtain ⟨σ', hσ'⟩ := hc'.exists_directed_param hp hm₂ hodd' hpm' hmm' h' hB' hK'
  have hsign : ∀ {j j' : ℤ} {f : C(Circle, Circle)},
      (∀ u, H (levelLoop p m₁ j u) = levelLoop p m₂ j' (f u)) →
        0 < σ * σ' * (Circle.degree f : ℝ) := by
    intro j j' f hf
    obtain ⟨i, A, hA, hAm, hcA⟩ := hσ j
    obtain ⟨i', A', hA', hA'm, hcA'⟩ := hσ' j'
    obtain ⟨F, hF⟩ := Circle.exists_lift f
    refine mul_degree_pos_of_strictMono hAm hA'm (θ i).strictMono (θ i).continuous hA hA'
      F.continuous hF fun t => ?_
    have e := hH (levelLoop p m₁ j (Circle.exp t))
    rw [hf, hcA, hGK, ← hF, hcA'] at e
    obtain ⟨-, N, hN⟩ := K'.injective (h'.injective e)
    exact Circle.exp_eq_exp.2 ⟨-N, by push_cast; linarith⟩
  have hd₀ := hsign hb₀
  have hd₁ := hsign hb₁
  have hdd : 0 < (Circle.degree b₀ : ℝ) * Circle.degree b₁ := by
    rcases le_or_gt 0 (σ * σ') with hs | hs
    · exact mul_pos (pos_of_mul_pos_right hd₀ hs) (pos_of_mul_pos_right hd₁ hs)
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right hd₀ hs.le)
        (neg_of_mul_pos_right hd₁ hs.le)
  -- the exponent
  have hndvd : ∀ {z : ℤ}, IsCoprime (p : ℤ) z → ¬(p : ℤ) ∣ z := fun {z} e hz => by
    have := Int.eq_one_of_dvd_one (by positivity) (e.isUnit_of_dvd' dvd_rfl hz).dvd
    omega
  have him : ∀ {z : ℤ}, ¬(p : ℤ) ∣ z → Real.sin (π * z / p) ≠ 0 := fun {z} hz hsin => by
    obtain ⟨N, hN⟩ := Real.sin_eq_zero_iff.1 hsin
    have : (p : ℝ) ≠ 0 := by positivity
    refine hz ⟨N, ?_⟩
    have h' : (z : ℝ) = p * N := by
      field_simp at hN
      nlinarith [Real.pi_pos]
    exact_mod_cast h'
  have hq'p : IsCoprime (p : ℤ) q' := hpq hc'.modEq
  have hkp : ¬(p : ℤ) ∣ k := by
    intro hdvd
    have hk0 : (k : ℤ) ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.2 hdvd
    rcases hk with ⟨e | e, -⟩ | ⟨e | e, -⟩
    · exact hndvd isCoprime_one_right (Int.modEq_zero_iff_dvd.1 (e.symm.trans hk0))
    · exact hndvd isCoprime_one_right
        (Int.dvd_neg.1 (Int.modEq_zero_iff_dvd.1 (e.symm.trans hk0)))
    · exact hndvd hq'p (Int.modEq_zero_iff_dvd.1 (e.symm.trans hk0))
    · exact hndvd hq'p (Int.dvd_neg.1 (Int.modEq_zero_iff_dvd.1 (e.symm.trans hk0)))
  have hkm : ¬(p : ℤ) ∣ m₂ * k := fun h => hkp (hpm'.dvd_of_dvd_mul_left h)
  set η := Circle.exp (π / p)
  have hc0 : (η ^ i₀)⁻¹ * η ^ ((k : ℤ) + i₀) = η ^ (k : ℤ) := by
    rw [← zpow_neg, ← zpow_add]
    ring_nf
  have hd0 : (η ^ (m₂ * i₀))⁻¹ * η ^ (m₂ * ((k : ℤ) + i₀)) = η ^ (m₂ * k) := by
    rw [← zpow_neg, ← zpow_add]
    ring_nf
  have hpos := pos_mul_im_of_degree_one H hdeg (a := η ^ (1 : ℤ)) (b := η ^ (m₁ * 1))
    (a' := η ^ ((k : ℤ) + i₀)) (b' := η ^ (m₂ * ((k : ℤ) + i₀))) (c := η ^ i₀)
    (d := η ^ (m₂ * i₀)) b₀ b₁
    (fun x => by rw [← levelLoop_index_zero p m₁]; exact hiff₀ x)
    (fun u => by rw [← levelLoop_index_zero p m₁]; exact hb₀ u) hb₁
    (by rw [exp_pi_div_zpow_im]; exact him (hndvd isCoprime_one_right))
    (by rw [exp_pi_div_zpow_im]; exact him (by rw [mul_one]; exact hndvd hpm))
    (by rw [hc0, exp_pi_div_zpow_im]; exact him hkp)
    (by rw [hd0, exp_pi_div_zpow_im]; exact him hkm)
  rw [hc0, hd0, exp_pi_div_zpow_im, exp_pi_div_zpow_im, exp_pi_div_zpow_im, exp_pi_div_zpow_im,
    mul_one, Int.cast_one, mul_one, mul_assoc] at hpos
  replace hpos := pos_of_mul_pos_right hpos hdd.le
  rw [mul_comm] at hpos
  -- from the inverses back to the parameters
  have hmod : ∀ {x y z : ℤ}, x * y ≡ 1 [ZMOD 2 * p] → x ≡ z [ZMOD 2 * p] →
      z * y ≡ 1 [ZMOD 2 * p] := fun e e' => (e'.symm.mul_right _).trans e
  have hmp : ∀ {x y : ℤ}, x ≡ y [ZMOD 2 * p] → x ≡ y [ZMOD p] := fun e => e.of_dvd ⟨2, by ring⟩
  have hcases : ((((k : ℤ) ≡ 1 [ZMOD p] ∨ (k : ℤ) ≡ -1 [ZMOD p]) ∧ m₂ ≡ m₁ [ZMOD p]) ∨
      (((k : ℤ) ≡ m₁ [ZMOD p] ∨ (k : ℤ) ≡ -m₁ [ZMOD p]) ∧ m₁ * m₂ ≡ 1 [ZMOD p])) := by
    rcases hk with ⟨hk1, he⟩ | ⟨hk1, he⟩
    · refine Or.inl ⟨hk1, ?_⟩
      calc m₂ = m₂ * 1 := (mul_one _).symm
        _ ≡ m₂ * (m₁ * q) [ZMOD p] := (hmp hm₁).symm.mul_left _
        _ ≡ m₂ * (m₁ * q') [ZMOD p] := (he.symm.mul_left _).mul_left _
        _ = m₁ * (m₂ * q') := by ring
        _ ≡ m₁ * 1 [ZMOD p] := (hmp hm₂).mul_left _
        _ = m₁ := mul_one _
    · have h1 : q' ≡ m₁ [ZMOD p] := by
        calc q' = 1 * q' := (one_mul _).symm
          _ ≡ m₁ * q * q' [ZMOD p] := (hmp hm₁).symm.mul_right _
          _ = m₁ * (q * q') := by ring
          _ ≡ m₁ * 1 [ZMOD p] := he.mul_left _
          _ = m₁ := mul_one _
      refine Or.inr ⟨hk1.imp (·.trans h1) (·.trans h1.neg), ?_⟩
      rw [mul_comm]
      exact ((h1.symm.mul_left m₂)).trans (hmp hm₂)
  rcases modEq_two_mul_of_linkingSign hp hodd' hcases hpos with e | e
  · refine Or.inl ?_
    calc q' = q' * 1 := (mul_one _).symm
      _ ≡ q' * (m₁ * q) [ZMOD 2 * p] := hm₁.symm.mul_left _
      _ = (m₁ * q') * q := by ring
      _ ≡ 1 * q [ZMOD 2 * p] := (hmod hm₂ e).mul_right _
      _ = q := one_mul _
  · refine Or.inr ?_
    calc q * q' = q * q' * 1 := (mul_one _).symm
      _ ≡ q * q' * (m₁ * m₂) [ZMOD 2 * p] := e.symm.mul_left _
      _ = (m₁ * q) * (m₂ * q') := by ring
      _ ≡ 1 * 1 [ZMOD 2 * p] := hm₁.mul hm₂
      _ = 1 := mul_one _

/-- The shrinking of space, read on the sphere, multiplies the first and the third coordinate of
each point by one positive number. -/
theorem exists_pos_mul_of_shrink {D : 𝕊₃ ≃ₜ 𝕊₃} (hD : ∀ x, D (stereoInv x) = stereoInv (shrink x))
    (hpole : D spherePole = spherePole) (y : 𝕊₃) :
    ∃ c : ℝ, 0 < c ∧ (D y).1 0 = c * y.1 0 ∧ (D y).1 2 = c * y.1 2 := by
  rcases eq_spherePole_or_exists_stereoInv y with rfl | ⟨x, rfl⟩
  · exact ⟨1, one_pos, by rw [hpole, one_mul], by rw [hpole, one_mul]⟩
  · refine ⟨(‖x‖ ^ 2 + 1) / ((‖shrink x‖ ^ 2 + 1) * √2), by positivity, ?_, ?_⟩ <;>
    · rw [hD, stereoInv_apply, stereoInv_apply]
      simp [shrink_apply]
      field_simp

/-- The shrinking of space keeps the rule of crossing. -/
theorem CrossesLikePlat.shrink_comp {n : ℕ} {γ : Fin n → ℝ → 𝕊₃} (hγ : CrossesLikePlat γ)
    {D : 𝕊₃ ≃ₜ 𝕊₃} (hD : ∀ x, D (stereoInv x) = stereoInv (shrink x))
    (hpole : D spherePole = spherePole) : CrossesLikePlat fun i t => D (γ i t) := by
  refine hγ.comp one_ne_zero (fun i t => ?_) fun i t _ => ?_ <;>
    obtain ⟨c, hc, e0, e2⟩ := exists_pos_mul_of_shrink hD hpole (γ i t)
  · rw [e2, sign_mul, sign_pos hc]
  · rw [e0, sign_mul, sign_pos hc]

/-- **Necessity in Schubert's classification of oriented links.**  Let two links be carried by
orientation-preserving homeomorphisms onto the plats of twist words with fractions `q / p` and
`q' / p'`, with odd `q` and `q'`, where they cross the equator like plats.  If they are equivalent
as oriented links then `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `2 p`. -/
theorem eq_and_modEq_two_mul_of_crossesLikePlat {n : ℕ} {l l' : List ℤ} {p p' : ℕ} {q q' : ℤ}
    (hp : 0 < p) (hp' : 0 < p') (hq : Odd q) (hq' : Odd q')
    (hl : continuedFractionPair l = (q, (p : ℤ)))
    (hl' : continuedFractionPair l' = (q', (p' : ℤ)))
    {K K' : Link (𝓡 3) 𝕊₃ n} {gK gK' : 𝕊₃ ≃ₜ 𝕊₃} (hgK : PreservesSphereOrientation gK)
    (hgK' : PreservesSphereOrientation gK')
    (hK : gK '' K.carrier = stereoInv '' platSet (twistWord true l))
    (hK' : gK' '' K'.carrier = stereoInv '' platSet (twistWord true l'))
    (hcK : CrossesLikePlat fun i t => gK (K i t))
    (hcK' : CrossesLikePlat fun i t => gK' (K' i t))
    (h : OrientedLinkEquivalent K K') :
    p = p' ∧ (q' ≡ q [ZMOD 2 * p] ∨ q * q' ≡ 1 [ZMOD 2 * p]) := by
  obtain ⟨g, τ, θ, hg, -, hgKθ⟩ := h
  obtain ⟨m, Ψ, hc⟩ := exists_cover_twistWord hp (q := -q) (σ := 1) (by simpa using hl)
  obtain ⟨m', Ψ', hc'⟩ := exists_cover_twistWord hp' (q := -q') (σ := 1) (by simpa using hl')
  obtain ⟨D, hD, hpole⟩ := exists_homeomorph_sphere_stereoInv shrink
  have hgi : g '' K.carrier = K'.carrier := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := by simpa [Link.carrier] using hx
      show g (K i t) ∈ _
      rw [hgKθ]
      exact Link.apply_mem_carrier K' _ _
    · intro x hx
      obtain ⟨i, t, rfl⟩ := by simpa [Link.carrier] using hx
      refine ⟨K (τ.symm i) ((θ (τ.symm i)).symm t), Link.apply_mem_carrier K _ _, ?_⟩
      show g (K.toFun _ _) = _
      rw [hgKθ, OrderIso.apply_symm_apply, τ.apply_symm_apply]
  have hDS : ∀ P, (stereoInv ∘ shrink) '' P = D '' (stereoInv '' P) := fun P => by
    rw [image_image]
    exact image_congr fun x _ => (hD x).symm
  set B := (stereoInv ∘ shrink) '' platSet (twistWord true l) with hBdef
  set B' := (stereoInv ∘ shrink) '' platSet (twistWord true l') with hB'def
  have hB : gK.trans D '' K.carrier = B := by
    rw [hBdef, hDS, ← hK, image_image]
    rfl
  have hB' : gK'.trans D '' K'.carrier = B' := by
    rw [hB'def, hDS, ← hK', image_image]
    rfl
  set G := D.symm.trans (gK.symm.trans (g.trans (gK'.trans D)))
  have hGB : G '' B = B' := by
    rw [← hB, ← hB', ← hgi]
    simp only [image_image]
    simp [G]
  have hne : B'.Nonempty :=
    Set.Nonempty.image _ ⟨straighten (vec 0 1 1),
      Or.inl ⟨vec 0 1 1, ⟨by simp [cups], by simp⟩, rfl⟩⟩
  have : PathConnectedSpace ↥B'ᶜ := by
    rw [← hB']
    exact pathConnectedSpace_compl_image K' (gK'.trans D)
  obtain ⟨rfl, φ, hφ⟩ := exists_homeomorph_over hp hp' hc hc' hGB hne
  have h := modEq_two_mul_of_isPlatCover hp hq.neg hc hq'.neg hc' (homotopic_id_conj D hg hgK hgK')
    hGB φ hφ (gK.trans D) (gK'.trans D) hB hB' (hcK.shrink_comp hD hpole)
    (hcK'.shrink_comp hD hpole) τ θ fun i t => by
      show G (D (gK (K.toFun i t))) = D (gK' _)
      simp only [G, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hgKθ]
  rw [neg_mul_neg] at h
  exact ⟨rfl, h.imp_left fun e => by simpa using e.neg⟩

end Knot.TwoBridgeCover

end
