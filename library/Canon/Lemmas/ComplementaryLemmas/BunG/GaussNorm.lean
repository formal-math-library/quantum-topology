import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions.Witt
import Canon.Lemmas.ComplementaryLemmas.BunG.WittGauss

/-!
# The Gauss norms of functions on the covering space of the Fargues–Fontaine curve

Let `O` be a perfect valuation ring of characteristic `p` with a real valuation `w ≤ 1`, and `ϖ` an
element with `0 < w(ϖ) < 1`. The Gauss norms `|x|ᵣ`, `0 < r < 1`, of Witt vectors over `O` extend to
the ring `CurveFunctions p ϖ` of functions on the space `Y_S` for `S = Spa(O[1/ϖ], O)` (`norm`), and
Frobenius takes the norm for `r` to the norm for `rᵖ`.

* `of_injective`: if `w` vanishes at `0` only, then `W(O)` is a subring of the functions on `Y_S`.
* `eq_of_frobeniusEquiv_eq`: if a unit `u` on `Y_S` satisfies `φ(u) pᵃ = u pᵇ`, then `a = b`. So the
  line bundles on the Fargues–Fontaine curve given by the powers of `p` are all different.
-/

noncomputable section

universe u

open Uniformity WittVector
open scoped NNReal

namespace ComplementaryLemmas.WittGauss

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]

variable (p) in
/-- The element `p[ϖ]` of `W(O)`. -/
abbrev equation (ϖ : O) : WittVector p O := (p : WittVector p O) * teichmuller p ϖ

variable (p) in
/-- The ring `W(O)[1/p[ϖ]]`. -/
abbrev Fractions (ϖ : O) : Type u := CoverFractions (p : WittVector p O) (teichmuller p ϖ)

variable (p) in
/-- The ring of functions on `Y_S`, as the completion of `W(O)[1/p[ϖ]]`. -/
abbrev Functions (ϖ : O) : Type u := CoverFunctions (p : WittVector p O) (teichmuller p ϖ)

variable [CharP O p] [PerfectRing O p] {ϖ : O} (w : Valuation O ℝ≥0)

/-- The Gauss norm of a fraction `a / (p[ϖ])ⁿ`. -/
def fracNorm (r : ℝ≥0) (f : Fractions p ϖ) : ℝ≥0 :=
  gaussNorm w r (IsLocalization.Away.sec (equation p ϖ) f).1 /
    (r * w ϖ) ^ (IsLocalization.Away.sec (equation p ϖ) f).2

/-- The Gauss norm `|f|ᵣ` of a function `f` on `Y_S`. -/
def norm (r : ℝ≥0) : Functions p ϖ → ℝ≥0 := UniformSpace.Completion.extension (fracNorm w r)

theorem continuous_norm (r : ℝ≥0) : Continuous (norm w r : Functions p ϖ → ℝ≥0) :=
  UniformSpace.Completion.continuous_extension

variable {w} {r : ℝ≥0}

theorem fracNorm_pow_mul {b : WittVector p O} {d : ℝ≥0}
    (h : ∀ f : Fractions p ϖ, fracNorm w r (algebraMap _ _ b * f) = d * fracNorm w r f) (n : ℕ)
    (f : Fractions p ϖ) : fracNorm w r (algebraMap _ (Fractions p ϖ) b ^ n * f) =
      d ^ n * fracNorm w r f := by
  induction n generalizing f with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, h, ih, pow_succ', mul_assoc]

variable (hw : ∀ a, w a ≤ 1) (hr₀ : 0 < r) (hϖ : w ϖ ≠ 0)

include hw

section Fractions

variable (hr : r ≤ 1)

include hr

theorem gaussNorm_equation_pow_mul (n : ℕ) (a : WittVector p O) :
    gaussNorm w r (equation p ϖ ^ n * a) = (r * w ϖ) ^ n * gaussNorm w r a := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc, gaussNorm_p_mul hw hr, gaussNorm_teichmuller_mul, ih,
      pow_succ', ← mul_assoc, ← mul_assoc]

include hr₀ hϖ

theorem fracNorm_eq {f : Fractions p ϖ} {n : ℕ} {a : WittVector p O}
    (h : f * algebraMap _ _ (equation p ϖ ^ n) = algebraMap _ _ a) :
    fracNorm w r f = gaussNorm w r a / (r * w ϖ) ^ n := by
  have hc : r * w ϖ ≠ 0 := mul_ne_zero hr₀.ne' hϖ
  have h' := IsLocalization.Away.sec_spec (equation p ϖ) f
  rw [fracNorm, div_eq_div_iff (pow_ne_zero _ hc) (pow_ne_zero _ hc)]
  set b := (IsLocalization.Away.sec (equation p ϖ) f).1
  set m := (IsLocalization.Away.sec (equation p ϖ) f).2
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (S := Fractions p ϖ) (equation p ϖ)
    (a := equation p ϖ ^ n * b) (b := equation p ϖ ^ m * a)
    (by rw [map_mul, map_mul, ← h', ← h]; ring)
  have h₂ := congrArg (gaussNorm w r) hk
  simp only [gaussNorm_equation_pow_mul hw hr] at h₂
  rw [mul_comm, mul_left_cancel₀ (pow_ne_zero k hc) h₂, mul_comm]

theorem exists_frac (f : Fractions p ϖ) : ∃ (n : ℕ) (a : WittVector p O),
    f * algebraMap _ _ (equation p ϖ ^ n) = algebraMap _ _ a ∧
      fracNorm w r f = gaussNorm w r a / (r * w ϖ) ^ n :=
  have h := IsLocalization.Away.sec_spec (equation p ϖ) f
  ⟨_, _, h, fracNorm_eq hw hr₀ hϖ hr h⟩

theorem fracNorm_algebraMap (a : WittVector p O) :
    fracNorm w r (algebraMap _ (Fractions p ϖ) a) = gaussNorm w r a := by
  rw [fracNorm_eq hw hr₀ hϖ hr (n := 0) (a := a) (by rw [pow_zero, map_one, mul_one]), pow_zero,
    div_one]

theorem fracNorm_algebraMap_mul {b : WittVector p O} {d : ℝ≥0}
    (hb : ∀ a, gaussNorm w r (b * a) = d * gaussNorm w r a) (f : Fractions p ϖ) :
    fracNorm w r (algebraMap _ _ b * f) = d * fracNorm w r f := by
  obtain ⟨n, a, ha, hf⟩ := exists_frac hw hr₀ hϖ hr f
  rw [hf, fracNorm_eq hw hr₀ hϖ hr (n := n) (a := b * a) (by rw [mul_assoc, ha, map_mul]), hb,
    mul_div_assoc]

theorem fracNorm_p_pow_mul (n : ℕ) (f : Fractions p ϖ) :
    fracNorm w r (algebraMap _ _ (p : WittVector p O) ^ n * f) = r ^ n * fracNorm w r f :=
  fracNorm_pow_mul (fracNorm_algebraMap_mul hw hr₀ hϖ hr (gaussNorm_p_mul hw hr)) n f

theorem fracNorm_convex (f : Fractions p ϖ) (k : ℕ) :
    fracNorm w (r ^ k) f ^ (k + 1) ≤ fracNorm w r f ^ k * fracNorm w (r ^ k ^ 2) f := by
  have h := IsLocalization.Away.sec_spec (equation p ϖ) f
  rw [fracNorm_eq hw hr₀ hϖ hr h, fracNorm_eq hw (pow_pos hr₀ _) hϖ (pow_le_one' hr _) h,
    fracNorm_eq hw (pow_pos hr₀ _) hϖ (pow_le_one' hr _) h, div_pow, div_pow, div_mul_div_comm]
  refine (div_le_div_of_nonneg_right (gaussNorm_convex hw hr _ k) zero_le).trans (le_of_eq ?_)
  congr 1
  ring

theorem fracNorm_map {φ : O →+* O} (hφ : ∀ a, φ a = a ^ p)
    (hg : IsCoverMap (p : WittVector p O) (teichmuller p ϖ) (p : WittVector p O) (teichmuller p ϖ)
      (WittVector.map φ)) (f : Fractions p ϖ) :
    fracNorm w (r ^ p) (CoverFractions.map hg f) = fracNorm w r f ^ p := by
  obtain ⟨n, a, ha, hf⟩ := exists_frac hw hr₀ hϖ hr f
  have hr₀' := pow_pos hr₀ p
  have hr' : r ^ p ≤ 1 := pow_le_one' hr p
  have h : algebraMap _ _ (equation p (ϖ ^ p)) ^ n * CoverFractions.map hg f =
      algebraMap _ _ (WittVector.map φ a) := by
    rw [← CoverFractions.map_algebraMap hg, ← ha, map_mul (CoverFractions.map hg),
      CoverFractions.map_algebraMap, map_pow (WittVector.map φ), map_mul (WittVector.map φ),
      map_natCast, map_teichmuller, hφ, map_pow (algebraMap (WittVector p O) _), mul_comm]
  have h₂ := congrArg (fracNorm w (r ^ p)) h
  rw [fracNorm_pow_mul (fracNorm_algebraMap_mul hw hr₀' hϖ hr' (d := (r * w ϖ) ^ p) fun b => by
      rw [mul_assoc, gaussNorm_p_mul hw hr', gaussNorm_teichmuller_mul, map_pow, ← mul_assoc,
        mul_pow]), fracNorm_algebraMap hw hr₀' hϖ hr', gaussNorm_map hφ] at h₂
  rw [hf, div_pow, eq_div_iff (pow_ne_zero p (pow_ne_zero n (mul_ne_zero hr₀.ne' hϖ))), ← h₂,
    mul_comm, pow_right_comm]

variable [PreValuationRing O]

theorem fracNorm_mul_le (f g : Fractions p ϖ) :
    fracNorm w r (f * g) ≤ fracNorm w r f * fracNorm w r g := by
  obtain ⟨n, a, ha, hf⟩ := exists_frac hw hr₀ hϖ hr f
  obtain ⟨m, b, hb, hg⟩ := exists_frac hw hr₀ hϖ hr g
  rw [hf, hg, fracNorm_eq hw hr₀ hϖ hr (n := n + m) (a := a * b)
    (by rw [pow_add, map_mul, map_mul, ← ha, ← hb]; ring), div_mul_div_comm, ← pow_add]
  exact div_le_div_of_nonneg_right (gaussNorm_mul_le hw hr hr₀ a b) zero_le

theorem fracNorm_add_le (f g : Fractions p ϖ) :
    fracNorm w r (f + g) ≤ max (fracNorm w r f) (fracNorm w r g) := by
  obtain ⟨n, a, ha, hf⟩ := exists_frac hw hr₀ hϖ hr f
  obtain ⟨m, b, hb, hg⟩ := exists_frac hw hr₀ hϖ hr g
  have hc : 0 < r * w ϖ := mul_pos hr₀ (pos_iff_ne_zero.2 hϖ)
  rw [hf, hg, fracNorm_eq hw hr₀ hϖ hr (n := n + m)
    (a := equation p ϖ ^ m * a + equation p ϖ ^ n * b)
    (by rw [pow_add, map_add, map_mul, map_mul, map_mul, ← ha, ← hb]; ring),
    div_le_iff₀ (pow_pos hc _)]
  refine (gaussNorm_add_le hw hr hr₀ _ _).trans ?_
  rw [gaussNorm_equation_pow_mul hw hr, gaussNorm_equation_pow_mul hw hr,
    max_mul_of_nonneg _ _ zero_le]
  refine max_le_max (le_of_eq ?_) (le_of_eq ?_) <;>
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (pow_pos hc _).ne', pow_add] <;> ring

/-- A function that is bounded by `1` on a large annulus has Gauss norm at most `1`. -/
theorem fracNorm_le_one {n : ℕ} (h₁ : r ^ n ≤ w ϖ) (h₂ : w ϖ ^ n ≤ r) {f : Fractions p ϖ}
    (hf : f ∈ CoverFractions.bounded (p : WittVector p O) (teichmuller p ϖ) n) :
    fracNorm w r f ≤ 1 := by
  have hc : 0 < r * w ϖ := mul_pos hr₀ (pos_iff_ne_zero.2 hϖ)
  have hinv : fracNorm w r (CoverFractions.inv (p : WittVector p O) (teichmuller p ϖ)) =
      1 / (r * w ϖ) := by
    rw [fracNorm_eq hw hr₀ hϖ hr (n := 1) (a := 1)
      (by rw [pow_one, map_one, mul_comm, map_mul, CoverFractions.mul_inv]), gaussNorm_one hw hr,
      pow_one]
  induction hf using Algebra.adjoin_induction with
  | algebraMap a => exact fracNorm_algebraMap hw hr₀ hϖ hr a ▸ gaussNorm_le_one hw hr a
  | add x y _ _ hx hy => exact (fracNorm_add_le hw hr₀ hϖ hr x y).trans (max_le hx hy)
  | mul x y _ _ hx hy => exact (fracNorm_mul_le hw hr₀ hϖ hr x y).trans (mul_le_one' hx hy)
  | mem x hx =>
    obtain rfl | rfl := hx
    · rw [fracNorm_p_pow_mul hw hr₀ hϖ hr, hinv, mul_one_div, div_le_one hc, pow_succ']
      exact mul_le_mul_right h₁ r
    · rw [fracNorm_pow_mul (fracNorm_algebraMap_mul hw hr₀ hϖ hr (gaussNorm_teichmuller_mul ϖ)),
        hinv, mul_one_div, div_le_one hc, pow_succ]
      exact mul_le_mul_left h₂ _

theorem dist_fracNorm_le (f g : Fractions p ϖ) :
    dist (fracNorm w r f) (fracNorm w r g) ≤ fracNorm w r (g - f) := by
  have key : ∀ f g : Fractions p ϖ, fracNorm w r g ≤ fracNorm w r (g - f) + fracNorm w r f :=
    fun f g => by
      conv_lhs => rw [← sub_add_cancel g f]
      exact (fracNorm_add_le hw hr₀ hϖ hr _ _).trans (max_le le_self_add le_add_self)
  have hneg : fracNorm w r (f - g) ≤ fracNorm w r (g - f) := by
    have h := fracNorm_mul_le hw hr₀ hϖ hr (algebraMap _ _ (-1 : WittVector p O)) (g - f)
    rw [fracNorm_algebraMap hw hr₀ hϖ hr, map_neg, map_one, neg_one_mul, neg_sub] at h
    exact h.trans (mul_le_of_le_one_left zero_le (gaussNorm_le_one hw hr _))
  have h₁ := NNReal.coe_le_coe.2 (key f g)
  have h₂ := NNReal.coe_le_coe.2 ((key g f).trans (add_le_add_left hneg _))
  rw [NNReal.coe_add] at h₁ h₂
  rw [NNReal.dist_eq, abs_le]
  constructor <;> linarith

end Fractions

variable [PreValuationRing O] (hr : r < 1) (hϖ' : w ϖ < 1)

include hr₀ hϖ hr hϖ'

theorem uniformContinuous_fracNorm : UniformContinuous (fracNorm w r : Fractions p ϖ → ℝ≥0) := by
  have hb : (𝓤 (Fractions p ϖ)).HasBasis (fun _ => True) fun i => {q | q.2 - q.1 ∈
      (CoverFractions.nhd (p : WittVector p O) (teichmuller p ϖ) i : Set (Fractions p ϖ))} := by
    rw [uniformity_eq_comap_nhds_zero]
    exact (CoverFractions.ringSubgroupsBasis _ _).hasBasis_nhds_zero.comap _
  refine (hb.uniformContinuous_iff Metric.uniformity_basis_dist).2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (NNReal.coe_lt_one.2 hr)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hϖ) hr
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hr₀ hϖ'
  refine ⟨(m, max n l), trivial, fun f g hfg => ?_⟩
  obtain ⟨y, hy, hfg⟩ := CoverFractions.mem_nhd.1 hfg
  refine (dist_fracNorm_le hw hr₀ hϖ hr.le f g).trans_lt (lt_of_le_of_lt ?_ hm)
  rw [← hfg, fracNorm_p_pow_mul hw hr₀ hϖ hr.le]
  exact_mod_cast mul_le_of_le_one_right zero_le (fracNorm_le_one hw hr₀ hϖ hr.le
    ((pow_le_pow_of_le_one zero_le hr.le (le_max_left n l)).trans hn.le)
    ((pow_le_pow_of_le_one zero_le hϖ'.le (le_max_right n l)).trans hl.le) hy)

theorem norm_coe (f : Fractions p ϖ) : norm w r (f : Functions p ϖ) = fracNorm w r f :=
  UniformSpace.Completion.extension_coe (uniformContinuous_fracNorm hw hr₀ hϖ hr hϖ') f

theorem norm_of (a : WittVector p O) :
    norm w r (CoverFunctions.of (p : WittVector p O) (teichmuller p ϖ) a) = gaussNorm w r a :=
  (norm_coe hw hr₀ hϖ hr hϖ' _).trans (fracNorm_algebraMap hw hr₀ hϖ hr.le a)

theorem norm_one : norm w r (1 : Functions p ϖ) = 1 := by
  rw [← map_one (CoverFunctions.of (p : WittVector p O) (teichmuller p ϖ)),
    norm_of hw hr₀ hϖ hr hϖ', gaussNorm_one hw hr.le]

theorem norm_mul_le (f g : Functions p ϖ) : norm w r (f * g) ≤ norm w r f * norm w r g := by
  have h := continuous_norm (p := p) (ϖ := ϖ) w r
  induction f, g using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le (h.comp continuous_mul)
      ((h.comp continuous_fst).mul (h.comp continuous_snd))
  | ih f g =>
    rw [← UniformSpace.Completion.coe_mul, norm_coe hw hr₀ hϖ hr hϖ', norm_coe hw hr₀ hϖ hr hϖ',
      norm_coe hw hr₀ hϖ hr hϖ']
    exact fracNorm_mul_le hw hr₀ hϖ hr.le f g

theorem norm_p_pow_mul (n : ℕ) (f : Functions p ϖ) :
    norm w r ((p : Functions p ϖ) ^ n * f) = r ^ n * norm w r f := by
  have h := continuous_norm (p := p) (ϖ := ϖ) w r
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (h.comp (continuous_const.mul continuous_id)) (continuous_const.mul h)
  | ih f =>
    have h₁ : (p : Functions p ϖ) ^ n * f =
        ((algebraMap _ _ (p : WittVector p O) ^ n * f : Fractions p ϖ) : Functions p ϖ) := by
      change _ = UniformSpace.Completion.coeRingHom _
      rw [map_mul, map_pow, map_natCast, map_natCast]
      rfl
    rw [h₁, norm_coe hw hr₀ hϖ hr hϖ', norm_coe hw hr₀ hϖ hr hϖ',
      fracNorm_p_pow_mul hw hr₀ hϖ hr.le]

/-- The theorem of the three circles, for the circles of radius `r`, `rᵏ` and `r^(k²)`. -/
theorem norm_convex (f : Functions p ϖ) {k : ℕ} (hk : k ≠ 0) :
    norm w (r ^ k) f ^ (k + 1) ≤ norm w r f ^ k * norm w (r ^ k ^ 2) f := by
  have h := continuous_norm (p := p) (ϖ := ϖ) w
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le ((h _).pow _) (((h _).pow _).mul (h _))
  | ih f =>
    rw [norm_coe hw hr₀ hϖ hr hϖ', norm_coe hw (pow_pos hr₀ _) hϖ (pow_lt_one₀ zero_le hr hk) hϖ',
      norm_coe hw (pow_pos hr₀ _) hϖ (pow_lt_one₀ zero_le hr (pow_ne_zero 2 hk)) hϖ']
    exact fracNorm_convex hw hr₀ hϖ hr.le f k

section Frobenius

variable {φ : O →+* O} (hφ : ∀ a, φ a = a ^ p)
  (hg : IsCoverMap (p : WittVector p O) (teichmuller p ϖ) (p : WittVector p O) (teichmuller p ϖ)
    (WittVector.map φ))

include hφ

/-- Frobenius takes the Gauss norm for `r` to the Gauss norm for `rᵖ`. -/
theorem norm_map (f : Functions p ϖ) :
    norm w (r ^ p) (CoverFunctions.map hg f) = norm w r f ^ p := by
  have h := continuous_norm (p := p) (ϖ := ϖ) w
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((h _).comp UniformSpace.Completion.continuous_map) ((h _).pow _)
  | ih f =>
    rw [CoverFunctions.map, UniformSpace.Completion.mapRingHom_coe,
      norm_coe hw (pow_pos hr₀ _) hϖ (pow_lt_one₀ zero_le hr (Fact.out : p.Prime).ne_zero) hϖ',
      norm_coe hw hr₀ hϖ hr hϖ', fracNorm_map hw hr₀ hϖ hr.le hφ hg]

/-- A function `f` with `φ(f) pᵐ = f` for some `m > 0` has Gauss norm `0`. -/
theorem norm_eq_zero {m : ℕ} (hm : m ≠ 0) {f : Functions p ϖ}
    (hf : CoverFunctions.map hg f * (p : Functions p ϖ) ^ m = f) : norm w r f = 0 := by
  have hp := (Fact.out : p.Prime)
  by_contra h₀
  have key : ∀ s : ℝ≥0, 0 < s → s < 1 → norm w (s ^ p) f = (s ^ p) ^ m * norm w s f ^ p :=
    fun s hs hs' => by
      conv_lhs => rw [← hf, mul_comm]
      rw [norm_p_pow_mul hw (pow_pos hs p) hϖ (pow_lt_one₀ zero_le hs' hp.ne_zero) hϖ',
        norm_map hw hs hϖ hs' hϖ' hφ hg]
  have hrp : r ^ p < 1 := pow_lt_one₀ zero_le hr hp.ne_zero
  have h₁ := key r hr₀ hr
  have h₂ := norm_convex hw hr₀ hϖ hr hϖ' f hp.ne_zero
  have hpos : 0 < norm w (r ^ p) f :=
    h₁ ▸ mul_pos (pow_pos (pow_pos hr₀ p) m) (pow_pos (pos_iff_ne_zero.2 h₀) p)
  rw [pow_two, pow_mul, key _ (pow_pos hr₀ p) hrp, pow_succ', ← mul_assoc,
    mul_le_mul_iff_left₀ (pow_pos hpos p), h₁, mul_comm,
    mul_le_mul_iff_right₀ (pow_pos (pos_iff_ne_zero.2 h₀) p), pow_right_comm (r ^ p) p m] at h₂
  exact h₂.not_gt (pow_lt_self_of_lt_one₀ (pow_pos (pow_pos hr₀ p) m)
    (pow_lt_one₀ zero_le hrp hm) hp.one_lt)

omit hr₀ hr in
/-- If `φ(u) pᵃ = u pᵇ` for a unit `u`, then `a ≤ b`. -/
theorem le_of_map_eq {u : Functions p ϖ} (hu : IsUnit u) {a b : ℕ}
    (h : CoverFunctions.map hg u * (p : Functions p ϖ) ^ a = u * (p : Functions p ϖ) ^ b) :
    a ≤ b := by
  by_contra hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hlt)
  have hp : IsUnit (p : Functions p ϖ) :=
    map_natCast (CoverFunctions.of (p : WittVector p O) (teichmuller p ϖ)) p ▸
      CoverFunctions.isUnit_of_left
  rw [add_assoc, add_comm, pow_add, ← mul_assoc] at h
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hr₀ : (0 : ℝ≥0) < 2⁻¹ := by positivity
  have hr : (2⁻¹ : ℝ≥0) < 1 := inv_lt_one_of_one_lt₀ one_lt_two
  have h₁ := norm_mul_le hw hr₀ hϖ hr hϖ' u v
  rw [hv, norm_one hw hr₀ hϖ hr hϖ', norm_eq_zero hw hr₀ hϖ hr hϖ' hφ hg m.succ_ne_zero
    ((hp.pow b).mul_right_cancel h), zero_mul] at h₁
  exact h₁.not_gt one_pos

end Frobenius

omit hr₀ hr

/-- If `w` vanishes at `0` only, then a Witt vector is determined by its function on `Y_S`. -/
theorem of_injective (hw₀ : ∀ a, w a = 0 → a = 0) :
    Function.Injective (CurveFunctions.of p ϖ) := by
  have hr₀ : (0 : ℝ≥0) < 2⁻¹ := by positivity
  have hr : (2⁻¹ : ℝ≥0) < 1 := inv_lt_one_of_one_lt₀ one_lt_two
  refine (injective_iff_map_eq_zero _).2 fun a ha => WittVector.ext fun n => ?_
  have h : CurveFunctions.of p ϖ a = CurveFunctions.of p ϖ 0 := ha.trans (map_zero _).symm
  have h₁ : gaussNorm w 2⁻¹ a = 0 := (norm_of hw hr₀ hϖ hr hϖ' a).symm.trans
    ((congrArg (norm w 2⁻¹) h).trans ((norm_of hw hr₀ hϖ hr hϖ' 0).trans gaussNorm_zero))
  have h₂ := (le_gaussNorm hw hr.le a n).trans_eq h₁
  have h₃ := (mul_eq_zero_iff_right (pow_pos hr₀ n).ne').1 (le_antisymm h₂ zero_le)
  rw [digit_eq_iff.1 (hw₀ _ h₃), zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero), zero_coeff]

omit [CharP O p] in
/-- If `φ(u) pᵃ = u pᵇ` for a unit `u` of the ring of functions on `Y_S`, then `a = b`. -/
theorem eq_of_frobeniusEquiv_eq (k : Type) [Field k] [CharP k p] [Algebra k O]
    {u : CurveFunctions p ϖ} (hu : IsUnit u) {a b : ℕ}
    (h : CurveFunctions.frobeniusEquiv ϖ k u * (p : CurveFunctions p ϖ) ^ a =
      u * (p : CurveFunctions p ϖ) ^ b) : a = b := by
  have : Nontrivial O := ⟨ϖ, 0, fun h => hϖ (by rw [h, map_zero])⟩
  have := charP_of_injective_algebraMap (algebraMap k O).injective p
  have hφ : ∀ a, (CurveFunctions.frobeniusEquivOfAlgebra p O k : O →+* O) a = a ^ p := fun _ => rfl
  have hg := CurveFunctions.isCoverMap (p := p)
    (f := (CurveFunctions.frobeniusEquivOfAlgebra p O k : O →+* O))
    (CurveFunctions.sameZeros_frobenius ϖ k)
  refine le_antisymm (le_of_map_eq hw hϖ hϖ' hφ hg hu h) ?_
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h₁ : CurveFunctions.frobeniusEquiv ϖ k u * CurveFunctions.frobeniusEquiv ϖ k v = 1 := by
    rw [← map_mul, hv, map_one]
  exact le_of_map_eq hw hϖ hϖ' hφ hg (.of_mul_eq_one _ ((mul_comm v u).trans hv))
    (show CurveFunctions.frobeniusEquiv ϖ k v * (p : CurveFunctions p ϖ) ^ b = v * p ^ a by
      linear_combination -CurveFunctions.frobeniusEquiv ϖ k v * p ^ b * hv + v * p ^ a * h₁ -
        v * CurveFunctions.frobeniusEquiv ϖ k v * h)

end ComplementaryLemmas.WittGauss
