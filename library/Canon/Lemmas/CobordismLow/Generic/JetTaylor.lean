import Canon.Lemmas.CobordismLow.Generic.FlatJets
import Canon.Lemmas.CobordismLow.Generic.JetIsolation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Taylor jets of smooth functions of two variables

The jet of a smooth function at a point consists of its mixed partial derivatives divided by
factorials.  The function minus its Taylor polynomial of order `K` is small against the power `K`
of the distance, so a critical point whose jet is finite in some order is isolated among the
critical points.  Polynomials of bounded degree realise every jet at every point.

## Main definitions

* `CobordismLow.planePartial`: a partial derivative.
* `CobordismLow.mixedPartial`: an iterated partial derivative.
* `CobordismLow.jetAt`: the jet of a function at a point.

## Main results

* `CobordismLow.isLittleO_sub_jetPolynomial`: Taylor's formula.
* `CobordismLow.IsFiniteJet.eventually_fderiv_ne_zero`: critical points with finite jets are
  isolated.
* `CobordismLow.exists_jetAt_jetPolynomial_eq`: polynomials realise all jets.
-/

open Filter Topology Asymptotics
open scoped ContDiff Nat

noncomputable section

namespace CobordismLow

/-- The unit vector of the first (`false`) or the second (`true`) variable. -/
def planeVector : Bool → ℝ × ℝ
  | false => (1, 0)
  | true => (0, 1)

/-- The partial derivative in the first (`false`) or the second (`true`) variable. -/
def planePartial (b : Bool) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (planeVector b)

/-- The partial derivative `i` times in the first and `j` times in the second variable. -/
def mixedPartial (i j : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (planePartial false)^[i] ((planePartial true)^[j] f)

/-- The jet of a function at a point: the mixed partial derivatives over the factorials. -/
def jetAt (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (q : ℕ × ℕ) : ℝ :=
  mixedPartial q.1 q.2 f x / (q.1 ! * q.2 ! : ℕ)

variable {f g : ℝ × ℝ → ℝ}

/-- Partial derivatives of smooth functions are smooth. -/
theorem contDiff_planePartial (hf : ContDiff ℝ ∞ f) (b : Bool) :
    ContDiff ℝ ∞ (planePartial b f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Iterated partial derivatives of smooth functions are smooth. -/
theorem contDiff_planePartial_iterate (hf : ContDiff ℝ ∞ f) (b : Bool) :
    ∀ n, ContDiff ℝ ∞ ((planePartial b)^[n] f) := fun n => by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact contDiff_planePartial ih b

/-- Mixed partial derivatives of smooth functions are smooth. -/
theorem contDiff_mixedPartial (hf : ContDiff ℝ ∞ f) (i j : ℕ) :
    ContDiff ℝ ∞ (mixedPartial i j f) :=
  contDiff_planePartial_iterate (contDiff_planePartial_iterate hf true j) false i

/-- Partial derivatives in the two variables commute. -/
theorem planePartial_comm (hf : ContDiff ℝ ∞ f) :
    planePartial true (planePartial false f) = planePartial false (planePartial true f) := by
  funext z
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  unfold planePartial
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const,
    Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) _ _

/-- A derivative in the first variable comes out of derivatives in the second. -/
theorem planePartial_true_iterate_false (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    (planePartial true)^[j] (planePartial false f) =
      planePartial false ((planePartial true)^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      planePartial_comm (contDiff_planePartial_iterate hf true j)]

/-- The mixed derivatives of a partial derivative in the first variable. -/
theorem mixedPartial_planePartial_false (hf : ContDiff ℝ ∞ f) (i j : ℕ) :
    mixedPartial i j (planePartial false f) = mixedPartial (i + 1) j f := by
  rw [mixedPartial, planePartial_true_iterate_false hf, ← Function.iterate_succ_apply]
  rfl

/-- The mixed derivatives of a partial derivative in the second variable. -/
theorem mixedPartial_planePartial_true (i j : ℕ) :
    mixedPartial i j (planePartial true f) = mixedPartial i (j + 1) f := by
  rw [mixedPartial, ← Function.iterate_succ_apply]
  rfl

/-- A mixed derivative after a derivative in the first variable. -/
theorem planePartial_false_mixedPartial (i j : ℕ) :
    planePartial false (mixedPartial i j f) = mixedPartial (i + 1) j f :=
  (Function.iterate_succ_apply' _ _ _).symm

/-- A mixed derivative after a derivative in the second variable. -/
theorem planePartial_true_mixedPartial (hf : ContDiff ℝ ∞ f) (i j : ℕ) :
    planePartial true (mixedPartial i j f) = mixedPartial i (j + 1) f := by
  induction i with
  | zero =>
    show planePartial true ((planePartial true)^[j] f) = (planePartial true)^[j + 1] f
    rw [Function.iterate_succ_apply']
  | succ i ih =>
    rw [← planePartial_false_mixedPartial, planePartial_comm (contDiff_mixedPartial hf i j), ih,
      planePartial_false_mixedPartial]

/-- The Taylor polynomial of order `K` of the partial derivatives of a function comes from its
jet. -/
theorem gradCoeff_jetAt (hf : ContDiff ℝ ∞ f) (x : ℝ × ℝ) (b : Bool) (q : ℕ × ℕ) :
    gradCoeff (jetAt f x) b q = jetAt (planePartial b f) x q := by
  cases b
  · simp only [gradCoeff, jetAt, mixedPartial_planePartial_false hf, Nat.factorial_succ]
    push_cast
    field_simp
  · simp only [gradCoeff, jetAt, mixedPartial_planePartial_true, Nat.factorial_succ]
    push_cast
    field_simp

/-- A linear form on the plane is bounded by its values on the unit vectors. -/
theorem norm_le_planeVector (L : ℝ × ℝ →L[ℝ] ℝ) :
    ‖L‖ ≤ ‖L (planeVector false)‖ + ‖L (planeVector true)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = v.1 • planeVector false + v.2 • planeVector true := by
    simp [planeVector]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul]
  exact add_le_add (by rw [mul_comm]; gcongr; exact norm_fst_le v)
    (by rw [mul_comm]; gcongr; exact norm_snd_le v)

/-- A function whose derivatives of order at most `K` vanish at the origin is small against the
power `K` of the norm. -/
theorem isLittleO_of_mixedPartial_eq_zero :
    ∀ K, ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → (∀ i j, i + j ≤ K → mixedPartial i j f 0 = 0) →
      f =o[𝓝 0] fun z : ℝ × ℝ => ‖z‖ ^ K := fun K => by
  induction K with
  | zero =>
    intro f hf h
    simp only [pow_zero]
    refine (isLittleO_one_iff ℝ).2 ?_
    have h0 : f 0 = 0 := h 0 0 le_rfl
    simpa [h0] using hf.continuous.tendsto 0
  | succ K ih =>
    intro f hf h
    have hb : ∀ b, planePartial b f =o[𝓝 0] fun z : ℝ × ℝ => ‖z‖ ^ K := fun b => by
      refine ih _ (contDiff_planePartial hf b) fun i j hij => ?_
      cases b
      · rw [mixedPartial_planePartial_false hf]; exact h _ _ (by omega)
      · rw [mixedPartial_planePartial_true]; exact h _ _ (by omega)
    have hd : fderiv ℝ f =o[𝓝 0] fun z : ℝ × ℝ => ‖z‖ ^ K := by
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_))
        ((hb false).norm_left.add (hb true).norm_left)
      rw [one_mul]
      exact (norm_le_planeVector _).trans (le_abs_self _)
    have h1 := convex_univ.isLittleO_pow_succ (x₀ := (0 : ℝ × ℝ)) (n := K) (Set.mem_univ 0)
      (f := f) (fun z _ => (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (by simpa using hd)
    simpa [h 0 0 (Nat.zero_le _) |> (show f 0 = 0 from ·)] using h1

/-- Mixed derivatives of a sum. -/
theorem mixedPartial_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ × ℝ → ℝ}
    (hh : ∀ a, ContDiff ℝ ∞ (h a)) (i j : ℕ) :
    mixedPartial i j (fun z => ∑ a ∈ s, h a z) = fun z => ∑ a ∈ s, mixedPartial i j (h a) z := by
  have key : ∀ (b : Bool) (k : ι → ℝ × ℝ → ℝ), (∀ a, ContDiff ℝ ∞ (k a)) →
      planePartial b (fun z => ∑ a ∈ s, k a z) = fun z => ∑ a ∈ s, planePartial b (k a) z :=
    fun b k hk => funext fun z => by
      simp [planePartial, fderiv_fun_sum fun a _ => (hk a).differentiable (by simp) z]
  have h1 : ∀ j, (planePartial true)^[j] (fun z => ∑ a ∈ s, h a z) =
      fun z => ∑ a ∈ s, (planePartial true)^[j] (h a) z := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact key _ _ fun a => contDiff_planePartial_iterate (hh a) true j
  induction i with
  | zero => exact h1 j
  | succ i ih =>
    simp only [← planePartial_false_mixedPartial, ih]
    exact key _ _ fun a => contDiff_mixedPartial (hh a) i j

/-- Mixed derivatives of a difference. -/
theorem mixedPartial_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : ℕ) :
    mixedPartial i j (fun z => f z - g z) =
      fun z => mixedPartial i j f z - mixedPartial i j g z := by
  have key : ∀ (b : Bool) {u w : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ w →
      planePartial b (fun z => u z - w z) = fun z => planePartial b u z - planePartial b w z :=
    fun b u w hu hw => funext fun z => by
      simp [planePartial, fderiv_fun_sub (hu.differentiable (by simp) z)
        (hw.differentiable (by simp) z)]
  have h1 : ∀ j, (planePartial true)^[j] (fun z => f z - g z) =
      fun z => (planePartial true)^[j] f z - (planePartial true)^[j] g z := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact key _ (contDiff_planePartial_iterate hf true j)
        (contDiff_planePartial_iterate hg true j)
  induction i with
  | zero => exact h1 j
  | succ i ih =>
    simp only [← planePartial_false_mixedPartial, ih]
    exact key _ (contDiff_mixedPartial hf i j) (contDiff_mixedPartial hg i j)

/-- Mixed derivatives commute with translations. -/
theorem mixedPartial_comp_add (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (i j : ℕ) :
    mixedPartial i j (fun z => f (x + z)) = fun z => mixedPartial i j f (x + z) := by
  have key : ∀ (b : Bool) (u : ℝ × ℝ → ℝ),
      planePartial b (fun z => u (x + z)) = fun z => planePartial b u (x + z) :=
    fun b u => funext fun z => by simp [planePartial, fderiv_comp_add_left]
  have h1 : ∀ j, (planePartial true)^[j] (fun z => f (x + z)) =
      fun z => (planePartial true)^[j] f (x + z) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih]; exact key _ _
  induction i with
  | zero => exact h1 j
  | succ i ih => simp only [← planePartial_false_mixedPartial, ih]; exact key _ _

/-- Mixed derivatives of a monomial. -/
theorem mixedPartial_monomialValue (r : ℝ) (a b i j : ℕ) :
    mixedPartial i j (fun z => r * monomialValue z (a, b)) =
      fun z => r * (a.descFactorial i * b.descFactorial j * monomialValue z (a - i, b - j)) := by
  have key : ∀ (c : Bool) (r : ℝ) (a b : ℕ),
      planePartial c (fun z => r * monomialValue z (a, b)) = fun z =>
        bif c then r * b * monomialValue z (a, b - 1) else r * a * monomialValue z (a - 1, b) := by
    intro c r a b
    funext z
    have hd := ((((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))).pow a).fun_mul
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow b)).const_mul r
    simp only [planePartial, monomialValue]
    rw [hd.fderiv]
    cases c <;> simp [planeVector] <;> ring
  have h1 : ∀ j, (planePartial true)^[j] (fun z => r * monomialValue z (a, b)) =
      fun z => r * b.descFactorial j * monomialValue z (a, b - j) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, key]
      funext z
      simp only [cond_true, Nat.descFactorial_succ, Nat.cast_mul]
      rw [show b - (j + 1) = b - j - 1 by omega]
      ring
  induction i with
  | zero =>
    show (planePartial true)^[j] _ = _
    rw [h1]
    funext z
    simp [mul_assoc]
  | succ i ih =>
    rw [← planePartial_false_mixedPartial, ih]
    simp only [← mul_assoc]
    rw [key]
    funext z
    simp only [cond_false, Nat.descFactorial_succ, Nat.cast_mul]
    rw [show a - (i + 1) = a - i - 1 by omega]
    ring

/-- Polynomials are smooth. -/
theorem contDiff_jetPolynomial (K : ℕ) (c : ℕ × ℕ → ℝ) : ContDiff ℝ ∞ (jetPolynomial K c) :=
  ContDiff.sum fun _ _ => contDiff_const.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _))

/-- The mixed derivatives of a polynomial at the origin. -/
theorem mixedPartial_jetPolynomial_zero (K : ℕ) (c : ℕ × ℕ → ℝ) {i j : ℕ} (hij : i + j ≤ K) :
    mixedPartial i j (jetPolynomial K c) 0 = c (i, j) * (i ! * j ! : ℕ) := by
  classical
  show mixedPartial i j (fun z => ∑ q : JetIndex K, c q.exponents * monomialValue z q.exponents)
    0 = _
  rw [mixedPartial_sum (h := fun (q : JetIndex K) z => c q.exponents * monomialValue z q.exponents)
    _ (fun q => contDiff_const.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _)))]
  simp only [mixedPartial_monomialValue]
  rw [Finset.sum_eq_single (JetIndex.mk i j hij)]
  · simp [monomialValue, Nat.descFactorial_self]
  · intro q _ hq
    obtain ⟨a, b, hab⟩ : ∃ a b, q.exponents = (a, b) := ⟨_, _, rfl⟩
    have hne : ¬(a = i ∧ b = j) := fun h =>
      hq (JetIndex.exponents_injective (by simp [hab, h.1, h.2]))
    simp only [hab, monomialValue, Prod.fst_zero, Prod.snd_zero]
    by_cases h1 : a < i ∨ b < j
    · rcases h1 with h1 | h1 <;> simp [Nat.descFactorial_of_lt h1]
    · push Not at h1
      rcases not_and_or.1 hne with hn | hn
      · simp [zero_pow (show a - i ≠ 0 by omega)]
      · simp [zero_pow (show b - j ≠ 0 by omega)]
  · simp

/-- **Taylor's formula.** A smooth function minus the polynomial of its jet of order `K` is small
against the power `K` of the distance. -/
theorem isLittleO_sub_jetPolynomial (hf : ContDiff ℝ ∞ f) (x : ℝ × ℝ) (K : ℕ) :
    (fun z => f (x + z) - jetPolynomial K (jetAt f x) z) =o[𝓝 0]
      fun z : ℝ × ℝ => ‖z‖ ^ K := by
  have hfx : ContDiff ℝ ∞ fun z => f (x + z) := hf.comp (contDiff_const.add contDiff_id)
  refine isLittleO_of_mixedPartial_eq_zero K _ (hfx.sub (contDiff_jetPolynomial K _))
    fun i j hij => ?_
  rw [mixedPartial_sub hfx (contDiff_jetPolynomial K _), mixedPartial_comp_add]
  simp only [add_zero, mixedPartial_jetPolynomial_zero K _ hij, jetAt]
  rw [div_mul_cancel₀ _ (by positivity), sub_self]

/-- **Critical points with finite jets are isolated.** -/
theorem IsFiniteJet.eventually_fderiv_ne_zero {K : ℕ} (hf : ContDiff ℝ ∞ f) {x : ℝ × ℝ}
    (h : IsFiniteJet K (jetAt f x)) : ∀ᶠ z in 𝓝[≠] x, fderiv ℝ f z ≠ 0 := by
  have h1 := h.eventually_ne_zero (h := fun b z => planePartial b f (x + z)) fun b => by
    rw [funext (gradCoeff_jetAt hf x b)]
    exact isLittleO_sub_jetPolynomial (contDiff_planePartial hf b) x K
  rw [eventually_nhdsWithin_iff] at h1 ⊢
  have ht : Tendsto (fun z => z - x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_sub_right x).tendsto x
  filter_upwards [ht.eventually h1] with z hz hne h0
  have := hz (sub_ne_zero.2 hne)
  simp [planePartial, h0] at this

/-- A polynomial has no derivatives of order above its degree. -/
theorem mixedPartial_jetPolynomial_of_lt (K : ℕ) (c : ℕ × ℕ → ℝ) {i j : ℕ} (hij : K < i + j) :
    mixedPartial i j (jetPolynomial K c) = 0 := by
  show mixedPartial i j (fun z => ∑ q : JetIndex K, c q.exponents * monomialValue z q.exponents) = _
  rw [mixedPartial_sum (h := fun (q : JetIndex K) z => c q.exponents * monomialValue z q.exponents)
    _ (fun q => contDiff_const.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _)))]
  funext z
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [mixedPartial_monomialValue]
  have hq : q.exponents.1 + q.exponents.2 ≤ K := q.2
  rcases (show q.exponents.1 < i ∨ q.exponents.2 < j by omega) with h | h <;>
    simp [Nat.descFactorial_of_lt h]

/-- A polynomial whose derivatives up to its degree vanish at some point vanishes. -/
theorem mixedPartial_jetPolynomial_eq_zero (K : ℕ) (c : ℕ × ℕ → ℝ) (x : ℝ × ℝ)
    (h : ∀ i j, i + j ≤ K → mixedPartial i j (jetPolynomial K c) x = 0) (i j : ℕ) :
    mixedPartial i j (jetPolynomial K c) = 0 := by
  suffices H : ∀ d i j, K + 1 ≤ i + j + d → mixedPartial i j (jetPolynomial K c) = 0 from
    H (K + 1) i j (by omega)
  intro d
  induction d with
  | zero => exact fun i j hij => mixedPartial_jetPolynomial_of_lt K c (by omega)
  | succ d ih =>
    intro i j hij
    by_cases hlt : K < i + j
    · exact mixedPartial_jetPolynomial_of_lt K c hlt
    have hs := contDiff_jetPolynomial K c
    have hd : ∀ z, fderiv ℝ (mixedPartial i j (jetPolynomial K c)) z = 0 := fun z => by
      have h1 : planePartial false (mixedPartial i j (jetPolynomial K c)) z = 0 := by
        rw [planePartial_false_mixedPartial, ih _ _ (by omega)]; rfl
      have h2 : planePartial true (mixedPartial i j (jetPolynomial K c)) z = 0 := by
        rw [planePartial_true_mixedPartial hs, ih _ _ (by omega)]; rfl
      exact norm_le_zero_iff.1 ((norm_le_planeVector _).trans (le_of_eq (by
        simp only [planePartial] at h1 h2
        simp [h1, h2])))
    funext z
    rw [is_const_of_fderiv_eq_zero ((contDiff_mixedPartial hs i j).differentiable (by simp)) hd z x,
      h i j (by omega)]
    rfl

/-- Polynomials of degree at most `M` realise all jets of order `M` at every point. -/
theorem exists_jetAt_jetPolynomial_eq (r : ℕ) (x : ℝ × ℝ) (v : JetSpace r) :
    ∃ p : JetSpace r, ∀ q : JetIndex (jetOrder r + 1),
      jetAt (jetPolynomial (jetOrder r + 1) (jetCoeff p)) x q.exponents = v q := by
  let T : JetSpace r →ₗ[ℝ] JetSpace r :=
    { toFun := fun p q => ∑ a : JetIndex (jetOrder r + 1),
        p a * jetAt (fun z => 1 * monomialValue z a.exponents) x q.exponents
      map_add' := fun p p' => funext fun q => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a p => funext fun q => by simp [mul_assoc, Finset.mul_sum] }
  have hT : ∀ p q, jetAt (jetPolynomial (jetOrder r + 1) (jetCoeff p)) x q = ∑ a,
      p a * jetAt (fun z => 1 * monomialValue z (JetIndex.exponents a)) x q := fun p q => by
    simp only [jetAt]
    rw [show jetPolynomial (jetOrder r + 1) (jetCoeff p) = fun z =>
        ∑ a : JetIndex (jetOrder r + 1), jetCoeff p a.exponents * monomialValue z a.exponents
      from rfl, mixedPartial_sum (h := fun (a : JetIndex (jetOrder r + 1)) z =>
        jetCoeff p a.exponents * monomialValue z a.exponents) _
        (fun a => contDiff_const.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _))),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : jetCoeff p a.exponents = p a := by
      rw [jetCoeff, dif_pos (show a.exponents.1 + a.exponents.2 ≤ jetOrder r + 1 from a.2)]
      rfl
    rw [ha, mixedPartial_monomialValue, mixedPartial_monomialValue]
    ring
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun p hp => funext fun a => by
    have hz : ∀ i j, i + j ≤ jetOrder r + 1 →
        mixedPartial i j (jetPolynomial (jetOrder r + 1) (jetCoeff p)) x = 0 := fun i j hij => by
      have h0 : jetAt (jetPolynomial (jetOrder r + 1) (jetCoeff p)) x (i, j) = 0 := by
        rw [hT]
        simpa [T] using congrFun hp (JetIndex.mk i j hij)
      rw [jetAt, div_eq_zero_iff] at h0
      exact h0.resolve_right (by positivity)
    have := congrFun (mixedPartial_jetPolynomial_eq_zero _ _ x hz a.exponents.1 a.exponents.2) 0
    rw [mixedPartial_jetPolynomial_zero _ _
      (show a.exponents.1 + a.exponents.2 ≤ jetOrder r + 1 from a.2)] at this
    simp only [Pi.zero_apply, mul_eq_zero] at this
    have hc := this.resolve_right (by positivity)
    rw [jetCoeff, dif_pos (show a.exponents.1 + a.exponents.2 ≤ jetOrder r + 1 from a.2)] at hc
    exact hc
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective.1 hinj) v
  exact ⟨p, fun q => (hT p q.exponents).trans (congrFun hp q)⟩

end CobordismLow
