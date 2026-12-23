/-
Tests for the pairing of states of a polarised manifold and of its reverse.
-/
import Canon.FieldTheoryResults.BVBFV.BoundaryPairing
import Canon.FieldTheory.BVBFV.GluedState
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.Manifold.CechDeRham.WedgeTwo
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.OneFieldValue
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.TwoFieldValue
import Canon.Lemmas.QuantisationTheory.BVBFV.PairingMirror
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteStates
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteTensor
import Canon.Lemmas.FieldTheoryResults.BVBFV.PointFunctionals
import Canon.Lemmas.FieldTheoryResults.BVBFV.PrincipalPart
import Canon.FieldTheoryResults.BVBFV.StateSpace.Sanity
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.SingularKernels

/-!
# Tests for the boundary pairing

On finitely many signed points every formal functional has principal kernels, determined at
distinct points, and the pairing exists, is unique and in degree `k` is `ħ ^ k i ^ k / k!` times a
signed sum over `k`-tuples of distinct points of products of values on point fields.  So the values
at one end of an interval pair to `± i ħ` with the sign of the end, for either representation,
values at different ends to zero, and the products over both ends to `-ħ ^ 2`.  The value of two
fields at one point has no principal part, so this state, which is not zero, pairs to zero with
every state.  In every dimension principal kernels are determined at distinct points, and the
integral of a field of top degree has the kernel one.  The sign of Wick's rule is the one of the
seam contraction, and for one pair the two representations differ by the signs of exchanging the
functionals, the orientation and the kernels.

In every dimension the integrals of two fields against forms of complementary degrees pair to
`i ħ` times a sign times the integral of the forms' product, so some pairing is not zero on every
non-empty manifold, and on a curve some products of two fields with odd kernels pair to minus
one at `ħ ^ 2`.  Two states have exactly one pairing, whatever kernels compute
it, only finitely many divisions of the order contributing, and a functional without principal
part pairs to zero.  On a curve some functionals have principal kernels with a divergent product,
and no pairing.  A kernel stands to the left of the fields, and the kernel of the first
functional before the second: behind the fields it takes the sign of its degree times theirs.
Seen from the other functional, with its orientation, the summands of the pairing change by the
Koszul sign of the two functionals alone.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.BoundaryPairingSanity

open MeasureTheory
open scoped Manifold ContDiff
open _root_.BVBFV PointFunctional

set_option maxSynthPendingDepth 3

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {N : Type} [TopologicalSpace N] [DiscreteTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} {aPart : Set N} {k : ℕ}

/-- The form degree zero at every point. -/
abbrev zeroDegree (k : ℕ) : Fin k → Fin (0 + 1) :=
  fun _ => 0

/-- The sign of a tuple of points. -/
def tupleSign (oN : Manifold.Orientation (𝓡 0) N) (y : Fin k → N) : ℝ :=
  ∏ a, pointSign oN (y a)

omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
theorem tupleSign_mul_self (oN : Manifold.Orientation (𝓡 0) N) (y : Fin k → N) :
    tupleSign oN y * tupleSign oN y = 1 := by
  rw [tupleSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ => ?_
  unfold pointSign Manifold.frameSign
  split_ifs <;> norm_num

/-! ### Values of kernels -/

/-- The value of a kernel at a configuration of points. -/
def kernelValue (κ : ComplexKernel 0 N k) (y : Fin k → N) : ℂ :=
  kernelPairing (fun _ => []) κ Fin.elim0 y 0

omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
/-- The integrand of fields against a kernel is the product of their values times the kernel. -/
theorem kernelPairing_fields (b : Fin k → Bool) (i : Fin k → ι)
    (β : ∀ a, KindForms 0 N aPart (oneLetter (b a) (i a) (zeroDegree k a)))
    (κ : ComplexKernel 0 N k) (y : Fin k → N) :
    kernelPairing (fun y => List.ofFn fun a =>
        (⟨(zeroDegree k a : ℕ),
          (show EuclideanSpace ℝ (Fin 0) [⋀^Fin (zeroDegree k a : ℕ)]→L[ℝ] ℝ from
            (β a).1 (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩ :
              HomForm (PowerVector 0 k))) κ Fin.elim0 y 0 =
      ((∏ a, (β a).1 (y a) fun _ => 0 : ℝ) : ℂ) * kernelValue κ y := by
  rw [QuantisationTheory.BVBFV.kernelPairing_eq_append,
    QuantisationTheory.BVBFV.degreeSum_fields]
  simp only [Fin.val_eq_zero, Finset.sum_const_zero, mul_zero, pow_zero, one_mul, kernelValue,
    kernelPairing]
  erw [wedgeValue_ofFn_append (V := PowerVector 0 k), wedgeValue_ofFn_append (V := PowerVector 0 k)]
  have h : ∀ P x y : ℝ, ((P * x : ℝ) : ℂ) + Complex.I * ((P * y : ℝ) : ℂ) =
      (P : ℂ) * (x + Complex.I * y) := fun P x y => by push_cast; ring
  exact h _ _ _

omit [TopologicalSpace N] [DiscreteTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N] in
/-- The product of two kernels has the product of their values. -/
theorem kernelsProduct_eq (κ κ' : ComplexKernel 0 N k) (x : Fin 0 → Empty) (y : Fin k → N) :
    kernelsProduct κ κ' x y 0 = kernelValue κ y * kernelValue κ' y := by
  simp only [kernelsProduct, kernelPairing, kernelValue]
  simp only [wedgeValue_pair (show 0 * (0 + 1) + k * 0 = 0 by simp)]
  push_cast
  ring

variable {F : List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ}

/-! ### Principal kernels -/

variable {oN : Manifold.Orientation (𝓡 0) N}

/-- **A principal kernel is determined at distinct points**: it is the sign of the points times
the value on their point fields. -/
theorem IsPrincipalKernel.kernelValue_eq [Fintype N] [DecidableEq N]
    (hF : F ∈ formalFunctions (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    {b : Fin k → Bool} {i : Fin k → ι} {e : ℤ} {κ : ComplexKernel 0 N k}
    (hκ : IsPrincipalKernel aPart oN F b i (zeroDegree k) e κ) {y : Fin k → N}
    (hy : Function.Injective y) :
    kernelValue κ y = (tupleSign oN y : ℂ) * (F (pointFields aPart b i y)).coeff e := by
  by_cases hall : ∀ a, y a ∈ bif b a then aPart else aPartᶜ
  swap
  · obtain ⟨h1, h2⟩ := hκ.1 y hall
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    rw [map_pointFields_eq_zero hF b i ha]
    simp [kernelValue, kernelPairing, h1, h2]
    rw [wedgeValue_cons_no_vectors]
    simp
  have hdis : ∀ a a', a ≠ a' → ∀ z,
      (pointField (bif b a then aPart else aPartᶜ) (y a)).1 z = 0 ∨
        (pointField (bif b a' then aPart else aPartᶜ) (y a')).1 z = 0 := by
    intro a a' h z
    by_cases hz : z = y a
    · refine Or.inr (ContinuousAlternatingMap.ext fun v => ?_)
      simp [pointField, hz, hy.ne h]
    · refine Or.inl (ContinuousAlternatingMap.ext fun v => ?_)
      simp [pointField, hz]
  have hi := (hκ.2.2.2 fun a => pointField (bif b a then aPart else aPartᶜ) (y a)).2 hdis
  erw [configurationIntegral_eq_sum_injective, Finset.sum_eq_single y] at hi
  · rw [if_pos hy] at hi
    erw [kernelPairing_fields] at hi
    have h1 : (∏ a, (pointField (bif b a then aPart else aPartᶜ) (y a)).1 (y a) fun _ => 0) = 1 :=
      Finset.prod_eq_one fun a _ => by simp [pointField, hall a]
    erw [h1] at hi
    rw [Complex.ofReal_one, one_mul] at hi
    change (F (pointFields aPart b i y)).coeff e = (tupleSign oN y : ℂ) * kernelValue κ y at hi
    rw [hi, ← mul_assoc, ← Complex.ofReal_mul, tupleSign_mul_self, Complex.ofReal_one, one_mul]
  · intro z _ hz
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hz
    split_ifs
    · erw [kernelPairing_fields]
      refine mul_eq_zero_of_right _ (mul_eq_zero_of_left (Complex.ofReal_eq_zero.2
        (Finset.prod_eq_zero (Finset.mem_univ a) ?_)) _)
      classical
      exact (pointValue_pointField _ (z a) (y a)).trans (if_neg fun h => ha h.1)
    · rfl
  · exact fun h => absurd (Finset.mem_univ y) h

/-- The kernel of degree zero with given values. -/
def valueKernel (v : (Fin k → N) → ℂ) : ComplexKernel 0 N k :=
  ⟨0, fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (v y).re,
    fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (v y).im⟩

omit [TopologicalSpace N] [DiscreteTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N] in
theorem kernelValue_valueKernel (v : (Fin k → N) → ℂ) (y : Fin k → N) :
    kernelValue (valueKernel v) y = v y := by
  have h : ∀ (r : ℝ) (w : Fin 0 → PowerVector 0 k), wedgeValue
      [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) r⟩ : HomForm (PowerVector 0 k))]
        w = r := fun r w => by
    rw [wedgeValue_cons_no_vectors, wedgeValue_nil_no_vectors, mul_one]
    rfl
  simp only [kernelValue, kernelPairing, valueKernel]
  erw [h, h]
  rw [mul_comm]
  exact Complex.re_add_im _

/-- **Every formal functional on signed points has principal kernels**, whatever it does on
coinciding points. -/
theorem exists_isPrincipalKernel [Fintype N] [DecidableEq N]
    (hF : F ∈ formalFunctions (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ) :
    ∃ κ, IsPrincipalKernel aPart oN F b i (zeroDegree k) e κ := by
  refine ⟨valueKernel fun y => (tupleSign oN y : ℂ) * (F (pointFields aPart b i y)).coeff e,
    fun y hy => ?_, fun y c w => ?_, ⟨?_, ?_⟩, fun β =>
      ⟨isConfigurationIntegrable_of_dim_zero _ _ _, fun hβ => ?_⟩⟩
  · push Not at hy
    obtain ⟨a, ha⟩ := hy
    constructor <;>
      (ext v; simp [valueKernel, map_pointFields_eq_zero hF b i ha]; rfl)
  · simp [valueKernel]
    constructor <;> exact congrArg _ (funext fun a => a.elim0)
  · exact fun c => contDiffOn_point _ _
  · exact fun c => contDiffOn_point _ _
  erw [configurationIntegral_eq_sum_injective]
  have hx := map_fields hF [] b i β
  simp only [List.nil_append] at hx
  refine (congrArg (fun s => HahnSeries.coeff s e) hx).trans ?_
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coeff_algebraMap_mul]
  split_ifs with hy
  · erw [kernelPairing_fields, kernelValue_valueKernel]
    show _ = (tupleSign oN y : ℂ) * _
    rw [mul_left_comm _ ((∏ a, _ : ℝ) : ℂ),
      ← mul_assoc (tupleSign oN y : ℂ), ← Complex.ofReal_mul, tupleSign_mul_self,
      Complex.ofReal_one, one_mul]
    rfl
  · rw [Finset.prod_eq_zero_iff.2 ?_, Complex.ofReal_zero, zero_mul]
    simp only [Function.Injective, not_forall] at hy
    obtain ⟨a, a', he, hne⟩ := hy
    rcases hβ a a' hne (y a) with h | h
    · exact ⟨a, Finset.mem_univ a, (congrArg (fun f => f fun _ => 0) h : _)⟩
    · exact ⟨a', Finset.mem_univ a', by rw [← he]; exact (congrArg (fun f => f fun _ => 0) h : _)⟩

/-! ### The pairing on signed points -/

/-- On points every sign of Wick's rule is `(-1) ^ (k + C(k, 2))`. -/
theorem pairingSign_of_dim_zero (b : Fin k → Bool) :
    pairingSign 0 b (zeroDegree k) = (-1) ^ (k + k.choose 2) := by
  have hπ : ∀ a, pairingParity 0 (b a) (zeroDegree k a) = 1 := fun a => by
    cases h : b a <;> simp [pairingParity]
  have hs : (∑ a : Fin k, ((Finset.univ.filter fun a' => a < a').card : ℤ)) = (k.choose 2 : ℕ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun a => k - 1 - a), Finset.sum_range_reflect (fun a => a) k,
      Finset.sum_range_id, Nat.choose_two_right]
  have hi : interleavingSign 0 (zeroDegree k) = 1 := by simp [interleavingSign]
  simp only [pairingSign, hπ, hi, mul_one, one_mul]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, ite_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hs, ← Nat.cast_add, Int.cast_negOnePow_natCast]

variable {G : List (boundarySpace 0 N ι aPartᶜ).Point → LaurentSeries ℂ}

variable (oN F G k) in
/-- The signed sum over tuples of distinct points of the products of values on point fields. -/
def pointsPairing [Fintype N] [DecidableEq N] [Fintype ι] : LaurentSeries ℂ :=
  ∑ i : Fin k → ι, ∑ b : Fin k → Bool, ∑ y : Fin k → N,
    if Function.Injective y then
      (tupleSign oN y : ℂ) • (F (pointFields aPart b i y) *
        G (pointFields aPartᶜ (fun a => !b a) i y))
    else 0

/-- **On signed points the pairing exists, is unique and is in each degree `k` the sum over
distinct points**, times `i ^ k (-1) ^ C(k, 2) / k!` and `ħ ^ k`. -/
theorem isDegreePairing_iff [Fintype N] [DecidableEq N] [Fintype ι]
    (hF : F ∈ formalFunctions (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (hG : G ∈ formalFunctions (boundarySpace 0 N ι aPartᶜ) (LaurentSeries ℂ))
    (z : ℕ → LaurentSeries ℂ) :
    IsDegreePairing aPart oN F G z ↔ ∀ k : ℕ,
      z k = HahnSeries.single (k : ℤ) (Complex.I ^ k * (-1) ^ k.choose 2 / k.factorial) *
        pointsPairing k F oN G := by
  refine forall_congr' fun k => ?_
  have hq : ∀ q : Fin k → Fin (0 + 1), q = zeroDegree k := fun q =>
    funext fun a => Fin.ext (by simp)
  have hrev : (fun a => (zeroDegree k a).rev) = zeroDegree k := hq _
  have hc : ∀ K : ℂ, (Complex.I * (-1) ^ (0 + 1)) ^ k / K * (-1) ^ (k + k.choose 2) =
      Complex.I ^ k * (-1) ^ k.choose 2 / K := fun K => by
    have hsq : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [zero_add, pow_one, mul_pow, pow_add]
    calc Complex.I ^ k * (-1) ^ k / K * ((-1) ^ k * (-1) ^ k.choose 2)
        = Complex.I ^ k * (-1) ^ k.choose 2 / K * ((-1 : ℂ) ^ k * (-1) ^ k) := by ring
      _ = _ := by rw [hsq, mul_one]
  -- the right side, for any choice of kernels
  have key : ∀ (κ κ' : (Fin k → Bool) → (Fin k → ι) → (Fin k → Fin (0 + 1)) → ℤ →
        ComplexKernel 0 N k),
      (∀ b i q e, IsPrincipalKernel aPart oN F b i q e (κ b i q e) ∧
        IsPrincipalKernel aPartᶜ oN G (fun a => !b a) i (fun a => (q a).rev) e (κ' b i q e)) →
      ∀ e : ℤ, (Complex.I * (-1) ^ (0 + 1)) ^ k / (k.factorial : ℂ) *
        ∑ i : Fin k → ι, ∑ᶠ e₁ : ℤ,
          configurationIntegral (emptyOrientation 0) oN (fun x y w =>
            ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (0 + 1),
              pairingSign 0 b q * kernelsProduct (κ b i q e₁) (κ' b i q (e - e₁ - k)) x y w) =
      (HahnSeries.single (k : ℤ) (Complex.I ^ k * (-1) ^ k.choose 2 / k.factorial) *
        pointsPairing k F oN G).coeff e := by
    intro κ κ' hk e
    have hR : (HahnSeries.single (k : ℤ) (Complex.I ^ k * (-1) ^ k.choose 2 / k.factorial) *
        pointsPairing k F oN G).coeff e =
        Complex.I ^ k * (-1) ^ k.choose 2 / k.factorial *
          (pointsPairing k F oN G).coeff (e - k) := by
      conv_lhs => rw [show e = (e - k) + k from (sub_add_cancel e _).symm]
      exact HahnSeries.coeff_single_mul_add
    have hint : ∀ i e₁, configurationIntegral (emptyOrientation 0) oN (fun x y w =>
        ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (0 + 1),
          pairingSign 0 b q * kernelsProduct (κ b i q e₁) (κ' b i q (e - e₁ - k)) x y w) =
        (-1) ^ (k + k.choose 2) * ∑ b : Fin k → Bool, ∑ y : Fin k → N,
          if Function.Injective y then (tupleSign oN y : ℂ) *
            ((F (pointFields aPart b i y)).coeff e₁ *
              (G (pointFields aPartᶜ (fun a => !b a) i y)).coeff (e - k - e₁)) else 0 := by
      intro i e₁
      rw [configurationIntegral_eq_sum_injective, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hy
      · show (tupleSign oN y : ℂ) * _ = _
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_eq_single (zeroDegree k) fun q hq' => absurd (hq q) hq',
          pairingSign_of_dim_zero, kernelsProduct_eq,
          IsPrincipalKernel.kernelValue_eq hF (hk b i (zeroDegree k) e₁).1 hy]
        have h2 := (hk b i (zeroDegree k) (e - e₁ - k)).2
        rw [hrev] at h2
        rw [IsPrincipalKernel.kernelValue_eq hG h2 hy, sub_right_comm e e₁]
        have hs : (tupleSign oN y : ℂ) * (tupleSign oN y : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, tupleSign_mul_self, Complex.ofReal_one]
        linear_combination ((-1 : ℂ) ^ (k + k.choose 2) * (tupleSign oN y : ℂ) *
          (F (pointFields aPart b i y)).coeff e₁ *
          (G (pointFields aPartᶜ (fun a => !b a) i y)).coeff (e - k - e₁)) * hs
      · simp
    simp only [hint]
    rw [hR, ← hc, mul_assoc ((Complex.I * (-1) ^ (0 + 1)) ^ k / (k.factorial : ℂ))]
    refine congrArg (HMul.hMul _) ?_
    rw [pointsPairing, HahnSeries.coeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_finsum]
    refine congrArg (HMul.hMul _) ?_
    rw [HahnSeries.coeff_sum]
    have hfin : ∀ b : Fin k → Bool, ∀ y : Fin k → N,
        (Function.support fun e₁ : ℤ => if Function.Injective y then (tupleSign oN y : ℂ) *
          ((F (pointFields aPart b i y)).coeff e₁ *
            (G (pointFields aPartᶜ (fun a => !b a) i y)).coeff (e - k - e₁)) else 0).Finite := by
      intro b y
      split_ifs
      · exact finite_support_mul _ _ _ _
      · simp
    rw [finsum_sum_comm _ _ fun b _ => ?_]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [HahnSeries.coeff_sum, finsum_sum_comm _ _ fun y _ => hfin b y]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_mul_finsum, mul_finsum]
      · simp
    · refine (Set.finite_iUnion fun y : Fin k → N => hfin b y).subset fun e₁ he => ?_
      simp only [Set.mem_iUnion, Function.mem_support] at he ⊢
      by_contra hn
      push Not at hn
      exact he (Finset.sum_eq_zero fun y _ => hn y)
  constructor
  · rintro ⟨κ, κ', hk, -, hz⟩
    exact HahnSeries.ext (funext fun e => (hz e).trans (key κ κ' hk e))
  · intro hw
    rw [hw]
    have h1 := fun b i e => exists_isPrincipalKernel (oN := oN) (k := k) hF b i e
    have h2 := fun b i e => exists_isPrincipalKernel (oN := oN) (k := k) hG b i e
    choose κ hκ using h1
    choose κ' hκ' using h2
    have hk : ∀ (b : Fin k → Bool) (i : Fin k → ι) (q : Fin k → Fin (0 + 1)) (e : ℤ),
        IsPrincipalKernel aPart oN F b i q e (κ b i e) ∧
          IsPrincipalKernel aPartᶜ oN G (fun a => !b a) i (fun a => (q a).rev) e
            (κ' (fun a => !b a) i e) := fun b i q e => by
      obtain rfl := hq q
      rw [hrev]
      exact ⟨hκ b i e, hκ' _ i e⟩
    exact ⟨fun b i _ e => κ b i e, fun b i _ e => κ' (fun a => !b a) i e, hk,
      fun i e e' => isConfigurationIntegrable_of_dim_zero _ _ _,
      fun e => (key _ _ hk e).symm⟩

/-- In degree zero the pairing is the product of the constant terms. -/
theorem isDegreePairing_zero [Fintype N] [DecidableEq N] [Fintype ι]
    (hF : F ∈ formalFunctions (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (hG : G ∈ formalFunctions (boundarySpace 0 N ι aPartᶜ) (LaurentSeries ℂ))
    {z : ℕ → LaurentSeries ℂ} (h : IsDegreePairing aPart oN F G z) : z 0 = F [] * G [] := by
  rw [(isDegreePairing_iff hF hG z).1 h 0]
  simp [pointsPairing, pointFields, tupleSign, Function.injective_of_subsingleton]

/-- **On `m` points the formal sum over degrees is a finite one**: nothing is paired above degree
`m`, so there the pairing is the Laurent series that the terms add up to. -/
theorem isDegreePairing_eq_zero_of_card_lt [Fintype N] [DecidableEq N] [Fintype ι]
    (hF : F ∈ formalFunctions (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (hG : G ∈ formalFunctions (boundarySpace 0 N ι aPartᶜ) (LaurentSeries ℂ))
    {z : ℕ → LaurentSeries ℂ} (h : IsDegreePairing aPart oN F G z) {k : ℕ}
    (hk : Fintype.card N < k) : z k = 0 := by
  rw [(isDegreePairing_iff hF hG z).1 h k]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun y _ => if_neg fun hy => ?_)
  have := Fintype.card_le_of_injective y hy
  simp only [Fintype.card_fin] at this
  omega

/-! ### Values at the ends of the interval -/

omit [T2Space N] [CompactSpace N] in
/-- The sum over points for two values at points. -/
theorem pointsPairing_endValue [Fintype N] [DecidableEq N] (y₀ y₁ : N) (p p' : ℤ) (c c' : ℂ) :
    pointsPairing 1 (endValue aPart () y₀ p c) oN (endValue aPartᶜ () y₁ p' c') =
      if y₀ = y₁ then HahnSeries.single (p + p') ((pointSign oN y₀ : ℂ) * c * c') else 0 := by
  classical
  rw [pointsPairing, Fintype.sum_unique]
  simp only [endValue_pointFields, true_and,
    if_pos (Function.injective_of_subsingleton _)]
  rw [Finset.sum_comm, Finset.sum_eq_single (fun _ => y₀) (fun y _ hy => ?_)
    (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (fun _ => decide (y₀ ∈ aPart)) (fun b _ hb => ?_)
    (fun h => absurd (Finset.mem_univ _) h)]
  · by_cases h : y₀ = y₁
    · subst h
      by_cases hA : y₀ ∈ aPart <;>
        simp [hA, tupleSign, mul_assoc] <;> ext e <;>
        rcases eq_or_ne e (p + p') with rfl | he <;> simp [*]
    · simp [h, Ne.symm h]
  · have hne : b 0 ≠ decide (y₀ ∈ aPart) := fun e => hb (funext fun a => by
      rw [Subsingleton.elim a 0, e])
    cases hb0 : b 0 <;> by_cases hA : y₀ ∈ aPart <;> simp_all
  · have hne : y₀ ≠ y 0 := fun e => hy (funext fun a => by rw [Subsingleton.elim a 0, e])
    exact Finset.sum_eq_zero fun b _ => by simp [hne]

/-- **The values at the same point pair to `i ħ` times its sign, at two points to zero**, in both
representations. -/
theorem isDegreePairing_endValue [Fintype N] [DecidableEq N] (y₀ y₁ : N) (p p' : ℤ) (c c' : ℂ)
    (z : ℕ → LaurentSeries ℂ) :
    IsDegreePairing aPart oN (endValue aPart () y₀ p c) (endValue aPartᶜ () y₁ p' c') z ↔
      z = Pi.single (1 : ℕ) (if y₀ = y₁ then HahnSeries.single (p + p' + 1)
        (Complex.I * (pointSign oN y₀ : ℂ) * c * c') else 0) := by
  classical
  rw [isDegreePairing_iff (endValue_mem _ _ _ _) (endValue_mem _ _ _ _), funext_iff]
  refine forall_congr' fun k => ?_
  rcases eq_or_ne k 1 with rfl | hk
  swap
  · have h0 : pointsPairing k (endValue aPart () y₀ p c) oN (endValue aPartᶜ () y₁ p' c') = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun y _ => ?_
      rw [endValue_of_length () y₀ p c (by simpa [pointFields] using hk), zero_mul, smul_zero,
        ite_self]
    rw [h0, mul_zero, Pi.single_eq_of_ne hk]
  rw [Pi.single_eq_same, pointsPairing_endValue]
  simp only [Nat.cast_one, pow_one, Nat.factorial_one,
    Nat.choose_eq_zero_of_lt one_lt_two, pow_zero, mul_one, div_one]
  split_ifs
  · rw [HahnSeries.single_mul_single, add_comm (1 : ℤ)]
    simp only [mul_assoc]
  · rw [mul_zero]

open IntervalModel

/-- The ends are finitely many. -/
local instance : Fintype Ends :=
  Fintype.ofEquiv Bool
    ⟨fun b => bif b then Sum.inr 0 else Sum.inl 0, Sum.elim (fun _ => false) fun _ => true,
      fun b => by cases b <;> rfl, fun y => by rcases y with y | y <;> simp [Subsingleton.elim y 0]⟩

open scoped Classical in
/-- **Over the left end the pairing is `-i ħ`, over the right `i ħ`, across zero.** -/
theorem isDegreePairing_ends :
    IsDegreePairing (∅ : Set Ends) oEnds (endValue ∅ () leftEnd 0 1)
        (endValue ∅ᶜ () leftEnd 0 1) (Pi.single (1 : ℕ) (HahnSeries.single (1 : ℤ) (-Complex.I))) ∧
      IsDegreePairing (∅ : Set Ends) oEnds (endValue ∅ () rightEnd 0 1)
        (endValue ∅ᶜ () rightEnd 0 1) (Pi.single (1 : ℕ) (HahnSeries.single (1 : ℤ) Complex.I)) ∧
      IsDegreePairing (∅ : Set Ends) oEnds (endValue ∅ () leftEnd 0 1)
        (endValue ∅ᶜ () rightEnd 0 1) 0 := by
  refine ⟨(isDegreePairing_endValue _ _ _ _ _ _ _).2 ?_,
    (isDegreePairing_endValue _ _ _ _ _ _ _).2 ?_, (isDegreePairing_endValue _ _ _ _ _ _ _).2 ?_⟩
  · rw [if_pos rfl]
    erw [pointSign_left]
    simp
  · rw [if_pos rfl]
    erw [pointSign_right]
    simp
  · rw [if_neg (by simp), Pi.single_zero]

/-- A pairing with the wrong sign of an end is none. -/
theorem not_isDegreePairing_leftEnd :
    ¬ IsDegreePairing (∅ : Set Ends) oEnds (endValue ∅ () leftEnd 0 1)
      (endValue ∅ᶜ () leftEnd 0 1) (Pi.single (1 : ℕ) (HahnSeries.single (1 : ℤ) Complex.I)) := by
  classical
  intro h
  rw [isDegreePairing_endValue, if_pos rfl] at h
  replace h := congrFun h 1
  rw [Pi.single_eq_same, Pi.single_eq_same] at h
  erw [pointSign_left] at h
  have := congrArg (fun s => HahnSeries.coeff s (1 : ℤ)) h
  simp at this
  exact Complex.I_ne_zero (by linear_combination this / 2)

open scoped Classical in
/-- The sum over points for the products of the values at both ends. -/
theorem pointsPairing_bothEnds :
    pointsPairing 2 (mul (endValue (∅ : Set Ends) () leftEnd 0 1) (endValue ∅ () rightEnd 0 1))
      oEnds
      (mul (endValue (∅ : Set Ends)ᶜ () leftEnd 0 1) (endValue ∅ᶜ () rightEnd 0 1)) =
      HahnSeries.single 0 (-2) := by
  have hmem : ∀ s : Set Ends, mul (endValue s () leftEnd 0 1) (endValue s () rightEnd 0 1) ∈
      formalFunctions (boundarySpace 0 Ends Unit s) (LaurentSeries ℂ) := fun s =>
    _root_.BVBFV.mul_mem (endValue_mem _ _ _ _) (endValue_mem _ _ _ _)
  rw [pointsPairing, Fintype.sum_unique, Fintype.sum_eq_single (fun _ => false) fun b hb => ?_]
  swap
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hb
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [map_pointFields_eq_zero (hmem _) b _ (a := a) (by simp [Bool.eq_true_of_not_eq_false ha]),
      zero_mul, smul_zero, ite_self]
  have hlr : leftEnd ≠ rightEnd := by simp
  rw [Finset.sum_eq_add (![leftEnd, rightEnd]) ![rightEnd, leftEnd]
    (fun h => hlr (congrFun h 0)) (fun y _ hy => if_neg fun hi => ?_) (by simp) (by simp)]
  swap
  · have h01 := hi.ne (show (0 : Fin 2) ≠ 1 by decide)
    rcases h0 : y 0 with u | u <;> rcases h1 : y 1 with v | v <;>
      simp [h0, h1, Subsingleton.elim u 0, Subsingleton.elim v 0] at h01 hy <;>
      simp [funext_iff, Fin.forall_fin_two, h0, h1, Subsingleton.elim u 0,
        Subsingleton.elim v 0] at hy
  simp only [Function.Injective, Fin.forall_fin_two, Unique.eq_default]
  simp [mul_endValue_pointFields, endValue_pointFields, hlr, hlr.symm, tupleSign,
    Fin.prod_univ_two]
  erw [pointSign_left, pointSign_right]
  norm_num
  exact (map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 2).symm

open scoped Classical in
/-- **The products over both ends pair to `-ħ ^ 2`**: two pairs exchange with a sign and are
counted once. -/
theorem isDegreePairing_bothEnds :
    ∃ z, IsDegreePairing (∅ : Set Ends) oEnds
      (mul (endValue ∅ () leftEnd 0 1) (endValue ∅ () rightEnd 0 1))
      (mul (endValue ∅ᶜ () leftEnd 0 1) (endValue ∅ᶜ () rightEnd 0 1)) z ∧
      z 2 = HahnSeries.single 2 (-1) := by
  have hmem : ∀ s : Set Ends, mul (endValue s () leftEnd 0 1) (endValue s () rightEnd 0 1) ∈
      formalFunctions (boundarySpace 0 Ends Unit s) (LaurentSeries ℂ) := fun s =>
    _root_.BVBFV.mul_mem (endValue_mem _ _ _ _) (endValue_mem _ _ _ _)
  refine ⟨_, (isDegreePairing_iff (hmem _) (hmem _) _).2 fun k => rfl, ?_⟩
  rw [pointsPairing_bothEnds, HahnSeries.single_mul_single, Nat.choose_self, Nat.factorial_two]
  simp [Complex.I_sq]

/-- **Two fields at one point have no principal part**: the value of both at the left end has
kernels, and they vanish at distinct points. -/
theorem kernelValue_samePoint (e : ℤ) :
    (∃ κ, IsPrincipalKernel (∅ : Set Ends) oEnds
      (mul (endValue ∅ true leftEnd 0 1) (endValue ∅ false leftEnd 0 1))
      ![false, false] ![true, false] (zeroDegree 2) e κ) ∧
    ∀ κ, IsPrincipalKernel (∅ : Set Ends) oEnds
      (mul (endValue ∅ true leftEnd 0 1) (endValue ∅ false leftEnd 0 1))
      ![false, false] ![true, false] (zeroDegree 2) e κ →
        ∀ y, Function.Injective y → kernelValue κ y = 0 := by
  classical
  have hF := _root_.BVBFV.mul_mem (endValue_mem (aPart := (∅ : Set Ends)) true leftEnd 0 1)
    (endValue_mem false leftEnd 0 1)
  refine ⟨exists_isPrincipalKernel hF _ _ e, fun κ hκ y hy => ?_⟩
  rw [IsPrincipalKernel.kernelValue_eq hF hκ hy]
  have h01 : y 0 ≠ y 1 := hy.ne (by decide)
  have h : mul (endValue (∅ : Set Ends) true leftEnd 0 1) (endValue ∅ false leftEnd 0 1)
      (pointFields ∅ ![false, false] ![true, false] y) = 0 := by
    simp only [pointFields, List.ofFn_succ, List.ofFn_zero, mul, splits, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    simp [endValue, pointField, letterKind]
    right
    by_cases h0 : leftEnd = y 0
    · exact Or.inr fun h1 => h01 (h0.symm.trans h1)
    · exact Or.inl h0
  rw [h]
  simp

omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
/-- The value at a point is symmetric in the letters: it takes fields of one letter only. -/
theorem isLetterSymmetric_endValue (j : ι) (z : N) (p : ℤ) (c : ℂ) :
    IsLetterSymmetric (endValue aPart j z p c) := by
  have h : ∀ (pre post : List (boundarySpace 0 N ι aPart).Point) (inA : Bool) (u v : List ι)
      (a b : ι) (q : ℕ) (α : sideForms 0 N (bif inA then aPart else aPartᶜ) q),
      endValue aPart j z p c (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post) =
        0 := fun pre post inA u v a b q α => by
    by_cases hl : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := hl
      refine if_neg fun h => ?_
      have := congrArg List.length h
      simp at this
      omega
    · refine endValue_of_length _ _ _ _ fun hl' => hl ?_
      simp only [List.length_append, List.length_cons] at hl'
      exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
  exact fun pre post inA u v a b q α => by rw [h, h, mul_zero]

/-- The product of the values of two fields at the left end. -/
def leftProduct : List (boundarySpace 0 Ends Bool (∅ : Set Ends)).Point → LaurentSeries ℂ :=
  mul (endValue ∅ true leftEnd 0 1) (endValue ∅ false leftEnd 0 1)

/-- It is a state. -/
theorem leftProduct_mem : leftProduct ∈ stateSpace Bool (∅ : Set Ends) Empty Empty.elim oEnds := by
  have h1 := endValue_mem (aPart := (∅ : Set Ends)) true leftEnd 0 1
  have h2 := endValue_mem (aPart := (∅ : Set Ends)) false leftEnd 0 1
  exact (mem_stateSpace_iff_of_dim_zero oEnds).2 ⟨_root_.BVBFV.mul_mem h1 h2,
    isLetterSymmetric_mul h1 h2 (isLetterSymmetric_endValue _ _ _ _)
      (isLetterSymmetric_endValue _ _ _ _)⟩

/-- Its value on two fields. -/
theorem leftProduct_pair (x y : (boundarySpace 0 Ends Bool (∅ : Set Ends)).Point) :
    leftProduct [x, y] = endValue ∅ true leftEnd 0 1 [x] * endValue ∅ false leftEnd 0 1 [y] +
      koszulSign _ ((boundarySpace 0 Ends Bool (∅ : Set Ends)).degree x.1)
          ((boundarySpace 0 Ends Bool (∅ : Set Ends)).degree y.1) *
        (endValue ∅ true leftEnd 0 1 [y] * endValue ∅ false leftEnd 0 1 [x]) := by
  have h : ∀ j : Bool, endValue (∅ : Set Ends) j leftEnd 0 1 [] = 0 := fun j => rfl
  simp [leftProduct, mul, splits, h, GradedSpace.listDegree, add_comm]

/-- **Fields at one point are not paired**: the product of the values of two fields at the left end
is a state and not zero, and its pairing with every state is zero. -/
theorem isDegreePairing_leftProduct_iff :
    leftProduct ≠ 0 ∧ ∀ G ∈ stateSpace Bool (∅ : Set Ends)ᶜ Empty Empty.elim oEnds, ∀ z,
      IsDegreePairing (∅ : Set Ends) oEnds leftProduct G z ↔ z = 0 := by
  classical
  refine ⟨fun h => ?_, fun G hG z => ?_⟩
  · have h1 := congrFun h (pointFields ∅ ![false, false] ![true, false] ![leftEnd, leftEnd])
    simp only [pointFields, List.ofFn_succ, List.ofFn_zero] at h1
    rw [leftProduct_pair] at h1
    simp [endValue, pointField, letterKind] at h1
  · rw [isDegreePairing_iff leftProduct_mem.1 hG.1, funext_iff]
    refine forall_congr' fun k => ?_
    suffices h : pointsPairing k leftProduct oEnds G = 0 by rw [h, mul_zero]; rfl
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero
      fun y _ => ?_
    rw [ite_eq_right_iff]
    intro hy
    suffices h : leftProduct (pointFields ∅ b i y) = 0 by rw [h, zero_mul, smul_zero]
    by_cases hk : k = 2
    · subst hk
      have h0 : ∀ (j : Bool) (a : Fin 2), y a ≠ leftEnd →
          endValue (∅ : Set Ends) j leftEnd 0 1 [⟨Sum.inr (letterKind (b a) (i a)),
            pointField (bif b a then ∅ else ∅ᶜ) (y a)⟩] = 0 := fun j a h => by
        simp [endValue, pointField, Ne.symm h]
      have hv : leftProduct (pointFields ∅ b i y) = leftProduct [⟨Sum.inr (letterKind (b 0) (i 0)),
          pointField (bif b 0 then ∅ else ∅ᶜ) (y 0)⟩, ⟨Sum.inr (letterKind (b 1) (i 1)),
          pointField (bif b 1 then ∅ else ∅ᶜ) (y 1)⟩] := by
        simp [pointFields, List.ofFn_succ]
      rw [hv, leftProduct_pair]
      by_cases h : y 0 = leftEnd
      · have h1 : y 1 ≠ leftEnd := fun h1 => by simpa using hy (h.trans h1.symm)
        rw [h0 _ 1 h1, h0 _ 1 h1]
        simp
      · rw [h0 _ 0 h, h0 _ 0 h]
        simp
    · refine List.sum_eq_zero fun r hr => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      have h := (length_and_degree_of_mem_splits hs).1
      rw [pointFields, List.length_ofFn] at h
      by_cases h1 : s.1.length = 1
      · rw [endValue_of_length (l := s.2.1) _ _ _ _ (by omega), mul_zero, mul_zero]
      · rw [endValue_of_length (l := s.1) _ _ _ _ h1, zero_mul, mul_zero]

/-- A kernel with a wrong value is not principal. -/
theorem not_isPrincipalKernel_double :
    ¬ IsPrincipalKernel (∅ : Set Ends) oEnds (endValue ∅ () rightEnd 0 1) ![false] ![()]
      (zeroDegree 1) 0 (valueKernel fun _ => 2) := by
  classical
  intro h
  have := IsPrincipalKernel.kernelValue_eq (endValue_mem _ _ _ _) h (y := ![rightEnd])
    (Function.injective_of_subsingleton _)
  rw [kernelValue_valueKernel, endValue_pointFields] at this
  simp [tupleSign] at this
  erw [pointSign_right] at this
  norm_num at this

/-- A kernel that does not vanish off the part of its field is not principal. -/
theorem not_isPrincipalKernel_offPart :
    ¬ IsPrincipalKernel (∅ : Set Ends) oEnds (endValue ∅ () rightEnd 0 1) ![true] ![()]
      (zeroDegree 1) 0 (valueKernel fun _ => 2) := by
  classical
  intro h
  have := IsPrincipalKernel.kernelValue_eq (endValue_mem _ _ _ _) h (y := ![rightEnd])
    (Function.injective_of_subsingleton _)
  rw [kernelValue_valueKernel, endValue_pointFields] at this
  simp at this

/-! ### The sign of Wick's rule in every dimension -/

omit [TopologicalSpace N] [DiscreteTopology N] in
/-- For `𝔹`-fields of the first functional it is the sign of the contraction along a seam. -/
theorem pairingSign_eq_contractionSign (n : ℕ) (q : Fin k → Fin (n + 1)) :
    pairingSign n (fun _ => false) q = contractionSign n q 0 * interleavingSign n q := by
  simp [pairingSign, pairingParity, contractionSign, add_comm]

/-- For one pair the representations change places with the orientation: the sign of exchanging
the two factors, of the orientation and of exchanging the two kernels. -/
theorem pairingSign_mirror (n : ℕ) (q : Fin (n + 1)) :
    pairingSign n ![true] ![q] =
      ((((pairingParity n true q + 1 + (q : ℕ) * ((n : ℤ) - (q : ℕ))).negOnePow : ℤˣ) : ℤ) : ℂ) *
        pairingSign n ![false] ![q.rev] := by
  have hq : ((q.rev : Fin (n + 1)) : ℤ) = n - (q : ℕ) := by
    simp [Fin.val_rev]
    omega
  have h1 : ∀ b q', pairingSign n ![b] ![q'] =
      ((((pairingParity n b q' * (1 + (q' : ℕ)) + if b then (n : ℤ) else 0).negOnePow : ℤˣ) : ℤ) :
        ℂ) := fun b q' => by
    simp [pairingSign, interleavingSign, Finset.filter_singleton]
  rw [h1, h1, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  simp only [pairingParity, hq, if_true, Bool.false_eq_true, if_false]
  rcases Int.even_or_odd' ((q : ℕ) : ℤ) with ⟨a, ha | ha⟩ <;>
    rcases Int.even_or_odd' (n : ℤ) with ⟨m, hm | hm⟩ <;>
      simp [ha, hm, parity_simps, ← Int.not_even_iff_odd]

/-- Two points of a curve, fields of degrees zero and one: the odd kernels pass each other. -/
theorem pairingSign_curve : pairingSign 1 ![false, false] ![0, 1] = -1 := by
  simp [pairingSign, pairingParity, interleavingSign, Fin.sum_univ_two, Finset.sum_filter]
  norm_num

section AnyDimension

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- The constant kernel one at one point. -/
def unitKernel (n : ℕ) (M : Type) : ComplexKernel n M 1 :=
  ⟨0, (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1, fun _ => 0)⟩

/-- **In every dimension the integral of a field of top degree has the kernel one**: at its point
the kernel has the complementary degree zero. -/
theorem isPrincipalKernel_integral (oN : Manifold.Orientation (𝓡 n) M)
    {F : List (boundarySpace n M Unit (∅ : Set M)).Point → LaurentSeries ℂ}
    (hF : ∀ β : KindForms n M (∅ : Set M) (oneLetter false () (Fin.last n)),
      (F [⟨Sum.inr (oneLetter false () (Fin.last n)), β⟩]).coeff 0 =
        ((Manifold.integral (𝓡 n) oN β.1 : ℝ) : ℂ)) :
    IsPrincipalKernel (∅ : Set M) oN F (fun _ : Fin 1 => false) (fun _ => ())
      (fun _ => Fin.last n) 0 (unitKernel n M) := by
  refine ⟨fun y h => absurd (fun a => Set.notMem_empty (y a)) h, fun y c w => ?_, ⟨?_, ?_⟩,
    fun β => ?_⟩
  · have hw : (fun a r => c r • w a r) = w := funext fun a => Fin.elim0 a
    rw [hw]
    simp [unitKernel, Fin.val_last]
  · intro c
    refine (contDiffOn_const (c := ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n 1)
      (Fin 0) (1 : ℝ))).congr fun u _ => ?_
    ext v
    rfl
  · intro c
    refine (contDiffOn_const (c := (0 : PowerVector n 1 [⋀^Fin 0]→L[ℝ] ℝ))).congr fun u _ => ?_
    ext v
    rfl
  · obtain ⟨γ, rfl⟩ : ∃ γ, β = fun _ => γ :=
      ⟨β 0, funext fun a => by obtain rfl := Fin.fin_one_eq_zero a; rfl⟩
    have hint := StateSpaceSanity.isConfigurationIntegrable_integrand oN
      (StateSpaceSanity.constantTerm n M 1 fun _ : Fin 1 => (0 : Fin 1))
      (fun _ => StateSpaceSanity.bLetter.inDegree n) fun _ => γ
    have hval := StateSpaceSanity.constantTerm_onePoint oN 1 γ
    suffices heq : kernelPairing (fun y => List.ofFn fun _ : Fin 1 =>
        (⟨n, (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from
          γ.1 (y 0)).compContinuousLinearMap (ContinuousLinearMap.proj 0)⟩ :
            HomForm (PowerVector n 1))) (unitKernel n M) =
        (StateSpaceSanity.constantTerm n M 1 fun _ : Fin 1 => (0 : Fin 1)).integrand
          (fun _ => StateSpaceSanity.bLetter.inDegree n) fun _ => γ by
      have hk : kernelPairing (fun y => List.ofFn fun a : Fin 1 =>
          (⟨((Fin.last n : Fin (n + 1)) : ℕ),
            (show EuclideanSpace ℝ (Fin n) [⋀^Fin ((Fin.last n : Fin (n + 1)) : ℕ)]→L[ℝ] ℝ from
              γ.1 (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩ :
                HomForm (PowerVector n 1))) (unitKernel n M) = _ := Eq.trans (congrArg
        (fun fs => kernelPairing fs (unitKernel n M)) (funext fun y => congrArg List.ofFn
          (funext fun a => by obtain rfl := Fin.fin_one_eq_zero a; rfl))) heq
      refine ⟨?_, fun _ => ?_⟩
      · exact (congrArg (IsConfigurationIntegrable (emptyOrientation n) oN) hk).mpr hint
      · refine ((congrArg (fun l => (F l).coeff 0) ?_).trans (hF γ)).trans (hval.symm.trans ?_)
        · rw [List.ofFn_succ, List.ofFn_zero]
        · exact (congrArg (configurationIntegral (emptyOrientation n) oN) hk).symm
    funext x y w
    have key : ∀ (B : HomForm (PowerVector n 1)), B.1 = 0 * (n + 1) + 1 * n →
        ∀ (one zero : PowerVector n 1 [⋀^Fin 0]→L[ℝ] ℝ), one ![] = 1 → zero ![] = 0 →
        ∀ v : Fin (0 * (n + 1) + 1 * n) → PowerVector n 1,
          (wedgeValue [⟨0, one⟩, B] v : ℂ) + Complex.I * (wedgeValue [⟨0, zero⟩, B] v : ℂ) =
            (wedgeValue [⟨0, one⟩, B] v : ℂ) := fun B hB one zero h₁ h₀ v => by
      rw [wedgeValue_cons_scalar, wedgeValue_cons_scalar, h₁, h₀]
      simp
    simp only [kernelPairing, unitKernel, ConfigurationTerm.integrand,
      StateSpaceSanity.constantTerm, List.ofFn_succ, List.ofFn_zero]
    exact key _ (by simp) _ _ rfl rfl _

/-- The state that integrates a field over the manifold has the kernel one. -/
theorem isPrincipalKernel_fieldIntegral (oN : Manifold.Orientation (𝓡 n) M) :
    IsPrincipalKernel (∅ : Set M) oN (StateSpaceSanity.fieldIntegral oN) (fun _ : Fin 1 => false)
      (fun _ => ()) (fun _ => Fin.last n) 0 (unitKernel n M) := by
  refine isPrincipalKernel_integral oN fun β => ?_
  show (StateSpaceSanity.oneField (StateSpaceSanity.bLetter.inDegree n)
    (StateSpaceSanity.integralValue oN)
      [⟨Sum.inr (StateSpaceSanity.bLetter.inDegree n), β⟩]).coeff 0 = _
  refine (congrArg (fun z => HahnSeries.coeff z 0) (StateSpaceSanity.oneField_self
    (i := StateSpaceSanity.bLetter.inDegree n) (φ := StateSpaceSanity.integralValue oN) β)).trans ?_
  simp [StateSpaceSanity.integralValue]
  rfl

/-- **In every dimension principal kernels are determined at distinct points**: two of one degree
for the same fields agree there. -/
theorem isPrincipalKernel_eq_of_injective {ι : Type} {aPart : Set M} (hA : IsClopen aPart)
    {oN : Manifold.Orientation (𝓡 n) M} {k r : ℕ}
    {F : List (boundarySpace n M ι aPart).Point → LaurentSeries ℂ}
    {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {e : ℤ}
    {κ κ' : ((Fin k → M) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ) ×
      ((Fin k → M) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ)}
    (hκ : IsPrincipalKernel aPart oN F b i q e ⟨r, κ⟩)
    (hκ' : IsPrincipalKernel aPart oN F b i q e ⟨r, κ'⟩) {y : Fin k → M}
    (hy : Function.Injective y) : κ.1 y = κ'.1 y ∧ κ.2 y = κ'.2 y := by
  have h := fun w : Fin r → PowerVector n k =>
    QuantisationTheory.BVBFV.PrincipalKernel.eq_of_injective hA hκ hκ' hy [] [] w
  simp only [List.nil_append, wedgeValue_singleton_apply] at h
  exact ⟨ContinuousAlternatingMap.ext fun w => (h w).1,
    ContinuousAlternatingMap.ext fun w => (h w).2⟩

/-- **The forms of the principal part of a state give principal kernels**: their parts in the
degrees of the fields. -/
theorem isPrincipalKernel_of_hasPrincipalForms {ι : Type} {aPart : Set M} (hA : IsClopen aPart)
    {oN : Manifold.Orientation (𝓡 n) M} {k : ℕ}
    {F : List (boundarySpace n M ι aPart).Point → LaurentSeries ℂ} {b : Fin k → Bool}
    {i : Fin k → ι} {e : ℤ} {κ : List (PointForm n M k)} (h : HasPrincipalForms oN F b i e κ)
    (q : Fin k → Fin (n + 1)) :
    IsPrincipalKernel aPart oN F b i q e (principalKernel aPart b i κ q) :=
  h.isPrincipalKernel hA q

/-- **Two states have exactly one pairing.** -/
theorem existsUnique_isDegreePairing {ι : Type} [Fintype ι] {aPart : Set M}
    (hA : IsClopen aPart) {oN : Manifold.Orientation (𝓡 n) M}
    {F : List (boundarySpace n M ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n M ι aPartᶜ).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim oN) :
    ∃! z, IsDegreePairing aPart oN F G z := by
  obtain ⟨z, hz⟩ := QuantisationTheory.BVBFV.exists_isDegreePairing hA hF hG
  exact ⟨z, hz, fun z' hz' =>
    QuantisationTheory.BVBFV.PrincipalKernel.isDegreePairing_unique hA hz' hz⟩

/-- **For states only finitely many divisions of the order contribute**, whatever kernels give
them, so their sum takes no default value. -/
theorem finite_support_divisions {ι : Type} [Fintype ι] {aPart : Set M}
    (hA : IsClopen aPart) {oN : Manifold.Orientation (𝓡 n) M}
    {F : List (boundarySpace n M ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n M ι aPartᶜ).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim oN) {k : ℕ}
    {κ κ' : (Fin k → Bool) → (Fin k → ι) → (Fin k → Fin (n + 1)) → ℤ → ComplexKernel n M k}
    (hk : ∀ b i q e, IsPrincipalKernel aPart oN F b i q e (κ b i q e) ∧
      IsPrincipalKernel aPartᶜ oN G (fun a => !b a) i (fun a => (q a).rev) e (κ' b i q e))
    (i : Fin k → ι) (e : ℤ) :
    (Function.support fun e₁ : ℤ => configurationIntegral (emptyOrientation n) oN fun x y w =>
      ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
        pairingSign n b q * kernelsProduct (κ b i q e₁) (κ' b i q (e - e₁ - k)) x y w).Finite := by
  obtain ⟨mF, hmF⟩ := QuantisationTheory.BVBFV.exists_orderForms hF k
  obtain ⟨mG, hmG⟩ := QuantisationTheory.BVBFV.exists_orderForms hG k
  refine (Set.finite_Icc mF (e - k - mG)).subset fun e₁ he => ?_
  by_contra hout
  refine he (Supplements.configurationIntegral_eq_zero fun x y _ hy w =>
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_)
  by_cases h : e₁ < mF
  · obtain ⟨J, D, c, γ, hJ, -, hv⟩ := hmF b i e₁
    rw [QuantisationTheory.BVBFV.PrincipalKernel.kernelsProduct_eq_of_injective hA (hk b i q e₁).1
      (QuantisationTheory.BVBFV.PrincipalKernel.isPrincipalKernel_zero fun β hβ => by
        rw [hv q β hβ]
        obtain rfl := hJ h
        simp)
      (hk b i q _).2 (hk b i q _).2 _ hy]
    simp only [kernelsProduct, kernelPairing, Pi.zero_apply]
    rw [wedgeValue_eq_zero_of_mem (q := ∑ a, (n - (q a : ℕ))) (by simp),
      wedgeValue_eq_zero_of_mem (q := ∑ a, (n - (q a : ℕ))) (by simp)]
    simp
  · have h' : e - e₁ - k < mG := by
      by_contra h'
      exact hout ⟨by omega, by omega⟩
    obtain ⟨J, D, c, γ, hJ, -, hv⟩ := hmG (fun a => !b a) i (e - e₁ - k)
    rw [QuantisationTheory.BVBFV.PrincipalKernel.kernelsProduct_eq_of_injective hA (hk b i q e₁).1
      (hk b i q e₁).1 (hk b i q _).2
      (QuantisationTheory.BVBFV.PrincipalKernel.isPrincipalKernel_zero fun β hβ => by
        rw [hv (fun a => (q a).rev) β hβ]
        obtain rfl := hJ h'
        simp) _ hy]
    simp only [kernelsProduct, kernelPairing, Pi.zero_apply]
    rw [wedgeValue_eq_zero_of_mem (q := ∑ a, (n - ((q a).rev : ℕ))) (by simp),
      wedgeValue_eq_zero_of_mem (q := ∑ a, (n - ((q a).rev : ℕ))) (by simp)]
    simp

/-- **The integrals against forms of degrees `p` and `n - p` of two fields pair to
`i (-1) ^ (p (n + 1)) ħ` times the integral of the product of the forms.** -/
theorem isDegreePairing_oneField (oN : Manifold.Orientation (𝓡 n) M) {p p' : ℕ}
    {γ : (y : M) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    {γ' : (y : M) → TangentSpace (𝓡 n) y [⋀^Fin p']→L[ℝ] ℝ}
    (hγ' : Manifold.IsSmoothForm (𝓡 n) γ') (hp : p + p' = n) (w : ℕ → LaurentSeries ℂ) :
    IsDegreePairing (∅ : Set M) oN
        (QuantisationTheory.BVBFV.singleFunctional oN (aPart := (∅ : Set M)) (ι := Unit) 1 γ)
        (QuantisationTheory.BVBFV.singleFunctional oN (aPart := (∅ : Set M)ᶜ) (ι := Unit) 1 γ') w ↔
      w = Pi.single (1 : ℕ) (HahnSeries.single (1 : ℤ)
        (Complex.I * (-1) ^ (p * (n + 1)) * (QuantisationTheory.BVBFV.formPairing oN γ γ' : ℂ))) := by
  rw [QuantisationTheory.BVBFV.isDegreePairing_singleFunctional_iff hγ hγ' hp 1 1 w]
  simp

/-- **On every non-empty manifold a form of top degree of integral one and the constant one pair
to `i ħ`.** -/
theorem exists_isDegreePairing_ne_zero [Nonempty M] (oN : Manifold.Orientation (𝓡 n) M) :
    ∃ (γ : sideForms n M (Set.univ : Set M) n) (γ' : sideForms n M (Set.univ : Set M) 0),
      IsDegreePairing (∅ : Set M) oN
        (QuantisationTheory.BVBFV.singleFunctional oN (aPart := (∅ : Set M)) (ι := Unit) 1 γ.1)
        (QuantisationTheory.BVBFV.singleFunctional oN (aPart := (∅ : Set M)ᶜ) (ι := Unit) 1 γ'.1)
        (Pi.single (1 : ℕ) (HahnSeries.single (1 : ℤ) Complex.I)) :=
  QuantisationTheory.BVBFV.exists_isDegreePairing_singleFunctional_ne_zero

/-- **Two pairs with odd kernels**: on a curve with two points or more some products of two
one-field integrals, of a function and of a one-form, pair with a state of the conjugate fields to
minus one at `ħ ^ 2`, where both kernels are odd. -/
theorem isDegreePairing_twoFields {ι : Type} [Fintype ι] {C : Type} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C] [T2Space C] [CompactSpace C]
    [Nontrivial C] (oC : Manifold.Orientation (𝓡 1) C) (i : Fin 2 → ι) :
    ∃ (γ₀ : sideForms 1 C Set.univ 1) (γ₁ : sideForms 1 C Set.univ 0)
      (β : ∀ a, KindForms 1 C (∅ : Set C) (oneLetter false (i a) ((![0, 1] : Fin 2 → Fin 2) a))),
      ∃ z, (z 2).coeff 2 = -1 ∧
        IsDegreePairing (∅ : Set C) oC (QuantisationTheory.BVBFV.twoSinglesState oC i γ₀ γ₁)
          (QuantisationTheory.BVBFV.testState oC (fun _ => false) i β) z := by
  obtain ⟨γ₀, γ₁, β, -, h⟩ :=
    QuantisationTheory.BVBFV.exists_two_fields_pairing_eq oC i
  exact ⟨γ₀, γ₁, β, h⟩

/-- **Kernels with a divergent product have no pairing**: on every closed curve that is not empty
some functionals of two fields have principal kernels in every degree and no pairing. -/
theorem exists_isPrincipalKernel_forall_not_isDegreePairing {ι : Type} [Fintype ι] [Nonempty ι]
    {C : Type} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C]
    [IsManifold (𝓡 1) ∞ C] [T2Space C] [CompactSpace C] [Nonempty C]
    (oC : Manifold.Orientation (𝓡 1) C) :
    ∃ (F : List (boundarySpace 1 C ι (∅ : Set C)).Point → LaurentSeries ℂ)
      (G : List (boundarySpace 1 C ι (∅ : Set C)ᶜ).Point → LaurentSeries ℂ),
      ((∀ l, ∃ a, F l = HahnSeries.C a) ∧ ∀ l, ∃ a, G l = HahnSeries.C a) ∧
      (∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι) (q : Fin k → Fin (1 + 1)),
        (∃ κ, IsPrincipalKernel (∅ : Set C) oC F b i q 0 κ) ∧
          ∃ κ, IsPrincipalKernel (∅ : Set C)ᶜ oC G b i q 0 κ) ∧
      ∀ z, ¬ IsDegreePairing (∅ : Set C) oC F G z :=
  QuantisationTheory.BVBFV.exists_isPrincipalKernel_forall_not_isDegreePairing oC

/-- **A functional without principal part in a degree pairs to zero in that degree.** -/
theorem isDegreePairing_of_no_principalPart {ι : Type} [Fintype ι] {aPart : Set M}
    (hA : IsClopen aPart) {oN : Manifold.Orientation (𝓡 n) M} {k : ℕ}
    {F : List (boundarySpace n M ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n M ι aPartᶜ).Point → LaurentSeries ℂ}
    (hF : ∀ (b : Fin k → Bool) (i : Fin k → ι) (q : Fin k → Fin (n + 1))
      (β : ∀ a, KindForms n M aPart (oneLetter (b a) (i a) (q a))),
      (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
        F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩) = 0)
    {z : ℕ → LaurentSeries ℂ} (h : IsDegreePairing aPart oN F G z) : z k = 0 :=
  QuantisationTheory.BVBFV.PrincipalKernel.isDegreePairing_eq_zero hA hF h

/-- **A kernel standing behind the fields is `(-1) ^ (|κ| Σ q)` times the principal kernel**:
with that sign it gives the values on fields with disjoint supports. -/
theorem IsPrincipalKernel.coeff_eq_kernel_right {ι : Type} {aPart : Set M}
    {oN : Manifold.Orientation (𝓡 n) M} {k : ℕ}
    {F : List (boundarySpace n M ι aPart).Point → LaurentSeries ℂ}
    {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {e : ℤ}
    {κ : ComplexKernel n M k} (hκ : IsPrincipalKernel aPart oN F b i q e κ)
    (β : ∀ a, KindForms n M aPart (oneLetter (b a) (i a) (q a)))
    (hβ : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) :
    let fields := fun y : Fin k → M => List.ofFn fun a =>
      (⟨(q a : ℕ), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a : ℕ)]→L[ℝ] ℝ from
        (β a).1 (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩ :
          HomForm (PowerVector n k))
    (F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩)).coeff e =
      configurationIntegral (emptyOrientation n) oN
        fun (_ : Fin 0 → Empty) y (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
        (-1) ^ (κ.1 * ∑ a, (q a : ℕ)) *
          ((wedgeValue (fields y ++ [⟨κ.1, κ.2.1 y⟩]) (fun a => (w a).2) : ℂ) +
            Complex.I * (wedgeValue (fields y ++ [⟨κ.1, κ.2.2 y⟩]) fun a => (w a).2 : ℂ)) := by
  intro fields
  refine ((hκ.2.2.2 β).2 hβ).trans (congrArg _ ?_)
  funext x y w
  rw [QuantisationTheory.BVBFV.kernelPairing_eq_append, QuantisationTheory.BVBFV.degreeSum_fields]

/-- **Seen from the other functional**, for its orientation `-oN`, a summand of the pairing
changes by the Koszul sign of the two functionals alone. -/
theorem IsPrincipalKernel.pairing_mirror {ι : Type} {aPart : Set M}
    {oN : Manifold.Orientation (𝓡 n) M} {k : ℕ}
    {F : List (boundarySpace n M ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n M ι aPartᶜ).Point → LaurentSeries ℂ}
    {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {e e' : ℤ}
    {κ κ' : ComplexKernel n M k} (hκ : IsPrincipalKernel aPart oN F b i q e κ)
    (hκ' : IsPrincipalKernel aPartᶜ oN G (fun a => !b a) i (fun a => (q a).rev) e' κ')
    (hd : κ.1 = ∑ a, (n - (q a : ℕ))) (hd' : κ'.1 = ∑ a, (q a : ℕ)) :
    ∃ μ μ' : ComplexKernel n M k, IsPrincipalKernel aPart (-oN) F b i q e μ ∧
      IsPrincipalKernel aPartᶜ (-oN) G (fun a => !b a) i (fun a => (q a).rev) e' μ' ∧
      configurationIntegral (emptyOrientation n) (-oN) (fun x y w =>
          pairingSign n (fun a => !b a) (fun a => (q a).rev) * kernelsProduct μ' μ x y w) =
        (((∑ a, pairingParity n (b a) (q a)).negOnePow : ℤˣ) : ℤ) *
          configurationIntegral (emptyOrientation n) oN
            (fun x y w => pairingSign n b q * kernelsProduct κ κ' x y w) := by
  refine ⟨_, _, QuantisationTheory.BVBFV.PrincipalKernel.isPrincipalKernel_neg_orientation hκ,
    QuantisationTheory.BVBFV.PrincipalKernel.isPrincipalKernel_neg_orientation hκ', ?_⟩
  set P : ℂ := ((((∑ a, pairingParity n (b a) (q a)).negOnePow : ℤˣ) : ℤ) : ℂ)
  have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have key : (fun x y w => pairingSign n (fun a => !b a) (fun a => (q a).rev) *
      kernelsProduct (⟨κ'.1, (-1 : ℝ) ^ k • κ'.2.1, (-1 : ℝ) ^ k • κ'.2.2⟩ : ComplexKernel n M k)
        ⟨κ.1, (-1 : ℝ) ^ k • κ.2.1, (-1 : ℝ) ^ k • κ.2.2⟩ x y w) =
      fun x y w => (-1 : ℂ) ^ k * P * (pairingSign n b q * kernelsProduct κ κ' x y w) := by
    funext x y w
    have h := QuantisationTheory.BVBFV.pairingSign_mul_kernelsProduct_rev b q κ κ' hd hd' x y w
    rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast] at h
    simp only [kernelsProduct, kernelPairing, Pi.smul_apply] at h ⊢
    have hsmul : ∀ {p p' : ℕ} (a : PowerVector n k [⋀^Fin p]→L[ℝ] ℝ)
        (a' : PowerVector n k [⋀^Fin p']→L[ℝ] ℝ),
        wedgeValue [(⟨p, (-1 : ℝ) ^ k • a⟩ : HomForm (PowerVector n k)), ⟨p', (-1 : ℝ) ^ k • a'⟩]
          (fun v => (w v).2) = (-1) ^ k * ((-1) ^ k * wedgeValue [⟨p, a⟩, ⟨p', a'⟩]
            fun v => (w v).2) := fun a a' => by
      have h1 := wedgeValue_smul [] [⟨_, (-1 : ℝ) ^ k • a'⟩] ((-1 : ℝ) ^ k) a (fun v => (w v).2)
      have h2 := wedgeValue_smul [⟨_, a⟩] [] ((-1 : ℝ) ^ k) a' (fun v => (w v).2)
      simp only [List.cons_append, List.nil_append] at h1 h2
      rw [h1, h2]
    rw [hsmul, hsmul, hsmul, hsmul]
    push_cast
    linear_combination h + pairingSign n (fun a => !b a) (fun a => (q a).rev) * (
      (wedgeValue [(⟨κ'.1, κ'.2.1 y⟩ : HomForm (PowerVector n k)), ⟨κ.1, κ.2.1 y⟩]
        (fun a => (w a).2) : ℂ) + Complex.I * (wedgeValue [(⟨κ'.1, κ'.2.1 y⟩ :
          HomForm (PowerVector n k)), ⟨κ.1, κ.2.2 y⟩] (fun a => (w a).2) : ℂ) + Complex.I *
      ((wedgeValue [(⟨κ'.1, κ'.2.2 y⟩ : HomForm (PowerVector n k)), ⟨κ.1, κ.2.1 y⟩]
        (fun a => (w a).2) : ℂ) + Complex.I * (wedgeValue [(⟨κ'.1, κ'.2.2 y⟩ :
          HomForm (PowerVector n k)), ⟨κ.1, κ.2.2 y⟩] (fun a => (w a).2) : ℂ))) * hs
  rw [key, QuantisationTheory.BVBFV.configurationIntegral_neg_orientation,
    Supplements.configurationIntegral_const_mul]
  linear_combination (P * configurationIntegral (emptyOrientation n) oN fun x y w =>
    pairingSign n b q * kernelsProduct κ κ' x y w) * hs

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] in
/-- **The kernel comes first**: for the coordinate forms at two points of a curve the kernel times
the field is one on the coordinate vectors in their order. -/
theorem kernelPairing_order (x : Fin 0 → Empty) (y : Fin 2 → M) :
    kernelPairing (n := 1) (N := M) (fun _ => [(⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ
        (0 : Fin 1)
        ((EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.proj (1 : Fin 2)))⟩ :
          HomForm (PowerVector 1 2))])
      ⟨1, fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
          ((EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.proj (0 : Fin 2))),
        fun _ => 0⟩ x y
      (fun a => (0, Pi.single (Fin.cast (by norm_num) a) (EuclideanSpace.single 0 1))) = 1 := by
  simp only [kernelPairing]
  rw [_root_.BVBFV.wedgeValue_pair (p := 1) (q := 1) _ _ (by norm_num),
    _root_.BVBFV.wedgeValue_pair (p := 1) (q := 1) _ _ (by norm_num)]
  erw [CechDeRham.wedgeAt_apply, CechDeRham.wedgeAt_apply]
  simp [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Fin.sum_univ_succ, Equiv.swap_apply_def]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] in
/-- **The kernel of the first functional comes first**: the product of the coordinate kernels at
two points of a curve is one on the coordinate vectors in their order. -/
theorem kernelsProduct_order (x : Fin 0 → Empty) (y : Fin 2 → M) :
    kernelsProduct (n := 1) (N := M)
      ⟨1, fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
          ((EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.proj (0 : Fin 2))),
        fun _ => 0⟩
      ⟨1, fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
          ((EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.proj (1 : Fin 2))),
        fun _ => 0⟩ x y
      (fun a => (0, Pi.single (Fin.cast (by norm_num) a) (EuclideanSpace.single 0 1))) = 1 := by
  simp only [kernelsProduct, kernelPairing]
  rw [_root_.BVBFV.wedgeValue_pair (p := 1) (q := 1) _ _ (by norm_num),
    _root_.BVBFV.wedgeValue_pair (p := 1) (q := 1) _ _ (by norm_num),
    _root_.BVBFV.wedgeValue_pair (p := 1) (q := 1) _ _ (by norm_num),
    _root_.BVBFV.wedgeValue_pair (p := 1) (q := 1) _ _ (by norm_num)]
  erw [CechDeRham.wedgeAt_apply, CechDeRham.wedgeAt_apply, CechDeRham.wedgeAt_apply,
    CechDeRham.wedgeAt_apply]
  simp [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Fin.sum_univ_succ, Equiv.swap_apply_def]

end AnyDimension

end FieldTheoryResults.BVBFV.BoundaryPairingSanity

end
