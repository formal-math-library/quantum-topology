/-
Operators on a punctured surface whose potentials are complex linear up to a part.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearPieces
import Canon.Lemmas.FloerApplications.Taubes.Orientation.SwitchedOperators
import Canon.Lemmas.FloerApplications.Taubes.Surface.PartlyComplex
import Canon.Lemmas.FloerApplications.Taubes.Surface.SurfaceScale
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Deformed operators on a punctured surface

The operators whose potential is made complex linear by functions that are given constants near the
punctures differ by limits of operators of finite rank.  They split at the necks if the functions
are switched there.

## Main definitions

* `FarFloer.Taubes.IsSwitch v c b`: the function `b` has the constants `c` near the punctures.
* `FarFloer.Taubes.deformedOperators T c hX hG`

## Main results

* `FarFloer.Taubes.isOperatorClass_deformedOperators`
* `FarFloer.Taubes.AreNecks.isSplitting_deformed`
-/

universe u

open Complex EmbeddedContact Filter Set Topology
open FurtherProofs.InstantonKnot (IsOperatorClass IsSplitting)
open FurtherProofs.PropertyP (approximable)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {G c : v.Domain → ℝ} {r δ : ℝ} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- Operators whose potentials agree near the punctures are comparable. -/
theorem operator_sub_mem_approximable {A B : (testSpace hX).potentials}
    (h : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, A.1 z = B.1 z) :
    (testSpace hX).operator A - (testSpace hX).operator B ∈
      approximable (testSpace hX).fields (testSpace hX).values := by
  classical
  have h0 (w : (testSpace hX).fields) {z : v.Domain} (hz : z ∈ v.punctures) : w.1.1 z = 0 :=
    TestSpace.values_induction (p := fun g => g z = 0)
      (isClosed_singleton.preimage (BoundedMap.continuous_apply _))
      (fun f => (f.2.2 z hz).self_of_nhds) (TestSpace.fst_mem w.2)
  refine (isRellich_testSpace hX).mem_approximable (κ := id)
    (c := fun z => if z ∈ v.punctures then 0 else (A - B).1 z) (C := ‖(A - B).1‖) (fun z => ?_)
    (fun w a ha hw => (TestSpace.norm_value_le ha).2 fun z => ?_) fun ε hε => ?_
  · split_ifs
    · simp
    · exact (A - B).1.norm_apply_le z
  · have h1 : ((testSpace hX).operator A w - (testSpace hX).operator B w).1 z =
        (A - B).1 z (w.1.1 z) := by
      change ((testSpace hX).operator A w).1 z - ((testSpace hX).operator B w).1 z =
        A.1 z (w.1.1 z) - B.1 z (w.1.1 z)
      rw [TestSpace.operator_apply, TestSpace.operator_apply, add_sub_add_left_eq_sub]
    refine (congrArg norm h1).trans_le ?_
    by_cases hz : z ∈ v.punctures
    · rwa [h0 w hz, map_zero, norm_zero]
    · simpa only [if_neg hz, id] using hw z
  · refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
    filter_upwards [eventually_nhdsWithin_iff.1 (h p hp)] with z hz y hy
    obtain rfl : y = z := hy
    split_ifs with h2
    · simpa using hε.le
    · have h3 : (A - B).1 y = 0 := sub_eq_zero.2 (hz fun h => h2 (h ▸ hp))
      rw [h3, norm_zero]
      exact hε.le

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
variable (v c) in
/-- The function `b` is smooth off the punctures and has the constants `c` near them. -/
structure IsSwitch (b : v.Domain → ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ b v.interior
  eventually_eq (p : v.Domain) : p ∈ v.punctures → ∀ᶠ z in 𝓝[≠] p, b z = c p

variable (T c) in
/-- The operators whose potential is made complex linear by functions with the constants `c` near
the punctures. -/
def deformedOperators (hG : IsHeight v σ (fun _ => -r) G) :
    Set ((testSpace hX).fields →L[ℝ] (testSpace hX).values) :=
  {L | ∃ b, IsSwitch v c b ∧ L = (testSpace hX).operator
    (weightedPotential hX hG fun z => partlyComplex (b z) (T z))}

variable (hG : IsHeight v σ (fun _ => -r) G) (hT : IsSurfacePotential v σ l T A)
include hT

theorem weightedPotential_partlyComplex_apply {b : v.Domain → ℝ} (hb : IsSwitch v c b)
    (z : v.Domain) : (weightedPotential hX hG fun z => partlyComplex (b z) (T z)).1 z =
      partlyComplex (b z) (T z) +
        ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (G z : ℂ)) z) := by
  rw [weightedPotential_eq hX hG (hT.partlyComplex hb.contMDiffOn hb.eventually_eq)]
  rfl

/-- **Deformed operators** differ by limits of operators of finite rank. -/
theorem isOperatorClass_deformedOperators (hc : ∃ b, IsSwitch v c b)
    (hA : ∀ p ∈ v.punctures,
      IsNondegeneratePotential fun t => partlyComplex (c p) (A p t) - r • .id ℝ ℂ) :
    IsOperatorClass (deformedOperators T c hX hG) where
  sub_mem := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
    refine operator_sub_mem_approximable hX fun p hp => ?_
    filter_upwards [hb.eventually_eq p hp, hb'.eventually_eq p hp] with z h h'
    rw [weightedPotential_partlyComplex_apply hX hG hT hb,
      weightedPotential_partlyComplex_apply hX hG hT hb', h, h']
  exists_isInvertible := by
    obtain ⟨b, hb⟩ := hc
    have h1 := (hT.partlyComplex hb.contMDiffOn hb.eventually_eq).isFredholm_add_height hX hG hA
    rw [← weightedPotential_eq hX hG (hT.partlyComplex hb.contMDiffOn hb.eventually_eq)] at h1
    obtain ⟨p, q, S, hS, h2⟩ := FurtherProofs.InstantonKnot.exists_corner_eq h1
    exact ⟨p, q, S, ⟨b, hb, hS⟩, h2⟩

omit hT

variable {ι : Type*} {l' : Filter ι} {n : ℕ} {e : Fin n → v.Domain} {K : Fin n → Set v.Domain}
  {H : Fin n → v.Domain → ℝ} {R b₀ : ℝ} {τ : ι → Fin n → ℝ} {b : ι → v.Domain → ℝ}

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
variable (v σ c e H b₀) in
/-- The functions `b i` have the constants `c` near the punctures.  Below the necks at the times
`τ i` they are close to `b₀`, and above them to the switch of the potentials of the ends. -/
structure AreSwitches (l' : Filter ι) (τ : ι → Fin n → ℝ) (b : ι → v.Domain → ℝ) : Prop where
  isSwitch : ∀ᶠ i in l', IsSwitch v c (b i)
  below (ε : ℝ) : 0 < ε → ∀ᶠ i in l', ∀ z ∈ v.interior, (∀ k, 3 * H k z ≤ 2 * τ i k) →
    |b i z - b₀| ≤ ε
  above (k : Fin n) (ε : ℝ) : 0 < ε → ∀ᶠ i in l', ∀ z ∈ v.interior, τ i k ≤ 3 * H k z →
    |b i z - Real.smoothTransition (-((endCoordinate v (e k) (σ (e k)) z).re -
      (σ (e k) : ℤ) * τ i k))| ≤ ε

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
theorem AreSwitches.comp (h : AreSwitches v σ c e H b₀ l' τ b) {κ : Type*} {l : Filter κ}
    {u : κ → ι} (hu : Tendsto u l l') :
    AreSwitches v σ c e H b₀ l (fun i => τ (u i)) fun i => b (u i) where
  isSwitch := hu.eventually h.isSwitch
  below ε hε := hu.eventually (h.below ε hε)
  above k ε hε := hu.eventually (h.above k ε hε)

/-- **Deformed operators split** at the necks if they are switched there. -/
theorem AreNecks.isSplitting_deformed (hN : AreNecks σ l X e K H R)
    (hT : IsSurfacePotential v σ l T A) (hτ : ∀ i k, 3 * R < τ i k)
    (hl : ∀ k, Tendsto (fun i => τ i k) l' atTop) (hb : AreSwitches v σ c e H b₀ l' τ b) :
    IsSplitting l' (fun i => (hN.cuts hX (hτ i)).pieces)
      (fun i => (testSpace hX).operator (weightedPotential hX hG fun z =>
        partlyComplex (b i z) (T z)))
      (((testSpace hX).operator (weightedPotential hX hG fun z => partlyComplex b₀ (T z))).prodMap
        (.piMap fun k => cylinderSpace.operator (shiftedPotential
          (switchedPotential (A (e k)) fun t => complexPart (A (e k) t)) r))) := by
  have hb₀ : IsSwitch v (fun _ => b₀) fun _ => b₀ :=
    ⟨contMDiffOn_const, fun _ _ => .of_forall fun _ => rfl⟩
  have hB (k : Fin n) (q : ℝ × ℝ) : (shiftedPotential (switchedPotential (A (e k)) fun t =>
      complexPart (A (e k) t)) r).1 q =
        partlyComplex (Real.smoothTransition (-q.1)) (A (e k) q.2) - r • .id ℝ ℂ := by
    have h1 := isSymmetricLoop_partlyComplex (hT.isSymmetricLoop (e k) (hN.mem k)) 1
    simp only [partlyComplex_one] at h1
    rw [shiftedPotential_eq (isEndPotential_switchedPotential
      (hT.isSymmetricLoop (e k) (hN.mem k)) h1).toIsCylinderPotential]
    exact congrArg (· - _) (switchedPotential_complexPart _ _ _)
  obtain ⟨C, hC⟩ := hT.exists_norm_le
  refine hN.isSplitting hX hτ hl (fun k s t m => ?_) (fun ε hε => ?_) fun k ε hε => ?_
  · rw [hB, hB]
    have h1 := (hT.isSymmetricLoop (e k) (hN.mem k)).periodic.int_mul m t
    rw [mul_one] at h1
    rw [h1]
  · filter_upwards [hb.isSwitch, hb.below (ε / (|C| + 1)) (by positivity)] with i hi h z hz hzτ
    rw [weightedPotential_partlyComplex_apply hX hG hT hi,
      weightedPotential_partlyComplex_apply hX hG hT hb₀, add_sub_add_right_eq_sub]
    refine (norm_partlyComplex_sub_le' _ _ _).trans ((mul_le_mul (h z hz hzτ) ((hC z).trans
      ((le_abs_self C).trans (lt_add_one _).le)) (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
  · have hp := hN.mem k
    obtain ⟨C', hC'⟩ := ((hT.isSymmetricLoop (e k) hp).periodic.isBounded_of_continuous one_ne_zero
      (hT.isSymmetricLoop (e k) hp).contDiff.continuous).exists_norm_le
    have h1 := (hG.eventually_surfaceOperator hX hp).and
      ((tendsto_zero_iff_norm_tendsto_zero.1 (hT.tendsto (e k) hp)).eventually_le_const
        (show 0 < ε / 6 by positivity))
    obtain ⟨R', hR'⟩ := exists_forall_mem_source (σ (e k)) h1
    filter_upwards [hb.isSwitch, hb.above k (min 1 (ε / (2 * (|C'| + 1)))) (by positivity),
      (hl k).eventually_gt_atTop (3 * R')] with i hi h hR z hz hzτ
    have h2 := hN.far k hz (by linarith [hτ i k])
    have h3 := h2.2.1
    rw [tubeCoordinate_fst _ (σ (e k))] at h3
    obtain ⟨h4, h5⟩ := hR' z ((hN.isTube k).subset h2.1) (by linarith)
    have h6 := h z hz hzτ
    rw [weightedPotential_partlyComplex_apply hX hG hT hi, hB, endMotion_tubeCoordinate, h4]
    dsimp only
    rw [← sub_eq_add_neg]
    generalize (endCoordinate v (e k) (σ (e k)) z).re - (σ (e k) : ℤ) * τ i k = x at h6 ⊢
    set a := endTurn v (e k) (σ (e k)) (l (e k)) z
    set t := (endCoordinate v (e k) (σ (e k)) z).im
    have h7 : a • ContinuousLinearMap.mul ℝ ℂ (((-r : ℝ) : ℂ) * conj a) = -(r • .id ℝ ℂ) := by
      refine ContinuousLinearMap.ext fun w => ?_
      have h8 : a * conj a = 1 := by
        rw [mul_conj, normSq_eq_norm_sq, norm_endTurn, one_pow, ofReal_one]
      simp only [smul_apply, neg_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, real_smul,
        ContinuousLinearMap.id_apply]
      push_cast
      linear_combination -r * w * h8
    rw [smul_add, smul_partlyComplex, h7, ← sub_eq_add_neg, sub_sub_sub_cancel_right]
    have h8 : |b i z| ≤ 2 := by
      have h9 := abs_sub_abs_le_abs_sub (b i z) (Real.smoothTransition (-x))
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)] at h9
      linarith [h6.trans (min_le_left _ _), Real.smoothTransition.le_one (-x)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (partlyComplex (b i z) (A (e k) t)) _).trans
      ((add_le_add ((norm_partlyComplex_sub_le _ _ _).trans (mul_le_mul (add_le_add le_rfl h8) h5
        (norm_nonneg _) (by norm_num))) ((norm_partlyComplex_sub_le' _ _ _).trans (mul_le_mul
          (h6.trans (min_le_right _ _)) ((hC' _ (mem_range_self t)).trans
            ((le_abs_self C').trans (lt_add_one _).le)) (norm_nonneg _)
              (by positivity)))).trans_eq ?_)
    field_simp
    norm_num

end FarFloer.Taubes
