/-
Tests for closed braids and power sums in the framed HOMFLYPT skein of the annulus.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Homfly.FramedSkein.Sanity
import Canon.Homfly.FramedSkeinAlgebra.Sanity
import Canon.Lemmas.Homfly.FramedSkein.AnnulusInSpace
import Canon.Homfly.FramedSkeinMap
import Canon.Homfly.FramedSkeinMap.Sanity
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom
import Canon.Lemmas.Homfly.FramedSkein.DegreeGrading
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.FurtherTheory.Homfly.ExtendScalars
import Canon.Lemmas.Homfly.FramedSkein.Cables.Meridian
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ClosureSkein
import Canon.Lemmas.Homfly.FramedSkein.Spanning.HeckeClosure
import Canon.Lemmas.Homfly.FramedSkein.Spanning.SideBySide
import Canon.Lemmas.Homfly.SpaceValue.Functional
import Canon.Lemmas.FurtherNotions.AnnulusBasis.PowerSums
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tests for `Homfly.FramedAnnulus`

* The closure of the trivial braid on one strand is the core, run counterclockwise.
* A generator closes to a knot whose crossing has the strand running towards larger coordinate
  below.
* Two words of one braid have one closure: `σ σ⁻¹` closes to two parallel cores.
* Conjugate words close alike, words set side by side close to the product, and the skein relation
  gives `σ̂ - (σ⁻¹)^ = z` times two cores, so the two crossings are told apart.
* `(s + s⁻¹) P_2 = 2 σ̂ - (s - s⁻¹) P_1²`, and `P_1` does not vanish where `s² ≠ 1` and `v² ≠ 1`,
  for example over `ℚ(X)`.
* The relations of `C` have `s - s⁻¹` at a switch, `v⁻¹` at a positive twist and
  `(v⁻¹ - v) / (s - s⁻¹)` at a small unknot, which is `-16 / 9` at `v = 3`, `s = 2`.
* `C` is commutative, and it is graded by `ℤ`: it is the direct sum of the spans of the links
  winding `k` times in all, the product adds degrees, a closed `n`-braid and `P_n` have degree `n`.
* In the field of rational functions in two independent variables `v` and `s` the unit and `P_1`
  do not vanish, and `C` is the algebra of polynomials in the power sums `P_k` and in one generator
  of every negative degree.
* The coefficient ring of the source is not a field.  The skein over it is not zero, and `C` over a
  field comes from it by extension of scalars.
* At `v = 3`, `s = 2` the algebra is not zero, as it is with a sign wrong in a parameter.
* The words of `A_(i,j)`, the first power sums, and a value of the parameters at which the
  classes of closed braids and `P_1` do not vanish while `P_2` is `0`.
* The unknot decorated by `P_k` is worth `(v^(-k) - v^k) / (s^k - s^(-k))`.
* `C` maps to the skein of the annulus `1 ≤ |w| ≤ 2` in the plane, closures going to closures.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open scoped Manifold ContDiff
open Braid Braid.ClosedBraid Skein

variable {R : Type*} [CommRing R] (a z δ : R) {K : Type*} [Field K] (v s : Kˣ)

/-- The core band of the annulus. -/
def coreBand : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ :=
  fun _ p => ((Circle.exp (2 * Real.pi * p.1), -1 + 8⁻¹ * p.2), 0)

/-- The band of the closure of the trivial braid on one strand. -/
theorem braidBands_nil (c : Fin (numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool)))))
    (p : ℝ × ℝ) : braidBands ([] : List (Fin (1 - 1) × Bool)) c p = coreBand 0 p := by
  have h : Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool)))
      (cycleMin (strandPerm ([] : List (Fin (1 - 1) × Bool))) c) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
  simp [braidBands, ClosedBraidBand.band, ClosedBraidBand.angle, h, coreBand, strandPos, strand,
    pagePos]

/-- The closed braid on one strand is the core of the annulus, run counterclockwise once. -/
theorem closure_nil_eq_core :
    ∃ h : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) coreBand,
      closure a z δ ([] : List (Fin (1 - 1) × Bool)) = FramedSkein.mk _ a z δ coreBand h := by
  have hn : numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  have hfun : coreBand = fun i => braidBands ([] : List (Fin (1 - 1) × Bool)) (finCongr hn.symm i) := by
    funext i p
    rw [braidBands_nil, Subsingleton.elim i 0]
  have h : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) coreBand := by
    have h1 := isBandFamily_braidBands ([] : List (Fin (1 - 1) × Bool))
    rw [hfun]
    exact ⟨fun i => h1.1 _, fun i => h1.2.1 _, fun i => h1.2.2.1 _,
      fun i j s t s' t' ht ht' he => by
        obtain ⟨-, h3⟩ := h1.2.2.2.1 _ _ s t s' t' ht ht' he
        exact ⟨Subsingleton.elim _ _, h3⟩,
      fun i => h1.2.2.2.2 _⟩
  exact ⟨h, FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ h (finCongr hn)
    fun c => by funext p; rw [braidBands_nil, Subsingleton.elim (finCongr hn c) 0])⟩

/-- Half way round, the strand of the closure of `σ₁` which started in the outer slot is at the
radius `3 / 2`, on its way to larger coordinates across the annulus, and below. -/
theorem braidBands_generator :
    ∀ (c : Fin (numCycles (strandPerm [((0 : Fin (2 - 1)), true)]))) (t : ℝ),
      braidBands [((0 : Fin (2 - 1)), true)] c (1 / 4, t) =
        ((Circle.exp Real.pi, -(3 / 2) + 8⁻¹ * t), -(1 / 2)) := by
  intro c t
  have hm : cycleMin (strandPerm [((0 : Fin (2 - 1)), true)]) c = 0 := by
    have hc : (cycleMins (strandPerm [((0 : Fin (2 - 1)), true)])) = {0} := by decide
    have := Finset.orderEmbOfFin_mem (cycleMins (strandPerm [((0 : Fin (2 - 1)), true)])) rfl c
    exact Finset.mem_singleton.1 ((Finset.ext_iff.1 hc _).1 this)
  have hp : Function.minimalPeriod (strandPerm [((0 : Fin (2 - 1)), true)]) 0 = 2 := by
    refine Function.minimalPeriod_eq_prime (hp := ⟨Nat.prime_two⟩) ?_ ?_ <;>
      simp [Function.IsPeriodicPt, Function.IsFixedPt] <;> decide
  have hs0 : strandPos [((0 : Fin (2 - 1)), true)] 0 Real.pi = (3 / 2, -(1 / 2)) := by
    have hpi : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp
    have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num
    have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
    have hst : Real.smoothTransition (1 / 2) = 1 / 2 := by
      simp only [Real.smoothTransition]
      norm_num
      have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      field_simp
      norm_num
    simp only [strandPos, hpi, hfl, zpow_zero, Equiv.Perm.one_apply, hfr, List.length_singleton,
      Nat.cast_one, one_mul, strand, halfTurn, turnAngle, hst, pagePos]
    rw [if_pos (by norm_num)]
    norm_num [Complex.exp_re, Complex.exp_im]
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hang : ClosedBraidBand.angle [((0 : Fin (2 - 1)), true)] 0 (1 / 4) = Real.pi := by
    rw [ClosedBraidBand.angle, hp]; push_cast; ring
  simp only [braidBands, hm, ClosedBraidBand.band, hang, hs0]

/-- The word of `A_(1,1)` is `σ₁ σ₂⁻¹`, and it closes to a knot. -/
theorem crossingWord_three :
    crossingWord 3 1 = [(0, true), (1, false)] ∧ numCycles (strandPerm (crossingWord 3 1)) = 1 :=
  ⟨by decide, by decide⟩

/-- The first power sum is the closed curve winding once. -/
theorem powerSum_one :
    powerSum v s 1 = closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
      ([] : List (Fin (1 - 1) × Bool)) := by
  simp [powerSum, crossingWord, QuantumGroup.qInt]

/-- The second power sum is `(σ + σ⁻¹)^ / (s + s⁻¹)`, the closures being taken. -/
theorem powerSum_two :
    powerSum v s 2 = ((s : K) + ↑s⁻¹)⁻¹ •
      (closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) [((0 : Fin (2 - 1)), false)] +
        closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) [((0 : Fin (2 - 1)), true)]) := by
  have h : QuantumGroup.qInt s ((2 : ℕ) : ℤ) = (s : K) + ↑s⁻¹ := by
    simp [QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
  rw [powerSum, h]
  simp [Finset.sum_range_succ, crossingWord, List.ofFn_succ]

/-- At `(a, z, δ) = (i, 2i, 1)` the class of every closed braid is non-zero. -/
theorem closure_ne_zero {n : ℕ} (w : List (Fin (n - 1) × Bool)) {a z δ : ℂ} (ha : a = Complex.I)
    (hz : z = 2 * Complex.I) (hδ : δ = 1) : closure a z δ w ≠ 0 := by
  subst ha hz hδ
  obtain ⟨T, hT, hTi, hTo⟩ := exists_annulusInSpace
  intro h
  have h1 := congrArg (FramedSkein.map Complex.I (2 * Complex.I) 1 hT hTi hTo) h
  rw [map_zero, closure, FramedSkein.map_mk] at h1
  exact FramedSkein.mk_ne_zero _ h1

/-- The parameters `v = -i`, `s = i` give `(a, z, δ) = (i, 2i, 1)`. -/
theorem parameters_at_I (v s : ℂˣ) (hv : (v : ℂ) = -Complex.I) (hs : (s : ℂ) = Complex.I) :
    (↑v⁻¹ : ℂ) = Complex.I ∧ (s : ℂ) - ↑s⁻¹ = 2 * Complex.I ∧
      ((↑v⁻¹ : ℂ) - v) / ((s : ℂ) - ↑s⁻¹) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Units.val_inv_eq_inv_val, hv, hs]
  all_goals field_simp
  all_goals norm_num

/-- `P_1` does not vanish, while `P_2` is `0` where the quantum integer `[2]` is. -/
theorem powerSum_one_ne_zero_and_two_eq_zero (v s : ℂˣ) (hv : (v : ℂ) = -Complex.I)
    (hs : (s : ℂ) = Complex.I) : powerSum v s 1 ≠ 0 ∧ powerSum v s 2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := parameters_at_I v s hv hs
  refine ⟨?_, ?_⟩
  · rw [powerSum_one]
    exact closure_ne_zero _ h1 h2 h3
  · have h0 : (s : ℂ) + ↑s⁻¹ = 0 := by simp [Units.val_inv_eq_inv_val, hs]
    rw [powerSum_two, h0, inv_zero, zero_smul]

/-- At `v = -i`, `s = i` the first power sum does not vanish. -/
theorem powerSum_one_ne_zero :
    powerSum (-Units.mk0 Complex.I Complex.I_ne_zero) (Units.mk0 Complex.I Complex.I_ne_zero) 1 ≠
      0 :=
  (powerSum_one_ne_zero_and_two_eq_zero _ _ (by simp) (by simp)).1

/-- A generator followed by its inverse closes to two parallel cores. -/
theorem closure_cancel :
    closure a z δ [((0 : Fin (2 - 1)), true), (0, false)] =
      closure a z δ ([] : List (Fin (2 - 1) × Bool)) :=
  closure_eq_of_mk_eq a z δ (by
    rw [show FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, false)] =
      FreeGroup.mk ([] : List (Fin (2 - 1) × Bool)) from
        Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))])

/-- Conjugate words close alike. -/
theorem closure_mul_comm {n : ℕ} (u w : List (Fin (n - 1) × Bool)) :
    closure a z δ (u ++ w) = closure a z δ (w ++ u) :=
  Braid.BraidGroup.wordInvariant_rotate (closure a z δ) (closure_rotate a z δ) u w

/-- The trivial braid on two strands closes to the square of the core. -/
theorem closure_two_nil :
    closure a z δ ([] : List (Fin (2 - 1) × Bool)) =
      closure a z δ ([] : List (Fin (1 - 1) × Bool)) * closure a z δ ([] : List (Fin (1 - 1) × Bool)) :=
  closure_sideBySide a z δ ([] : List (Fin (1 - 1) × Bool)) ([] : List (Fin (1 - 1) × Bool))

/-- A positive less a negative crossing is `z` times two cores: the letter `(i, true)` is the
positive crossing. -/
theorem closure_crossing_sub :
    closure a z δ [((0 : Fin (2 - 1)), true)] - closure a z δ [((0 : Fin (2 - 1)), false)] =
      z • (closure a z δ ([] : List (Fin (1 - 1) × Bool)) *
        closure a z δ ([] : List (Fin (1 - 1) × Bool))) := by
  rw [← closure_two_nil]
  exact closure_sub_closure a z δ [] [] (0 : Fin (2 - 1))

/-- At `(a, z, δ) = (i, 2 i, 1)` the two crossings close to different classes. -/
theorem closure_crossing_ne :
    closure Complex.I (2 * Complex.I) (1 : ℂ) [((0 : Fin (2 - 1)), true)] ≠
      closure Complex.I (2 * Complex.I) (1 : ℂ) [((0 : Fin (2 - 1)), false)] := fun h => by
  have h1 := closure_crossing_sub Complex.I (2 * Complex.I) (1 : ℂ)
  rw [h, sub_self, eq_comm, smul_eq_zero, ← closure_two_nil] at h1
  rcases h1 with h1 | h1
  · simp at h1
  · exact closure_ne_zero _ rfl rfl rfl h1

/-- The power sums commute. -/
theorem powerSum_mul_comm (j k : ℕ) :
    powerSum v s j * powerSum v s k = powerSum v s k * powerSum v s j :=
  FramedSkeinAlgebra.mul_comm_annulus _ _ _ _ _

/-- The identity of the second power sum: `(s + s⁻¹) P_2 = 2 σ̂ - (s - s⁻¹) P_1²`. -/
theorem powerSum_two_recursion (h : (s : K) + ↑s⁻¹ ≠ 0) :
    ((s : K) + ↑s⁻¹) • powerSum v s 2 =
      (2 : K) • closure _ _ _ [((0 : Fin (2 - 1)), true)] -
        ((s : K) - ↑s⁻¹) • (powerSum v s 1 * powerSum v s 1) := by
  rw [powerSum_two, smul_inv_smul₀ h, powerSum_one, ← closure_crossing_sub, two_smul]
  abel

/-- Where `s² ≠ 1` and `v² ≠ 1` the core, and so `P_1`, is not zero: glued in as a meridian it
gives the value `δ` times the empty link. -/
theorem powerSum_one_ne_zero_of_sq_ne_one (hs : (s : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1) :
    powerSum v s 1 ≠ 0 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := by
    rw [Units.val_inv_eq_inv_val, sub_ne_zero]
    exact fun h => hs (by rw [sq]; nth_rw 1 [h]; exact inv_mul_cancel₀ hs0)
  have hδ : ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) ≠ 0 := by
    refine div_ne_zero (sub_ne_zero.2 ?_) hz
    rw [Units.val_inv_eq_inv_val]
    exact fun h => hv (by rw [sq]; nth_rw 1 [← h]; exact inv_mul_cancel₀ hv0)
  intro h
  rw [powerSum_one] at h
  have h1 := Cables.shellMap_decorate_meridian v⁻¹ ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
  rw [h, map_zero, map_zero, eq_comm, smul_eq_zero] at h1
  have h2 := h1.resolve_left hδ
  obtain ⟨T, hT, hTi, hTo⟩ := exists_annulusInSpace
  have e := congrArg (FramedSkein.map _ _ _ hT hTi hTo) h2
  rw [show (1 : AnnulusAlgebra v s) = FramedSkein.mk _ _ _ _ Fin.elim0
    (IsBandFamily.of_fin_zero _) from rfl, map_zero, FramedSkein.map_mk] at e
  have e' := congrArg (spaceValue v (Ne.isUnit hz) (mul_div_cancel₀ _ hz)) e
  rw [spaceValue_empty, map_zero] at e'
  exact one_ne_zero e'

/-- Over `ℚ(X)`, at `v = s = X`, the first power sum does not vanish. -/
theorem powerSum_one_ne_zero_ratFunc :
    powerSum (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) 1 ≠ 0 := by
  have h : (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 1 := by
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))]
    intro h
    have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h)
    simp at h2
  exact powerSum_one_ne_zero_of_sq_ne_one _ _ h h

/-- **The value at the unknot.** The unit circle of the horizontal plane of `ℝ³` decorated by `P_k`
is `(v^(-k) - v^k) / (s^k - s^(-k))` times the empty link. -/
theorem map_unknotTube_powerSum (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (hv : (v : K) ^ 2 ≠ 1)
    {k : ℕ} (hk : 0 < k) :
    FramedSkein.map (o' := Manifold.Orientation.euclidean 3) _ _ _ contMDiff_unknotTube
        injective_unknotTube preserves_unknotTube (powerSum v s k) =
      (((v : K)⁻¹ ^ k - (v : K) ^ k) / ((s : K) ^ k - (s : K)⁻¹ ^ k)) •
        FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _) :=
  FramedSkein.map_unknotTube_powerSum v s hs hv hk

/-- **The annulus in the plane.** A linear map from `C` to the skein of the annulus `1 ≤ |w| ≤ 2` of
the plane takes the closure of every word to the closure of its braid there. -/
theorem exists_map_planarAnnulus (hs : (s : K) - ↑s⁻¹ ≠ 0) :
    ∃ L : AnnulusAlgebra v s →ₗ[K] ClosedSkein Annulus.region 1 v ((s : K) - ↑s⁻¹),
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        L (closure _ _ _ w) = Annulus.braidClosure 1 v _ (BraidGroup.mk n (FreeGroup.mk w)) :=
  SkeinStructure.BandBridge.exists_annulusMap v hs

/-- At `v = s = i` a split trivial circle in the solid torus is worth `-1`. -/
theorem mk_circle_at_I : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → (Circle × ℝ) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (Fin.append b (circleBand φ))),
    IsOrientedBall (thickenedOrientation Skein.annulusOrientation) φ →
    Disjoint (φ '' standardBall) (bandSet b) →
    (FramedSkein.mk _ _ _ _ (Fin.append b (circleBand φ)) hb' :
        AnnulusAlgebra (Units.mk0 Complex.I Complex.I_ne_zero)
          (Units.mk0 Complex.I Complex.I_ne_zero)) =
      (-1 : ℂ) • FramedSkein.mk _ _ _ _ b hb := by
  intro n b φ hb hb' hφ hd
  rw [FramedSkein.mk_circle hb hb' hφ hd]
  congr 1
  simp [Units.val_inv_eq_inv_val]
  field_simp
  norm_num

/-- The relations of `C` at the source's parameters: a switch and smoothing with `s - s⁻¹`, a
positive twist with `v⁻¹`, and a small unknot with `(v⁻¹ - v) / (s - s⁻¹)` times the unit. -/
theorem annulusAlgebra_relations :
    (∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (bz : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hp : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) bp)
        (hm : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) bm)
        (hz : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) bz),
        IsFramedSkeinTriple (thickenedOrientation Skein.annulusOrientation) bp bm bz →
          (FramedSkein.mk _ _ _ _ bp hp : AnnulusAlgebra v s) - FramedSkein.mk _ _ _ _ bm hm =
            ((s : K) - ↑s⁻¹) • FramedSkein.mk _ _ _ _ bz hz) ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ) (k : Fin n)
        (c : ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
        (hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (Function.update b k c)),
        IsFramingTwistAt (thickenedOrientation Skein.annulusOrientation) b k c →
          (FramedSkein.mk _ _ _ _ (Function.update b k c) hc : AnnulusAlgebra v s) =
            (↑v⁻¹ : K) • FramedSkein.mk _ _ _ _ b hb) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin 3) → (Circle × ℝ) × ℝ)
        (hφ : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (circleBand φ)),
        IsOrientedBall (thickenedOrientation Skein.annulusOrientation) φ →
          (FramedSkein.mk _ _ _ _ (circleBand φ) hφ : AnnulusAlgebra v s) =
            (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • 1 :=
  ⟨fun _ _ _ _ _ hp hm hz h => FramedSkein.mk_triple hp hm hz h,
    fun _ _ _ _ hb hc h => FramedSkein.mk_twist hb hc h,
    fun _ hφ h => FramedSkeinAlgebra.mk_circleBand_eq_smul_one _ _ _ _ hφ h⟩

/-- At `v = 3`, `s = 2` a small unknot is worth `-16 / 9`. -/
theorem mk_circle_at_three_two : ∀ (φ : EuclideanSpace ℝ (Fin 3) → (Circle × ℝ) × ℝ)
    (hφ : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (circleBand φ)),
    IsOrientedBall (thickenedOrientation Skein.annulusOrientation) φ →
      (FramedSkein.mk _ _ _ _ (circleBand φ) hφ :
          AnnulusAlgebra (Units.mk0 (3 : ℚ) three_ne_zero) (Units.mk0 2 two_ne_zero)) =
        (-16 / 9 : ℚ) • 1 := fun φ hφ h => by
  rw [(annulusAlgebra_relations _ _).2.2 φ hφ h]
  norm_num [Units.val_inv_eq_inv_val]

/-- The whole algebra `C` is commutative. -/
theorem annulusAlgebra_mul_comm (x y : AnnulusAlgebra v s) : x * y = y * x :=
  FramedSkeinAlgebra.mul_comm_annulus _ _ _ x y

/-- The part of `C` of degree `k`: the combinations of the links which wind `k` times in all. -/
abbrev windingPiece (k : ℤ) :=
  FramedSkein.degreePiece (R := K) (thickenedOrientation Skein.annulusOrientation)
    (fun x : (Circle × ℝ) × ℝ => x.1.1) (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) k

/-- `C` is the direct sum of its parts of the degrees in `ℤ`. -/
theorem isInternal_windingPiece : DirectSum.IsInternal (windingPiece v s) :=
  FramedSkein.isInternal_degreePiece (continuous_fst.comp continuous_fst)

/-- The empty link has degree `0`. -/
theorem one_mem_windingPiece : (1 : AnnulusAlgebra v s) ∈ windingPiece v s 0 :=
  Submodule.subset_span
    ⟨0, Fin.elim0, IsBandFamily.of_fin_zero _, Fin.elim0, fun i => i.elim0, by simp, rfl⟩

/-- Degrees add under stacking. -/
theorem mul_mem_windingPiece {j k : ℤ} {P Q : AnnulusAlgebra v s} (hP : P ∈ windingPiece v s j)
    (hQ : Q ∈ windingPiece v s k) : P * Q ∈ windingPiece v s (j + k) := by
  suffices key : Submodule.map₂ (FramedSkeinAlgebra.mul Skein.annulusOrientation _ _ _)
      (windingPiece v s j) (windingPiece v s k) ≤ windingPiece v s (j + k) from
    key (Submodule.apply_mem_map₂ _ hP hQ)
  unfold windingPiece FramedSkein.degreePiece
  rw [Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨x, ⟨m, b, hb, d, hd, rfl, rfl⟩, y, ⟨m', b', hb', d', hd', rfl, rfl⟩, rfl⟩
  refine Submodule.subset_span
    ⟨_, _, hb.stack hb', Fin.append d d', fun i => ?_, ?_, FramedSkeinAlgebra.mul_mk ..⟩
  · induction i using Fin.addCases with
    | left i => simpa using hd i
    | right i => simpa using hd' i
  · simp [Fin.sum_univ_add]

/-- A closed braid on `n` strands has degree `n`. -/
theorem closure_mem_windingPiece {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (closure _ _ _ w : AnnulusAlgebra v s) ∈ windingPiece v s n :=
  Submodule.subset_span ⟨_, _, isBandFamily_braidBands w,
    fun c => (Function.minimalPeriod (strandPerm w) (cycleMin (strandPerm w) c) : ℤ),
    fun c => hasDegree_braidBands w c, by
      simp only
      exact_mod_cast Braid.sum_minimalPeriod (strandPerm w) _
        (existsUnique_sameCycle_cycleMin (strandPerm w)), rfl⟩

/-- The power sum `P_k` has degree `k`. -/
theorem powerSum_mem_windingPiece (k : ℕ) : powerSum v s k ∈ windingPiece v s k :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => closure_mem_windingPiece v s _)

/-- Where `s² ≠ 1` and `v² ≠ 1` the power sum `P_1` has no degree but `1`. -/
theorem powerSum_one_notMem_windingPiece (hs : (s : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1) {k : ℤ}
    (hk : k ≠ 1) : powerSum v s 1 ∉ windingPiece v s k := fun h =>
  powerSum_one_ne_zero_of_sq_ne_one v s hs hv <| Submodule.disjoint_def.1
    ((isInternal_windingPiece v s).submodule_iSupIndep.pairwiseDisjoint hk.symm) _
    (powerSum_mem_windingPiece v s 1) h

/-- The half turn of the thickened annulus takes a link which winds `k` times to one which winds
`-k` times. -/
theorem flip_mem_windingPiece {k : ℤ} {P : AnnulusAlgebra v s} (hP : P ∈ windingPiece v s k) :
    Cables.flip _ _ _ P ∈ windingPiece v s (-k) := by
  suffices key : Submodule.map (Cables.flip _ _ _) (windingPiece v s k) ≤ windingPiece v s (-k) from
    key (Submodule.mem_map_of_mem hP)
  unfold windingPiece FramedSkein.degreePiece
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, ⟨m, b, hb, d, hd, rfl, rfl⟩, rfl⟩
  rw [Cables.flip, FramedSkein.map_mk]
  refine Submodule.subset_span ⟨_, _, _, fun i => -d i, fun i => ?_, by simp, rfl⟩
  obtain ⟨θ, hθ, hγ, hk⟩ := hd i
  exact ⟨fun t => -θ t, hθ.neg, fun t => by simp [Cables.flipAcross, Circle.exp_neg, hγ t],
    fun t => by simp only [hk]; push_cast; ring⟩

/-- **Turaev's theorem.**  With `v` and `s` independent variables, `C` is the algebra of polynomials
in one generator of every degree but `0`: the power sums `P_1, P_2, …` and elements of the degrees
`-1, -2, …`. -/
theorem exists_algEquiv_mvPolynomial {K : Type*} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {v s : Kˣ}
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    ∃ Θ : MvPolynomial (ℕ ⊕ ℕ) K ≃ₐ[K] AnnulusAlgebra v s, ∀ k : ℕ,
      Θ (MvPolynomial.X (Sum.inl k)) = powerSum v s (k + 1) ∧
        Θ (MvPolynomial.X (Sum.inr k)) ∈ windingPiece v s (-(k + 1)) := by
  obtain ⟨Θ, hΘ⟩ := FurtherNotions.AnnulusBasis.exists_algEquiv_signedPowerSum hs hv
  refine ⟨Θ, fun k => ⟨?_, ?_⟩⟩
  · rw [hΘ, FurtherNotions.AnnulusBasis.degree, Sum.elim_inl, Cables.signedPowerSum, if_pos (by omega)]
    congr 1
  · rw [hΘ, FurtherNotions.AnnulusBasis.degree, Sum.elim_inr, Cables.signedPowerSum, if_neg (by omega)]
    have h := flip_mem_windingPiece v s (powerSum_mem_windingPiece v s (k + 1))
    rw [Nat.cast_succ] at h
    convert h using 3
    omega

/-- Where `s² ≠ 1` the unit of `C` is not zero. -/
theorem one_ne_zero_of_sq_ne_one (hs : (s : K) ^ 2 ≠ 1) : (1 : AnnulusAlgebra v s) ≠ 0 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := by
    rw [Units.val_inv_eq_inv_val, sub_ne_zero]
    exact fun h => hs (by rw [sq]; nth_rw 1 [h]; exact inv_mul_cancel₀ hs0)
  intro h
  obtain ⟨T, hT, hTi, hTo⟩ := exists_annulusInSpace
  have e := congrArg (FramedSkein.map _ _ _ hT hTi hTo) h
  rw [show (1 : AnnulusAlgebra v s) = FramedSkein.mk _ _ _ _ Fin.elim0
    (IsBandFamily.of_fin_zero _) from rfl, map_zero, FramedSkein.map_mk] at e
  have e' := congrArg (spaceValue v (Ne.isUnit hz) (mul_div_cancel₀ _ hz)) e
  rw [spaceValue_empty, map_zero] at e'
  exact one_ne_zero e'

/-- At `v = 3`, `s = 2` the algebra is not zero: the three parameters satisfy `z δ = a - a⁻¹`,
without which it would be. -/
theorem nontrivial_at_three_two :
    Nontrivial (AnnulusAlgebra (Units.mk0 (3 : ℚ) three_ne_zero) (Units.mk0 2 two_ne_zero)) :=
  ⟨_, _, one_ne_zero_of_sq_ne_one _ _ (by norm_num)⟩

/-- The field of rational functions in two variables, the coefficients of the source. -/
abbrev TwoVariables : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- A variable, as a unit of the field of rational functions in two variables. -/
def variableUnit (i : Fin 2) : TwoVariablesˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin 2) ℚ) TwoVariables (MvPolynomial.X i)) fun h =>
    MvPolynomial.X_ne_zero i (IsFractionRing.injective _ TwoVariables (h.trans (map_zero _).symm))

/-- With `v` and `s` independent variables, no relation over `ℚ` holds between them, the unit
and `P_1` do not vanish, and `C` is commutative. -/
theorem twoVariables_test :
    AlgebraicIndependent ℚ ![(variableUnit 0 : TwoVariables), (variableUnit 1 : TwoVariables)] ∧
      (1 : AnnulusAlgebra (variableUnit 0) (variableUnit 1)) ≠ 0 ∧
      powerSum (variableUnit 0) (variableUnit 1) 1 ≠ 0 ∧
      ∀ x y : AnnulusAlgebra (variableUnit 0) (variableUnit 1), x * y = y * x := by
  have hsq : ∀ i, (variableUnit i : TwoVariables) ^ 2 ≠ 1 := fun i h => by
    rw [variableUnit, Units.val_mk0, ← map_pow, ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ)
      TwoVariables)] at h
    have h2 := congrArg (MvPolynomial.eval fun _ => (2 : ℚ)) (IsFractionRing.injective _ _ h)
    norm_num at h2
  refine ⟨?_, one_ne_zero_of_sq_ne_one _ _ (hsq 1),
    powerSum_one_ne_zero_of_sq_ne_one _ _ (hsq 1) (hsq 0), annulusAlgebra_mul_comm _ _⟩
  have h := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) TwoVariables)
    (IsFractionRing.injective _ TwoVariables)
  convert h using 1
  funext i
  fin_cases i <;> simp [variableUnit]

end Homfly.FramedAnnulus

namespace Supplements.FramedAnnulus

open scoped Manifold ContDiff
open Homfly Homfly.FramedAnnulus Skein

section Rings

variable {A : Type*} [CommRing A] {v s : Aˣ}

/-- Where `s - s⁻¹` is invertible, as in the coefficient ring of the source, exactly one `δ` solves
`(s - s⁻¹) δ = v⁻¹ - v`. -/
theorem existsUnique_circleValue (h : IsUnit ((s : A) - ↑s⁻¹)) :
    ∃! δ : A, ((s : A) - ↑s⁻¹) * δ = (↑v⁻¹ : A) - v := by
  obtain ⟨c, hc⟩ := h.dvd (a := (↑v⁻¹ : A) - v)
  exact ⟨c, hc.symm, fun δ hδ => h.mul_right_injective (hδ.trans hc)⟩

/-- The skein algebra of the annulus over a ring, a small unknot being worth `δ`. -/
abbrev ringAlgebra (v s : Aˣ) (δ : A) : AlgCat A :=
  AlgCat.of A (FramedSkein (thickenedOrientation Skein.annulusOrientation) (↑v⁻¹ : A)
    ((s : A) - ↑s⁻¹) δ)

/-- **Extension of scalars**: the skein algebra over a ring in which `s - s⁻¹` is invertible gives
`C` over each field to which the ring maps.  Every link goes to itself, products go to products, and
a semilinear map on the first is a linear map on the second in exactly one way. -/
theorem exists_extendScalars {K : Type*} [Field K] (f : A →+* K) {v' s' : Kˣ}
    (hv : (v' : K) = f v) (hs : (s' : K) = f s) (h : IsUnit ((s : A) - ↑s⁻¹)) {δ : A}
    (hδ : ((s : A) - ↑s⁻¹) * δ = (↑v⁻¹ : A) - v) :
    ∃ F : ringAlgebra v s δ →ₛₗ[f] AnnulusAlgebra v' s',
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
        F (FramedSkein.mk _ _ _ _ b hb) = FramedSkein.mk _ _ _ _ b hb) ∧
      (∀ x y, F (x * y) = F x * F y) ∧
      ∀ (P : Type) [AddCommGroup P] [Module K P] (g : ringAlgebra v s δ →ₛₗ[f] P),
        ∃! G : AnnulusAlgebra v' s' →ₗ[K] P, ∀ x, G (F x) = g x := by
  have ha : (↑v'⁻¹ : K) = f ↑v⁻¹ := by
    rw [Units.val_inv_eq_inv_val, hv]
    exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])).symm
  have hz : (s' : K) - ↑s'⁻¹ = f ((s : A) - ↑s⁻¹) := by
    rw [Units.val_inv_eq_inv_val, hs, map_sub]
    exact congrArg _ (eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])).symm
  have hδ' : ((↑v'⁻¹ : K) - v') / ((s' : K) - ↑s'⁻¹) = f δ := by
    rw [div_eq_iff (by rw [hz]; exact (h.map f).ne_zero), hz, ← map_mul, mul_comm, hδ, map_sub, ha,
      hv]
  exact FurtherTheory.FramedSkein.exists_extendScalars f _ ha hz hδ'

end Rings

/-- **The coefficient ring of the source**, the Laurent polynomials over `ℂ` in `v` and `s` with
`s - s⁻¹` inverted: it is not a field, `s - s⁻¹` is a unit of it, and the skein over it, from which
`C` over a field comes by extension of scalars, is not zero. -/
theorem sourceRing_test {A : Type*} [CommRing A] [Algebra (MvPolynomial (Fin 2) ℂ) A]
    [IsLocalization.Away (MvPolynomial.X 0 * (MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 2 - 1)) :
      MvPolynomial (Fin 2) ℂ) A] {v s : Aˣ}
    (hv : (v : A) = algebraMap (MvPolynomial (Fin 2) ℂ) A (MvPolynomial.X 0))
    (hs : (s : A) = algebraMap (MvPolynomial (Fin 2) ℂ) A (MvPolynomial.X 1)) :
    ¬ IsField A ∧ IsUnit ((s : A) - ↑s⁻¹) ∧ ∀ δ : A, ((s : A) - ↑s⁻¹) * δ = (↑v⁻¹ : A) - v →
      (1 : ringAlgebra v s δ) ≠ 0 := by
  set r : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 * (MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 2 - 1)) with hr
  have hu : IsUnit ((s : A) - ↑s⁻¹) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := A) r
    rw [hr, map_mul, map_mul] at h
    have h1 := (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right h)).mul (s⁻¹).isUnit
    rwa [map_sub, map_pow, map_one, ← hs, sub_mul, one_mul, sq, mul_assoc, Units.mul_inv,
      mul_one] at h1
  have hu2 : IsUnit (MvPolynomial.eval (fun _ => (2 : ℂ)) r) := by
    rw [isUnit_iff_ne_zero, hr]
    norm_num
  have hr0 : r ≠ 0 := fun h => hu2.ne_zero (by rw [h, map_zero])
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hr0
  let f : A →+* ℂ := IsLocalization.Away.lift r hu2
  have hf : ∀ p, f (algebraMap _ A p) = MvPolynomial.eval (fun _ => (2 : ℂ)) p :=
    IsLocalization.Away.lift_eq r hu2
  refine ⟨fun h => ?_, hu, fun δ hδ h0 => ?_⟩
  · let _ := h.toField
    have h2 : algebraMap (MvPolynomial (Fin 2) ℂ) A (MvPolynomial.X 0 - MvPolynomial.C 2) = 0 :=
      f.injective (by rw [hf, map_zero]; simp)
    have h3 := congrArg (MvPolynomial.eval fun _ => (3 : ℂ))
      (IsLocalization.injective A hle (h2.trans (map_zero _).symm))
    norm_num at h3
  · obtain ⟨F, hF, -, -⟩ := exists_extendScalars f (v := v) (s := s)
      (v' := Units.mk0 2 two_ne_zero) (s' := Units.mk0 2 two_ne_zero)
      (by rw [hv, hf]; simp) (by rw [hs, hf]; simp) hu hδ
    refine one_ne_zero_of_sq_ne_one (K := ℂ) (Units.mk0 2 two_ne_zero) (Units.mk0 2 two_ne_zero)
      (by norm_num) ((hF 0 Fin.elim0 (IsBandFamily.of_fin_zero _)).symm.trans ?_)
    exact (congrArg F h0).trans (map_zero F)

end Supplements.FramedAnnulus

end
