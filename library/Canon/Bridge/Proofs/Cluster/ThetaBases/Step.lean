/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Existence
import Canon.Lemmas.Cluster.Scattering.ClusterUnique
import Canon.Lemmas.Cluster.Scattering.Mutation.PositiveChamber
import Canon.Lemmas.Cluster.Scattering.Mutation.SignedShear
import Canon.Lemmas.Cluster.Scattering.Mutation.Theta
import Canon.Lemmas.Cluster.Scattering.NatLineSum
import Canon.Lemmas.Cluster.Scattering.StructureConstants

/-!
# The series of an exponent in two adjacent seeds

The series of an exponent at a point on a side of the hyperplane of `e k` is, reflected, the
series of the mutated exponent in the mutated seed at the sheared point. In the positive chambers
the exchange relation carries the sum of the monomials of one series to that of the other.

## Main definitions

* `Cluster.IsScaledFullRank`: exchange matrices of fixed data of full rank.
* `Cluster.exchangePoint`: the mutation of an exponent in the coordinates of `M°`.

## Main statements

* `Cluster.lineSum_eq_shear`;
* `Cluster.finsum_exchange`;
* `Cluster.multiplierTheta_add_wallExponent`.
-/

noncomputable section

open Matrix Finset

namespace Cluster

open ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+}

/-- Exchange matrices whose scaling is a full-rank matrix of fixed data with the multipliers. -/
structure IsScaledFullRank (d : ι → ℕ+) (B : Matrix ι ex ℤ) : Prop where
  /-- The scaled matrix is skew-symmetric on the exchangeable indices. -/
  skew : ∀ i j : ex, scaledMatrix d B i j = -scaledMatrix d B j i
  /-- The scaled matrix has the multipliers. -/
  multipliers : HasMultipliers (scaledMatrix d B) d
  /-- The scaled matrix is injective. -/
  injective : Function.Injective (scaledMatrix d B).mulVec

variable {B : Matrix ι ex ℤ}

/-- Mutation keeps such matrices. -/
theorem IsScaledFullRank.matrixMutation (h : IsScaledFullRank d B) (k : ex) :
    IsScaledFullRank d (Cluster.matrixMutation (fun j : ex => (j : ι)) B k) := by
  have e := scaledMatrix_matrixMutation h.skew h.multipliers k
  refine ⟨?_, ?_, ?_⟩ <;> rw [e]
  · exact shearMatrix_skew h.skew _ _
  · exact hasMultipliers_shearMatrix h.skew h.multipliers _ _
  · exact injective_mulVec_shearMatrix h.skew (mutationShift_self h.skew d k _) h.injective

/-- The matrix mutation is the shear of each side. -/
theorem IsScaledFullRank.scaledMatrix_mutation (h : IsScaledFullRank d B) (k : ex) {f : ℤ}
    (hf : f = 1 ∨ f = -1) :
    scaledMatrix d (Cluster.matrixMutation (fun j : ex => (j : ι)) B k) =
      shearMatrix (scaledMatrix d B) k (mutationShift (scaledMatrix d B) d k f) := by
  rw [scaledMatrix_matrixMutation h.skew h.multipliers k]
  rcases hf with rfl | rfl
  · exact shearMatrix_mutationShift_neg h.skew h.multipliers k 1
  · rfl

/-- A cluster diagram of such a matrix exists. -/
theorem IsScaledFullRank.exists_isClusterDiagram (h : IsScaledFullRank d B) :
    ∃ 𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ, 𝔇.IsClusterDiagram d :=
  Cluster.exists_isClusterDiagram ℚ h.multipliers h.skew h.injective

omit [DecidableEq ι] in
/-- The diagonal entry of an exchange matrix of fixed data vanishes. -/
theorem IsScaledFullRank.apply_self (h : IsScaledFullRank d B) (k : ex) : B k k = 0 := by
  have h' := h.skew k k
  have h'' : scaledMatrix d B k k = 0 := by omega
  exact (mul_eq_zero.1 h'').resolve_left (multiplierLcm_div_ne_zero d k)

omit [DecidableEq ι] in
/-- The coordinate at `k` of a point of `M°`, as the pairing with `d k • e k`. -/
theorem mul_dualBasisPoint_ediv (d : ι → ℕ+) (w : ι → ℤ) (k : ι) :
    ((d k : ℕ) : ℤ) * dualBasisPoint d w k / (multiplierLcm d : ℤ) = w k := by
  rw [dualBasisPoint, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (coe_dvd_multiplierLcm d k),
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d))]

/-- The mutation of an exponent in the coordinates of `M°`, computed on the side `f`. -/
def exchangePoint (B : Matrix ι ex ℤ) (k : ex) (f : ℤ) (g : ι → ℤ) : ι → ℤ :=
  shearPoint (k : ι) (exchangeShift B k f) g + fun i => ((-f * g k).toNat : ℤ) * B i k

/-- The mutation of an exponent in the coordinates of the walls. -/
theorem dualBasisPoint_exchangePoint (h : IsScaledFullRank d B) (k : ex) (f : ℤ) (g : ι → ℤ) :
    dualBasisPoint d (exchangePoint B k f g) =
      mutationPoint (scaledMatrix d B) d k f (dualBasisPoint d g) := by
  rw [exchangePoint, mutationPoint, mutationExponent, mul_dualBasisPoint_ediv,
    ← dualBasisPoint_shearPoint_exchangeShift h.multipliers]
  funext i
  simp only [dualBasisPoint, scaledMatrix, of_apply, Pi.add_apply]
  ring

/-- The mutation of an exponent does not depend on the side. -/
theorem exchangePoint_eq (h : IsScaledFullRank d B) (k : ex) {f f' : ℤ} (hf : f = 1 ∨ f = -1)
    (hf' : f' = 1 ∨ f' = -1) (g : ι → ℤ) : exchangePoint B k f g = exchangePoint B k f' g := by
  have key : ∀ e : ℤ, exchangePoint B k (-e) g = exchangePoint B k e g := fun e =>
    dualBasisHom_injective d (show dualBasisPoint d _ = dualBasisPoint d _ by
      rw [dualBasisPoint_exchangePoint h, dualBasisPoint_exchangePoint h,
        mutationPoint_neg h.skew h.multipliers k e (isMultiplierExponent_dualBasisPoint d g)])
  rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl
  exacts [rfl, (key 1).symm, key 1, rfl]

omit [DecidableEq ι] in
/-- The coordinate at `k` of a point on no rational hyperplane is not zero. -/
theorem IsGenericOn.apply_ne_zero {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (k : ex) : Q k ≠ 0 :=
  fun h => wallNormal_ne_zero (ne_zero_of_gcd_eq_one (gcd_single_one k))
    (hQ.eq_zero ((intPairing_wallNormal_single k Q).trans h))

/-- The series of a cluster diagram at one generic point, from any base point. -/
theorem coeff_thetaTransport_eq_lineSum {A : Matrix ι ex ℤ} {𝔇 : ScatteringDiagram A ℚ}
    (h : 𝔇.IsClusterDiagram d) {base Q : ι → ℝ} (hbase : IsGenericOn 0 base)
    (hQ : IsGenericOn 0 Q) (G : ι → ℤ) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (thetaTransport A 1 (𝔇.rescale d).wallFunctionAt G base Q) =
      (𝔇.rescale d).lineSum 1 G Q ν :=
  (lineSum_eq_coeff_thetaTransport h.skew (h.isConsistentFamily_rescale h.skew) hbase
    (hQ.isArrivalPoint _) hQ (hQ.isBehind_self _ _)).symm

/-- The coefficient of a theta function at an exponent is the series at the degree. -/
theorem multiplierTheta_add_wallExponent {A : Matrix ι ex ℤ} {𝔇 : ScatteringDiagram A ℚ}
    (h : 𝔇.IsClusterDiagram d) (hinj : Function.Injective (wallExponent A)) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) {G : ι → ℤ} (hG : IsMultiplierExponent d G) (ν : ex →₀ ℕ) :
    𝔇.multiplierTheta d Q G (G + wallExponent A ν) = (𝔇.rescale d).lineSum 1 G Q ν := by
  by_cases h0 : G = 0
  · rw [multiplierTheta, if_pos h0, h0, ← coeff_lineSeries,
      lineSeries_zero h.skew (h.isConsistentFamily_rescale h.skew) hQ, MvPowerSeries.coeff_one,
      zero_add]
    exact if_congr ⟨fun e => hinj (e.trans (wallExponent_zero A).symm),
      fun e => by rw [e, wallExponent_zero]⟩ rfl rfl
  · rw [multiplierTheta_eq_quantumTheta_rescale h.1 hG, quantumTheta_eq_lineSum hinj hQ h0]

/-- The series at a point on the side `f` is that of the mutated exponent at the sheared point,
reflected. -/
theorem lineSum_eq_shear {A A' : Matrix ι ex ℤ} {𝔇 : ScatteringDiagram A ℚ}
    {𝔇' : ScatteringDiagram A' ℚ} (h : 𝔇.IsClusterDiagram d) (h' : 𝔇'.IsClusterDiagram d)
    {k : ex} {f : ℤ} (hf : f = 1 ∨ f = -1)
    (hA' : A' = shearMatrix A k (mutationShift A d k f)) {G : ι → ℤ}
    (hG : IsMultiplierExponent d G) {z : ι → ℝ} (hz : IsGenericOn 0 z)
    (hzk : 0 < (f : ℝ) * z k) (ν : ex →₀ ℕ) :
    (𝔇.rescale d).lineSum 1 G z ν =
      if ν k ≤ shearBound (mutationShift A d k f) ν + mutationExponent d k f G then
        (𝔇'.rescale d).lineSum 1 (mutationPoint A d k f G)
          (shearPoint (k : ι) (mutationShift A d k f) z)
          (shearDegree k (mutationShift A d k f) (mutationExponent d k f G) ν)
      else 0 := by
  subst hA'
  have hz' := hz.shear_zero (k : ι) (mutationShift A d k f)
  rw [← coeff_thetaTransport_eq_lineSum h hz hz,
    (h.isClusterFamily h.skew).coeff_thetaTransport_shear k hf (h'.isClusterFamily h'.skew) hG hz
      hz' hz hzk, coeff_thetaTransport_eq_lineSum h' hz' hz']

/-- The series at two points of the positive chamber agree. -/
theorem lineSum_eq_of_pos {A : Matrix ι ex ℤ} {𝔇 : ScatteringDiagram A ℚ}
    (h : 𝔇.IsClusterDiagram d) {Q Q' : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQpos : ∀ i ∈ ex, 0 < Q i) (hQ' : IsGenericOn 0 Q') (hQ'pos : ∀ i ∈ ex, 0 < Q' i)
    (G : ι → ℤ) (ν : ex →₀ ℕ) :
    (𝔇.rescale d).lineSum 1 G Q' ν = (𝔇.rescale d).lineSum 1 G Q ν := by
  rw [← coeff_thetaTransport_eq_lineSum h hQ hQ', ← coeff_thetaTransport_eq_lineSum h hQ hQ,
    (h.isConsistentFamily_rescale h.skew).coeff_thetaTransport_eq_of_pos h.skew hQ hQ hQpos hQ'
      hQ'pos]

/-- In the positive chamber an exponent with non-negative coordinates at the exchangeable indices
has only the monomial. -/
theorem lineSum_eq_one_of_pos {A : Matrix ι ex ℤ} {𝔇 : ScatteringDiagram A ℚ}
    (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQpos : ∀ i ∈ ex, 0 < Q i) {a : ι → ℤ} (ha : ∀ i ∈ ex, 0 ≤ a i) (ν : ex →₀ ℕ) :
    (𝔇.rescale d).lineSum 1 (dualBasisPoint d a) Q ν = if ν = 0 then 1 else 0 := by
  rw [← coeff_thetaTransport_eq_lineSum h hQ hQ,
    (h.isConsistentFamily_rescale h.skew).coeff_thetaTransport_of_pos
      (m := dualBasisPoint d a) h.skew hQ hQ hQpos
      fun i hi => mul_nonneg (Int.natCast_nonneg _) (ha i hi)]

/-- A generic point of the hyperplane of `e k` next to the positive chamber, and points on its
two sides. -/
theorem exists_adjacent_points (k : ex) (c : ι → ℕ) (ν : ex →₀ ℕ) :
    ∃ x a b : ι → ℝ, IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) x ∧
      IsGenericOn 0 a ∧ IsGenericOn 0 b ∧ (∀ i ∈ ex, 0 < a i) ∧ b k < 0 ∧
      (∀ i ∈ ex, i ≠ k → 0 < b i + c i * b k) ∧
      ∀ p ≤ ν, intPairing (wallNormal p) x ≠ 0 →
        0 < intPairing (wallNormal p) a * intPairing (wallNormal p) x ∧
        0 < intPairing (wallNormal p) b * intPairing (wallNormal p) x := by
  classical
  set U : Set (ι → ℝ) := ⋂ i ∈ ex.erase (k : ι), {w | 0 < w i}
  have hU : IsOpen U :=
    isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)
  set x₀ : ι → ℝ := fun i => if i = k then 0 else 1
  obtain ⟨x, hxU, hx⟩ := exists_isGenericOn_nhds (wallNormal (Finsupp.single k 1 : ex →₀ ℕ))
    (y := x₀) (by rw [intPairing_wallNormal_single]; simp [x₀]) (hU.mem_nhds
      (Set.mem_iInter₂.2 fun i hi => by simp [x₀, Finset.ne_of_mem_erase hi]))
  have hxk : x k = 0 := by rw [← intPairing_wallNormal_single k x]; exact hx.1
  set unit : ι → ι → ℤ := fun i => Pi.single i 1
  set shifted : ι → ι → ℤ := fun i => Pi.single i 1 + Pi.single (k : ι) (c i : ℤ)
  set S : Finset (ι → ℤ) :=
    (Finset.Iic ν).image wallNormal ∪ (ex.image unit ∪ ex.image shifted)
  obtain ⟨a, ha, hak, hSa⟩ := exists_isGenericOn_zero_side (k := k) (x := x) (e := 1)
    (by rw [hxk, mul_zero]) one_ne_zero S
  obtain ⟨b, hb, hbk, hSb⟩ := exists_isGenericOn_zero_side (k := k) (x := x) (e := -1)
    (by rw [hxk, mul_zero]) (neg_ne_zero.2 one_ne_zero) S
  have hunit : ∀ (i : ι) (w : ι → ℝ), intPairing (unit i) w = w i := fun i w => by
    simp [unit, intPairing, dotProduct, Pi.single_apply]
  have hshift : ∀ (i : ι) (w : ι → ℝ), intPairing (shifted i) w = w i + c i * w k := fun i w => by
    simp [shifted, intPairing, dotProduct, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  have hxi : ∀ i ∈ ex, i ≠ k → 0 < x i := fun i hi hik =>
    Set.mem_iInter₂.1 hxU i (Finset.mem_erase.2 ⟨hik, hi⟩)
  refine ⟨x, a, b, hx, ha, hb, fun i hi => ?_, by linarith, fun i hi hik => ?_,
    fun p hp hne => ⟨hSa _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_Iic.2 hp))) hne, hSb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_Iic.2 hp))) hne⟩⟩
  · rcases eq_or_ne i (k : ι) with rfl | hik
    · linarith
    · have h := hSa (unit i) (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hi))) (by rw [hunit]; exact (hxi i hi hik).ne')
      rw [hunit, hunit] at h
      exact pos_of_mul_pos_left h (hxi i hi hik).le
  · have h := hSb (shifted i) (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hi))) (by
        rw [hshift, hxk, mul_zero, add_zero]; exact (hxi i hi hik).ne')
    rw [hshift, hshift, hxk, mul_zero, add_zero] at h
    exact pos_of_mul_pos_left h (hxi i hi hik).le

/-- If the series of the mutated exponent in the positive chamber of the mutated seed is finite,
so is that of the exponent in the positive chamber, and the exchange relation carries one sum of
monomials to the other. -/
theorem finsum_exchange (hB : IsScaledFullRank d B) (k : ex)
    {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ} (h : 𝔇.IsClusterDiagram d)
    {𝔇' : ScatteringDiagram (scaledMatrix d
      (matrixMutation (fun j : ex => (j : ι)) B k)) ℚ} (h' : 𝔇'.IsClusterDiagram d)
    (g : ι → ℤ) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQpos : ∀ i ∈ ex, 0 < Q i)
    (hfin : (Function.support ((𝔇'.rescale d).lineSum 1
      (dualBasisPoint d (exchangePoint B k (-1) g)) Q)).Finite)
    {F : Type*} [Field F] [Algebra ℚ F] {x : ι → F} (hx : ∀ i, x i ≠ 0) {y : F} (hy0 : y ≠ 0)
    (hy : x k * y = ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) :
    (Function.support ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) Q)).Finite ∧
      ∑ᶠ ν : ex →₀ ℕ, algebraMap ℚ F ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) Q ν) *
          ∏ i, x i ^ (g + B *ᵥ (Nat.cast ∘ ν)) i =
        ∑ᶠ ν : ex →₀ ℕ, algebraMap ℚ F ((𝔇'.rescale d).lineSum 1
            (dualBasisPoint d (exchangePoint B k (-1) g)) Q ν) *
          ∏ i, Function.update x k y i ^ (exchangePoint B k (-1) g +
            matrixMutation (fun j : ex => (j : ι)) B k *ᵥ (Nat.cast ∘ ν)) i := by
  classical
  set g' := exchangePoint B k (-1) g
  set c := mutationShift (scaledMatrix d B) d k (-1) with hc
  set G := dualBasisPoint d g
  set G' := dualBasisPoint d g'
  set s := mutationExponent d k (-1) G with hs
  have hGm : IsMultiplierExponent d G := isMultiplierExponent_dualBasisPoint d g
  have hG : G' = mutationPoint (scaledMatrix d B) d k (-1) G :=
    dualBasisPoint_exchangePoint hB k (-1) g
  have hA' : scaledMatrix d (matrixMutation (fun j : ex => (j : ι)) B k) =
      shearMatrix (scaledMatrix d B) k c :=
    hB.scaledMatrix_mutation k (Or.inr rfl)
  have hc' : mutationShift (shearMatrix (scaledMatrix d B) k c) d k 1 = c := by
    simpa using mutationShift_shearMatrix hB.multipliers k c (-1)
  have hs' : mutationExponent d k 1 G' = s := by
    rw [hG]
    simpa using mutationExponent_mutationPoint (k := k) (e := -1) hB.skew hGm
  have hnat : ∀ ν, ∃ n : ℕ, (𝔇.rescale d).lineSum 1 G Q ν = n := fun ν =>
    h.exists_nat_lineSum h.skew hGm ν Q (hQ.isArrivalPoint _)
  have hsupp : ∀ ν, shearBound c ν + s < ν k → (𝔇'.rescale d).lineSum 1 G' Q ν = 0 := by
    intro ν hν
    rw [lineSum_eq_shear h' h (f := 1) (Or.inl rfl) (A' := scaledMatrix d B)
      (by rw [hA', hc', shearMatrix_shearMatrix]) (isMultiplierExponent_dualBasisPoint d g') hQ
      (by simpa using hQpos k k.2), if_neg]
    rw [hA', hc', hs']
    exact not_le.2 hν
  refine finsum_monomial_eq_of_crossing hB.skew hB.multipliers k (g := g) (g' := g') (s := s) hG
    hnat hfin hsupp (fun ν => ?_) hx hy0 hy
  obtain ⟨x, a, b, hx, ha, hb, hapos, hbk, hbi, hab⟩ := exists_adjacent_points k c ν
  have hbpos : ∀ i ∈ ex, 0 < shearPoint (k : ι) c b i := by
    intro i hi
    rcases eq_or_ne i (k : ι) with rfl | hik
    · rw [shearPoint_self]
      linarith
    · rw [shearPoint_of_ne hik]
      exact hbi i hi hik
  have hF := h.isClusterFamily h.skew
  have h1 := lineSum_eq_shear h h' (f := -1) (Or.inr rfl) hA' hGm hb (by push_cast; linarith) ν
  rw [← hc, ← hs, ← hG, lineSum_eq_of_pos h' hQ hQpos (hb.shear_zero _ _) hbpos] at h1
  rw [← h1, ← coeff_thetaTransport_eq_lineSum h hQ hb,
    hF.coeff_thetaTransport_cross k (f := 1) (Or.inl rfl) hQ ha hb hx
      (by simpa using hapos k k.2) (by simpa using hbk) ν hab]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_thetaTransport_eq_lineSum h hQ ha, lineSum_eq_of_pos h hQ hQpos ha hapos]
  congr 4
  rw [show G + wallExponent (scaledMatrix d B) ν = dualBasisPoint d (g + B *ᵥ (Nat.cast ∘ ν)) by
    rw [wallExponent, scaledMatrix_mulVec]
    exact (map_add (dualBasisHom d) _ _).symm, dualBasisPoint, one_mul, div_mul_eq_mul_div,
    div_eq_iff (Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d))]
  generalize (g + B *ᵥ (Nat.cast ∘ ν)) k = z
  exact_mod_cast show ((d k : ℕ) : ℤ) * (((multiplierLcm d / d k : ℕ) : ℤ) * z) =
    z * (multiplierLcm d : ℤ) by
      rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (coe_dvd_multiplierLcm d k), mul_comm]

end Cluster
