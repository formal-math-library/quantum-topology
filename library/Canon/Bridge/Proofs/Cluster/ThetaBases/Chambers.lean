/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Step
import Canon.Lemmas.Cluster.Scattering.Mutation.Cone

/-!
# The chambers of the seeds reached by exchanges

A seed reached from `(x, B)` by exchanges has vectors `v i` in `M°`, a basis. At a point of
their cone the series of a non-negative combination of them is one monomial, in the positive
chamber it is the corresponding monomial in the variables of the seed, and the series of any
exponent with finitely many terms in every chamber gives one element of the field in every seed.
Each cone lies on one side of every hyperplane of `e k`, which gives the vectors of the next seed.

## Main definitions

* `Cluster.IsChamberVectors`: the vectors of a seed.

## Main statements

* `Cluster.IsChamberVectors.finsum_eq_prod`;
* `Cluster.IsChamberVectors.lineSum_eq_ite`;
* `Cluster.IsChamberVectors.exists_sign`;
* `Cluster.IsChamberVectors.finsum_eq_finsum`.
-/

noncomputable section

open Matrix Finset

namespace Cluster

open ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+}

omit [Fintype ι] in
/-- The combination of the unit vectors with given coefficients. -/
theorem sum_smul_single [Fintype ι] (a : ι → ℤ) : ∑ i, a i • (Pi.single i 1 : ι → ℤ) = a := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

omit [DecidableEq ι] in
/-- An exponent and the value of the matrix at a degree, in the coordinates of the walls. -/
theorem dualBasisPoint_add_mulVec (d : ι → ℕ+) (B : Matrix ι ex ℤ) (g : ι → ℤ) (ν : ex →₀ ℕ) :
    dualBasisPoint d (g + B *ᵥ (Nat.cast ∘ ν)) =
      dualBasisPoint d g + wallExponent (scaledMatrix d B) ν := by
  rw [wallExponent, scaledMatrix_mulVec]
  exact map_add (dualBasisHom d) _ _

variable {B : Matrix ι ex ℤ}

/-- Below the bound the shear carries the exponents of a series to those of the exchanged one. -/
theorem shearPoint_add_mulVec (h : IsScaledFullRank d B) (k : ex) {f : ℤ} (hf : f = 1 ∨ f = -1)
    (g : ι → ℤ) {ν : ex →₀ ℕ}
    (hν : ν k ≤ shearBound (mutationShift (scaledMatrix d B) d k f) ν +
      mutationExponent d k f (dualBasisPoint d g)) :
    shearPoint (k : ι) (exchangeShift B k f) (g + B *ᵥ (Nat.cast ∘ ν)) =
      exchangePoint B k f g + Cluster.matrixMutation (fun j : ex => (j : ι)) B k *ᵥ (Nat.cast ∘
        shearDegree k (mutationShift (scaledMatrix d B) d k f)
          (mutationExponent d k f (dualBasisPoint d g)) ν) := by
  refine dualBasisHom_injective d (show dualBasisPoint d _ = dualBasisPoint d _ from ?_)
  rw [dualBasisPoint_shearPoint_exchangeShift h.multipliers, dualBasisPoint_add_mulVec,
    dualBasisPoint_add_mulVec, h.scaledMatrix_mutation k hf, dualBasisPoint_exchangePoint h]
  exact shearPoint_add_wallExponent h.skew (mutationShift_self h.skew d k f) rfl hν

/-- The series of the exchanged exponent at the sheared point is the reflected series. -/
theorem lineSum_mutationPoint_eq_shear {A A' : Matrix ι ex ℤ} {𝔇 : ScatteringDiagram A ℚ}
    {𝔇' : ScatteringDiagram A' ℚ} (h : 𝔇.IsClusterDiagram d) (h' : 𝔇'.IsClusterDiagram d)
    (hd : HasMultipliers A d) {k : ex} {f : ℤ} (hf : f = 1 ∨ f = -1)
    (hA' : A' = shearMatrix A k (mutationShift A d k f)) {G : ι → ℤ}
    (hG : IsMultiplierExponent d G) {z : ι → ℝ} (hz : IsGenericOn 0 z)
    (hzk : 0 < (f : ℝ) * z k) (μ : ex →₀ ℕ) :
    (𝔇'.rescale d).lineSum 1 (mutationPoint A d k f G)
        (shearPoint (k : ι) (mutationShift A d k f) z) μ =
      if μ k ≤ shearBound (mutationShift A d k f) μ + mutationExponent d k f G then
        (𝔇.rescale d).lineSum 1 G z
          (shearDegree k (mutationShift A d k f) (mutationExponent d k f G) μ)
      else 0 := by
  subst hA'
  have hc : mutationShift (shearMatrix A k (mutationShift A d k f)) d k (-f) =
      mutationShift A d k f := mutationShift_shearMatrix hd k _ f
  rw [lineSum_eq_shear h' h (f := -f) (by omega) (by rw [hc, shearMatrix_shearMatrix])
    (isMultiplierExponent_mutationPoint hd hG) (hz.shear_zero _ _)
    (by rw [shearPoint_self, Int.cast_neg]; linarith), hc,
    mutationExponent_mutationPoint h.skew hG, mutationPoint_mutationPoint h.skew hd hG,
    shearPoint_shearPoint]

variable {F : Type*} [Field F]

/-- The vectors of a seed with the family `S`, reached from the family `x` with the matrix `B`. At
an exchange at `k` the vectors are sheared by the shifts of a side `f` on which all of them are. -/
inductive IsChamberVectors (S : ι → F) : (ι → F) → Matrix ι ex ℤ → (ι → ι → ℤ) → Prop
  | refl (B : Matrix ι ex ℤ) : IsChamberVectors S S B fun i => Pi.single i 1
  | step {x : ι → F} {B : Matrix ι ex ℤ} {v : ι → ι → ℤ} (k : ex) (f : ℤ) (hf : f = 1 ∨ f = -1)
      (hx : ∀ i, x i ≠ 0) {y : F} (hy0 : y ≠ 0)
      (hy : x k * y = ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat)
      (h : IsChamberVectors S (Function.update x k y)
        (matrixMutation (fun j : ex => (j : ι)) B k) v)
      (hsign : ∀ i, f * v i k ≤ 0) :
      IsChamberVectors S x B fun i => shearPoint (k : ι) (exchangeShift B k f) (v i)

namespace IsChamberVectors

variable {S x : ι → F} {v : ι → ι → ℤ}

/-- The vectors at the frozen indices are the unit vectors. -/
theorem apply_of_notMem (hv : IsChamberVectors S x B v) {i : ι} (hi : i ∉ ex) :
    v i = Pi.single i 1 := by
  induction hv with
  | refl => rfl
  | @step _ _ _ k _ _ _ _ _ _ _ _ ih =>
    simp only [ih]
    exact shearPoint_single (fun e => hi (by rw [e]; exact k.2)) _ _

/-- The vectors at the frozen indices have no exchangeable coordinates. -/
theorem apply_eq_zero (hv : IsChamberVectors S x B v) {i : ι} (hi : i ∉ ex) (k : ex) :
    v i k = 0 := by
  rw [hv.apply_of_notMem hi, Pi.single_eq_of_ne fun e => hi (by rw [← e]; exact k.2)]

/-- Every exponent is an integral combination of the vectors. -/
theorem exists_sum_smul_eq (hv : IsChamberVectors S x B v) (w : ι → ℤ) :
    ∃ a : ι → ℤ, ∑ i, a i • v i = w := by
  induction hv generalizing w with
  | refl => exact ⟨w, sum_smul_single w⟩
  | @step _ B _ k f _ _ _ _ _ _ _ ih =>
    obtain ⟨a, ha⟩ := ih (shearPoint (k : ι) (exchangeShift B k f) w)
    exact ⟨a, by rw [← shearPoint_sum, ha, shearPoint_shearPoint]⟩

/-- A combination with non-negative exchangeable coefficients is exchanged to that of the vectors
before the shear. -/
theorem exchangePoint_sum_smul {k : ex} {f : ℤ} {x : ι → F} {B' : Matrix ι ex ℤ}
    (hv : IsChamberVectors S x B' v) (hsign : ∀ i, f * v i k ≤ 0) {a : ι → ℤ}
    (ha : ∀ i ∈ ex, 0 ≤ a i) :
    exchangePoint B k f (∑ i, a i • shearPoint (k : ι) (exchangeShift B k f) (v i)) =
      ∑ i, a i • v i := by
  have hle : f * (∑ i, a i • v i) k ≤ 0 := by
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    by_cases hi : i ∈ ex
    · exact mul_nonpos_of_nonneg_of_nonpos (ha i hi) (hsign i)
    · rw [hv.apply_eq_zero hi k, mul_zero, mul_zero]
  rw [exchangePoint, ← shearPoint_sum, shearPoint_shearPoint, shearPoint_self, neg_mul_neg,
    Int.toNat_of_nonpos hle]
  funext i
  simp

/-- A general point of the sheared cone is on the side of the shear and shears into the cone. -/
theorem mem_chamberCone_and_pos {k : ex} {f : ℤ} {B' : Matrix ι ex ℤ}
    (hv : IsChamberVectors S x B' v) (hB : IsScaledFullRank d B) (hf : f = 1 ∨ f = -1)
    (hsign : ∀ i, f * v i k ≤ 0) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQv : Q ∈ chamberCone ex d fun i => shearPoint (k : ι) (exchangeShift B k f) (v i)) :
    shearPoint (k : ι) (mutationShift (scaledMatrix d B) d k f) Q ∈ chamberCone ex d v ∧
      0 < (f : ℝ) * Q k := by
  have hQ' := shearPoint_mem_chamberCone hB.multipliers k f hQv
  refine ⟨hQ', ?_⟩
  have hle := mul_apply_nonpos_of_mem_chamberCone (k := (k : ι)) (f := f) hsign
    (fun i hi => hv.apply_eq_zero hi k) hQ'
  rw [shearPoint_self] at hle
  have hne : (f : ℝ) * Q k ≠ 0 :=
    mul_ne_zero (by rcases hf with rfl | rfl <;> norm_num) (hQ.apply_ne_zero k)
  exact lt_of_le_of_ne (by linarith) hne.symm

/-- In the positive chamber the series of a combination of the vectors with non-negative
exchangeable coefficients is finite and is the monomial of the seed. -/
theorem finsum_eq_prod [Algebra ℚ F] (hv : IsChamberVectors S x B v) (hB : IsScaledFullRank d B)
    {a : ι → ℤ} (ha : ∀ i ∈ ex, 0 ≤ a i) {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ}
    (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQpos : ∀ i ∈ ex, 0 < Q i) :
    (Function.support ((𝔇.rescale d).lineSum 1
        (dualBasisPoint d (∑ i, a i • v i)) Q)).Finite ∧
      ∑ᶠ ν : ex →₀ ℕ, algebraMap ℚ F
          ((𝔇.rescale d).lineSum 1 (dualBasisPoint d (∑ i, a i • v i)) Q ν) *
        ∏ i, x i ^ ((∑ j, a j • v j) + B *ᵥ (Nat.cast ∘ ν)) i = ∏ i, S i ^ a i := by
  induction hv with
  | refl B =>
    simp only [sum_smul_single]
    have hval := lineSum_eq_one_of_pos h hQ hQpos ha
    refine ⟨(Set.finite_singleton 0).subset fun ν hν => by
      by_contra h0
      exact hν ((hval ν).trans (if_neg h0)), ?_⟩
    rw [finsum_eq_single _ 0 fun ν hν => by rw [hval, if_neg hν, map_zero, zero_mul], hval,
      if_pos rfl, map_one, one_mul]
    simp
  | @step x B v k f hf hx y hy0 hy hv' hsign ih =>
    obtain ⟨𝔇', h'⟩ := (hB.matrixMutation k).exists_isClusterDiagram
    obtain ⟨hfin, hsum⟩ := ih (hB.matrixMutation k) h'
    have hg := hv'.exchangePoint_sum_smul (B := B) hsign ha
    rw [exchangePoint_eq hB k hf (Or.inr rfl)] at hg
    rw [← hg] at hfin hsum
    obtain ⟨hfin', hsum'⟩ := finsum_exchange hB k h h' _ hQ hQpos hfin hx hy0 hy
    exact ⟨hfin', hsum'.trans hsum⟩

/-- At a general point of the cone the series of a combination of the vectors with non-negative
exchangeable coefficients is its monomial. -/
theorem lineSum_eq_ite (hv : IsChamberVectors S x B v) (hB : IsScaledFullRank d B)
    {a : ι → ℤ} (ha : ∀ i ∈ ex, 0 ≤ a i) {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ}
    (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQv : Q ∈ chamberCone ex d v) (ν : ex →₀ ℕ) :
    (𝔇.rescale d).lineSum 1 (dualBasisPoint d (∑ i, a i • v i)) Q ν = if ν = 0 then 1 else 0 := by
  induction hv generalizing Q ν with
  | refl B =>
    rw [sum_smul_single]
    exact lineSum_eq_one_of_pos h hQ (mem_chamberCone_single.1 hQv) ha ν
  | @step x B v k f hf hx y hy0 hy hv' hsign ih =>
    obtain ⟨𝔇', h'⟩ := (hB.matrixMutation k).exists_isClusterDiagram
    obtain ⟨hQ', hfQ⟩ := hv'.mem_chamberCone_and_pos hB hf hsign hQ hQv
    have hg := hv'.exchangePoint_sum_smul (B := B) hsign ha
    set g := ∑ i, a i • shearPoint (k : ι) (exchangeShift B k f) (v i) with hgdef
    set c := mutationShift (scaledMatrix d B) d k f
    have hs : mutationExponent d k f (dualBasisPoint d g) = 0 := by
      rw [mutationExponent, mul_dualBasisPoint_ediv, Int.toNat_eq_zero, hgdef, Finset.sum_apply,
        Finset.mul_sum]
      refine Finset.sum_nonpos fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, shearPoint_self, mul_left_comm, neg_mul_neg]
      by_cases hi : i ∈ ex
      · exact mul_nonpos_of_nonneg_of_nonpos (ha i hi) (hsign i)
      · rw [hv'.apply_eq_zero hi k, mul_zero, mul_zero]
    rw [lineSum_eq_shear h h' hf (hB.scaledMatrix_mutation k hf)
      (isMultiplierExponent_dualBasisPoint d g) hQ hfQ, hs,
      ← dualBasisPoint_exchangePoint hB, hg, ih (hB.matrixMutation k) h' (hQ.shear_zero _ _) hQ']
    have hck : c k = 0 := mutationShift_self hB.skew d k f
    have hzero : shearDegree k c 0 (0 : ex →₀ ℕ) = 0 := by
      ext i
      rcases eq_or_ne i k with rfl | hi
      · simp [shearBound]
      · simp [shearDegree_of_ne hi]
    rcases eq_or_ne ν 0 with rfl | hν
    · rw [if_pos (by simp), show shearDegree k (mutationShift (scaledMatrix d B) d k f) 0
        (0 : ex →₀ ℕ) = 0 from hzero]
    · rw [if_neg hν]
      split_ifs with h1 h2
      · refine absurd ?_ hν
        rw [← shearDegree_shearDegree hck h1, h2, hzero]
      · rfl
      · rfl

/-- The series of any exponent is the same at all general points of the cone. -/
theorem lineSum_eq_of_mem (hv : IsChamberVectors S x B v) (hB : IsScaledFullRank d B)
    {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ} (h : 𝔇.IsClusterDiagram d) {G : ι → ℤ}
    (hG : IsMultiplierExponent d G) {Q Q' : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQv : Q ∈ chamberCone ex d v) (hQ' : IsGenericOn 0 Q') (hQv' : Q' ∈ chamberCone ex d v)
    (ν : ex →₀ ℕ) :
    (𝔇.rescale d).lineSum 1 G Q' ν = (𝔇.rescale d).lineSum 1 G Q ν := by
  induction hv generalizing G Q Q' ν with
  | refl B =>
    exact lineSum_eq_of_pos h hQ (mem_chamberCone_single.1 hQv) hQ'
      (mem_chamberCone_single.1 hQv') G ν
  | @step x B v k f hf hx y hy0 hy hv' hsign ih =>
    obtain ⟨𝔇', h'⟩ := (hB.matrixMutation k).exists_isClusterDiagram
    obtain ⟨hQk, hfQ⟩ := hv'.mem_chamberCone_and_pos hB hf hsign hQ hQv
    obtain ⟨hQk', hfQ'⟩ := hv'.mem_chamberCone_and_pos hB hf hsign hQ' hQv'
    rw [lineSum_eq_shear h h' hf (hB.scaledMatrix_mutation k hf) hG hQ hfQ,
      lineSum_eq_shear h h' hf (hB.scaledMatrix_mutation k hf) hG hQ' hfQ',
      ih (hB.matrixMutation k) h' (isMultiplierExponent_mutationPoint hB.multipliers hG)
        (hQ.shear_zero _ _) hQk (hQ'.shear_zero _ _) hQk']

/-- The vectors lie on one side of every hyperplane of `e k`. -/
theorem exists_sign (hv : IsChamberVectors S x B v) (hB : IsScaledFullRank d B) (k : ex) :
    ∃ f : ℤ, (f = 1 ∨ f = -1) ∧ ∀ i, f * v i k ≤ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨p, hp⟩ := hno 1 (Or.inl rfl)
  obtain ⟨q, hq⟩ := hno (-1) (Or.inr rfl)
  rw [one_mul] at hp
  have hpex : p ∈ ex := by
    by_contra hn
    exact hp.ne' (hv.apply_eq_zero hn k)
  obtain ⟨z, a, b, hz, haU, hbU, ha, hb, hak, hbk⟩ := exists_mem_chamberCone_side (d := d)
    hv.exists_sum_smul_eq hp (show v q k < 0 by linarith)
  obtain ⟨𝔇, h⟩ := hB.exists_isClusterDiagram
  have hsum : ∑ i, (Pi.single p 1 : ι → ℤ) i • v i = v p := by
    simp [Pi.single_apply, Finset.sum_ite_eq']
  have hval : ∀ Q, IsGenericOn 0 Q → Q ∈ chamberCone ex d v → ∀ ν : ex →₀ ℕ,
      MvPowerSeries.coeff ν (thetaTransport (scaledMatrix d B) 1 (𝔇.rescale d).wallFunctionAt
        (dualBasisPoint d (v p)) a Q) = if ν = 0 then 1 else 0 := fun Q hQ hQv ν => by
    rw [coeff_thetaTransport_eq_lineSum h ha hQ, ← hsum]
    refine hv.lineSum_eq_ite hB (fun i _ => ?_) h hQ hQv ν
    rcases eq_or_ne i p with rfl | hi <;> simp [*]
  set ν : ex →₀ ℕ := Finsupp.single k 1
  have hν0 : ν ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hcr := (h.isClusterFamily h.skew).coeff_thetaTransport_cross k (f := 1) (Or.inl rfl)
    (m := dualBasisPoint d (v p)) ha ha hb hz (by simpa using hak) (by simpa using hbk) ν
    fun r hr hne => by
      obtain ⟨l, rfl⟩ : ∃ l, r = Finsupp.single k l := ⟨r k, Finsupp.ext fun i => by
        rcases eq_or_ne i k with rfl | hi
        · simp
        · have := hr i
          simp [ν, Finsupp.single_eq_of_ne hi] at this ⊢
          omega⟩
      refine absurd ?_ hne
      have hl : l ≤ 1 := by simpa [ν] using hr k
      interval_cases l
      · rw [Finsupp.single_zero, wallNormal_zero]
        exact intPairing_zero_left z
      · exact hz.1
  rw [hval b hb hbU, if_neg hν0, show ν k = 1 by simp [ν], Finset.sum_range_succ,
    Finset.sum_range_one, hval a ha haU, hval a ha haU,
    if_neg (fun e => by simpa [ν] using DFunLike.congr_fun e k), mul_zero, zero_add,
    if_pos (by ext i; rcases eq_or_ne i k with rfl | hi <;> simp [ν, *]), mul_one] at hcr
  have hwall : (dualBasisPoint d (v p) + wallExponent (scaledMatrix d B) ν) k =
      dualBasisPoint d (v p) k := by
    have hkk : scaledMatrix d B k k = 0 := by have := hB.skew k k; omega
    simp [ν, wallExponent, mulVec, dotProduct, Finsupp.single_apply, hkk]
  have hD : (multiplierLcm d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d)
  have hexp : ((d k : ℕ) : ℚ) / multiplierLcm d *
      ((1 * (dualBasisPoint d (v p) + wallExponent (scaledMatrix d B) ν) k : ℤ) : ℚ) =
      ((v p k).toNat : ℚ) := by
    rw [hwall, one_mul, div_mul_eq_mul_div, div_eq_iff hD]
    have e : ((d k : ℕ) : ℤ) * dualBasisPoint d (v p) k =
        ((v p k).toNat : ℤ) * multiplierLcm d := by
      rw [dualBasisPoint, ← mul_assoc, ← Nat.cast_mul,
        Nat.mul_div_cancel' (coe_dvd_multiplierLcm d k), Int.toNat_of_nonneg hp.le, mul_comm]
    exact_mod_cast e
  rw [hexp, ratPower_natCast (by simp), coeff_one_add_X_pow, Nat.choose_one_right] at hcr
  exact_mod_cast absurd hcr.symm (Nat.cast_ne_zero.2 (by omega))

/-- If the series of an exponent is finite in the chambers of all seeds, then in the chamber of
each seed it is, in the variables of the seed, the element it is in the positive chamber. -/
theorem finsum_eq_finsum [Algebra ℚ F] (hv : IsChamberVectors S x B v)
    (hB : IsScaledFullRank d B) {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ}
    (h : 𝔇.IsClusterDiagram d) (g : ι → ℤ)
    (hfin : ∀ T w, IsChamberVectors (T : ι → F) x B w → ∀ z, IsGenericOn 0 z →
      z ∈ chamberCone ex d w →
        (Function.support ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) z)).Finite)
    {P : ι → ℝ} (hP : IsGenericOn 0 P) (hPpos : ∀ i ∈ ex, 0 < P i) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQv : Q ∈ chamberCone ex d v) {a : (ex →₀ ℕ) → ι → ℤ}
    (ha : ∀ ν, ∑ i, a ν i • v i = g + B *ᵥ (Nat.cast ∘ ν)) :
    ∑ᶠ ν : ex →₀ ℕ, algebraMap ℚ F ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) Q ν) *
        ∏ i, S i ^ a ν i =
      ∑ᶠ ν : ex →₀ ℕ, algebraMap ℚ F ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) P ν) *
        ∏ i, x i ^ (g + B *ᵥ (Nat.cast ∘ ν)) i := by
  induction hv generalizing g Q a with
  | refl B =>
    refine finsum_congr fun ν => ?_
    rw [lineSum_eq_of_pos h hP hPpos hQ (mem_chamberCone_single.1 hQv), ← ha ν, sum_smul_single]
  | @step x B v k f hf hx y hy0 hy hv' hsign ih =>
    obtain ⟨𝔇', h'⟩ := (hB.matrixMutation k).exists_isClusterDiagram
    set g' := exchangePoint B k f g with hg'
    set c := mutationShift (scaledMatrix d B) d k f
    set s := mutationExponent d k f (dualBasisPoint d g)
    have hck : c k = 0 := mutationShift_self hB.skew d k f
    have hfin' : ∀ T w, IsChamberVectors (T : ι → F) (Function.update x k y)
        (matrixMutation (fun j : ex => (j : ι)) B k) w → ∀ z, IsGenericOn 0 z →
        z ∈ chamberCone ex d w →
          (Function.support ((𝔇'.rescale d).lineSum 1 (dualBasisPoint d g') z)).Finite := by
      intro T w hw z hz hzw
      obtain ⟨e, he, hesign⟩ := hw.exists_sign (hB.matrixMutation k) k
      have hw' := IsChamberVectors.step (v := w) k e he hx hy0 hy hw hesign
      have hy' := shearPoint_mem_chamberCone' hB.multipliers k e hzw
      set c' := mutationShift (scaledMatrix d B) d k e
      obtain ⟨-, hpos⟩ := hw.mem_chamberCone_and_pos hB he hesign (hz.shear_zero _ _) hy'
      refine ((hfin T _ hw' _ (hz.shear_zero _ c') hy').image
        (shearDegree k c' (mutationExponent d k e (dualBasisPoint d g)))).subset fun μ hμ => ?_
      rw [Function.mem_support, hg', exchangePoint_eq hB k hf he, dualBasisPoint_exchangePoint hB,
        ← shearPoint_shearPoint (k : ι) c' z, lineSum_mutationPoint_eq_shear h h' hB.multipliers he
          (hB.scaledMatrix_mutation k he) (isMultiplierExponent_dualBasisPoint d g)
          (hz.shear_zero _ _) hpos] at hμ
      split_ifs at hμ with hle
      · exact ⟨_, hμ, shearDegree_shearDegree (mutationShift_self hB.skew d k e) hle⟩
      · exact absurd rfl hμ
    obtain ⟨hQk, hfQ⟩ := hv'.mem_chamberCone_and_pos hB hf hsign hQ hQv
    set θ := (𝔇.rescale d).lineSum 1 (dualBasisPoint d g) Q
    set θ' := (𝔇'.rescale d).lineSum 1 (dualBasisPoint d g') (shearPoint (k : ι) c Q) with hθ'
    have hθ : ∀ μ, θ' μ = if μ k ≤ shearBound c μ + s then θ (shearDegree k c s μ) else 0 :=
      fun μ => by
        rw [hθ', hg', dualBasisPoint_exchangePoint hB, lineSum_mutationPoint_eq_shear h h'
          hB.multipliers hf (hB.scaledMatrix_mutation k hf)
          (isMultiplierExponent_dualBasisPoint d g) hQ hfQ]
    have hθ₀ : ∀ ν, θ ν ≠ 0 → ν k ≤ shearBound c ν + s := fun ν hν => by
      by_contra hlt
      refine hν ((lineSum_eq_shear h h' hf (hB.scaledMatrix_mutation k hf)
        (isMultiplierExponent_dualBasisPoint d g) hQ hfQ ν).trans (if_neg hlt))
    choose a' ha' using fun μ : ex →₀ ℕ => hv'.exists_sum_smul_eq
      (g' + matrixMutation (fun j : ex => (j : ι)) B k *ᵥ (Nat.cast ∘ μ))
    have hih := ih (hB.matrixMutation k) h' g' hfin' (hQ.shear_zero _ c) hQk ha'
    have hP' := hfin' _ _ (IsChamberVectors.refl _) P hP (mem_chamberCone_single.2 hPpos)
    rw [hg', exchangePoint_eq hB k hf (Or.inr rfl)] at hP'
    rw [(finsum_exchange hB k h h' g hP hPpos hP' hx hy0 hy).2,
      ← exchangePoint_eq hB k hf (Or.inr rfl) g, ← hg', ← hih]
    have hfinθ' : (Function.support θ').Finite := hfin' _ _ hv' _ (hQ.shear_zero _ c) hQk
    have hbij : ∀ μ, θ' μ ≠ 0 →
        μ k ≤ shearBound c μ + s ∧ θ (shearDegree k c s μ) = θ' μ := fun μ hμ => by
      rw [hθ] at hμ ⊢
      split_ifs at hμ ⊢ with hle
      · exact ⟨hle, rfl⟩
      · exact absurd rfl hμ
    rw [finsum_eq_sum_of_support_subset _ (s := hfinθ'.toFinset.image (shearDegree k c s))
        fun ν hν => ?_, Finset.sum_image,
      finsum_eq_sum_of_support_subset _ (s := hfinθ'.toFinset) fun μ hμ =>
        hfinθ'.mem_toFinset.2 fun h0 => hμ (by simp [← hθ', h0])]
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      obtain ⟨hle, he⟩ := hbij μ (hfinθ'.mem_toFinset.1 hμ)
      rw [he]
      congr 1
      refine congrArg (fun w : ι → ℤ => ∏ i, S i ^ w i) ?_
      refine eq_of_sum_smul_eq hv'.exists_sum_smul_eq ?_
      have hshear := shearPoint_add_mulVec hB k hf g (ν := shearDegree k c s μ)
        (shearDegree_le hck s μ)
      rw [shearDegree_shearDegree hck hle, ← ha, shearPoint_sum, ← hg', ← ha' μ] at hshear
      simpa only [shearPoint_shearPoint] using hshear
    · intro μ hμ μ' hμ' he
      rw [← shearDegree_shearDegree hck (hbij μ (hfinθ'.mem_toFinset.1 hμ)).1, he,
        shearDegree_shearDegree hck (hbij μ' (hfinθ'.mem_toFinset.1 hμ')).1]
    · have hν0 : θ ν ≠ 0 := fun h0 => hν (by simp [h0])
      have hle := hθ₀ ν hν0
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hfinθ'.mem_toFinset.2 ?_,
        shearDegree_shearDegree hck hle⟩)
      rw [Function.mem_support, hθ, if_pos (shearDegree_le hck s ν),
        shearDegree_shearDegree hck hle]
      exact hν0

end IsChamberVectors

end Cluster
