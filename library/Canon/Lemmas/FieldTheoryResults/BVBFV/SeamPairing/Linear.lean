/-
The Gaussian integral over fields on a seam is linear in both functionals.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Term

/-!
# Linearity of the integral along a seam

The integral over the fields on a seam only depends on how the two functionals depend on these
fields.  It is linear in both dependences, order by order in the vertices.

## Main definitions

* `BVBFV.IsFieldIntegral`: the integral for two functions of fields on the seam.

## Main results

* `BVBFV.isSeamIntegral_iff`: the integral of two functionals is that of two functions of fields.
* `BVBFV.IsFieldIntegral.sum_left`, `BVBFV.IsFieldIntegral.sum_right`: **it is linear.**
* `BVBFV.IsFieldIntegral.coeff_eq_left`, `BVBFV.IsFieldIntegral.coeff_eq_right`: at each order
  finitely many fields on the seam matter.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The coefficients of a multiple by a Laurent polynomial in `ħ`. -/
theorem coeff_coeff_C_mul (x : LaurentPolynomial ℂ) (F : StateRing) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (PowerSeries.C x * F)).coeff e =
      ∑ ε ∈ x.coeff.support, x.coeff ε * (PowerSeries.coeff K F).coeff (e - ε) := by
  rw [PowerSeries.coeff_C_mul, AddMonoidAlgebra.coeff_mul_apply_left]
  exact Finset.sum_congr rfl fun ε _ => congrArg (fun d => _ * (PowerSeries.coeff K F).coeff d)
    (neg_add_eq_sub ε e)

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {k : ℕ}
  {ι ρ ρ₁ ρ₂ : Type} {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- Fields on one side of the boundary as variables. -/
def sideVariables {P : PolarisedManifold n} (deg : ρ → ℕ) (inA : Bool) (i : Fin k → ι)
    {p : Fin k → Fin (n + 1)}
    (β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (p r)) :
    List (compositeSpace n P.N ι ρ P.aPart deg).Point :=
  List.ofFn fun r => ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, p r), β r⟩

/-- The functions, with series as values, of any number of fields on one side of the boundary of
`P`, each with one letter. -/
abbrev FieldSeries (P : PolarisedManifold n) (ι : Type) (inA : Bool) : Type :=
  ∀ (k : ℕ) (_ : Fin k → ι) (p : Fin k → Fin (n + 1)),
    (∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (p r)) → StateRing

/-- The values of `f` on fields followed by the variables `a`. -/
def fieldSeries {P : PolarisedManifold n} (inA : Bool)
    (f : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing)
    (a : List (compositeSpace n P.N ι ρ P.aPart deg).Point) : FieldSeries P ι inA :=
  fun _ i _ β => f (sideVariables deg inA i β ++ a)

/-- The coefficient of `λ ^ K ħ ^ e` of a function of fields. -/
def fieldCoeff {P : PolarisedManifold n} {inA : Bool} (v : FieldSeries P ι inA) (i : Fin k → ι)
    (K : ℕ) (e : ℤ) (p : Fin k → Fin (n + 1)) : FieldFunction P inA p :=
  fun β => (PowerSeries.coeff K (v k i p β)).coeff e

/-- The kernels of a functional are those of its coefficients. -/
theorem isSeamKernel_iff {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    {f : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    {a : List (compositeSpace n P.N ι ρ P.aPart deg).Point}
    {κ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamForm G k} :
    IsSeamKernel G j inA f a κ ↔
      ∀ k i p K e, IsFieldKernel G j inA (fieldCoeff (fieldSeries inA f a) i K e p)
        (κ k i p K e) := by
  refine forall₅_congr fun k i p K e => and_congr ⟨fun h => isBlockHomogeneous_parts h,
    fun h y c w => ?_⟩ Iff.rfl
  refine Complex.ext (((h y c w).1).trans ?_) (((h y c w).2).trans ?_)
  · rw [Complex.real_smul, Complex.re_ofReal_mul]
    rfl
  · rw [Complex.real_smul, Complex.im_ofReal_mul]
    rfl

/-- A kernel of a function is one of every function that agrees with it on the seam. -/
theorem IsFieldKernel.congr {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    {p : Fin k → Fin (n + 1)} {v v' : FieldFunction P inA p} {κ : SeamForm G k}
    (h : IsFieldKernel G j inA v κ) (hv : AgreeOnSeam j v v') : IsFieldKernel G j inA v' κ :=
  ⟨h.1, fun β hβ => ⟨(h.2 β hβ).1, (hv β hβ).symm.trans (h.2 β hβ).2⟩⟩

/-- Products with a zero form vanish. -/
theorem kernelIntegrand_of_eq_zero {κ : SeamForm G k} (hκ : κ.2 = 0)
    (fs : (Fin k → G.S) → List (HomForm (PowerVector n k))) :
    kernelIntegrand G fs κ.parts = fun _ _ _ => 0 := by
  obtain ⟨r, δ⟩ := κ
  obtain rfl : δ = 0 := hκ
  have h : ∀ L : ℂ →L[ℝ] ℝ, L.compContinuousAlternatingMap
      (0 : PowerVector n k [⋀^Fin r]→L[ℝ] ℂ) = 0 := fun L =>
    ContinuousAlternatingMap.ext fun _ => map_zero L
  funext x y w
  show (wedgeValue (fs y ++ [⟨r, Complex.reCLM.compContinuousAlternatingMap 0⟩]) _ : ℂ) +
    Complex.I * (wedgeValue (fs y ++ [⟨r, Complex.imCLM.compContinuousAlternatingMap 0⟩]) _ : ℂ) = 0
  rw [h, h, wedgeValue_eq_zero_of_mem (q := r) (by simp)]
  simp

/-- Zero is a kernel of a function that vanishes on the seam. -/
theorem isFieldKernel_zero {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    {p : Fin k → Fin (n + 1)} {v : FieldFunction P inA p} (hv : AgreeOnSeam j v 0) :
    IsFieldKernel G j inA v ⟨0, 0⟩ := by
  refine ⟨fun y c w => ⟨(mul_zero _).symm, (mul_zero _).symm⟩, fun β hβ => ?_⟩
  rw [kernelIntegrand_of_eq_zero rfl, hv β hβ]
  exact ⟨Supplements.isConfigurationIntegrable_zero,
    Supplements.configurationIntegral_zero.symm⟩

variable {v₂ v₂' : ∀ q : Fin k → Fin (n + 1), FieldFunction M₂ false q}
  {v₁ v₁' : ∀ q : Fin k → Fin (n + 1), FieldFunction M₁ true q} {d : ℤ} {t : ℂ}

/-- The term only depends on the functions on the seam. -/
theorem IsSeamTerm.congr (h : IsSeamTerm G v₂ v₁ d t)
    (hv₂ : ∀ q, AgreeOnSeam G.seam₁ (v₂ q) (v₂' q))
    (hv₁ : ∀ q, AgreeOnSeam G.seam₂ (v₁ q) (v₁' q)) : IsSeamTerm G v₂' v₁' d t := by
  obtain ⟨κ₂, κ₁, h₂, h₁, h⟩ := h
  exact ⟨κ₂, κ₁, fun q => (h₂ q).congr (hv₂ q), fun q => (h₁ q).congr (hv₁ q), h⟩

/-- A function that vanishes on the seam gives no term. -/
theorem IsSeamTerm.eq_zero_left (h : IsSeamTerm G v₂ v₁ d t)
    (hv₂ : ∀ q, AgreeOnSeam G.seam₁ (v₂ q) 0) : t = 0 := by
  obtain ⟨κ₂, κ₁, h₂, h₁, h'⟩ := h
  have h0 := IsSeamTerm.sum_left (G := G) (v₁ := v₁) (d := d) (v := fun _ => v₂) (t := fun _ => t)
    (e := fun _ => d) (∅ : Finset Unit) (fun _ => 0) (by simp) (by simp) ⟨κ₁, h₁⟩
  rw [Finset.sum_empty] at h0
  exact IsSeamTerm.eq ⟨κ₂, κ₁, h₂, h₁, h'⟩ h0 (fun q β hβ => (hv₂ q β hβ).trans
    Finset.sum_empty.symm) (fun _ _ _ => rfl) (by simp)

/-- A function that vanishes on the seam gives no term. -/
theorem IsSeamTerm.eq_zero_right (h : IsSeamTerm G v₂ v₁ d t)
    (hv₁ : ∀ q, AgreeOnSeam G.seam₂ (v₁ q) 0) : t = 0 := by
  obtain ⟨κ₂, κ₁, h₂, h₁, h'⟩ := h
  have h0 := IsSeamTerm.sum_right (G := G) (v₂ := v₂) (d := d) (v := fun _ => v₁) (t := fun _ => t)
    (e := fun _ => d) (∅ : Finset Unit) (fun _ => 0) (by simp) (by simp) ⟨κ₂, h₂⟩
  rw [Finset.sum_empty] at h0
  exact IsSeamTerm.eq ⟨κ₂, κ₁, h₂, h₁, h'⟩ h0 (fun _ _ _ => rfl) (fun q β hβ =>
    (hv₁ q β hβ).trans Finset.sum_empty.symm) (by simp)

section Sums

variable [Fintype ι] {t : ∀ k, (Fin k → ι) → ℕ → ℤ → ℕ → ℤ → ℂ}

/-- The sum of some terms of order `K` in the vertices and `e` in `ħ`, with at most `m` fields. -/
def termSum (t : ∀ k, (Fin k → ι) → ℕ → ℤ → ℕ → ℤ → ℂ) (K : ℕ) (e : ℤ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), Complex.I ^ k / (k.factorial : ℂ) *
    ∑ i, ∑ K₂ ∈ Finset.range (K + 1), ∑ e₂ ∈ Finset.Icc (-m : ℤ) m,
      t k i K₂ e₂ (K - K₂) (e - e₂ - k)

/-- Larger bounds, for shifted powers of `ħ`, give the same sum. -/
theorem termSum_sub {K m m' : ℕ} {ε : ℤ}
    (ht : ∀ k i, ∀ K₂ ≤ K, ∀ e₂ : ℤ, m < k ∨ m < |e₂| → ∀ K₁ e₁, t k i K₂ e₂ K₁ e₁ = 0)
    (h : m + |ε| ≤ m') (e : ℤ) :
    termSum t K (e - ε) m =
      termSum (fun k i K₂ e₂ K₁ e₁ => t k i K₂ (e₂ - ε) K₁ e₁) K e m' := by
  have hm : m ≤ m' := by have := abs_nonneg ε; omega
  have h1 := neg_abs_le ε
  have h2 := le_abs_self ε
  have hin : ∀ k (i : Fin k → ι), ∀ K₂ ∈ Finset.range (K + 1),
      ∑ e₂ ∈ Finset.Icc (-m : ℤ) m, t k i K₂ e₂ (K - K₂) (e - ε - e₂ - k) =
        ∑ e₂ ∈ Finset.Icc (-m' : ℤ) m', t k i K₂ (e₂ - ε) (K - K₂) (e - e₂ - k) := by
    intro k i K₂ hK
    have hs : ∑ e₂ ∈ Finset.Icc (-m' : ℤ) m', t k i K₂ (e₂ - ε) (K - K₂) (e - e₂ - k) =
        ∑ e₂ ∈ Finset.Icc (-m' - ε) (m' - ε), t k i K₂ e₂ (K - K₂) (e - ε - e₂ - k) := by
      refine Finset.sum_nbij' (· - ε) (· + ε) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_Icc] at hx ⊢
        omega
      · intro x hx
        rw [Finset.mem_Icc] at hx ⊢
        omega
      · exact fun x _ => sub_add_cancel x ε
      · exact fun x _ => add_sub_cancel_right x ε
      · exact fun x _ => congrArg (t k i K₂ (x - ε) (K - K₂)) (by ring)
    rw [hs]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun e₂ _ he₂ =>
      ht k i K₂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK)) e₂ (Or.inr ?_) _ _
    rw [Finset.mem_Icc, ← abs_le] at he₂
    exact not_le.1 he₂
  refine (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl (hin k i))).trans ?_
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun K₂ hK => Finset.sum_eq_zero fun e₂ _ =>
      ht k i K₂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK)) _ (Or.inl ?_) _ _)
  simpa [Nat.lt_succ_iff] using hk

/-- Larger bounds give the same sum. -/
theorem termSum_eq_of_le {K m m' : ℕ}
    (ht : ∀ k i, ∀ K₂ ≤ K, ∀ e₂ : ℤ, m < k ∨ m < |e₂| → ∀ K₁ e₁, t k i K₂ e₂ K₁ e₁ = 0)
    (h : m ≤ m') (e : ℤ) : termSum t K e m = termSum t K e m' := by
  simpa using termSum_sub (ε := 0) ht (by simpa using h) e

/-- The sum is linear in the terms. -/
theorem termSum_sum {J : Type*} (S : Finset J) (z : J → ℂ)
    (t : J → ∀ k, (Fin k → ι) → ℕ → ℤ → ℕ → ℤ → ℂ) (K : ℕ) (e : ℤ) (m : ℕ) :
    termSum (fun k i K₂ e₂ K₁ e₁ => ∑ s ∈ S, z s * t s k i K₂ e₂ K₁ e₁) K e m =
      ∑ s ∈ S, z s * termSum (t s) K e m := by
  simp only [termSum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans Finset.sum_comm
  refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_comm
  refine (Finset.sum_congr rfl fun K₂ _ => ?_).trans Finset.sum_comm
  refine (Finset.sum_congr rfl fun e₂ _ => ?_).trans Finset.sum_comm
  exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

end Sums

section Integral

variable [Fintype ι] {u₂ v₂ : FieldSeries M₂ ι false} {u₁ v₁ : FieldSeries M₁ ι true} {d e : ℤ}
  {w w' : StateRing}

variable (G v₂ v₁ d) in
/-- The numbers `t` are the terms of the integral of two functions of fields, for each order in the
vertices and in `ħ` of both. -/
def IsTermFamily (t : ∀ k, (Fin k → ι) → ℕ → ℤ → ℕ → ℤ → ℂ) : Prop :=
  ∀ k i K₂ e₂ K₁ e₁, IsSeamTerm G (fieldCoeff v₂ i K₂ e₂) (fieldCoeff v₁ i K₁ e₁) d
    (t k i K₂ e₂ K₁ e₁)

variable (G v₂) in
/-- Up to the order `K` in the vertices `v₂` only depends on at most `m` fields on the seam, with
powers of `ħ` between `-m` and `m`. -/
def IsSeamBound (K m : ℕ) : Prop :=
  ∀ k (i : Fin k → ι) q, ∀ K' ≤ K, ∀ e : ℤ, m < k ∨ m < |e| →
    AgreeOnSeam G.seam₁ (fieldCoeff v₂ i K' e q) 0

omit [Fintype ι] in
/-- The terms beyond a bound vanish. -/
theorem IsTermFamily.eq_zero {t : ∀ k, (Fin k → ι) → ℕ → ℤ → ℕ → ℤ → ℂ}
    (ht : IsTermFamily G v₂ v₁ d t) {K m : ℕ} (hm : IsSeamBound G v₂ K m) :
    ∀ k i, ∀ K₂ ≤ K, ∀ e₂ : ℤ, m < k ∨ m < |e₂| → ∀ K₁ e₁, t k i K₂ e₂ K₁ e₁ = 0 :=
  fun k i K₂ hK e₂ h K₁ e₁ => (ht k i K₂ e₂ K₁ e₁).eq_zero_left fun q => hm k i q K₂ hK e₂ h

variable (G v₂ v₁ d) in
/-- The series `w` is the **Gaussian integral** over the seam of the product of a function of fields
`𝔹` and one of fields `𝔸`, with variables of total degree `d` between them. -/
def IsFieldIntegral (w : StateRing) : Prop :=
  ∃ t, IsTermFamily G v₂ v₁ d t ∧ ∀ K, ∃ m, IsSeamBound G v₂ K m ∧
    ∀ e, (PowerSeries.coeff K w).coeff e = termSum t K e m

/-- **The integral of two functionals** only depends on their values on fields on the seam. -/
theorem isSeamIntegral_iff {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point} :
    IsSeamIntegral G Ψ₂ Ψ₁ a c w ↔ IsFieldIntegral G (fieldSeries false Ψ₂ a)
      (fieldSeries true Ψ₁ c) (GradedSpace.listDegree _ a) w := by
  classical
  constructor
  · rintro ⟨κ₂, κ₁, hκ₂, hκ₁, hF, hw⟩
    rw [isSeamKernel_iff] at hκ₂ hκ₁
    refine ⟨_, fun k i K₂ e₂ K₁ e₁ => ⟨fun q => κ₂ k i q K₂ e₂, fun q => κ₁ k i q K₁ e₁,
      fun q => hκ₂ k i q K₂ e₂, fun q => hκ₁ k i q K₁ e₁, hF k i K₂ e₂ K₁ e₁, rfl⟩, fun K => ?_⟩
    obtain ⟨m, hm, he⟩ := hw K
    refine ⟨m, fun k i q K' hK e h β hβ => ?_, he⟩
    rw [((hκ₂ k i q K' e).2 β hβ).2, kernelIntegrand_of_eq_zero (hm k i q K' hK e h)]
    exact Supplements.configurationIntegral_zero
  · rintro ⟨t, ht, hw⟩
    have h₂ : ∀ k (i : Fin k → ι) q K e, ∃ κ, IsFieldKernel G G.seam₁ false
        (fieldCoeff (fieldSeries false Ψ₂ a) i K e q) κ ∧
          (AgreeOnSeam G.seam₁ (fieldCoeff (fieldSeries false Ψ₂ a) i K e q) 0 → κ.2 = 0) := by
      intro k i q K e
      by_cases h : AgreeOnSeam G.seam₁ (fieldCoeff (fieldSeries false Ψ₂ a) i K e q) 0
      · exact ⟨⟨0, 0⟩, isFieldKernel_zero h, fun _ => rfl⟩
      · obtain ⟨κ₂, -, h₂, -⟩ := ht k i K e 0 0
        exact ⟨κ₂ q, h₂ q, fun h' => absurd h' h⟩
    have h₁ : ∀ k (i : Fin k → ι) q K e, ∃ κ, IsFieldKernel G G.seam₂ true
        (fieldCoeff (fieldSeries true Ψ₁ c) i K e q) κ := by
      intro k i q K e
      obtain ⟨-, κ₁, -, h₁, -⟩ := ht k i 0 0 K e
      exact ⟨κ₁ q, h₁ q⟩
    choose κ₂ hκ₂ h0 using h₂
    choose κ₁ hκ₁ using h₁
    have hint := fun k i K₂ e₂ K₁ e₁ => (ht k i K₂ e₂ K₁ e₁).eq_integral
      (fun q => hκ₂ k i q K₂ e₂) (fun q => hκ₁ k i q K₁ e₁) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (d' := GradedSpace.listDegree _ a) (by simp)
    refine ⟨κ₂, κ₁, isSeamKernel_iff.2 hκ₂, isSeamKernel_iff.2 hκ₁,
      fun k i K₂ e₂ K₁ e₁ => (hint k i K₂ e₂ K₁ e₁).1, fun K => ?_⟩
    obtain ⟨m, hm, he⟩ := hw K
    refine ⟨m, fun k i q K' hK e h => h0 k i q K' e (hm k i q K' hK e h), fun e => ?_⟩
    rw [he, termSum]
    simp only [fun k i K₂ e₂ K₁ e₁ => (hint k i K₂ e₂ K₁ e₁).2]

variable (G v₂) in
/-- The function has kernels for the fields on the seam. -/
def HasKernelsLeft : Prop :=
  ∀ k (i : Fin k → ι) K e q, ∃ κ, IsFieldKernel G G.seam₁ false (fieldCoeff v₂ i K e q) κ

variable (G v₁) in
/-- The function has kernels for the fields on the seam. -/
def HasKernelsRight : Prop :=
  ∀ k (i : Fin k → ι) K e q, ∃ κ, IsFieldKernel G G.seam₂ true (fieldCoeff v₁ i K e q) κ

theorem IsFieldIntegral.hasKernelsLeft (h : IsFieldIntegral G v₂ v₁ d w) :
    HasKernelsLeft G v₂ := fun k i K e q => by
  obtain ⟨t, ht, -⟩ := h
  obtain ⟨κ₂, -, h₂, -⟩ := ht k i K e 0 0
  exact ⟨κ₂ q, h₂ q⟩

theorem IsFieldIntegral.hasKernelsRight (h : IsFieldIntegral G v₂ v₁ d w) :
    HasKernelsRight G v₁ := fun k i K e q => by
  obtain ⟨t, ht, -⟩ := h
  obtain ⟨-, κ₁, -, h₁, -⟩ := ht k i 0 0 K e
  exact ⟨κ₁ q, h₁ q⟩

/-- At each order only finitely many fields on the seam matter. -/
theorem IsFieldIntegral.exists_isSeamBound (h : IsFieldIntegral G v₂ v₁ d w) (K : ℕ) :
    ∃ m, IsSeamBound G v₂ K m := by
  obtain ⟨t, -, hw⟩ := h
  exact (hw K).imp fun m hm => hm.1

/-- The coefficients of a combination of series. -/
theorem coeff_coeff_sum_C_mul {J : Type*} (S : Finset J) (x : J → LaurentPolynomial ℂ)
    (F : J → StateRing) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (∑ j ∈ S, PowerSeries.C (x j) * F j)).coeff e =
      ∑ s ∈ S.sigma fun j => (x j).coeff.support,
        (x s.1).coeff s.2 * (PowerSeries.coeff K (F s.1)).coeff (e - s.2) := by
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => coeff_coeff_C_mul _ _ _ _

/-- **The integral is linear in the function of the fields `𝔹`.** -/
theorem IsFieldIntegral.sum_left {J : Type*} (S : Finset J) (x : J → LaurentPolynomial ℂ)
    {v : J → FieldSeries M₂ ι false} {d' : J → ℤ} {w : J → StateRing}
    (h : ∀ j ∈ S, IsFieldIntegral G (v j) v₁ (d' j) (w j)) (hd : ∀ j ∈ S, Even (d' j - d))
    (h₁ : HasKernelsRight G v₁)
    (hf : ∀ k i p β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) →
      v₂ k i p β = ∑ j ∈ S, PowerSeries.C (x j) * v j k i p β) :
    IsFieldIntegral G v₂ v₁ d (∑ j ∈ S, PowerSeries.C (x j) * w j) := by
  classical
  choose! t ht hw using h
  choose κ₁ hκ₁ using h₁
  let T : Finset (Σ _ : J, ℤ) := S.sigma fun j => (x j).coeff.support
  have hT : ∀ s ∈ T, s.1 ∈ S := fun s hs => (Finset.mem_sigma.1 hs).1
  have hfield : ∀ k (i : Fin k → ι) K e q, AgreeOnSeam G.seam₁ (fieldCoeff v₂ i K e q)
      fun β => ∑ s ∈ T, (x s.1).coeff s.2 *
        fieldCoeff (v s.1) i K (e - s.2) q β := fun k i K e q β hβ => by
    rw [fieldCoeff, hf k i q β hβ, coeff_coeff_sum_C_mul]
    rfl
  refine ⟨fun k i K₂ e₂ K₁ e₁ => ∑ s ∈ T, (x s.1).coeff s.2 * t s.1 k i K₂ (e₂ - s.2) K₁ e₁,
    fun k i K₂ e₂ K₁ e₁ => ?_, fun K => ?_⟩
  · exact (IsSeamTerm.sum_left T (fun s => (x s.1).coeff s.2)
      (fun s hs => ht s.1 (hT s hs) k i K₂ (e₂ - s.2) K₁ e₁) (fun s hs => hd s.1 (hT s hs))
      ⟨κ₁ k i K₁ e₁, hκ₁ k i K₁ e₁⟩).congr
        (fun q β hβ => (hfield k i K₂ e₂ q β hβ).symm) fun _ _ _ => rfl
  · have hw' : ∀ j, ∃ m, j ∈ S → IsSeamBound G (v j) K m ∧
        ∀ e, (PowerSeries.coeff K (w j)).coeff e = termSum (t j) K e m := fun j => by
      by_cases hj : j ∈ S
      · exact (hw j hj K).imp fun m hm _ => hm
      · exact ⟨0, fun h => absurd h hj⟩
    choose m hm using hw'
    have hle : ∀ s ∈ T, m s.1 + |s.2| ≤ ((∑ s ∈ T, (m s.1 + s.2.natAbs) : ℕ) : ℤ) :=
      fun s hs => by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast Finset.single_le_sum (f := fun s : Σ _ : J, ℤ => m s.1 + s.2.natAbs)
          (fun _ _ => Nat.zero_le _) hs
    refine ⟨∑ s ∈ T, (m s.1 + s.2.natAbs), fun k i q K' hK e h β hβ => ?_, fun e => ?_⟩
    · rw [hfield k i K' e q β hβ]
      refine Finset.sum_eq_zero fun s hs => mul_eq_zero_of_right _
        ((hm s.1 (hT s hs)).1 k i q K' hK (e - s.2) ?_ β hβ)
      have h1 := hle s hs
      have h2 := abs_nonneg s.2
      have h3 := abs_sub_abs_le_abs_sub e s.2
      omega
    · rw [coeff_coeff_sum_C_mul, termSum_sum]
      refine Finset.sum_congr rfl fun s hs => congrArg (_ * ·) ?_
      rw [(hm s.1 (hT s hs)).2, termSum_sub ((ht s.1 (hT s hs)).eq_zero (hm s.1 (hT s hs)).1)
        (hle s hs)]

/-- **The integral is linear in the function of the fields `𝔸`.** -/
theorem IsFieldIntegral.sum_right {J : Type*} (S : Finset J) (x : J → LaurentPolynomial ℂ)
    {v : J → FieldSeries M₁ ι true} {w : J → StateRing}
    (h : ∀ j ∈ S, IsFieldIntegral G v₂ (v j) d (w j)) (h₂ : HasKernelsLeft G v₂)
    (hb : ∀ K, ∃ m, IsSeamBound G v₂ K m)
    (hf : ∀ k i p β, (∀ r, ∀ z ∉ range G.seam₂, (β r).1 z = 0) →
      v₁ k i p β = ∑ j ∈ S, PowerSeries.C (x j) * v j k i p β) :
    IsFieldIntegral G v₂ v₁ d (∑ j ∈ S, PowerSeries.C (x j) * w j) := by
  classical
  choose! t ht hw using h
  choose κ₂ hκ₂ using h₂
  let T : Finset (Σ _ : J, ℤ) := S.sigma fun j => (x j).coeff.support
  have hT : ∀ s ∈ T, s.1 ∈ S := fun s hs => (Finset.mem_sigma.1 hs).1
  refine ⟨fun k i K₂ e₂ K₁ e₁ => ∑ s ∈ T, (x s.1).coeff s.2 * t s.1 k i K₂ e₂ K₁ (e₁ - s.2),
    fun k i K₂ e₂ K₁ e₁ => ?_, fun K => ?_⟩
  · refine (IsSeamTerm.sum_right T (fun s => (x s.1).coeff s.2)
      (fun s hs => ht s.1 (hT s hs) k i K₂ e₂ K₁ (e₁ - s.2)) (fun s hs => by simp)
      ⟨κ₂ k i K₂ e₂, hκ₂ k i K₂ e₂⟩).congr (fun _ _ _ => rfl) fun q β hβ => ?_
    rw [fieldCoeff, hf k i q β hβ, coeff_coeff_sum_C_mul]
    rfl
  · obtain ⟨m, hm⟩ := hb K
    refine ⟨m, hm, fun e => ?_⟩
    rw [coeff_coeff_sum_C_mul, termSum_sum]
    refine Finset.sum_congr rfl fun s hs => congrArg (_ * ·) ?_
    obtain ⟨m', hm', he⟩ := hw s.1 (hT s hs) K
    rw [he, termSum_eq_of_le ((ht s.1 (hT s hs)).eq_zero hm') (le_max_right m m'),
      ← termSum_eq_of_le ((ht s.1 (hT s hs)).eq_zero hm) (le_max_left m m')]
    simp only [termSum]
    refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun K₂ _ => Finset.sum_congr rfl fun e₂ _ =>
        congrArg (t s.1 k i K₂ e₂ (K - K₂)) (by ring))

/-- Integrals with the same terms up to an order agree at this order. -/
theorem IsFieldIntegral.coeff_eq_of_terms {K : ℕ} (h : IsFieldIntegral G v₂ v₁ d w)
    (h' : IsFieldIntegral G u₂ u₁ e w')
    (ht : ∀ t t', IsTermFamily G v₂ v₁ d t → IsTermFamily G u₂ u₁ e t' →
      ∀ k i, ∀ K₂ ≤ K, ∀ e₂, ∀ K₁ ≤ K, ∀ e₁, t k i K₂ e₂ K₁ e₁ = t' k i K₂ e₂ K₁ e₁) :
    PowerSeries.coeff K w = PowerSeries.coeff K w' := by
  obtain ⟨t, h1, hw⟩ := h
  obtain ⟨t', h1', hw'⟩ := h'
  obtain ⟨m, hm, he⟩ := hw K
  obtain ⟨m', hm', he'⟩ := hw' K
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [he, he', termSum_eq_of_le (h1.eq_zero hm) (le_max_left m m'),
    termSum_eq_of_le (h1'.eq_zero hm') (le_max_right m m')]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun K₂ hK => Finset.sum_congr rfl fun e₂ _ => ht t t' h1 h1' k i K₂
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK)) e₂ _ (Nat.sub_le _ _) _)

/-- **At each order finitely many fields matter**: functions of the fields `𝔹` that agree on at most
`m` of them have the same integral if the other function vanishes on more. -/
theorem IsFieldIntegral.coeff_eq_left {K m : ℕ} (h : IsFieldIntegral G v₂ v₁ d w)
    (h' : IsFieldIntegral G u₂ v₁ e w') (hd : Even (d - e))
    (h₁ : ∀ k, m < k → ∀ i p β, (∀ r, ∀ z ∉ range G.seam₂, (β r).1 z = 0) → ∀ K' ≤ K,
      PowerSeries.coeff K' (v₁ k i p β) = 0)
    (hf : ∀ k ≤ m, ∀ i p β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) → ∀ K' ≤ K,
      PowerSeries.coeff K' (v₂ k i p β) = PowerSeries.coeff K' (u₂ k i p β)) :
    PowerSeries.coeff K w = PowerSeries.coeff K w' := by
  refine h.coeff_eq_of_terms h' fun t t' ht ht' k i K₂ hK₂ e₂ K₁ hK₁ e₁ => ?_
  rcases lt_or_ge m k with hk | hk
  · have h0 : ∀ q, AgreeOnSeam G.seam₂ (fieldCoeff v₁ i K₁ e₁ q) 0 := fun q β hβ => by
      rw [fieldCoeff, h₁ k hk i q β hβ K₁ hK₁]
      rfl
    rw [(ht k i K₂ e₂ K₁ e₁).eq_zero_right h0, (ht' k i K₂ e₂ K₁ e₁).eq_zero_right h0]
  · refine (ht k i K₂ e₂ K₁ e₁).eq (ht' k i K₂ e₂ K₁ e₁) (fun q β hβ => ?_) (fun _ _ _ => rfl) hd
    rw [fieldCoeff, fieldCoeff, hf k hk i q β hβ K₂ hK₂]

/-- **At each order finitely many fields matter**: functions of the fields `𝔸` that agree on at most
`m` of them have the same integral if the other function vanishes on more. -/
theorem IsFieldIntegral.coeff_eq_right {K m : ℕ} (h : IsFieldIntegral G v₂ v₁ d w)
    (h' : IsFieldIntegral G v₂ u₁ e w') (hd : Even (d - e)) (hm : IsSeamBound G v₂ K m)
    (hf : ∀ k ≤ m, ∀ i p β, (∀ r, ∀ z ∉ range G.seam₂, (β r).1 z = 0) → ∀ K' ≤ K,
      PowerSeries.coeff K' (v₁ k i p β) = PowerSeries.coeff K' (u₁ k i p β)) :
    PowerSeries.coeff K w = PowerSeries.coeff K w' := by
  refine h.coeff_eq_of_terms h' fun t t' ht ht' k i K₂ hK₂ e₂ K₁ hK₁ e₁ => ?_
  rcases lt_or_ge m k with hk | hk
  · rw [ht.eq_zero hm k i K₂ hK₂ e₂ (Or.inl hk), ht'.eq_zero hm k i K₂ hK₂ e₂ (Or.inl hk)]
  · refine (ht k i K₂ e₂ K₁ e₁).eq (ht' k i K₂ e₂ K₁ e₁) (fun _ _ _ => rfl) (fun q β hβ => ?_) hd
    rw [fieldCoeff, fieldCoeff, hf k hk i q β hβ K₁ hK₁]

end Integral

end BVBFV
