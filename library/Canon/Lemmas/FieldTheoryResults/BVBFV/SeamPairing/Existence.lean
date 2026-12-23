/-
The pairing of two functionals along a seam exists.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Divisions
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.ExpansionKernels
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Linear

/-!
# Existence of the pairing along a seam

Let the dependence of two functionals on fields on the seam be given at each order by finite sums
of integrals of these fields with products of regular factors, and let the first vanish on many
fields on the seam.  Then the Gaussian integral over the fields on the seam exists for all other
variables, and with it the pairing of the two functionals.  They may depend on any residual fields.

## Main definitions

* `BVBFV.regularFunctions`: the sums of integrals of fields with regular factors.
* `BVBFV.HasFieldExpansion`: a function of fields is such a sum at each order.

## Main results

* `BVBFV.exists_isFieldIntegral`: the integral exists.
* `BVBFV.isBiformal_of_isSeamIntegral`: it is formal in the other variables.
* `BVBFV.exists_isSeriesSeamPairing`: **the pairing along the seam exists.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV (HasSeamExpansion)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {k : ℕ}
  {ι ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- A kernel for the one orientation of the seam gives one for the other. -/
theorem isFieldKernel_ofKernel {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    {p : Fin k → Fin (n + 1)} {v : FieldFunction P inA p} {κ : SeamKernel G k}
    (hκ : IsBlockHomogeneous G κ fun r => n - (p r : ℕ))
    (h : ∀ β, (∀ r, ∀ z ∉ range j, (β r).1 z = 0) →
      let F := kernelIntegrand G (fun y => List.ofFn fun r =>
        seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) j (β r).1) r y) κ
      IsConfigurationIntegrable M.orientation G.seamOrientation F ∧
        v β = configurationIntegral M.orientation G.seamOrientation F) :
    IsFieldKernel G j inA v (ofKernel κ) := by
  refine ⟨isBlockHomogeneous_parts (ofKernel_smul hκ), fun β hβ => ?_⟩
  obtain ⟨h1, h2⟩ := h β hβ
  have h4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [kernelIntegrand_ofKernel]
  refine ⟨isConfigurationIntegrable_neg.2 (h1.mul_left _), h2.trans ?_⟩
  rw [configurationIntegral_neg, configurationIntegral_mul_left, ← mul_assoc, h4, one_mul]

/-- The functions of `k` fields on `A`, one for each power of `ħ`, that are finite sums of integrals
of the fields with regular factors for the gauge data `gd`. -/
def regularFunctions {P : PolarisedManifold n} (gd : GaugeData n P.M P.N) (inA : Bool) (A : Set P.N)
    (k : ℕ) : Submodule ℂ (ℤ → ∀ p : Fin k → Fin (n + 1), FieldFunction P inA p) :=
  Submodule.span ℂ {c | ∃ K val, HasSeamExpansion P gd inA A K val ∧
    ∀ e p β (hβ : ∀ r, ∀ z ∉ A, (β r).1 z = 0),
      c e p β = val (fun r => (p r : ℕ)) (fun r => ⟨(β r).1, (β r).2.1, hβ r⟩) e}

/-- The function `v` of fields on `A` is at each order a finite sum of integrals of the fields with
regular factors for the gauge data `gd`. -/
def HasFieldExpansion {P : PolarisedManifold n} (gd : GaugeData n P.M P.N) (A : Set P.N)
    {inA : Bool} (v : FieldSeries P ι inA) : Prop :=
  ∀ (k : ℕ) (i : Fin k → ι) (K : ℕ), fieldCoeff v i K ∈ regularFunctions gd inA A k

section Regular

variable {P : PolarisedManifold n} {gd : GaugeData n P.M P.N} {inA : Bool} {A : Set P.N}
  {c c' : ℤ → ∀ p : Fin k → Fin (n + 1), FieldFunction P inA p}

/-- Only the values on fields on `A` matter. -/
theorem regularFunctions_congr (h : c ∈ regularFunctions gd inA A k)
    (hc : ∀ e p β, (∀ r, ∀ z ∉ A, (β r).1 z = 0) → c e p β = c' e p β) :
    c' ∈ regularFunctions gd inA A k := by
  rw [← add_sub_cancel c c']
  refine add_mem h (Submodule.subset_span ⟨0, fun _ _ _ => 0, ⟨0, 0, nofun, nofun, nofun, nofun,
    nofun, fun _ _ _ _ => by simp⟩, fun e p β hβ => ?_⟩)
  show c' e p β - c e p β = 0
  rw [hc e p β hβ, sub_self]

/-- Only finitely many powers of `ħ` occur. -/
theorem exists_finset_of_mem_regularFunctions (h : c ∈ regularFunctions gd inA A k) :
    ∃ S : Finset ℤ, ∀ e ∉ S, ∀ p β, (∀ r, ∀ z ∉ A, (β r).1 z = 0) → c e p β = 0 := by
  classical
  induction h using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨K, val, ⟨m, T, ex, D, L, z, -, hval⟩, hv⟩ := hc
    refine ⟨Finset.univ.image ex, fun e he p β hβ => ?_⟩
    rw [hv e p β hβ, hval _ (fun r => Nat.le_of_lt_succ (p r).2), Finset.sum_eq_zero]
    exact fun t ht => absurd
      (Finset.mem_image.2 ⟨t, Finset.mem_univ _, (Finset.mem_filter.1 ht).2.1⟩) he
  | zero => exact ⟨∅, fun _ _ _ _ _ => rfl⟩
  | add c c' _ _ h h' =>
    obtain ⟨S, hS⟩ := h
    obtain ⟨S', hS'⟩ := h'
    refine ⟨S ∪ S', fun e he p β hβ => ?_⟩
    rw [Finset.notMem_union] at he
    show c e p β + c' e p β = 0
    rw [hS e he.1 p β hβ, hS' e he.2 p β hβ, add_zero]
  | smul z c _ h =>
    obtain ⟨S, hS⟩ := h
    refine ⟨S, fun e he p β hβ => ?_⟩
    show z • c e p β = 0
    rw [hS e he p β hβ, smul_zero]

end Regular

variable {gd₂ : GaugeData n M₂.M M₂.N} {gd₁ : GaugeData n M₁.M M₁.N} {v₂ : FieldSeries M₂ ι false}
  {v₁ : FieldSeries M₁ ι true}

section Terms

open QuantisationTheory.BVBFV (IsSeamMap exists_expansionKernels isSeamMap_seam₁ isSeamMap_seam₂
  isConfigurationIntegrable_expansionKernels)

/-- Regular functions have kernels. -/
theorem exists_isFieldKernel {P : PolarisedManifold n} {gd : GaugeData n P.M P.N} {inA : Bool}
    {j : G.S → P.N} {ε : ℝ} (hj : IsSeamMap G.seamOrientation P.boundaryOrientation j ε)
    (hincl : gd.incl = P.incl) (heta : IsSmoothOnTwoPoints P gd.eta)
    {c : ℤ → ∀ p : Fin k → Fin (n + 1), FieldFunction P inA p}
    (h : c ∈ regularFunctions gd inA (range j) k) (e : ℤ) (p : Fin k → Fin (n + 1)) :
    ∃ κ, IsFieldKernel G j inA (c e p) κ := by
  induction h using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨K, val, hexp, hv⟩ := hc
    obtain ⟨-, -, -, -, -, -, κ, -, hκ, -⟩ := exists_expansionKernels hj hincl heta hexp
      (fun q r => (q r : ℕ)) (fun q r => n - (q r : ℕ))
      fun q r => Nat.add_sub_cancel' (Nat.le_of_lt_succ (q r).2)
    refine ⟨_, isFieldKernel_ofKernel (hκ p e).1 fun β hβ => ?_⟩
    rw [hv e p β hβ]
    exact (hκ p e).2 fun r => ⟨(β r).1, (β r).2.1, hβ r⟩
  | zero => exact ⟨_, isFieldKernel_zero fun _ _ => rfl⟩
  | add c c' _ _ h h' =>
    obtain ⟨κ, hκ⟩ := h
    obtain ⟨κ', hκ'⟩ := h'
    obtain ⟨κs, hs, -⟩ := exists_isFieldKernel_sum Finset.univ (fun _ : Bool => (1 : ℂ))
      (fun b => cond b (c e p) (c' e p)) (fun b => cond b κ κ') fun b _ => by cases b <;> assumption
    exact ⟨κs, hs.congr fun β _ => by simp⟩
  | smul z c _ h =>
    obtain ⟨κ, hκ⟩ := h
    obtain ⟨κs, hs, -⟩ := exists_isFieldKernel_sum {()} (fun _ => z) (fun _ => c e p) (fun _ => κ)
      fun _ _ => hκ
    exact ⟨κs, hs.congr fun β _ => by simp⟩

variable (hincl₂ : gd₂.incl = M₂.incl) (heta₂ : IsSmoothOnTwoPoints M₂ gd₂.eta)
  (hincl₁ : gd₁.incl = M₁.incl) (heta₁ : IsSmoothOnTwoPoints M₁ gd₁.eta)
include hincl₂ heta₂ hincl₁ heta₁

/-- The terms exist for two single integrals. -/
theorem exists_isSeamTerm_of_expansion {K₂ K₁ : ℕ}
    {val₂ : (u : Fin k → ℕ) → (∀ r, formsOn M₂ (range G.seam₁) (u r)) → ℤ → ℂ}
    {val₁ : (u : Fin k → ℕ) → (∀ r, formsOn M₁ (range G.seam₂) (u r)) → ℤ → ℂ}
    (h₂ : HasSeamExpansion M₂ gd₂ false (range G.seam₁) K₂ val₂)
    (h₁ : HasSeamExpansion M₁ gd₁ true (range G.seam₂) K₁ val₁) (e₂ e₁ d : ℤ)
    {v₂ : ∀ p : Fin k → Fin (n + 1), FieldFunction M₂ false p}
    {v₁ : ∀ p : Fin k → Fin (n + 1), FieldFunction M₁ true p}
    (hv₂ : ∀ p β (hβ : ∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0),
      v₂ p β = val₂ (fun r => (p r : ℕ)) (fun r => ⟨(β r).1, (β r).2.1, hβ r⟩) e₂)
    (hv₁ : ∀ p β (hβ : ∀ r, ∀ z ∉ range G.seam₂, (β r).1 z = 0),
      v₁ p β = val₁ (fun r => (p r : ℕ)) (fun r => ⟨(β r).1, (β r).2.1, hβ r⟩) e₁) :
    ∃ t, IsSeamTerm G v₂ v₁ d t := by
  have hle : ∀ (q : Fin k → Fin (n + 1)) r, (q r : ℕ) + (n - (q r : ℕ)) = n :=
    fun q r => Nat.add_sub_cancel' (Nat.le_of_lt_succ (q r).2)
  obtain ⟨m₂, T₂, ex₂, D₂, L₂, z₂, κ, hL₂, hκ, -, hp₂⟩ := exists_expansionKernels
    (isSeamMap_seam₁ G) hincl₂ heta₂ h₂ (fun q r => (q r : ℕ)) (fun q r => n - (q r : ℕ)) hle
  obtain ⟨m₁, T₁, ex₁, D₁, L₁, z₁, μ, hL₁, hμ, -, hp₁⟩ := exists_expansionKernels
    (isSeamMap_seam₂ G) hincl₁ heta₁ h₁ (fun q r => (q r : ℕ)) (fun q r => n - (q r : ℕ)) hle
  have hrev : ∀ q : Fin k → Fin (n + 1), (fun r => ((q r).rev : ℕ)) = fun r => n - (q r : ℕ) :=
    fun q => funext fun r => by rw [Fin.val_rev]; omega
  have hrev' : ∀ q : Fin k → Fin (n + 1), (fun r => n - ((q r).rev : ℕ)) = fun r => (q r : ℕ) :=
    fun q => funext fun r => by rw [Fin.val_rev]; have := hle q r; omega
  have hint := isConfigurationIntegrable_expansionKernels (G := G) d hincl₂ heta₂ hincl₁ heta₁ hL₂
    hL₁ (fun q μ x y w => (hp₂ q e₂ μ x y w).1) (μ := fun q => μ (fun r => (q r).rev) e₁)
    fun q κ x y w => by
      have h := (hp₁ (fun r => (q r).rev) e₁ κ x y w).2
      rwa [hrev, hrev'] at h
  have hc := contractionIntegrand_ofKernel (G := G) (fun q => κ q e₂)
    (fun q => μ (fun r => (q r).rev) e₁) d
  simp only [Fin.rev_rev] at hc
  refine ⟨_, fun q => ofKernel (κ q e₂), fun q => ofKernel (μ q e₁), fun q =>
    isFieldKernel_ofKernel (hκ q e₂).1 fun β hβ => ?_, fun q =>
    isFieldKernel_ofKernel (hμ q e₁).1 fun β hβ => ?_, ?_, rfl⟩
  · rw [hv₂ q β hβ]
    exact (hκ q e₂).2 fun r => ⟨(β r).1, (β r).2.1, hβ r⟩
  · rw [hv₁ q β hβ]
    exact (hμ q e₁).2 fun r => ⟨(β r).1, (β r).2.1, hβ r⟩
  · rw [hc]
    exact isConfigurationIntegrable_neg.2 (hint.mul_left _)

/-- **The terms of the integral exist.** -/
theorem exists_isSeamTerm {c₂ : ℤ → ∀ p : Fin k → Fin (n + 1), FieldFunction M₂ false p}
    {c₁ : ℤ → ∀ p : Fin k → Fin (n + 1), FieldFunction M₁ true p}
    (h₂ : c₂ ∈ regularFunctions gd₂ false (range G.seam₁) k)
    (h₁ : c₁ ∈ regularFunctions gd₁ true (range G.seam₂) k) (e₂ e₁ d : ℤ) :
    ∃ t, IsSeamTerm G (c₂ e₂) (c₁ e₁) d t := by
  have hk₂ : ∀ {c}, c ∈ regularFunctions gd₂ false (range G.seam₁) k →
      ∃ κ : (Fin k → Fin (n + 1)) → SeamForm G k,
        ∀ q, IsFieldKernel G G.seam₁ false (c e₂ q) (κ q) :=
    fun h => by
      choose κ hκ using exists_isFieldKernel (isSeamMap_seam₁ G) hincl₂ heta₂ h e₂
      exact ⟨κ, hκ⟩
  have hk₁ : ∀ {c}, c ∈ regularFunctions gd₁ true (range G.seam₂) k →
      ∃ κ : (Fin k → Fin (n + 1)) → SeamForm G k,
        ∀ q, IsFieldKernel G G.seam₂ true (c e₁ q) (κ q) :=
    fun h => by
      choose κ hκ using exists_isFieldKernel (isSeamMap_seam₂ G) hincl₁ heta₁ h e₁
      exact ⟨κ, hκ⟩
  have hsum₂ : ∀ {J : Type} (S : Finset J) (z : J → ℂ) (c : J → ℤ → ∀ p, FieldFunction M₂ false p)
      {c' : ℤ → ∀ p : Fin k → Fin (n + 1), FieldFunction M₁ true p},
      c' ∈ regularFunctions gd₁ true (range G.seam₂) k →
      (∀ a ∈ S, ∃ t, IsSeamTerm G (c a e₂) (c' e₁) d t) →
      ∃ t, IsSeamTerm G (fun q β => ∑ a ∈ S, z a * c a e₂ q β) (c' e₁) d t := by
    intro J S z c c' hc' h
    choose! t ht using h
    exact ⟨_, IsSeamTerm.sum_left S z ht (fun _ _ => by simp) (hk₁ hc')⟩
  have hsum₁ : ∀ {J : Type} (S : Finset J) (z : J → ℂ) (c : J → ℤ → ∀ p, FieldFunction M₁ true p)
      {c' : ℤ → ∀ p : Fin k → Fin (n + 1), FieldFunction M₂ false p},
      c' ∈ regularFunctions gd₂ false (range G.seam₁) k →
      (∀ a ∈ S, ∃ t, IsSeamTerm G (c' e₂) (c a e₁) d t) →
      ∃ t, IsSeamTerm G (c' e₂) (fun q β => ∑ a ∈ S, z a * c a e₁ q β) d t := by
    intro J S z c c' hc' h
    choose! t ht using h
    exact ⟨_, IsSeamTerm.sum_right S z ht (fun _ _ => by simp) (hk₂ hc')⟩
  refine Submodule.span_induction₂ (p := fun c₂ c₁ _ _ => ∃ t, IsSeamTerm G (c₂ e₂) (c₁ e₁) d t)
    ?_ (fun c hc => ?_) (fun c hc => ?_) (fun x y z hx hy hz h h' => ?_)
    (fun x y z hx hy hz h h' => ?_) (fun r x y hx hy h => ?_) (fun r x y hx hy h => ?_) h₂ h₁
  · rintro c₂ c₁ ⟨K₂, val₂, hexp₂, hv₂⟩ ⟨K₁, val₁, hexp₁, hv₁⟩
    exact exists_isSeamTerm_of_expansion hincl₂ heta₂ hincl₁ heta₁ hexp₂ hexp₁ e₂ e₁ d (hv₂ e₂)
      (hv₁ e₁)
  · exact (hsum₂ (∅ : Finset Unit) 0 (fun _ => 0) hc (by simp)).imp fun t h =>
      h.congr (fun q β _ => by simp) fun _ _ _ => rfl
  · exact (hsum₁ (∅ : Finset Unit) 0 (fun _ => 0) hc (by simp)).imp fun t h =>
      h.congr (fun _ _ _ => rfl) fun q β _ => by simp
  · exact (hsum₂ (Finset.univ : Finset Bool) (fun _ => 1) (fun b => cond b x y) hz
      fun b _ => by cases b <;> assumption).imp fun t h =>
        h.congr (fun q β _ => by simp) fun _ _ _ => rfl
  · exact (hsum₁ (Finset.univ : Finset Bool) (fun _ => 1) (fun b => cond b y z) hx
      fun b _ => by cases b <;> assumption).imp fun t h =>
        h.congr (fun _ _ _ => rfl) fun q β _ => by simp
  · exact (hsum₂ {()} (fun _ => r) (fun _ => x) hy fun _ _ => h).imp fun t h =>
      h.congr (fun q β _ => by simp) fun _ _ _ => rfl
  · exact (hsum₁ {()} (fun _ => r) (fun _ => y) hx fun _ _ => h).imp fun t h =>
      h.congr (fun _ _ _ => rfl) fun q β _ => by simp

end Terms

variable [Fintype ι]

/-- **The Gaussian integral over the seam exists** for functions of fields with expansions, the
first vanishing on many fields. -/
theorem exists_isFieldIntegral (hincl₂ : gd₂.incl = M₂.incl)
    (heta₂ : IsSmoothOnTwoPoints M₂ gd₂.eta) (hincl₁ : gd₁.incl = M₁.incl)
    (heta₁ : IsSmoothOnTwoPoints M₁ gd₁.eta) (h₂ : HasFieldExpansion gd₂ (range G.seam₁) v₂)
    (h₁ : HasFieldExpansion gd₁ (range G.seam₂) v₁)
    (hb : ∀ K, ∃ m, ∀ k, m < k → ∀ i p β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) → ∀ K' ≤ K,
      PowerSeries.coeff K' (v₂ k i p β) = 0) (d : ℤ) : ∃ w, IsFieldIntegral G v₂ v₁ d w := by
  classical
  choose t ht using fun (k : ℕ) (i : Fin k → ι) K₂ e₂ K₁ e₁ =>
    exists_isSeamTerm (G := G) hincl₂ heta₂ hincl₁ heta₁ (h₂ k i K₂) (h₁ k i K₁) e₂ e₁ d
  choose m₀ hm₀ using hb
  choose S₂ hS₂ using fun (k : ℕ) (i : Fin k → ι) K =>
    exists_finset_of_mem_regularFunctions (h₂ k i K)
  choose S₁ hS₁ using fun (k : ℕ) (i : Fin k → ι) K =>
    exists_finset_of_mem_regularFunctions (h₁ k i K)
  let m : ℕ → ℕ := fun K => max (m₀ K) ((Finset.range (m₀ K + 1)).sup fun k =>
    Finset.univ.sup fun i : Fin k → ι =>
      (Finset.range (K + 1)).sup fun K' => (S₂ k i K').sup Int.natAbs)
  have hm : ∀ K, IsSeamBound G v₂ K (m K) := fun K k i q K' hK' e he β hβ => by
    by_cases hk : m₀ K < k
    · rw [fieldCoeff, hm₀ K k hk i q β hβ K' hK']
      rfl
    · refine hS₂ k i K' e (fun hes => ?_) q β hβ
      have h1 : e.natAbs ≤ m K := le_trans (le_trans (le_trans (le_trans
        (Finset.le_sup (f := Int.natAbs) hes)
        (Finset.le_sup (f := fun K' => (S₂ k i K').sup Int.natAbs)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hK'))))
        (Finset.le_sup (f := fun i : Fin k → ι => (Finset.range (K + 1)).sup fun K' =>
          (S₂ k i K').sup Int.natAbs) (Finset.mem_univ i)))
        (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin k → ι =>
          (Finset.range (K + 1)).sup fun K' => (S₂ k i K').sup Int.natAbs)
          (Finset.mem_range.2 (by omega)))) (le_max_right _ _)
      have h2 : m₀ K ≤ m K := le_max_left _ _
      rw [Int.abs_eq_natAbs] at he
      omega
  let E : ℕ → Finset ℤ := fun K => (Finset.range (m K + 1)).biUnion fun k =>
    Finset.univ.biUnion fun i : Fin k → ι => (Finset.range (K + 1)).biUnion fun K₂ =>
      (Finset.Icc (-m K : ℤ) (m K) ×ˢ S₁ k i (K - K₂)).image fun p => p.1 + p.2 + k
  refine ⟨PowerSeries.mk fun K => ∑ e ∈ E K, hbarMonomial (termSum t K e (m K)) e, t, ht,
    fun K => ⟨m K, hm K, fun e => ?_⟩⟩
  have hzero : e ∉ E K → termSum t K e (m K) = 0 := fun he => by
    refine Finset.sum_eq_zero fun k hk => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun K₂ hK₂ => Finset.sum_eq_zero fun e₂ he₂ => ?_)
    refine (ht k i K₂ e₂ (K - K₂) (e - e₂ - k)).eq_zero_right fun q β hβ =>
      hS₁ k i (K - K₂) _ (fun h => he ?_) q β hβ
    simp only [E, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
    exact ⟨k, hk, i, Finset.mem_univ _, K₂, hK₂, (e₂, e - e₂ - k), ⟨he₂, h⟩, by ring⟩
  rw [PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_hbarMonomial, Finset.sum_ite_eq]
  split_ifs with he
  exacts [rfl, (hzero he).symm]

variable {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
  {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}

/-- A real multiple of a series. -/
theorem smul_eq_C_mul (r : ℝ) (x : StateRing) :
    r • x = PowerSeries.C (LaurentPolynomial.C (r : ℂ)) * x := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
  rfl

/-- **The integrals of two formal functionals along the seam are formal** in the other variables of
both pieces. -/
theorem isBiformal_of_isSeamIntegral
    {w : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point →
      List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    (hΨ₂ : Ψ₂ ∈ formalFunctions (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂) StateRing)
    (hΨ₁ : Ψ₁ ∈ formalFunctions (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁) StateRing)
    (hw : ∀ a c, IsSeamIntegral G Ψ₂ Ψ₁ a c (w a c)) : IsBiformal w := by
  have hw' := fun a c => isSeamIntegral_iff.1 (hw a c)
  refine ⟨fun c => mem_formalFunctionals_of_combination hΨ₂ fun {l l₁ l₂} r₁ r₂ hd₁ hd₂ hf => ?_,
    fun a => mem_formalFunctionals_of_combination hΨ₁ fun {l l₁ l₂} r₁ r₂ _ _ hf => ?_⟩
  · have h := IsFieldIntegral.sum_left (G := G) (v₂ := fieldSeries false Ψ₂ l)
      (v₁ := fieldSeries true Ψ₁ c) (d := GradedSpace.listDegree _ l) Finset.univ
      (fun b : Bool => LaurentPolynomial.C ((cond b r₁ r₂ : ℝ) : ℂ))
      (v := fun b => fieldSeries false Ψ₂ (cond b l₁ l₂))
      (d' := fun b => GradedSpace.listDegree _ (cond b l₁ l₂)) (w := fun b => w (cond b l₁ l₂) c)
      (fun b _ => hw' _ c) (fun b _ => by cases b <;> simp [hd₁, hd₂]) (hw' l c).hasKernelsRight
      fun k i p β _ => by
        simp only [Fintype.sum_bool, ← smul_eq_C_mul]
        exact hf _
    simp only [Fintype.sum_bool, ← smul_eq_C_mul] at h
    exact (hw l c).eq (isSeamIntegral_iff.2 h)
  · have h := IsFieldIntegral.sum_right (G := G) (v₂ := fieldSeries false Ψ₂ a)
      (v₁ := fieldSeries true Ψ₁ l) (d := GradedSpace.listDegree _ a) Finset.univ
      (fun b : Bool => LaurentPolynomial.C ((cond b r₁ r₂ : ℝ) : ℂ))
      (v := fun b => fieldSeries true Ψ₁ (cond b l₁ l₂)) (w := fun b => w a (cond b l₁ l₂))
      (fun b _ => hw' a _) (hw' a l).hasKernelsLeft (hw' a l).exists_isSeamBound
      fun k i p β _ => by
        simp only [Fintype.sum_bool, ← smul_eq_C_mul]
        exact hf _
    simp only [Fintype.sum_bool, ← smul_eq_C_mul] at h
    exact (hw a l).eq (isSeamIntegral_iff.2 h)

/-- **A pairing exists if the integral exists for all other variables.** -/
theorem exists_isSeriesSeamPairing_of_integral
    (hΨ₂ : Ψ₂ ∈ formalFunctions (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂) StateRing)
    (hΨ₁ : Ψ₁ ∈ formalFunctions (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁) StateRing)
    (h : ∀ a c, ∃ w, IsSeamIntegral G Ψ₂ Ψ₁ a c w) : ∃ F, IsSeriesSeamPairing G Ψ₂ Ψ₁ F := by
  choose w hw using h
  have hb := isBiformal_of_isSeamIntegral hΨ₂ hΨ₁ hw
  refine ⟨pairSum (variableOnFirst G deg₂ deg₁ ι) (variableOnSecond G deg₂ deg₁ ι) w,
    pairSum_mem hb, fun l a c hl => ?_⟩
  rw [pairSum_of_isOuterVariable hb hl]
  exact hw a c

/-- **The pairing of two functionals along the seam exists** if their dependence on the fields on
the seam has expansions and the first vanishes on many of these fields. -/
theorem exists_isSeriesSeamPairing (hincl₂ : gd₂.incl = M₂.incl)
    (heta₂ : IsSmoothOnTwoPoints M₂ gd₂.eta) (hincl₁ : gd₁.incl = M₁.incl)
    (heta₁ : IsSmoothOnTwoPoints M₁ gd₁.eta)
    (hΨ₂ : Ψ₂ ∈ formalFunctions (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂) StateRing)
    (hΨ₁ : Ψ₁ ∈ formalFunctions (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁) StateRing)
    (h₂ : ∀ a, HasFieldExpansion gd₂ (range G.seam₁) (fieldSeries false Ψ₂ a))
    (h₁ : ∀ c, HasFieldExpansion gd₁ (range G.seam₂) (fieldSeries true Ψ₁ c))
    (hb : ∀ a K, ∃ m, ∀ k, m < k → ∀ i p β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) → ∀ K' ≤ K,
      PowerSeries.coeff K' (fieldSeries false Ψ₂ a k i p β) = 0) :
    ∃ F, IsSeriesSeamPairing G Ψ₂ Ψ₁ F :=
  exists_isSeriesSeamPairing_of_integral hΨ₂ hΨ₁ fun a c =>
    (exists_isFieldIntegral hincl₂ heta₂ hincl₁ heta₁ (h₂ a) (h₁ c) (hb a) _).imp fun _ =>
      isSeamIntegral_iff.2

end BVBFV
