/-
Closed kernels with vanishing periods change a state by an exact term.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ExactChange
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelTerm
import Canon.Lemmas.Manifold.LocalCohomology.ProductAnnihilator

/-!
# Kernels with vanishing periods

Let `S₀` solve the master equation and let some derivatives of `S₀` along residual vectors be the
linear terms of closed forms `α` on `∂₂M`, resp. `β` on `∂₁M`.  A closed kernel on `∂₂M × ∂₁M`
whose periods on the closed forms orthogonal to all `α`, resp. all `β`, vanish is a combination of
external products with a member of a family, up to an exact form.  So it is an exact change
of `S₀`.

## Main results

* `BVBFV.isExactChange_of_coboundary`: exact kernels.
* `BVBFV.isExactChange_of_periods`: closed kernels with vanishing periods.
-/

open scoped Manifold ContDiff
open Module Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}
  {S₀ : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ} {e : ℕ}
  {k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ}

/-- The functional of the zero kernel is zero. -/
theorem kernelTermFunctional_zero : kernelTermFunctional V
    (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ),
    kernelTermFunctional_smul, Complex.ofReal_zero, zero_smul]

/-- A closed kernel of degree `n` gives a closed boundary term. -/
theorem kernelTermFunctional_mem_closedBoundaryTerms (he : e = n)
    (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hd : Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) k = 0) :
    kernelTermFunctional V k ∈ closedBoundaryTerms P V := by
  refine ⟨kernelTermFunctional_mem hk, kernelTermFunctional_of_length, ?_,
    insertion_kernelTermFunctional, ?_, hasKernels_kernelTermFunctional hk⟩
  · simpa [he] using hasDegree_kernelTermFunctional (V := V) (k := k)
  · rw [derivation_kernelTermFunctional hk, hd, kernelTermFunctional_zero, smul_zero]

/-- **An exact kernel is an exact change.** -/
theorem isExactChange_of_coboundary (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S₀) (he : e = n)
    (hk : k ∈ coboundariesOn (I := (𝓡 n).prod (𝓡 n)) unrestricted Set.univ e) (c : ℂ) :
    IsExactChange b ħ S₀ (c • kernelTermFunctional V k) := by
  cases e with
  | zero =>
    rw [show k = 0 from funext fun z => hk z (Set.mem_univ z), kernelTermFunctional_zero,
      smul_zero]
    exact isExactChange_zero hb
  | succ m =>
    obtain ⟨τ, hτ, hτd⟩ := hk
    have hτs : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) τ :=
      Manifold.isSmoothForm_of_forall_contDiffWithinAt fun z => (hτ z (Set.mem_univ z)).1
    obtain rfl : Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) τ = k :=
      funext fun z => hτd z (Set.mem_univ z)
    have hdd : Manifold.extDeriv ((𝓡 n).prod (𝓡 n))
        (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) τ) = 0 :=
      Manifold.extDeriv_extDeriv hτs
    have hne : ((-1 : ℂ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hD : derivation (boundaryDerivative P)
        ((c / (-1 : ℂ) ^ (n + 1)) • kernelTermFunctional V τ) =
        c • kernelTermFunctional V (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) τ) := by
      rw [derivation_smul, derivation_kernelTermFunctional hτs, smul_smul, div_mul_cancel₀ c hne]
    rw [← hD]
    refine IsExactChange.derivation hb hħ h
      (Submodule.smul_mem _ _ (kernelTermFunctional_mem hτs)) ?_ (fun g v => funext fun l => ?_)
      ((hasKernels_kernelTermFunctional hτs).smul _) ?_
    · have hdeg := (hasDegree_kernelTermFunctional (V := V) (k := τ)).smul (c / (-1 : ℂ) ^ (n + 1))
      rwa [show ((m : ℤ) - n) = -1 by omega] at hdeg
    · show (c / (-1 : ℂ) ^ (n + 1)) • kernelTermFunctional V τ (leftPoint _ v :: l) = 0
      rw [show kernelTermFunctional V τ (leftPoint _ v :: l) = 0 from
        congrFun (insertion_kernelTermFunctional g v) l, smul_zero]
    · rw [hD]
      exact Submodule.smul_mem _ _
        (kernelTermFunctional_mem_closedBoundaryTerms he hτs.extDeriv hdd)

/-- A nonzero derivative along a residual vector fixes the degree of the vector. -/
theorem degree_eq_of_insertion (h : IsSolution b ħ S₀) {g d : ℤ} (x : V g) {c : ℂ} (hc : c ≠ 0)
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ} (hf : HasDegree d f)
    (hf0 : f ≠ 0) (hxf : insertion (leftPoint (boundaryFields P) x) S₀ = c • f) : g = -d := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hf0
  have h1 : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).listDegree l = d :=
    Classical.not_not.1 fun hne => hl (hf l hne)
  have h2 : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).listDegree
      (leftPoint (boundaryFields P) x :: l) = 0 := Classical.not_not.1 fun hne => by
    have h3 := h.degree _ hne
    rw [show S₀ (leftPoint (boundaryFields P) x :: l) = c * f l from congrFun hxf l] at h3
    exact mul_ne_zero hc hl h3
  rw [listDegree_cons, h1] at h2
  have : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree
      (leftPoint (boundaryFields P) x).1 = g := rfl
  omega

/-- **An external product with a form on `∂₂M` from a derivative of the action.** -/
theorem isExactChange_externalWedge_left (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S₀) {a q : ℕ} (haq : a + q = e) (he : e = n)
    {A : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ}
    {C : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hA : Manifold.IsSmoothForm (𝓡 n) A) (hAd : Manifold.extDeriv (𝓡 n) A = 0)
    (hC : Manifold.IsSmoothForm (𝓡 n) C) (hCd : Manifold.extDeriv (𝓡 n) C = 0)
    {g : ℤ} (x : V g) {c : ℂ} (hc : c ≠ 0)
    (hx : insertion (leftPoint (boundaryFields P) x) S₀ = c • linearB V A) (r : ℂ) :
    IsExactChange b ħ S₀ (r • kernelTermFunctional V (castForm haq (externalWedge A C))) := by
  rw [kernelTermFunctional_externalWedge haq hA hC]
  by_cases hA0 : linearB V A = 0
  · rw [hA0, zero_mul', smul_zero, smul_zero]
    exact isExactChange_zero hb
  have hg := degree_eq_of_insertion h x hc hasDegree_linearB hA0 hx
  have hCg : HasDegree g (linearA V C) := by
    have h1 := hasDegree_linearA (V := V) (γ := C)
    rwa [show ((q : ℤ) + 1 - n) = g by omega] at h1
  set d : ℂ := r * productSign n a q * koszulSign ℂ g (-g) / c
  have hkey : r • productSign n a q • mul (linearB V A) (linearA V C) =
      mul (d • linearA V C) (insertion (leftPoint (boundaryFields P) x) S₀) := by
    have hBt : ∀ t, twist t (linearB V A) = koszulSign ℂ t (-g) • linearB V A := fun t => by
      have h1 := twist_of_hasDegree (hasDegree_linearB (V := V) (γ := A)) t
      rwa [show ((a : ℤ) - 1) = -g by omega] at h1
    rw [hx, mul_comm_of_twist hBt, twist_of_hasDegree hCg, koszulSign_comm (-g) g, smul_mul',
      smul_mul', mul_smul', smul_smul, smul_smul, smul_smul]
    congr 1
    rw [div_mul_cancel₀ _ hc]
  rw [hkey]
  refine IsExactChange.mul_residual hb hħ h x (Submodule.smul_mem _ _ (linearA_mem hC))
    (fun l hl => by rw [Pi.smul_apply, linearA_of_length l hl, smul_zero]) (hCg.smul d)
    (fun k v => funext fun l => ?_) ((hasKernels_linearA hC).smul d)
    (by rw [derivation_smul, derivation_linearA_of_closed hC hCd, smul_zero])
    (fun k v => funext fun l => ?_)
    (by rw [hx, derivation_smul, derivation_linearB_of_closed hA hAd, smul_zero])
  · show d • linearA V C (leftPoint _ v :: l) = 0
    rw [show linearA V C (leftPoint _ v :: l) = 0 from congrFun (insertion_linearA k v) l,
      smul_zero]
  · rw [hx]
    show c • linearB V A (leftPoint _ v :: l) = 0
    rw [show linearB V A (leftPoint _ v :: l) = 0 from congrFun (insertion_linearB k v) l,
      smul_zero]

/-- **An external product with a form on `∂₁M` from a derivative of the action.** -/
theorem isExactChange_externalWedge_right (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S₀) {p a : ℕ} (hpa : p + a = e) (he : e = n)
    {C : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    {A : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ}
    (hC : Manifold.IsSmoothForm (𝓡 n) C) (hCd : Manifold.extDeriv (𝓡 n) C = 0)
    (hA : Manifold.IsSmoothForm (𝓡 n) A) (hAd : Manifold.extDeriv (𝓡 n) A = 0)
    {g : ℤ} (x : V g) {c : ℂ} (hc : c ≠ 0)
    (hx : insertion (leftPoint (boundaryFields P) x) S₀ = c • linearA V A) (r : ℂ) :
    IsExactChange b ħ S₀ (r • kernelTermFunctional V (castForm hpa (externalWedge C A))) := by
  rw [kernelTermFunctional_externalWedge hpa hC hA]
  by_cases hA0 : linearA V A = 0
  · rw [hA0, mul_zero', smul_zero, smul_zero]
    exact isExactChange_zero hb
  have hg := degree_eq_of_insertion h x hc hasDegree_linearA hA0 hx
  have hCg : HasDegree g (linearB V C) := by
    have h1 := hasDegree_linearB (V := V) (γ := C)
    rwa [show ((p : ℤ) - 1) = g by omega] at h1
  set d : ℂ := r * productSign n p a / c
  have hkey : r • productSign n p a • mul (linearB V C) (linearA V A) =
      mul (d • linearB V C) (insertion (leftPoint (boundaryFields P) x) S₀) := by
    rw [hx, smul_mul', mul_smul', smul_smul, smul_smul]
    congr 1
    rw [div_mul_cancel₀ _ hc]
  rw [hkey]
  refine IsExactChange.mul_residual hb hħ h x (Submodule.smul_mem _ _ (linearB_mem hC))
    (fun l hl => by rw [Pi.smul_apply, linearB_of_length l hl, smul_zero]) (hCg.smul d)
    (fun k v => funext fun l => ?_) ((hasKernels_linearB hC).smul d)
    (by rw [derivation_smul, derivation_linearB_of_closed hC hCd, smul_zero])
    (fun k v => funext fun l => ?_)
    (by rw [hx, derivation_smul, derivation_linearA_of_closed hA hAd, smul_zero])
  · show d • linearB V C (leftPoint _ v :: l) = 0
    rw [show linearB V C (leftPoint _ v :: l) = 0 from congrFun (insertion_linearB k v) l,
      smul_zero]
  · rw [hx]
    show c • linearA V A (leftPoint _ v :: l) = 0
    rw [show linearA V A (leftPoint _ v :: l) = 0 from congrFun (insertion_linearA k v) l,
      smul_zero]

/-- The periods in the order of the kernel term. -/
theorem pairing_externalWedge_eq_pairIntegral {i j : ℕ} (hd : e + (i + j) = n + n)
    (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ) :
    pairing (P.boundaryOrientation.prod P.boundaryOrientation) k (externalWedge θ φ) =
      (-1 : ℝ) ^ (e * i) * pairIntegral k θ φ := by
  set Ψ := Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) θ
  set Φ := Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) φ
  have hle : e + i + j = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
    simp; omega
  rw [pairing, externalWedge, ← integral_castForm _ (Nat.add_assoc e i j).symm,
    ← wedgeForms_assoc, wedgeForms_comm k Ψ, wedgeForms_smul_left, integral_smul_form _ _ _ hle,
    wedgeForms_castForm_left, integral_castForm, wedgeForms_assoc, integral_castForm]
  rfl

open Classical in
/-- **A closed kernel with vanishing periods is an exact change.** -/
theorem isExactChange_of_periods (hb : IsOddSymplectic b) (hħ : ħ ≠ 0) (h : IsSolution b ħ S₀)
    (he : e = n) {κ ι : Type*} [Fintype κ] [Fintype ι] {da : κ → ℕ} {db : ι → ℕ}
    {α : ∀ j, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (da j)]→L[ℝ] ℝ}
    {β : ∀ l, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (db l)]→L[ℝ] ℝ}
    (hα : ∀ j, α j ∈ supportedCocycles (a := n) P.bPart (da j))
    (hβ : ∀ l, β l ∈ supportedCocycles (a := n) P.aPart (db l))
    (hxα : ∀ j, ∃ (g : ℤ) (x : V g) (c : ℂ), c ≠ 0 ∧
      insertion (leftPoint (boundaryFields P) x) S₀ = c • linearB V (α j))
    (hxβ : ∀ l, ∃ (g : ℤ) (x : V g) (c : ℂ), c ≠ 0 ∧
      insertion (leftPoint (boundaryFields P) x) S₀ = c • linearA V (β l))
    (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hd : Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) k = 0)
    (hk0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0)
    (hper : ∀ i j, e + (i + j) = n + n →
      ∀ θ ∈ supportedCocycles (a := n) P.bPart i,
        (∀ m, pairing P.boundaryOrientation (α m) θ = 0) →
      ∀ φ ∈ supportedCocycles (a := n) P.aPart j,
        (∀ l, pairing P.boundaryOrientation (β l) φ = 0) → pairIntegral k θ φ = 0)
    (c : ℂ) : IsExactChange b ħ S₀ (c • kernelTermFunctional V k) := by
  have hsc : ∀ {i : ℕ} {s : Set P.N} {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin i]→L[ℝ] ℝ},
      θ ∈ supportedCocycles (a := n) s i →
        Manifold.IsSmoothForm (𝓡 n) θ ∧ Manifold.extDeriv (𝓡 n) θ = 0 := fun hθ =>
    ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y => (hθ.1.1 y (Set.mem_univ y)).1,
      funext fun y => hθ.1.2 y (Set.mem_univ y)⟩
  have hkc : k ∈ cocyclesOn (I := (𝓡 n).prod (𝓡 n)) unrestricted Set.univ e :=
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hk _, fun z _ => congrFun hd z⟩
  obtain ⟨S, hS, hkS⟩ := exists_annihilatorSpan_sub_mem_coboundariesOn P.boundaryOrientation
    P.boundaryOrientation (P.isClopen_aPart.compl) P.isClopen_aPart hα hβ hkc hk0
    fun i j hd θ hθ hθα φ hφ hφβ => by
      rw [pairing_externalWedge_eq_pairIntegral hd, hper i j hd θ hθ hθα φ hφ hφβ, mul_zero]
  have hspan : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) S ∧
      ∀ r : ℂ, IsExactChange b ħ S₀ (r • kernelTermFunctional V S) := by
    refine Submodule.span_induction ?_ ?_ (fun T T' _ _ hT hT' => ?_) (fun s T _ hT => ?_) hS
    · rintro T hT
      have hTs : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) T :=
        Manifold.isSmoothForm_of_forall_contDiffWithinAt fun z =>
          (((annihilatorSpan_spec hα hβ (Submodule.subset_span hT)).1).1 z (Set.mem_univ z)).1
      refine ⟨hTs, fun r => ?_⟩
      rcases hT with ⟨j, q, hq, γ, hγ, rfl⟩ | ⟨l, p, hp, γ, hγ, rfl⟩
      · obtain ⟨g, x, d, hd0, hx⟩ := hxα j
        exact isExactChange_externalWedge_left hb hħ h hq he (hsc (hα j)).1 (hsc (hα j)).2
          (hsc hγ).1 (hsc hγ).2 x hd0 hx r
      · obtain ⟨g, x, d, hd0, hx⟩ := hxβ l
        exact isExactChange_externalWedge_right hb hħ h hp he (hsc hγ).1 (hsc hγ).2
          (hsc (hβ l)).1 (hsc (hβ l)).2 x hd0 hx r
    · refine ⟨Manifold.isSmoothForm_zero, fun r => ?_⟩
      rw [kernelTermFunctional_zero, smul_zero]
      exact isExactChange_zero hb
    · refine ⟨hT.1.add hT'.1, fun r => ?_⟩
      rw [kernelTermFunctional_add hT.1 hT'.1, smul_add]
      exact (hT.2 r).add hb (hT'.2 r)
    · refine ⟨hT.1.const_smul s, fun r => ?_⟩
      rw [kernelTermFunctional_smul, smul_smul]
      exact hT.2 _
  have hrest : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (k - S) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ S]
    exact hk.add (hspan.1.const_smul _)
  have := (hspan.2 c).add hb (isExactChange_of_coboundary hb hħ h he hkS c)
  rwa [← smul_add, ← kernelTermFunctional_add hspan.1 hrest, add_sub_cancel] at this

end BVBFV
