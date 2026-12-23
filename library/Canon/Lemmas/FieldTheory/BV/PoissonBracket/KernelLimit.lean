/-
The antibracket as the limit of the brackets of smooth kernels.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Directional
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Basic
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Operators
import Canon.Lemmas.FurtherTheory.BV.LinearTheory
import Canon.Lemmas.FurtherTheory.BV.RegularisedBracket

/-!
# The antibracket is a limit

The inverse of the pairing is a kernel on the diagonal, so it has no Laplacian of its own.  Smooth
kernels that tend to it have one, and what the Laplacian of a product leaves over tends to the
antibracket, with Getzler's sign.  In particular this holds for the kernels of parametrices that
tend to zero.

## Main results

* `BVTheory.LInfinityTheory.tendsto_bracketId`: the antibracket as a limit.
* `BVTheory.ClassicalTheory.tendsto_bracketId`: the same for the kernels of parametrices.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open FurtherTheory.BV (regularisedBracket_eq_bvLaplacian regularisedBracket_eq_cross)

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

namespace LInfinityTheory

variable {T : LInfinityTheory n M} {U V : Set M} {p q : ℤ} {A B : Jet T.bundle}
  {K : ℕ → Kernel T.bundle 2}

section Field

variable (hA : IsClassicalObservable U p A) (hA2 : HasSmoothFirstDerivative T.density A)
  (hK : ∀ j, IsSmoothKernel (K j))
  (hKd : ∀ j x α, T.bundle.wordDegree α ≠ 1 → K j x α = 0)
  (hKp : ∀ j, T.bundle.projectKernel (K j) = K j)
  (hKs : ∀ j (π : Equiv.Perm (Fin 2)), reindex π (K j) = K j)
  (hlim : ∀ g : M → Fin T.bundle.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g →
    HasCompactSupport g → TendstoSmoothly (𝓡 n) (fun j => kernelOperator T.density (K j) g)
      fun x a => ∑ b, T.coevaluation x a b * g x b)
include hA hA2 hK hlim

/-- The fields that the kernels make of an observable converge to its Hamiltonian field, up to a
sign. -/
theorem tendstoSmoothly_kernelField (k : ℕ) {v : Kernel T.bundle k} (hv : IsSmoothKernel v)
    (c' : Fin T.bundle.size) :
    TendstoSmoothly (𝓡 n) (fun j z => kernelField (K j) p A k v z c')
      fun z => -(-1 : ℝ) ^ p * T.hamiltonianField p A k v z c' := by
  have := T.borelSpace
  have := T.t2Space
  have := T.isManifold
  obtain ⟨C, -, hC, hAC⟩ := hA.hasCompactSupportIn (1 + k)
  have hδ := isFirstDerivative_firstDerivative hA2 k
  set δ := firstDerivative T.density (A (1 + k))
  have hfam := hδ.isSmoothFamily hC hAC T.isSmoothPositiveDensity (hA.isDistribution _)
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ fun x c => δ x c v :=
    contMDiff_pi_space.2 fun c => hfam.contMDiff_apply_isSmoothKernel hC c hv
  have hgc : HasCompactSupport fun x c => δ x c v := HasCompactSupport.intro hC fun x hx =>
    funext fun c => by simp [hfam.eq_zero_of_notMem x hx c]
  have h := ((hlim _ hg hgc).clm_comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin T.bundle.size => ℝ) c')).const_smul ((-1 : ℝ) ^ (p * T.bundle.degree c'))
  have e1 : (fun j z => (-1 : ℝ) ^ (p * T.bundle.degree c') • (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin T.bundle.size => ℝ) c')
        (kernelOperator T.density (K j) (fun x c => δ x c v) z)) =
      fun j z => kernelField (K j) p A k v z c' := by
    funext j z
    rw [kernelField, hδ.apply_insertField hC hAC T.isSmoothPositiveDensity (hA.isDistribution _)
      (contMDiff_kernelRow (hK j) z c') hv]
    rfl
  have e2 : (fun z => (-1 : ℝ) ^ (p * T.bundle.degree c') • (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin T.bundle.size => ℝ) c') fun a => ∑ b, T.coevaluation z a b * δ z b v) =
      fun z => -(-1 : ℝ) ^ p * T.hamiltonianField p A k v z c' := by
    funext z
    simp only [hamiltonianField, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum,
      neg_mul_neg]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : T.bundle.degree c + T.bundle.degree c' = 1
    · rw [T.coevaluation_swap z c c', ← mul_assoc ((-1 : ℝ) ^ p),
        ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      refine congrArg (· * _) (neg_one_zpow_congr ?_)
      rw [show T.bundle.degree c' = 1 - T.bundle.degree c by omega]
      push_cast
      generalize (p : ZMod 2) = a
      generalize (T.bundle.degree c : ZMod 2) = b
      revert a b
      decide
    · simp [T.coevaluation_eq_zero z hc, T.coevaluation_eq_zero z (a := c') (b := c) (by omega)]
  rwa [e1, e2] at h

include hKd hKp hKs

/-- The values of these fields form a convergent family of functionals. -/
theorem isConvergentFamily_kernelField (k : ℕ) (c' : Fin T.bundle.size) :
    IsConvergentFamily fun j z => evalFunctional (kernelField (K j) p A k) z c' := by
  have := T.borelSpace
  have := T.t2Space
  have := T.isManifold
  obtain ⟨C, -, hC, hAC⟩ := hA.hasCompactSupportIn (1 + k)
  have hδ := isFirstDerivative_firstDerivative hA2 k
  refine isConvergentFamily_of_tendsto hC (fun j z => ?_) fun s hs =>
    ⟨fun z => -(-1 : ℝ) ^ p * T.hamiltonianField p A k s z c', ?_⟩
  · refine ⟨(isInsertion_kernelField (hK j) (hKd j) (hKp j) (hKs j) hA k).isDistribution z c', ?_⟩
    intro x hx
    by_contra hxC
    refine notMem_distSupport (isCompact_univ_pi fun _ : Fin k => hC).isClosed.isOpen_compl hxC
      (fun w hw hws => ?_) hx
    rw [evalFunctional, onSmooth_apply _ hw.1, kernelField, hδ.apply_insertField hC hAC
      T.isSmoothPositiveDensity (hA.isDistribution _) (contMDiff_kernelRow (hK j) z c') hw.1]
    simp [hδ.apply_eq_zero hC hAC T.isSmoothPositiveDensity (hA.isDistribution _) _ _ hw
      (.inr (disjoint_left.2 fun y hy hy' => hws hy hy'))]
  · have h := tendstoSmoothly_kernelField hA hA2 hK hlim k hs c'
    simpa only [evalFunctional, onSmooth_apply _ hs] using h

/-- The coderivations of these fields converge to the bracket, up to a sign. -/
theorem tendsto_coderivation_kernelField (hB : IsClassicalObservable V q B) (m : ℕ)
    {w : Kernel T.bundle m} (hw : IsSmoothKernel w) :
    Tendsto (fun j => coderivation (p + 1) (kernelField (K j) p A) B m w) atTop
      (𝓝 (-(-1 : ℝ) ^ p * T.poissonBracket A B m w)) := by
  have := T.borelSpace
  have := T.t2Space
  have := T.isManifold
  simp only [poissonBracket_eq_coderivation hA hA2 hB, coderivation_apply _ _ hw, Finset.mul_sum]
  refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun π _ => ?_
  obtain ⟨⟨a, b⟩, hr⟩ := r
  obtain rfl : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hr
  have hu := (hw.degreeTwist (p + 1)).reindex π
  obtain ⟨W, hW⟩ := exists_tendstoSmoothly_applyFirst
    (isConvergentFamily_kernelField hA hA2 hK hKd hKp hKs hlim a) hu
  have hWe : W = (-(-1 : ℝ) ^ p) • applyFirst (T.hamiltonianField p A a)
      (reindex π (degreeTwist (p + 1) w)) := by
    funext y γ
    refine tendsto_nhds_unique (hW.tendsto_clm_apply
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + b) → Fin T.bundle.size => ℝ) γ) y)
      ((tendstoSmoothly_kernelField hA hA2 hK hlim a (hu.firstSlice _ _) _).tendsto_clm_apply
        (ContinuousLinearMap.id ℝ ℝ) _)
  have hc := (hB.hasCompactSupportIn (1 + b)).isCompact_distSupport
  have h := tendsto_apply_of_tendstoSmoothly (F := fun _ : ℕ => B (1 + b))
    (fun _ => hB.isDistribution _) (hB.isDistribution _) hc (fun _ => subset_rfl) subset_rfl
    (fun _ _ => tendsto_const_nhds) hW
  rw [hWe, (hB.isDistribution _).map_smul _ _ ((isAdmissible_iff hc).2
    ((isInsertion_hamiltonianField hA hA2 a).isSmoothKernel_applyFirst hu))] at h
  exact h

/-- **The antibracket is the limit of the brackets of smooth kernels.**  Let smooth kernels `K j` of
degree one tend to the inverse of the pairing, as operators on test fields, and let `Δ` be the
Laplacian of `K j`.  Then `(-1)^|A| (Δ (A B) - (Δ A) B) - A Δ B` tends to `{A, B}`. -/
theorem tendsto_bracketId (hB : IsClassicalObservable V q B) (m : ℕ) {w : Kernel T.bundle m}
    (hw : IsSmoothKernel w) :
    Tendsto (fun j => (-1 : ℝ) ^ p * (bvLaplacian (K j) (jetMul A B (2 + m)) w -
        jetMul (fun l => bvLaplacian (K j) (A (2 + l))) B m w) -
          jetMul A (fun l => bvLaplacian (K j) (B (2 + l))) m w) atTop
      (𝓝 (bracketId T.density T.coevaluation A B m w)) := by
  have := T.t2Space
  have := T.isManifold
  have hmono {W : Set M} {d : ℤ} {O : Jet T.bundle} (h : IsClassicalObservable W d O) :
      IsClassicalObservable univ d O :=
    isClassicalObservable_of_coeff fun k => observableTerms_mono (subset_univ _) (h.coeff k)
  have h := (tendsto_coderivation_kernelField hA hA2 hK hKd hKp hKs hlim hB m hw).const_mul
    (-(-1 : ℝ) ^ p)
  rw [← mul_assoc, neg_mul_neg, neg_one_zpow_mul_self, one_mul, poissonBracket,
    onSmooth_apply _ hw] at h
  refine h.congr fun j => ?_
  have h1 := regularisedBracket_eq_bvLaplacian (hK j) (hKd j) (A := fun _ => A) (B := fun _ => B)
    (fun _ => hmono hA) (fun _ => hmono hB) 0 m hw
  rw [regularisedBracket_eq_cross (hK j) (hKd j) (fun _ => hmono hA) (fun _ => hmono hB) 0 m hw]
    at h1
  simp only [seriesMul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    observableCross_comm (hK j) hB hA, observableCross_eq_coderivation (hK j) (hKd j) (hKp j)
      (hKs j) hB hA, Pi.smul_apply, smul_eq_mul] at h1
  have hs : (-1 : ℝ) ^ (p + q) * ((-1) ^ (q * p) * (-1) ^ ((1 + p) * (q + p + 1))) = -1 := by
    rw [neg_one_zpow_mul, neg_one_zpow_mul]
    refine (neg_one_zpow_congr ?_).trans (zpow_one (-1 : ℝ))
    push_cast
    generalize (p : ZMod 2) = a
    generalize (q : ZMod 2) = b
    revert a b
    decide
  rw [add_comm p 1]
  linear_combination (-1 : ℝ) ^ p * h1 - (-1 : ℝ) ^ p *
    coderivation (1 + p) (kernelField (K j) p A) B m w * hs -
      jetMul A (fun l => bvLaplacian (K j) (B (2 + l))) m w * neg_one_zpow_mul_self p

end Field

end LInfinityTheory

/-- **The antibracket of a classical theory is the limit of the brackets of parametrices.**  Let
the parametrices `Φ j` tend to zero and let `Δ` be the Laplacian of the kernel of `Φ j`.  Then
`(-1)^|A| (Δ (A B) - (Δ A) B) - A Δ B` tends to `{A, B}`. -/
theorem ClassicalTheory.tendsto_bracketId [SecondCountableTopology M] {T : ClassicalTheory n M}
    {G : GaugeFixing T} {Φ : ℕ → Parametrix G} {K : ℕ → Kernel T.bundle 2}
    (hΦ : PropagatorsTendToZero Φ) (hK : ∀ j, IsRegularisedKernel (Φ j) (K j)) {U V : Set M}
    {p q : ℤ} {A B : Jet T.bundle} (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B) (m : ℕ)
    {w : Kernel T.bundle m} (hw : IsSmoothKernel w) :
    Tendsto (fun j => (-1 : ℝ) ^ p * (bvLaplacian (K j) (jetMul A B (2 + m)) w -
        jetMul (fun l => bvLaplacian (K j) (A (2 + l))) B m w) -
          jetMul A (fun l => bvLaplacian (K j) (B (2 + l))) m w) atTop
      (𝓝 (bracketId T.density T.coevaluation A B m w)) := by
  have := T.borelSpace
  have := T.t2Space
  have := T.isManifold
  exact LInfinityTheory.tendsto_bracketId (T := T.linearTheory) hA hA2 (fun j => (hK j).1)
    (fun j x _ => (hK j).apply_of_wordDegree_ne x) (fun j => (hK j).projectKernel_eq)
    (fun j => (hK j).reindex_eq)
    (fun _ hg hgc => hΦ.tendstoSmoothly_kernelOperator_regularised hK hg hgc) hB m hw

end BVTheory
