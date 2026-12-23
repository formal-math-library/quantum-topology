/-
Products of observables with smooth first derivative have smooth first derivatives.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Front
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Terms

/-!
# First derivatives of products

The first derivative of a product is the derivative of the first factor times the second and, up
to sign, that of the second times the first.  So the observables with smooth first derivative
are closed under products.

## Main results

* `BVTheory.hasSmoothFirstDerivative_observableMul`: products.
* `BVTheory.LInfinityTheory.observableMul_mem_smoothObservables`: the closure.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {E : FieldBundle n M}
  {μ : Measure M} {A B : Jet E} {m k b : ℕ} {p q : ℤ} {C : Set M}

/-- The derivative of a first factor times the coefficients of a second, in one degree. -/
def leftDerivative (δA : ∀ k, M → Fin E.size → Functional E k) (B : Jet E) (q : ℤ) (m : ℕ)
    (x : M) (c : Fin E.size) : Functional E m :=
  (-1 : ℝ) ^ (E.degree c * q) • ∑ r ∈ antidiagonal m, mulTerm m (δA r.1 x c) (B r.2)

/-- The derivative of a first factor times a second factor is a coefficient. -/
theorem leftDerivative_mem (hμ : IsSmoothPositiveDensity n μ)
    {δA : ∀ k, M → Fin E.size → Functional E k}
    (hδ : ∀ k, IsFirstDerivative μ (A (1 + k)) (δA k))
    (hA : ∀ k ≤ m, A (1 + k) ∈ observableTerms E (1 + k) C p)
    (hB : ∀ b ≤ m, B b ∈ observableTerms E b C q) (x : M) (c : Fin E.size) :
    leftDerivative δA B q m x c ∈ observableTerms E m C (p + q + E.degree c) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => by
    have hr' := Finset.mem_antidiagonal.1 hr
    rw [show p + q + E.degree c = p + E.degree c + q by ring]
    exact mulTerm_mem ((hδ r.1).mem_observableTerms hμ (hA r.1 (by omega)) x c) (hB r.2 (by omega)))

/-- It is smooth in the point, and vanishes off the support. -/
theorem leftDerivative_smooth (hμ : IsSmoothPositiveDensity n μ) (hC : IsCompact C)
    {δA : ∀ k, M → Fin E.size → Functional E k}
    (hδ : ∀ k, IsFirstDerivative μ (A (1 + k)) (δA k))
    (hA : ∀ k ≤ m, A (1 + k) ∈ observableTerms E (1 + k) C p)
    (hB : ∀ b ≤ m, B b ∈ observableTerms E b C q) (c : Fin E.size) :
    (∀ w, IsTestKernel w → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => leftDerivative δA B q m x c w) ∧
      ∀ x, x ∉ C → leftDerivative δA B q m x c = 0 := by
  have hfam : ∀ k ≤ m, IsSmoothFamily C (δA k) := fun k hk => by
    obtain ⟨hF, ⟨D, hDC, hD, hFD⟩, -, -⟩ := hA k hk
    exact (hδ k).isSmoothFamily hC (hFD.trans fun y hy i hi => hDC (hy i hi)) hμ hF
  refine ⟨fun w hw => ?_, fun x hx => ?_⟩
  · simp only [leftDerivative, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine contMDiff_const.mul (contMDiff_finsetSum fun r hr => ?_)
    obtain ⟨k, b⟩ := r
    obtain rfl : k + b = m := Finset.mem_antidiagonal.1 hr
    obtain ⟨hG, hGU, -, -⟩ := hB b (Nat.le_add_left b k)
    simp only [mulTerm_add, onSmooth_apply _ hw.1, shuffleProduct, tensor_apply]
    exact contMDiff_finsetSum fun τ _ =>
      (hfam k (Nat.le_add_right k b)).contMDiff_apply_isSmoothKernel
      hC c (isSmoothKernel_apply_tensorSlice hG hGU.isCompact_distSupport (hw.1.reindex τ))
  · rw [leftDerivative, Finset.sum_eq_zero fun r hr => ?_, smul_zero]
    rw [(hfam r.1 (by have := Finset.mem_antidiagonal.1 hr; omega)).eq_zero_of_notMem x hx c]
    simpa using mulTerm_smul_left (m := m) (0 : ℝ) (0 : Functional E r.1) (B r.2)

/-- The part of a product with the first place in the first factor, on a function of the first
point times an array. -/
theorem sum_frontSum_firstTensor (hμ : IsSmoothPositiveDensity n μ) (hC : IsCompact C)
    {δA : ∀ k, M → Fin E.size → Functional E k}
    (hδ : ∀ k, IsFirstDerivative μ (A (1 + k)) (δA k))
    (hA : ∀ k ≤ m, A (1 + k) ∈ observableTerms E (1 + k) C p)
    (hB : ∀ b ≤ m, B b ∈ observableTerms E b C q) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin E.size) {w : Kernel E m} (hw : IsTestKernel w) :
    (∑ r : antidiagonal (1 + m), frontSum (Finset.mem_antidiagonal.1 r.2).symm (A r.1.1) (B r.1.2)
        (firstTensor f c w)) =
      ∫ x, f x * leftDerivative δA B q m x c w ∂μ := by
  have hfam : ∀ k ≤ m, IsSmoothFamily C (δA k) ∧ IsDistribution (A (1 + k)) ∧
      distSupport (A (1 + k)) ⊆ univ.pi fun _ => C := fun k hk => by
    obtain ⟨hF, ⟨D, hDC, hD, hFD⟩, -, -⟩ := hA k hk
    have h' := hFD.trans fun y hy i hi => hDC (hy i hi)
    exact ⟨(hδ k).isSmoothFamily hC h' hμ hF, hF, h'⟩
  have hint : ∀ r ∈ antidiagonal m,
      Integrable (fun x => f x * mulTerm m (δA r.1 x c) (B r.2) w) μ := fun r hr => by
    obtain ⟨k, b⟩ := r
    obtain rfl : k + b = m := Finset.mem_antidiagonal.1 hr
    obtain ⟨hG, hGU, -, -⟩ := hB b (Nat.le_add_left b k)
    simp only [mulTerm_add, onSmooth_apply _ hw.1, shuffleProduct, tensor_apply, Finset.mul_sum]
    exact integrable_finsetSum _ fun τ _ => (hfam k (Nat.le_add_right k b)).1.integrable_apply hC hμ
      c (fun _ z β => B b (tensorSlice z β (reindex τ w)))
      ((isSmoothKernel_apply_tensorSlice hG hGU.isCompact_distSupport (hw.1.reindex τ)).comp
        contMDiff_snd) hf.continuous
  have e : ∀ x, f x * leftDerivative δA B q m x c w =
      ∑ r ∈ antidiagonal m, (-1 : ℝ) ^ (E.degree c * q) *
        (f x * mulTerm m (δA r.1 x c) (B r.2) w) := fun x => by
    simp only [leftDerivative, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun r hr => (hint r hr).const_mul _]
  simp only [integral_const_mul]
  rw [← Finset.sum_coe_sort (antidiagonal m)]
  refine (Finset.sum_bij_ne_zero (fun r _ _ => (⟨(1 + r.1.1, r.1.2), Finset.mem_antidiagonal.2
    (by rw [Nat.add_assoc, Finset.mem_antidiagonal.1 r.2])⟩ : antidiagonal (1 + m)))
    (fun _ _ _ => Finset.mem_univ _) (fun r _ _ r' _ _ h => ?_) (fun r _ hr => ?_)
    fun r _ _ => ?_).symm
  · simp only [Subtype.mk.injEq, Prod.mk.injEq, add_right_inj] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  · obtain ⟨⟨a, b⟩, hab⟩ := r
    have hab' : a + b = 1 + m := Finset.mem_antidiagonal.1 hab
    obtain _ | k := a
    · exact absurd (frontSum_zero hab'.symm (A 0) (B b) _) hr
    refine ⟨⟨(k, b), Finset.mem_antidiagonal.2 (by omega)⟩, Finset.mem_univ _, fun h => hr ?_,
      Subtype.ext (Prod.ext (Nat.add_comm 1 k) rfl)⟩
    obtain ⟨hG, hGU, -, hGq⟩ := hB b (by omega)
    have key : ∀ a' (e' : a' = 1 + k) (h' : 1 + m = a' + b),
        frontSum h' (A a') (B b) (firstTensor f c w) =
          (-1 : ℝ) ^ (E.degree c * q) * ∫ x, f x * mulTerm m (δA k x c) (B b) w ∂μ := by
      rintro a' rfl h'
      exact (hδ k).frontSum_firstTensor hμ (hfam k (by omega)).2.1 hC (hfam k (by omega)).2.2 hG
        hGU.isCompact_distSupport hGq (by omega) h' hf c hw.1
    exact (key (k + 1) (Nat.add_comm k 1) hab'.symm).trans h
  · obtain ⟨⟨k, b⟩, hkb⟩ := r
    have hkb' : k + b = m := Finset.mem_antidiagonal.1 hkb
    obtain ⟨hG, hGU, -, hGq⟩ := hB b (by omega)
    exact ((hδ k).frontSum_firstTensor hμ (hfam k (by omega)).2.1 hC (hfam k (by omega)).2.2 hG
      hGU.isCompact_distSupport hGq hkb' (by omega) hf c hw.1).symm

/-- **A product of observables with smooth first derivative has a smooth first derivative.** -/
theorem hasSmoothFirstDerivative_observableMul (hμ : IsSmoothPositiveDensity n μ) {U : Set M}
    (hA : IsClassicalObservable U p A) (hB : IsClassicalObservable U q B)
    (hA' : HasSmoothFirstDerivative μ A) (hB' : HasSmoothFirstDerivative μ B) :
    HasSmoothFirstDerivative μ (observableMul A B) := by
  choose δA hδA using hA'
  choose δB hδB using hB'
  intro m
  choose CA _ hCA hsA using fun a => hA.hasCompactSupportIn a
  choose CB _ hCB hsB using fun a => hB.hasCompactSupportIn a
  let C : Set M := ⋃ a ∈ Finset.range (1 + m + 1), CA a ∪ CB a
  have hC : IsCompact C := Finset.isCompact_biUnion _ fun a _ => (hCA a).union (hCB a)
  have hAC : ∀ a ≤ 1 + m, A a ∈ observableTerms E a C p := fun a ha => ⟨hA.isDistribution a,
    ⟨CA a, subset_union_left.trans (subset_biUnion_of_mem (u := fun a => CA a ∪ CB a)
      (Finset.mem_range.2 (by omega))), hCA a, hsA a⟩, hA.isSymmetric a, hA.isOfDegree a⟩
  have hBC : ∀ a ≤ 1 + m, B a ∈ observableTerms E a C q := fun a ha => ⟨hB.isDistribution a,
    ⟨CB a, subset_union_right.trans (subset_biUnion_of_mem (u := fun a => CA a ∪ CB a)
      (Finset.mem_range.2 (by omega))), hCB a, hsB a⟩, hB.isSymmetric a, hB.isOfDegree a⟩
  have hA₁ : ∀ k ≤ m, A (1 + k) ∈ observableTerms E (1 + k) C p := fun k hk => hAC _ (by omega)
  have hB₁ : ∀ k ≤ m, B (1 + k) ∈ observableTerms E (1 + k) C q := fun k hk => hBC _ (by omega)
  have hA₀ : ∀ a ≤ m, A a ∈ observableTerms E a C p := fun a ha => hAC a (by omega)
  have hB₀ : ∀ a ≤ m, B a ∈ observableTerms E a C q := fun a ha => hBC a (by omega)
  let δ : M → Fin E.size → Functional E m := fun x c =>
    leftDerivative δA B q m x c + (-1 : ℝ) ^ (p * q) • leftDerivative δB A p m x c
  have hmem : ∀ x c, δ x c ∈ observableTerms E m C (p + q + E.degree c) := fun x c =>
    Submodule.add_mem _ (leftDerivative_mem hμ hδA hA₁ hB₀ x c) (Submodule.smul_mem _ _
      (by rw [add_comm p q]; exact leftDerivative_mem hμ hδB hB₁ hA₀ x c))
  have hL := leftDerivative_smooth hμ hC hδA hA₁ hB₀
  have hR := leftDerivative_smooth hμ hC hδB hB₁ hA₀
  have hfam : IsSmoothFamily C δ := ⟨fun x c => (hmem x c).1,
    fun c w hw => ((hL c).1 w hw).add (contMDiff_const.mul ((hR c).1 w hw)),
    fun x c => by
      obtain ⟨-, ⟨D, hDC, -, hD⟩, -, -⟩ := hmem x c
      exact hD.trans fun y hy i hi => hDC (hy i hi),
    fun x hx c => by simp [δ, (hL c).2 x hx, (hR c).2 x hx]⟩
  obtain ⟨hAB, ⟨D, hDC, -, hD⟩, -, -⟩ :
      observableMul A B (1 + m) ∈ observableTerms E (1 + m) C (p + q) := by
    rw [observableMul_eq_sum]
    exact Submodule.sum_mem _ fun r hr => by
      have := Finset.mem_antidiagonal.1 hr
      exact mulTerm_mem (hAC r.1 (by omega)) (hBC r.2 (by omega))
  refine ⟨δ, hfam.isFirstDerivative hC hμ hAB (hD.trans fun y hy i hi => hDC (hy i hi))
    fun f c w hf hfc hw => ?_⟩
  have ht := isTestKernel_firstTensor hf hfc c hw
  have hint : ∀ (X Y : Jet E) (δX : ∀ k, M → Fin E.size → Functional E k) (e e' : ℤ),
      (∀ k, IsFirstDerivative μ (X (1 + k)) (δX k)) →
      (∀ k ≤ m, X (1 + k) ∈ observableTerms E (1 + k) C e) →
      (∀ a ≤ m, Y a ∈ observableTerms E a C e') →
      Integrable (fun x => f x * leftDerivative δX Y e' m x c w) μ := by
    intro X Y δX e e' h1 h2 h3
    have := hμ.isLocallyFiniteMeasure
    exact (hf.continuous.mul ((leftDerivative_smooth hμ hC h1 h2 h3 c).1 w hw).continuous
      ).integrable_of_hasCompactSupport hfc.mul_right
  have e : ∀ x, f x * δ x c w = f x * leftDerivative δA B q m x c w +
      (-1 : ℝ) ^ (p * q) * (f x * leftDerivative δB A p m x c w) := fun x => by
    simp only [δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [e]
  rw [integral_add (hint A B δA p q hδA hA₁ hB₀) ((hint B A δB q p hδB hB₁ hA₀).const_mul _),
    integral_const_mul, ← sum_frontSum_firstTensor hμ hC hδA hA₁ hB₀ hf c hw,
    ← sum_frontSum_firstTensor hμ hC hδB hB₁ hA₀ hf c hw, observableMul, onSmooth_apply _ ht.1,
    jetMul, Finset.sum_apply, Finset.mul_sum]
  rw [← Fintype.sum_equiv ((Equiv.prodComm ℕ ℕ).subtypeEquiv (fun r => by
      simp [Finset.mem_antidiagonal, add_comm]) : antidiagonal (1 + m) ≃ antidiagonal (1 + m))
    (fun r => (-1 : ℝ) ^ (p * q) * frontSum ((Finset.mem_antidiagonal.1 r.2).symm.trans
      (Nat.add_comm r.1.1 r.1.2)) (B r.1.2) (A r.1.1) (firstTensor f c w))
    (fun r => (-1 : ℝ) ^ (p * q) * frontSum (Finset.mem_antidiagonal.1 r.2).symm (B r.1.1)
      (A r.1.2) (firstTensor f c w)) fun r => rfl, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => shuffleProduct_eq_frontSum_add
    (Finset.mem_antidiagonal.1 r.2).symm _ (hA.isOfDegree _) (hB.isOfDegree _)
    (hA.isDistribution _) (hA.hasCompactSupportIn _).isCompact_distSupport (hB.isDistribution _)
    (hB.hasCompactSupportIn _).isCompact_distSupport ht.1

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

/-- **The observables with smooth first derivative are closed under products.** -/
theorem observableMul_mem_smoothObservables (U : TopologicalSpace.Opens M) (p q : ℤ)
    {A B : Jet T.bundle} (hA : A ∈ T.smoothObservables U p) (hB : B ∈ T.smoothObservables U q) :
    observableMul A B ∈ T.smoothObservables U (p + q) :=
  ⟨observableMul_mem hA.1 hB.1,
    hasSmoothFirstDerivative_observableMul T.isSmoothPositiveDensity hA.1 hB.1 hA.2 hB.2⟩

end LInfinityTheory

end BVTheory
