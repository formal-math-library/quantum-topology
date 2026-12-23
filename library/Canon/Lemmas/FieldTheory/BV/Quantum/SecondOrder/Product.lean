/-
The contraction with a kernel of any degree as an operator of second order on the product.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Jets
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Parts

/-!
# Contractions are operators of second order

For a smooth kernel `K` of degree `e` and coefficient sequences with compact supports, the
contraction is an operator of degree `e` from the right whose failure to be a derivation is the
cross contraction, and the cross contraction is graded symmetric and a derivation in each argument.

## Main results

* `BVTheory.IsClassicalObservable.observableContract`,
  `BVTheory.IsClassicalObservable.observableCross`: membership and degrees.
* `BVTheory.observableContract_observableMul`, `BVTheory.observableCross_comm`
* `BVTheory.observableCross_observableMul_left`
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {U V W : Set M} {f g g' e : ℤ} {K : Kernel E 2}
  {A B C : Jet E}

/-- A sum over the pairs of sum `a + b + m` that vanishes below `(a, b)` starts there. -/
theorem sum_antidiagonal_shift {a b m : ℕ} (φ : ℕ × ℕ → ℝ)
    (h : ∀ p : ℕ × ℕ, p.1 < a ∨ p.2 < b → φ p = 0) :
    ∑ p ∈ antidiagonal (a + b + m), φ p = ∑ q ∈ antidiagonal m, φ (a + q.1, b + q.2) := by
  refine (Finset.sum_bij_ne_zero (fun q _ _ => (a + q.1, b + q.2)) (fun q hq _ => ?_)
    (fun q _ _ q' _ _ e => ?_) (fun p hp hne => ?_) fun _ _ _ => rfl).symm
  · simp only [Finset.mem_antidiagonal] at hq ⊢
    omega
  · simp only [Prod.ext_iff] at e ⊢
    omega
  · have hab : ¬(p.1 < a ∨ p.2 < b) := fun hlt => hne (h p hlt)
    simp only [Finset.mem_antidiagonal] at hp
    have e : (a + (p.1 - a), b + (p.2 - b)) = p := by
      ext <;> simp <;> omega
    exact ⟨(p.1 - a, p.2 - b), Finset.mem_antidiagonal.2 (by simp only; omega), by rwa [e], e⟩

/-- A sum over pairs that vanishes for a first entry below `a` starts there. -/
theorem sum_antidiagonal_shift_left {a m : ℕ} (φ : ℕ × ℕ → ℝ)
    (h : ∀ p : ℕ × ℕ, p.1 < a → φ p = 0) :
    ∑ p ∈ antidiagonal (a + m), φ p = ∑ q ∈ antidiagonal m, φ (a + q.1, q.2) := by
  simpa using sum_antidiagonal_shift (a := a) (b := 0) (m := m) φ fun p hp => h p (by omega)

/-- A sum over pairs that vanishes for a second entry below `b` starts there. -/
theorem sum_antidiagonal_shift_right {b m : ℕ} (φ : ℕ × ℕ → ℝ)
    (h : ∀ p : ℕ × ℕ, p.2 < b → φ p = 0) :
    ∑ p ∈ antidiagonal (b + m), φ p = ∑ q ∈ antidiagonal m, φ (q.1, b + q.2) := by
  simpa using sum_antidiagonal_shift (a := 0) (b := b) (m := m) φ fun p hp => h p (by omega)

/-- Sums over three indices of sum `m` in either bracketing. -/
theorem sum_antidiagonal_assoc (m : ℕ) (φ : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1, φ q.1 q.2 p.2 =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2, φ p.1 q.1 q.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ hx
  all_goals simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · obtain ⟨-, rfl⟩ := hx
    rfl
  · obtain ⟨-, rfl⟩ := hx
    rfl

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- The cross contraction of two coefficients is one, of the sum of the degrees. -/
theorem crossContract_mem_observableTerms (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) {F : Functional E (1 + k)}
    {G : Functional E (1 + l)} (hF : F ∈ observableTerms E (1 + k) U f)
    (hG : G ∈ observableTerms E (1 + l) V g) :
    onSmooth (crossContract K F G) ∈ observableTerms E (k + l) (U ∪ V) (f + g + e) := by
  obtain ⟨hF, hFU, hFs, hFd⟩ := hF
  obtain ⟨hG, hGV, hGs, hGd⟩ := hG
  have hFc := hFU.isCompact_distSupport
  have hGc := hGV.isCompact_distSupport
  obtain ⟨h, hsub⟩ := crossContract_spec hF hFc hG hGc hK
  refine ⟨h, ?_, hFs.crossContract hGs hF hFc hG hGc hK, hFd.crossContract hGd hF hFc hG hGc hK hKe⟩
  obtain ⟨C, hCU, hC, hFC⟩ := hFU
  obtain ⟨D, hDV, hD, hGD⟩ := hGV
  refine ⟨C ∪ D, Set.union_subset_union hCU hDV, hC.union hD, fun y hy i _ => ?_⟩
  obtain ⟨π, -, x, hx, z, hz, -, rfl⟩ := hsub hy
  show Fin.append x z (π (Fin.cast _ (Fin.natAdd 2 i))) ∈ _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (π (Fin.cast _ (Fin.natAdd 2 i)))
  · rw [Fin.append_left]
    exact .inl (hFC hx j trivial)
  · rw [Fin.append_right]
    exact .inr (hGD hz j trivial)

/-- **The contraction keeps coefficient sequences** and adds the degree of the kernel. -/
theorem IsClassicalObservable.observableContract (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (hA : IsClassicalObservable U f A) :
    IsClassicalObservable U (f + e) (BVTheory.observableContract K A) :=
  isClassicalObservable_of_coeff fun m => by
    obtain ⟨hF, hU, hs, hd⟩ := hA.coeff (2 + m)
    obtain ⟨h, hsub⟩ := contract_spec hF hU.isCompact_distSupport hK
    refine ⟨h, ?_, hs.contract hF hU.isCompact_distSupport hK,
      hd.contract hF hU.isCompact_distSupport hK hKe⟩
    obtain ⟨C, hCU, hC, hFC⟩ := hU
    refine ⟨C, hCU, hC, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hsub hy
    exact fun i _ => hFC hz.1 _ trivial

/-- **The cross contraction keeps coefficient sequences** and adds the degrees. -/
theorem IsClassicalObservable.observableCross (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable V g B) :
    IsClassicalObservable (U ∪ V) (f + g + e) (BVTheory.observableCross K A B) :=
  isClassicalObservable_of_coeff fun m => by
    rw [observableCross_apply]
    refine Submodule.sum_mem _ fun p _ => ?_
    have hm := Finset.mem_antidiagonal.mp p.2
    have h := crossContract_mem_observableTerms hK hKe (hA.coeff (1 + p.1.1)) (hB.coeff (1 + p.1.2))
    have hcast : ∀ {r : ℕ} (hr : r = m) {G : Functional E r},
        G ∈ observableTerms E r (U ∪ V) (f + g + e) →
          castFunctional hr G ∈ observableTerms E m (U ∪ V) (f + g + e) := by
      intro r hr G hG
      subst hr
      exact hG
    exact hcast hm h

/-- The cross contraction on a smooth array as a sum of cross parts. -/
theorem observableCross_eq_sum (hK : IsSmoothKernel K) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable V g B) {w : Kernel E m} (hw : IsSmoothKernel w) :
    observableCross K A B m w =
      ∑ q ∈ antidiagonal (2 + m), crossPart K (A q.1) (B q.2) w := by
  rw [show 2 + m = 1 + 1 + m from rfl,
    sum_antidiagonal_shift _ fun p hp => crossPart_eq_zero _ _ _ (by omega),
    observableCross, onSmooth_apply _ hw, jetCross, Finset.sum_apply,
    ← Finset.sum_coe_sort (antidiagonal m)]
  exact Finset.sum_congr rfl fun p _ =>
    (crossPart_eq hK (hA.coeff _) (hB.coeff _) hw (Finset.mem_antidiagonal.mp p.2)).symm

/-- **The contraction is a derivation up to the cross contraction**, acting from the right. -/
theorem observableContract_observableMul (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable V g B) :
    observableContract K (observableMul A B) =
      (-1 : ℝ) ^ (e * g) • observableMul (observableContract K A) B +
        observableMul A (observableContract K B) + observableCross K A B := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [observableContract, observableCross, observableMul, onSmooth_of_not _ hw]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, observableMul_eq_sum, Finset.sum_apply,
    observableCross_eq_sum hK hA hB hw]
  rw [observableContract, onSmooth_apply _ hw,
    show contract K (observableMul A B (2 + m)) w =
      ∑ q ∈ antidiagonal (2 + m), contract K (mulTerm (2 + m) (A q.1) (B q.2)) w by
      simp [contract, observableMul_eq_sum, Finset.sum_apply, Finset.mul_sum]]
  rw [Finset.sum_congr rfl fun q hq => contract_mulTerm hK (hA.coeff q.1) (hB.coeff q.2) hw
    (Finset.mem_antidiagonal.1 hq).symm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 2
  · rw [sum_antidiagonal_shift_left _ fun p hp => leftPart_eq_zero _ _ _ hp]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [leftPart_eq hK hKe (hA.coeff _) (hB.coeff _) hw
      (Finset.mem_antidiagonal.1 hq)]
    rfl
  · rw [sum_antidiagonal_shift_right _ fun p hp => rightPart_eq_zero _ _ _ hp]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [rightPart_eq hK (hA.coeff _) (hB.coeff _) hw
      (Finset.mem_antidiagonal.1 hq)]
    rfl

/-- **The cross contraction is graded symmetric.** -/
theorem observableCross_comm (hK : IsSmoothKernel K) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable V g B) :
    observableCross K B A = (-1 : ℝ) ^ (f * g) • observableCross K A B := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [observableCross, onSmooth_of_not _ hw]
  simp only [Pi.smul_apply, smul_eq_mul, observableCross_eq_sum hK hA hB hw,
    observableCross_eq_sum hK hB hA hw, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    (fun p => by simp [Finset.mem_antidiagonal, add_comm]) fun p _ => ?_
  exact crossPart_comm hK (hA.coeff p.2) (hB.coeff p.1) hw

omit [T2Space M] in
/-- The product with a cross contraction as a sum over three degrees. -/
theorem observableMul_observableCross_apply (hK : IsSmoothKernel K)
    (hA : IsClassicalObservable U f A) (hB : IsClassicalObservable V g B)
    (hC : IsClassicalObservable W g' C) [T2Space M] {w : Kernel E m} (hw : IsSmoothKernel w) :
    observableMul A (observableCross K B C) m w = ∑ p ∈ antidiagonal m,
      ∑ q ∈ antidiagonal p.2, lastPart K (A p.1) (B (1 + q.1)) (C (1 + q.2)) w := by
  rw [observableMul_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [observableCross_apply]
  have hterm : ∀ q : antidiagonal p.2,
      IsDistribution (castFunctional (Finset.mem_antidiagonal.mp q.2)
          (onSmooth (crossContract K (B (1 + q.1.1)) (C (1 + q.1.2))))) ∧
        IsCompact (distSupport (castFunctional (Finset.mem_antidiagonal.mp q.2)
          (onSmooth (crossContract K (B (1 + q.1.1)) (C (1 + q.1.2)))))) := by
    intro q
    obtain ⟨h, hsub⟩ := crossContract_spec (hB.isDistribution (1 + q.1.1))
      (hB.hasCompactSupportIn _).isCompact_distSupport (hC.isDistribution (1 + q.1.2))
      (hC.hasCompactSupportIn _).isCompact_distSupport hK
    obtain ⟨h1, h2⟩ := castFunctional_spec (Finset.mem_antidiagonal.mp q.2) h
    refine ⟨h1, ?_⟩
    rw [h2]
    refine IsCompact.image ?_ (continuous_pi fun i => continuous_apply _)
    refine (((crossShuffles q.1.1 q.1.2).isCompact_biUnion fun π _ =>
      ((hB.hasCompactSupportIn _).isCompact_distSupport.prod
        (hC.hasCompactSupportIn _).isCompact_distSupport).image
      (((contMDiff_pow_comp (n := n) (r := ∞) (fun i => π (Fin.cast (two_add_add_eq _ _)
        (Fin.natAdd 2 i)))).continuous).comp
          (contMDiff_append (n := n)).continuous))).of_isClosed_subset (isClosed_distSupport _) ?_
    intro y hy
    obtain ⟨π, hπ, x, hx, z, hz, -, rfl⟩ := hsub hy
    exact Set.mem_biUnion hπ ⟨(x, z), ⟨hx, hz⟩, rfl⟩
  rw [mulTerm_sum_right (hA.isDistribution _) (hA.hasCompactSupportIn _).isCompact_distSupport _
    (fun q _ => (hterm q).1) (fun q _ => (hterm q).2), Finset.sum_apply,
    ← Finset.sum_coe_sort (antidiagonal p.2) (fun q => lastPart K _ _ _ w)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq := Finset.mem_antidiagonal.mp q.2
  have hm : p.1 + (q.1.1 + q.1.2) = m := by
    rw [Finset.mem_antidiagonal] at hp
    omega
  rw [lastPart_eq hK (hA.coeff _) (hB.coeff _) (hC.coeff _) hw hm]
  have hcast : ∀ {j j' : ℕ} (h : j = j') (G : Functional E j),
      mulTerm m (A p.1) (castFunctional h G) = mulTerm m (A p.1) G := by
    intro j j' h G
    subst h
    rfl
  rw [hcast]

/-- **The cross contraction is a derivation in its first argument.** -/
theorem observableCross_observableMul_left (hK : IsSmoothKernel K)
    (hA : IsClassicalObservable U f A) (hB : IsClassicalObservable V g B)
    (hC : IsClassicalObservable W g' C) :
    observableCross K (observableMul A B) C = observableMul A (observableCross K B C) +
      (-1 : ℝ) ^ (f * g) • observableMul B (observableCross K A C) := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [observableCross, observableMul, onSmooth_of_not _ hw]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    observableMul_observableCross_apply hK hA hB hC hw,
    observableMul_observableCross_apply hK hB hA hC hw]
  rw [observableCross, onSmooth_apply _ hw, jetCross, Finset.sum_apply]
  have hsum : ∀ p : antidiagonal m, castFunctional (Finset.mem_antidiagonal.mp p.2)
      (crossContract K (observableMul A B (1 + p.1.1)) (C (1 + p.1.2))) w =
      ∑ q ∈ antidiagonal (1 + p.1.1), (outerPart K (A q.1) (B q.2) (C (1 + p.1.2)) w +
        lastPart K (A q.1) (B q.2) (C (1 + p.1.2)) w) := by
    intro p
    have hp := Finset.mem_antidiagonal.mp p.2
    rw [observableMul_eq_sum]
    rw [show crossContract K (∑ q ∈ antidiagonal (1 + p.1.1),
        mulTerm (1 + p.1.1) (A q.1) (B q.2)) (C (1 + p.1.2)) =
      ∑ q ∈ antidiagonal (1 + p.1.1),
        crossContract K (mulTerm (1 + p.1.1) (A q.1) (B q.2)) (C (1 + p.1.2)) from
      funext fun v => by
        simp only [crossContract, tensor, Finset.sum_apply]
        rw [Finset.sum_comm, Finset.mul_sum]]
    simp only [castFunctional, Finset.sum_apply]
    exact Finset.sum_congr rfl fun q hq => crossContract_mulTerm hK (hA.coeff _) (hB.coeff _)
      (hC.coeff _) (Finset.mem_antidiagonal.1 hq) hw hp
  rw [Finset.sum_congr rfl fun p _ => hsum p,
    Finset.sum_coe_sort (antidiagonal m) fun p => ∑ q ∈ antidiagonal (1 + p.1),
      (outerPart K (A q.1) (B q.2) (C (1 + p.2)) w + lastPart K (A q.1) (B q.2) (C (1 + p.2)) w)]
  simp only [Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_congr rfl fun p _ => by
      rw [sum_antidiagonal_shift_right _ fun q hq => lastPart_eq_zero _ _ _ _ (by omega)]]
    exact sum_antidiagonal_assoc m fun i j s => lastPart K (A i) (B (1 + j)) (C (1 + s)) w
  · rw [Finset.sum_congr rfl fun p _ => by
      rw [sum_antidiagonal_shift_left _ fun q hq => outerPart_eq_zero _ _ _ _ (by omega),
        ← Finset.Nat.sum_antidiagonal_swap]]
    simp only [Prod.fst_swap, Prod.snd_swap, Finset.mul_sum]
    rw [← sum_antidiagonal_assoc m
      fun i j s => (-1 : ℝ) ^ (f * g) * lastPart K (B i) (A (1 + j)) (C (1 + s)) w]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      outerPart_eq hK (hA.coeff _) (hB.coeff _) (hC.coeff _) hw

end BVTheory
