/-
The flow operators on functionals with proper and with compact support.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.Kernel

/-!
# The flow operators as contractions

The linearised flow along an interaction takes coefficients of observables to coefficients of
observables and is linear in the interaction and in the observable.  The flow of interactions is quadratic on
test kernels of positive length.  Near a compact set an interaction may be replaced by one with
compact supports.

## Main results

* `BVTheory.flowOperator_mem`: observables go to observables.
* `BVTheory.flowOperator_eq_sum`, `BVTheory.flowField_eq_sum`
* `BVTheory.exists_compact_interaction`: the cut-off of an interaction.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {P : Kernel E 2} {A : Series E} {U : Set M} {d : ℤ}

/-! ### Expansions -/

/-- The cross terms of two series in their terms. -/
theorem seriesCross_apply (P : Kernel E 2) (A B : Series E) (i m : ℕ) (w : Kernel E m) :
    seriesCross P A B i m w = ∑ q ∈ antidiagonal i, ∑ p : antidiagonal m,
      crossContract P (A q.1 (1 + p.1.1)) (B q.2 (1 + p.1.2))
        (castKernel (Finset.mem_antidiagonal.mp p.2).symm w) := by
  simp only [seriesCross, jetCross, Finset.sum_apply]
  rfl

/-- Changing the length keeps test kernels. -/
theorem IsTestKernel.castKernel {s : Kernel E k} (hs : IsTestKernel s) (h : k = l) :
    IsTestKernel (castKernel h s) := by
  subst h
  exact hs

/-- Bilinear relations between the terms of the cross terms hold between their sums. -/
theorem seriesCross_eq_sum_of_terms {ι κ : Type*} {t : Finset ι} {u : Finset κ} {c : ι → ℝ}
    {e : κ → ℝ} {A B : Series E} {As : ι → Series E} {Bs : κ → Series E} {i m : ℕ}
    {w : Kernel E m}
    (h : ∀ q ∈ antidiagonal i, ∀ p₁ p₂ (hp : p₁ + p₂ = m),
      crossContract P (A q.1 (1 + p₁)) (B q.2 (1 + p₂)) (castKernel hp.symm w) =
        ∑ a ∈ t, ∑ b ∈ u, c a * e b *
          crossContract P (As a q.1 (1 + p₁)) (Bs b q.2 (1 + p₂)) (castKernel hp.symm w)) :
    seriesCross P A B i m w =
      ∑ a ∈ t, ∑ b ∈ u, c a * e b * seriesCross P (As a) (Bs b) i m w := by
  simp only [seriesCross_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ =>
    h q hq p.1.1 p.1.2 (Finset.mem_antidiagonal.mp p.2)]
  simp only [Finset.sum_comm (s := u) (t := antidiagonal i),
    Finset.sum_comm (s := t) (t := antidiagonal i),
    Finset.sum_comm (s := u) (t := (Finset.univ : Finset (antidiagonal m))),
    Finset.sum_comm (s := t) (t := (Finset.univ : Finset (antidiagonal m)))]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The coefficients of observables keep their defining properties in another length. -/
theorem castFunctional_mem (h : k = l) {F : Functional E k} (hF : F ∈ observableTerms E k U d) :
    castFunctional h F ∈ observableTerms E l U d := by
  subst h
  exact hF

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The right hand side of the linearised flow in its terms. -/
theorem flowOperator_eq_terms (P : Kernel E 2) (A O : Series E) (i m : ℕ) :
    flowOperator P A O i m = onSmooth (hbarShift (fun _ => contract P) O i m) +
      ∑ q ∈ antidiagonal i, ∑ p : antidiagonal m,
        castFunctional (Finset.mem_antidiagonal.mp p.2)
          (onSmooth (crossContract P (A q.1 (1 + p.1.1)) (O q.2 (1 + p.1.2)))) := by
  simp only [castFunctional_onSmooth, ← onSmooth_sum]
  funext w
  by_cases hw : IsSmoothKernel w
  · rw [flowOperator, onSmooth_apply _ hw, Pi.add_apply, Pi.add_apply, onSmooth_apply _ hw,
      onSmooth_apply _ hw, seriesCross_apply]
    simp only [Finset.sum_apply]
    rfl
  · rw [flowOperator, onSmooth_of_not _ hw, Pi.add_apply, onSmooth_of_not _ hw,
      onSmooth_of_not _ hw, add_zero]

/-- The right hand side of the linearised flow lies in a space of coefficients as soon as its
terms do. -/
theorem flowOperator_mem_of_terms {O : Series E} {i m : ℕ} (hP : IsContractionKernel P)
    (hO : ∀ j ≤ i, ∀ l ≤ m + 2, O j l ∈ observableTerms E l U d)
    (h : ∀ q ∈ antidiagonal i, ∀ p₁ p₂, p₁ + p₂ = m →
      onSmooth (crossContract P (A q.1 (1 + p₁)) (O q.2 (1 + p₂))) ∈
        observableTerms E (p₁ + p₂) U d) :
    flowOperator P A O i m ∈ observableTerms E m U d := by
  rw [flowOperator_eq_terms]
  refine add_mem ?_ (Submodule.sum_mem _ fun q hq => Submodule.sum_mem _ fun p _ =>
    castFunctional_mem _ (h q hq _ _ (Finset.mem_antidiagonal.mp p.2)))
  rcases i with _ | i
  · convert zero_mem (observableTerms E m U d) using 1
    funext w
    by_cases hw : IsSmoothKernel w
    · rw [onSmooth_apply _ hw]; rfl
    · exact onSmooth_of_not _ hw
  · exact contract_mem (hO i (Nat.le_succ i) (2 + m) (by omega)) hP.isSmoothKernel hP.apply_eq_zero

/-- **The linearised flow takes coefficients of observables to coefficients of observables.** -/
theorem flowOperator_mem (hP : IsContractionKernel P) (hA : IsInteraction A) {O : Series E}
    (hO : ∀ j l, O j l ∈ observableTerms E l univ d) (i m : ℕ) :
    flowOperator P A O i m ∈ observableTerms E m univ d :=
  flowOperator_mem_of_terms hP (fun j _ l _ => hO j l) fun q _ p₁ p₂ _ => by
    simpa using (crossContract_mem hP.isSmoothKernel hP.isProper hP.apply_eq_zero
      (hA.isDistribution q.1 (1 + p₁)) (hA.hasProperSupport _ _) (hA.isSymmetric _ _)
      (hA.isOfDegree _ _) (hO q.2 (1 + p₂))).1

/-! ### Linearity -/

/-- The shifted contraction is linear on the arrays that are admissible. -/
theorem hbarShift_contract_eq_sum (hP : IsSmoothKernel P) {ι : Type*} {t : Finset ι} {c : ι → ℝ}
    {A : Series E} {As : ι → Series E} {i m : ℕ} {w : Kernel E m} (hw : IsSmoothKernel w)
    (hA : ∀ j, IsDistribution (A j (2 + m)) ∧ HasProperSupport (A j (2 + m)))
    (hAs : ∀ a ∈ t, ∀ j, IsDistribution (As a j (2 + m)) ∧ HasProperSupport (As a j (2 + m)))
    (h : ∀ j, j + 1 = i → ∀ s, IsTestKernel s → A j (2 + m) s = ∑ a ∈ t, c a * As a j (2 + m) s)
    (hc : ((∀ j, IsCompact (distSupport (A j (2 + m)))) ∧
        ∀ a ∈ t, ∀ j, IsCompact (distSupport (As a j (2 + m)))) ∨ IsTestKernel w ∧ 0 < m) :
    hbarShift (fun _ => contract P) A i m w =
      ∑ a ∈ t, c a * hbarShift (fun _ => contract P) (As a) i m w := by
  rcases i with _ | i
  · simp [hbarShift]
  · show contract P (A i (2 + m)) w = ∑ a ∈ t, c a * contract P (As a i (2 + m)) w
    rw [contract, (hA i).1.apply_eq_sum (fun a ha => (hAs a ha i).1) (h i rfl) ?_ ?_,
      Finset.mul_sum]
    · exact Finset.sum_congr rfl fun a _ => by rw [contract]; ring
    · rcases hc with ⟨h1, -⟩ | ⟨hwt, hm⟩
      · exact (isAdmissible_iff (h1 i)).2 (hP.insertKernel hw)
      · exact isAdmissible_insertKernel (hA i).2 hP hwt hm
    · intro a ha
      rcases hc with ⟨-, h2⟩ | ⟨hwt, hm⟩
      · exact (isAdmissible_iff (h2 a ha i)).2 (hP.insertKernel hw)
      · exact isAdmissible_insertKernel (hAs a ha i).2 hP hwt hm

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A coefficient of observables is a functional with proper support. -/
theorem observableTerms_proper [T2Space M] [IsManifold (𝓡 n) ∞ M] {F : Functional E k}
    (hF : F ∈ observableTerms E k U d) : IsDistribution F ∧ HasProperSupport F :=
  ⟨hF.1, hasProperSupport_of_isCompact hF.2.1.isCompact_distSupport⟩

/-- **The linearised flow is bilinear**: in the interaction, for linear relations on test
kernels, and in the observable. -/
theorem flowOperator_eq_sum (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {ι κ : Type*} {t : Finset ι}
    {u : Finset κ} {c : ι → ℝ} {e : κ → ℝ} {As : ι → Series E} {O : Series E}
    {Os : κ → Series E} (hA : IsInteraction A) (hAs : ∀ a ∈ t, IsInteraction (As a))
    (hO : ∀ j l, O j l ∈ observableTerms E l univ d)
    (hOs : ∀ b ∈ u, ∀ j l, Os b j l ∈ observableTerms E l univ d) {i m : ℕ}
    (hAt : ∀ q ≤ i, ∀ p ≤ m, ∀ s, IsTestKernel s →
      A q (1 + p) s = ∑ a ∈ t, c a * As a q (1 + p) s)
    (hOt : ∀ j ≤ i, ∀ l ≤ m + 2, ∀ s, IsTestKernel s → O j l s = ∑ b ∈ u, e b * Os b j l s)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    flowOperator P A O i m w = (∑ b ∈ u, e b * hbarShift (fun _ => contract P) (Os b) i m w) +
      ∑ a ∈ t, ∑ b ∈ u, c a * e b * seriesCross P (As a) (Os b) i m w := by
  rw [flowOperator, onSmooth_apply _ hw, Pi.add_apply]
  congr 1
  · exact hbarShift_contract_eq_sum hP hw
      (fun j => observableTerms_proper (hO j _)) (fun b hb j => observableTerms_proper (hOs b hb j _))
      (fun j hj => hOt j (by omega) (2 + m) (by omega))
      (.inl ⟨fun j => (hO j _).2.1.isCompact_distSupport,
        fun b hb j => (hOs b hb j _).2.1.isCompact_distSupport⟩)
  · refine seriesCross_eq_sum_of_terms fun q hq p₁ p₂ hp => ?_
    rw [Finset.mem_antidiagonal] at hq
    exact crossContract_eq_sum hP hPp
      ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩
      (fun a ha => ⟨(hAs a ha).isDistribution _ _, (hAs a ha).hasProperSupport _ _⟩)
      (observableTerms_proper (hO _ _)) (fun b hb => observableTerms_proper (hOs b hb _ _))
      (hAt q.1 (by omega) p₁ (by omega)) (hOt q.2 (by omega) (1 + p₂) (by omega)) (hw.castKernel _)
      (.inl ⟨(hO _ _).2.1.isCompact_distSupport,
        fun b hb => (hOs b hb _ _).2.1.isCompact_distSupport⟩)

/-- **The linearised flow is additive and homogeneous in the observable.** -/
theorem flowOperator_sum_right (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hA : IsInteraction A) {κ : Type*}
    {u : Finset κ} {e : κ → ℝ} {O : Series E} {Os : κ → Series E}
    (hO : ∀ j l, O j l ∈ observableTerms E l univ d)
    (hOs : ∀ b ∈ u, ∀ j l, Os b j l ∈ observableTerms E l univ d) {i m : ℕ}
    (hOt : ∀ j ≤ i, ∀ l ≤ m + 2, ∀ s, IsTestKernel s → O j l s = ∑ b ∈ u, e b * Os b j l s) :
    flowOperator P A O i m = ∑ b ∈ u, e b • flowOperator P A (Os b) i m := funext fun w => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hw : IsSmoothKernel w
  · rw [flowOperator_eq_sum hP hPp (t := {()}) (c := fun _ => 1) (As := fun _ => A) hA
      (fun _ _ => hA) hO hOs (fun _ _ _ _ _ _ => by simp) hOt hw, Finset.sum_singleton,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [flowOperator, onSmooth_apply _ hw, Pi.add_apply]
    ring
  · rw [flowOperator, onSmooth_of_not _ hw]
    exact (Finset.sum_eq_zero fun b _ => by rw [flowOperator, onSmooth_of_not _ hw, mul_zero]).symm

/-- The flow of interactions on test kernels of positive length sees only linear relations of
the coefficients of lower rank, quadratically. -/
theorem flowField_eq_sum (hP : IsContractionKernel P) {ι : Type*} {t : Finset ι} {c : ι → ℝ}
    {As : ι → Series E} (hA : IsInteraction A) (hAs : ∀ a ∈ t, IsInteraction (As a)) {i m : ℕ}
    (hm : 0 < m) (h : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → ∀ s, IsTestKernel s →
      A j l s = ∑ a ∈ t, c a * As a j l s) {w : Kernel E m} (hw : IsTestKernel w) :
    flowField P A i m w = (∑ a ∈ t, c a * hbarShift (fun _ => contract P) (As a) i m w) +
      (1 / 2 : ℝ) * ∑ a ∈ t, ∑ b ∈ t, c a * c b * seriesCross P (As a) (As b) i m w := by
  rw [flowField, onSmooth_apply _ hw.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  · exact hbarShift_contract_eq_sum hP.isSmoothKernel hw.1
      (fun j => ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩)
      (fun a ha j => ⟨(hAs a ha).isDistribution _ _, (hAs a ha).hasProperSupport _ _⟩)
      (fun j hj => h j _ (seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, by simp only; omega⟩)))
      (.inr ⟨hw, hm⟩)
  refine seriesCross_eq_sum_of_terms fun q hq p₁ p₂ hp => ?_
  rw [Finset.mem_antidiagonal] at hq
  -- a coefficient of low weight is zero for every interaction
  have hzero : ∀ (A : Series E), IsInteraction A → ∀ {j l}, ¬3 ≤ 2 * j + l → A j l = 0 :=
    fun A hA j l hw => (hA.eq_zero_or_weight j l).resolve_right hw
  by_cases h₁ : 3 ≤ 2 * q.1 + (1 + p₁)
  · by_cases h₂ : 3 ≤ 2 * q.2 + (1 + p₂)
    · exact crossContract_eq_sum hP.isSmoothKernel hP.isProper
        ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩
        (fun a ha => ⟨(hAs a ha).isDistribution _ _, (hAs a ha).hasProperSupport _ _⟩)
        ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩
        (fun a ha => ⟨(hAs a ha).isDistribution _ _, (hAs a ha).hasProperSupport _ _⟩)
        (h _ _ (seriesRank_lt_of_weight_lt (by simp only; omega)))
        (h _ _ (seriesRank_lt_of_weight_lt (by simp only; omega))) (hw.1.castKernel _)
        (.inr ⟨hw.castKernel _, by omega⟩)
    · rw [hzero A hA h₂, crossContract_zero_right P (hA.isDistribution _ _), Pi.zero_apply]
      refine (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_).symm
      rw [hzero _ (hAs b hb) h₂, crossContract_zero_right P ((hAs a ha).isDistribution _ _),
        Pi.zero_apply, mul_zero]
  · rw [hzero A hA h₁, crossContract_zero_left, Pi.zero_apply]
    refine (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_).symm
    rw [hzero _ (hAs a ha) h₁, crossContract_zero_left, Pi.zero_apply, mul_zero]

/-! ### Cut-off -/

/-- **The cut-off of an interaction**: near a compact set an interaction may be replaced by one
whose coefficients have compact support. -/
theorem exists_compact_interaction (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hA : IsInteraction A) {D : Set M} (hD : IsCompact D) :
    ∃ A' : Series E, IsInteraction A' ∧
      (∀ i k, A' i k ∈ observableTerms E k univ 0 ∧ distSupport (A' i k) ⊆ distSupport (A i k)) ∧
      ∀ (O : Series E), (∀ j l, IsDistribution (O j l) ∧
          distSupport (O j l) ⊆ univ.pi fun _ => D) →
        ∀ (i m : ℕ) (w : Kernel E m), IsSmoothKernel w →
          seriesCross P A' O i m w = seriesCross P A O i m w := by
  have h : ∀ i k, ∃ F' : Functional E k, F' ∈ observableTerms E k univ 0 ∧
      distSupport F' ⊆ distSupport (A i k) ∧ (A i k = 0 → F' = 0) ∧
      ∀ p (hk : k = 1 + p) (l : ℕ) (G : Functional E (1 + l)), IsDistribution G →
        distSupport G ⊆ univ.pi (fun _ => D) → ∀ w : Kernel E (p + l), IsSmoothKernel w →
          crossContract P (castFunctional hk F') G w =
            crossContract P (castFunctional hk (A i k)) G w := by
    intro i k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, zero_mem _, by rw [distSupport_zero]; exact empty_subset _, fun _ => rfl,
        fun p hp => absurd hp (by omega)⟩
    obtain ⟨p, rfl⟩ : ∃ p, k = 1 + p := ⟨k - 1, by omega⟩
    obtain ⟨χ, hχ, hχc, hχs, hχF⟩ := exists_cutoff_crossContract hP hPp
      (hA.isDistribution i (1 + p)) (hA.hasProperSupport i _) hD
    obtain ⟨hF', hsub⟩ := (hA.isDistribution i (1 + p)).cutoff_spec hχ hχc
    refine ⟨mulFunctional χ (A i (1 + p)), ⟨hF', ?_, (hA.isSymmetric i _).mulFunctional hχ hχs,
      (hA.isOfDegree i _).mulFunctional hχ⟩, hsub.trans inter_subset_left,
      fun h0 => funext fun s => by rw [h0]; simp [mulFunctional],
      fun p' hp' l G hG hGD w hw => ?_⟩
    · exact ⟨⋃ j, (fun x : Fin (1 + p) → M => x j) '' tsupport χ, subset_univ _,
        isCompact_iUnion fun j => hχc.image (continuous_apply j),
        fun x hx j _ => mem_iUnion.2 ⟨j, x, (hsub hx).2, rfl⟩⟩
    · obtain rfl : p = p' := by omega
      exact hχF l G hG hGD w hw
  choose A' hA'm hA's hA'0 hA'c using h
  refine ⟨A', ⟨fun i k => (hA'm i k).1, fun i k => (hA'm i k).2.2.1, fun i k => (hA'm i k).2.2.2,
    fun i k => hasProperSupport_of_isCompact (hA'm i k).2.1.isCompact_distSupport,
    fun i => hA'0 i 0 (hA.apply_zero i), fun k hk => hA'0 0 k (hA.apply_of_lt k hk)⟩,
    fun i k => ⟨hA'm i k, hA's i k⟩, fun O hO i m w hw => ?_⟩
  rw [seriesCross_apply, seriesCross_apply]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  exact hA'c q.1 _ p.1.1 rfl p.1.2 _ (hO _ _).1 (hO _ _).2 _ (hw.castKernel _)

end BVTheory
