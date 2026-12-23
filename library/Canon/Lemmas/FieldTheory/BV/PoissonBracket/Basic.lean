/-
The bracket with an observable as the coderivation of its Hamiltonian field.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Coderivation
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.HamiltonianField

/-!
# The bracket as a coderivation

The bracket with an observable of degree `p` with smooth first derivative is the coderivation of
its Hamiltonian field.  It therefore takes observables of degree `q` to observables of degree
`p + q + 1`, supported in the union of the two supports, and it is linear in both arguments.

## Main results

* `BVTheory.LInfinityTheory.poissonBracket_eq_coderivation`
* `BVTheory.LInfinityTheory.poissonBracket_mem`
* `BVTheory.LInfinityTheory.poissonBracket_add_left`,
  `BVTheory.LInfinityTheory.poissonBracket_smul_left`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

namespace LInfinityTheory

variable {T : LInfinityTheory n M} {U V : Set M} {p q : ℤ} {A A' B : Jet T.bundle}

/-- The bracket is linear in its second argument. -/
theorem poissonBracket_add_right (A B B' : Jet T.bundle) :
    T.poissonBracket A (B + B') = T.poissonBracket A B + T.poissonBracket A B' :=
  funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp only [poissonBracket, Pi.add_apply, onSmooth_apply _ hw, bracketId, crossId,
        castFunctional, Pi.neg_apply, Finset.sum_apply, Finset.sum_add_distrib, neg_add]
    · simp [poissonBracket, onSmooth_of_not _ hw]

/-- The bracket commutes with scalars in its second argument. -/
theorem poissonBracket_smul_right (c : ℝ) (A B : Jet T.bundle) :
    T.poissonBracket A (c • B) = c • T.poissonBracket A B :=
  funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp [poissonBracket, onSmooth_apply _ hw, bracketId, crossId, castFunctional,
        Finset.mul_sum]
    · simp [poissonBracket, onSmooth_of_not _ hw]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]

/-- One term of the bracket is one of the coderivation of the field. -/
theorem crossId_eq_coderivationArray (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) {k l m : ℕ} (h : k + l = m)
    (G : Functional T.bundle (1 + l)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    {w : Kernel T.bundle m} (hw : IsSmoothKernel w) :
    castFunctional h (crossId T.density T.coevaluation (A (1 + k)) G) w =
      -∑ π ∈ shuffles k l,
        G (coderivationArray (p + 1) (T.hamiltonianField p A k) h π w) := by
  subst h
  simp only [castFunctional, crossId, castKernel_rfl, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hH := isInsertion_hamiltonianField hA hA2 k
  have hX : IsSmoothKernel (coderivationArray (p + 1) (T.hamiltonianField p A k) rfl π w) :=
    hH.isSmoothKernel_applyFirst (((hw.degreeTwist _).castKernel _).reindex π)
  rw [show -G (coderivationArray (p + 1) (T.hamiltonianField p A k) rfl π w) =
      G ((-1 : ℝ) • coderivationArray (p + 1) (T.hamiltonianField p A k) rfl π w) by
    rw [hG.map_smul _ _ ((isAdmissible_iff hGc).2 hX), neg_one_mul]]
  refine congrArg G (funext fun y => funext fun γ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, coderivationArray, castKernel_rfl, applyFirst_eq,
    hamiltonianField, neg_one_mul, neg_neg]
  set z := y (Fin.castAdd l 0)
  set c' := γ (Fin.castAdd l 0)
  set r := γ ∘ Fin.natAdd 1
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : T.bundle.degree c + T.bundle.degree c' = 1
  swap
  · simp [T.coevaluation_eq_zero z hc]
  obtain ⟨hd, hdC, -, hdd⟩ := (isFirstDerivative_firstDerivative hA2 k).mem_observableTerms
    T.isSmoothPositiveDensity (hA.coeff (1 + k)) z c
  rw [← mul_assoc, mul_comm _ (T.coevaluation z c c'), mul_assoc]
  refine congrArg (_ * ·) ?_
  have hu := (hw.reindex π).firstSlice (y ∘ Fin.natAdd 1) r
  have hs : IsSmoothKernel (fun x α => (-1 : ℝ) ^ (1 + T.bundle.degree c' + T.bundle.degree c' *
      T.bundle.wordDegree r + T.bundle.wordDegree α * T.bundle.wordDegree r) *
      reindex π w (Fin.append x (y ∘ Fin.natAdd 1)) (Fin.append α r) : Kernel T.bundle k) :=
    contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hu α)
  have ht := ((hw.degreeTwist (p + 1)).reindex π).firstSlice (y ∘ Fin.natAdd 1) r
  rw [← hd.map_smul _ _ ((isAdmissible_iff hdC.isCompact_distSupport).2 ht)]
  refine hdd.apply_congr hd hdC.isCompact_distSupport hs (ht.const_smul _) fun x α hα => ?_
  simp only [Pi.smul_apply, smul_eq_mul, firstSlice, reindex, degreeTwist, wordDegree_comp_perm,
    wordDegree_append]
  rw [show (-1 : ℝ) ^ (1 + T.bundle.degree c' + T.bundle.degree c' * T.bundle.wordDegree r +
      T.bundle.wordDegree α * T.bundle.wordDegree r) = (-1 : ℝ) ^ (p * T.bundle.degree c) *
        (-1 : ℝ) ^ ((p + 1) * (T.bundle.wordDegree α + T.bundle.wordDegree r)) from ?_]
  · ring
  rw [neg_one_zpow_mul, show T.bundle.degree c' = 1 - T.bundle.degree c by omega,
    show T.bundle.wordDegree α = -p - T.bundle.degree c by omega]
  refine neg_one_zpow_congr ?_
  push_cast
  generalize (p : ZMod 2) = a
  generalize (T.bundle.degree c : ZMod 2) = b
  generalize (T.bundle.wordDegree r : ZMod 2) = e
  revert a b e
  decide

/-- **The bracket with `A` is the coderivation of the Hamiltonian field of `A`.** -/
theorem poissonBracket_eq_coderivation (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B) :
    T.poissonBracket A B = coderivation (p + 1) (T.hamiltonianField p A) B := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [poissonBracket, coderivation, onSmooth_of_not _ hw]
  rw [poissonBracket, onSmooth_apply _ hw, bracketId, Pi.neg_apply, Finset.sum_apply,
    coderivation_apply _ _ hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [crossId_eq_coderivationArray hA hA2 (Finset.mem_antidiagonal.mp r.2) _ (hB.isDistribution _)
    (hB.hasCompactSupportIn _).isCompact_distSupport hw, neg_neg]

/-- The supports of the field are compact in the set of the observable. -/
theorem exists_compact_hamiltonianField (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (k : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ ∀ z c, distSupport (evalFunctional (T.hamiltonianField p A k) z c) ⊆
      univ.pi fun _ => insert z C := by
  obtain ⟨C, hCU, hC, hAC⟩ := hA.hasCompactSupportIn (1 + k)
  exact ⟨C, hCU, hC, fun z c => (distSupport_hamiltonianField_subset hA hA2 hC hAC z c).trans
    (pi_mono fun _ _ => subset_insert z C)⟩

/-- **The bracket has degree one**: it takes observables to observables on the union. -/
theorem poissonBracket_mem (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B) :
    IsClassicalObservable (U ∪ V) (p + q + 1) (T.poissonBracket A B) := by
  rw [poissonBracket_eq_coderivation hA hA2 hB, show p + q + 1 = q + (p + 1) by ring]
  refine coderivation_mem (isInsertion_hamiltonianField hA hA2) (fun k => ?_)
    (isClassicalObservable_of_coeff fun j => observableTerms_mono subset_union_right (hB.coeff j))
  obtain ⟨C, hCU, hC, h⟩ := exists_compact_hamiltonianField hA hA2 k
  exact ⟨C, hCU.trans subset_union_left, hC, h⟩

/-- The derivative of a sum is the sum of the derivatives. -/
theorem firstDerivative_add (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hA' : IsClassicalObservable U p A')
    (hA2' : HasSmoothFirstDerivative T.density A') (k : ℕ) :
    firstDerivative T.density (A (1 + k) + A' (1 + k)) =
      firstDerivative T.density (A (1 + k)) + firstDerivative T.density (A' (1 + k)) := by
  obtain ⟨hd, ⟨C, -, hC, hFC⟩, -, -⟩ :=
    Submodule.add_mem _ (hA.coeff (1 + k)) (hA'.coeff (1 + k))
  exact ((isFirstDerivative_firstDerivative hA2 k).add T.isSmoothPositiveDensity (hA.coeff _)
    (hA'.coeff _) (isFirstDerivative_firstDerivative hA2' k)).firstDerivative_eq hC hFC
      T.isSmoothPositiveDensity hd

/-- **The bracket is additive in its first argument.** -/
theorem poissonBracket_add_left (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hA' : IsClassicalObservable U p A')
    (hA2' : HasSmoothFirstDerivative T.density A') (hB : IsClassicalObservable V q B) :
    T.poissonBracket (A + A') B = T.poissonBracket A B + T.poissonBracket A' B := by
  have hS : IsClassicalObservable U p (A + A') :=
    isClassicalObservable_of_coeff fun j => Submodule.add_mem _ (hA.coeff j) (hA'.coeff j)
  have hS2 : HasSmoothFirstDerivative T.density (A + A') := fun k =>
    ⟨_, (isFirstDerivative_firstDerivative hA2 k).add T.isSmoothPositiveDensity (hA.coeff _)
      (hA'.coeff _) (isFirstDerivative_firstDerivative hA2' k)⟩
  rw [poissonBracket_eq_coderivation hS hS2 hB, poissonBracket_eq_coderivation hA hA2 hB,
    poissonBracket_eq_coderivation hA' hA2' hB]
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, onSmooth_of_not _ hw]
  simp only [Pi.add_apply, coderivation_apply _ _ hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun π _ => ?_
  have hs : ∀ {X : Jet T.bundle}, IsClassicalObservable U p X →
      HasSmoothFirstDerivative T.density X → IsSmoothKernel (coderivationArray (p + 1)
        (T.hamiltonianField p X r.1.1) (Finset.mem_antidiagonal.mp r.2) π w) := fun hX hX2 =>
    (isInsertion_hamiltonianField hX hX2 _).isSmoothKernel_applyFirst
      (((hw.degreeTwist _).castKernel _).reindex π)
  rw [← (hB.isDistribution _).map_add _ _
    ((isAdmissible_iff (hB.hasCompactSupportIn _).isCompact_distSupport).2 (hs hA hA2))
    ((isAdmissible_iff (hB.hasCompactSupportIn _).isCompact_distSupport).2 (hs hA' hA2'))]
  refine congrArg (B _) (funext fun y => funext fun γ => ?_)
  simp only [coderivationArray, Pi.add_apply, applyFirst_eq, hamiltonianField,
    ← neg_add, ← Finset.sum_add_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun c _ => by
    simp only [firstDerivative_add hA hA2 hA' hA2', Pi.add_apply]
    ring)

/-- **The bracket commutes with scalars in its first argument.** -/
theorem poissonBracket_smul_left (a : ℝ) (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B) :
    T.poissonBracket (a • A) B = a • T.poissonBracket A B := by
  have hd : ∀ k, firstDerivative T.density (a • A (1 + k)) =
      a • firstDerivative T.density (A (1 + k)) := fun k => by
    obtain ⟨hd, ⟨C, -, hC, hFC⟩, -, -⟩ := Submodule.smul_mem _ a (hA.coeff (1 + k))
    exact ((isFirstDerivative_firstDerivative hA2 k).const_smul T.isSmoothPositiveDensity
      (hA.coeff _) a).firstDerivative_eq hC hFC T.isSmoothPositiveDensity hd
  have hS : IsClassicalObservable U p (a • A) :=
    isClassicalObservable_of_coeff fun j => Submodule.smul_mem _ a (hA.coeff j)
  have hS2 : HasSmoothFirstDerivative T.density (a • A) := fun k =>
    ⟨_, (isFirstDerivative_firstDerivative hA2 k).const_smul T.isSmoothPositiveDensity
      (hA.coeff _) a⟩
  rw [poissonBracket_eq_coderivation hS hS2 hB, poissonBracket_eq_coderivation hA hA2 hB]
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, onSmooth_of_not _ hw]
  simp only [Pi.smul_apply, smul_eq_mul, coderivation_apply _ _ hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun π _ => ?_
  refine Eq.trans (congrArg (B _) (funext fun y => funext fun γ => ?_))
    ((hB.isDistribution _).map_smul a _
      ((isAdmissible_iff (hB.hasCompactSupportIn _).isCompact_distSupport).2
        ((isInsertion_hamiltonianField hA hA2 _).isSmoothKernel_applyFirst
          (((hw.degreeTwist _).castKernel _).reindex π))))
  simp only [coderivationArray, Pi.smul_apply, smul_eq_mul, applyFirst_eq, hamiltonianField,
    mul_neg, Finset.mul_sum, hd]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun c _ => by ring)

end LInfinityTheory

end BVTheory
