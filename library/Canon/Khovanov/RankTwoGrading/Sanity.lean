/-
Tests for the gradings of the universal rank two system.
-/
import Canon.Khovanov.RankTwoGrading
import Canon.Lemmas.GradedModule.Free

/-!
# Tests for the gradings of the universal rank two system

The degrees of `h`, `t`, `1` and `X`, which determine the gradings, multiplicativity, the degree of
the counit, and the decomposition of `A` into its homogeneous parts.
-/

namespace KhovanovB

namespace RankTwoGradingSanity

open MvPolynomial QuadraticAlgebra

/-- Value. The variable `h` has degree `2` and `t` degree `4`. -/
theorem variables_mem :
    universalH ∈ universalGrading 2 ∧ universalT ∈ universalGrading 4 :=
  ⟨isWeightedHomogeneous_X ℤ _ _, isWeightedHomogeneous_X ℤ _ _⟩

/-- Non-example. The variable `h` is not of degree `4`, and `t` not of degree `2`. -/
theorem variables_not_mem :
    universalH ∉ universalGrading 4 ∧ universalT ∉ universalGrading 2 := by
  constructor <;> intro e
  · exact absurd (IsWeightedHomogeneous.inj_right (X_ne_zero 0) e
      (isWeightedHomogeneous_X ℤ _ _)) (by decide)
  · exact absurd (IsWeightedHomogeneous.inj_right (X_ne_zero 1) e
      (isWeightedHomogeneous_X ℤ _ _)) (by decide)

/-- Property. There is no other grading of the ring `ℤ[h, t]` in which `h` has degree `2` and `t`
degree `4`. -/
theorem eq_universalGrading (𝒜 : ℤ → Submodule ℤ (MvPolynomial (Fin 2) ℤ)) [GradedAlgebra 𝒜]
    (h : universalH ∈ 𝒜 2) (t : universalT ∈ 𝒜 4) : universalGrading = 𝒜 := by
  refine ((DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep.le_iff_eq_of_iSup_eq_top
    (DirectSum.Decomposition.isInternal universalGrading).submodule_iSup_eq_top).1 fun n p hp => ?_
  rw [p.as_sum]
  refine sum_mem fun d hd => ?_
  rw [monomial_eq, ← smul_eq_C_mul, ← hp (mem_support_iff.1 hd), Finsupp.weight_apply,
    d.prod_fintype _ fun _ => pow_zero _, d.sum_fintype _ (by simp),
    Fin.prod_univ_two, Fin.sum_univ_two]
  exact Submodule.smul_mem _ _
    (SetLike.mul_mem_graded (SetLike.pow_mem_graded _ h) (SetLike.pow_mem_graded _ t))

/-- Value. In `A` the unit has degree `0` and `X` degree `2`, and `X` is not of degree `0`. -/
theorem one_omega_mem :
    (1 : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH) ∈
        universalAlgebraGrading 0 ∧
      (⟨0, 1⟩ : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH) ∈
        universalAlgebraGrading 2 ∧
      (⟨0, 1⟩ : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH) ∉
        universalAlgebraGrading 0 := by
  refine ⟨⟨isWeightedHomogeneous_one ℤ _, zero_mem _⟩,
    ⟨zero_mem _, isWeightedHomogeneous_one ℤ _⟩, fun e => ?_⟩
  exact absurd (IsWeightedHomogeneous.inj_right one_ne_zero e.2 (isWeightedHomogeneous_one ℤ _))
    (by decide)

/-- Property. A product of homogeneous elements of `A` has the sum of their degrees, so the
relation `X² = hX + t` is homogeneous. -/
theorem mul_mem {m n : ℤ}
    {a b : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH}
    (ha : a ∈ universalAlgebraGrading m) (hb : b ∈ universalAlgebraGrading n) :
    a * b ∈ universalAlgebraGrading (m + n) := by
  have key : ∀ {i j k : ℤ} {p q : MvPolynomial (Fin 2) ℤ}, p ∈ universalGrading i →
      q ∈ universalGrading j → i + j = k → p * q ∈ universalGrading k :=
    fun hp hq e => e ▸ SetLike.mul_mem_graded hp hq
  constructor
  · rw [re_mul]
    exact add_mem (key ha.1 hb.1 rfl) (key (key variables_mem.2 ha.2 rfl) hb.2 (by ring))
  · rw [im_mul]
    exact add_mem (add_mem (key ha.1 hb.2 (by ring)) (key ha.2 hb.1 (by ring)))
      (key (key variables_mem.1 ha.2 rfl) hb.2 (by ring))

/-- Property. The ground ring has the same degrees in `A` as in `ℤ[h, t]`. -/
theorem algebraMap_mem_iff {n : ℤ} {p : MvPolynomial (Fin 2) ℤ} :
    algebraMap _ (QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH) p ∈
      universalAlgebraGrading n ↔ p ∈ universalGrading n :=
  ⟨fun h => h.1, fun h => ⟨h, zero_mem _⟩⟩

/-- Property. The counit of the universal system lowers degrees by two. -/
theorem rankTwoCounit_mem {n : ℤ}
    {a : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH}
    (ha : a ∈ universalAlgebraGrading n) :
    rankTwoCounit universalH universalT a ∈ universalGrading (n - 2) :=
  ha.2

/-- Property. `A` is the internal direct sum of its homogeneous parts. -/
theorem isInternal_universalAlgebraGrading :
    DirectSum.IsInternal universalAlgebraGrading := by
  classical
  have hi := GradedModuleCatB.isInternal_freeDeg universalGrading ![(0 : ℤ), 2]
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  let e : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH →+
      (Fin 2 → MvPolynomial (Fin 2) ℤ) :=
    { toFun := fun a => ![a.re, a.im]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := fun a b => by ext i; fin_cases i <;> simp }
  have he : ∀ n a, e a ∈ GradedModuleCatB.freeDeg universalGrading ![(0 : ℤ), 2] n ↔
      a ∈ universalAlgebraGrading n := by
    intro n a
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp [e] at h0 h1
      exact ⟨h0, h1⟩
    · intro h i
      fin_cases i <;> simp [e, h.1, h.2]
  constructor
  · intro n
    rw [Submodule.disjoint_def]
    intro a ha hs
    have hd := (DirectSum.IsInternal.addSubgroup_iSupIndep hi) n
    rw [AddSubgroup.disjoint_def] at hd
    have hs' : e a ∈ ⨆ (k) (_ : k ≠ n), GradedModuleCatB.freeDeg universalGrading ![(0 : ℤ), 2] k := by
      refine Submodule.iSup_induction' _
        (motive := fun x _ => e x ∈
          ⨆ (k) (_ : k ≠ n), GradedModuleCatB.freeDeg universalGrading ![(0 : ℤ), 2] k)
        (fun k x hx => ?_) ?_ (fun x y _ _ hx hy => ?_) hs
      · by_cases hk : k = n
        · simp [hk] at hx
          simp [hx]
        · simp [hk] at hx
          exact AddSubgroup.mem_iSup_of_mem k (AddSubgroup.mem_iSup_of_mem hk ((he k x).2 hx))
      · simp
      · simpa using add_mem hx hy
    have h0 := hd ((he n a).2 ha) hs'
    exact QuadraticAlgebra.ext (by simpa [e] using congrFun h0 0)
      (by simpa [e] using congrFun h0 1)
  · refine eq_top_iff.2 fun a _ => ?_
    have ha : a = algebraMap _ _ a.re + (⟨0, a.im⟩ :
        QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH) := by
      ext <;> simp [algebraMap_eq]
    rw [ha]
    refine add_mem ?_ ?_
    · let f : MvPolynomial (Fin 2) ℤ →ₗ[ℤ]
          QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH :=
        (AddMonoidHom.toIntLinearMap (algebraMap _ _).toAddMonoidHom)
      show f a.re ∈ _
      have : ⊤ ≤ (⨆ n, universalAlgebraGrading n).comap f := by
        rw [← (DirectSum.Decomposition.isInternal universalGrading).submodule_iSup_eq_top]
        exact iSup_le fun k p hp => Submodule.mem_iSup_of_mem k
          (show f p ∈ _ from ⟨hp, zero_mem _⟩)
      exact this Submodule.mem_top
    · let f : MvPolynomial (Fin 2) ℤ →ₗ[ℤ]
          QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH :=
        AddMonoidHom.toIntLinearMap
          { toFun := fun p => ⟨0, p⟩, map_zero' := rfl, map_add' := fun p q => by ext <;> simp }
      show f a.im ∈ _
      have : ⊤ ≤ (⨆ n, universalAlgebraGrading n).comap f := by
        rw [← (DirectSum.Decomposition.isInternal universalGrading).submodule_iSup_eq_top]
        exact iSup_le fun k p hp => Submodule.mem_iSup_of_mem (k + 2)
          (show f p ∈ _ from ⟨zero_mem _, by
            show p ∈ universalGrading (k + 2 - 2)
            rwa [add_sub_cancel_right]⟩)
      exact this Submodule.mem_top

end RankTwoGradingSanity

end KhovanovB
