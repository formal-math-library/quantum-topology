/-
Arnold's algebra and the cohomology ring of configurations of the plane.
-/
import Canon.Lemmas.Braid.Arnold.Generators
import Canon.Lemmas.ConfigurationSpace.ArnoldPresentation

/-!
# From Arnold's algebra to the cohomology of configurations of the plane

The homomorphism that sends the generator of a pair to the class of the difference of the two
points is bijective and carries the products of `d` generators to classes of degree `d`.

## Main results

* `Braid.arnoldClass_eq_pairClass`: the classes are those of the differences.
* `Braid.ArnoldAlgebra.bijective_toCohomology`, `Braid.ArnoldAlgebra.map_span_gen_pow_le`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite DirectSum AlgebraicTopology ConfigurationSpace

namespace Braid

variable {n : ℕ}

/-- Arnold's class of two points is the class of the direction of their difference. -/
theorem arnoldClass_eq_pairClass (i j : Fin n) : arnoldClass i j = pairClass ℤ n i j := by
  rcases eq_or_ne i j with rfl | h
  · rw [pairClass_self]
    exact dif_pos rfl
  · rw [pairClass_of_ne ℤ n h, arnoldClass, dif_neg h, puncturedPlaneClass_eq,
      ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    rfl

namespace ArnoldAlgebra

/-- The class of an unordered pair. -/
def symClass (p : {p : Sym2 (Fin n) // ¬ p.IsDiag}) : singularCohomologyB ℤ (Tuples n) ℤ 1 :=
  Sym2.lift ⟨pairClass ℤ n, pairClass_comm ℤ n⟩ p.1

/-- The combinations of pairs as classes of degree one. -/
def toDegreeOne (n : ℕ) :
    ({p : Sym2 (Fin n) // ¬ p.IsDiag} →₀ ℤ) →ₗ[ℤ] ⨁ m, singularCohomologyB ℤ (Tuples n) ℤ m :=
  (DirectSum.lof ℤ ℕ (fun m => singularCohomologyB ℤ (Tuples n) ℤ m) 1).comp
    (Finsupp.linearCombination ℤ symClass)

/-- The classes of combinations of pairs square to zero. -/
theorem toDegreeOne_sq (v : {p : Sym2 (Fin n) // ¬ p.IsDiag} →₀ ℤ) :
    toDegreeOne n v * toDegreeOne n v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero]
    exact eq_neg_iff_add_eq_zero.1 (ofDegreeOne_mul_comm ℤ _ _)
  | single p c =>
    rw [show Finsupp.single p c = c • Finsupp.single p (1 : ℤ) by simp, map_smul,
      smul_mul_smul_comm]
    obtain ⟨⟨i, j⟩, hp⟩ := Sym2.mk_surjective p.1
    have e : toDegreeOne n (Finsupp.single p 1) = ofDegreeOne ℤ (pairClass ℤ n i j) := by
      simp [toDegreeOne, symClass, ← hp, DirectSum.lof_eq_of]
    rw [e, pairClass_mul_self, smul_zero]

/-- The value on the element of a pair. -/
theorem lift_toDegreeOne_arnoldExterior (i j : Fin n) :
    ExteriorAlgebra.lift ℤ ⟨toDegreeOne n, toDegreeOne_sq⟩ (arnoldExterior i j) =
      ofDegreeOne ℤ (pairClass ℤ n i j) := by
  rcases eq_or_ne i j with rfl | h
  · rw [arnoldExterior_diag, map_zero, pairClass_self, ofDegreeOne, map_zero]
  · rw [arnoldExterior, dif_neg h, ExteriorAlgebra.lift_ι_apply]
    simp [toDegreeOne, symClass, DirectSum.lof_eq_of]

/-- The homomorphism to the cohomology ring of the configurations. -/
def toCohomology (n : ℕ) :
    ArnoldAlgebra n →ₐ[ℤ] ⨁ m, singularCohomologyB ℤ (Tuples n) ℤ m :=
  RingQuot.liftAlgHom ℤ ⟨ExteriorAlgebra.lift ℤ ⟨toDegreeOne n, toDegreeOne_sq⟩, fun x y h => by
    obtain ⟨i, j, k, -, -, -⟩ := h
    simp only [map_add, map_mul, map_zero, lift_toDegreeOne_arnoldExterior]
    exact (isArnoldFamily_pairClass ℤ n).arnold i j k⟩

/-- The value on a generator. -/
theorem toCohomology_gen (i j : Fin n) :
    toCohomology n (gen i j) = ofDegreeOne ℤ (pairClass ℤ n i j) := by
  rw [gen, toCohomology, RingQuot.liftAlgHom_mkAlgHom_apply, lift_toDegreeOne_arnoldExterior]

/-- **Arnold's algebra is the cohomology ring.** -/
theorem bijective_toCohomology (n : ℕ) : Function.Bijective (toCohomology n) :=
  bijective_of_isArnoldFamily ℤ gen_isArnoldFamily adjoin_range_gen _ toCohomology_gen

/-- Products of `d` generators have classes of degree `d`. -/
theorem map_span_gen_pow_le (d : ℕ) :
    (Submodule.span ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) ^ d).map
        (toCohomology n).toLinearMap ≤
      LinearMap.range (DirectSum.lof ℤ ℕ (fun m => singularCohomologyB ℤ (Tuples n) ℤ m) d) := by
  induction d with
  | zero =>
    rw [Submodule.pow_zero]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    refine ⟨r • (GradedMonoid.GOne.one : singularCohomologyB ℤ (Tuples n) ℤ 0), ?_⟩
    rw [map_smul, DirectSum.lof_eq_of]
    exact (Algebra.algebraMap_eq_smul_one r).symm.trans (AlgHom.commutes _ r).symm
  | succ d ih =>
    rw [Submodule.pow_succ]
    refine Submodule.map_le_iff_le_comap.2 (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨a, ha⟩ := ih ⟨x, hx, rfl⟩
    have hone : Submodule.span ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) ≤
        Submodule.comap (toCohomology n).toLinearMap
          (LinearMap.range
            (DirectSum.lof ℤ ℕ (fun m => singularCohomologyB ℤ (Tuples n) ℤ m) 1)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ⟨pairClass ℤ n i j, (toCohomology_gen i j).symm⟩
    obtain ⟨b, hb⟩ := hone hy
    refine ⟨cupProductB (LinearMap.mul ℤ ℤ) a b, ?_⟩
    show _ = toCohomology n (x * y)
    rw [map_mul]
    refine Eq.trans ?_ (congrArg₂ (· * ·) ha hb)
    exact (DirectSum.of_mul_of a b).symm

/-- The products of generators, sorted by their number, span Arnold's algebra. -/
theorem iSup_span_gen_pow (n : ℕ) :
    ⨆ d : ℕ, Submodule.span ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) ^ d = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) := by
    rw [adjoin_range_gen]; exact Algebra.mem_top
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  refine Submodule.span_le.2 (fun y hy => ?_) hx
  induction hy using Submonoid.closure_induction with
  | mem z hz =>
    exact Submodule.mem_iSup_of_mem 1 (by rw [Submodule.pow_one]; exact Submodule.subset_span hz)
  | one =>
    exact Submodule.mem_iSup_of_mem 0
      (by rw [Submodule.pow_zero]; exact Submodule.one_le.1 le_rfl)
  | mul a b _ _ ha hb =>
    have hab := Submodule.mul_mem_mul ha hb
    rw [Submodule.iSup_mul] at hab
    refine SetLike.le_def.1 (iSup_le fun i => ?_) hab
    rw [Submodule.mul_iSup]
    refine iSup_le fun j => le_trans (le_of_eq ?_)
      (le_iSup (fun d : ℕ => Submodule.span ℤ (Set.range fun p : Fin n × Fin n =>
        gen p.1 p.2) ^ d) (i + j))
    rcases j with _ | j
    · refine le_antisymm (Submodule.mul_le.2 fun a ha b hb => ?_) fun a ha => ?_
      · obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (Submodule.pow_zero (M := Submodule.span ℤ
          (Set.range fun p : Fin n × Fin n => gen p.1 p.2)) ▸ hb)
        rw [← Algebra.commutes, ← Algebra.smul_def]
        exact Submodule.smul_mem _ r ha
      · rw [← _root_.mul_one a]
        exact Submodule.mul_mem_mul ha (by rw [Submodule.pow_zero]; exact Submodule.one_le.1 le_rfl)
    · exact (Submodule.pow_add _ (Nat.succ_ne_zero j)).symm

/-- The products of `d` generators are carried onto the classes of degree `d`. -/
theorem map_span_gen_pow (d : ℕ) :
    (Submodule.span ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) ^ d).map
        (toCohomology n).toLinearMap =
      LinearMap.range (DirectSum.lof ℤ ℕ (fun m => singularCohomologyB ℤ (Tuples n) ℤ m) d) := by
  refine le_antisymm (map_span_gen_pow_le d) ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨x, hx⟩ := (bijective_toCohomology n).2 (DirectSum.lof ℤ ℕ _ d c)
  have hmem : x ∈ ⨆ e : ℕ,
      Submodule.span ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) ^ e := by
    rw [iSup_span_gen_pow]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1 hmem
  refine ⟨f d, hf d, ?_⟩
  have hr : ∀ e, ∃ a, DirectSum.lof ℤ ℕ (fun m => singularCohomologyB ℤ (Tuples n) ℤ m) e a =
      toCohomology n (f e) := fun e => map_span_gen_pow_le e ⟨_, hf e, rfl⟩
  choose a ha using hr
  have hc := congrArg (DirectSum.component ℤ ℕ (fun m => singularCohomologyB ℤ (Tuples n) ℤ m) d) hx
  rw [map_finsuppSum, Finsupp.sum, map_sum, DirectSum.component.lof_self] at hc
  rw [Finset.sum_congr rfl fun e _ => by rw [← ha e, DirectSum.component.of]] at hc
  show toCohomology n (f d) = _
  rw [← ha d]
  refine congrArg _ (Eq.trans ?_ hc)
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single d (fun e _ he => dif_neg he) (fun h => absurd hd h), dif_pos rfl]
  · rw [Finset.sum_eq_zero fun e he => dif_neg fun h : e = d => hd (h ▸ he)]
    have h0 := ha d
    rw [Finsupp.notMem_support_iff.1 hd, map_zero] at h0
    exact DirectSum.of_injective d (h0.trans (map_zero _).symm)

/-- Arnold's algebra is graded by the number of generators in a product. -/
theorem isInternal_span_gen_pow (n : ℕ) :
    DirectSum.IsInternal (fun d : ℕ =>
      Submodule.span ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) ^ d) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, iSup_span_gen_pow n⟩
  refine iSupIndep_of_dfinsupp_lsum_injective _ fun u v huv => ?_
  refine DFinsupp.ext fun d => Subtype.ext ((bijective_toCohomology n).1 ?_)
  have key : ∀ w : Π₀ e : ℕ, (Submodule.span ℤ
      (Set.range fun p : Fin n × Fin n => gen p.1 p.2) ^ e : Submodule ℤ (ArnoldAlgebra n)),
      toCohomology n (w d) = DirectSum.lof ℤ ℕ (fun m => singularCohomologyB ℤ (Tuples n) ℤ m) d
        (DirectSum.component ℤ ℕ _ d (toCohomology n
          (DFinsupp.lsum ℕ (fun e => Submodule.subtype _) w))) := by
    intro w
    induction w using DFinsupp.induction with
    | h0 => simp
    | ha e y w _ _ ih =>
      simp only [DFinsupp.add_apply, Submodule.coe_add, map_add, ih, DFinsupp.lsum_single,
        Submodule.subtype_apply]
      congr 1
      obtain ⟨a, ha⟩ := map_span_gen_pow_le e ⟨_, y.2, rfl⟩
      rcases eq_or_ne e d with rfl | he
      · rw [DFinsupp.single_eq_same, show toCohomology n (y : ArnoldAlgebra n) = _ from ha.symm,
          DirectSum.component.lof_self]
      · rw [DFinsupp.single_eq_of_ne he.symm, show toCohomology n (y : ArnoldAlgebra n) =
            _ from ha.symm,
          DirectSum.component.of, dif_neg he]
        simp
  rw [key u, key v]
  rw [huv]

end ArnoldAlgebra

end Braid
