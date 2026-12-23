/-
Relative singular chains with coefficients in a ring, in the two parts of the library.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeCohomologyOne
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedCap

/-!
# Relative singular chains in the two parts of the library

A chain with coefficients on maps of the standard simplex gives a relative chain of the space
modulo a subset `B`. The map so defined is onto, commutes with boundaries, and kills exactly the
chains in `B`; so relative classes are read off chains. Cochains compare by the same reading.

## Main definitions

* `AlgebraicTopology.relativeChainOfOther`: the relative chain of a chain on maps.

## Main results

* `AlgebraicTopology.relativeChainOfOther_eq_zero_iff`: its kernel.
* `AlgebraicTopology.cycleClass_relativeChainOfOther_eq_iff`: equality of classes on chains.
-/

open CategoryTheory Simplicial Opposite Finsupp

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] (R : Type) [CommRing R] (B : Set X) {n : ℕ}

/-- A simplex of a space as one of its whole subset. -/
private def wholeSimplex (σ : Canon.SingularSimplex X n) :
    C(stdSimplex ℝ (Fin (n + 1)), (Set.univ : Set X)) :=
  ⟨fun t => ⟨σ t, trivial⟩, σ.continuous.subtype_mk _⟩

/-- The chain of the whole subset of a chain on maps. -/
private def wholeChain (n : ℕ) :
    Canon.TwistedChains X R n →ₗ[R] (singularChainComplexB R (Set.univ : Set X)).X n :=
  linearCombination R fun σ => singularChainComplexB.ofSimplex R n (wholeSimplex σ)

/-- The relative chain modulo `B` of a chain on maps of the standard simplex. -/
def relativeChainOfOther (n : ℕ) : Canon.TwistedChains X R n →ₗ[R]
    (relativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)).X n :=
  linearCombination R fun σ =>
    ((toRelativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)).f n).hom
      (singularChainComplexB.ofSimplex R n
        ⟨fun t => ⟨σ t, trivial⟩, σ.continuous.subtype_mk _⟩)

/-- A single weighted simplex goes to that multiple of the class of the same simplex in the whole
space. -/
theorem relativeChainOfOther_single (σ : Canon.SingularSimplex X n) (a : R) :
    relativeChainOfOther R B n (single σ a) = a •
      ((toRelativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)).f n).hom
        (singularChainComplexB.ofSimplex R n
          ⟨fun t => ⟨σ t, trivial⟩, σ.continuous.subtype_mk _⟩) :=
  linearCombination_single R a σ

/-- The relative chain is the class modulo `B` of the chain of the whole subset. -/
private theorem relativeChainOfOther_eq (c : Canon.TwistedChains X R n) :
    relativeChainOfOther R B n c =
      ((toRelativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)).f n).hom
        (wholeChain R n c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single σ a =>
    rw [relativeChainOfOther_single, wholeChain, linearCombination_single, map_smul]
    rfl

/-- Every relative chain comes from a chain on maps. -/
theorem relativeChainOfOther_surjective :
    Function.Surjective (relativeChainOfOther R B n) := fun y => by
  obtain ⟨e, rfl⟩ := toRelativeChainComplex_f_surjective Set.univ B (Set.subset_univ _) n R y
  refine ⟨(singularChainLinearEquivFinsupp R (Set.univ : Set X) n e).sum fun s r =>
    single (⟨fun t => ((TopCat.toSSetObjEquiv _ (op ⦋n⦌) s) t).1,
      continuous_subtype_val.comp (TopCat.toSSetObjEquiv _ (op ⦋n⦌) s).continuous⟩ :
        Canon.SingularSimplex X n) r, ?_⟩
  conv_rhs => rw [singularChain_eq_sum_smul_ofSimplex R n e]
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [relativeChainOfOther_single, map_smul]
  rfl

/-- The chains sent to zero are those lying in `B`. -/
theorem relativeChainOfOther_eq_zero_iff (c : Canon.TwistedChains X R n) :
    relativeChainOfOther R B n c = 0 ↔ c ∈ Canon.twistedWithin R B n := by
  classical
  constructor
  · intro h σ hσ
    have hk : wholeChain R n c ∈ LinearMap.ker
        ((toRelativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)).f n).hom := by
      rw [LinearMap.mem_ker, ← relativeChainOfOther_eq, h]
    rw [← range_inclusionChainMap_f] at hk
    obtain ⟨b, hb⟩ := hk
    let e : Canon.SingularSimplex X n → (TopCat.toSSet.obj (TopCat.of (Set.univ : Set X))) _⦋n⦌ :=
      fun τ => (TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm (wholeSimplex τ)
    have he : Function.Injective e := fun τ τ' h' => ContinuousMap.ext fun t =>
      congrArg (fun g : C(stdSimplex ℝ (Fin (n + 1)), (Set.univ : Set X)) => (g t).1)
        ((Equiv.injective _) h')
    have hmap : singularChainLinearEquivFinsupp R (Set.univ : Set X) n (wholeChain R n c) =
        mapDomain e c := by
      conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum, Finsupp.mapDomain_finsetSum]
      rw [wholeChain, linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, singularChainLinearEquivFinsupp_ofSimplex, mapDomain_single, smul_single,
        smul_eq_mul, mul_one]
    rintro _ ⟨t, rfl⟩
    have hsupp : e σ ∈ (singularChainLinearEquivFinsupp R (Set.univ : Set X) n
        (((inclusionChainMap R Set.univ B (Set.subset_univ _)).f n).hom b)).support := by
      rw [hb, hmap, mapDomain_support_of_injective he]
      exact Finset.mem_image_of_mem e hσ
    have hB := forall_mem_of_mem_support_inclusionChainMap R n Set.univ B (Set.subset_univ _) b
      (e σ) hsupp t
    simp only [e, Equiv.apply_symm_apply] at hB
    exact hB
  · intro hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [relativeChainOfOther_single]
    let b : C(stdSimplex ℝ (Fin (n + 1)), B) :=
      ⟨fun t => ⟨σ t, hc hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    have h := congrArg (fun φ => (φ.f n).hom (singularChainComplexB.ofSimplex R n b))
      (Limits.cokernel.condition (inclusionChainMap R (Set.univ : Set X) B (Set.subset_univ _)))
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp,
      ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [inclusionChainMap, singularChainComplexB.map_ofSimplex] at h
    rw [show ((toRelativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)).f n).hom
        (singularChainComplexB.ofSimplex R n
          ⟨fun t => ⟨σ t, trivial⟩, σ.continuous.subtype_mk _⟩) = 0 from h]
    exact smul_zero _

/-- The map commutes with the boundaries. -/
theorem d_relativeChainOfOther (c : Canon.TwistedChains X R (n + 1)) :
    ((relativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)).d (n + 1) n).hom
        (relativeChainOfOther R B (n + 1) c) =
      relativeChainOfOther R B n ((Canon.EdgeTwist.trivial X R).boundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [relativeChainOfOther_single, one_smul, Canon.EdgeTwist.boundary, linearCombination_single,
      one_smul, map_sum]
    have h := congrArg (fun φ => φ.hom (singularChainComplexB.ofSimplex R (n + 1) (wholeSimplex σ)))
      ((toRelativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)).comm (n + 1) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    refine h.trans ?_
    rw [singularChainComplexB.d_ofSimplex, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_smul, relativeChainOfOther_single, one_smul, Canon.trivial_height,
      Units.val_one, mul_one, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl

/-- A relative cycle is a chain whose boundary lies in `B`. -/
theorem isCycle_relativeChainOfOther_iff (c : Canon.TwistedChains X R (n + 1)) :
    IsCycle R (relativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)) (n + 1)
        (relativeChainOfOther R B (n + 1) c) ↔
      (Canon.EdgeTwist.trivial X R).boundary n c ∈ Canon.twistedWithin R B n := by
  rw [isCycle_succ_iff, d_relativeChainOfOther, relativeChainOfOther_eq_zero_iff]

/-- Two relative cycles have one class exactly when they differ by a boundary and a chain in
`B`. -/
theorem cycleClass_relativeChainOfOther_eq_iff {c c' : Canon.TwistedChains X R n}
    (hc : IsCycle R (relativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)) n
      (relativeChainOfOther R B n c))
    (hc' : IsCycle R (relativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)) n
      (relativeChainOfOther R B n c')) :
    cycleClass R (relativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)) n
        (relativeChainOfOther R B n c) =
      cycleClass R (relativeChainComplex R (Set.univ : Set X) B (Set.subset_univ _)) n
        (relativeChainOfOther R B n c') ↔
      ∃ w, c - c' - (Canon.EdgeTwist.trivial X R).boundary n w ∈ Canon.twistedWithin R B n := by
  rw [← sub_eq_zero, ← cycleClass_sub R n _ _ hc hc', ← map_sub]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero R n _
      (by rw [map_sub]; exact hc.sub R n hc') h
    obtain ⟨w, rfl⟩ := relativeChainOfOther_surjective R B y
    refine ⟨w, (relativeChainOfOther_eq_zero_iff R B _).1 ?_⟩
    rw [map_sub, ← hy, d_relativeChainOfOther, sub_self]
  · rintro ⟨w, hw⟩
    have h := (relativeChainOfOther_eq_zero_iff R B _).2 hw
    rw [map_sub, sub_eq_zero, ← d_relativeChainOfOther] at h
    rw [h]
    exact cycleClass_d R n _

/-- The coboundaries of the two parts of the library agree on cochains with values in a ring. -/
theorem coboundary_comp_ofMap (φ : singularCochain X R n) :
    (Canon.EdgeTwist.trivial X R).coboundary n (fun σ => φ (SingularSimplex.ofMap σ)) =
      fun σ => singularCoboundary R X R n φ (SingularSimplex.ofMap σ) := by
  funext σ
  rw [Canon.EdgeTwist.coboundary_apply]
  simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, SingularSimplex.δ_ofMap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Canon.trivial_height, Units.val_one, mul_one, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rfl

end AlgebraicTopology

end
