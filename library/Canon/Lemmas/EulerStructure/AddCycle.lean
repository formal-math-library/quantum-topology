/-
Euler chains representing the same Euler structure.
-/
import Canon.EulerStructure.Combinatorial

/-!
# Euler chains representing the same Euler structure

Two Euler chains of a finite CW complex which represent the same Euler structure differ by a
boundary, up to paths inside the open cells joining their points.  In particular, adding to an
Euler chain a cycle which is not a boundary changes its Euler structure.

## Main results

* `Topology.CWComplex.EulerStructure.exists_mem_range_d_of_mk_eq_mk`: the chains of two Euler
  chains with the same Euler structure.
* `Topology.CWComplex.EulerStructure.sub_mem_range_d_of_mk_eq_mk`: the case of equal points.
* `Topology.CWComplex.EulerStructure.iCycles_mem_range_d_of_mk_addCycle_eq`: if adding a cycle
  to an Euler chain does not change its Euler structure, then the cycle is a boundary.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- If the Euler chains `ξ` and `η` represent the same Euler structure, then for some paths
`γ c` inside the open cells `c`, from the points of `ξ` to the points of `η`, the chain
`ξ - η + ∑ c, (-1) ^ dim c • γ c` is a boundary. -/
theorem EulerStructure.exists_mem_range_d_of_mk_eq_mk {ξ η : EulerChain X}
    (h : EulerStructure.mk ξ = EulerStructure.mk η) :
    ∃ γ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X),
      (∀ c, Set.range (γ c) ⊆ openCell c.1 c.2) ∧
      (∀ c, γ c (stdSimplex.vertex 0) = ξ.point c) ∧
      (∀ c, γ c (stdSimplex.vertex 1) = η.point c) ∧
      ξ.chain - η.chain + signedCellSum (fun c => simplexChain (γ c)) ∈ LinearMap.range
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
  have hfin : _root_.Finite (Σ n, cell (Set.univ : Set X) n) :=
    RelCWComplex.finite_cells_of_finite
  have hadd : ∀ f g : (Σ n, cell (Set.univ : Set X) n) →
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 1,
      signedCellSum (fun c => f c + g c) = signedCellSum f + signedCellSum g := by
    intro f g
    unfold signedCellSum
    rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    simp_rw [zsmul_add]
  have hmem : ∀ f : (Σ n, cell (Set.univ : Set X) n) →
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 1,
      (∀ c, f c ∈ LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom) →
      signedCellSum f ∈ LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom :=
    fun f hf => finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun c => zsmul_mem (hf c) _
  have key : ∀ ξ η : EulerChain X,
      Relation.EqvGen (fun ξ η : EulerChain X => ξ.IsQuotient η 0) ξ η →
      ∃ γ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X),
        (∀ c, Set.range (γ c) ⊆ openCell c.1 c.2) ∧
        (∀ c, γ c (stdSimplex.vertex 0) = ξ.point c) ∧
        (∀ c, γ c (stdSimplex.vertex 1) = η.point c) ∧
        ξ.chain - η.chain + signedCellSum (fun c => simplexChain (γ c)) ∈ LinearMap.range
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
    intro ξ η hr
    induction hr with
    | rel ξ η hq =>
      obtain ⟨γ, r, s0, s1, z, hz, h0⟩ := hq
      exact ⟨γ, r, s0, s1, hz ▸ (Torsion.homologyπ_eq_zero_iff _ 1 z).1 h0⟩
    | refl ξ =>
      refine ⟨fun c => ContinuousMap.const _ (ξ.point c), ?_, fun c => rfl, fun c => rfl, ?_⟩
      · rintro c _ ⟨t, rfl⟩
        exact ξ.point_mem c
      · rw [sub_self, zero_add]
        exact hmem _ fun c => ⟨_, (simplexChain_const_one _).symm⟩
    | symm ξ η _ ih =>
      obtain ⟨γ, r, s0, s1, hγ⟩ := ih
      have hex : ∀ c : Σ n, cell (Set.univ : Set X) n, ∃ γ' : C(stdSimplex ℝ (Fin 2), X),
          Set.range γ' ⊆ openCell c.1 c.2 ∧ γ' (stdSimplex.vertex 0) = η.point c ∧
            γ' (stdSimplex.vertex 1) = ξ.point c := by
        intro c
        have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
        exact exists_simplex_joining _ (η.point_mem c) (ξ.point_mem c)
      choose γ' r' s0' s1' using hex
      refine ⟨γ', r', s0', s1', ?_⟩
      have h1 : signedCellSum (fun c => simplexChain (γ c) + simplexChain (γ' c)) ∈
          LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
        refine hmem _ fun c => ?_
        have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
        exact exists_d_eq_simplexChain_add _ (γ c) (γ' c) (r c) (r' c) (by rw [s1, s0'])
          (by rw [s1', s0])
      rw [hadd] at h1
      have h2 := sub_mem h1 hγ
      have e : (signedCellSum fun c => simplexChain (γ c)) +
          (signedCellSum fun c => simplexChain (γ' c)) -
          (ξ.chain - η.chain + signedCellSum fun c => simplexChain (γ c)) =
          η.chain - ξ.chain + signedCellSum fun c => simplexChain (γ' c) := by
        abel
      rwa [e] at h2
    | trans ξ η ζ _ _ ih ih' =>
      obtain ⟨γ, r, s0, s1, hγ⟩ := ih
      obtain ⟨γ', r', s0', s1', hγ'⟩ := ih'
      have hex : ∀ c : Σ n, cell (Set.univ : Set X) n, ∃ γ'' : C(stdSimplex ℝ (Fin 2), X),
          Set.range γ'' ⊆ openCell c.1 c.2 ∧ γ'' (stdSimplex.vertex 0) = ξ.point c ∧
            γ'' (stdSimplex.vertex 1) = ζ.point c := by
        intro c
        have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
        exact exists_simplex_joining _ (ξ.point_mem c) (ζ.point_mem c)
      choose γ'' r'' s0'' s1'' using hex
      refine ⟨γ'', r'', s0'', s1'', ?_⟩
      have h2 : signedCellSum (fun c => simplexChain (γ c) + simplexChain (γ' c) -
          simplexChain (γ'' c)) ∈
          LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
        refine hmem _ fun c => ?_
        have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
        exact exists_d_eq_simplexChain_triangle _ (γ c) (γ' c) (γ'' c) (r c) (r' c) (r'' c)
          (by rw [s1, s0']) (by rw [s0, s0'']) (by rw [s1', s1''])
      have h3 : (signedCellSum fun c => simplexChain (γ c) + simplexChain (γ' c)) =
          (signedCellSum fun c => simplexChain (γ'' c)) +
            signedCellSum (fun c => simplexChain (γ c) + simplexChain (γ' c) -
              simplexChain (γ'' c)) := by
        rw [← hadd]
        congr 1
        funext c
        abel
      rw [hadd] at h3
      have h4 := sub_mem (add_mem hγ hγ') h2
      have e : ξ.chain - η.chain + (signedCellSum fun c => simplexChain (γ c)) +
          (η.chain - ζ.chain + signedCellSum fun c => simplexChain (γ' c)) -
          (signedCellSum fun c => simplexChain (γ c) + simplexChain (γ' c) -
            simplexChain (γ'' c)) =
          ξ.chain - ζ.chain + signedCellSum fun c => simplexChain (γ'' c) := by
        rw [eq_sub_of_add_eq' h3.symm]
        abel
      rwa [e] at h4
  exact key ξ η (Quot.eqvGen_exact h)

/-- Two Euler chains with the same points which represent the same Euler structure differ by a
boundary. -/
theorem EulerStructure.sub_mem_range_d_of_mk_eq_mk {ξ η : EulerChain X}
    (h : EulerStructure.mk ξ = EulerStructure.mk η) (hp : ξ.point = η.point) :
    ξ.chain - η.chain ∈ LinearMap.range
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
  obtain ⟨γ, r, s0, s1, hγ⟩ := EulerStructure.exists_mem_range_d_of_mk_eq_mk h
  refine (Submodule.add_mem_iff_left _ (finsum_induction _ (zero_mem _) (fun _ _ => add_mem)
    fun c => ?_)).1 hγ
  have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
  exact zsmul_mem (exists_d_eq_simplexChain_of_loop _ (γ c) (r c)
    ((s0 c).trans ((congrFun hp c).trans (s1 c).symm))) _

/-- If adding a singular 1-cycle to an Euler chain does not change its Euler structure, then the
cycle is a boundary. -/
theorem EulerStructure.iCycles_mem_range_d_of_mk_addCycle_eq {ξ : EulerChain X}
    {z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1}
    (h : EulerStructure.mk (ξ.addCycle z) = EulerStructure.mk ξ) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z ∈ LinearMap.range
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
  have h1 := EulerStructure.sub_mem_range_d_of_mk_eq_mk h rfl
  rwa [show (ξ.addCycle z).chain - ξ.chain = _ from add_sub_cancel_left _ _] at h1

end Topology.CWComplex
