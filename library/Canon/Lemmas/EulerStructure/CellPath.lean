/-
Paths inside the cells of a CW complex, as singular chains.
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Canon.Lemmas.SingularHomology.SimplexChain
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.ChainFunctional
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.Torsion.Bridge

/-!
# Singular 1-simplices inside contractible subsets and open cells

This file collects the chain-level facts about singular 1-simplices that are used to compare
Euler chains of a CW complex:

* the boundary of the chain of a singular 1-simplex is its end point minus its starting point
  (`AlgebraicTopology.d_simplexChain_one`), and a constant singular 1-simplex is a boundary
  (`AlgebraicTopology.simplexChain_const_one`);
* a singular 1-cycle of a contractible space is pushed forward to a boundary by any continuous
  map (`AlgebraicTopology.exists_d_eq_map_of_contractibleSpace`), so that inside a contractible
  subset a triangle of paths bounds (`AlgebraicTopology.exists_d_eq_simplexChain_triangle`);
* a continuous map from a path-connected space that sends every closed singular 1-simplex to a
  boundary sends every singular 1-cycle to a boundary
  (`AlgebraicTopology.exists_d_eq_map_of_forall_loop`);
* the open cells of a Mathlib CW complex are homeomorphic to open balls, hence contractible
  (`Topology.RelCWComplex.contractibleSpace_openCell`);
* singular 0-chains carry an augmentation (`AlgebraicTopology.exists_augmentation`);
* on the circle with one vertex and one edge, a sum over the cells has two terms
  (`UnitAddCircle.finsum_cell`), and `UnitAddCircle.halfEdge` is the singular 1-simplex running
  along half of the edge, from the point `1 / 2` to the vertex;
* the projection to the circle of a path in the line from `a` to `a + k`, with `k` an integer,
  is a singular 1-cycle whose homology class corresponds to `k` in `H₁(S¹) = ℤ`
  (`UnitAddCircle.exists_cycles_coeMap_comp`), and no non-zero multiple of it is a boundary
  when `k ≠ 0` (`UnitAddCircle.mul_eq_zero_of_d_eq_zsmul`); the group `H₁(S¹)` acts on the line
  by integer translations (`UnitAddCircle.homologyAddAction`).
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The `i`-th face of the standard 1-simplex is the vertex opposite to `i`. -/
theorem stdFace_one_apply (i j : Fin 2) (h : Fin.succAbove i 0 = j)
    (s : stdSimplex ℝ (Fin 1)) : stdFace i s = stdSimplex.vertex j := by
  rw [Subsingleton.elim s (stdSimplex.vertex 0)]
  show stdSimplex.map i.succAbove (stdSimplex.vertex 0) = _
  rw [stdSimplex.map_vertex, h]

/-- The boundary of the chain of a singular 1-simplex is its end point minus its starting
point. -/
theorem d_simplexChain_one (σ : C(stdSimplex ℝ (Fin 2), X)) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom (simplexChain σ) =
      simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (σ (stdSimplex.vertex 1))) -
        simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (σ (stdSimplex.vertex 0))) := by
  rw [d_simplexChain, Fin.sum_univ_two]
  have h0 : σ.comp (stdFace 0) = ContinuousMap.const _ (σ (stdSimplex.vertex 1)) := by
    ext s
    simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply]
    rw [stdFace_one_apply 0 1 rfl]
  have h1 : σ.comp (stdFace 1) = ContinuousMap.const _ (σ (stdSimplex.vertex 0)) := by
    ext s
    simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply]
    rw [stdFace_one_apply 1 0 rfl]
  rw [h0, h1]
  simp [sub_eq_add_neg]

/-- The chain of a constant singular 1-simplex is the boundary of the chain of the constant
singular 2-simplex. -/
theorem simplexChain_const_one (x : X) :
    simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 2)) x) =
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom
          (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 3)) x)) := by
  rw [d_simplexChain, Fin.sum_univ_three]
  have h : ∀ i : Fin 3, (ContinuousMap.const (stdSimplex ℝ (Fin 3)) x).comp (stdFace i) =
      ContinuousMap.const _ x := fun i => rfl
  rw [h, h, h]
  simp

/-- A singular 1-chain with vanishing boundary in a contractible space `Y` is pushed forward by
any continuous map `g : Y → X` to a boundary of `X`. -/
theorem exists_d_eq_map_of_contractibleSpace {Y : Type u} [TopologicalSpace Y]
    [ContractibleSpace Y] (g : C(Y, X))
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).X 1)
    (hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).d 1 0).hom c = 0) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom g)).f 1).hom c := by
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 c hc
  have hsub : Subsingleton ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).homology 1) :=
    subsingleton_singularHomology_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{u} ℤ)) (n := 1) one_ne_zero Y
  have hz0 : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).homologyπ 1).hom z = 0 :=
    hsub.elim _ _
  rw [Torsion.homologyπ_eq_zero_iff] at hz0
  obtain ⟨w, hw⟩ := hz0
  refine ⟨((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom g)).f 2).hom w, ?_⟩
  rw [← hz, ← hw]
  have h := (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom g)).comm 2 1
  exact congrArg (fun f => f.hom w) h

/-- The homology class of a loop is carried by a singular 1-simplex: for every loop `γ` based
at `x` there are a singular 1-simplex from `x` to `x` and a singular 1-cycle with this simplex
as its chain whose homology class is the class of the loop. -/
theorem exists_cycles_homologyπ_eq_loopClass {x : X} (γ : Path x x) :
    ∃ (σ : C(stdSimplex ℝ (Fin 2), X))
      (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1),
      σ (stdSimplex.vertex 0) = x ∧ σ (stdSimplex.vertex 1) = x ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z = simplexChain σ ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z =
        Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  let σ : C(stdSimplex ℝ (Fin 2), X) := γ.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have h0 : σ (stdSimplex.vertex 0) = x := by
    show γ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = x
    rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 from rfl]
    exact γ.source
  have h1 : σ (stdSimplex.vertex 1) = x := by
    show γ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = x
    rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 from rfl]
    exact γ.target
  have hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom (simplexChain σ) = 0 := by
    rw [d_simplexChain_one, h0, h1, sub_self]
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ hc
  refine ⟨σ, z, h0, h1, hz, ?_⟩
  have hι : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyι 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hι
  have e1 := Hurewicz.homologyι_loopClass_mk (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
    (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) γ
  have e2 := (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homology_π_ι 1
  have e3 := congrArg (fun f => f.hom z) e2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e3
  rw [e3, hz]
  exact e1.symm

/-- **Cycles of a path-connected space are carried by loops.** If a continuous map `p : E → X`
from a path-connected space sends the chain of every closed singular 1-simplex of `E` to a
boundary of `X`, then it sends every singular 1-chain of `E` with vanishing boundary to a
boundary of `X`. -/
theorem exists_d_eq_map_of_forall_loop {E : Type u} [TopologicalSpace E] [PathConnectedSpace E]
    (p : C(E, X))
    (hp : ∀ σ : C(stdSimplex ℝ (Fin 2), E), σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) →
      ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
          simplexChain (p.comp σ))
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).X 1)
    (hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).d 1 0).hom c = 0) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom c := by
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 c hc
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  obtain ⟨q, hq⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x
    (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).homologyπ 1).hom z)
  induction q using Additive.rec with | ofMul q =>
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨σ, zσ, h0, h1, hzσ, hcls⟩ := exists_cycles_homologyπ_eq_loopClass γ
  have hdiff : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).homologyπ 1).hom (z - zσ) = 0 := by
    rw [map_sub, hcls, ← hq]
    exact sub_self _
  rw [Torsion.homologyπ_eq_zero_iff] at hdiff
  obtain ⟨wE, hwE⟩ := hdiff
  obtain ⟨w', hw'⟩ := hp σ (h1.trans h0.symm)
  refine ⟨((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 2).hom wE + w', ?_⟩
  have hcomm := (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).comm 2 1
  have hcomm' := congrArg (fun f => f.hom wE) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm'
  rw [map_add, hw', hcomm', hwE, map_sub, hz, hzσ, map_sub, map_simplexChain]
  abel

/-- Inside a subset `U` of `X` that is contractible as a subspace, the chains of three singular
1-simplices forming a triangle (`γ` from `a` to `b`, `γ'` from `b` to `c`, `γ''` from `a` to
`c`) satisfy `γ + γ' - γ'' ∈ im d`. -/
theorem exists_d_eq_simplexChain_triangle (U : Set X) [ContractibleSpace U]
    (γ γ' γ'' : C(stdSimplex ℝ (Fin 2), X)) (h : Set.range γ ⊆ U) (h' : Set.range γ' ⊆ U)
    (h'' : Set.range γ'' ⊆ U) (e1 : γ (stdSimplex.vertex 1) = γ' (stdSimplex.vertex 0))
    (e2 : γ (stdSimplex.vertex 0) = γ'' (stdSimplex.vertex 0))
    (e3 : γ' (stdSimplex.vertex 1) = γ'' (stdSimplex.vertex 1)) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
        simplexChain γ + simplexChain γ' - simplexChain γ'' := by
  let τ : C(stdSimplex ℝ (Fin 2), U) := ⟨fun s => ⟨γ s, h ⟨s, rfl⟩⟩, by fun_prop⟩
  let τ' : C(stdSimplex ℝ (Fin 2), U) := ⟨fun s => ⟨γ' s, h' ⟨s, rfl⟩⟩, by fun_prop⟩
  let τ'' : C(stdSimplex ℝ (Fin 2), U) := ⟨fun s => ⟨γ'' s, h'' ⟨s, rfl⟩⟩, by fun_prop⟩
  let g : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of U)).d 1 0).hom
        (simplexChain τ + simplexChain τ' - simplexChain τ'') = 0 := by
    rw [map_sub, map_add, d_simplexChain_one, d_simplexChain_one, d_simplexChain_one]
    have t1 : τ (stdSimplex.vertex 1) = τ' (stdSimplex.vertex 0) := Subtype.ext e1
    have t2 : τ (stdSimplex.vertex 0) = τ'' (stdSimplex.vertex 0) := Subtype.ext e2
    have t3 : τ' (stdSimplex.vertex 1) = τ'' (stdSimplex.vertex 1) := Subtype.ext e3
    rw [t1, t2, t3]
    abel
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace g _ hc
  refine ⟨w, ?_⟩
  rw [hw, map_sub, map_add, map_simplexChain, map_simplexChain, map_simplexChain]
  rfl

/-- Inside a subset `U` of `X` that is contractible as a subspace, two singular 1-simplices
with the same end points have chains that differ by a boundary. -/
theorem exists_d_eq_simplexChain_sub (U : Set X) [ContractibleSpace U]
    (γ γ' : C(stdSimplex ℝ (Fin 2), X)) (h : Set.range γ ⊆ U) (h' : Set.range γ' ⊆ U)
    (e0 : γ (stdSimplex.vertex 0) = γ' (stdSimplex.vertex 0))
    (e1 : γ (stdSimplex.vertex 1) = γ' (stdSimplex.vertex 1)) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
        simplexChain γ - simplexChain γ' := by
  obtain ⟨w, hw⟩ := exists_d_eq_simplexChain_triangle U γ
    (ContinuousMap.const _ (γ (stdSimplex.vertex 1))) γ' h
    (by rintro _ ⟨s, rfl⟩; exact h ⟨_, rfl⟩) h' rfl e0 e1
  refine ⟨w - simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 3)) (γ (stdSimplex.vertex 1))),
    ?_⟩
  rw [map_sub, hw, ← simplexChain_const_one]
  abel

/-- Inside a subset `U` of `X` that is contractible as a subspace, a singular 1-simplex from `a`
to `b` and one from `b` to `a` have chains whose sum is a boundary. -/
theorem exists_d_eq_simplexChain_add (U : Set X) [ContractibleSpace U]
    (γ γ' : C(stdSimplex ℝ (Fin 2), X)) (h : Set.range γ ⊆ U) (h' : Set.range γ' ⊆ U)
    (e0 : γ (stdSimplex.vertex 1) = γ' (stdSimplex.vertex 0))
    (e1 : γ' (stdSimplex.vertex 1) = γ (stdSimplex.vertex 0)) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
        simplexChain γ + simplexChain γ' := by
  obtain ⟨w, hw⟩ := exists_d_eq_simplexChain_triangle U γ γ'
    (ContinuousMap.const _ (γ (stdSimplex.vertex 0))) h h'
    (by rintro _ ⟨s, rfl⟩; exact h ⟨_, rfl⟩) e0 rfl e1
  refine ⟨w + simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 3)) (γ (stdSimplex.vertex 0))),
    ?_⟩
  rw [map_add, hw, ← simplexChain_const_one]
  abel

/-- Inside a subset `U` of `X` that is contractible as a subspace, the chain of a singular
1-simplex whose two end points coincide is a boundary. -/
theorem exists_d_eq_simplexChain_of_loop (U : Set X) [ContractibleSpace U]
    (γ : C(stdSimplex ℝ (Fin 2), X)) (h : Set.range γ ⊆ U)
    (e : γ (stdSimplex.vertex 0) = γ (stdSimplex.vertex 1)) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w = simplexChain γ := by
  obtain ⟨w, hw⟩ := exists_d_eq_simplexChain_sub U γ
    (ContinuousMap.const _ (γ (stdSimplex.vertex 0))) h
    (by rintro _ ⟨s, rfl⟩; exact h ⟨_, rfl⟩) rfl e.symm
  refine ⟨w + simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 3)) (γ (stdSimplex.vertex 0))),
    ?_⟩
  rw [map_add, hw, ← simplexChain_const_one]
  abel

/-- Two points of a path-connected subset `U` of `X` are joined by a singular 1-simplex inside
`U`, running from its vertex `0` to its vertex `1`. -/
theorem exists_simplex_joining (U : Set X) [PathConnectedSpace U] {a b : X} (ha : a ∈ U)
    (hb : b ∈ U) : ∃ γ : C(stdSimplex ℝ (Fin 2), X), Set.range γ ⊆ U ∧
      γ (stdSimplex.vertex 0) = a ∧ γ (stdSimplex.vertex 1) = b := by
  let P : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ := PathConnectedSpace.somePath _ _
  refine ⟨⟨fun s => (P (stdSimplexHomeomorphUnitInterval s) : X), by fun_prop⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact (P _).2
  · show (P (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) : X) = a
    rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 from rfl, P.source]
  · show (P (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) : X) = b
    rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 from rfl, P.target]

/-- There is an augmentation on singular 0-chains: a linear functional that takes the value `1`
on the chain of every point and vanishes on boundaries. -/
theorem exists_augmentation :
    ∃ φ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 0 →ₗ[ℤ] ℤ,
      (∀ σ, φ (simplexChain σ) = 1) ∧
      ∀ c, φ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom c) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_simplexChain (X := X) (n := 0) (fun _ => 1)
  refine ⟨φ, hφ, fun c => ?_⟩
  have h : φ.comp ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom = 0 := by
    refine singularChain_linearMap_ext (R := ℤ) (X := X) (n := 1) (M := ℤ) fun σ => ?_
    have h1 : singularSimplexChain ℤ σ = simplexChain
        (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) σ) := by
      rw [simplexChain_eq_singularSimplexChain, Equiv.symm_apply_apply]
    rw [h1, LinearMap.comp_apply, d_simplexChain_one, map_sub, hφ, hφ, sub_self]
    rfl
  exact LinearMap.congr_fun h c

end AlgebraicTopology

namespace Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- The characteristic map of a cell restricts to a homeomorphism from the open unit ball onto
the open cell. -/
noncomputable def ballHomeomorphOpenCell (n : ℕ) (i : cell C n) :
    Metric.ball (0 : Fin n → ℝ) 1 ≃ₜ openCell n i where
  toFun v := ⟨map n i v, ⟨v, v.2, rfl⟩⟩
  invFun x := ⟨(map n i).symm x, by
    rw [← source_eq n i]
    apply (map n i).map_target
    rw [← (map n i).image_source_eq_target, source_eq n i]
    exact x.2⟩
  left_inv v := Subtype.ext ((map n i).left_inv (by rw [source_eq n i]; exact v.2))
  right_inv x := Subtype.ext ((map n i).right_inv (by
    rw [← (map n i).image_source_eq_target, source_eq n i]
    exact x.2))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuousOn n i).mono Metric.ball_subset_closedBall).domRestrict
  continuous_invFun := by
    apply Continuous.subtype_mk
    have h : ContinuousOn (map n i).symm (openCell n i) := by
      have := continuousOn_symm n i
      rwa [← (map n i).image_source_eq_target, source_eq n i] at this
    exact h.domRestrict

/-- An open cell of a CW complex is contractible. -/
theorem contractibleSpace_openCell (n : ℕ) (i : cell C n) : ContractibleSpace (openCell n i) :=
  haveI : ContractibleSpace (Metric.ball (0 : Fin n → ℝ) 1) :=
    (convex_ball (0 : Fin n → ℝ) 1).contractibleSpace ⟨0, by simp⟩
  (ballHomeomorphOpenCell n i).symm.contractibleSpace

end Topology.RelCWComplex

namespace UnitAddCircle

open AlgebraicTopology Topology.RelCWComplex

section Cells

attribute [local instance] cwComplex finite_cwComplex

/-- A sum over the cells of the circle has two terms, for the vertex and for the edge. -/
theorem finsum_cell {M : Type*} [AddCommMonoid M]
    (f : (Σ n, cell (Set.univ : Set UnitAddCircle) n) → M) :
    ∑ᶠ c, f c = f ⟨0, vertex⟩ + f ⟨1, edge⟩ := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := {⟨0, vertex⟩, ⟨1, edge⟩})]
  · rw [Finset.sum_pair]
    intro h
    have := congrArg Sigma.fst h
    simp at this
  · rintro ⟨_ | _ | n, i⟩ -
    · simp [eq_vertex i]
    · simp [eq_edge i]
    · exact (isEmpty_cell_add_two n).elim i

/-- The open cell of the vertex of the circle is the point `0`. -/
theorem openCell_vertex (i : cell (Set.univ : Set UnitAddCircle) 0) :
    openCell 0 i = {(0 : UnitAddCircle)} := by
  rw [openCell_zero_eq_singleton]
  rfl

/-- The open cell of the edge of the circle is the complement of the point `0`. -/
theorem openCell_edge (i : cell (Set.univ : Set UnitAddCircle) 1) :
    openCell 1 i = {(0 : UnitAddCircle)}ᶜ :=
  image_edgeMap_ball

end Cells

/-- The singular 1-simplex of the circle running along the second half of the edge: from the
point `1 / 2` to the point `0`. -/
noncomputable def halfEdge : C(stdSimplex ℝ (Fin 2), UnitAddCircle) :=
  ⟨fun s => ((((stdSimplexHomeomorphUnitInterval s : ℝ) + 1) * 2⁻¹ : ℝ) : UnitAddCircle),
    by fun_prop⟩

/-- The half edge starts at the point `1 / 2`. -/
theorem halfEdge_vertex_zero : halfEdge (stdSimplex.vertex 0) = ((2⁻¹ : ℝ) : UnitAddCircle) := by
  show ((((stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) : ℝ) + 1) * 2⁻¹ : ℝ) :
    UnitAddCircle) = _
  rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 from rfl]
  simp

/-- The half edge ends at the point `0`. -/
theorem halfEdge_vertex_one : halfEdge (stdSimplex.vertex 1) = 0 := by
  show ((((stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) : ℝ) + 1) * 2⁻¹ : ℝ) :
    UnitAddCircle) = _
  rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 from rfl]
  norm_num

/-- The point `1 / 2` of the circle is not the point `0`. -/
theorem half_ne_zero : ((2⁻¹ : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (n : ℝ) = 2⁻¹ := by simpa using hn
  have h2 : (2 * n : ℝ) = 1 := by rw [h1]; norm_num
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

section Homology

/-- The projection of the line onto the circle, as a continuous map. -/
noncomputable def coeMap : C(ℝ, UnitAddCircle) :=
  ⟨fun x => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩

/-- The value of the projection. -/
theorem coeMap_apply (x : ℝ) : coeMap x = (x : UnitAddCircle) := rfl

/-- The projection of the line onto the circle is invariant under integer translations. -/
theorem coeMap_add_intCast (x : ℝ) (k : ℤ) : coeMap (x + k) = coeMap x := by
  rw [coeMap_apply, coeMap_apply, AddCircle.coe_add]
  have : ((k : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩
  rw [this, add_zero]

/-- The identification of the first singular homology group of the circle, with integer
coefficients, with `ℤ`: the class of a loop is sent to its winding number. -/
noncomputable def homologyOneEquiv :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of UnitAddCircle)) ≃ₗ[ℤ] ℤ :=
  Hurewicz.addCircleHomologyOneEquiv (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) 1

/-- The projection to the circle of a path in the line from `a` to `a + k`, with `k` an integer,
is a singular 1-cycle, whose homology class corresponds to `k` under the identification of the
first homology of the circle with `ℤ`. -/
theorem exists_cycles_coeMap_comp (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ)
    (h : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
          simplexChain (coeMap.comp σ) ∧
      homologyOneEquiv (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z) =
        k := by
  have hend : coeMap (σ (stdSimplex.vertex 1)) = coeMap (σ (stdSimplex.vertex 0)) := by
    rw [h, coeMap_add_intCast]
  have hc : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 1 0).hom
        (simplexChain (coeMap.comp σ)) = 0 := by
    rw [d_simplexChain_one]
    simp only [ContinuousMap.comp_apply]
    rw [hend, sub_self]
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ hc
  refine ⟨z, hz, ?_⟩
  -- the loop traced by the projected simplex
  let γ : Path (coeMap (σ (stdSimplex.vertex 0))) (coeMap (σ (stdSimplex.vertex 0))) :=
    { toFun := fun t => coeMap (σ (stdSimplexHomeomorphUnitInterval.symm t))
      continuous_toFun := by fun_prop
      source' := by rw [Hurewicz.homeo_symm_zero]
      target' := by rw [Hurewicz.homeo_symm_one, hend] }
  have hγ : Hurewicz.pathSimplex γ = Hurewicz.mapSimplex 1 (coeMap.comp σ) := by
    unfold Hurewicz.pathSimplex
    congr 1
    ext s
    simp [γ]
  have hcls : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z =
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) _
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
    have hι : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyι 1).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hι
    have h1 := Hurewicz.homologyι_loopClass_mk (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) γ
    have h2 := (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homology_π_ι 1
    have h3 := congrArg (fun f => f.hom z) h2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
    rw [h3, hz]
    refine Eq.trans ?_ h1.symm
    rw [hγ]
    rfl
  unfold homologyOneEquiv
  rw [hcls, Hurewicz.addCircleHomologyOneEquiv_loopClass]
  have h2 := (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1 γ
    ⟨fun t => σ (stdSimplexHomeomorphUnitInterval.symm t), by fun_prop⟩ (fun t => rfl) k).2 (by
      simp only [ContinuousMap.coe_mk]
      rw [Hurewicz.homeo_symm_zero, Hurewicz.homeo_symm_one, h, mul_one])
  rw [h2]
  rfl

/-- Any singular 1-cycle carried by the projection to the circle of a path in the line from `a`
to `a + k` has the homology class that corresponds to `k`. -/
theorem homologyOneEquiv_homologyπ (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ)
    (h : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k)
    (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
          simplexChain (coeMap.comp σ)) :
    homologyOneEquiv (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z) = k := by
  obtain ⟨z', hz', hk⟩ := exists_cycles_coeMap_comp σ k h
  rw [Torsion.iCycles_injective _ 1 (hz.trans hz'.symm)]
  exact hk

/-- The straight path in the line from `a` to `b`, as a singular 1-simplex. -/
noncomputable def segment (a b : ℝ) : C(stdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun s => a + (stdSimplexHomeomorphUnitInterval s : ℝ) * (b - a), by fun_prop⟩

/-- The segment from `a` to `b` starts at `a`. -/
theorem segment_vertex_zero (a b : ℝ) : segment a b (stdSimplex.vertex 0) = a := by
  show a + (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) : ℝ) * (b - a) = a
  rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 from rfl]
  simp

/-- The segment from `a` to `b` ends at `b`. -/
theorem segment_vertex_one (a b : ℝ) : segment a b (stdSimplex.vertex 1) = b := by
  show a + (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) : ℝ) * (b - a) = b
  rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 from rfl]
  simp

/-- Every class in the first homology of the circle is carried by the projection of a segment
of integer length. -/
theorem exists_cycles_homologyπ_eq
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of UnitAddCircle)) (a : ℝ) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
          simplexChain (coeMap.comp (segment a (a + homologyOneEquiv c))) ∧
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z = c := by
  obtain ⟨z, hz, hk⟩ := exists_cycles_coeMap_comp (segment a (a + homologyOneEquiv c))
    (homologyOneEquiv c) (by rw [segment_vertex_zero, segment_vertex_one])
  exact ⟨z, hz, homologyOneEquiv.injective hk⟩

/-- If a multiple `n • σ` of the projection to the circle of a path in the line from `a` to
`a + k` is a boundary, then `n * k = 0`. -/
theorem mul_eq_zero_of_d_eq_zsmul (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ)
    (h : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k) (n : ℤ)
    (w : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).X 2)
    (hw : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 2 1).hom w =
          n • simplexChain (coeMap.comp σ)) : n * k = 0 := by
  obtain ⟨z, hz, hk⟩ := exists_cycles_coeMap_comp σ k h
  let g : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1 →ₗ[ℤ] ℤ :=
    homologyOneEquiv.toLinearMap ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom
  have h0 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom (n • z) =
      0 := by
    rw [Torsion.homologyπ_eq_zero_iff]
    exact ⟨w, by rw [hw, map_zsmul, hz]⟩
  have hg : g (n • z) = 0 := (congrArg homologyOneEquiv h0).trans (map_zero _)
  have hgz : g z = k := hk
  rw [map_zsmul, hgz] at hg
  simpa using hg

/-- The projections to the circle of the three sides of a triangle of segments of the line
bound: the projection of the segment from `a` to `c` is the sum of those of the segments from
`a` to `b` and from `b` to `c`, up to a boundary. -/
theorem exists_d_eq_coeMap_triangle (a b c : ℝ) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 2 1).hom w =
        simplexChain (coeMap.comp (segment a c)) - simplexChain (coeMap.comp (segment a b)) -
          simplexChain (coeMap.comp (segment b c)) := by
  have hc : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ)).d 1 0).hom
        (simplexChain (segment a c) - simplexChain (segment a b) - simplexChain (segment b c)) =
      0 := by
    rw [map_sub, map_sub, d_simplexChain_one, d_simplexChain_one, d_simplexChain_one]
    simp only [segment_vertex_zero, segment_vertex_one]
    abel
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace coeMap _ hc
  refine ⟨w, ?_⟩
  rw [hw, map_sub, map_sub, map_simplexChain, map_simplexChain, map_simplexChain]

/-- The action of the first homology group of the circle on the line by integer translations:
the class of winding number `k` translates by `k`. -/
@[reducible] noncomputable def homologyAddAction :
    AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ℝ where
  vadd c x := x + (homologyOneEquiv c : ℤ)
  zero_vadd x := by
    show x + ((homologyOneEquiv 0 : ℤ) : ℝ) = x
    rw [map_zero]
    simp
  add_vadd c d x := by
    show x + ((homologyOneEquiv (c + d) : ℤ) : ℝ) =
      x + ((homologyOneEquiv d : ℤ) : ℝ) + ((homologyOneEquiv c : ℤ) : ℝ)
    rw [map_add]
    push_cast
    ring

end Homology

end UnitAddCircle
