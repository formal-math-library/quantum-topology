/-
Singular chains and homology of the other part of the library, carried into a space of any universe.
-/
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.Manifold3.SurgeryTransfer
import Canon.Lemmas.Manifold3.SurgeryTransfer.Basic
import Canon.Other.Proofs.Manifold.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalCoefficients
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# Chains on a copy

The chains of the other part of the library on a space of the lowest universe, carried along a continuous map
into a space of any universe, as chains of `AlgebraicTopology.singularChainComplexB`.

## Main definitions

* `AlgebraicTopology.otherComplexIso`: the complexes of the two parts of the library on one space.
* `AlgebraicTopology.eulerChainPush`: the chains carried along a map.
* `AlgebraicTopology.intPush`: integral chains carried along a map with a change of coefficients.
* `AlgebraicTopology.homologyCopy`: the homology carried along a homeomorphism.

## Main results

* `AlgebraicTopology.eulerChainPush_d`, `AlgebraicTopology.intPush_boundary`: boundaries are carried to
  boundaries.
* `AlgebraicTopology.homologyCopy_homologyπ`: classes of cycles are carried to classes of cycles.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace AlgebraicTopology

universe u

variable (R : Type) [CommRing R]

section Iso

variable (P : Type) [TopologicalSpace P]

/-- The coefficient ring and its lift are isomorphic modules. -/
private def coefficientIso : ModuleCat.of R R ≅ ModuleCat.of R (ULift.{0} R) :=
  (ULift.moduleEquiv.{0} (R := R) (M := R)).symm.toModuleIso

/-- The singular chain complexes of the two parts of the library on one space are isomorphic. -/
def otherComplexIso : Canon.singularChainsOver R P ≅ singularChainComplexB R P :=
  ((singularChainComplexFunctor (ModuleCat.{0} R)).mapIso (coefficientIso R)).app (TopCat.of P)

variable {P}

/-- The isomorphism sends the chain of a simplex to the chain of that simplex. -/
theorem otherComplexIso_simplexChain {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), P)) :
    ((otherComplexIso R P).hom.f n).hom (Canon.simplexChain R σ) =
      singularChainComplexB.ofSimplex R n σ := by
  have h : (TopCat.toSSet.obj (TopCat.of P)).ιChainComplex (R := ModuleCat.of R R)
      ((TopCat.toSSetObjEquiv (TopCat.of P) (op ⦋n⦌)).symm σ) ≫
        (otherComplexIso R P).hom.f n =
      (coefficientIso R).hom ≫
        (TopCat.toSSet.obj (TopCat.of P)).ιChainComplex (R := ModuleCat.of R (ULift.{0} R))
          ((TopCat.toSSetObjEquiv (TopCat.of P) (op ⦋n⦌)).symm σ) := by
    dsimp only [otherComplexIso, singularChainComplexFunctor, Iso.app_hom, Functor.mapIso_hom]
    simp only [SSet.ιChainComplex]
    exact Limits.ι_colimMap _ _
  exact congrArg (fun f => f.hom (1 : R)) h

end Iso

variable {P : Type} [TopologicalSpace P] {E : Type u} [TopologicalSpace E]

/-- Singular chains with coefficients in `R` carried along a continuous map between spaces of
two universes. -/
def crossPush (h : C(P, E)) (n : ℕ) :
    (singularChainComplexB R P).X n →ₗ[R] (singularChainComplexB R E).X n :=
  (singularChainLinearEquivFinsupp R E n).symm.toLinearMap ∘ₗ
    Finsupp.lmapDomain R R (fun s => (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋n⦌)).symm
      (h.comp (TopCat.toSSetObjEquiv (TopCat.of P) (op ⦋n⦌) s))) ∘ₗ
    (singularChainLinearEquivFinsupp R P n).toLinearMap

/-- The chains of the other part of the library carried along a continuous map. -/
def eulerChainPush (h : C(P, E)) (n : ℕ) :
    (Canon.singularChainsOver R P).X n →ₗ[R] (singularChainComplexB R E).X n :=
  crossPush R h n ∘ₗ ((otherComplexIso R P).hom.f n).hom

theorem crossPush_ofSimplex (h : C(P, E)) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), P)) :
    crossPush R h n (singularChainComplexB.ofSimplex R n σ) =
      singularChainComplexB.ofSimplex R n (h.comp σ) := by
  rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain, crossPush, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    singularChainLinearEquivFinsupp_singularSimplexChain, LinearEquiv.symm_apply_eq,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Equiv.apply_symm_apply]

/-- The chain of a simplex is carried to the chain of the composite simplex. -/
theorem eulerChainPush_simplexChain (h : C(P, E)) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), P)) :
    eulerChainPush R h n (Canon.simplexChain R σ) =
      singularChainComplexB.ofSimplex R n (h.comp σ) := by
  rw [eulerChainPush, LinearMap.comp_apply, otherComplexIso_simplexChain, crossPush_ofSimplex]

theorem crossPush_d (h : C(P, E)) (n : ℕ) (c : (singularChainComplexB R P).X (n + 1)) :
    crossPush R h n (((singularChainComplexB R P).d (n + 1) n).hom c) =
      ((singularChainComplexB R E).d (n + 1) n).hom (crossPush R h (n + 1) c) := by
  refine LinearMap.congr_fun (singularChainComplexB.linearMap_ext R (f := crossPush R h n ∘ₗ
    ((singularChainComplexB R P).d (n + 1) n).hom) (g := ((singularChainComplexB R E).d (n + 1)
    n).hom ∘ₗ crossPush R h (n + 1)) fun σ => ?_) c
  simp only [LinearMap.comp_apply, crossPush_ofSimplex, singularChainComplexB.d_ofSimplex,
    map_sum, map_zsmul]
  rfl

/-- Boundaries are carried to boundaries. -/
theorem eulerChainPush_d (h : C(P, E)) (n : ℕ) (c : (Canon.singularChainsOver R P).X (n + 1)) :
    eulerChainPush R h n (((Canon.singularChainsOver R P).d (n + 1) n).hom c) =
      ((singularChainComplexB R E).d (n + 1) n).hom (eulerChainPush R h (n + 1) c) := by
  rw [eulerChainPush, eulerChainPush, LinearMap.comp_apply, LinearMap.comp_apply, ← crossPush_d]
  exact congrArg (crossPush R h n)
    (congrArg (fun f => f.hom c) ((otherComplexIso R P).hom.comm (n + 1) n)).symm

/-- Integral chains carried along a continuous map, with coefficients read in `R`. -/
def intPush (h : C(P, E)) (n : ℕ) :
    Canon.singularChains P n →+ (singularChainComplexB R E).X n :=
  (eulerChainPush R h n).toAddMonoidHom.comp (Canon.coeffChain R n)

/-- The chain of a simplex is carried to the chain of the composite simplex. -/
theorem intPush_toChain (h : C(P, E)) {n : ℕ} (σ : Canon.SingularSimplex P n) :
    intPush R h n σ.toChain = singularChainComplexB.ofSimplex R n (h.comp σ) := by
  rw [intPush, AddMonoidHom.comp_apply, Canon.coeffChain, Canon.evalChain_toChain]
  exact eulerChainPush_simplexChain R h σ

/-- Boundaries are carried to boundaries. -/
theorem intPush_boundary (h : C(P, E)) (n : ℕ) (c : Canon.singularChains P (n + 1)) :
    intPush R h n (Canon.singularBoundary P n c) =
      ((singularChainComplexB R E).d (n + 1) n).hom (intPush R h (n + 1) c) := by
  rw [intPush, intPush, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← Canon.d_coeffChain]
  exact eulerChainPush_d R h n _

variable {M : Type u} [TopologicalSpace M]

theorem crossPush_eq_singularChainCongr (e : P ≃ₜ M) (n : ℕ) :
    crossPush R ⟨e, e.continuous⟩ n = (singularChainCongr R e n).toLinearMap := by
  refine singularChainComplexB.linearMap_ext R fun σ => ?_
  rw [crossPush_ofSimplex, LinearEquiv.coe_coe,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainCongr_singularSimplexChain]
  refine congrArg (singularSimplexChain R) ?_
  simp only [singularSimplexCongr, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The homology of the other part of the library carried along a homeomorphism. -/
def homologyCopy (e : P ≃ₜ M) (n : ℕ) :
    (Canon.singularChainsOver R P).homology n ≃ₗ[R] (singularChainComplexB R M).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (otherComplexIso R P)).toLinearEquiv.trans
    (singularHomologyCongr R e n)

/-- The class of a cycle is carried to the class of the carried cycle. -/
theorem homologyCopy_homologyπ (e : P ≃ₜ M) (n : ℕ)
    (z : (Canon.singularChainsOver R P).cycles n) :
    homologyCopy R e n (((Canon.singularChainsOver R P).homologyπ n).hom z) =
      cycleClass R (singularChainComplexB R M) n
        (eulerChainPush R ⟨e, e.continuous⟩ n (((Canon.singularChainsOver R P).iCycles n).hom z)) := by
  set z₁ := (HomologicalComplex.cyclesMap (otherComplexIso R P).hom n).hom z with hz₁
  have h₁ : ((singularChainComplexB R P).iCycles n).hom z₁ =
      ((otherComplexIso R P).hom.f n).hom (((Canon.singularChainsOver R P).iCycles n).hom z) :=
    congrArg (fun f => f.hom z) (HomologicalComplex.cyclesMap_i (otherComplexIso R P).hom n)
  set x := eulerChainPush R (⟨e, e.continuous⟩ : C(P, M)) n
    (((Canon.singularChainsOver R P).iCycles n).hom z) with hxdef
  have hx : x = singularChainCongr R e n (((singularChainComplexB R P).iCycles n).hom z₁) := by
    rw [h₁, hxdef, eulerChainPush, LinearMap.comp_apply, crossPush_eq_singularChainCongr]
    rfl
  have hc : IsCycle R (singularChainComplexB R M) n x := by
    show ((singularChainComplexB R M).d n ((ComplexShape.down ℕ).next n)).hom x = 0
    rw [hx, ← singularChainCongr_d]
    refine Eq.trans (congrArg _ ?_) (map_zero (singularChainCongr R e _))
    exact congrArg (fun g => g.hom z₁)
      ((singularChainComplexB R P).iCycles_d n ((ComplexShape.down ℕ).next n))
  rw [cycleClass_of_isCycle R n x hc]
  refine (congrArg (singularHomologyCongr R e n) ?_).trans
    (ShortComplex.moduleCatHomologyCongr_homologyπ _ _ _ _ _ _ _ z₁ _ ?_)
  · exact congrArg (fun f => f.hom z)
      (HomologicalComplex.homologyπ_naturality (otherComplexIso R P).hom n)
  · exact (iCycles_moduleCatCyclesIso_inv R n x hc).trans hx

end AlgebraicTopology
