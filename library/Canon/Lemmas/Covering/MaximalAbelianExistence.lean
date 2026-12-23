/-
Existence of the maximal abelian covering.
-/
import Canon.Topology.MaximalAbelianCovering
import Canon.Lemmas.CWComplex.SemilocallySimplyConnected
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.EulerStructure.CellPath

/-!
# Existence of the maximal abelian covering

A path-connected, locally path-connected and semilocally simply connected space `X` has a
maximal abelian covering: the quotient covering map for the group `H₁(X)` whose holonomy sends a
loop to its homology class.  Its total space is path connected because every homology class is
the class of a loop, and the lift of a loop ends at the translate of its starting point by the
class of the loop, at every point of the total space, because the homology class of a loop does
not change when the loop is moved to another base point along a path.

In particular every finite connected CW complex has a maximal abelian covering.

## Main results

* `IsQuotientCoveringMap.fundamentalGroupToMulOpposite_eq_of_monodromy_eq`: the holonomy at
  another point of the total space.
* `AlgebraicTopology.exists_cycles_homologyπ_eq_loopClass_of_simplex`: the homology class of a
  closed singular 1-simplex is the class of the loop that it traces.
* `SemilocallySimplyConnected.exists_isMaximalAbelianCovering`: existence of the maximal abelian
  covering.
* `Topology.CWComplex.exists_isMaximalAbelianCovering`: the case of a finite connected CW
  complex.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace IsQuotientCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {G : Type*}
  [Group G] [MulAction G E]

/-- The holonomy of a quotient covering map at the point `a` reached from `e` by monodromy along
a path `δ` is the holonomy at `e` of the loops conjugated by `δ`. -/
theorem fundamentalGroupToMulOpposite_eq_of_monodromy_eq (hp : IsQuotientCoveringMap p G)
    {x y : X} {e : p ⁻¹' {x}} {a : p ⁻¹' {y}} {δ : Path.Homotopic.Quotient x y}
    (h : hp.isCoveringMap.monodromy δ e = a) (γ : Path.Homotopic.Quotient y y) :
    hp.fundamentalGroupToMulOpposite a (FundamentalGroup.fromPath γ) =
      hp.fundamentalGroupToMulOpposite e
        (FundamentalGroup.fromPath (δ.trans (γ.trans δ.symm))) := by
  subst h
  have cov := hp.isCoveringMap
  symm
  rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff, cov.monodromy_trans_apply,
    cov.monodromy_trans_apply]
  have h1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := cov.monodromy δ e)
    (γ := FundamentalGroup.fromPath γ)
  have h2 := hp.monodromy_smul δ.symm (cov.monodromy δ e)
    (hp.fundamentalGroupToMulOpposite (cov.monodromy δ e) (FundamentalGroup.fromPath γ)).unop
  have h3 : cov.monodromy δ.symm (cov.monodromy δ e) = e := by
    rw [← cov.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, cov.monodromy_refl]
    rfl
  rw [h3] at h2
  rw [← h2]
  congr 2
  exact Subtype.ext h1

end IsQuotientCoveringMap

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- A singular 1-simplex `τ` with equal end points carries a singular 1-cycle, whose homology
class is the class of the loop traced by `τ`. -/
theorem exists_cycles_homologyπ_eq_loopClass_of_simplex (τ : C(stdSimplex ℝ (Fin 2), X))
    {x : X} (γ : Path x x) (hγ : ∀ t, γ t = τ (stdSimplexHomeomorphUnitInterval.symm t)) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z = simplexChain τ ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z =
        Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  have h0 : τ (stdSimplex.vertex 0) = x := by
    rw [← Hurewicz.homeo_symm_zero, ← hγ, γ.source]
  have h1 : τ (stdSimplex.vertex 1) = x := by
    rw [← Hurewicz.homeo_symm_one, ← hγ, γ.target]
  have hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom (simplexChain τ) = 0 := by
    rw [d_simplexChain_one, h0, h1, sub_self]
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ hc
  refine ⟨z, hz, ?_⟩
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
  refine Eq.trans ?_ e1.symm
  have hγ' : Hurewicz.pathSimplex γ = Hurewicz.mapSimplex 1 τ := by
    unfold Hurewicz.pathSimplex
    congr 1
    ext s
    simp [hγ]
  rw [hγ']
  rfl

end AlgebraicTopology

/-- **Existence of the maximal abelian covering.** A path-connected, locally path-connected and
semilocally simply connected space has a maximal abelian covering: the quotient covering map
for the group `H₁(X)` whose holonomy sends a loop to its homology class. -/
theorem SemilocallySimplyConnected.exists_isMaximalAbelianCovering {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) :
    ∃ (E : Type u) (_ : TopologicalSpace E)
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E) (p : C(E, X)),
      IsMaximalAbelianCovering p := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let β : FundamentalGroup X x₀ →* (Multiplicative (((singularHomologyFunctor
      (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))ᵐᵒᵖ :=
    MulOpposite.opMulEquiv.toMonoidHom.comp (AddMonoidHom.toMultiplicativeRight
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x₀))
  obtain ⟨E, tE, act, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq β hX
  let : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E :=
    { vadd := fun h a => Multiplicative.ofAdd h • a
      zero_vadd := fun a => one_smul _ a
      add_vadd := fun h k a => mul_smul (Multiplicative.ofAdd h) (Multiplicative.ofAdd k) a }
  have hpa : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
    { toIsQuotientMap := hp.toIsQuotientMap
      continuous_const_vadd := fun h => hp.continuous_const_smul (Multiplicative.ofAdd h)
      apply_eq_iff_mem_orbit := by
        intro e₁ e₂
        rw [hp.apply_eq_iff_mem_orbit]
        constructor
        · rintro ⟨g, rfl⟩
          exact ⟨Multiplicative.toAdd g, rfl⟩
        · rintro ⟨h, rfl⟩
          exact ⟨Multiplicative.ofAdd h, rfl⟩
      disjoint := fun a => by
        obtain ⟨U, hU, hU'⟩ := hp.disjoint a
        exact ⟨U, hU, fun h hh =>
          Multiplicative.ofAdd.injective (hU' (Multiplicative.ofAdd h) hh)⟩ }
  have hs : Function.Surjective (hp.fundamentalGroupToMulOpposite e) := by
    rw [he]
    intro g
    obtain ⟨c, hc⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x₀
      (Multiplicative.toAdd g.unop)
    refine ⟨Additive.toMul c, ?_⟩
    change MulOpposite.op (Multiplicative.ofAdd (Hurewicz.loopClass _ x₀ c)) = g
    rw [hc]
    rfl
  have hpc : PathConnectedSpace E := hp.pathConnectedSpace_of_surjective e hs
  have key : ∀ (a : E) (γ : Path (p a) (p a)),
      hp.fundamentalGroupToMulOpposite ⟨a, rfl⟩
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        MulOpposite.op (Multiplicative.ofAdd
          (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) (p a)
            (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) := by
    intro a γ
    let Δ : Path (e : E) a := PathConnectedSpace.somePath _ _
    let δ : Path x₀ (p a) := (Δ.map hp.continuous).cast e.2.symm rfl
    have hmon : hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ) e =
        (⟨a, rfl⟩ : p ⁻¹' {p a}) :=
      Subtype.ext ((hp.isCoveringMap.monodromy_mk_eq_of_lift δ e Δ.continuous (fun t => rfl)
        Δ.source).trans Δ.target)
    rw [hp.fundamentalGroupToMulOpposite_eq_of_monodromy_eq hmon, he]
    have h1 := Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (R := ℤ)
      (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) δ.symm
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    have h3 : FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (δ.symm.symm.trans (γ.trans δ.symm))) := rfl
    rw [Path.symm_symm] at h3
    rw [← h1]
    change β _ = MulOpposite.op (Multiplicative.ofAdd (Hurewicz.loopClass _ x₀ (Additive.ofMul
      (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))))
    rw [h3]
    rfl
  refine ⟨E, tE, inferInstance, ⟨p, hp.continuous⟩, hpa, hpc, ?_⟩
  intro σ h hσ
  have hend : p (σ (stdSimplex.vertex 1)) = p (σ (stdSimplex.vertex 0)) := by
    rw [hσ]
    exact hp.map_smul (Multiplicative.ofAdd h)
  let γ : Path (p (σ (stdSimplex.vertex 0))) (p (σ (stdSimplex.vertex 0))) :=
    { toFun := fun t => p (σ (stdSimplexHomeomorphUnitInterval.symm t))
      continuous_toFun := hp.continuous.comp
        (σ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous)
      source' := by rw [Hurewicz.homeo_symm_zero]
      target' := by rw [Hurewicz.homeo_symm_one, hend] }
  obtain ⟨z, hz, hzc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex
    ((⟨p, hp.continuous⟩ : C(E, X)).comp σ) γ (fun t => rfl)
  refine ⟨z, hz, ?_⟩
  rw [hzc]
  have h2 : hp.fundamentalGroupToMulOpposite ⟨σ (stdSimplex.vertex 0), rfl⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      MulOpposite.op (Multiplicative.ofAdd h) := by
    rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
    have h3 := hp.isCoveringMap.monodromy_mk_eq_of_lift γ ⟨σ (stdSimplex.vertex 0), rfl⟩
      (Γ := fun t => σ (stdSimplexHomeomorphUnitInterval.symm t))
      (σ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous) (fun t => rfl)
      (by rw [Hurewicz.homeo_symm_zero])
    rw [h3, Hurewicz.homeo_symm_one, hσ]
    rfl
  rw [key] at h2
  exact Multiplicative.ofAdd.injective (MulOpposite.op_injective h2)

/-- **Every finite connected CW complex has a maximal abelian covering.** -/
theorem Topology.CWComplex.exists_isMaximalAbelianCovering {X : Type u} [TopologicalSpace X]
    [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.Finite (Set.univ : Set X)] [ConnectedSpace X] :
    ∃ (E : Type u) (_ : TopologicalSpace E)
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E) (p : C(E, X)),
      IsMaximalAbelianCovering p := by
  have := Topology.CWComplex.locallyPathConnectedSpace X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact Topology.CWComplex.semilocallySimplyConnected.exists_isMaximalAbelianCovering
