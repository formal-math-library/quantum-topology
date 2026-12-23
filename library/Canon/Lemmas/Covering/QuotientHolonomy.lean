/-
The holonomy of a covering through which a maximal abelian covering factors.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.MaximalAbelianBasic
import Canon.Lemmas.Torsion.Bridge

/-!
# Holonomy along a homomorphism of the groups of two coverings

Let `p : E → X` and `p' : E' → X` be quotient covering maps for groups `G` and `G'`, and
`κ : G → G'` a homomorphism.

## Main results

* `IsQuotientCoveringMap.fundamentalGroupToMulOpposite_of_map`: a continuous map `E → E'` over
  the base that is equivariant along `κ` carries the holonomy of `p` to its image under `κ`.
* `IsMaximalAbelianCovering.fundamentalGroupToMulOpposite_of_forall_simplex`: the same
  conclusion for a maximal abelian covering `p`, when the paths of `E'` from a point to its
  translate by `g` project to loops whose homology class is sent to `g` by `κ`.
* `IsMaximalAbelianCovering.exists_cycles_of_map`: conversely, a covering that receives a
  maximal abelian covering by a surjective map, equivariant along `κ`, has this property.
-/

universe u

open CategoryTheory AlgebraicTopology Set Topology MulOpposite

namespace IsQuotientCoveringMap

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X} {G G' : Type*} [Group G] [Group G'] [MulAction G E]
  [MulAction G' E']

/-- A continuous map over the base that is equivariant along a homomorphism `κ` of the groups
carries the holonomy at a point to the image under `κ` of the holonomy at that point. -/
theorem fundamentalGroupToMulOpposite_of_map (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (κ : G →* G') {φ : E → E'} (hφ : Continuous φ)
    (hφp : ∀ a, p' (φ a) = p a) (hφG : ∀ (g : G) (a : E), φ (g • a) = κ g • φ a) {x : X}
    (e : p ⁻¹' {x}) (he' : φ e ∈ p' ⁻¹' {x}) (γ : FundamentalGroup X x) :
    hp'.fundamentalGroupToMulOpposite ⟨φ e, he'⟩ γ =
      op (κ (hp.fundamentalGroupToMulOpposite e γ).unop) := by
  refine hp'.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr ?_
  have h1 := hp.isCoveringMap.map_monodromy hp'.isCoveringMap hφ hφp γ e
  rw [unop_op, ← hφG, hp.unop_fundamentalGroupToMulOpposite_smul]
  exact h1

end IsQuotientCoveringMap

namespace IsMaximalAbelianCovering

variable {E Y X : Type u} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
  {p : C(E, X)} {G' : Type*} [Group G'] [MulAction G' Y] {q : C(Y, X)}

/-- Let `q : Y → X` be a quotient covering map for a group `G'` such that every path of `Y` from
a point to its translate by `g` projects to a loop whose homology class is sent to `g` by the
homomorphism `κ : H₁(X) → G'`.  Then the holonomy of `q` is the image under `κ` of the holonomy
of a maximal abelian covering of `X`. -/
theorem fundamentalGroupToMulOpposite_of_forall_simplex (hp : IsMaximalAbelianCovering p)
    (hq : IsQuotientCoveringMap q G')
    (κ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →* G')
    (hmon : ∀ (σ : C(stdSimplex ℝ (Fin 2), Y)) (g : G'),
      σ (stdSimplex.vertex 1) = g • σ (stdSimplex.vertex 0) →
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
            simplexChain (q.comp σ) ∧
        κ (Multiplicative.ofAdd
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z)) = g)
    {x : X} (e : p ⁻¹' {x}) (e' : q ⁻¹' {x}) (γ : FundamentalGroup X x) :
    hq.fundamentalGroupToMulOpposite e' γ =
      op (κ (hp.1.toMultiplicative.fundamentalGroupToMulOpposite e γ).unop) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  have hg := hp.1.toMultiplicative.unop_fundamentalGroupToMulOpposite_smul (e := e)
    (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have hg' := hq.unop_fundamentalGroupToMulOpposite_smul (e := e')
    (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have h0 : (γ : C(unitInterval, X)) 0 = p e := γ.source.trans e.2.symm
  have h0' : (γ : C(unitInterval, X)) 0 = q e' := γ.source.trans e'.2.symm
  have hΓ := hp.1.isCoveringMap.monodromy_mk_eq_of_lift γ e
    (hp.1.isCoveringMap.liftPath γ e h0).continuous
    (fun t => congrFun (hp.1.isCoveringMap.liftPath_lifts γ e h0) t)
    (hp.1.isCoveringMap.liftPath_zero γ e h0)
  have hΓ' := hq.isCoveringMap.monodromy_mk_eq_of_lift γ e'
    (hq.isCoveringMap.liftPath γ e' h0').continuous
    (fun t => congrFun (hq.isCoveringMap.liftPath_lifts γ e' h0') t)
    (hq.isCoveringMap.liftPath_zero γ e' h0')
  let φ : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have hφ0 : φ (stdSimplex.vertex 0) = 0 := rfl
  have hφ1 : φ (stdSimplex.vertex 1) = 1 := rfl
  have hcomp : p.comp ((hp.1.isCoveringMap.liftPath γ e h0).comp φ) =
      q.comp ((hq.isCoveringMap.liftPath γ e' h0').comp φ) :=
    ContinuousMap.ext fun s =>
      (congrFun (hp.1.isCoveringMap.liftPath_lifts γ e h0) (φ s)).trans
        (congrFun (hq.isCoveringMap.liftPath_lifts γ e' h0') (φ s)).symm
  obtain ⟨z, hz, hzh⟩ := hp.2.2 ((hp.1.isCoveringMap.liftPath γ e h0).comp φ)
    (Multiplicative.toAdd (hp.1.toMultiplicative.fundamentalGroupToMulOpposite e
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).unop)
    (by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hφ0, hφ1,
        hp.1.isCoveringMap.liftPath_zero γ e h0, ← hΓ, ← hg]
      rfl)
  obtain ⟨z', hz', hzh'⟩ := hmon ((hq.isCoveringMap.liftPath γ e' h0').comp φ)
    (hq.fundamentalGroupToMulOpposite e'
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).unop
    (by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hφ0, hφ1,
        hq.isCoveringMap.liftPath_zero γ e' h0', ← hΓ', ← hg'])
  have hzz : z = z' := Torsion.iCycles_injective _ 1 (hz.trans (hcomp ▸ hz'.symm))
  apply MulOpposite.unop_injective
  rw [unop_op, ← hzh', ← hzz, hzh]
  rfl

end IsMaximalAbelianCovering

namespace IsMaximalAbelianCovering

variable {E Y X : Type u} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
  {p : C(E, X)} {G' : Type*} [Group G'] [MulAction G' Y] {q : C(Y, X)}

/-- Let `q : Y → X` be a quotient covering map for a group `G'` that receives a maximal abelian
covering of `X` by a surjective map over `X`, equivariant along a homomorphism
`κ : H₁(X) → G'`.  Then every path of `Y` from a point to its translate by `g` projects to a
loop whose homology class is sent to `g` by `κ`. -/
theorem exists_cycles_of_map (hp : IsMaximalAbelianCovering p)
    (hq : IsQuotientCoveringMap q G')
    (κ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →* G')
    (π : C(E, Y)) (hπs : Function.Surjective π) (hπ : ∀ a, q (π a) = p a)
    (hπG : ∀ (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (a : E),
      π (c +ᵥ a) = κ (Multiplicative.ofAdd c) • π a)
    (σ : C(stdSimplex ℝ (Fin 2), Y)) (g : G')
    (hσ : σ (stdSimplex.vertex 1) = g • σ (stdSimplex.vertex 0)) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          simplexChain (q.comp σ) ∧
      κ (Multiplicative.ofAdd
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z)) = g := by
  obtain ⟨e, he⟩ := hπs (σ (stdSimplex.vertex 0))
  let φ : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  let ψ : C(unitInterval, stdSimplex ℝ (Fin 2)) :=
    ⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩
  have hφ0 : φ (stdSimplex.vertex 0) = 0 := rfl
  have hψφ : ∀ s, ψ (φ s) = s := fun s => stdSimplexHomeomorphUnitInterval.symm_apply_apply s
  have hψ0 : ψ 0 = stdSimplex.vertex 0 := by rw [← hφ0, hψφ]
  let γ : C(unitInterval, X) := q.comp (σ.comp ψ)
  have h0 : γ 0 = p e := by
    change q (σ (ψ 0)) = p e
    rw [hψ0, ← he, hπ]
  have hΓ : (π ∘ hp.1.isCoveringMap.liftPath γ e h0 : unitInterval → Y) = σ ∘ ψ := by
    refine hq.isCoveringMap.eq_of_comp_eq
      (π.continuous.comp (hp.1.isCoveringMap.liftPath γ e h0).continuous)
      (σ.continuous.comp ψ.continuous) (funext fun t => ?_) 0 ?_
    · change q (π (hp.1.isCoveringMap.liftPath γ e h0 t)) = q (σ (ψ t))
      rw [hπ]
      exact congrFun (hp.1.isCoveringMap.liftPath_lifts γ e h0) t
    · change π (hp.1.isCoveringMap.liftPath γ e h0 0) = σ (ψ 0)
      rw [hp.1.isCoveringMap.liftPath_zero γ e h0, he, hψ0]
  let τ : C(stdSimplex ℝ (Fin 2), E) := (hp.1.isCoveringMap.liftPath γ e h0).comp φ
  have hτ : ∀ s, π (τ s) = σ s := fun s => by
    have := congrFun hΓ (φ s)
    simp only [Function.comp_apply] at this
    rw [hψφ] at this
    exact this
  have hτp : p.comp τ = q.comp σ := ContinuousMap.ext fun s => by
    change p (τ s) = q (σ s)
    rw [← hπ, hτ]
  obtain ⟨d, hd⟩ := hp.exists_vadd_eq (x := τ (stdSimplex.vertex 0))
    (y := τ (stdSimplex.vertex 1)) (by
      rw [← hπ, ← hπ, hτ, hτ, hσ, hq.map_smul])
  obtain ⟨z, hz, hzd⟩ := hp.2.2 τ d hd.symm
  refine ⟨z, hz.trans (by rw [hτp]), ?_⟩
  rw [hzd]
  have := hq.isCancelSMul
  apply IsCancelSMul.right_cancel _ _ (π (τ (stdSimplex.vertex 0)))
  rw [← hπG, hd, hτ, hτ, hσ]

end IsMaximalAbelianCovering
