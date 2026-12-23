/-
Uniqueness of the maximal abelian covering.
-/
import Canon.Topology.MaximalAbelianCovering
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Torsion.Bridge

/-!
# Uniqueness of the maximal abelian covering

Two maximal abelian coverings of a locally path-connected space are isomorphic: the lift of a
loop ends at the translate of its starting point by the homology class of the loop, so the two
coverings have the same holonomy, and quotient covering maps with the same holonomy are
isomorphic by an equivariant homeomorphism over the base.

## Main results

* `IsMaximalAbelianCovering.eq_of_comp_eq`: paths in two maximal abelian coverings with the same
  projection end at the translates by the same class.
* `IsMaximalAbelianCovering.fundamentalGroupToMulOpposite_eq`: the holonomies agree.
* `IsMaximalAbelianCovering.exists_homeomorph`: the isomorphism, with prescribed value at one
  point.
-/

universe u

open CategoryTheory AlgebraicTopology Set Topology

namespace IsMaximalAbelianCovering

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E']
  {p : C(E, X)} {p' : C(E', X)}

/-- Paths in two maximal abelian coverings with the same projection, each ending at a translate
of its starting point, end at the translates by the same homology class. -/
theorem eq_of_comp_eq (hp : IsMaximalAbelianCovering p) (hp' : IsMaximalAbelianCovering p')
    {σ : C(stdSimplex ℝ (Fin 2), E)} {σ' : C(stdSimplex ℝ (Fin 2), E')}
    (hσ : p.comp σ = p'.comp σ')
    {h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h1 : σ (stdSimplex.vertex 1) = h +ᵥ σ (stdSimplex.vertex 0))
    (h1' : σ' (stdSimplex.vertex 1) = h' +ᵥ σ' (stdSimplex.vertex 0)) : h = h' := by
  obtain ⟨z, hz, hzh⟩ := hp.2.2 σ h h1
  obtain ⟨z', hz', hzh'⟩ := hp'.2.2 σ' h' h1'
  rw [← hzh, ← hzh', Torsion.iCycles_injective _ 1 (hz.trans (hσ ▸ hz'.symm))]

/-- The holonomies of two maximal abelian coverings of one space, at points over the same
point, agree. -/
theorem fundamentalGroupToMulOpposite_eq (hp : IsMaximalAbelianCovering p)
    (hp' : IsMaximalAbelianCovering p') {x : X} (e : p ⁻¹' {x}) (e' : p' ⁻¹' {x}) :
    hp.1.toMultiplicative.fundamentalGroupToMulOpposite e =
      hp'.1.toMultiplicative.fundamentalGroupToMulOpposite e' := by
  ext γ
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  have hg := hp.1.toMultiplicative.unop_fundamentalGroupToMulOpposite_smul (e := e)
    (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have hg' := hp'.1.toMultiplicative.unop_fundamentalGroupToMulOpposite_smul (e := e')
    (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have h0 : (γ : C(unitInterval, X)) 0 = p e := γ.source.trans e.2.symm
  have h0' : (γ : C(unitInterval, X)) 0 = p' e' := γ.source.trans e'.2.symm
  have hΓ := hp.1.isCoveringMap.monodromy_mk_eq_of_lift γ e
    (hp.1.isCoveringMap.liftPath γ e h0).continuous
    (fun t => congrFun (hp.1.isCoveringMap.liftPath_lifts γ e h0) t)
    (hp.1.isCoveringMap.liftPath_zero γ e h0)
  have hΓ' := hp'.1.isCoveringMap.monodromy_mk_eq_of_lift γ e'
    (hp'.1.isCoveringMap.liftPath γ e' h0').continuous
    (fun t => congrFun (hp'.1.isCoveringMap.liftPath_lifts γ e' h0') t)
    (hp'.1.isCoveringMap.liftPath_zero γ e' h0')
  let φ : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have hφ0 : φ (stdSimplex.vertex 0) = 0 := rfl
  have hφ1 : φ (stdSimplex.vertex 1) = 1 := rfl
  have hcomp : p.comp ((hp.1.isCoveringMap.liftPath γ e h0).comp φ) =
      p'.comp ((hp'.1.isCoveringMap.liftPath γ e' h0').comp φ) :=
    ContinuousMap.ext fun s =>
      (congrFun (hp.1.isCoveringMap.liftPath_lifts γ e h0) (φ s)).trans
        (congrFun (hp'.1.isCoveringMap.liftPath_lifts γ e' h0') (φ s)).symm
  have key := eq_of_comp_eq hp hp' hcomp
    (h := Multiplicative.toAdd (MulOpposite.unop
      (hp.1.toMultiplicative.fundamentalGroupToMulOpposite e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
    (h' := Multiplicative.toAdd (MulOpposite.unop
      (hp'.1.toMultiplicative.fundamentalGroupToMulOpposite e'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
    (by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hφ0, hφ1,
        hp.1.isCoveringMap.liftPath_zero γ e h0, ← hΓ, ← hg]
      rfl)
    (by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hφ0, hφ1,
        hp'.1.isCoveringMap.liftPath_zero γ e' h0', ← hΓ', ← hg']
      rfl)
  exact MulOpposite.unop_injective (Multiplicative.toAdd.injective key)

/-- **Uniqueness of the maximal abelian covering.** Two maximal abelian coverings of a locally
path-connected space are isomorphic: for points `a`, `a'` over one point of the base there is a
homeomorphism of the total spaces over the base that commutes with the translations by the
classes of `H₁(X)` and sends `a` to `a'`. -/
theorem exists_homeomorph [LocallyPathConnectedSpace X] (hp : IsMaximalAbelianCovering p)
    (hp' : IsMaximalAbelianCovering p') {a : E} {a' : E'} (ha : p a = p' a') :
    ∃ Φ : E ≃ₜ E', (∀ y, p' (Φ y) = p y) ∧
      (∀ (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (y : E),
        Φ (h +ᵥ y) = h +ᵥ Φ y) ∧
      Φ a = a' := by
  have := hp.2.1
  have : PathConnectedSpace X := hp.1.surjective.pathConnectedSpace p.continuous
  obtain ⟨φ, hφ, hφp, hφG, hφe⟩ := IsQuotientCoveringMap.exists_equivariant_map
    hp.1.toMultiplicative hp'.1.toMultiplicative (⟨a, rfl⟩ : p ⁻¹' {p a}) ⟨a', ha.symm⟩
    (fundamentalGroupToMulOpposite_eq hp hp' _ _)
  have hh := IsQuotientCoveringMap.isHomeomorph_of_equivariant hp.1.toMultiplicative
    hp'.1.toMultiplicative hφ hφG hφp
  exact ⟨hh.homeomorph φ, hφp, fun h y => hφG (Multiplicative.ofAdd h) y, hφe⟩

/-- A homeomorphism over the base between the total spaces of two maximal abelian coverings is
determined by its value at one point. -/
theorem homeomorph_ext (hp : IsMaximalAbelianCovering p) (hp' : IsMaximalAbelianCovering p')
    {Φ Ψ : E ≃ₜ E'} (hΦ : ∀ y, p' (Φ y) = p y) (hΨ : ∀ y, p' (Ψ y) = p y) {a : E}
    (h : Φ a = Ψ a) : Φ = Ψ := by
  have := hp.2.1
  exact Homeomorph.ext fun y => congrFun (hp'.1.isCoveringMap.eq_of_comp_eq Φ.continuous
    Ψ.continuous (funext fun y => (hΦ y).trans (hΨ y).symm) a h) y

end IsMaximalAbelianCovering
