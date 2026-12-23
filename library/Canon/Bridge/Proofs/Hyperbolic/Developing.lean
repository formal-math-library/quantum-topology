import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Hyperbolic.DeformationSpace
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation

/-!
# Developing pairs in the two models of hyperbolic 3-space

A developing pair for the group of a complete structure, given in the second model of hyperbolic
3-space, becomes a developing pair of the first model by changing coordinates.

## Main definitions

* `Hyperbolic.DevelopingPair.ofOther`: the change of model of a developing pair.

## Main results

* `Hyperbolic.DevelopingPair.ofOther_eq_developingPair`: the pair developed by the identity is
  that of the complete structure.
* `Hyperbolic.DevelopingPair.continuousOn_ofOther`: a family of pairs that depends continuously
  on parameter and point is continuous for the topology of compact convergence.
-/

noncomputable section

open Set Topology

namespace Hyperbolic

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The developing pair with the same coordinates in the first model. -/
def ofOther (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) :
    DevelopingPair S.universalCovering.homeomorph :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance
    (fun p => UpperHalfSpace.toOther.symm (D.developingMap (UpperHalfSpace.toOther p)))
    ((isometryGroupEquiv.symm.toMonoidHom.comp D.holonomy).comp
      (otherGroupEquiv S.Γ).toMonoidHom)
    ((UpperHalfSpace.toOther.symm.toHomeomorph.isLocalHomeomorph.comp
      D.isLocalHomeomorph).comp UpperHalfSpace.toOther.toHomeomorph.isLocalHomeomorph)
    (fun γ p => by
      show _ = UpperHalfSpace.toOther.symm
        (D.holonomy (otherGroupEquiv S.Γ γ) (UpperHalfSpace.toOther
          (UpperHalfSpace.toOther.symm (D.developingMap (UpperHalfSpace.toOther p)))))
      rw [IsometryEquiv.apply_symm_apply, ← D.map_smul, otherGroupEquiv_smul]
      rfl)

/-- The developing map of the changed pair. -/
@[simp]
theorem ofOther_dev (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) (p : UpperHalfSpace) :
    (ofOther S D).dev p =
      UpperHalfSpace.toOther.symm (D.developingMap (UpperHalfSpace.toOther p)) :=
  rfl

/-- The holonomy of the changed pair. -/
@[simp]
theorem ofOther_hol (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) (γ : S.Γ) :
    (ofOther S D).hol γ = isometryGroupEquiv.symm (D.holonomy (otherGroupEquiv S.Γ γ)) :=
  rfl

/-- A pair developed by the identity is that of the complete structure. -/
theorem ofOther_eq_developingPair {D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)}
    (hD : D.developingMap = id) : ofOther S D = S.developingPair := by
  have hhol : ∀ δ, D.holonomy δ = δ.1 := fun δ => IsometryEquiv.ext fun p => by
    have h := D.map_smul δ p
    rw [hD] at h
    exact h.symm
  have hdev : (fun p => UpperHalfSpace.toOther.symm (D.developingMap (UpperHalfSpace.toOther p))) =
      id := funext fun p => by simp [hD]
  have hγ : (isometryGroupEquiv.symm.toMonoidHom.comp D.holonomy).comp
      (otherGroupEquiv S.Γ).toMonoidHom = S.Γ.subtype := MonoidHom.ext fun γ => by
    show isometryGroupEquiv.symm (D.holonomy (otherGroupEquiv S.Γ γ)) = γ.1
    rw [hhol]
    exact isometryGroupEquiv.symm_apply_apply γ.1
  unfold ofOther CompleteStructure.developingPair
  congr 1

/-- A family of pairs that depends continuously on parameter and point is continuous. -/
theorem continuousOn_ofOther {A : Type*} [TopologicalSpace A] {U : Set A}
    {F : A → Canon.HyperbolicDevelopingPair (otherGroup S.Γ)}
    (hF : ContinuousOn (fun x : A × Canon.UpperHalfSpace3 => (F x.1).developingMap x.2)
      (U ×ˢ univ)) :
    ContinuousOn (fun a => ofOther S (F a)) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  have h1 : Continuous fun x : U × UpperHalfSpace => ((x.1 : A), UpperHalfSpace.toOther x.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (UpperHalfSpace.toOther.continuous.comp continuous_snd)
  exact UpperHalfSpace.toOther.symm.continuous.comp
    (hF.comp_continuous h1 fun x => ⟨x.1.2, trivial⟩)

end DevelopingPair

end Hyperbolic

end
