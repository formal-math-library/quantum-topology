/-
The cones over a diagram are the objects of the fat slice over it.
-/
import Canon.InfinityCat.OverSlice
import Canon.Lemmas.InfinityCat.CatLimits.ConeSpaceCylinder

/-!
# The space of cones is the fat slice

The `∞`-category of cones over a diagram `p : K ⟶ X` is formed as a pullback of functor
`∞`-categories. It is isomorphic to the fat slice `X // p`, over `X`: a simplex is a map
`(Δ[n] ⊗ K) ⊗ Δ[1] ⟶ X`, the legs, from an apex `Δ[n] ⟶ X` to the diagram.

## Main results

* `Checks.ConeSpaceSlice.toSlice p`, `Checks.ConeSpaceSlice.isIso_toSlice`: the map from the cones
  to the fat slice is an isomorphism.
* `Checks.ConeSpaceSlice.toSlice_forget`: it lies over `X`.
* `Checks.ConeSpaceSlice.toSlice_app_zero`: it keeps the legs of a cone.
-/

universe u

open CategoryTheory SSet InfinityCat MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace Checks.ConeSpaceSlice

variable {K X : SSet.{u}} (p : K ⟶ X)

/-- The map from the cones over `p` to the fat slice over `p`: a simplex goes to the pair of its
legs and its apex. -/
noncomputable def toSlice : coneSpace p ⟶ altSliceOver p where
  app n := ↾fun s => ⟨⟨coneSpaceCylinder (yonedaEquiv.symm s),
      yonedaEquiv.symm s ≫ pullback.snd _ _⟩,
    ι₀_coneSpaceCylinder _, ι₁_coneSpaceCylinder _⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext ?_ ?_)
    · change coneSpaceCylinder (yonedaEquiv.symm ((coneSpace p).map φ s)) =
        ((stdSimplex.map φ.unop ▷ K) ▷ Δ[1]) ≫ coneSpaceCylinder (yonedaEquiv.symm s)
      rw [← coneSpaceCylinder_comp]
      exact congrArg coneSpaceCylinder (yonedaEquiv_symm_naturality_left φ.unop s).symm
    · change yonedaEquiv.symm ((coneSpace p).map φ s) ≫ pullback.snd _ _ =
        stdSimplex.map φ.unop ≫ yonedaEquiv.symm s ≫ pullback.snd _ _
      rw [← Category.assoc]
      exact congrArg (· ≫ pullback.snd _ _) (yonedaEquiv_symm_naturality_left φ.unop s).symm

/-- **The space of cones over a diagram is the fat slice over it.** -/
instance isIso_toSlice : IsIso (toSlice p) := by
  have : ∀ n, IsIso ((toSlice p).app n) := fun n => by
    rw [isIso_iff_bijective]
    constructor
    · intro s s' h
      apply yonedaEquiv.symm.injective
      exact coneSpace_hom_ext_cylinder (congrArg (fun t => t.1.1) h)
        (congrArg (fun t => t.1.2) h)
    · rintro ⟨⟨G, v⟩, h₀, h₁⟩
      obtain ⟨f, hf, hv⟩ := exists_coneSpaceCylinder_eq G v h₀ h₁
      refine ⟨yonedaEquiv f, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change coneSpaceCylinder (yonedaEquiv.symm (yonedaEquiv f)) = G
        rw [Equiv.symm_apply_apply, hf]
      · change yonedaEquiv.symm (yonedaEquiv f) ≫ pullback.snd _ _ = v
        rw [Equiv.symm_apply_apply, hv]
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphism from the cones to the fat slice keeps the apex. -/
theorem toSlice_forget : toSlice p ≫ altSliceOver.forget p = pullback.snd _ _ := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  change yonedaEquiv (yonedaEquiv.symm s ≫ pullback.snd _ _) = _
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- On objects, the isomorphism from the cones to the fat slice keeps the legs. -/
theorem toSlice_app_zero (c : (coneSpace p) _⦋0⦌) :
    ((toSlice p).app _ c).1.1 =
      coneShuffle K Δ[0] ≫ uncurry (uncurry (yonedaEquiv.symm (coneLegs c))) := by
  refine congrArg (fun f => coneShuffle K Δ[0] ≫ uncurry (uncurry f))
    (yonedaEquiv.injective ?_)
  exact ((yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).trans
    (Equiv.apply_symm_apply _ _).symm

end Checks.ConeSpaceSlice
