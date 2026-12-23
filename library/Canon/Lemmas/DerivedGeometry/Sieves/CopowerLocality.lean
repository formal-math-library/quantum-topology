import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CopowerDescent
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.LocalAlongTransformation
import Canon.Lemmas.InfinityCat.MarkedDescent.InitialObject

/-!
# Locality along the copowers of an object

In a quasicategory `L` over `B` let `F` send each finite set to the coproduct of copies of its
value at the point, the empty one to an initial object.  A left fibration over `B` is local along
the objects receiving a map from the value at the point exactly when it is local along the levels
of the augmented cosimplicial object of `F`.

## Main results

* `DerivedGeometry.isLocalAlong_levels_iff_receiving`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace DerivedGeometry

/-- The simplices among the augmented simplices. -/
abbrev augmentationLevels :
    AsSmall.{u} SimplexCategory ⥤ AsSmall.{u} AugmentedSimplexCategory :=
  AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up

/-- A diagram on finite sets, on the augmented simplices. -/
abbrev augmentedCopowers {L : SSet.{u}} (F : nerve FintypeCat.Skeleton.{u} ⟶ L) :
    nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ L :=
  nerveMap (AsSmall.down ⋙ augmentedSimplexToFin :
    AsSmall.{u} AugmentedSimplexCategory ⥤ FintypeCat.Skeleton.{u}) ≫ F

/-- The objects receiving a map from an object are the image of the slice under it. -/
theorem imageVertices_forget_eq {L : SSet.{u}} [Quasicategory L] (s : L _⦋0⦌) :
    imageVertices (altSlice.forget (SSet.const s : Δ[0] ⟶ L)) =
      {z | Nonempty (SSet.Edge s z)} := by
  refine Set.ext fun z => ⟨?_, fun ⟨e⟩ =>
    ⟨altSlice.edgeVertex s e, SSet.yonedaEquiv_const z⟩⟩
  rintro ⟨w, rfl⟩
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one
    (altSlice.coconeVertexOf (p := (SSet.const s : Δ[0] ⟶ L)) (SSet.const s) s
      (comp_const _ _) (comp_const _ _)) w
  obtain ⟨τ, hτ⟩ := HomInitial.isStronglyInitial_identity s 0 σ h₀
  let p := altSlice.forget (SSet.const s : Δ[0] ⟶ L)
  exact ⟨((edgeOfHom τ).map p).ofEq
    ((congrArg (p.app (op ⦋0⦌)) ((congrArg (fun φ => φ.app _ (boundaryVertex 0 0)) hτ).trans h₀)).trans
      (SSet.yonedaEquiv_const s))
    (congrArg (p.app (op ⦋0⦌)) ((congrArg (fun φ => φ.app _ (boundaryVertex 0 1)) hτ).trans h₁))⟩

variable {L B : SSet.{u}} [Quasicategory L] [Quasicategory B] {M : Over B}

/-- **Locality along the levels is locality along the objects receiving a map from the value at
the point.** -/
theorem isLocalAlong_levels_iff_receiving (hM : leftFibrations M.hom) (π : L ⟶ B)
    (F : nerve FintypeCat.Skeleton.{u} ⟶ L)
    (hF : ∀ n, IsColimitCocone (nerveCocone (pointsCofan n) ≫ F)
      (F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n)))) :
    IsLocalAlong (Over.homMk (nerveMap augmentationLevels) rfl :
        Over.mk (nerveMap augmentationLevels ≫ augmentedCopowers F ≫ π) ⟶
          Over.mk (augmentedCopowers F ≫ π)) M ↔
      IsLocalAlong (Over.homMk (InfinityCat.fullSubcomplex L
          {z | Nonempty (SSet.Edge (copowerPointValue F) z)}).ι rfl :
        Over.mk ((InfinityCat.fullSubcomplex L
          {z | Nonempty (SSet.Edge (copowerPointValue F) z)}).ι ≫ π) ⟶ Over.mk π) M := by
  have hq : IsCoCartesianFibration M.hom := hM.isCoCartesianFibration
  rw [← descends_iff_isLocalAlong hM, ← descends_iff_isLocalAlong hM, ← imageVertices_forget_eq,
    descends_iff_of_copowers F hq π hF]
  let star : AsSmall.{u} AugmentedSimplexCategory := AsSmall.up.obj WithInitial.star
  have hinit : Limits.IsInitial star :=
    Limits.IsInitial.ofUniqueHom (fun _ => AsSmall.up.map (WithInitial.starInitial.to _))
      fun _ _ => ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)
  have : IsEmpty ((nerve (Discrete (ULift.{u} (Fin 0))) : SSet.{u}) _⦋0⦌) :=
    ⟨fun x => (x.obj 0).as.down.elim0⟩
  have hstar : IsStronglyInitial
      ((augmentedCopowers F).app (op ⦋0⦌) (nerveEquiv.symm star)) :=
    (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 (hF 0)
  have h₁ : Descends M.hom π (augmentedCopowers F) := by
    refine MarkedPair.Descends.of_comp_right
      (MarkedPair.descends_initialObject hq _ hinit) ?_
    refine (congrArg (Descends _ _) (const_comp (X := (Δ[0] : SSet.{u})) _ _)).mpr ?_
    have := mono_of_point (SSet.const ((augmentedCopowers F).app (op ⦋0⦌)
      (nerveEquiv.symm star)) : Δ[0] ⟶ L)
    refine MarkedPair.descends_of_leftAnodyne hq ?_ _
    exact (SSet.yonedaEquiv_symm_zero ((augmentedCopowers F).app (op ⦋0⦌)
      (nerveEquiv.symm star))) ▸ hstar.leftAnodyne
  have hl : nerveMap augmentationLevels.{u} ≫ augmentedCopowers F =
      nerveMap smallSimplexToFin ≫ F := by
    rw [augmentedCopowers, ← Category.assoc]
    rfl
  rw [← hl]
  exact ⟨fun h => h₁.comp h, fun h => MarkedPair.Descends.of_comp_left h₁ h⟩

end DerivedGeometry
