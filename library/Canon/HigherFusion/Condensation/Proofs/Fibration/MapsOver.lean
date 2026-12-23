import Canon.HigherFusion.Condensation.Proofs.Fibration.RightFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse

/-!
# Maps over a base

The space of maps over a base into the source of a map `p` is the fibre of composition with `p`
over the structure map. Restriction along a map with trivial relative restriction is then a
trivial fibration. For a right fibration this applies to the end of a cylinder in the first
index.

## Main definitions

* `HigherFusion.Condensation.mapsOver p b`: the space of maps over the base.
* `HigherFusion.Condensation.cylinder X`, with its ends and projection.

## Main results

* `HigherFusion.Condensation.RestrictsTrivially.rlp_restrictOver`
* `HigherFusion.Condensation.IsRightFibration.restrictsTrivially_cylinderEnd`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon

section Diagram

variable {J : Type} [SmallCategory J] {E B X X' X'' : J ⥤ SSet.{u}} (p : E ⟶ B)

/-- A map of diagrams as a point of the mapping space. -/
abbrev mapPoint (b : X ⟶ B) : (Δ[0] : SSet.{u}) ⟶ mapSpace X B :=
  SSet.yonedaEquiv.symm (mapSpace.ofHom b)

/-- The space of maps into `E` over the base `B` out of `b : X ⟶ B`. -/
noncomputable def mapsOver (b : X ⟶ B) : SSet.{u} :=
  pullback (mapSpace.postcomp X p) (mapPoint b)

/-- The forgetful map from maps over the base. -/
noncomputable def mapsOver.forget (b : X ⟶ B) : mapsOver p b ⟶ mapSpace X E :=
  pullback.fst _ _

/-- The projection of maps over the base to the point. -/
noncomputable def mapsOver.toPoint (b : X ⟶ B) : mapsOver p b ⟶ (Δ[0] : SSet.{u}) :=
  pullback.snd _ _

/-- The defining square of maps over the base. -/
theorem mapsOver.isPullback (b : X ⟶ B) :
    IsPullback (mapsOver.forget p b) (mapsOver.toPoint p b) (mapSpace.postcomp X p)
      (mapPoint b) :=
  IsPullback.of_hasPullback _ _

/-- A map into maps over the base is determined by the underlying maps. -/
theorem mapsOver.hom_ext {T : SSet.{u}} {b : X ⟶ B} {φ ψ : T ⟶ mapsOver p b}
    (h : φ ≫ mapsOver.forget p b = ψ ≫ mapsOver.forget p b) : φ = ψ :=
  (mapsOver.isPullback p b).hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Restriction of points of mapping spaces. -/
theorem mapPoint_precomp (f : X ⟶ X') (b : X' ⟶ B) :
    mapPoint b ≫ mapSpace.precomp f B = mapPoint (f ≫ b) := by
  rw [mapPoint, SSet.yonedaEquiv_symm_comp, mapSpace.precomp_ofHom]

/-- Restriction of maps over the base along a map over it. -/
noncomputable def restrictOver {b : X ⟶ B} {b' : X' ⟶ B} (f : X ⟶ X') (w : f ≫ b' = b) :
    mapsOver p b' ⟶ mapsOver p b :=
  (mapsOver.isPullback p b).lift (mapsOver.forget p b' ≫ mapSpace.precomp f E)
    (mapsOver.toPoint p b') (by
      rw [Category.assoc, ← postcomp_precomp, ← Category.assoc, (mapsOver.isPullback p b').w,
        Category.assoc, mapPoint_precomp, w])

/-- The underlying maps of a restriction. -/
@[reassoc (attr := simp)]
theorem restrictOver_forget {b : X ⟶ B} {b' : X' ⟶ B} (f : X ⟶ X') (w : f ≫ b' = b) :
    restrictOver p f w ≫ mapsOver.forget p b =
      mapsOver.forget p b' ≫ mapSpace.precomp f E :=
  IsPullback.lift_fst _ _ _ _

variable {p}

variable (p) in
/-- Restriction of maps over the base is a base change of the relative restriction. -/
theorem exists_isPullback_restrictOver (f : X ⟶ X') {b : X ⟶ B} {b' : X' ⟶ B} (w : f ≫ b' = b) :
    ∃ q : mapsOver p b ⟶ pullback (mapSpace.precomp f B) (mapSpace.postcomp X p),
      IsPullback (mapsOver.forget p b') (restrictOver p f w) (relativeRestriction p f) q := by
  let q : mapsOver p b ⟶ pullback (mapSpace.precomp f B) (mapSpace.postcomp X p) :=
    pullback.lift (mapsOver.toPoint p b ≫ mapPoint b') (mapsOver.forget p b) (by
      rw [Category.assoc, mapPoint_precomp, w, (mapsOver.isPullback p b).w])
  have hq : IsPullback q (mapsOver.toPoint p b) (pullback.fst _ _) (mapPoint b') := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (mapSpace.precomp f B) (mapSpace.postcomp X p)).flip
    simp only [q, pullback.lift_snd, mapPoint_precomp, w]
    exact mapsOver.isPullback p b
  refine ⟨q, IsPullback.of_bot ?_ (pullback.hom_ext ?_ ?_) hq⟩
  · rw [relativeRestriction_fst]
    simp only [restrictOver, IsPullback.lift_snd]
    exact mapsOver.isPullback p b'
  · rw [Category.assoc, relativeRestriction_fst, (mapsOver.isPullback p b').w, Category.assoc,
      pullback.lift_fst, ← Category.assoc, restrictOver, IsPullback.lift_snd]
  · rw [Category.assoc, relativeRestriction_snd, Category.assoc, pullback.lift_snd,
      restrictOver_forget]

/-- Restriction of maps over the base along a monomorphism is a Kan fibration over an injective
fibration. -/
theorem fibration_restrictOver (hp : IsInjectiveFibration p) (f : X ⟶ X') [Mono f] {b : X ⟶ B}
    {b' : X' ⟶ B} (w : f ≫ b' = b) : Fibration (restrictOver p f w) := by
  obtain ⟨q, hq⟩ := exists_isPullback_restrictOver p f w
  exact (fibration_iff _).2 (MorphismProperty.of_isPullback hq
    ((fibration_iff _).1 (fibration_relativeRestriction hp f)))

/-- Restriction of maps over the base along a map with trivial relative restriction is a
trivial fibration. -/
theorem RestrictsTrivially.rlp_restrictOver {f : X ⟶ X'} (hf : RestrictsTrivially p f)
    {b : X ⟶ B} {b' : X' ⟶ B} (w : f ≫ b' = b) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictOver p f w) := by
  obtain ⟨q, hq⟩ := exists_isPullback_restrictOver p f w
  exact MorphismProperty.of_isPullback hq hf

/-- The space of maps over the base is a Kan complex over an injective fibration. -/
theorem kanComplex_mapsOver (hp : IsInjectiveFibration p) (b : X ⟶ B) :
    SSet.KanComplex (mapsOver p b) := by
  have := hp.fibration_postcomp X
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := by
    rw [SSet.KanComplex.iff]
    intro k i σ₀ _
    exact ⟨SSet.stdSimplex.isTerminalObj₀.from _, fun _ _ =>
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hsnd := fibration_pullback_snd (mapSpace.postcomp X p) (mapPoint b)
  have : Fibration (mapsOver.toPoint p b) := hsnd
  exact isFibrant_of_fibration (mapsOver.toPoint p b)

end Diagram

section Cylinder

variable {n : ℕ} {X X' : MultiSimplicialSpace.{u} (n + 1)}

/-- The cylinder of a diagram: its product with the interval in the first index. -/
abbrev cylinder (X : MultiSimplicialSpace.{u} (n + 1)) : MultiSimplicialSpace.{u} (n + 1) :=
  (rowShape (fun _ => ⦋0⦌)).obj Δ[1] ⊗ X

/-- The map of a diagram to the point read in the first index. -/
def rowPoint (X : MultiSimplicialSpace.{u} (n + 1)) :
    X ⟶ (rowShape (fun _ => ⦋0⦌)).obj Δ[0] where
  app b :=
    { app := fun m => ↾fun _ => (⟨fun _ => SimplexCategory.const _ _ 0⟩,
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      naturality := fun _ _ _ => rfl }
  naturality {b b'} _ := by
    refine SSet.hom_ext fun m => ?_
    ext x
    exact Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- The end `v` of a cylinder. -/
def cylinderEnd (X : MultiSimplicialSpace.{u} (n + 1)) (v : Fin 2) : X ⟶ cylinder X :=
  lift (rowPoint X ≫ (rowShape (fun _ => ⦋0⦌)).map
    (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))) (𝟙 X)

/-- The projection of a cylinder. -/
abbrev cylinderProj (X : MultiSimplicialSpace.{u} (n + 1)) : cylinder X ⟶ X :=
  snd _ _

/-- An end of a cylinder is a section of the projection. -/
@[reassoc (attr := simp)]
theorem cylinderEnd_proj (X : MultiSimplicialSpace.{u} (n + 1)) (v : Fin 2) :
    cylinderEnd X v ≫ cylinderProj X = 𝟙 X :=
  CartesianMonoidalCategory.lift_snd _ _

namespace IsRightFibration

variable {E B : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B} (hp : IsRightFibration p)
  (hB : IsInjectivelyFibrant B)

include hp hB

/-- Relative restriction to the final end of a cylinder is trivial. -/
theorem restrictsTrivially_cylinderEnd (X : MultiSimplicialSpace.{u} (n + 1)) :
    RestrictsTrivially p (cylinderEnd X 1) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := Condensation.lastVertex ⦋1⦌
  let e₀ : Arrow.mk ((𝟙_ SSet.{u}) ◁ v) ≅ Arrow.mk v :=
    Arrow.isoMk (λ_ _) (λ_ _) (leftUnitor_naturality v).symm
  have hv : SSet.rightAnodyne v :=
    (SSet.rightAnodyne.arrow_mk_iso_iff e₀).1 (rightAnodyne_whiskerLeft_lastVertex _ _)
  have h := hp.restrictsTrivially_product hB hv X
  let P := (rowShape (fun _ : Fin (n + 1) => ⦋0⦌)).obj (Δ[0] : SSet.{u})
  let e : Arrow.mk (cylinderEnd X 1) ≅
      Arrow.mk ((rowShape (fun _ => ⦋0⦌)).map v ▷ X) :=
    Arrow.isoMk
      { hom := lift (rowPoint X) (𝟙 X)
        inv := snd P X
        hom_inv_id := CartesianMonoidalCategory.lift_snd _ _
        inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by
          rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
          refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
          ext x
          exact Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _))
            (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))) (by simp [P]) }
      (Iso.refl _) (CartesianMonoidalCategory.hom_ext _ _
        (by simp [cylinderEnd, v, Condensation.lastVertex]) (by simp [cylinderEnd]))
  exact (restrictsTrivially_iff p _).2 fun _ _ i hi =>
    (HasLiftingProperty.iff_of_arrow_iso_left e _).2 ((restrictsTrivially_iff p _).1 h i hi)

end IsRightFibration

end Cylinder

end HigherFusion.Condensation
