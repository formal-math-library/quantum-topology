/-
Families of theories of curves with homotopies of their images, as maps with paths of their images.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.FamilyPairs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ReadingFibres
import Canon.Lemmas.HigherCat.MappingFibres

/-!
# Families over a change of targets as maps out of products

Families of coherent transformations over `K`, with homotopies of their images to a constant one,
are the maps out of the product with `K` into cobar constructions with paths of their images to
the map of that one, naturally in `K` and in squares of targets.  For theories of curves in two
directions these are the maps with paths of their images of the circle frame, and a family read
through the first row whose image stands still goes to its map with the constant path.

## Main definitions

* `FusionFieldTheory.familyFibreIso`: the identification `familyFibre` is invertible.
* `FusionFieldTheory.CircleValue.imageTransfer`: it, at theories of curves.

## Main results

* `FusionFieldTheory.familyFibre_point`, `familyFibre_precomp`, `familyFibre_map`: naturality.
* `FusionFieldTheory.CircleValue.imageTransfer_rowTheories`: **families read through the row.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {F G G' H H' : J ⥤ SSet.{0}} {K K' : SSet.{0}}

/-- A path of families read as a path of maps. -/
theorem ofHom_ihom_map {X Y : SSet.{0}} (γ : Δ[1] ⟶ X) (f : X ⟶ Y) :
    pathSpace.ofHom γ ≫ (ihom Δ[1]).map f = pathSpace.ofHom (γ ≫ f) := by
  rw [pathSpace.ofHom, pathSpace.ofHom, ← curry_natural_right, Category.assoc]

/-- The constant family at a transformation is the constant map at its natural map. -/
theorem constMapPoint_familyMaps (z : coherentNat F G _⦋0⦌) :
    constMapPoint K z ≫ (familyMaps K F G).hom =
      SSet.const (Canon.mapSpace.ofHom (Canon.mapSpace.proj F K ≫ strictHom z)) := by
  rw [constMapPoint, ← SSet.comp_const (fst K Δ[0]) z, familyMaps_curry,
    strictHom_familyTheory_const]

/-- **Families with homotopies of their images are maps with paths of their images**: the
identification `familyFibre` is invertible. -/
def familyFibreIso (K : SSet.{0}) (Ψ : G ⟶ G') (z : coherentNat F G' _⦋0⦌) :
    mappingFibre K (coherentNat.postcomp F Ψ) z ≅
      hoFiber (Canon.mapSpace.postcomp (F ⋙ tensorRight K) (Canon.InjectiveReplacement.map Ψ))
        (Canon.mapSpace.ofHom (Canon.mapSpace.proj F K ≫ strictHom z)) where
  hom := familyFibre Ψ z
  inv := hoPullback.map (familyMaps K F G).inv (𝟙 _) (familyMaps K F G').inv
    (by rw [Iso.comp_inv_eq, Category.assoc, familyMaps_postcomp, Iso.inv_hom_id_assoc])
    (by rw [Category.id_comp, Iso.comp_inv_eq, constMapPoint_familyMaps])
  hom_inv_id := by
    refine (hoPullback.map_comp _ _ _ (familyMaps_postcomp Ψ)
      ((constMapPoint_familyMaps z).trans (Category.id_comp _).symm) _ _ _ _ _).trans ?_
    simp only [Iso.hom_inv_id, Category.comp_id]
    exact hoPullback.map_id _ _
  inv_hom_id := by
    refine (hoPullback.map_comp _ _ _ _ _ _ _ _ (familyMaps_postcomp Ψ)
      ((constMapPoint_familyMaps z).trans (Category.id_comp _).symm)).trans ?_
    simp only [Iso.inv_hom_id, Category.comp_id]
    exact hoPullback.map_id _ _

/-- A family with a homotopy goes to its map with the path of the homotopy. -/
theorem familyFibre_point (Ψ : G ⟶ G') {z : coherentNat F G' _⦋0⦌} (x : K ⟶ coherentNat F G)
    (h : K ⊗ (Δ[1] : SSet.{0}) ⟶ coherentNat F G')
    (h₀ : SSet.ι₀ ≫ h = x ≫ coherentNat.postcomp F Ψ) (h₁ : SSet.ι₁ ≫ h = SSet.const z) :
    (mappingFibre.point x h h₀ h₁ ≫ familyFibre (K := K) Ψ z) ≫ hoPullback.fst _ _ =
        SSet.const (Canon.mapSpace.ofHom (strictHom (familyTheory x))) ∧
      (mappingFibre.point x h h₀ h₁ ≫ familyFibre (K := K) Ψ z) ≫ hoPullback.path _ _ =
        pathSpace.ofHom (curry h ≫ (familyMaps K F G').hom) := by
  refine ⟨?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _
      (familyMaps_postcomp Ψ) ((constMapPoint_familyMaps z).trans (Category.id_comp _).symm))).trans
      ((hoPullback.mk_fst_assoc _ _ _ _ _ _).trans (familyMaps_curry x)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_path _ _ _
      (familyMaps_postcomp Ψ) ((constMapPoint_familyMaps z).trans (Category.id_comp _).symm))).trans
      ((hoPullback.mk_path_assoc _ _ _ _ _ _).trans (ofHom_ihom_map _ _)))

/-- A family whose image stands still goes to its map with the constant path. -/
theorem familyFibre_point_still (Ψ : G ⟶ G') {z : coherentNat F G' _⦋0⦌}
    (x : K ⟶ coherentNat F G) (hx : x ≫ coherentNat.postcomp F Ψ = SSet.const z) :
    mappingFibre.point (f := coherentNat.postcomp F Ψ) x (SSet.const z)
        ((SSet.comp_const _ _).trans hx.symm) (SSet.comp_const _ _) ≫ familyFibre (K := K) Ψ z =
      hoPullback.lift (a := SSet.const (Canon.mapSpace.ofHom (strictHom (familyTheory x))))
        (b := 𝟙 _) (by
          rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.postcomp_ofHom,
            ← strictHom_familyTheory_postcomp, hx, strictHom_familyTheory_const]) := by
  obtain ⟨e₁, e₂⟩ := familyFibre_point Ψ (z := z) x (SSet.const z)
    ((SSet.comp_const _ _).trans hx.symm) (SSet.comp_const _ _)
  refine hoPullback.hom_ext ?_ ?_ ?_
  · exact e₁.trans (hoPullback.lift_fst _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine e₂.trans (Eq.trans ?_ (hoPullback.lift_path _).symm)
    have e : curry (SSet.const z : K ⊗ (Δ[1] : SSet.{0}) ⟶ coherentNat F G') =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ constMapPoint K z := by
      rw [constMapPoint, ← curry_natural_left, SSet.comp_const]
    rw [e, Category.assoc, constMapPoint_familyMaps, SSet.comp_const]
    have ex : (SSet.const (Canon.mapSpace.ofHom (strictHom (familyTheory x))) :
          (Δ[0] : SSet.{0}) ⟶ _) ≫
        Canon.mapSpace.postcomp _ (Canon.InjectiveReplacement.map Ψ) =
      SSet.const (Canon.mapSpace.ofHom (Canon.mapSpace.proj F K ≫ strictHom z)) := by
      rw [SSet.const_comp, Canon.mapSpace.postcomp_ofHom, ← strictHom_familyTheory_postcomp, hx,
        strictHom_familyTheory_const]
    refine Eq.trans ?_ ((congrArg (· ≫ pathSpace.const _) ex).symm.trans (Category.assoc _ _ _))
    refine uncurry_injective ?_
    rw [pathSpace.ofHom, uncurry_curry, uncurry_natural_left, pathSpace.const, uncurry_curry,
      whiskerLeft_snd, SSet.comp_const, SSet.comp_const]

/-- The identification is natural in the parameters. -/
theorem familyFibre_precomp (Ψ : G ⟶ G') (z : coherentNat F G' _⦋0⦌) (k : K' ⟶ K) :
    mappingFibre.precomp k ≫ familyFibre (K := K') Ψ z =
      familyFibre (K := K) Ψ z ≫ hoPullback.map
        (Canon.mapSpace.precomp (Functor.whiskerLeft F ((tensoringRight SSet.{0}).map k)) _) (𝟙 _)
        (Canon.mapSpace.precomp (Functor.whiskerLeft F ((tensoringRight SSet.{0}).map k)) _)
        (by ext l x; rfl)
        (by
          rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.precomp_ofHom]
          refine congrArg (fun t ↦ SSet.const (Canon.mapSpace.ofHom t)) ?_
          rw [← strictHom_familyTheory_const, ← strictHom_familyTheory_comp, SSet.comp_const,
            strictHom_familyTheory_const]) := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ (familyMaps_postcomp Ψ)
      ((constMapPoint_familyMaps z).trans (Category.id_comp _).symm)).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ (familyMaps_postcomp Ψ)
      ((constMapPoint_familyMaps z).trans (Category.id_comp _).symm) _ _ _ _ _).symm)
  congr 1
  · exact familyMaps_pre k
  · exact familyMaps_pre k

/-- The identification is natural in squares of targets. -/
theorem familyFibre_map {Ψ : G ⟶ G'} {Ψ' : H ⟶ H'} (a : G ⟶ H) (b : G' ⟶ H')
    (w : Ψ ≫ b = a ≫ Ψ') {z : coherentNat F G' _⦋0⦌} {z' : coherentNat F H' _⦋0⦌}
    (hz : (coherentNat.postcomp F b).app (op ⦋0⦌) z = z') :
    mappingFibre.map (f := coherentNat.postcomp F Ψ) (f' := coherentNat.postcomp F Ψ')
        (coherentNat.postcomp F a) (coherentNat.postcomp F b)
        (by rw [← coherentNat.postcomp_comp, ← coherentNat.postcomp_comp, w]) hz ≫
        familyFibre (K := K) Ψ' z' =
      familyFibre (K := K) Ψ z ≫ hoPullback.map
        (Canon.mapSpace.postcomp _ (Canon.InjectiveReplacement.map a)) (𝟙 _)
        (Canon.mapSpace.postcomp _ (Canon.InjectiveReplacement.map b))
        (by
          ext l x
          refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          rw [← Canon.InjectiveReplacement.map_comp, ← Canon.InjectiveReplacement.map_comp, w])
        (by
          rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.postcomp_ofHom, Category.assoc,
            ← strictHom_postcomp, hz]) := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ (familyMaps_postcomp Ψ')
      ((constMapPoint_familyMaps z').trans (Category.id_comp _).symm)).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ (familyMaps_postcomp Ψ)
      ((constMapPoint_familyMaps z).trans (Category.id_comp _).symm) _ _ _ _ _).symm)
  congr 1
  · exact familyMaps_postcomp a
  · exact familyMaps_postcomp b

namespace CircleValue

open CobordismLow
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)

variable {L C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {Ψ : L ⟶ C}

/-- **Families of theories of curves with homotopies of their images**, as maps with paths of
their images on curves with parameters. -/
def imageTransfer (K : SSet.{0}) (Ψ : L ⟶ C)
    (z : coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C) _⦋0⦌) :
    mappingFibre K (coherentNat.postcomp (forgetLast ⋙ curves) (Functor.uncurry.map Ψ)) z ≅
      imageFibre (F := curves ⋙ tensorRight K)
        (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
        (Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ strictHom z) :=
  familyFibreIso K (Functor.uncurry.map Ψ) z

/-- The transfer is natural in the parameters. -/
theorem imageTransfer_precomp (z : coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C) _⦋0⦌)
    (k : K' ⟶ K) :
    mappingFibre.precomp k ≫ (imageTransfer K' Ψ z).hom =
      (imageTransfer K Ψ z).hom ≫ imageFibreMap _
        (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map k))
        (tensoringRight_projRows k) :=
  familyFibre_precomp (Functor.uncurry.map Ψ) z k

/-- **Families read through the first row.** One whose image stands still goes to its map read in
two directions, with the constant path. -/
theorem imageTransfer_rowTheories {U : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (g : U ⟶ Codiagonal.rowCells L) (φ : K ⟶ coherentNat curves (Functor.uncurry.obj U))
    {z : coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C) _⦋0⦌}
    (hx : (φ ≫ Colour.rowTheories g) ≫
      coherentNat.postcomp _ (Functor.uncurry.map Ψ) = SSet.const z)
    (h : twoDirections g (strictHom (familyTheory φ)) ≫
        Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ) =
      Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ strictHom z) :
    mappingFibre.point (φ ≫ Colour.rowTheories g) (SSet.const z)
        ((SSet.comp_const _ _).trans hx.symm) (SSet.comp_const _ _) ≫
        (imageTransfer K Ψ z).hom =
      imagePoint (F := curves ⋙ tensorRight K) _
        (twoDirections g (strictHom (familyTheory φ))) h := by
  refine (familyFibre_point_still (Functor.uncurry.map Ψ) (φ ≫ Colour.rowTheories g) hx).trans ?_
  have e := strictHom_familyTheory_rowTheories g φ
  refine hoPullback.hom_ext ?_ ?_ ?_
  · exact ((hoPullback.lift_fst _).trans
      (congrArg (fun t ↦ SSet.const (Canon.mapSpace.ofHom t)) e)).trans
      (hoPullback.lift_fst _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact ((hoPullback.lift_path _).trans
      (congrArg (fun t ↦ SSet.const (Canon.mapSpace.ofHom t) ≫ _) e)).trans
      (hoPullback.lift_path _).symm

end CircleValue

end FusionFieldTheory
