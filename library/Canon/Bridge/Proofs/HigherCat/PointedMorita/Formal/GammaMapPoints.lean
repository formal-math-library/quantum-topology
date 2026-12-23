import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaPoints

/-!
# Maps of families of categories, on points and for identities

The map of data of squares of a natural transformation sends the arrow of totals of an arrow
over `(⟨k⟩, n)` to the arrow of totals of its image, and the identity to the identity.

## Main results

* `HigherCat.GammaFibred.Fam.mapFam_ofPoint`, `HigherCat.GammaFibred.Mor.map_ofArrow`
* `HigherCat.GammaFibred.squareDataHom_id_mor`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

/-- The image along an identity. -/
theorem imageHom_id_map {B : Type} [Category.{0} B] {P : B ⥤ Cat.{u, u}} {X Y : Grothendieck P}
    (f : X ⟶ Y) : imageHom (𝟙 P) f = f :=
  Grothendieck.ext _ _ rfl (by
    simp [imageHom]
    exact Category.id_comp _)

variable {K : Type} [Category.{0} K] {P P' : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P) (hP' : HasSegalEquivalences P') (η : P ⟶ P')

namespace Fam

variable {k : ℕ} {n : K}

/-- The image of the family of an object is the family of the image. -/
theorem mapFam_ofPoint (z : P.obj ((k : SegalGamma), n)) :
    (ofPoint z).mapFam η = ofPoint ((η.app ((k : SegalGamma), n)).toFunctor.obj z) :=
  ext' rfl fun a => congrArg
    (fun F : P.obj ((k : SegalGamma), n) ⟶ P'.obj (((1 : ℕ) : SegalGamma), n) =>
      F.toFunctor.obj z) (η.naturality (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n)))

/-- The image of the arrow of an object into the lift of its family. -/
theorem map_ofPointArr (z : P.obj ((k : SegalGamma), n)) :
    imageHom η (ofPointArr hP z) ≫ mapArr hP hP' η (ofPoint z) ≫
        eqToHom (congrArg (lift hP') (mapFam_ofPoint η z)) =
      ofPointArr hP' ((η.app ((k : SegalGamma), n)).toFunctor.obj z) := by
  refine hom_ext_entries hP' ?_ fun a => ?_
  · exact ((congrArg₂ (· ≫ ·) (congrArg Prod.snd (ofPointArr_base hP z))
      ((congrArg₂ (· ≫ ·) (congrArg Prod.snd (mapArr_base hP hP' η (ofPoint z)))
        (eqToHom_base_snd hP' (mapFam_ofPoint η z))).trans (Category.id_comp _))).trans
      (Category.id_comp _)).trans (congrArg Prod.snd (ofPointArr_base hP' _)).symm
  · rw [Category.assoc, Category.assoc, eqToHom_proj hP' (mapFam_ofPoint η z),
      mapArr_proj_assoc, ofPointArr_proj, ← imageHom_comp_assoc, ofPointArr_proj,
      imageHom_push η, Category.assoc, eqToHom_trans]
    · simp
    · exact congrArg (pt P' 1 n) (congrArg
        (fun F : P.obj ((k : SegalGamma), n) ⟶ P'.obj (((1 : ℕ) : SegalGamma), n) =>
          F.toFunctor.obj z) (η.naturality (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).symm)

/-- The comparison of totals along an identity. -/
theorem mapTotal_id (X : Fam P n) : mapTotal hP hP (𝟙 P) X = 𝟙 (X.total hP) := by
  have e : mapArr hP hP (𝟙 P) X = 𝟙 (X.lift hP) := by
    refine hom_ext_entries hP ?_ fun a => ?_
    · exact congrArg Prod.snd (mapArr_base hP hP (𝟙 P) X)
    · exact (mapArr_proj hP hP (𝟙 P) X a).trans
        ((imageHom_id_map _).trans (Category.id_comp _).symm)
  refine vert_injective (hom_ext_of_isCocart ((isCocart_toTotal hP X).map (𝟙 P)) rfl ?_)
  exact (map_toTotal_mapTotal hP hP (𝟙 P) X).trans ((congrArg (· ≫ _) e).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg₂ (· ≫ ·) (imageHom_id_map _).symm (vert_id _).symm))))

/-- The image of an arrow of totals along an identity. -/
theorem mapHom_id_map {X Y : Fam P n} (f : X.total hP ⟶ Y.total hP) :
    mapHom hP hP (𝟙 P) f = f :=
  (cancel_epi (mapTotal hP hP (𝟙 P) X)).1 ((mapTotal_mapHom hP hP (𝟙 P) f).trans
    ((congrArg (f ≫ ·) (mapTotal_id hP Y)).trans ((Category.comp_id f).trans
      ((Category.id_comp f).symm.trans (congrArg (· ≫ f) (mapTotal_id hP X).symm)))))

end Fam

namespace Mor

open Fam

variable {hP} {k : ℕ} {n : K}

/-- Arrows of totals related through identifications of their ends are equal. -/
theorem ext_of_totalHom {f g : Mor hP n} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (e : f.hom ≫ totalHom hP (isFull_eqToHom hP ht) =
      totalHom hP (isFull_eqToHom hP hs) ≫ g.hom) : f = g :=
  ext_of_isSquare hP (isCocart_id _) (isSquare_self hP f.hom)
    (show Fam.IsSquare hP (isFull_eqToHom hP hs) (isFull_eqToHom hP ht) f.hom g.hom by
      rw [Fam.IsSquare, ← vert_totalHom, ← vert_totalHom, ← vert_comp, ← vert_comp, e])
    hs ht (Category.id_comp _) (Category.id_comp _)

/-- The image of the arrow of totals of an arrow is the arrow of the image. -/
theorem map_ofArrow {z z' : P.obj ((k : SegalGamma), n)} (v : z ⟶ z') :
    map hP' η (ofArrow hP v) = ofArrow hP' ((η.app ((k : SegalGamma), n)).toFunctor.map v) := by
  suffices key : mapHom hP hP' η (ofArrowHom hP v) ≫
      totalHom hP' (isFull_eqToHom hP' (mapFam_ofPoint η z')) =
        totalHom hP' (isFull_eqToHom hP' (mapFam_ofPoint η z)) ≫
          ofArrowHom hP' ((η.app ((k : SegalGamma), n)).toFunctor.map v) from
    ext_of_totalHom (mapFam_ofPoint η z) (mapFam_ofPoint η z') key
  refine vert_injective ?_
  rw [vert_comp, vert_comp, vert_totalHom, vert_totalHom]
  refine hom_ext_of_isCocart (((isCocart_ofPointArr hP z).map η).comp
    ((isCocart_mapArr hP hP' η _).comp (isCocart_toTotal hP' _))) ?_ ?_
  · rw [Grothendieck.comp_base, Grothendieck.comp_base, vert_base, vert_base, onTotal_base,
      onTotal_base]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · simp only [Category.assoc]
    rw [← map_toTotal_mapTotal_assoc, ← reassoc_of% vert_comp, mapTotal_mapHom, vert_comp,
      Category.assoc, ← imageHom_vert, ← imageHom_comp_assoc, ← imageHom_comp_assoc,
      Category.assoc, ofPointArr_ofArrow, imageHom_comp_assoc, imageHom_comp_assoc,
      map_toTotal_mapTotal_assoc, toTotal_onTotal,
      toTotal_onTotal_assoc, reassoc_of% map_ofPointArr hP hP' η z',
      reassoc_of% map_ofPointArr hP hP' η z, imageHom_vert, ofPointArr_ofArrow]

/-- Images along an identity. -/
theorem map_id_map (f : Mor hP n) : map hP (𝟙 P) f = f := by
  obtain ⟨X, Y, f⟩ := f
  exact congrArg (Mor.mk X Y) (mapHom_id_map hP f)

end Mor

section SquareData

open PointedMorita

variable {P : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hP : HasSegalEquivalences P)

/-- The map of data of squares of an identity is the identity on arrows. -/
theorem squareDataHom_id_mor {n : ℕ} (f : Mor hP (op ⦋n⦌)) :
    (squareDataHom hP hP (𝟙 P)).mor (n := n) f = f :=
  Mor.map_id_map f

end SquareData

end HigherCat.GammaFibred
