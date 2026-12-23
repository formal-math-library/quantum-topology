import Canon.Lemmas.EtaleDuality.Engine.AffinePush
import Canon.Lemmas.EtaleDuality.SectionCriterion

/-!
# Maps to direct images on affine étale sites

Let `C` be an algebra over `A`. A map from a sheaf on the affine étale site of `Spec A` to the
sections of a sheaf on that of `Spec C` over the base changes gives a map to the direct image.

## Main definitions

* `EtaleDuality.affineSection G c`: the sections of a sheaf over an affine étale scheme, on both
  sites.
* `EtaleDuality.affinePushHom θ`: the map to the direct image.

## Main results

* `EtaleDuality.map_affinePushHom`: its values.
* `EtaleDuality.affinePushHom_naturality`: it is natural.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace EtaleDuality

variable {κ : Type u} [CommRing κ]

section

variable {X : Scheme.{u}} (G : Sheaf (AffineEtale.topology X) (ModuleCat.{u} κ))

/-- The sections of a sheaf on the affine étale site are those of the sheaf on the étale site. -/
def affineSection (c : X.AffineEtale) : G.obj.obj (op c) ≅
    ((AffineEtale.sheafEquiv X (ModuleCat.{u} κ)).functor.obj G).obj.obj
      (op ((AffineEtale.Spec X).obj c)) :=
  ((sheafToPresheaf _ _).mapIso ((AffineEtale.sheafEquiv X (ModuleCat.{u} κ)).unitIso.app G)).app
    (op c)

variable {G}

/-- The isomorphisms between the sections are compatible with restrictions. -/
theorem map_affineSection {c d : X.AffineEtale} (f : c ⟶ d) (s : G.obj.obj (op d)) :
    ((AffineEtale.sheafEquiv X (ModuleCat.{u} κ)).functor.obj G).obj.map
        ((AffineEtale.Spec X).map f).op ((affineSection G d).hom s) =
      (affineSection G c).hom (G.obj.map f.op s) :=
  congr($(((AffineEtale.sheafEquiv X (ModuleCat.{u} κ)).unitIso.app G).hom.hom.naturality f.op)
    s).symm

end

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
  {G : Sheaf (AffineEtale.topology (Spec (.of A))) (ModuleCat.{u} κ)}
  {H : Sheaf (AffineEtale.topology (Spec (.of C))) (ModuleCat.{u} κ)}

/-- A map to the sections over the base changes, as a map to the direct image. -/
def affinePushHom (θ : G.obj ⟶ (affineBaseChange A C).op ⋙ H.obj) :
    (AffineEtale.sheafEquiv _ _).functor.obj G ⟶
      (EtaleSheaf.push κ (specMap A C)).obj ((AffineEtale.sheafEquiv _ _).functor.obj H) :=
  ((AffineEtale.sheafEquiv _ _).toAdjunction.homEquiv _ _).symm
    ⟨θ ≫ (affinePushIso A C κ).inv.app H⟩

/-- The map to the direct image, on sections over affine étale schemes. -/
theorem map_affinePushHom (θ : G.obj ⟶ (affineBaseChange A C).op ⋙ H.obj)
    (d : (Spec (.of A)).AffineEtale) (s : G.obj.obj (op d)) :
    ((AffineEtale.sheafEquiv _ _).functor.obj H).obj.map ((affineBaseChangeIso A C).hom.app d).op
        ((affinePushHom θ).hom.app _ ((affineSection G d).hom s)) =
      (affineSection H _).hom (θ.app (op d) s) := by
  let E := AffineEtale.sheafEquiv (Spec (.of A)) (ModuleCat.{u} κ)
  let L := (AffineEtale.sheafEquiv (Spec (.of C)) (ModuleCat.{u} κ)).functor.obj H
  have h₁ := ((E.toAdjunction.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply
    (E.toAdjunction.homEquiv _ _) ⟨θ ≫ (affinePushIso A C κ).inv.app H⟩))
  have h₂ : (affinePushHom θ).hom.app _ ((affineSection G d).hom s) =
      ((affinePushIso A C κ).inv.app H).app (op d) (θ.app (op d) s) :=
    congr(($h₁).hom.app (op d) s)
  have h₃ : (affineSection H _).inv (L.obj.map ((affineBaseChangeIso A C).hom.app d).op
      (((affinePushIso A C κ).inv.app H).app (op d) (θ.app (op d) s))) = θ.app (op d) s :=
    congr(($((affinePushIso A C κ).inv_hom_id_app H)).app (op d) (θ.app (op d) s))
  rw [h₂]
  exact congr($((affineSection H _).inv_hom_id) _).symm.trans (congrArg (affineSection H _).hom h₃)

/-- The maps to direct images are natural. -/
theorem affinePushHom_naturality
    {G' : Sheaf (AffineEtale.topology (Spec (.of A))) (ModuleCat.{u} κ)}
    {H' : Sheaf (AffineEtale.topology (Spec (.of C))) (ModuleCat.{u} κ)}
    {θ : G.obj ⟶ (affineBaseChange A C).op ⋙ H.obj}
    {θ' : G'.obj ⟶ (affineBaseChange A C).op ⋙ H'.obj} (φ : G ⟶ G') (ψ : H ⟶ H')
    (h : φ.hom ≫ θ' = θ ≫ Functor.whiskerLeft (affineBaseChange A C).op ψ.hom) :
    (AffineEtale.sheafEquiv _ _).functor.map φ ≫ affinePushHom θ' =
      affinePushHom θ ≫
        (EtaleSheaf.push κ (specMap A C)).map ((AffineEtale.sheafEquiv _ _).functor.map ψ) := by
  let E := (AffineEtale.sheafEquiv (Spec (.of A)) (ModuleCat.{u} κ)).toAdjunction
  refine (E.homEquiv_naturality_left_symm _ _).symm.trans (Eq.trans (congrArg _ ?_)
    (E.homEquiv_naturality_right_symm _ _))
  refine ObjectProperty.hom_ext _ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·)
    ((affinePushIso A C κ).inv.naturality ψ)).trans (Category.assoc _ _ _).symm)

end EtaleDuality
