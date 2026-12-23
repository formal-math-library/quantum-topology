import Canon.AlgebraicGeometry.Perverse.Lisse
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Inverse images along étale morphisms

The inverse image of an étale sheaf along an étale morphism is its restriction. In particular every
étale sheaf is its own inverse image along the identity, so locally constant sheaves are
constructible.

## Main results

* `ComplementaryLemmas.AdicSheaves.exists_isEtaleInverseImage`
* `ComplementaryLemmas.AdicSheaves.isEtaleConstructible_of_isLocallyConstantFinite`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComplementaryLemmas.AdicSheaves

variable {R : Type u} [CommRing R] {X Z : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse image of an étale sheaf along an étale morphism is its restriction. -/
theorem exists_isEtaleInverseImage (i : Z ⟶ X) (hi : Etale i)
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    {G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} R)}
    (e : (MorphismProperty.Over.map ⊤ hi : Z.Etale ⥤ X.Etale).op ⋙ F.obj ≅ G.obj) :
    ∃ η, Scheme.IsEtaleInverseImage i F G η := by
  let adj := (MorphismProperty.Over.mapPullbackAdj (@Etale : MorphismProperty Scheme.{u}) ⊤ i hi
    trivial).op.whiskerLeft (ModuleCat.{u} R)
  refine ⟨adj.homEquiv _ _ e.hom, fun H => ?_⟩
  have h : (fun g : G ⟶ H => adj.homEquiv _ _ e.hom ≫ Functor.whiskerLeft _ g.hom) =
      (adj.homEquiv _ H.obj ∘ e.homFromEquiv.symm) ∘ fun g : G ⟶ H => g.hom := by
    ext1 g
    exact (adj.homEquiv_naturality_right e.hom g.hom).symm
  exact (congrArg Function.Bijective h).mpr
    (((adj.homEquiv _ _).bijective.comp e.homFromEquiv.symm.bijective).comp
      ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun ψ => ⟨ObjectProperty.homMk ψ, rfl⟩⟩)

set_option backward.isDefEq.respectTransparency.types false in
/-- Every étale sheaf is its own inverse image along the identity. -/
theorem exists_isEtaleInverseImage_id (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    ∃ η, Scheme.IsEtaleInverseImage (𝟙 X) F F η :=
  exists_isEtaleInverseImage (𝟙 X) inferInstance
    (Functor.isoWhiskerRight (NatIso.op (MorphismProperty.Over.mapId
      (P := (@Etale : MorphismProperty Scheme.{u})) ⊤ X).symm) F.obj ≪≫ Functor.leftUnitor _)

/-- Locally constant sheaves with finitely generated values are constructible. -/
theorem isEtaleConstructible_of_isLocallyConstantFinite
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (hF : F.IsLocallyConstantFinite) :
    Scheme.IsEtaleConstructible F := by
  obtain ⟨η, hη⟩ := exists_isEtaleInverseImage_id F
  exact ⟨{ ι := Unit, finite := inferInstance, stratum := fun _ => X, incl := fun _ => 𝟙 X,
           isImmersion := fun _ => inferInstance,
           pairwise_disjoint := fun s t h => (h (Subsingleton.elim s t)).elim,
           iUnion_eq := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), x, rfl⟩ },
    fun _ => ⟨F, η, hη, hF⟩⟩

end ComplementaryLemmas.AdicSheaves
