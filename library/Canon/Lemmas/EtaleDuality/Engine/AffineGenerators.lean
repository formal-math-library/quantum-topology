import Canon.Lemmas.EtaleDuality.Basic
import Canon.Lemmas.EtaleDuality.Noetherian.Generator
import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinExt

/-!
# The free sheaves of affine étale schemes

The free sheaves of the affine étale schemes over `X` separate the morphisms of étale sheaves, and
morphisms from them lift along epimorphisms after a covering by one affine étale scheme.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open StatementNotions.EtaleCohomology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {X : Scheme.{u}}

variable (κ X) in
/-- The free sheaves of the affine étale schemes. -/
def affineFreeSheaves : ObjectProperty (EtaleSheaf κ X) :=
  .ofObj fun V : X.AffineEtale ↦ freeSheaf κ ((AffineEtale.Spec X).obj V)

/-- An étale scheme that is affine is the spectrum of a ring. -/
theorem exists_iso_spec (V : X.Etale) [IsAffine V.left] :
    ∃ W : X.AffineEtale, Nonempty ((AffineEtale.Spec X).obj W ≅ V) :=
  ⟨.mk (V.left.isoSpec.inv ≫ V.hom), ⟨MorphismProperty.Over.isoMk V.left.isoSpec.symm⟩⟩

/-- Every point of an étale scheme has an affine neighbourhood. -/
theorem exists_affine (V : X.Etale) (v : V.left) :
    ∃ (W : X.Etale) (_ : IsAffine W.left) (f : W ⟶ V), v ∈ Set.range f.left := by
  obtain ⟨A, hA, hv, -⟩ := exists_isAffineOpen_mem_and_subset (X := V.left) (x := v) (U := ⊤)
    trivial
  exact ⟨openSubscheme V A, hA, openInclusion V A, ⟨v, hv⟩, rfl⟩

/-- The free sheaves of the affine étale schemes separate the morphisms of étale sheaves. -/
theorem isSeparating_affineFreeSheaves : (affineFreeSheaves κ X).IsSeparating := by
  refine fun F G f g h ↦ Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ sub_eq_zero.1 (eq_zero_of_forall_mem fun v ↦ ?_))))
  obtain ⟨W, _, k, w, rfl⟩ := exists_affine V.unop v
  obtain ⟨W', ⟨i⟩⟩ := exists_iso_spec W
  refine ⟨_, i.hom ≫ k, ?_, i.inv.left w, congr(($(i.inv_hom_id_assoc k)).left w)⟩
  rw [map_sub, sub_eq_zero, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
    ← sectionHom_app_freeSection (F.obj.map (i.hom ≫ k).op s)]
  exact congr(($(h _ ⟨W'⟩ (sectionHom (F.obj.map (i.hom ≫ k).op s)))).hom.app _ (freeSection _))

/-- Morphisms from the free sheaf of an affine étale scheme lift along epimorphisms after a covering
by one affine étale scheme. -/
theorem liftsLocally_affineFreeSheaves : LiftsLocally (affineFreeSheaves κ X) := by
  rintro _ F G ⟨V⟩ e _ y
  obtain ⟨t, rfl⟩ : ∃ t, y = sectionHom t :=
    ⟨_, freeSheaf_hom_ext (sectionHom_app_freeSection _).symm⟩
  have := (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u} κ) e).2 ‹_›
  have h (v : ((AffineEtale.Spec X).obj V).left) : ∃ (W : X.Etale) (_ : IsAffine W.left)
      (f : W ⟶ (AffineEtale.Spec X).obj V) (x : F.obj.obj (op W)), v ∈ Set.range f.left ∧
        e.hom.app (op W) x = G.obj.map f.op t := by
    obtain ⟨Z, f, ⟨x, hx⟩, z, rfl⟩ := (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1
      (Presheaf.imageSieve_mem X.smallEtaleTopology e.hom t) v
    obtain ⟨W, hW, k, w, rfl⟩ := exists_affine Z z
    refine ⟨W, hW, k ≫ f, F.obj.map k.op x, ⟨w, rfl⟩, ?_⟩
    rw [NatTrans.naturality_apply, hx, op_comp, G.obj.map_comp, ModuleCat.comp_apply]
  choose W hW f x hv hx using h
  have : CompactSpace ((AffineEtale.Spec X).obj V).left :=
    inferInstanceAs (CompactSpace (Scheme.Spec.obj V.left))
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover (fun v ↦ Set.range (f v).left) fun v ↦
    (f v).left.isOpenMap.isOpen_range.mem_nhds (hv v)
  let U (v : S) : X.Etale := W v
  let p := fromDisjointUnion (U := U) fun v ↦ f v
  obtain ⟨s, hs⟩ := exists_forall_map_toDisjointUnion (F := F) U fun v ↦ x v
  obtain ⟨D, ⟨i⟩⟩ := exists_iso_spec (disjointUnion U)
  refine ⟨_, freeSheafMap κ (i.hom ≫ p), sectionHom (F.obj.map i.hom.op s), ⟨D⟩,
    epi_freeSheafMap fun v ↦ ?_, ?_⟩
  · obtain ⟨v', hv', w, hw⟩ : ∃ v' ∈ S, v ∈ Set.range (f v').left := by
      simpa using hS.symm.subset (Set.mem_univ v)
    refine ⟨i.inv.left ((toDisjointUnion U ⟨v', hv'⟩).left w), ?_⟩
    rw [← hw, ← toDisjointUnion_comp (U := U) (fun v ↦ f v) ⟨v', hv'⟩]
    exact congr(($(i.inv_hom_id_assoc p)).left ((toDisjointUnion U ⟨v', hv'⟩).left w))
  · rw [freeSheafMap_comp_sectionHom, sectionHom_comp, NatTrans.naturality_apply, op_comp,
      G.obj.map_comp, ModuleCat.comp_apply]
    congr 2
    refine eq_of_forall_map_toDisjointUnion fun v ↦ ?_
    rw [← NatTrans.naturality_apply, hs, hx, ← ModuleCat.comp_apply, ← G.obj.map_comp, ← op_comp,
      toDisjointUnion_comp]

end EtaleDuality
