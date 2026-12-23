import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universal arrows and equivalences up to isomorphism

Let the corners of two squares of functors be identified by equivalences, commuting with all
edges up to isomorphisms. Then the second square gives one on the first side for which pushing
keeps universality exactly when it does on the second, universal arrows exist on one side when
they exist on the other, and joint reflection of isomorphisms passes along the identifications.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.exists_square_map_iff`: pushing.
* `CategoryTheory.Functor.IsUniversalArrowTo.exists_of_map_iso`: existence.
* `CategoryTheory.Functor.isIso_of_forall_isIso_of_iso`: joint reflection.
-/

namespace CategoryTheory.Functor

open Category

variable {C D C' D' C₁ D₁ C₁' D₁' : Type*} [Category* C] [Category* D] [Category* C']
  [Category* D'] [Category* C₁] [Category* D₁] [Category* C₁'] [Category* D₁']

/-- Isomorphisms are jointly reflected when they are on the other side of equivalences. -/
theorem isIso_of_forall_isIso_of_iso {A : Type*} {D' D₁' : A → Type*} [∀ a, Category* (D' a)]
    [∀ a, Category* (D₁' a)] {u : ∀ a, D ⥤ D' a} {u₁ : ∀ a, D₁ ⥤ D₁' a} {U : D ⥤ D₁}
    [U.IsEquivalence] {U' : ∀ a, D' a ⥤ D₁' a} (hu : ∀ a, u a ⋙ U' a ≅ U ⋙ u₁ a)
    (h : ∀ {N N' : D} (φ : N ⟶ N'), (∀ a, IsIso ((u a).map φ)) → IsIso φ)
    {N N' : D₁} (φ : N ⟶ N') (hφ : ∀ a, IsIso ((u₁ a).map φ))
    [∀ a, (U' a).IsEquivalence] : IsIso φ := by
  let iN := U.objObjPreimageIso N
  let iN' := U.objObjPreimageIso N'
  obtain ⟨ψ, hψ⟩ := U.map_surjective (iN.hom ≫ φ ≫ iN'.inv)
  have hU : IsIso ψ := h ψ fun a => by
    have := hφ a
    have hu₁ : IsIso ((U ⋙ u₁ a).map ψ) := by
      rw [Functor.comp_map, hψ, Functor.map_comp, Functor.map_comp]
      infer_instance
    have : IsIso ((U' a).map ((u a).map ψ)) := (NatIso.isIso_map_iff (hu a) ψ).2 hu₁
    exact isIso_of_reflects_iso _ (U' a)
  have h' : φ = iN.inv ≫ U.map ψ ≫ iN'.hom := by simp [hψ]
  rw [h']
  infer_instance

namespace IsUniversalArrowTo

variable {G : D ⥤ C} {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'} {G₁ : D₁ ⥤ C₁} {G₁' : D₁' ⥤ C₁'}
  {v₁ : C₁ ⥤ C₁'} {u₁ : D₁ ⥤ D₁'} {K : C ⥤ C₁} {U : D ⥤ D₁} {K' : C' ⥤ C₁'} {U' : D' ⥤ D₁'}

/-- **Pushing along a square is pushing along the identified one.** -/
theorem exists_square_map_iff [K'.IsEquivalence] [U'.IsEquivalence] (eK : G ⋙ K ≅ U ⋙ G₁)
    (eK' : G' ⋙ K' ≅ U' ⋙ G₁') (hv : v ⋙ K' ≅ K ⋙ v₁) (hu : u ⋙ U' ≅ U ⋙ u₁)
    (e₁ : G₁ ⋙ v₁ ≅ u₁ ⋙ G₁') :
    ∃ e : G ⋙ v ≅ u ⋙ G', ∀ {M : C} {N : D} (η : M ⟶ G.obj N),
      G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N) ↔
        G₁'.IsUniversalArrowTo (v₁.map (K.map η ≫ eK.hom.app N) ≫ e₁.hom.app (U.obj N)) := by
  let i : (G ⋙ v) ⋙ K' ≅ (u ⋙ G') ⋙ K' :=
    associator _ _ _ ≪≫ isoWhiskerLeft G hv ≪≫ (associator _ _ _).symm ≪≫ isoWhiskerRight eK v₁ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft U e₁ ≪≫ (associator _ _ _).symm ≪≫
        isoWhiskerRight hu.symm G₁' ≪≫ associator _ _ _ ≪≫ isoWhiskerLeft u eK'.symm ≪≫
          (associator _ _ _).symm
  refine ⟨fullyFaithfulCancelRight K' i, fun {M N} η => ?_⟩
  have hK : K'.map ((fullyFaithfulCancelRight K' i).hom.app N) = i.hom.app N := by
    simp [fullyFaithfulCancelRight]
  have hn : K'.map (v.map η) ≫ hv.hom.app (G.obj N) = hv.hom.app M ≫ v₁.map (K.map η) :=
    hv.hom.naturality η
  rw [← map_equivalence_iff eK' (v.map η ≫ (fullyFaithfulCancelRight K' i).hom.app N)]
  have h : K'.map (v.map η ≫ (fullyFaithfulCancelRight K' i).hom.app N) ≫
      eK'.hom.app (u.obj N) = hv.hom.app M ≫
        (v₁.map (K.map η ≫ eK.hom.app N) ≫ e₁.hom.app (U.obj N)) ≫ G₁'.map (hu.inv.app N) := by
    rw [Functor.map_comp, hK]
    simp [i, reassoc_of% hn]
  rw [h, precomp_iff, postcomp_iff]

/-- Along identifying equivalences an object has a universal arrow as soon as its image has. -/
theorem exists_of_map_iso [K.IsEquivalence] [U.IsEquivalence] (eK : G ⋙ K ≅ U ⋙ G₁) {M : C}
    {N₁ : D₁} {η₁ : K.obj M ⟶ G₁.obj N₁} (h : G₁.IsUniversalArrowTo η₁) :
    ∃ (N : D) (η : M ⟶ G.obj N) (i : N₁ ≅ U.obj N), G.IsUniversalArrowTo η ∧
      K.map η ≫ eK.hom.app N = η₁ ≫ G₁.map i.hom := by
  let i : N₁ ≅ U.obj (U.objPreimage N₁) := (U.objObjPreimageIso N₁).symm
  obtain ⟨η, hη⟩ := K.map_surjective (η₁ ≫ G₁.map i.hom ≫ eK.inv.app _)
  have hK : K.map η ≫ eK.hom.app _ = η₁ ≫ G₁.map i.hom := by simp [hη]
  refine ⟨_, η, i, (map_equivalence_iff eK η).1 ?_, hK⟩
  rw [hK]
  exact (postcomp_iff i.hom η₁).2 h

end IsUniversalArrowTo

end CategoryTheory.Functor
