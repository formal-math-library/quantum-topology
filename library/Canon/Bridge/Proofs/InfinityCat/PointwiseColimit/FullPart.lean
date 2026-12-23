import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.LeftExtension
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Arrows in a full part

Arrows between vertices of a full part are arrows in the whole, so along a full inclusion the
arrows from the images of a map to the values of a diagram do not change, compatibly with
reindexing the diagram.

See more: Lurie, *Higher topos theory*, Remark 1.2.11 and Lemma 5.5.8.14.

## Main results

* `SSet.arrowsInto.exists_iso_of_fullInclusion`
* `SSet.arrowsInto.isWeakEquivalence_vertexFibreMap_of_fullInclusion`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

/-- A cylinder whose ends lie in a full part lies in it. -/
theorem IsFullInclusion.exists_lift_cylinder {W P P' : SSet.{u}} {i : P ⟶ P'}
    (hi : IsFullInclusion i) (h : W ⊗ Δ[1] ⟶ P') {a b : W ⟶ P} (h₀ : ι₀ ≫ h = a ≫ i)
    (h₁ : ι₁ ≫ h = b ≫ i) : ∃ g : W ⊗ Δ[1] ⟶ P, g ≫ i = h := by
  refine hi.exists_lift h fun z ↦ ?_
  obtain ⟨w, s⟩ := z
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases k
  · exact ⟨a.app _ w, ((congrArg (h.app _) (Prod.ext rfl (const_app_vertex _ w).symm)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) w)).symm⟩
  · exact ⟨b.app _ w, ((congrArg (h.app _) (Prod.ext rfl (const_app_vertex _ w).symm)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) w)).symm⟩

end SSet

namespace SSet.arrowsInto

variable {C P P' T T' : SSet.{u}} {i : P ⟶ P'} (j : C ⟶ P)

/-- Along a full inclusion the arrows from the images of a map to the values of a diagram do not
change. -/
theorem exists_iso_of_fullInclusion (hi : IsFullInclusion i) (t : T ⟶ P) {t' : T ⟶ P'}
    (ht : t ≫ i = t') :
    ∃ e : (arrowsInto j t : SSet.{u}) ≅ (arrowsInto (j ≫ i) t' : SSet.{u}),
      e.hom ≫ src (j ≫ i) t' = src j t ∧ e.hom ≫ tgt (j ≫ i) t' = tgt j t ∧
        e.hom ▷ Δ[1] ≫ cyl (j ≫ i) t' = cyl j t ≫ i := by
  subst ht
  have := hi.mono
  obtain ⟨g, hg⟩ := hi.exists_lift_cylinder (cyl (j ≫ i) (t ≫ i))
    ((ι₀_cyl _ _).trans (Category.assoc _ _ _).symm)
    ((ι₁_cyl _ _).trans (Category.assoc _ _ _).symm)
  let f : (arrowsInto j t : SSet.{u}) ⟶ (arrowsInto (j ≫ i) (t ≫ i) : SSet.{u}) :=
    ofCyl (src j t) (tgt j t) (cyl j t ≫ i)
      (by rw [← Category.assoc, ι₀_cyl, Category.assoc])
      (by rw [← Category.assoc, ι₁_cyl, Category.assoc])
  let f' : (arrowsInto (j ≫ i) (t ≫ i) : SSet.{u}) ⟶ (arrowsInto j t : SSet.{u}) :=
    ofCyl (src (j ≫ i) (t ≫ i)) (tgt (j ≫ i) (t ≫ i)) g
      (by rw [← cancel_mono i, Category.assoc, hg, ι₀_cyl, Category.assoc])
      (by rw [← cancel_mono i, Category.assoc, hg, ι₁_cyl, Category.assoc])
  have hf : f ▷ Δ[1] ≫ cyl (j ≫ i) (t ≫ i) = cyl j t ≫ i := ofCyl_cyl _ _ _ _ _
  have hf' : f' ▷ Δ[1] ≫ cyl j t = g := ofCyl_cyl _ _ _ _ _
  have hfs : f ≫ src (j ≫ i) (t ≫ i) = src j t := ofCyl_src _ _ _ _ _
  have hft : f ≫ tgt (j ≫ i) (t ≫ i) = tgt j t := ofCyl_tgt _ _ _ _ _
  have hfs' : f' ≫ src j t = src (j ≫ i) (t ≫ i) := ofCyl_src _ _ _ _ _
  have hft' : f' ≫ tgt j t = tgt (j ≫ i) (t ≫ i) := ofCyl_tgt _ _ _ _ _
  refine ⟨⟨f, f', arrowsInto.hom_ext ?_ ?_ ?_, arrowsInto.hom_ext ?_ ?_ ?_⟩, hfs, hft, hf⟩
  · rw [Category.assoc, hfs', hfs, Category.id_comp]
  · rw [Category.assoc, hft', hft, Category.id_comp]
  · rw [comp_whiskerRight_assoc, hf', id_whiskerRight, Category.id_comp, ← cancel_mono i,
      Category.assoc, hg, hf]
  · rw [Category.assoc, hfs, hfs', Category.id_comp]
  · rw [Category.assoc, hft, hft', Category.id_comp]
  · rw [comp_whiskerRight_assoc, hf, reassoc_of% hf', hg, id_whiskerRight, Category.id_comp]

/-- Along a full inclusion the maps of fibres of arrows given by reindexing are weak equivalences
when they are in the whole. -/
theorem isWeakEquivalence_vertexFibreMap_of_fullInclusion (hi : IsFullInclusion i) {t : T ⟶ P}
    (b : T' ⟶ T) (c : (Δ[0] : SSet.{u}) ⟶ C)
    (h : Canon.IsWeakEquivalence
      (vertexFibreMap (reindex (j := j ≫ i) (t := t ≫ i) b rfl) (reindex_src _ _) c)) :
    Canon.IsWeakEquivalence
      (vertexFibreMap (reindex (j := j) (t := t) b rfl) (reindex_src _ _) c) := by
  obtain ⟨e, he₀, he₁, he⟩ := exists_iso_of_fullInclusion j hi t rfl
  obtain ⟨e', he'₀, he'₁, he'⟩ := exists_iso_of_fullInclusion j hi (b ≫ t)
    (t' := b ≫ t ≫ i) (Category.assoc _ _ _)
  have inv₀ : ∀ {B : SSet.{u}} {p : B ⟶ C} {B' : SSet.{u}} {p' : B' ⟶ C} (e : B ≅ B')
      (h : e.hom ≫ p' = p), Canon.IsWeakEquivalence (vertexFibreMap e.hom h c) := fun e h ↦ by
    have : IsIso (vertexFibreMap e.hom h c) :=
      ⟨vertexFibreMap e.inv (by rw [← h, e.inv_hom_id_assoc]) c,
        (cancel_mono (vertexFibre _ c).ι).1 (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
          fun z ↦ Iso.hom_inv_id_app_apply e m z.1),
        (cancel_mono (vertexFibre _ c).ι).1 (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
          fun z ↦ Iso.inv_hom_id_app_apply e m z.1)⟩
    exact .of_isIso _
  have hsq : reindex (j := j) (t := t) b rfl ≫ e.hom =
      e'.hom ≫ reindex (j := j ≫ i) (t := t ≫ i) b rfl := by
    refine arrowsInto.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, he₀, reindex_src, Category.assoc, reindex_src]
      exact he'₀.symm
    · rw [Category.assoc, he₁, reindex_tgt, Category.assoc, reindex_tgt]
      exact ((reassoc_of% he'₁) b).symm
    · rw [comp_whiskerRight_assoc, he, comp_whiskerRight_assoc, reindex_cyl, ← Category.assoc,
        reindex_cyl]
      exact he'.symm
  have hmap : vertexFibreMap (reindex (j := j) (t := t) b rfl) (reindex_src _ _) c ≫
      vertexFibreMap e.hom he₀ c = vertexFibreMap e'.hom he'₀ c ≫
        vertexFibreMap (reindex (j := j ≫ i) (t := t ≫ i) b rfl) (reindex_src _ _) c :=
    (cancel_mono (vertexFibre _ c).ι).1 (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
      fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hsq m) z.1)
  refine (Canon.IsWeakEquivalence.comp_iff_left (inv₀ e he₀)).1 ?_
  rw [hmap]
  exact (inv₀ e' he'₀).comp h

end SSet.arrowsInto
