import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology

/-!
# Direct images of étale sheaves

Base change along a morphism `q : Y ⟶ X` of schemes is a continuous functor of the small étale
sites. Composition with it is the direct image `q_*` of abelian étale sheaves.

## Main definitions

* `ComplementaryLemmas.etalePush`: the direct image.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y Z S : Scheme.{u}}

/-- A sieve on an étale `X`-scheme covers if and only if the images of its members cover. -/
lemma mem_smallEtaleTopology_iff {V : X.Etale} (R : Sieve V) :
    R ∈ X.smallEtaleTopology V ↔
      ∀ x : V.left, ∃ (Z : X.Etale) (g : Z ⟶ V), R g ∧ x ∈ Set.range g.left := by
  have hR : Sieve.ofArrows (fun a : Σ Z : X.Etale, {g : Z ⟶ V // R g} ↦ a.1)
      (fun a ↦ a.2.1) = R := by
    apply le_antisymm
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨a⟩
      exact a.2.2
    · intro Z g hg
      exact Sieve.ofArrows_mk _ _ (⟨Z, ⟨g, hg⟩⟩ : Σ Z : X.Etale, {g : Z ⟶ V // R g})
  have h := ofArrows_mem_smallEtaleTopology_iff
    (fun a : Σ Z : X.Etale, {g : Z ⟶ V // R g} ↦ a.2.1)
  rw [hR] at h
  rw [h]
  constructor
  · intro h x
    have hx : x ∈ ⋃ a : Σ Z : X.Etale, {g : Z ⟶ V // R g}, Set.range a.2.1.left := by
      rw [h]; trivial
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
    exact ⟨a.1, a.2.1, a.2.2, ha⟩
  · intro h
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨Z, g, hg, hx⟩ := h x
    exact Set.mem_iUnion.2 ⟨⟨Z, g, hg⟩, hx⟩

/-- Base change takes étale covers to étale covers. -/
theorem coverPreserving_etaleBaseChange (q : Y ⟶ X) :
    CoverPreserving X.smallEtaleTopology Y.smallEtaleTopology q.etaleBaseChange where
  cover_preserve {V S} hS := by
    rw [mem_smallEtaleTopology_iff] at hS ⊢
    intro y
    obtain ⟨W, g, hg, w, hw⟩ := hS (pullback.fst V.hom q y)
    refine ⟨_, q.etaleBaseChange.map g, S.image_mem_functorPushforward _ hg, ?_⟩
    have e : (q.etaleBaseChange.map g).left =
        pullback.map W.hom q V.hom q g.left (𝟙 Y) (𝟙 X)
          (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Over.w])
          (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp]) := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · exact (pullback.lift_snd _ _ _).trans
          ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
    rw [e]
    have : Mono (𝟙 X) := inferInstance
    exact (Pullback.range_map W.hom q V.hom q g.left (𝟙 Y) (𝟙 X)
      (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Over.w])
      (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp])).ge
      ⟨⟨w, hw⟩, ⟨pullback.snd V.hom q y, by
        simp only [Hom.id_base, TopCat.hom_id, Functor.id_obj, Functor.const_obj_obj,
          ContinuousMap.id_apply]⟩⟩

instance representablyFlat_etaleBaseChange (q : Y ⟶ X) : RepresentablyFlat q.etaleBaseChange :=
  have : PreservesFiniteLimits q.etaleBaseChange :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback _ ⊤ q))
  flat_of_preservesFiniteLimits _

instance isContinuous_etaleBaseChange (q : Y ⟶ X) :
    q.etaleBaseChange.IsContinuous X.smallEtaleTopology Y.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_etaleBaseChange q)

/-- The direct image `q_*` of abelian étale sheaves. -/
abbrev etalePush (q : Y ⟶ X) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  q.etaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u} X.smallEtaleTopology
    Y.smallEtaleTopology

end ComplementaryLemmas
