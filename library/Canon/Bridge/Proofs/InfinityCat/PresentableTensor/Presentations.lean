import Canon.Bridge.Proofs.InfinityCat.Equivalence.SmallObjects
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentable
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentation
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionCocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalProperty
import Canon.Lemmas.InfinityCat.Presentable.Reflective
import Canon.Lemmas.InfinityCat.PresentableTensor.Proofs.Reflective

/-!
# Presentations of presentable quasicategories

Lifted to any larger universe, presheaves on a small quasicategory are presentable and free on
it.  A presentable quasicategory of any universe is equivalent to a lifted accessible reflective
part of presheaves, and is therefore presented by a small set of edges of lifted presheaves.

See more: Lurie, *Higher topos theory*, Theorem 5.1.5.6, Theorem 5.5.1.1 and Proposition
5.5.4.20.

## Main results

* `InfinityCat.isPresentable_presheaves_small`: presheaves are presentable.
* `InfinityCat.exists_free_presheaves`: lifted presheaves are free.
* `InfinityCat.exists_free_presentable`: free presentable quasicategories.
* `InfinityCat.IsPresentable.exists_presentation`: presentations by small sets of edges.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- Presheaves on a small quasicategory form a presentable one. -/
theorem isPresentable_presheaves_small (D : SSet.{w + 1}) [Quasicategory D]
    [Quasicategory (presheaves.{w} D)] (hD : ∀ n, Small.{w} (D.obj n)) :
    IsPresentable.{w} (presheaves.{w} D) := by
  have : ∀ n, Small.{w} (D.obj n) := hD
  have h : SSet.IsPresentable.{w} (presheaves.{w} D) := isPresentable_presheaves
  obtain ⟨κ, S, hκ, hS, hcpt, hdet⟩ := IsPresentable.exists_detecting h
  exact isPresentable_of_generators h.2.1 h.2.2.1 hκ S hcpt hdet

/-- **Lifted presheaves are free.** -/
theorem exists_free_presheaves (D : SSet.{w + 1}) [Quasicategory D]
    [∀ n, Small.{w} (D.obj n)] :
    ∃ (_ : Quasicategory (presheaves.{w} D)) (y : D ⟶ presheaves.{w} D),
      IsGenerating.{w} (SSet.uliftFunctor.{v, w + 1}.map y) ∧
      ∀ (E : SSet.{max (w + 1) v}) [Quasicategory E],
        (∀ (K : SSet.{max (w + 1) v}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          ∀ f : SSet.uliftFunctor.{v, w + 1}.obj D ⟶ E,
            ∃ F : SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} D) ⟶ E,
              PreservesSmallColimits.{w} F ∧
                NatEquiv (SSet.uliftFunctor.{v, w + 1}.map y ≫ F) f := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have hq : Quasicategory (presheaves.{w} D) :=
    inferInstanceAs (Quasicategory ((ihom D.op).obj kanComplexNerve.{w}))
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding D
  refine ⟨hq, y, ?_⟩
  have key : ∀ (E : SSet.{max (w + 1) v}) [Quasicategory E],
      (∀ (K : SSet.{max (w + 1) v}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        IsEquivalence (restrictionOn (SSet.uliftFunctor.{v, w + 1}.map y)
          (cocontinuousMaps.{w} (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} D)) E)) := by
    intro E _ hE
    refine InfinityFoundations.isEquivalence_restriction_cocontinuousFunctors.{v, w} hy
      fun K hK p => ?_
    obtain ⟨h, x, hp, hh⟩ := hE K hK p
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x hp hh.choose
    exact ⟨c, by rw [← hc, ← ha] at hh; exact hh.sset⟩
  refine ⟨fun E _ hE => (key E hE).isFullEmbedding.1, fun E _ hE f => ?_⟩
  have hf : diagramVertex f ∈ extendableMaps (SSet.uliftFunctor.{v, w + 1}.map y)
      (cocontinuousMaps.{w} (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} D)) E) :=
    (key E hE).isFullEmbedding.2.symm.subset (Set.mem_univ _)
  obtain ⟨x, hx, hxf⟩ := mem_extendableMaps_iff.1 hf
  rw [SSet.homOfVertex_diagramVertex_eq] at hxf
  exact ⟨homOfVertex x, hx, hxf⟩

/-- **Every small quasicategory has a free presentable one.** -/
theorem exists_free_presentable (J : SSet.{max (w + 1) v}) [Quasicategory J]
    [∀ n, Small.{w} (J.obj n)] :
    ∃ (P : SSet.{max (w + 1) v}) (_ : Quasicategory P) (y : J ⟶ P),
      IsPresentable.{w} P ∧ IsGenerating.{w} y ∧
      ∀ (E : SSet.{max (w + 1) v}) [Quasicategory E],
        (∀ (K : SSet.{max (w + 1) v}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          ∀ f : J ⟶ E, ∃ F : P ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (y ≫ F) f := by
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w, v, w + 1} J
  have : ∀ n, Small.{w} (D.obj n) := hD
  have : Quasicategory D :=
    (SSet.Ulift.quasicategory_iff.{v, w + 1} D).1 (quasicategory_of_iso e.symm)
  obtain ⟨_, y, hy, hext⟩ := exists_free_presheaves.{w, v} D
  refine ⟨_, inferInstance, e.inv ≫ SSet.uliftFunctor.{v, w + 1}.map y,
    isPresentable_ulift_iff.{w, v, w + 1}.2 (isPresentable_presheaves_small D hD), fun E _ hE => ?_,
    fun E _ hE f => ?_⟩
  · have : IsIso ((pre e.inv).app E) := ⟨(pre e.hom).app E, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id]
      rfl, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id]
      rfl⟩
    have h := (hy E hE).comp (isEquivalence_of_isIso ((pre e.inv).app E)).isFullEmbedding.1
    rwa [IsDeterminedOn, restrictionOn, MonoidalClosed.pre_map, NatTrans.comp_app,
      ← Category.assoc]
  · obtain ⟨F, hF, h⟩ := hext E hE (e.hom ≫ f)
    refine ⟨F, hF, ?_⟩
    have h' := natEquiv_comp_left e.inv h
    rw [e.inv_hom_id_assoc, ← Category.assoc] at h'
    exact h'

/-- **Presentable quasicategories are presented by small sets of edges.** -/
theorem IsPresentable.exists_presentation {C : SSet.{max u (w + 1)}} [Quasicategory C]
    (hC : IsPresentable.{w} C) :
    ∃ (J P : SSet.{max u (w + 1)}) (_ : Quasicategory J) (_ : ∀ n, Small.{w} (J.obj n))
      (_ : Quasicategory P) (i : J ⟶ C) (y : J ⟶ P) (S : Set (P _⦋1⦌)),
      Small.{w} S ∧ IsPresentedBy.{w} i y (· ∈ S) := by
  obtain ⟨C', _, F, hF, hC'⟩ := hC.exists_equivalent_succ
  obtain ⟨_, _, D, hD, hDs, Q, -, hacc, ⟨l, hl⟩, G, hG⟩ :=
    hC'.exists_isEquivalence_indCategory
  have : ∀ n, Small.{w} (D.obj n) := hDs
  obtain ⟨_, y, hy, hext⟩ := exists_free_presheaves.{w, u} D
  have : Quasicategory (fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex _
  obtain ⟨η, hη, hil, hlc, hlη⟩ := IsLeftAdjoint.exists_reflection.{w} hl
  have hP : IsPresentable.{w} (SSet.uliftFunctor.{u, w + 1}.obj (presheaves.{w} D)) :=
    isPresentable_ulift_iff.{w, u, w + 1}.2 (isPresentable_presheaves_small D hDs)
  have h₀ : ι₀ ≫ uliftCylinder.{u} η = 𝟙 _ := by
    rw [ι₀_uliftCylinder, hη.1, CategoryTheory.Functor.map_id]
  have h₁ : ι₁ ≫ uliftCylinder.{u} η = SSet.uliftFunctor.{u, w + 1}.map l ≫
      SSet.uliftFunctor.{u, w + 1}.map (fullSubcomplex (presheaves.{w} D) Q).ι := by
    rw [ι₁_uliftCylinder, hη.2.1, CategoryTheory.Functor.map_comp]
  have hlc' := preservesSmallColimits_uliftMap.{w, u, w + 1} hlc
  obtain ⟨S, hS, hSη, hSall⟩ := exists_small_invertsUnit hP h₀ h₁ hlc'
    ((isAccessibleFunctor_ulift_iff.{w, u, w + 1} _).2 hacc)
  have hil' : AreNaturallyEquivalent
      (SSet.uliftFunctor.{u, w + 1}.map (fullSubcomplex (presheaves.{w} D) Q).ι ≫
        SSet.uliftFunctor.{u, w + 1}.map l) (𝟙 _) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact SSet.Ulift.areNaturallyEquivalent_map.{u} hil
  have h := isPresentedBy_of_reflection hy hext hP.1 h₀ h₁ hil' hlc' (W := S) (fun e he => by
    obtain ⟨x, rfl⟩ := hSη e he
    obtain ⟨I⟩ := hlη x.down
    exact (SSet.Ulift.isInvertibleEdge_edgeUp.{u}
      (⟨_, _, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ : IsInvertibleEdge
        (Edge.mk (l.app _ (unitComponent η x.down)) rfl rfl))).nonempty_invStruct.map
      fun J => J.ofEq rfl) fun E _ => hSall E
  have he := (CatTransfer.isEquivalence_uliftMap.{w + 1, u} hG).comp hF
  exact ⟨_, _, inferInstance, fun n => small_map Equiv.ulift, inferInstance, _, _, S, hS,
    h.comp_isEquivalence he⟩

end InfinityCat
