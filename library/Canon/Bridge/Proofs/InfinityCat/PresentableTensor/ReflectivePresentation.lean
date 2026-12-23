import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.InducedFunctor
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.LocalTransfer
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Presentations
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer

/-!
# Presentable quasicategories as reflective parts of presheaves

For a chosen Yoneda embedding presheaves on a small quasicategory are free.  A presentable
quasicategory is embedded in them by a right adjoint whose left adjoint presents it: the values
of the right adjoint are local for the small set of edges of the presentation.

See more: Lurie, *Higher topos theory*, Theorem 5.1.5.6, Theorem 5.5.1.1 and Proposition
5.5.4.20.

## Main results

* `InfinityCat.exists_free_presheaves_yoneda`: presheaves are free along a Yoneda embedding.
* `InfinityCat.IsPresentable.exists_reflectivePresentation`: the embedding with its presentation.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open InfinityFoundations (IsYonedaEmbedding)

noncomputable section

namespace InfinityCat

/-- **Presheaves are free along a Yoneda embedding.** -/
theorem exists_free_presheaves_yoneda (J : SSet.{w + 1}) [Quasicategory J]
    [∀ n, Small.{w} (J.obj n)] :
    ∃ (_ : Quasicategory (presheaves.{w} J)) (y : J ⟶ presheaves.{w} J),
      IsYonedaEmbedding y ∧ IsGenerating.{w} y ∧
      ∀ (E : SSet.{w + 1}) [Quasicategory E],
        (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          ∀ f : J ⟶ E, ∃ F : presheaves.{w} J ⟶ E,
            PreservesSmallColimits.{w} F ∧ NatEquiv (y ≫ F) f := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory J.op := JoyalHorn.quasicategory_op
  have hq : Quasicategory (presheaves.{w} J) :=
    inferInstanceAs (Quasicategory ((ihom J.op).obj kanComplexNerve.{w}))
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding J
  refine ⟨hq, y, hy, ?_⟩
  have key : ∀ (E : SSet.{w + 1}) [Quasicategory E],
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        IsEquivalence (restrictionOn y (cocontinuousMaps.{w} (presheaves.{w} J) E)) := by
    intro E _ hE
    have hE' : HasSmallColimits.{w} E := fun K hK p => by
      obtain ⟨h, x, hp, hh⟩ := hE K hK p
      obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x hp hh.choose
      exact ⟨c, by rw [← hc, ← ha] at hh; exact hh.sset⟩
    let aP : SSet.uliftFunctor.{0, w + 1}.obj (presheaves.{w} J) ≅ presheaves.{w} J :=
      NatIso.ofComponents fun _ => Equiv.ulift.toIso
    let aJ : SSet.uliftFunctor.{0, w + 1}.obj J ≅ J :=
      NatIso.ofComponents fun _ => Equiv.ulift.toIso
    have : Quasicategory (SSet.uliftFunctor.{0, w + 1}.obj (presheaves.{w} J)) :=
      quasicategory_of_iso aP.symm
    have hnat : SSet.uliftFunctor.{0, w + 1}.map y ≫ aP.hom = aJ.hom ≫ y := rfl
    obtain ⟨R, hR, hRe⟩ :=
      (isEquivalence_of_isIso aP.hom).restrictsToEquivalence_cocontinuousMaps.{w} (E := E)
    have hr := InfinityFoundations.isEquivalence_restriction_cocontinuousFunctors.{0, w} hy hE'
    have hinv : IsEquivalence ((pre aJ.inv).app E) := by
      have : IsIso ((pre aJ.inv).app E) := ⟨(pre aJ.hom).app E, by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, aJ.hom_inv_id,
          MonoidalClosed.pre_id]; rfl, by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, aJ.inv_hom_id,
          MonoidalClosed.pre_id]; rfl⟩
      exact isEquivalence_of_isIso _
    have e : restrictionOn y (cocontinuousMaps.{w} (presheaves.{w} J) E) =
        R ≫ ((cocontinuousFunctors.{w}
            (SSet.uliftFunctor.{0, w + 1}.obj (presheaves.{w} J)) E).ι ≫
          (pre (SSet.uliftFunctor.{0, w + 1}.map y)).app E) ≫ (pre aJ.inv).app E := by
      change _ = R ≫ ((fullSubcomplex _ (cocontinuousMaps.{w} _ E)).ι ≫ _) ≫ _
      rw [Category.assoc, reassoc_of% hR, ← NatTrans.comp_app_assoc, ← MonoidalClosed.pre_map,
        hnat, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, aJ.inv_hom_id_assoc]
      rfl
    rw [e]
    exact hRe.comp (hr.comp hinv)
  refine ⟨fun E _ hE => (key E hE).isFullEmbedding.1, fun E _ hE f => ?_⟩
  have hf : diagramVertex f ∈ extendableMaps y (cocontinuousMaps.{w} (presheaves.{w} J) E) :=
    (key E hE).isFullEmbedding.2.symm.subset (Set.mem_univ _)
  obtain ⟨x, hx, hxf⟩ := mem_extendableMaps_iff.1 hf
  rw [SSet.homOfVertex_diagramVertex_eq] at hxf
  exact ⟨homOfVertex x, hx, hxf⟩

/-- **A presentable quasicategory is a reflective part of presheaves, presented by a small set of
edges for which the presheaves of the part are local.** -/
theorem IsPresentable.exists_reflectivePresentation {C : SSet.{w + 1}} [Quasicategory C]
    (hC : IsPresentable.{w} C) :
    ∃ (J : SSet.{w + 1}) (_ : Quasicategory J) (_ : ∀ n, Small.{w} (J.obj n))
      (_ : Quasicategory (presheaves.{w} J)) (i : J ⟶ C) (y : J ⟶ presheaves.{w} J)
      (S : Set ((presheaves.{w} J) _⦋1⦌)) (L : presheaves.{w} J ⟶ C)
      (ι : C ⟶ presheaves.{w} J),
      IsYonedaEmbedding y ∧ Small.{w} S ∧ IsPresentedBy.{w} i y (· ∈ S) ∧ IsLeftAdjoint L ι ∧
        IsFullEmbedding ι ∧ NatEquiv (y ≫ L) i ∧ ∀ c, IsLocalObject S (ι.app _ c) := by
  obtain ⟨κ, hκ, D, hD, hDs, Q, hQ, hacc, ⟨l, hl⟩, G, hG⟩ := hC.exists_isEquivalence_indCategory
  have : ∀ n, Small.{w} (D.obj n) := hDs
  obtain ⟨_, y, hyy, hy, hext⟩ := exists_free_presheaves_yoneda D
  have : Quasicategory (fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex _
  obtain ⟨η, hη, hil, hlc, hlη⟩ := IsLeftAdjoint.exists_reflection.{w} hl
  have hP := isPresentable_presheaves_small D hDs
  obtain ⟨S, hS, hSη, hSall⟩ := exists_small_invertsUnit hP hη.1 hη.2.1 hlc hacc
  have hlS : ∀ s ∈ S,
      (fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1}).IsInvertibleEdge (l.app _ s) :=
    fun s hs => by
      obtain ⟨x, rfl⟩ := hSη s hs
      exact hlη x
  have h := isPresentedBy_of_reflection hy hext hP.1 hη.1 hη.2.1 hil hlc (W := S) hlS
    fun E _ => hSall E
  -- an inverse of the equivalence is right adjoint to it
  let Q' : QCat.{w + 1} := ⟨(fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1}), inferInstance⟩
  let C' : QCat.{w + 1} := ⟨C, inferInstance⟩
  obtain ⟨Ψ, hadj, -, ⟨u⟩, ⟨v⟩⟩ :=
    exists_adjoints_of_isEquivalence (C := Q') (D := C') (Φ := ObjectProperty.homMk G) hG
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 hadj
  have hΨ : IsEquivalence Ψ.hom := ⟨inferInstance, inferInstance, G,
    (areNaturallyEquivalent_hom_of_iso v).symm, (areNaturallyEquivalent_hom_of_iso u).symm⟩
  have hL : IsLeftAdjoint (l ≫ G) (Ψ.hom ≫ (fullSubcomplex (presheaves.{w} D) Q).ι) :=
    hl.comp adj.isLeftAdjoint
  refine ⟨D, inferInstance, hDs, inferInstance, (y ≫ l) ≫ G, y, S, l ≫ G,
    Ψ.hom ≫ (fullSubcomplex (presheaves.{w} D) Q).ι, hyy, hS, h.comp_isEquivalence hG, hL, ?_,
    ?_, hL.isLocalObject_app fun s hs => ?_⟩
  · refine (hΨ.isFullEmbedding.1).comp (isFullEmbedding_of_isFullInclusion
      (SSet.isFullInclusion_infinityCat_fullSubcomplex Q) ?_).1
    -- the part is closed under equivalence
    intro a b hab
    refine ⟨⟨b, (vertex_mem_fullSubcomplex_iff b).2 ?_⟩, rfl⟩
    have hiff : ∀ z, z ∈ Q ↔ z ∈ (indCategory D κ hκ).obj (op ⦋0⦌) := fun z => by
      rw [hQ, vertex_mem_fullSubcomplex_iff]
    refine (hiff b).2 ((SSet.vertex_mem_fullSubcomplex_iff_pred _ b).2 fun P hrep hcl => ?_)
    refine of_vertexIso_of_filteredClosed hcl hab ?_
    exact (SSet.vertex_mem_fullSubcomplex_iff_pred _ a.1).1
      ((hiff a.1).1 ((vertex_mem_fullSubcomplex_iff a.1).1 a.2)) P hrep hcl
  · rw [Category.assoc]
    exact ⟨Iso.refl _⟩
  · exact LocalizationExistence.isInvertibleEdge_app G (hlS s hs)

end InfinityCat
