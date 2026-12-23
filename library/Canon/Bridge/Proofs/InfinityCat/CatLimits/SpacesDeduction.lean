import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.Limit.ConeSpaceMap
import Canon.Bridge.Proofs.InfinityCat.CatLimits.SpacesInCat
import Canon.Bridge.Proofs.InfinityCat.CatTransfer.KanLocalization
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.CatLimits.ConeLegCylinder
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Limits and colimits of spaces from those of infinity-categories

A diagram of spaces is a diagram of infinity-categories whose values are Kan complexes, so its
elements form a left fibration, and every edge of a left fibration is coCartesian.  So its limit
is the space of sections, and its colimit is the localisation of the total simplicial set at all
edges, a Kan complex weakly equivalent to it (Lurie, *Higher topos theory*, Corollaries 3.3.3.4
and 3.3.4.6).

## Main results

* `InfinityCat.leftFibrations_spaceElementsProj`: the elements form a left fibration.
* `InfinityCat.spaces_limits_and_colimits_of_catInfty`: the results for spaces from those for
  infinity-categories.
-/

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite CartesianMonoidalCategory SSet

namespace InfinityCat

variable {K X : SSet.{u}}

/-- A coCartesian fibration all of whose edges are coCartesian is a left fibration. -/
theorem leftFibrations_of_forall_isCoCartesianEdge {q : X ⟶ K} (hq : IsCoCartesianFibration q)
    (h : ∀ e, IsCoCartesianEdge q e) : SSet.leftFibrations q := by
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  refine ⟨fun {σ₀ τ} sq => CommSq.HasLift.mk' (Classical.choice ?_)⟩
  by_cases h0 : i = 0
  · subst h0
    rcases n with _ | n
    · obtain ⟨e, he, hf, -⟩ := hq.2 (σ₀.app _ (horn.face 0 1 (by decide)))
        (SSet.yonedaEquiv τ) (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide),
            Category.assoc, ← sq.w, SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι]
          rfl)
      refine ⟨⟨SSet.yonedaEquiv.symm e, horn.hom_ext _ _ fun j hj => ?_, ?_⟩⟩
      · obtain rfl : j = 1 := by fin_cases j <;> simp_all
        rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← Category.assoc, horn.ι_ι,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, he, horn.yonedaEquiv_ι]
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hf]
    · obtain ⟨σ, hσ, hσ'⟩ := h _ n σ₀ τ sq.w rfl
      exact ⟨⟨σ, hσ, hσ'⟩⟩
  · have := hq.1
    rcases n with _ | n
    · exact absurd (show i = 0 by fin_cases i <;> simp_all) h0
    · have := mem_innerFibrations q _
        (innerHornInclusions.intro i (Fin.pos_of_ne_zero h0) hi)
      exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

section Spaces

variable (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ SSet.infinityCategoryOfSpaces.{u})

/-- Every edge of the elements of a diagram of spaces is coCartesian. -/
theorem isCoCartesianEdge_catElements_spacesToCat (c : (catElements (p ≫ spacesToCat)) _⦋1⦌) :
    IsCoCartesianEdge (catElements.proj (p ≫ spacesToCat)) c := by
  refine isCoCartesianEdge_of_isTransportEdge _ ?_
  let σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) :=
    p.app _ ⟨c.1⟩
  have : KanComplex ((simplexValue (p ≫ spacesToCat) c.1).obj edgeEnd).carrier :=
    (σ.obj edgeEnd).property
  let a : ((simplexValue (p ≫ spacesToCat) c.1).obj edgeEnd).carrier _⦋1⦌ :=
    catValue c edgeEnd.as transportStep
  exact (isInvertibleEdge_of_kanComplex (Edge.mk' a)).nonempty_invStruct

/-- The elements of a diagram of spaces form a left fibration. -/
theorem leftFibrations_spaceElementsProj : SSet.leftFibrations (spaceElements.proj p) := by
  have : (SSet.leftFibrations.{u}).RespectsIso := by
    unfold SSet.leftFibrations
    infer_instance
  rw [← spaceElementsIso_hom_proj]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.leftFibrations _ _).2
    (leftFibrations_of_forall_isCoCartesianEdge (isCoCartesianFibration_catElementsProj _)
      (isCoCartesianEdge_catElements_spacesToCat p))

variable {p} {q : X ⟶ K} {e : spaceElements p ⟶ X}

/-- A left fibration classified by a diagram of spaces is classified by it as a diagram of
infinity-categories. -/
theorem isClassifyingEquivalence_of_spaces (h : IsClassifyingEquivalenceOfSpaces p q e) :
    IsClassifyingEquivalence (p ≫ spacesToCat) q ((spaceElementsIso p).inv ≫ e) := by
  obtain ⟨hq, he, g, hg, h₁, h₂⟩ := h
  refine ⟨SSet.leftFibrations.isCoCartesianFibration hq, ?_, g ≫ (spaceElementsIso p).hom, ?_, ?_,
          ?_⟩
  · rw [Category.assoc, he, Iso.inv_comp_eq]
    exact (spaceElementsIso_hom_proj p).symm
  · rw [Category.assoc, spaceElementsIso_hom_proj, hg]
  · have := innerFibration_catElementsProj (p ≫ spacesToCat)
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (spaceElementsIso p).inv
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := catElements.proj (p ≫ spacesToCat))
        (spaceElementsIso p).hom (spaceElementsIso_hom_proj p) h₁)
    simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id] using h
  · rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact h₂

/-- The inclusion of the values is compatible with the identification of elements. -/
theorem catElements_inclusion_spaceElementsIso_inv (k : K _⦋0⦌) :
    catElements.inclusion (p ≫ spacesToCat) k ≫ (spaceElementsIso p).inv =
      spaceElements.inclusion p k := by
  rw [← inclusion_spaceElementsIso_hom]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (spaceElementsIso p).hom_inv_id).trans (Category.comp_id _))

end Spaces

section FullPart

/-- A Kan complex as an infinity-category is the image of a space. -/
theorem exists_spacesToCat_app_eq (x : CatInfty.{u} _⦋0⦌) (hx : KanComplex (CatInfty.obj x).obj) :
    ∃ s, spacesToCat.{u}.app _ s = x :=
  ⟨liftKan x fun j => by
      obtain rfl : j = ⟨⟨0⟩⟩ :=
        congrArg SimplicialThickening.mk (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))
      exact hx,
    rfl⟩

/-- A simplicial set equivalent to a Kan complex is one. -/
theorem kanComplex_of_isEquivalence {A B : SSet.{u}} {F : A ⟶ B} (hF : IsEquivalence F)
    [KanComplex B] : KanComplex A := by
  have := hF.1
  have htop : core A = ⊤ := top_le_iff.1 fun d x _ e =>
    hF.isInvertibleEdge_of_map (Edge.mk' _) (isInvertibleEdge_of_kanComplex _)
  have : KanComplex (core A : SSet.{u}) := kanComplex_core A
  have : IsIso (core A).ι := by
    rw [htop]
    infer_instance
  exact HigherCat.kanComplex_of_isIso (inv (core A).ι)

/-- Edges between equal vertices with the same simplex have the same functor. -/
theorem CatInfty.functor_hom_congr {x x' y y' : CatInfty.{u} _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    eqToHom (congrArg (fun z => (CatInfty.obj z).obj) hx) ≫ (CatInfty.functor e').hom =
      (CatInfty.functor e).hom ≫ eqToHom (congrArg (fun z => (CatInfty.obj z).obj) hy) := by
  subst hx hy
  rw [Edge.ext h]
  simp

/-- The legs of the image of a family of cones. -/
theorem coneSpaceCylinder_postcomp {L S Y Z : SSet.{u}} (F : S ⟶ Y) (d : L ⟶ S)
    (f : Z ⟶ coneSpace d) :
    SSet.coneSpaceCylinder (f ≫ SSet.coneSpaceMap F d) = SSet.coneSpaceCylinder f ≫ F := by
  have e : (f ≫ SSet.coneSpaceMap F d) ≫ Limits.pullback.fst _ _ =
      (f ≫ Limits.pullback.fst _ _) ≫ (ihom L).map ((ihom Δ[1]).map F) :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm)
  refine (congrArg (fun g => coneShuffle L Z ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry g))
    e).trans ?_
  refine (congrArg (coneShuffle L Z ≫ ·) ((congrArg MonoidalClosed.uncurry
    (MonoidalClosed.uncurry_natural_right _ _)).trans
      (MonoidalClosed.uncurry_natural_right _ _))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The leg of the image of a cone is the image of the leg. -/
theorem coneLeg_coneSpaceMap_edge {L S Y : SSet.{u}} (F : S ⟶ Y) (d : L ⟶ S) (c : ConeOver d)
    (k : L _⦋0⦌) :
    (coneLeg ((SSet.coneSpaceMap F d).app _ c) k).edge = ((coneLeg c k).map F).edge := by
  rw [coneLeg_edge, Edge.map_edge, coneLeg_edge, ← SSet.yonedaEquiv_symm_comp,
    coneSpaceCylinder_postcomp]
  rfl

/-- The leg of the image of a cocone is the image of the leg. -/
theorem coconeLeg_coconeSpaceMap_edge {L S Y : SSet.{u}} (F : S ⟶ Y) (d : L ⟶ S)
    (c : (coconeSpace d) _⦋0⦌) (k : L _⦋0⦌) :
    (coconeLeg ((SSet.coconeSpaceMap F d).app _ c) k).edge = ((coconeLeg c k).map F).edge := by
  rw [coconeLeg_edge_eq_component, coconeCylinder_coconeSpaceMap, Edge.map_edge,
    coconeLeg_edge_eq_component]
  rfl

end FullPart

/-- Limits and colimits of spaces are given by spaces of sections and by weak homotopy
equivalences from the total simplicial sets, if those of infinity-categories are given by
coCartesian sections and by localisations at the coCartesian edges. -/
theorem spaces_limits_and_colimits_of_catInfty
    (hCat : ∀ (K : SSet.{u}) (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}),
      Nonempty (DiagramLimit p) ∧ Nonempty (DiagramColimit p) ∧
      ∀ (X : SSet.{u}) (q : X ⟶ K) (e : catElements p ⟶ X), IsClassifyingEquivalence p q e →
        (∀ c : DiagramLimit p,
          ∃ θ : (CatInfty.obj c.apex).obj ⟶
              (coCartesianSections q (fst K (Δ[0] : SSet.{u})) : SSet.{u}),
            IsEquivalence θ ∧ ∀ k : K _⦋0⦌,
              AreNaturallyEquivalentOver q
                (θ ≫ coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u})) k)
                ((CatInfty.functor (c.leg ⟨k⟩)).hom ≫ catElements.inclusion p k ≫ e)) ∧
        (∀ c : DiagramColimit p,
          ∃ i : X ⟶ (CatInfty.obj c.apex).obj,
            IsLocalization (SSet.uliftFunctor.{u, u}.map i)
              {f | IsCoCartesianEdge q f.down} ∧
            ∀ k : K _⦋0⦌,
              AreNaturallyEquivalentOver
                (stdSimplex.isTerminalObj₀.from (CatInfty.obj c.apex).obj)
                (catElements.inclusion p k ≫ e ≫ i) (CatInfty.functor (c.leg ⟨k⟩)).hom))
    (K : SSet.{u}) (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    Nonempty (DiagramLimit p) ∧ Nonempty (DiagramColimit p) ∧
      (∃ (X : SSet.{u}) (q : X ⟶ K) (e : spaceElements p ⟶ X),
        IsClassifyingEquivalenceOfSpaces p q e) ∧
      ∀ (X : SSet.{u}) (q : X ⟶ K) (e : spaceElements p ⟶ X),
        IsClassifyingEquivalenceOfSpaces p q e →
        (∀ c : DiagramLimit p,
          ∃ θ : Spaces.space c.apex ⟶ (sectionSpace q : SSet.{u}),
            IsEquivalence θ ∧ ∀ k : K _⦋0⦌,
              AreNaturallyEquivalentOver q (θ ≫ sectionSpace.eval q k)
                (Spaces.map (c.leg ⟨k⟩) ≫ spaceElements.inclusion p k ≫ e)) ∧
        (∀ c : DiagramColimit p,
          ∃ i : X ⟶ Spaces.space c.apex,
            HigherCat.IsWeakEquivalence i ∧
            ∀ k : K _⦋0⦌,
              AreNaturallyEquivalentOver
                (stdSimplex.isTerminalObj₀.from (Spaces.space c.apex))
                (spaceElements.inclusion p k ≫ e ≫ i) (Spaces.map (c.leg ⟨k⟩))) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := quasicategory_catInfty.{u}
  obtain ⟨⟨c₀⟩, ⟨d₀⟩, hform⟩ := hCat K (p ≫ spacesToCat)
  let q₀ := spaceElements.proj p
  have hq₀ : SSet.leftFibrations q₀ := leftFibrations_spaceElementsProj p
  have hcl₀ : IsClassifyingEquivalenceOfSpaces p q₀ (𝟙 _) :=
    ⟨hq₀, have := hq₀.innerFibration; CatTransfer.isEquivalenceOver_refl q₀⟩
  obtain ⟨hlim₀, hcolim₀⟩ := hform _ q₀ _ (isClassifyingEquivalence_of_spaces hcl₀)
  obtain ⟨x₀, hx₀⟩ : ∃ s, spacesToCat.app _ s = c₀.apex := by
    obtain ⟨θ, hθ, -⟩ := hlim₀ c₀
    have := CatTransfer.kanComplex_sections hq₀
    exact exists_spacesToCat_app_eq _ (kanComplex_of_isEquivalence hθ)
  obtain ⟨y₀, hy₀⟩ : ∃ s, spacesToCat.app _ s = d₀.apex := by
    obtain ⟨i, hi, -⟩ := hcolim₀ d₀
    have := CatTransfer.kanComplex_of_isLocalization hi fun f =>
      SSet.leftFibrations.isCoCartesianEdge hq₀ f.down
    refine exists_spacesToCat_app_eq _ ?_
    have : IsIso (CatTransfer.toULiftSelf (CatInfty.obj d₀.apex).obj) := inferInstance
    exact HigherCat.kanComplex_of_isIso (CatTransfer.toULiftSelf (CatInfty.obj d₀.apex).obj)
  refine ⟨?_, ?_, ⟨_, q₀, 𝟙 _, hcl₀⟩, fun X q e he => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨c, -, -, hc⟩ := isFullInclusion_spacesToCat.exists_isLimitCone p c₀.2 hx₀
    exact ⟨⟨c, hc⟩⟩
  · obtain ⟨c, -, -, hc⟩ := isFullInclusion_spacesToCat.exists_isColimitCocone p d₀.2 hy₀
    exact ⟨⟨c, hc⟩⟩
  · let c' : DiagramLimit (p ≫ spacesToCat) := ⟨(SSet.coneSpaceMap spacesToCat p).app _ c.1,
      isLimitCone_coneSpaceMap isFullInclusion_spacesToCat c₀.2 hx₀ c.2⟩
    have hap : spacesToCat.app _ c.apex = c'.apex :=
      (SSet.coneApex_coneSpaceMap spacesToCat p c.1).symm
    obtain ⟨θ, hθ, heval⟩ :=
      ((hCat K _).2.2 X q _ (isClassifyingEquivalence_of_spaces he)).1 c'
    let ι : Spaces.space c.apex ⟶ (CatInfty.obj c'.apex).obj :=
      eqToHom (show Spaces.space c.apex = (CatInfty.obj c'.apex).obj from
        congrArg (fun z => (CatInfty.obj z).obj) hap)
    have : IsIso ι := inferInstanceAs (IsIso (eqToHom _))
    have hι : IsEquivalence ι :=
      have : Quasicategory (Spaces.space c.apex) :=
        (CatInfty.obj (spacesToCat.app _ c.apex)).property
      isEquivalence_of_isIso ι
    refine ⟨ι ≫ θ ≫ CatTransfer.toSectionSpace q,
      hι.comp (hθ.comp (CatTransfer.isEquivalence_toSectionSpace he.1)), fun k => ?_⟩
    have hleg : ι ≫ (CatInfty.functor (c'.leg ⟨k⟩)).hom = Spaces.map (c.leg ⟨k⟩) := by
      refine (CatInfty.functor_hom_congr ((c.leg ⟨k⟩).map spacesToCat) (c'.leg ⟨k⟩) hap rfl
        (coneLeg_coneSpaceMap_edge spacesToCat p c.1 ⟨k⟩).symm).trans ?_
      exact (Category.comp_id _).trans (functor_map_spacesToCat _)
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left ι (heval k)
    rw [reassoc_of% hleg, ← Category.assoc (catElements.inclusion _ k),
      catElements_inclusion_spaceElementsIso_inv] at h
    rw [Category.assoc, Category.assoc, CatTransfer.toSectionSpace_eval]
    exact h
  · let c' : DiagramColimit (p ≫ spacesToCat) := ⟨(SSet.coconeSpaceMap spacesToCat p).app _ c.1,
      isColimitCocone_coconeSpaceMap isFullInclusion_spacesToCat d₀.2 hy₀ c.2⟩
    have hap : spacesToCat.app _ c.apex = c'.apex :=
      (SSet.coconeApex_coconeSpaceMap spacesToCat p c.1).symm
    obtain ⟨i, hi, hlegs⟩ :=
      ((hCat K _).2.2 X q _ (isClassifyingEquivalence_of_spaces he)).2 c'
    let ι : Spaces.space c.apex ⟶ (CatInfty.obj c'.apex).obj :=
      eqToHom (show Spaces.space c.apex = (CatInfty.obj c'.apex).obj from
        congrArg (fun z => (CatInfty.obj z).obj) hap)
    have : IsIso ι := inferInstanceAs (IsIso (eqToHom _))
    refine ⟨i ≫ inv ι, (CatTransfer.isWeakEquivalence_of_isLocalization_uliftMap hi).comp
      (HigherCat.isWeakEquivalence_of_isIso (inv ι)), fun k => ?_⟩
    have : Quasicategory (Spaces.space c.apex) :=
      (CatInfty.obj (spacesToCat.app _ c.apex)).property
    have := CatTransfer.innerFibration_from (Spaces.space c.apex)
    have hleg : (CatInfty.functor (c'.leg ⟨k⟩)).hom ≫ inv ι = Spaces.map (c.leg ⟨k⟩) := by
      have h := (CatInfty.functor_hom_congr ((c.leg ⟨k⟩).map spacesToCat) (c'.leg ⟨k⟩) rfl hap
        (coconeLeg_coconeSpaceMap_edge spacesToCat p c.1 ⟨k⟩).symm)
      rw [functor_map_spacesToCat] at h
      refine ((congrArg (· ≫ inv ι) ((Category.id_comp _).symm.trans h)).trans
        (Category.assoc _ _ _)).trans ?_
      exact (congrArg (Spaces.map (c.leg ⟨k⟩) ≫ ·) (IsIso.hom_inv_id ι)).trans
        (Category.comp_id _)
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right
      (r := stdSimplex.isTerminalObj₀.from (Spaces.space c.apex)) (inv ι)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (hlegs k)
    rw [hleg] at h
    simp only [Category.assoc] at h
    rw [← Category.assoc (catElements.inclusion _ k),
      catElements_inclusion_spaceElementsIso_inv] at h
    exact h

end InfinityCat
