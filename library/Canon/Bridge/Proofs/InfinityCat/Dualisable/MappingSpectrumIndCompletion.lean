import Canon.Bridge.Proofs.InfinityCat.Dualisable.OmegaInfinityExact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndObjects
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IsIndCompletion
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaEvaluation
import Canon.InfinityCat.MappingSpectrum
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.IndCompletionIso
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.TwistedArrow.Symmetry

/-!
# Mapping spectra exhibit the exact functors as an Ind-completion

Let `C` be a small infinity-category whose opposite has finite colimits.  Exchanging sources and
targets, a mapping space functor of `C` is one of `Cᵒᵖ`, so its transpose is a Yoneda embedding of
`Cᵒᵖ` and exhibits the left exact functors `C ⟶ Spaces` as `Ind(Cᵒᵖ)`.  Hence, when `Ω^∞`
identifies the right exact functors `C ⟶ Sp` with the left exact functors to spaces, the
transpose of a mapping spectrum functor exhibits those as `Ind(Cᵒᵖ)`.

See more: Gaitsgory–Rozenblyum, Chapter 1, proof of Proposition 7.3.2; Lurie, *Higher topos
theory*, Corollary 5.3.5.4.

## Main results

* `InfinityFoundations.IsClassifiedBySpaces.of_iso`
* `InfinityCat.exists_isIndCompletion_isLeftExact`
* `InfinityCat.exists_isIndCompletion_rightExactFunctors`
* `InfinityCat.exists_isIndCompletion_rightExactFunctors_of_stable`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits Cardinal
open SSet hiding Homotopy
open InfinityFoundations (IsClassifiedBySpaces IsYonedaEmbedding adjointFunctor spectra
  omegaInfinity classifiedFibration)
open MonoidalClosed (curry uncurry pre)

namespace InfinityFoundations

/-- Classification is carried along an isomorphism of left fibrations over an isomorphism of
their bases. -/
theorem IsClassifiedBySpaces.of_iso {B B' E E' : SSet.{w + 1}} [SSet.Quasicategory B]
    [SSet.Quasicategory B'] {p : E ⟶ B} {F : B ⟶ kanComplexNerve.{w}}
    (h : IsClassifiedBySpaces p F) (a : E' ≅ E) (b : B' ≅ B) {p' : E' ⟶ B'}
    (hp : a.hom ≫ p = p' ≫ b.hom) : IsClassifiedBySpaces p' (b.hom ≫ F) := by
  obtain ⟨hl, χ, hχ⟩ := h
  have hl' : SSet.leftFibrations p' :=
    (MorphismProperty.arrow_mk_iso_iff SSet.leftHornInclusions.rlp (Arrow.isoMk a b hp)).2 hl
  have hq : ∀ {T : SSet.{w + 1}} (G : T ⟶ kanComplexNerve.{w}),
      SSet.leftFibrations (classifiedFibration.proj G) := fun G =>
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback G pointedSpacesProjection).flip
      (InfinityCat.altSlice.leftFibrations_forget _)
  have := hl.innerFibration
  have := (hq F).innerFibration
  have : SSet.Quasicategory E := quasicategory_of_innerFibration p
  have : SSet.Quasicategory (classifiedFibration F) :=
    quasicategory_of_innerFibration (classifiedFibration.proj F)
  have : IsIso (classifiedFibration.baseChange b.hom F) := by
    unfold classifiedFibration.baseChange
    apply pullback.map_isIso
  let c := asIso (classifiedFibration.baseChange b.hom F)
  refine ⟨hl', a.hom ≫ χ ≫ c.inv, InfinityCat.IsEquivalence.isEquivalenceOver ?_
    hl'.isCoCartesianFibration (hq _).isCoCartesianFibration ?_⟩
  · have := InfinityCat.quasicategory_of_iso a.symm
    exact (InfinityCat.isEquivalence_of_isIso a.hom).comp
      (hχ.isEquivalence.comp (InfinityCat.isEquivalence_of_isIso c.inv))
  · refine (cancel_mono b.hom).1 ?_
    have hc : c.inv ≫ classifiedFibration.proj (b.hom ≫ F) ≫ b.hom =
        classifiedFibration.proj F :=
      (Iso.inv_comp_eq c).2 (classifiedFibration.baseChange_proj b.hom F).symm
    simp only [Category.assoc, hc, hχ.1, hp]

end InfinityFoundations

namespace InfinityCat

/-- An isomorphism of simplicial sets preserves finite colimits. -/
theorem isRightExact_of_isIso {X Y : SSet.{u}} (F : X ⟶ Y) [IsIso F] : SSet.IsRightExact F :=
  fun _ _ _ _ hc => mapsToColimit_of_isIso F hc

/-- Left exactness is unchanged by composing with an isomorphism. -/
theorem isLeftExact_iso_comp_iff {X X' Y : SSet.{u}} [Quasicategory X] [Quasicategory X']
    [Quasicategory Y] (e : X' ≅ X) (F : X ⟶ Y) :
    SSet.IsLeftExact (e.hom ≫ F) ↔ SSet.IsLeftExact F := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have : Quasicategory X'.op := JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := JoyalHorn.quasicategory_op
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := isRightExact_comp (isRightExact_of_isIso (opFunctor.map e.inv)) h
    rwa [← Functor.map_comp, e.inv_hom_id_assoc] at this
  · change SSet.IsRightExact (opFunctor.map (e.hom ≫ F))
    rw [Functor.map_comp]
    exact isRightExact_comp (isRightExact_of_isIso _) h

/-- An isomorphism carries a full simplicial subset onto the one on the images of its
vertices. -/
theorem exists_iso_fullSubcomplex_of_iso {X Y : SSet.{u}} (Φ : X ≅ Y) {P : Set (X _⦋0⦌)}
    {Q : Set (Y _⦋0⦌)} (h : ∀ x, x ∈ P ↔ Φ.hom.app _ x ∈ Q) :
    ∃ e : (fullSubcomplex X P : SSet.{u}) ≅ (fullSubcomplex Y Q : SSet.{u}),
      e.hom ≫ (fullSubcomplex Y Q).ι = (fullSubcomplex X P).ι ≫ Φ.hom := by
  let u : (fullSubcomplex X P : SSet.{u}) ⟶ (fullSubcomplex Y Q : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex X P).ι ≫ Φ.hom) (range_le_fullSubcomplex (P := Q) _ fun x =>
      (h _).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let v : (fullSubcomplex Y Q : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex Y Q).ι ≫ Φ.inv) (range_le_fullSubcomplex (P := P) _ fun y => by
      refine (h _).2 ?_
      change Φ.hom.app _ (Φ.inv.app _ y.1) ∈ Q
      rw [Iso.inv_hom_id_app_apply]
      exact (vertex_mem_fullSubcomplex_iff _).1 y.2)
  exact ⟨⟨u, v, (cancel_mono (fullSubcomplex X P).ι).1 (by simp [u, v]),
    (cancel_mono (fullSubcomplex Y Q).ι).1 (by simp [u, v])⟩, by simp [u]⟩

/-- A functor that an equivalence carries to an Ind-completion is an Ind-completion. -/
theorem isIndCompletion_of_isEquivalence_comp {A B D : SSet.{u}} {f : A ⟶ B} {R : B ⟶ D}
    (hR : IsEquivalence R) (h : IsIndCompletion.{w} (f ≫ R)) : IsIndCompletion.{w} f := by
  obtain ⟨_, _, hcol, hff, hcpt, hgen⟩ := h
  obtain ⟨hB, -, G, h₁, h₂⟩ := id hR
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, R, h₂.symm, h₁.symm⟩
  have hGc := (preservesSmallColimits_iff G).1 (IsEquivalence.preservesSmallColimits.{w} hG)
  have hcolB : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ B),
      SSet.IsCardinalFiltered.{w} ℵ₀ K →
        ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
    intro K hK p hfil
    obtain ⟨c, hc⟩ := hcol K hK (p ≫ R) hfil
    have hh := hGc K hK _ _ (isColimitCocone_of_sset hc)
    have hp : AreNaturallyEquivalent (ι₀ ≫ coconeCylinder c ≫ G) p := by
      rw [← Category.assoc, ι₀_coconeCylinder, Category.assoc]
      have := h₁.symm.comp_left p
      rwa [Category.comp_id] at this
    obtain ⟨h', hh₀, hh'⟩ := exists_isColimitCocone_of_areNaturallyEquivalent hh hp
    obtain ⟨c', hc', hx⟩ := exists_coconeCylinder_eq (p := p) h' _ hh₀ hh'.1
    exact ⟨c', IsColimitCocone.sset (by rwa [hc', hx])⟩
  have hext : IsFilteredExtension.{w} (f ≫ R) f G := by
    refine ⟨fun K hK p c hfil hc => IsEquivalence.preservesSmallColimits.{w} hG K hK p c hc, ?_⟩
    have := h₁.symm.comp_left f
    rwa [Category.comp_id, ← Category.assoc] at this
  obtain ⟨hfff, hfc, hfg⟩ := (isEquivalence_iff_of_isFilteredExtension
    (fun K hK hfil p => hcol K hK p hfil) hff.toInfinityCat hcpt
    (fun P hP hc x => hgen P (fun a => hP _ ⟨a, rfl⟩) hc x) hext).1 hG
  exact ⟨inferInstance, hB, hcolB, hfff.toQuasicategory, hfc, fun P hP hc x => hfg P
    (by rintro _ ⟨a, rfl⟩; exact hP a) hc x⟩

variable {C : SSet.{w + 1}}

/-- The exchange of the factors of the base of the twisted arrows of the opposite lies under the
exchange of sources and targets. -/
theorem flipIso_hom_twistedDiagonal :
    (TwistedArrow.flipIso C).hom ≫ C.twistedDiagonal = C.op.twistedDiagonal ≫
      ((opFunctorCompOpFunctorIso.app C ⊗ᵢ Iso.refl C.op) ≪≫ β_ C C.op).hom := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, TwistedArrow.flipIso_hom_source, Category.assoc]
    simp
  · rw [Category.assoc, TwistedArrow.flipIso_hom_target, Category.assoc]
    simp

variable [Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- A mapping space functor of `C`, exchanged, is one of `Cᵒᵖ`: its transpose exhibits the left
exact functors `C ⟶ Spaces` as the Ind-completion of `Cᵒᵖ`. -/
theorem exists_isIndCompletion_isLeftExact (hC : SSet.HasFiniteColimits C.op)
    {F : C.op ⊗ C ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces C.twistedDiagonal F) :
    ∃ f : C.op ⟶ (fullSubcomplex ((ihom C).obj kanComplexNerve.{w})
        {G | SSet.IsLeftExact (homOfVertex G)} : SSet.{w + 1}),
      f ≫ (fullSubcomplex _ _).ι = curry ((β_ C C.op).hom ≫ F) ∧ IsIndCompletion.{w} f := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory infinityCategoryOfSpaces.{w} := quasicategory_kanComplexNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := JoyalHorn.quasicategory_op
  have : ∀ n, Small.{w} (C.op.obj n) := fun n => small_map (SSet.opObjEquiv (X := C) (n := n))
  let φ : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  let b : C.op.op ⊗ C.op ≅ C.op ⊗ C := (φ ⊗ᵢ Iso.refl C.op) ≪≫ β_ C C.op
  let j : C.op ⟶ presheaves.{w} C.op := curry (b.hom ≫ F)
  have hj : IsYonedaEmbedding j := by
    rw [IsYonedaEmbedding, adjointFunctor, InfinityFoundations.evaluation,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    exact hF.of_iso (TwistedArrow.flipIso C) b flipIso_hom_twistedDiagonal
  obtain ⟨jI, hjI, hI⟩ : ∃ jI : C.op ⟶ (fullSubcomplex (presheaves.{w} C.op)
      {X | SSet.IsLeftExact (homOfVertex (D := infinityCategoryOfSpaces.{w}) X)} : SSet.{w + 1}),
      jI ≫ (fullSubcomplex _ _).ι = j ∧ IsIndCompletion.{w} jI := by
    rw [← InfinityFoundations.indCategory_eq_fullSubcomplex_isLeftExact hC
      (hκ := isRegular_aleph0)]
    exact exists_isIndCompletion_indCategory hj
  -- the left exact presheaves on `Cᵒᵖ` are the left exact functors out of `C`
  obtain ⟨e, he⟩ := exists_iso_fullSubcomplex_of_iso
    (P := {X : (presheaves.{w} C.op) _⦋0⦌ |
      SSet.IsLeftExact (homOfVertex (D := infinityCategoryOfSpaces.{w}) X)})
    (Q := {G : ((ihom C).obj kanComplexNerve.{w}) _⦋0⦌ | SSet.IsLeftExact (homOfVertex G)})
    ((⟨(pre φ.inv).app _, (pre φ.hom).app _, by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, φ.hom_inv_id, MonoidalClosed.pre_id]
        rfl, by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, φ.inv_hom_id, MonoidalClosed.pre_id]
        rfl⟩ : (ihom C.op.op).obj kanComplexNerve.{w} ≅ (ihom C).obj kanComplexNerve.{w}))
    (fun X => by
      change _ ↔ SSet.IsLeftExact (homOfVertex (((pre φ.inv).app _).app _ X))
      rw [homOfVertex_pre_app_vertex]
      exact (isLeftExact_iso_comp_iff φ.symm _).symm)
  refine ⟨jI ≫ e.hom, ?_, hI.of_iso (Iso.refl _) e (Category.id_comp _)⟩
  refine (Category.assoc _ _ _).trans ((congrArg (jI ≫ ·) he).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hjI).trans ?_)
  refine MonoidalClosed.uncurry_injective ?_
  refine ((MonoidalClosed.uncurry_natural_left _ _).trans
    ((congrArg _ (MonoidalClosed.uncurry_pre _ _)).trans ?_))
  rw [whisker_exchange_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
    MonoidalClosed.uncurry_curry]
  ext d ⟨c, x⟩
  rfl

/-- **The mapping spectra exhibit the right exact functors `C ⟶ Sp` as `Ind(Cᵒᵖ)`**, given that
`Ω^∞` identifies these with the left exact functors to spaces. -/
theorem exists_isIndCompletion_rightExactFunctors (hC : SSet.HasFiniteColimits C.op)
    (hOmega : ∃ R : (rightExactFunctors C spectra.{w} : SSet.{w + 1}) ⟶
        (fullSubcomplex ((ihom C).obj kanComplexNerve.{w})
          {G | SSet.IsLeftExact (homOfVertex G)} : SSet.{w + 1}),
      R ≫ (fullSubcomplex _ _).ι =
          (rightExactFunctors C spectra.{w}).ι ≫ (ihom C).map omegaInfinity.{w} ∧
        IsEquivalence R)
    {m : C.op ⊗ C ⟶ spectra.{w}} (hm : IsMappingSpectrumFunctor m) :
    ∃ f : C.op ⟶ (rightExactFunctors C spectra.{w} : SSet.{w + 1}),
      f ≫ (rightExactFunctors C spectra.{w}).ι = curry ((β_ C C.op).hom ≫ m) ∧
        IsIndCompletion.{w} f := by
  obtain ⟨R, hR, hRe⟩ := hOmega
  obtain ⟨g, hg, hgI⟩ := exists_isIndCompletion_isLeftExact hC hm.2.2.2
  have hmem : ∀ x : C.op _⦋0⦌,
      SSet.IsRightExact (homOfVertex ((curry ((β_ C C.op).hom ≫ m)).app _ x)) := fun x => by
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry, ← Category.assoc, lift_braiding_hom]
    exact hm.2.1 x
  let f : C.op ⟶ (rightExactFunctors C spectra.{w} : SSet.{w + 1}) :=
    Subcomplex.lift (curry ((β_ C C.op).hom ≫ m)) (range_le_fullSubcomplex _ hmem)
  refine ⟨f, Subcomplex.lift_ι _ _, isIndCompletion_of_isEquivalence_comp hRe ?_⟩
  have e : f ≫ R = g := by
    refine (cancel_mono (fullSubcomplex _ _).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hR).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [Subcomplex.lift_ι, hg]
    exact (MonoidalClosed.curry_natural_right _ _).symm.trans
      (congrArg curry (Category.assoc _ _ _))
  rwa [e]

/-- **The mapping spectra of a small stable infinity-category exhibit the exact functors to
spectra as `Ind(Cᵒᵖ)`**, given that spectra are stable. -/
theorem exists_isIndCompletion_rightExactFunctors_of_stable (hC : IsStableCategory C)
    (hSp : IsStableCategory spectra.{w}) {m : C.op ⊗ C ⟶ spectra.{w}}
    (hm : IsMappingSpectrumFunctor m) :
    ∃ f : C.op ⟶ (rightExactFunctors C spectra.{w} : SSet.{w + 1}),
      f ≫ (rightExactFunctors C spectra.{w}).ι = curry ((β_ C C.op).hom ≫ m) ∧
        IsIndCompletion.{w} f :=
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  exists_isIndCompletion_rightExactFunctors (hasFiniteColimits_of_stable (isStableCategory_op hC))
    (InfinityFoundations.exists_isEquivalence_omegaInfinity_leftExact hC hSp) hm

end InfinityCat
