import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentable
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionCocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaEvaluation
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.CospectrumExtensions
import Canon.InfinityFoundations.Spectra
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.LocalObjects.LocalRestriction
import Canon.Lemmas.InfinityCat.LocalObjects.Presentable
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalProperty
import Canon.Lemmas.InfinityCat.PresentableGenerators.Filtered
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.PresentableTensor.Proofs.Localised
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.ZeroSpectrum
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# The universal property of spectra

Spectra are the spectrum diagrams of spaces, which are the local objects of a small set of edges
of presheaves on the opposite of the cylinder of the band.  So a functor out of spectra that
preserves small colimits into a presentable stable `∞`-category `D` is determined by, and
arbitrary on, its value at the image of the point under a left adjoint of `Ω^∞`.

See more: Lurie, *Higher algebra*, Corollary 1.4.4.6.

## Main results

* `InfinityFoundations.isEquivalence_evalAt_uliftSpectra`: in every larger universe.
* `InfinityFoundations.isEquivalence_evalAt_spectra`
-/

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band IsEquivalence IsUniversalArrow cocontinuousFunctors)

/-- Evaluations at the ends of an invertible edge are naturally equivalent. -/
theorem areNaturallyEquivalent_evalAt_of_edge {X D : SSet.{u}} [Quasicategory D] {a b : X _⦋0⦌}
    (g : Edge a b) (hg : X.IsInvertibleEdge g.edge) :
    InfinityCat.AreNaturallyEquivalent (evalAt D a) (evalAt D b) := by
  refine ⟨lift (snd _ _ ≫ SSet.yonedaEquiv.symm g.edge) (fst _ _) ≫ (ihom.ev X).app D, ?_, ?_,
    fun F => ?_⟩
  · rw [comp_lift_assoc, ι₀_snd_assoc, const_comp, InfinityCat.yonedaEquiv_symm_app_zero,
      g.src_eq, ι₀_fst]
    rfl
  · rw [comp_lift_assoc, ι₁_snd_assoc, const_comp, InfinityCat.yonedaEquiv_symm_app_one,
      g.tgt_eq, ι₁_fst]
    rfl
  · have h := InfinityCat.LocalizationExistence.isInvertibleEdge_app (homOfVertex F) hg
    refine InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_
      (CobordismGeneral.Localisation.isInvertibleEdge_mk' h)
    refine Eq.trans (congrArg ((homOfVertex F).app (op ⦋1⦌))
      (SSet.yonedaEquiv.apply_symm_apply g.edge).symm) ?_
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [InfinityCat.homOfVertex_eq_lift_ev, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ (ihom.ev X).app D) ?_
    rw [comp_lift, comp_lift, lift_fst, lift_snd_assoc, Category.comp_id, Category.id_comp,
      SSet.comp_const]

/-- The simplices of the nerve of the band are few. -/
theorem small_nerve_band (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((nerve Band.{w + 1}).obj n) := by
  have hinj : Function.Injective
      fun σ : ComposableArrows Band.{w + 1} n.unop.len => σ.obj :=
    fun σ τ h => CategoryTheory.Functor.ext (fun i => congrFun h i)
      fun _ _ _ => Subsingleton.elim _ _
  have : Countable ((nerve Band.{w + 1}).obj n) := hinj.countable
  exact Countable.toSmall _

/-- Presheaves on a small `∞`-category are presentable, with filtered diagrams of
generators. -/
theorem isPresentable_presheaves_filtered {C : SSet.{w + 1}} [Quasicategory C]
    [∀ n, Small.{w} (C.obj n)] [Quasicategory (presheaves.{w} C)] :
    InfinityCat.IsPresentable.{w} (presheaves.{w} C) := by
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding C
  have : Small.{w} (Set.range (j.app (op ⦋0⦌))) := small_range _
  refine InfinityCat.isPresentable_of_detectsInvertible
    (InfinityCat.hasSmallColimits_presheaves C)
    InfinityCat.hasSmallFillers_presheaves.locallySmall Cardinal.isRegular_aleph0
    (Set.range (j.app (op ⦋0⦌)))
    (fun g => ?_) (InfinityCat.DetectsInvertible.of_generates fun X => ?_)
  · rintro ⟨c, rfl⟩
    exact InfinityCat.isCardinalCompact_app_of_isYonedaEmbedding hj le_rfl c
  · refine ⟨_, InfinityCat.KanExtensions.commaCone j X,
      (InfinityCat.isExtendedAt_proj_iff j X).1 (isExtendedAt_proj_of_isYonedaEmbedding hj X),
      fun k => ?_⟩
    rw [InfinityCat.KanExtensions.ι₀_commaCone]
    exact ⟨_, rfl⟩

/-- The simplices of the opposite of the cylinder of the band are few. -/
theorem small_obj_band (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((nerve Band.{w + 1} ⊗ Δ[1]).op.obj n) := by
  have hB : ∀ n, Small.{w} ((nerve Band.{w + 1} ⊗ Δ[1]).obj n) := fun n => by
    have := small_nerve_band.{w} n
    have : Small.{w} ((Δ[1] : SSet.{w + 1}).obj n) := InfinityCat.small_obj_stdSimplex 1 n
    exact small_of_injective (β := (nerve Band.{w + 1}).obj n × (Δ[1] : SSet.{w + 1}).obj n)
      (f := fun x => (x.1, x.2)) fun x y h =>
        Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact inferInstanceAs (Small.{w} ((nerve Band.{w + 1} ⊗ Δ[1]).obj _))

/-- The canonical map to the double opposite carries a vertex to the vertex itself. -/
theorem eqToHom_op_op_app {X : SSet.{u}} (x : X _⦋0⦌) :
    (eqToHom (LeftExactCone.op_op X).symm).app _ x = opObjEquiv.symm (opObjEquiv.symm x) := by
  simp only [eqToHom_app]
  rfl

/-- Spectrum diagrams of spaces are equivalent to spectra, compatibly with `Ω^∞`. -/
theorem exists_isEquivalence_spectra :
    ∃ ψ : (spectrumDiagrams kanComplexNerve.{w} : SSet.{w + 1}) ⟶ spectra.{w},
      IsEquivalence ψ ∧ (∀ z, ∃ y, ψ.app (op ⦋0⦌) y = z) ∧
        ψ ≫ omegaInfinity.{w} = (spectrumDiagrams kanComplexNerve.{w}).ι ≫
          evalAt kanComplexNerve.{w} ((ι₁ : nerve Band.{w + 1} ⟶ _ ⊗ Δ[1]).app _
            (staircaseToBand.app _ (staircaseVertex 0))) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  obtain ⟨ψ, hψev, hψ⟩ := exists_map_spectrumObjects (C := kanComplexNerve.{w}) fun p =>
    InfinityCat.exists_isFinalCone_kanComplexNerve (fun n => inferInstance) p
  have : Quasicategory spectra.{w} := quasicategory_spectra
  have : Quasicategory (spectrumDiagrams kanComplexNerve.{w} : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  refine ⟨ψ, InfinityCat.isEquivalence_of_trivialFibration (Y := spectra.{w}) ψ hψ, fun z => ?_,
    hψev⟩
  have h₀ : HasLiftingProperty (⊥ : (Δ[0] : SSet.{w + 1}).Subcomplex).ι ψ := by
    rw [← boundary_zero]
    exact hψ 0
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{w + 1}).Subcomplex).ι ψ
      (SSet.yonedaEquiv.symm z) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
  exact ((SSet.yonedaEquiv_comp _ ψ).symm.trans (congrArg _ sq.fac_right)).trans
    (SSet.yonedaEquiv.apply_symm_apply z)

/-- Presheaves whose spectrum diagrams are the local objects of a set of edges give, as those
local objects, spectra, with `Ω^∞` the value at the base vertex. -/
theorem exists_isEquivalence_localSubcategory_spectra
    (W : Set ((presheaves.{w} (nerve Band.{w + 1} ⊗ Δ[1]).op) _⦋1⦌))
    (hW : ∀ X, InfinityCat.IsLocalObject W X ↔
      diagramVertex (eqToHom (LeftExactCone.op_op (nerve Band.{w + 1} ⊗ Δ[1])).symm ≫
          homOfVertex X) ∈ (spectrumDiagrams kanComplexNerve.{w}).obj (op ⦋0⦌)) :
    ∃ θ : (InfinityCat.localSubcategory W : SSet.{w + 1}) ⟶ spectra.{w},
      IsEquivalence θ ∧ (∀ z, ∃ y, θ.app (op ⦋0⦌) y = z) ∧
        (InfinityCat.localSubcategory W).ι ≫ evalAt kanComplexNerve.{w}
            (opObjEquiv.symm (opObjEquiv.symm ((ι₁ : nerve Band.{w + 1} ⟶ _ ⊗ Δ[1]).app _
              (staircaseToBand.app _ (staircaseVertex 0))))) = θ ≫ omegaInfinity.{w} := by
  let B := nerve Band.{w + 1} ⊗ Δ[1]
  let S := kanComplexNerve.{w}
  let b₀ : B _⦋0⦌ :=
    (ι₁ : nerve Band.{w + 1} ⟶ B).app _ (staircaseToBand.app _ (staircaseVertex 0))
  let i₀ : B ≅ B.op.op := eqToIso (LeftExactCone.op_op B).symm
  have : IsIso ((pre i₀.hom).app S) :=
    ⟨(pre i₀.inv).app S, by rw [← NatTrans.comp_app, ← pre_map, i₀.inv_hom_id, pre_id,
        NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← pre_map, i₀.hom_inv_id, pre_id, NatTrans.id_app]⟩
  have hSD : InfinityCat.fullSubcomplex _ {G | G ∈ (spectrumDiagrams S).obj (op ⦋0⦌)} =
      spectrumDiagrams S :=
    congrArg (InfinityCat.fullSubcomplex _)
      (Set.ext fun G => InfinityCat.vertex_mem_fullSubcomplex_iff G)
  obtain ⟨e, he⟩ : ∃ e : (InfinityCat.localSubcategory W : SSet.{w + 1}) ≅
      (spectrumDiagrams S : SSet.{w + 1}), e.hom ≫ (spectrumDiagrams S).ι =
        (InfinityCat.localSubcategory W).ι ≫ (pre i₀.hom).app S := by
    rw [← hSD]
    exact InfinityCat.exists_iso_fullSubcomplex (asIso ((pre i₀.hom).app S)) fun X => by
      change InfinityCat.IsLocalObject W X ↔
        ((pre i₀.hom).app S).app _ X ∈ (spectrumDiagrams S).obj (op ⦋0⦌)
      rw [hW, ← pre_app_diagramVertex, diagramVertex_homOfVertex_eq]
      rfl
  obtain ⟨ψ, hψ, hsurjψ, hψΩ⟩ := exists_isEquivalence_spectra.{w}
  have : Quasicategory S := quasicategory_kanComplexNerve
  have : Quasicategory (spectrumDiagrams S : SSet.{w + 1}) := hψ.1
  have : Quasicategory (InfinityCat.localSubcategory W : SSet.{w + 1}) :=
    InfinityCat.quasicategory_of_iso e.symm
  refine ⟨e.hom ≫ ψ, (InfinityCat.isEquivalence_of_isIso e.hom).comp hψ, fun z => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hsurjψ z
    exact ⟨e.inv.app _ y,
      congrArg (ψ.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) y)⟩
  · have hc₀ : i₀.hom.app _ b₀ = opObjEquiv.symm (opObjEquiv.symm b₀) := eqToHom_op_op_app b₀
    have h₁ : e.hom ≫ (spectrumDiagrams S).ι ≫ evalAt S b₀ =
        (InfinityCat.localSubcategory W).ι ≫ evalAt S (opObjEquiv.symm (opObjEquiv.symm b₀)) := by
      rw [← Category.assoc e.hom, he, Category.assoc, pre_comp_evalAt, hc₀]
    exact h₁.symm.trans ((congrArg (e.hom ≫ ·) hψΩ).symm.trans (Category.assoc _ _ _).symm)

/-- **The universal property of spectra in every larger universe.**  For a left adjoint `L` of
`Ω^∞` evaluation at the image of the point identifies the functors from spectra to a presentable
stable `D` that preserve small colimits with `D`. -/
theorem isEquivalence_evalAt_uliftSpectra
    {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}}
    (hL : InfinityCat.IsLeftAdjoint L omegaInfinity.{w}) (D : SSet.{max (w + 1) v})
    [Quasicategory D]
    (hD : InfinityCat.IsPresentable.{w} D) (hst : IsStableCategory D) :
    IsEquivalence ((cocontinuousFunctors.{w} (uliftFunctor.{v}.obj spectra.{w}) D).ι ≫
      evalAt D (ULift.up (L.app (op ⦋0⦌) kanComplexNerve.point.{w}))) := by
  let B := nerve Band.{w + 1} ⊗ Δ[1]
  let J := B.op
  let S := kanComplexNerve.{w}
  let P := presheaves.{w} J
  have : Quasicategory S := quasicategory_kanComplexNerve
  have : Quasicategory (Δ[1] : SSet.{w + 1}) := ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory B := quasicategory_tensor
  have : Quasicategory J := JoyalHorn.quasicategory_op
  have : Quasicategory J.op := JoyalHorn.quasicategory_op
  have : Quasicategory P := inferInstance
  have : ∀ n, Small.{w} (J.obj n) := fun n => small_obj_band n
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding J
  obtain ⟨χ, hχ⟩ := id hj.2
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation hj hχ
  obtain ⟨W, hWs, hWloc, hWD⟩ := exists_spectrumEdges.{v} j hφ
  let Z : SSet.{w + 1} := (InfinityCat.localSubcategory W : SSet.{w + 1})
  have : Quasicategory Z := InfinityCat.quasicategory_fullSubcomplex _
  have hP : InfinityCat.IsPresentable.{w} P := isPresentable_presheaves_filtered
  obtain ⟨κ, hκ, hκW⟩ := hP.exists_cardinal_compactEnds W
  obtain ⟨L₀, hL₀⟩ := InfinityCat.exists_isLeftAdjoint_localSubcategory hκ
    (fun U hU => InfinityCat.hasColimitsOfShape_of_hasSmallColimits hP.1 hU)
    InfinityCat.hasSmallFillers_presheaves hκW
  obtain ⟨hle, hL₀e⟩ :=
    InfinityCat.exists_isEquivalence_uliftRestriction_localSubcategory.{w, v} hP hL₀ D
  let b₀ : B _⦋0⦌ :=
    (ι₁ : nerve Band.{w + 1} ⟶ B).app _ (staircaseToBand.app _ (staircaseVertex 0))
  let x₀ : J _⦋0⦌ := opObjEquiv.symm b₀
  let c₀ : J.op _⦋0⦌ := opObjEquiv.symm x₀
  -- restriction along the Yoneda embedding
  have hres : IsEquivalence ((cocontinuousFunctors.{w} (uliftFunctor.{v}.obj P) D).ι ≫
      (pre (uliftFunctor.{v}.map j)).app D) :=
    isEquivalence_restriction_cocontinuousFunctors.{v} hj (E := D) hD.1
  -- the value at the local object of the representable
  have hZ : IsEquivalence ((cocontinuousFunctors.{w} (uliftFunctor.{v}.obj Z) D).ι ≫
      evalAt D (ULift.up (L₀.app _ (j.app _ x₀)))) := by
    have h := hL₀e.comp (hWD D hst hres)
    rw [Subcomplex.lift_ι_assoc, Category.assoc] at h
    exact (congrArg ((cocontinuousFunctors.{w} (uliftFunctor.{v}.obj Z) D).ι ≫ ·)
      (pre_comp_evalAt (uliftFunctor.{v}.map L₀) (ULift.up (j.app _ x₀)))) ▸ h
  -- local objects are spectra
  have : Quasicategory spectra.{w} := quasicategory_spectra
  obtain ⟨θ, hθ, hsurj, hΩ⟩ := exists_isEquivalence_localSubcategory_spectra W hWloc
  -- universal arrows out of the point
  obtain ⟨hm, hi⟩ := isStronglyInitial_classified_target hj.1 hχ c₀
  obtain ⟨η, -, hη⟩ := exists_universalArrow_evalAt_of_isStronglyInitial hm hi
    (hasColimitsAlong_vertex c₀) fun k z θ =>
      InfinityCat.isColimitCylinder_of_isWeakEquivalence_points k z θ
  obtain ⟨u, -, -, hu⟩ := id hL₀
  obtain ⟨e₁, -, he₁⟩ := hu (j.app _ (opObjEquiv c₀))
  obtain ⟨c, hc⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (E := S) (Truncated.HomotopyCategory.homMk η.toTruncated ≫
      Truncated.HomotopyCategory.homMk (e₁.map (evalAt S c₀)).toTruncated)
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ c).2 hc.symm
  have key : ∀ F : Z ⟶ S, F = θ ≫ omegaInfinity.{w} → ∀ (d : Z _⦋0⦌)
      (c : Edge kanComplexNerve.point.{w} (F.app _ d)), IsUniversalArrow F c →
        ∃ c' : Edge kanComplexNerve.point.{w} (omegaInfinity.{w}.app _ (θ.app _ d)),
          IsUniversalArrow omegaInfinity.{w} c' := by
    rintro F rfl d c hc
    exact ⟨c, hc.of_equivalence_comp hθ hsurj⟩
  obtain ⟨c', hc'⟩ := key _ hΩ _ c (IsUniversalArrow.comp_of_compStruct hη he₁ s)
  have : Quasicategory infinityCategoryOfSpaces.{w} := quasicategory_kanComplexNerve
  obtain ⟨v, -, -, hv⟩ := id hL
  obtain ⟨eL, -, heL⟩ := hv kanComplexNerve.point.{w}
  obtain ⟨g, hg'⟩ := hc'.exists_isInvertibleEdge heL
  have hg : spectra.{w}.IsInvertibleEdge g.edge :=
    (InfinityCat.isInvertibleEdge_iff_edge g).1 hg'
  have hx₀ : opObjEquiv c₀ = x₀ := opObjEquiv.apply_symm_apply x₀
  rw [← hx₀] at hZ
  obtain ⟨R, hR, hRe⟩ :=
    (SSet.Ulift.isEquivalence_map.{v} hθ).restrictsToEquivalence_cocontinuousMaps (E := D)
  refine IsEquivalence.of_areNaturallyEquivalent ?_
    ((areNaturallyEquivalent_evalAt_of_edge (SSet.Ulift.edgeUp.{v} g)
      ((InfinityCat.isInvertibleEdge_iff_edge _).1
        (SSet.Ulift.isInvertibleEdge_edgeUp.{v} hg'))).comp_left _)
  have h := hRe.comp hZ
  have hR' : (cocontinuousFunctors.{w} (uliftFunctor.{v}.obj spectra.{w}) D).ι ≫
      evalAt D (ULift.up (θ.app _ (L₀.app _ (j.app _ (opObjEquiv c₀))))) =
      R ≫ (cocontinuousFunctors.{w} (uliftFunctor.{v}.obj Z) D).ι ≫
        evalAt D (ULift.up (L₀.app _ (j.app _ (opObjEquiv c₀)))) := by
    refine (congrArg ((cocontinuousFunctors.{w} (uliftFunctor.{v}.obj spectra.{w}) D).ι ≫ ·)
      (pre_comp_evalAt (uliftFunctor.{v}.map θ)
        (ULift.up (L₀.app _ (j.app _ (opObjEquiv c₀))))).symm).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt D _) hR.symm)).trans
      (Category.assoc _ _ _)
  exact hR'.symm ▸ h

/-- **The universal property of spectra.**  For a left adjoint `L` of `Ω^∞` evaluation at the
image of the point identifies the functors from spectra to a presentable stable `D` that preserve
small colimits with `D`. -/
theorem isEquivalence_evalAt_spectra
    {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}}
    (hL : InfinityCat.IsLeftAdjoint L omegaInfinity.{w}) (D : SSet.{w + 1}) [Quasicategory D]
    (hD : InfinityCat.IsPresentable.{w} D) (hst : IsStableCategory D) :
    IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} D).ι ≫
      evalAt D (L.app (op ⦋0⦌) kanComplexNerve.point.{w})) := by
  have : Quasicategory spectra.{w} := quasicategory_spectra
  let up : uliftFunctor.{0}.obj spectra.{w} ≅ spectra.{w} :=
    NatIso.ofComponents (fun n => Equiv.toIso Equiv.ulift) fun _ => rfl
  obtain ⟨R, hR, hRe⟩ :=
    (InfinityCat.isEquivalence_of_isIso up.hom).restrictsToEquivalence_cocontinuousMaps (E := D)
  have h := hRe.comp (isEquivalence_evalAt_uliftSpectra.{0} hL D hD hst)
  have e : (cocontinuousFunctors.{w} spectra.{w} D).ι ≫
      evalAt D (L.app (op ⦋0⦌) kanComplexNerve.point.{w}) =
      R ≫ (cocontinuousFunctors.{w} (uliftFunctor.{0}.obj spectra.{w}) D).ι ≫
        evalAt D (ULift.up (L.app (op ⦋0⦌) kanComplexNerve.point.{w})) := by
    refine (congrArg ((cocontinuousFunctors.{w} spectra.{w} D).ι ≫ ·) (pre_comp_evalAt up.hom
      (ULift.up (L.app (op ⦋0⦌) kanComplexNerve.point.{w}))).symm).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt D _) hR.symm)).trans
      (Category.assoc _ _ _)
  exact e.symm ▸ h

end InfinityFoundations
