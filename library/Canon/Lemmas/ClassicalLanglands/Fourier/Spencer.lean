import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ComplexResolution
import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame
import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerMap
import Canon.Lemmas.ClassicalLanglands.Koszul.Resolution
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The Spencer resolution of a complex of quasi-coherent D-modules

On a smooth scheme with commuting global vector fields that frame the vector fields of every open,
the iterated cone of the Spencer endomorphisms of the complex induced from a complex `K` of
quasi-coherent D-modules resolves `K`: on sections over a small affine open it is the Spencer
resolution in a frame. So induced complexes generate the derived category as a triangulated
category, without coproducts or retracts.

## Main results

* `ClassicalLanglands.quasiIso_spencerAugQuasicoherent`: the resolution.
* `ClassicalLanglands.triangulatedGenerates_induced`: generation.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u w

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] sectionsAlgebra CochainComplex.hasExponentCoproducts
attribute [local instance] SatakeTheory.RankOne.nonAssocSemiringSectionwiseEnd
  SatakeTheory.RankOne.nonAssocRingSectionwiseEnd

omit [CharZero k] [Smooth X.hom] in
/-- Forgetting the action detects isomorphisms of quasi-coherent D-modules. -/
instance : (forgetQuasicoherent X).ReflectsIsomorphisms :=
  haveI : (forgetQuasicoherent X).Faithful := ⟨fun h => InducedCategory.hom_ext
    (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun m => congr(($h).hom.app U.unop m))))⟩
  inferInstance

/-- The Spencer endomorphism on quasi-coherent D-modules. -/
def spencerQuasicoherent (θ : vectorFields X ⊤) :
    forgetQuasicoherent X ⋙ induceQuasicoherent X ⟶
      forgetQuasicoherent X ⋙ induceQuasicoherent X where
  app M := (isQuasicoherentDModule X).homMk ((spencerEndAction θ).app M.obj)
  naturality _ _ f := InducedCategory.hom_ext ((spencerEndAction θ).naturality f.hom)

variable (X) in
/-- The action map on quasi-coherent D-modules. -/
def actionQuasicoherent : forgetQuasicoherent X ⋙ induceQuasicoherent X ⟶ 𝟭 (DModule X) where
  app M := (isQuasicoherentDModule X).homMk ((induceActionAdjunction X).counit.app M.obj)
  naturality _ _ f := InducedCategory.hom_ext ((induceActionAdjunction X).counit.naturality f.hom)

variable {n : ℕ} (P : Fin n → vectorFields X ⊤) (hcomm : ∀ i j, vectorFieldBracket (P i) (P j) = 0)
  (K : CochainComplex (DModule X) ℤ)

/-- The complex induced from the underlying complex of quasi-coherent modules. -/
abbrev inducedQuasicoherentComplex : CochainComplex (DModule X) ℤ :=
  ((induceQuasicoherent X).mapHomologicalComplex _).obj
    (((forgetQuasicoherent X).mapHomologicalComplex _).obj K)

/-- The Spencer endomorphisms of the induced complex. -/
def spencerComplexMap (i : Fin n) :
    inducedQuasicoherentComplex K ⟶ inducedQuasicoherentComplex K :=
  { f := fun p => (spencerQuasicoherent (P i)).app (K.X p)
    comm' := fun p q _ => ((spencerQuasicoherent (P i)).naturality (K.d p q)).symm }

include hcomm in
/-- The Spencer endomorphisms of the induced complex commute. -/
theorem spencerComplexMap_comm (i j : Fin n) :
    spencerComplexMap P K i ≫ spencerComplexMap P K j =
      spencerComplexMap P K j ≫ spencerComplexMap P K i :=
  HomologicalComplex.hom_ext _ _ fun p =>
    InducedCategory.hom_ext (spencerEndAction_comm (P i) (K.X p).obj (P j) (hcomm i j))

/-- The action map out of the induced complex. -/
def spencerComplexAction : inducedQuasicoherentComplex K ⟶ K :=
  { f := fun p => (actionQuasicoherent X).app (K.X p)
    comm' := fun p q _ => ((actionQuasicoherent X).naturality (K.d p q)).symm }

/-- The action map kills the Spencer endomorphisms. -/
theorem spencerComplexMap_action (i : Fin n) :
    spencerComplexMap P K i ≫ spencerComplexAction K = 0 :=
  HomologicalComplex.hom_ext _ _ fun p =>
    InducedCategory.hom_ext (spencerEndAction_counit (P i) (K.X p).obj)

/-- The Spencer resolution. -/
def spencerAugQuasicoherent :
    CochainComplex.iteratedCone n (inducedQuasicoherentComplex K) (spencerComplexMap P K)
      (spencerComplexMap_comm P hcomm K) ⟶ K :=
  CochainComplex.iteratedConeAug n _ (spencerComplexMap_comm P hcomm K) (spencerComplexAction K)
    (spencerComplexMap_action P K)

section Sections

variable {W : X.left.Opens} (hW : IsAffineOpen W)
  (Φ : DifferentialFrame Γ(X.left, W) (differentialOperatorsOn X W) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X W r)
  (hop : ∀ i, Φ.op i = (restrictVectorField (le_top : W ≤ ⊤) (P i)).1)

variable (W) in
/-- Sections over an open of quasi-coherent D-modules. -/
abbrev dModuleSections : DModule X ⥤ Ab.{u} :=
  forgetQuasicoherent X ⋙ Scheme.Modules.affineSections W

/-- The summand of an exponent in the sections of the induced module. -/
def sectionsInj (a : Fin n → ℕ) :
    dModuleSections W ⟶ forgetQuasicoherent X ⋙ induceQuasicoherent X ⋙ dModuleSections W where
  app M := AddCommGrpCat.ofHom ((inductionSection ((forgetAction X).obj M.obj) W).comp
    (inductionTmul ((forgetAction X).obj M.obj)
      (Φ.opMonomial (Finsupp.equivFunOnFinite.symm a))))
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m =>
    (induceAction_map_tmul ((forgetAction X).map f.hom) _ m).symm

include hW hΦ in
/-- The sections of the induced module are the sum of the summands of the exponents. -/
theorem bijective_sectionsInj (M : DModule X) : Function.Bijective
    (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      (inductionSection ((forgetAction X).obj M.obj) W).comp
        (inductionTmul ((forgetAction X).obj M.obj) (Φ.opMonomial α))) := by
  have : ((forgetAction X).obj M.obj).IsQuasicoherent := M.property
  let N := (forgetAction X).obj M.obj
  have h : (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      (inductionSection N W).comp (inductionTmul N (Φ.opMonomial α))) =
      (inductionSection N W).comp ((inductionOfFrame Φ hΦ N).comp
        (Finsupp.liftAddHom fun α : Fin n →₀ ℕ => (TensorProduct.mk Γ(X.left, W) Φ.RightModule
          Γ(N, W) (Φ.toRight (Φ.opMonomial α))).toAddMonoidHom)) :=
    Finsupp.addHom_ext fun α m => by
      refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
      simp only [AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply_single]
      rfl
  rw [h]
  exact (bijective_inductionSection N hW).comp ((inductionOfFrame_bijective Φ hΦ N).comp
    (Φ.bijective_tmul_opMonomial Γ(N, W)))

/-- The sections of the induced module as the coproduct of the summands. -/
def isColimitSectionsInj (M : DModule X) :
    IsColimit (Cofan.mk
      ((forgetQuasicoherent X ⋙ induceQuasicoherent X ⋙ dModuleSections W).obj M)
      fun a => (sectionsInj Φ a).app M) :=
  let b := AddEquiv.ofBijective _ (bijective_sectionsInj hW Φ hΦ M)
  have hb : ∀ a m, b (Finsupp.single (Finsupp.equivFunOnFinite.symm a) m) =
      (sectionsInj Φ a).app M m := fun a m =>
    Finsupp.liftAddHom_apply_single _ _ _
  Cofan.IsColimit.mk _
    (fun s => AddCommGrpCat.ofHom ((Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      (s.inj (Finsupp.equivFunOnFinite α)).hom).comp b.symm.toAddMonoidHom))
    (fun s a => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m => by
      refine (congrArg _ (b.symm_apply_eq.2 (hb a m).symm)).trans
        ((Finsupp.liftAddHom_apply_single _ _ _).trans ?_)
      rw [Equiv.apply_symm_apply]
      rfl)
    (fun s f hf => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
      obtain ⟨y, rfl⟩ := b.surjective x
      change f.hom (b y) = (Finsupp.liftAddHom fun α =>
        (s.inj (Finsupp.equivFunOnFinite α)).hom) (b.symm (b y))
      rw [b.symm_apply_apply]
      revert y
      refine DFunLike.congr_fun (Finsupp.addHom_ext (f := f.hom.comp b.toAddMonoidHom)
        (g := Finsupp.liftAddHom fun α => (s.inj (Finsupp.equivFunOnFinite α)).hom) fun α m => ?_)
      refine Eq.trans ?_ (Finsupp.liftAddHom_apply_single _ _ _).symm
      rw [← hf (Finsupp.equivFunOnFinite α)]
      refine congrArg (fun t => f.hom t) ?_
      exact (congrArg (fun β => b (Finsupp.single β m))
        (Equiv.symm_apply_apply _ α).symm).trans (hb _ m))

omit P hcomm K hW hΦ hop in
/-- The action map fixes the summand of the exponent zero. -/
theorem sectionsInj_zero_action (M : DModule X) :
    (sectionsInj Φ 0).app M ≫ (dModuleSections W).map ((actionQuasicoherent X).app M) =
      𝟙 ((dModuleSections W).obj M) := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => ?_)
  change ((induceActionAdjunction X).counit.app M.obj).val.app (op W)
    (inductionSection ((forgetAction X).obj M.obj) W (inductionTmul ((forgetAction X).obj M.obj)
      (Φ.opMonomial (Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ))) m)) = m
  rw [show Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 from Finsupp.ext fun _ => rfl,
    Φ.opMonomial_zero]
  exact (induceCounit_app_tmul M.obj 1 m).trans (operatorSMul_one M.obj _)

/-- The complex of sections. -/
abbrev sectionsComplex (W : X.left.Opens) (L : CochainComplex (DModule X) ℤ) :
    CochainComplex Ab.{u} ℤ :=
  ((dModuleSections W).mapHomologicalComplex _).obj L

/-- The summand of an exponent in the sections of the induced complex. -/
def sectionsComplexInj (a : Fin n → ℕ) :
    sectionsComplex W K ⟶ sectionsComplex W (inducedQuasicoherentComplex K) :=
  { f := fun p => (sectionsInj Φ a).app (K.X p)
    comm' := fun p q _ => ((sectionsInj Φ a).naturality (K.d p q)).symm }

/-- The sections of the induced complex as the coproduct of the summands. -/
def isColimitSectionsComplexInj :
    IsColimit (Cofan.mk (sectionsComplex W (inducedQuasicoherentComplex K))
      (sectionsComplexInj K Φ)) :=
  HomologicalComplex.isColimitOfEval _ _ fun p =>
    (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ _ p) _ _).symm
      (isColimitSectionsInj hW Φ hΦ (K.X p))

/-- The action map fixes the constants of the induced complex. -/
theorem sectionsComplexInj_zero_action :
    sectionsComplexInj K Φ 0 ≫
        ((dModuleSections W).mapHomologicalComplex _).map (spencerComplexAction K) =
      𝟙 (sectionsComplex W K) := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  rw [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, HomologicalComplex.id_f]
  exact sectionsInj_zero_action Φ (K.X p)

/-- The twist of the variables on sections. -/
def sectionsTwist (i : Fin n) : sectionsComplex W K ⟶ sectionsComplex W K :=
  { f := fun p => AddCommGrpCat.ofHom (-vectorFieldAct (P i) (K.X p).obj W)
    comm' := fun p q _ => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m => by
      change (K.d p q).hom.val.app (op W) (-vectorFieldAct (P i) (K.X p).obj W m) =
        -vectorFieldAct (P i) (K.X q).obj W ((K.d p q).hom.val.app (op W) m)
      exact (map_neg ((K.d p q).hom.val.app (op W)).hom _).trans
        (congrArg Neg.neg (((K.d p q).hom.val.app (op W)).hom.map_smul _ m)) }

include hW hΦ hop in
/-- On sections over an open with a frame the Spencer resolution is a quasi-isomorphism. -/
theorem quasiIso_sections_spencerAug :
    QuasiIso (((dModuleSections W).mapHomologicalComplex _).map
      (spencerAugQuasicoherent P hcomm K)) := by
  let e : sectionsComplex W (inducedQuasicoherentComplex K) ≅
      polyObj (sectionsComplex W K) n :=
    (isColimitSectionsComplexInj K hW Φ hΦ).coconePointUniqueUpToIso (coproductIsCoproduct _)
  have hinj : ∀ a : Fin n → ℕ, Sigma.ι (fun _ : Fin n → ℕ => sectionsComplex W K) a ≫ e.inv =
      sectionsComplexInj K Φ a := fun a =>
    IsColimit.comp_coconePointUniqueUpToIso_inv (isColimitSectionsComplexInj K hW Φ hΦ)
      (coproductIsCoproduct _) ⟨a⟩
  refine CochainComplex.quasiIso_map_iteratedConeAug_of_twisted (dModuleSections W) _ _ _ _
    (sectionsTwist P K) e (fun i j => ?_) (fun i => ?_) ?_
  · refine HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun m => ?_
    change -vectorFieldAct (P j) (K.X p).obj W (-vectorFieldAct (P i) (K.X p).obj W m) =
      -vectorFieldAct (P i) (K.X p).obj W (-vectorFieldAct (P j) (K.X p).obj W m)
    simp only [map_neg, neg_neg]
    exact vectorFieldAct_comm (P i) (K.X p).obj (P j) (hcomm i j) W m
  · rw [← cancel_epi e.inv, e.inv_hom_id_assoc, ← cancel_mono e.inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [reassoc_of% hinj a]
    simp only [polyTwistVar, Preadditive.add_comp, Preadditive.comp_add,
      ι_polyVar_assoc, ι_polyCoeff_assoc, hinj]
    refine HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun m => ?_
    let N := (forgetAction X).obj (K.X p).obj
    refine (spencerEndAction_tmul (P i) (K.X p).obj _ m).trans ?_
    refine (map_sub (inductionSection N W) _ _).trans ((sub_eq_add_neg _ _).trans
      (congrArg₂ (· + ·) (congrArg (fun Q => inductionSection N W (inductionTmul N Q m)) ?_) ?_))
    · rw [← hop i, ← Φ.opMonomial_single, ← Φ.opMonomial_add]
      congr 1
      refine Finsupp.ext fun l => ?_
      simp [Finsupp.single_eq_pi_single]
    · exact ((congrArg (inductionSection N W) (map_neg (inductionTmul N _) _)).trans
        (map_neg (inductionSection N W) _)).symm
  · rw [reassoc_of% hinj 0]
    exact sectionsComplexInj_zero_action K Φ

end Sections

variable (hP : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
  ∑ i, a i • restrictVectorField (le_top : U ≤ ⊤) (P i))

include hP in
/-- The Spencer resolution is a quasi-isomorphism. -/
theorem quasiIso_spencerAugQuasicoherent : QuasiIso (spencerAugQuasicoherent P hcomm K) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forgetQuasicoherent X)]
  refine Scheme.Modules.quasiIso_of_affineSections
    (fun U : {U : X.left.Opens // IsAffineOpen U ∧
      ∃ m, Nonempty (CoordinateSystem k Γ(X.left, U) (Fin m))} => U.1)
    (top_unique fun x _ => ?_) _ fun W hW hWU => ?_
  · obtain ⟨m, V, -, hxV, hV, hc⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
    exact Opens.mem_iSup.2 ⟨⟨V, hV, m, hc⟩, hxV⟩
  · obtain ⟨⟨U, hU, m, ⟨c⟩⟩, hle⟩ := hWU
    obtain ⟨Φ, hΦ, hop⟩ := exists_frame_of_globalFrame P hP hcomm hU hW hle c
    exact quasiIso_sections_spencerAug P hcomm K hW Φ hΦ hop

include hP hcomm in
/-- Induced complexes generate the derived category of quasi-coherent D-modules as a triangulated
category. -/
theorem triangulatedGenerates_induced [HasDerivedCategory.{w} (DModule X)] :
    ObjectProperty.TriangulatedGenerates
      (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).essImage) := by
  intro Q _ _ h Y
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) Y
  have := quasiIso_spencerAugQuasicoherent P hcomm K hP
  have : IsIso (DerivedCategory.Q.map (spencerAugQuasicoherent P hcomm K)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := DModule X) _).2 this
  exact Q.prop_of_iso (asIso (DerivedCategory.Q.map (spencerAugQuasicoherent P hcomm K)) ≪≫ e)
    (CochainComplex.prop_Q_iteratedCone Q n _ _ (h _ ⟨_, ⟨Iso.refl _⟩⟩))

end ClassicalLanglands

end
