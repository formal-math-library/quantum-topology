import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.ClassicalLanglands.DModule.DualitySections
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomFree
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.ChartGenerator

/-!
# The dual of the free module on a chart

Near a chart with `m` coordinates the dual of the free module on the chart has cohomology only in
degree `-m`, and its sections there are the operators, through the generator of `D_X ⊗ ω⁻¹`.
Right multiplication of the generator becomes multiplication on the left, and the operators act
through their transposes on the right.

## Main results

* `ClassicalLanglands.isZero_chartDual_freeOn`
* `ClassicalLanglands.exists_freeChartDual_equiv`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry Opposite
  LanglandsStatement SheafOfModules

namespace CategoryTheory.ShortComplex

/-- A short complex with both maps zero has its middle object as homology, naturally. -/
theorem exists_iso_homology_of_zeros {C : Type*} [Category C] [Abelian C] (S : ShortComplex C)
    (hf : S.f = 0) (hg : S.g = 0) :
    ∃ e : S.X₂ ≅ S.homology, ∀ (φ : S ⟶ S), e.hom ≫ homologyMap φ = φ.τ₂ ≫ e.hom := by
  have := S.isIso_iCycles hg
  have := S.isIso_homologyπ hf
  refine ⟨(asIso S.iCycles).symm ≪≫ asIso S.homologyπ, fun φ => ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [Category.assoc, homologyπ_naturality, IsIso.inv_comp_eq, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ S.homologyπ) ?_
  rw [← cyclesMap_i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end CategoryTheory.ShortComplex

/-- A functor takes a complex without differential to the cohomology of another complex if it
inverts the map there, and endomorphisms which correspond act alike. -/
private theorem HomologicalComplex.exists_iso_map_homology {C D ι : Type*} [Category C]
    [HasZeroMorphisms C] [CategoryWithHomology C] [Category D] (G : C ⥤ D) {c : ComplexShape ι}
    {K L M : HomologicalComplex C c} (hd : ∀ i j, K.d i j = 0) (μ : K ⟶ L) (χ : M ≅ L) (i : ι)
    (hμ : IsIso (G.map (homologyMap μ i))) :
    ∃ e : G.obj (K.X i) ≅ G.obj (M.homology i), ∀ (f : K ⟶ K) (g : L ⟶ L) (h : M ⟶ M),
      μ ≫ g = f ≫ μ → h ≫ χ.hom = χ.hom ≫ g →
        e.hom ≫ G.map (homologyMap h i) = G.map (f.f i) ≫ e.hom := by
  have := K.isIso_iCycles i _ rfl (hd _ _)
  have := K.isIso_homologyπ _ i rfl (hd _ _)
  let θ := (asIso (K.iCycles i)).symm ≪≫ asIso (K.homologyπ i)
  have hθ (f : K ⟶ K) : θ.hom ≫ homologyMap f i = f.f i ≫ θ.hom := by
    simp [θ, ← cyclesMap_i_assoc]
  have hχ : IsIso (homologyMap χ.inv i) := (homologyFunctor C c i).map_isIso χ.inv
  refine ⟨G.mapIso θ ≪≫ asIso (G.map (homologyMap μ i)) ≪≫ G.mapIso (asIso (homologyMap χ.inv i)),
    fun f g h hf hh => ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, ← G.map_comp, Category.assoc]
  refine congrArg G.map ?_
  rw [← homologyMap_comp, (Iso.inv_comp_eq χ).2 ((Iso.eq_comp_inv χ).2 hh |>.trans
    (Category.assoc _ _ _)), ← homologyMap_comp, ← Category.assoc μ, hf, Category.assoc,
    homologyMap_comp, ← Category.assoc, hθ, Category.assoc, homologyMap_comp]

/-- Sections parametrised by a ring, carried along an isomorphism of sheaves of modules. -/
private theorem SheafOfModules.exists_addEquiv_of_iso {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (e : M ≅ N)
    {U : Cᵒᵖ} {A : Type*} [Ring A] {f : A →+ M.val.obj U} (hf : Function.Bijective f)
    {a : A → (M ⟶ M)} {b : A → (N ⟶ N)} (hab : ∀ x, e.hom ≫ b x = a x ≫ e.hom)
    (ha : ∀ x y, f (x * y) = (a x).val.app U (f y)) {r : A → R.obj.obj U} {t : A → A}
    (hr : ∀ x y, f (y * t x) = r x • f y) :
    ∃ ξ : N.val.obj U ≃+ A, (∀ x s, ξ ((b x).val.app U s) = x * ξ s) ∧
      ∀ x s, ξ (r x • s) = ξ s * t x := by
  have he : Function.Bijective (e.hom.val.app U) :=
    ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation _ U).map e.hom)
  let ξ := AddEquiv.ofBijective ((e.hom.val.app U).hom.toAddMonoidHom.comp f) (he.comp hf)
  refine ⟨ξ.symm, fun x s => ξ.symm_apply_eq.2 ?_, fun x s => ξ.symm_apply_eq.2 ?_⟩
  · obtain ⟨y, rfl⟩ := ξ.surjective s
    rw [ξ.symm_apply_apply]
    exact (congrArg (fun g : M ⟶ N => g.val.app U (f y)) (hab x)).trans
      (congrArg (e.hom.val.app U) (ha x y)).symm
  · obtain ⟨y, rfl⟩ := ξ.surjective s
    rw [ξ.symm_apply_apply]
    exact ((e.hom.val.app U).hom.map_smul _ _).symm.trans
      (congrArg (e.hom.val.app U) (hr x y)).symm

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {m : ℕ} {U : X.left.Opens}

/-- Near an open the direct image from it keeps quasi-isomorphisms. -/
theorem isIso_map_homologyMap_openDirectImage {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {V : Opens T}
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (r : K ⟶ L) (hr : QuasiIso r) (i : ℤ) :
    IsIso ((sectionsSupportedInFunctor V).map (HomologicalComplex.homologyMap
      (((openDirectImage V).mapHomologicalComplex (ComplexShape.up ℤ)).map r) i)) := by
  let G := sectionsSupportedInFunctor (R := R) V
  have hh : IsIso (HomologicalComplex.homologyMap r i) :=
    (quasiIsoAt_iff_isIso_homologyMap r i).1 ((quasiIso_iff r).1 hr i)
  have hu : ∀ M : CochainComplex (SheafOfModules.{u} R) ℤ,
      IsIso (G.map (HomologicalComplex.homologyMap (complexToDirectImage V M) i)) := fun M =>
    G.isIso_map_homologyMap (complexToDirectImage V M) (fun n =>
      @Functor.map_isIso _ _ _ _ _ _ (HomologicalComplex.eval _ (ComplexShape.up ℤ) n) _
        (isIso_supported_complexToDirectImage V M)) i
  have h : r ≫ complexToDirectImage V L =
      complexToDirectImage V K ≫ ((openDirectImage V).mapHomologicalComplex _).map r :=
    HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
      (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext
        fun s : (K.X n).val.obj W =>
          restrictSection_app (r.f n) (inf_le_right : V ⊓ W.unop ≤ W.unop) s))
  have e := congrArg (fun f => G.map (HomologicalComplex.homologyMap f i)) h
  replace e := ((G.map_comp _ _).symm.trans ((congrArg G.map
    (HomologicalComplex.homologyMap_comp r (complexToDirectImage V L) i)).symm.trans
      (e.trans ((congrArg G.map (HomologicalComplex.homologyMap_comp
        (complexToDirectImage V K) _ i)).trans (G.map_comp _ _)))))
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ (hu K)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ G _ hh) (hu L)) e.symm

/-- Near an open the homomorphisms out of the free module on it into a resolution of a complex
without differential have that complex as cohomology, with the action of right multiplications of
the generator. -/
private theorem exists_iso_homology_freeComplex {T : TopCat.{u}}
    {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {φ : R ⟶ E} {ψ : S ⟶ E}
    (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
    {P I : CochainComplex (SheafOfModules.{u} E) ℤ} (hd : ∀ p q, P.d p q = 0) (ι : P ⟶ I)
    (hι : QuasiIso ι) (V : Opens T) (i : ℤ) :
    ∃ e : sectionsSupportedIn ((SheafHomComplex.target ψ P V).X i) V ≅ sectionsSupportedIn
        ((SheafHomComplex.complex hcomm I (SheafHomComplex.freeComplex V)).homology i) V,
      ∀ a : R.obj.obj (op V), e.hom ≫ sectionsSupportedInMap (HomologicalComplex.homologyMap
          (SheafHomComplex.complexMap hcomm I
            ((CochainComplex.singleFunctor _ 0).map (generatorMul V a))) i) V =
        sectionsSupportedInMap (SheafHomComplex.actionHom (φ := ψ) (ψ := φ)
          (fun V s r => (hcomm V r s).symm) (P.X i) V a) V ≫ e.hom := by
  let μ : SheafHomComplex.target ψ P V ⟶ SheafHomComplex.target ψ I V :=
    ((openDirectImage V).mapHomologicalComplex _).map
      (((SheafOfModules.restrictScalars ψ).mapHomologicalComplex _).map ι)
  obtain ⟨e, he⟩ := HomologicalComplex.exists_iso_map_homology
    (sectionsSupportedInFunctor (R := S) V) (fun p q =>
      (congrArg ((SheafOfModules.restrictScalars ψ) ⋙ openDirectImage V).map (hd p q)).trans
        (Functor.map_zero _ _ _)) μ (SheafHomComplex.freeOnIso hcomm I V) i
    (isIso_map_homologyMap_openDirectImage _
      (SheafHomComplex.quasiIso_restrictScalars (ψ := ψ) _ ι) i)
  refine ⟨e, fun a => he
    (SheafHomComplex.targetAction (φ := ψ) (fun V s r => (hcomm V r s).symm) P V a)
    (SheafHomComplex.targetAction (φ := ψ) (fun V s r => (hcomm V r s).symm) I V a) _ ?_
    (SheafHomComplex.complexMap_generatorMul_freeOnIso hcomm I V a)⟩
  refine HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun t => ?_))
  exact ((ι.f n |>.val.app (op (V ⊓ W.unop))).hom.map_smul
    (φ.hom.app _ (R.obj.map (homOfLE (inf_le_left : V ⊓ W.unop ≤ V)).op a))
    (show (P.X n).val.obj (op (V ⊓ W.unop)) from t)).symm

variable (X U) in
/-- The complex computing the dual of the free module on an open, near it. -/
abbrev freeTarget (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  SheafHomComplex.target (secondFactor X) I U

/-- The resolution, on the direct images from an open. -/
def freeTargetMap : freeTarget X U (dualityComplex X) ⟶ freeTarget X U (dualityResolution X) :=
  ((openDirectImage U).mapHomologicalComplex _).map
    (((SheafOfModules.restrictScalars (secondFactor X)).mapHomologicalComplex _).map
      (dualityResolutionι X))

theorem isIso_map_homologyMap_freeTargetMap (i : ℤ) :
    IsIso ((sectionsSupportedInFunctor U).map
      (HomologicalComplex.homologyMap (freeTargetMap (X := X) (U := U)) i)) :=
  isIso_map_homologyMap_openDirectImage _
    (SheafHomComplex.quasiIso_restrictScalars (ψ := secondFactor X) _ (dualityResolutionι X)) i

/-- **The cohomology of the dual of the free module on an open**, near it, with the action of right
multiplications of the generator. -/
theorem exists_iso_chartDual_freeOn (U : X.left.Opens) (i : ℤ) :
    ∃ e : sectionsSupportedIn ((freeTarget X U (dualityComplex X)).X i) U ≅
        (chartDual X U i).obj (op (freeOn (differentialOperatorSheaf X) U)),
      ∀ a : (differentialOperatorSheaf X).obj.obj (op U),
        e.hom ≫ (chartDual X U i).map (generatorMul U a).op =
          sectionsSupportedInMap (SheafHomComplex.actionHom (φ := secondFactor X)
            (ψ := firstFactor X) (fun V s r => (firstFactor_mul_secondFactor X V.unop r s).symm)
            ((dualityComplex X).X i) U a) U ≫ e.hom :=
  exists_iso_homology_freeComplex (fun V => firstFactor_mul_secondFactor X V.unop)
    (fun _ _ => rfl) (dualityResolutionι X) inferInstance U i

/-- Away from the degree of the dimension the dual of the free module vanishes near the chart. -/
theorem isZero_chartDual_freeOn (hn : U ≤ dimensionLocus X m) {i : ℤ} (hi : i ≠ -(m : ℤ)) :
    IsZero ((chartDual X U i).obj (op (freeOn (differentialOperatorSheaf X) U))) := by
  obtain ⟨e, -⟩ := exists_iso_chartDual_freeOn U i
  refine IsZero.of_iso ?_ e.symm
  let G := (sectionsSupportedInFunctor (R := differentialOperatorSheaf X) U).mapHomologicalComplex
    (ComplexShape.up ℤ)
  exact (isZero_supported_secondDualityComplex hn hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso
    (@asIso _ _ _ _ (G.map (complexToDirectImage U (secondDualityComplex X)))
      (isIso_supported_complexToDirectImage U _))).symm

section Chart

variable (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin m))
  (hn : U ≤ dimensionLocus X m)

/-- The section of `D_X ⊗ ω⁻¹[dim]` on a chart given by an operator after the generator. -/
def freeTargetSection : differentialOperatorsOn X U →+
    (sectionsSupportedIn ((freeTarget X U (dualityComplex X)).X (-(m : ℤ))) U).val.obj (op U) :=
  AddMonoidHom.mk' (fun b => ⟨(⟨restrictSection (dualityTarget X) (inf_le_left : U ⊓ U ≤ U)
      ((firstFactor X).hom.app (op U) b • dualityGenerator hU c hn),
        fun _ hx hxL => absurd (le_dualityLocus_neg hn hx.1) hxL⟩ :
          ((dualityComplex X).X (-(m : ℤ))).val.obj (op (U ⊓ U))),
      fun _ hx hxU => absurd hx hxU⟩) fun b b' => Subtype.ext (Subtype.ext
    ((congrArg (restrictSection (dualityTarget X) _) ((congrArg (· • dualityGenerator hU c hn)
      (map_add ((firstFactor X).hom.app (op U)).hom b b')).trans (add_smul _ _ _))).trans
        (map_add (restrictSection (dualityTarget X) _) _ _)))

theorem bijective_freeTargetSection : Function.Bijective (freeTargetSection hU c hn) := by
  let T := dualityTarget X
  have hbij := bijective_smul_dualityGenerator hU c hn (V := U) le_rfl
  rw [show restrictSection (dualityTarget X) (le_refl U) (dualityGenerator hU c hn) =
    dualityGenerator hU c hn from restrictSection_self _ _] at hbij
  let r :
      (sectionsSupportedIn ((freeTarget X U (dualityComplex X)).X (-(m : ℤ))) U).val.obj (op U) →
      T.val.obj (op U) := fun s => restrictSection T (le_inf le_rfl le_rfl : U ≤ U ⊓ U)
    (show ((dualityComplex X).X (-(m : ℤ))).val.obj (op (U ⊓ U)) from s.1).1
  have hr : Function.Injective r := fun s s' h => Subtype.ext (Subtype.ext
    (((restrictSection_restrictSection T _ _ _).trans (restrictSection_self T _)).symm.trans
      ((congrArg (restrictSection T (inf_le_left : U ⊓ U ≤ U)) h).trans
        ((restrictSection_restrictSection T _ _ _).trans (restrictSection_self T _)))))
  have key : ∀ b, r (freeTargetSection hU c hn b) =
      (firstFactor X).hom.app (op U) b • dualityGenerator hU c hn := fun b =>
    (restrictSection_restrictSection T _ _ _).trans (restrictSection_self T _)
  refine ⟨fun b b' h => hbij.1 ((key b).symm.trans ((congrArg r h).trans (key b'))), fun s => ?_⟩
  obtain ⟨b, hb⟩ := hbij.2 (r s)
  exact ⟨b, hr ((key b).trans hb)⟩

theorem freeTargetSection_mul (a b : differentialOperatorsOn X U) :
    freeTargetSection hU c hn (a * b) =
      (sectionsSupportedInMap (SheafHomComplex.actionHom (φ := secondFactor X)
        (ψ := firstFactor X) (fun V s r => (firstFactor_mul_secondFactor X V.unop r s).symm)
        ((dualityComplex X).X (-(m : ℤ))) U a) U).val.app (op U)
          (freeTargetSection hU c hn b) := by
  refine Subtype.ext (Subtype.ext ?_)
  refine (congrArg (restrictSection (dualityTarget X) (inf_le_left : U ⊓ U ≤ U))
    ((congrArg (· • dualityGenerator hU c hn)
      (map_mul ((firstFactor X).hom.app (op U)).hom a b)).trans (mul_smul _ _ _))).trans ?_
  exact SheafHomComplex.map_smul_action (ψ := firstFactor X) (dualityTarget X) inf_le_left a _

theorem freeTargetSection_mul_transpose (P b : differentialOperatorsOn X U) :
    freeTargetSection hU c hn (b * ((differentialFrameOn X hU c).transposeEquiv P).unop) =
      (show (differentialOperatorSheaf X).obj.obj (op U) from P) •
        freeTargetSection hU c hn b := by
  refine Subtype.ext (Subtype.ext ?_)
  refine (congrArg (restrictSection (dualityTarget X) (inf_le_left : U ⊓ U ≤ U)) ?_).trans
    (SheafHomComplex.map_smul_action (ψ := secondFactor X) (dualityTarget X) inf_le_left P _)
  refine ((congrArg (· • dualityGenerator hU c hn)
    (map_mul ((firstFactor X).hom.app (op U)).hom b _)).trans (mul_smul _ _ _)).trans ?_
  refine (congrArg ((firstFactor X).hom.app (op U) b • ·)
    (secondFactor_smul_dualityGenerator hU c hn P).symm).trans ?_
  exact SheafHomComplex.smul_comm_sections
    (fun V => firstFactor_mul_secondFactor X V.unop) (dualityTarget X) b P _

include hn in
/-- **The sections of the dual of the free module on a chart are the operators.** -/
theorem exists_freeChartDual_equiv :
    ∃ ξ : ((chartDual X U (-(m : ℤ))).obj (op (freeOn (differentialOperatorSheaf X) U))).val.obj
        (op U) ≃+ differentialOperatorsOn X U,
      (∀ (a : differentialOperatorsOn X U) s,
        ξ (((chartDual X U (-(m : ℤ))).map (generatorMul U a).op).val.app (op U) s) = a * ξ s) ∧
      ∀ (P : differentialOperatorsOn X U) s,
        ξ ((show (differentialOperatorSheaf X).obj.obj (op U) from P) • s) =
          ξ s * ((differentialFrameOn X hU c).transposeEquiv P).unop := by
  obtain ⟨e, he⟩ := exists_iso_chartDual_freeOn (X := X) U (-(m : ℤ))
  exact SheafOfModules.exists_addEquiv_of_iso e (bijective_freeTargetSection hU c hn) he
    (freeTargetSection_mul hU c hn) (freeTargetSection_mul_transpose hU c hn)

end Chart

end ClassicalLanglands

end
