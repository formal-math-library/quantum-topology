/-
The derived pullback is a left derived functor.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorLeftDerived
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackTot

/-!
# The derived pullback is a left derived functor

On an open `U` the pullback of a module along an equivariant morphism `φ` has as sections the
extension of scalars of the sections on `φ.base U`.  The derived pullback is the left derived
functor of this functor, with no boundedness.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.pullSectionsIso`
* `AlgebraicGeometry.GradedRingDiagram.derivedPullback_isLeftDerivedFunctor`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule ComplexShape
  HomologicalComplex₂ TensorProduct DirectSum

noncomputable section

namespace HomologicalComplex₂

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- **A derived totalisation is a left derived functor** of `T`, if the augmentation to `T` is a
quasi-isomorphism at resolved complexes. -/
theorem exists_isLeftDerivedFunctor_of_totalisesToQuasiIso
    {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {T : A ⥤ B} [T.Additive]
    (τ : Φ ⟶ T ⋙ HomologicalComplex.single B (up ℤ) 0)
    {D : DerivedCategory A ⥤ DerivedCategory B} {h} (hD : D = derivedTotalisation Φ h)
    {R : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (r : R ⟶ 𝟭 _) (hr : ∀ K, QuasiIso (r.app K))
    (hτ : ∀ K, TotalisesToQuasiIso τ (R.obj K)) :
    ∃ α : DerivedCategory.Q ⋙ D ⟶ T.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q,
      D.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso A (up ℤ)) := by
  subst hD
  exact ⟨(derivedTotalisationFactors Φ h).hom ≫
      Functor.whiskerRight (totalAugmentation τ) DerivedCategory.Q,
    Functor.isLeftDerivedFunctor_of_isIso_app DerivedCategory.Q _ r
      (fun K => (HomologicalComplex.mem_quasiIso_iff _).2 (hr K)) _ _ fun K => by
        have := (hτ K).isIso_Q_map
        rw [NatTrans.comp_app, Functor.whiskerRight_app]
        infer_instance⟩

end HomologicalComplex₂

namespace AlgebraicGeometry.GradedRingDiagram

open External

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y)

section Sections

variable (M : Y.Modules) (U : P)

/-- Functions times pulled back sections. -/
def extendSections : (ModuleCat.extendScalars (φ.app U).toRingHom).obj
    ((totFunctor (φ.base U)).obj M) ⟶ (totFunctor U).obj (pullModule φ M) :=
  ((ModuleCat.extendRestrictScalarsAdj (φ.app U).toRingHom).homEquiv _ _).symm
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (φ.app U).toRingHom).obj
        ((totFunctor U).obj (pullModule φ M)))
      { toFun := pullTot φ M U
        map_add' := map_add _
        map_smul' := pullTot_smul φ M })

/-- The extension of scalars of the sections on `φ.base U`. -/
abbrev ExtendedTot : Type :=
  letI := (φ.app U).toRingHom.toAlgebra
  X.ring U ⊗[Y.ring (φ.base U)] Tot M (φ.base U)

instance : Module ℂ (ExtendedTot φ M U) := by
  letI := (φ.app U).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Y.ring (φ.base U)) (X.ring U) :=
    IsScalarTower.of_algebraMap_eq fun c => ((φ.app U).commutes c).symm
  exact inferInstanceAs (Module ℂ (X.ring U ⊗[Y.ring (φ.base U)] Tot M (φ.base U)))

/-- A function times a section, bilinearly over the scalars. -/
def extendedMkLin : X.ring U →ₗ[ℂ] Tot M (φ.base U) →ₗ[ℂ] ExtendedTot φ M U :=
  letI := (φ.app U).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Y.ring (φ.base U)) (X.ring U) :=
    IsScalarTower.of_algebraMap_eq fun c => ((φ.app U).commutes c).symm
  LinearMap.mk₂ ℂ (fun r x => r ⊗ₜ[Y.ring (φ.base U)] x) (fun _ _ _ => TensorProduct.add_tmul _ _ _)
    (fun _ _ _ => TensorProduct.smul_tmul' _ _ _) (fun _ _ _ => TensorProduct.tmul_add _ _ _)
    (fun c r x => TensorProduct.tmul_smul c r x)

theorem extendedMkLin_smul (f : Y.ring (φ.base U)) (r : X.ring U) (x : Tot M (φ.base U)) :
    extendedMkLin φ M U r (f • x) = extendedMkLin φ M U (φ.app U f * r) x :=
  letI := (φ.app U).toRingHom.toAlgebra
  (TensorProduct.smul_tmul f r x).symm

open scoped Classical in
/-- A section on an open that contains `φ.base U` times a function, restricted to `φ.base U`. -/
def extendedApp (d : ℤ) (A : Y.Site) :
    M.obj.obj A →ₗ[ℂ] φ.homTo A (⟨U, d⟩ : X.Site) →ₗ[ℂ] ExtendedTot φ M U :=
  if h : A.pos ≤ φ.base U then
    ((extendedMkLin φ M U).flip ∘ₗ totResLin M h ∘ₗ totOf M A.pos A.wt).compl₂
      (φ.homTo A (⟨U, d⟩ : X.Site)).subtype
  else 0

theorem extendedApp_of_le (d : ℤ) {A : Y.Site} (h : A.pos ≤ φ.base U) (x : M.obj.obj A)
    (y : φ.homTo A (⟨U, d⟩ : X.Site)) :
    extendedApp φ M U d A x y = extendedMkLin φ M U y.1 (totRes M h (totOf M A.pos A.wt x)) := by
  rw [extendedApp, dif_pos h]
  rfl

theorem extendedApp_balanced (d : ℤ) {A' A : Y.Site} (f : A' ⟶ A) (x : M.obj.obj A')
    (y : φ.homTo A (⟨U, d⟩ : X.Site)) :
    extendedApp φ M U d A (M.obj.map f x) y = extendedApp φ M U d A' x
      ((φ.bimodule.map f.op).hom.app (⟨U, d⟩ : X.Site) y) := by
  by_cases h : A.pos ≤ φ.base U
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 h)
    exact (map_zero _).trans ((congrArg (extendedApp φ M U d A' x)
      (Subtype.ext (mul_zero _))).trans (map_zero _)).symm
  by_cases hf : A'.pos ≤ A.pos
  swap
  · obtain rfl : f = 0 := Subtype.ext (f.2.2 hf)
    rw [Functor.map_zero, show (0 : M.obj.obj A' ⟶ M.obj.obj A) x = 0 from rfl, map_zero,
      LinearMap.zero_apply]
    refine ((congrArg (extendedApp φ M U d A' x) (Subtype.ext ?_ :
      (φ.bimodule.map (0 : A' ⟶ A).op).hom.app _ y = 0)).trans (map_zero _)).symm
    show φ.pullFun (0 : A' ⟶ A) U * y.1 = 0
    rw [φ.pullFun_of_le _ h, show (0 : A' ⟶ A).1 = 0 from rfl, map_zero, map_zero, zero_mul]
  refine (extendedApp_of_le φ M U d h _ y).trans (Eq.symm ?_)
  refine (extendedApp_of_le φ M U d (hf.trans h) x _).trans ?_
  have e : totOf M A.pos A.wt (M.obj.map f x) = f.1 • totRes M hf (totOf M A'.pos A'.wt x) :=
    (smul_totRes_totOf hf f x).symm
  rw [e, (totRes M h).map_smulₛₗ, totRes_trans]
  refine Eq.trans ?_ (extendedMkLin_smul φ M U _ _ _).symm
  refine congrArg (fun r => extendedMkLin φ M U r _) ?_
  show φ.pullFun f U * y.1 = φ.app U (Y.res h f.1) * y.1
  rw [φ.pullFun_of_le f h]

open scoped Classical in
/-- The sections of the pullback as sums of functions times sections. -/
def extendedBack : Tot (pullModule φ M) U →ₗ[ℂ] ExtendedTot φ M U :=
  DirectSum.toModule ℂ ℤ _ fun d => descValue φ.bimodule (extendedApp φ M U d)
    (extendedApp_balanced φ M U d)

theorem extendedBack_tensorMk (d : ℤ) {A : Y.Site} (h : A.pos ≤ φ.base U) (x : M.obj.obj A)
    (y : φ.homTo A (⟨U, d⟩ : X.Site)) :
    extendedBack φ M U (totOf (pullModule φ M) U d (tensorMk φ.bimodule M A ⟨U, d⟩ (x ⊗ₜ y))) =
      extendedMkLin φ M U y.1 (totRes M h (totOf M A.pos A.wt x)) :=
  (DirectSum.toModule_lof ℂ d _).trans
    ((descValue_tensorMk φ.bimodule _ _ A x y).trans (extendedApp_of_le φ M U d h x y))

theorem extendedBack_smul_pullTot (r : X.ring U) (x : Tot M (φ.base U)) :
    extendedBack φ M U (r • pullTot φ M U x) = extendedMkLin φ M U r x := by
  induction r using piece_induction with
  | hadd a b ha hb => rw [add_smul, map_add, ha, hb, map_add, LinearMap.add_apply]
  | hpiece i a ha =>
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, smul_zero, map_zero, map_zero]
    | add x x' hx hx' => rw [map_add, smul_add, map_add, hx, hx', map_add]
    | of e x =>
      let y : φ.homTo (⟨φ.base U, e⟩ : Y.Site) (⟨U, e + i⟩ : X.Site) :=
        ⟨a, by rw [add_sub_cancel_left]; exact ha, fun hn => absurd le_rfl hn⟩
      have h₁ := smul_pullTot_totRes φ M (A := (⟨φ.base U, e⟩ : Y.Site)) le_rfl y x
      have h₂ := extendedBack_tensorMk φ M U (e + i) (A := (⟨φ.base U, e⟩ : Y.Site)) le_rfl x y
      rw [← h₁, totRes_self] at h₂
      exact h₂

theorem extendSections_extendedBack (z : Tot (pullModule φ M) U) :
    extendSections φ M U (extendedBack φ M U z) = z := by
  classical
  induction z using DirectSum.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
  | add z z' hz hz' =>
    exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) hz hz'))
  | of d w =>
    obtain ⟨s, rfl⟩ := tensorProj_app_surjective φ.bimodule (M := M) (B := (⟨U, d⟩ : X.Site)) w
    let p := totOf (pullModule φ M) U d ∘ₗ
      ((valueAt ℂ (⟨U, d⟩ : X.Site)).map ((tensorProj φ.bimodule).app M)).hom
    have key : ((extendSections φ M U).hom.toAddMonoidHom.comp
        (extendedBack φ M U).toAddMonoidHom).comp p.toAddMonoidHom = p.toAddMonoidHom := by
      refine DirectSum.addHom_ext' fun A => AddMonoidHom.ext fun t => ?_
      induction t using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add t t' ht ht' =>
        exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ht ht').trans (map_add _ _ _).symm)
      | tmul x y =>
        change φ.homTo A (⟨U, d⟩ : X.Site) at y
        show extendSections φ M U (extendedBack φ M U (totOf (pullModule φ M) U d
            (tensorMk φ.bimodule M A ⟨U, d⟩ (x ⊗ₜ y)))) =
          totOf (pullModule φ M) U d (tensorMk φ.bimodule M A ⟨U, d⟩ (x ⊗ₜ y))
        by_cases h : A.pos ≤ φ.base U
        · exact (congrArg _ (extendedBack_tensorMk φ M U d h x y)).trans
            (smul_pullTot_totRes φ M h y x)
        · have hz : totOf (pullModule φ M) U d (tensorMk φ.bimodule M A ⟨U, d⟩ (x ⊗ₜ y)) = 0 := by
            rw [show y = 0 from Subtype.ext (y.2.2 h)]
            exact (congrArg (fun w => totOf (pullModule φ M) U d (tensorMk φ.bimodule M A ⟨U, d⟩ w))
              (TensorProduct.tmul_zero _ x)).trans ((congrArg _ (map_zero _)).trans (map_zero _))
          rw [hz]
          exact (congrArg _ (map_zero _)).trans (map_zero _)
    exact DFunLike.congr_fun key s

theorem extendedBack_extendSections (w : ExtendedTot φ M U) :
    extendedBack φ M U (extendSections φ M U w) = w := by
  let := (φ.app U).toRingHom.toAlgebra
  induction w using TensorProduct.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
  | add w w' hw hw' =>
    exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) hw hw'))
  | tmul r x => exact extendedBack_smul_pullTot φ M U r x

instance : IsIso (extendSections φ M U) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨Function.LeftInverse.injective (g := extendedBack φ M U) (extendedBack_extendSections φ M U),
      Function.RightInverse.surjective (g := extendedBack φ M U)
        (extendSections_extendedBack φ M U)⟩

/-- **The sections of a pullback on an open `U` are the extension of scalars** of those on
`φ.base U`, naturally in the module. -/
def pullSectionsIso : totFunctor (φ.base U) ⋙ ModuleCat.extendScalars (φ.app U).toRingHom ≅
    tensorWith φ.bimodule ⋙ totFunctor U :=
  NatIso.ofComponents (fun M => asIso (extendSections φ M U)) fun {_ _} χ =>
    (ModuleCat.extendRestrictScalarsAdj _).homEquiv_naturality_left_symm _ _ |>.symm.trans
      ((congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun z =>
        (totMapLin_pullTot φ χ z).symm))).trans
          ((ModuleCat.extendRestrictScalarsAdj _).homEquiv_naturality_right_symm _ _))

end Sections

/-- At a resolved complex the totalised bar complex is the pullback of the terms. -/
theorem totalisesToQuasiIso_pullback (K : CochainComplex Y.Modules ℤ) :
    TotalisesToQuasiIso (barToTensor φ.bimodule)
      ((totalisation (coverComplex ℂ Y.Site)).obj K) := by
  have h₁ : (coverComplex ℂ Y.Site ⋙
      (tensorWith φ.bimodule).mapHomologicalComplex (up ℤ)).PreservesMonomorphisms := ⟨fun f _ => by
    refine @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun n => ?_
    have := isSplitMono_coverComplex_map_f f n
    exact inferInstanceAs
      (Mono ((tensorWith φ.bimodule).map (((coverComplex ℂ Y.Site).map f).f n)))⟩
  have := Functor.PreservesMonomorphisms.of_iso (Functor.isoWhiskerLeft (coverComplex ℂ Y.Site)
    (totalisationSingleIso (tensorWith φ.bimodule))).symm
  exact totalisesToQuasiIso_totalisation jointlyReflect_valueAt (barToTensor φ.bimodule)
    (coverComplex ℂ Y.Site) (fun M => totalisesToQuasiIso_of_le jointlyReflect_valueAt _ _ 0
      (isZero_coverComplex_X M) fun p hp => quasiIso_barToTensor_of_exactAt _ fun i hi =>
        exactAt_bar_of_flat φ (fun U =>
          have : Module.Free (Y.ring (φ.base U)) (Tot (((coverComplex ℂ Y.Site).obj M).X p)
            (φ.base U)) := free_tot_coverComplex M p hp (φ.base U)
          Module.Flat.of_free (R := Y.ring (φ.base U))
            (M := Tot (((coverComplex ℂ Y.Site).obj M).X p) (φ.base U))) hi) K

/-- **The derived pullback is the left derived functor of the pullback**, on all complexes, bounded
or not.  The sections of the pullback of a module on an open `U` are the extension of scalars, from
the functions on `φ.base U` to those on `U`, of its sections on `φ.base U`, naturally. -/
theorem derivedPullback_isLeftDerivedFunctor :
    (∃ α : DerivedCategory.Q ⋙ derivedPullback φ ⟶
        (tensorWith φ.bimodule).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q,
      (derivedPullback φ).IsLeftDerivedFunctor α (HomologicalComplex.quasiIso Y.Modules (up ℤ))) ∧
    ∀ U, Nonempty (tensorWith φ.bimodule ⋙ totFunctor U ≅
      totFunctor (φ.base U) ⋙ ModuleCat.extendScalars (φ.app U).toRingHom) :=
  ⟨exists_isLeftDerivedFunctor_of_totalisesToQuasiIso (barToTensor φ.bimodule)
    (D := derivedPullback φ) rfl (totalisationCoverAug ℂ Y.Site) quasiIso_totalisationCoverAug
    (totalisesToQuasiIso_pullback φ), fun U => ⟨(pullSectionsIso φ U).symm⟩⟩

end AlgebraicGeometry.GradedRingDiagram

end
