import Canon.Lemmas.Algebra.Homology.ExtendQuasiIso
import Canon.Lemmas.ClassicalLanglands.Fourier.DeRhamExact
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedDeRhamSections

/-!
# The de Rham complex of the pullback of an induced D-module

For an invertible or just quasi-coherent `P` with connection along `p` and a global frame of
vector fields which is a frame of the operators near every point, `DR(p^*(D ⊗ M) ⊗ P)` is
resolved, naturally in the quasi-coherent module `M`, by the top forms with values in `p^* M ⊗ P`
placed in degree `0`: this is the de Rham complex of an induced module in the formula for the
Fourier transform.

## Main results

* `ClassicalLanglands.ConnectionAlong.inducedAugmentation`: the natural map.
* `ClassicalLanglands.ConnectionAlong.quasiIso_inducedAugmentation`: it is a quasi-isomorphism.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ S}
  {P : Z.left.Modules}

attribute [local instance] sectionsAlgebra

variable {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

namespace ConnectionAlong

variable (C : ConnectionAlong p q P)

/-- Top forms with values in `p^* M ⊗ P`, over the functions pulled back from the base. -/
def inducedTopForms (p : Z ⟶ X) (q : Z ⟶ S) (P : Z.left.Modules) (n : ℕ) :
    (Scheme.Modules.qcProp X.left).FullSubcategory ⥤
      SheafOfModules.{u} (pulledBackSheaf q.left) :=
  (Scheme.Modules.qcProp X.left).ι ⋙ SheafOfModules.forget _ ⋙ (moduleBimodule p P).sheafTensor ⋙
    relativeForms p n ⋙ SheafOfModules.restrictScalars (pulledBackInclusion q.left)

include hF in
/-- Above the top degree the relative de Rham complex vanishes. -/
theorem isZero_formsModule_of_lt {i : ℕ} (hi : n < i) (N : Z.left.Modules) :
    IsZero (formsModule p N q i) :=
  (IsZero.iff_id_eq_zero _).2 ((congrArg
    (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
      ((IsZero.iff_id_eq_zero _).1 (isZero_relativeForms_of_lt F hF hi N))).trans rfl)

include hF in
/-- The top degree of the de Rham complex is followed by zero. -/
theorem isZero_deRhamFunctor_obj_X_one (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsZero (((C.deRhamFunctor n).obj M).X 1) :=
  (isZero_formsModule_of_lt F hF n.lt_succ_self _).of_iso
    ((C.tensor M).deRhamComplexNat.extendXIso _ (i := n + 1) (by simp))

variable [CharZero k] [Smooth X.hom]

/-- The top forms with values in `p^* M ⊗ P` map to the top degree of the de Rham complex. -/
def inducedTopMap (M : (Scheme.Modules.qcProp X.left).FullSubcategory) :
    (inducedTopForms p q P n).obj M ⟶
      ((C.deRhamFunctor n).obj ((induceAction X).obj M.obj)).X 0 :=
  (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
      ((relativeForms p n).map (inducedTensorUnit p P M.obj)) ≫
    ((C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat.extendXIso _ (by simp)).inv

omit [CharZero k] [Smooth X.hom] in
/-- The map to the top degree is natural. -/
theorem inducedTopMap_naturality {M N : (Scheme.Modules.qcProp X.left).FullSubcategory} (f : M ⟶ N) :
    (inducedTopForms p q P n).map f ≫ C.inducedTopMap N =
      C.inducedTopMap M ≫ ((C.deRhamFunctor n).map ((induceAction X).map f.hom)).f 0 := by
  let R := relativeForms p n ⋙ SheafOfModules.restrictScalars (pulledBackInclusion q.left)
  let hn : (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f n = 0 := by simp
  let e := fun M' : (Scheme.Modules.qcProp X.left).FullSubcategory =>
    (C.tensor ((induceAction X).obj M'.obj)).deRhamComplexNat.extendXIso _ hn
  have h : ((moduleBimodule p P).sheafTensor.map f.hom.val) ≫ inducedTensorUnit p P N.obj =
      inducedTensorUnit p P M.obj ≫ tensorSheafMap p P ((induceAction X).map f.hom) :=
    ((moduleBimodule p P).sheafTensor.map_comp _ _).symm.trans
      ((congrArg (moduleBimodule p P).sheafTensor.map (congrArg SheafOfModules.Hom.val
        ((induceActionAdjunction X).unit.naturality f.hom))).trans
          ((moduleBimodule p P).sheafTensor.map_comp _ _))
  have hm : ((C.deRhamFunctor n).map ((induceAction X).map f.hom)).f 0 =
      (e M).hom ≫ R.map (tensorSheafMap p P ((induceAction X).map f.hom)) ≫ (e N).inv :=
    HomologicalComplex.extendMap_f _ _ hn
  change R.map _ ≫ R.map (inducedTensorUnit p P N.obj) ≫ (e N).inv =
    (R.map (inducedTensorUnit p P M.obj) ≫ (e M).inv) ≫ _
  let a := (moduleBimodule p P).sheafTensor.map f.hom.val
  let uM := inducedTensorUnit p P M.obj
  let uN := inducedTensorUnit p P N.obj
  let t := tensorSheafMap p P ((induceAction X).map f.hom)
  have key : R.map a ≫ R.map uN = R.map uM ≫ R.map t :=
    (R.map_comp a uN).symm.trans ((congrArg R.map h).trans (R.map_comp uM t))
  refine (Category.assoc (R.map a) (R.map uN) (e N).inv).symm.trans ?_
  refine ((congrArg (· ≫ (e N).inv) key).trans (Category.assoc _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg ((R.map uM ≫ (e M).inv) ≫ ·) hm.symm)
  exact ((Category.assoc _ _ _).trans
    (congrArg (R.map uM ≫ ·) (Iso.inv_hom_id_assoc (e M) _))).symm

/-- The top forms with values in `p^* M ⊗ P` map to `DR(p^*(D ⊗ M) ⊗ P)`, naturally in `M`. -/
def inducedAugmentation :
    inducedTopForms p q P n ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⟶
      induceQuasicoherent X ⋙ (isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n where
  app M := HomologicalComplex.mkHomFromSingle (C.inducedTopMap M) fun l hl => by
    obtain rfl : (0 : ℤ) + 1 = l := hl
    exact (C.isZero_deRhamFunctor_obj_X_one F hF _).eq_of_tgt _ _
  naturality M N f := by
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.comp_map,
      HomologicalComplex.single_map_f_self]
    erw [HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomFromSingle_f]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) (C.inducedTopMap_naturality f)

/-- The augmentation in degree zero. -/
theorem inducedAugmentation_app_f (M : (Scheme.Modules.qcProp X.left).FullSubcategory) :
    ((C.inducedAugmentation F hF).app M).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫ C.inducedTopMap M :=
  HomologicalComplex.mkHomFromSingle_f (K := (C.deRhamFunctor n).obj ((induceAction X).obj M.obj))
    (C.inducedTopMap M) fun l hl => by
      obtain rfl : (0 : ℤ) + 1 = l := hl
      exact (C.isZero_deRhamFunctor_obj_X_one F hF _).eq_of_tgt _ _

variable (hloc : ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ IsAffineOpen U ∧
  ∃ Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n,
    (∀ r, Φ.coeff r = mulOn X U r) ∧ ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)
  [P.IsQuasicoherent] (M : (Scheme.Modules.qcProp X.left).FullSubcategory)

omit [CharZero k] [Smooth X.hom] [P.IsQuasicoherent] in
include hloc in
/-- Every point has arbitrarily small affine neighbourhoods over affine opens with a frame. -/
theorem exists_framed_affine {V : Z.left.Opens} {z : Z.left} (hz : z ∈ V) :
    ∃ (W : Z.left.Opens) (U : X.left.Opens) (_ : W ≤ p.left ⁻¹ᵁ U)
      (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n),
      W ≤ V ∧ z ∈ W ∧ IsAffineOpen U ∧ IsAffineOpen W ∧ (∀ r, Φ.coeff r = mulOn X U r) ∧
        ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1 := by
  obtain ⟨U, hzU, hU, Φ, hΦ, hv⟩ := hloc (p.left z)
  obtain ⟨W, hW, hzW, hle⟩ := Opens.isBasis_iff_nbhd.1 Z.left.isBasis_affineOpens
    (U := V ⊓ p.left ⁻¹ᵁ U) (x := z) ⟨hz, hzU⟩
  exact ⟨W, U, hle.trans inf_le_right, Φ, hle.trans inf_le_left, hzW, hU, hW, hΦ, hv⟩

include hF hloc in
/-- Below the top degree the de Rham complex is exact. -/
theorem exactAt_deRhamComplexNat_induced {i : ℕ} (hi : i < n) :
    (C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' _ ((ComplexShape.up ℕ).prev i) i (i + 1) rfl (by simp)]
  refine exact_of_locally_exact _ fun V s hs x hx => ?_
  obtain ⟨W, U, h, Φ, hWV, hxW, hU, hW, hΦ, hv⟩ := exists_framed_affine F hloc (p := p) hx
  refine ⟨W, hWV, hxW, C.exists_formsD_eq F hF h Φ hΦ hv M.obj hU hW hi
    (resHom _ hWV s) ?_⟩
  exact (PresheafOfModules.naturality_apply
    ((C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat.d i (i + 1)).val
      (homOfLE hWV).op s).trans ((congrArg (resHom _ hWV) hs).trans (map_zero _))

include hF hloc in
/-- A form with values in `p^* M ⊗ P` that becomes zero in the cokernel of the differential is
zero. -/
theorem mono_inducedUnit_cokernel :
    Mono ((SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
        ((relativeForms p n).map (inducedTensorUnit p P M.obj)) ≫
      cokernel.π ((C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat.d
        ((ComplexShape.up ℕ).prev n) n)) := by
  let L := (C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat
  let d := L.d ((ComplexShape.up ℕ).prev n) n
  let s := (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
    ((relativeForms p n).map (inducedTensorUnit p P M.obj))
  let G := formsModule p (relativeTensor p M.obj P) q n
  refine Preadditive.mono_of_cancel_zero _ fun {T} ψ hψ => ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun t => ?_))
  obtain ⟨V⟩ := V
  let g : G.val.obj (op V) := ψ.val.app (op V) t
  have e : (cokernel.π d).val.app (op V) (s.val.app (op V) g) = 0 :=
    congr(($hψ).val.app (op V) t)
  have hS : (ShortComplex.mk d (cokernel.π d) (cokernel.condition d)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel d)
  have hloc' : ∀ z : V, ∃ (W : Z.left.Opens) (hW : W ≤ V), z.1 ∈ W ∧ resHom G hW g = 0 := by
    intro z
    obtain ⟨V', hV', hz, y, hy⟩ := exists_local_preimage_of_exact hS V _ e z.1 z.2
    obtain ⟨W, U, h, Φ, hWV, hzW, hU, hW, hΦ, hv⟩ := exists_framed_affine F hloc (p := p) hz
    refine ⟨W, hWV.trans hV', hzW, C.eq_zero_of_inducedUnit_eq_formsD F hF h Φ hΦ hv M.obj hU hW _
      (resHom (L.X _) hWV y) ?_⟩
    have e₁ : s.val.app (op W) (resHom G (hWV.trans hV') g) =
        resHom (L.X n) (hWV.trans hV') (s.val.app (op V) g) :=
      PresheafOfModules.naturality_apply s.val (homOfLE (hWV.trans hV')).op g
    exact e₁.trans ((resHom_resHom (L.X n) hWV hV' _).symm.trans
      ((congrArg (resHom (L.X n) hWV) hy.symm).trans
        (PresheafOfModules.naturality_apply d.val (homOfLE hWV).op y).symm))
  choose W hW hzW hWt using hloc'
  exact TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj G) W V
    (fun z => homOfLE (hW z)) (fun z hz => Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzW _⟩) g 0
    fun z => (hWt z).trans (map_zero _).symm

include hF hloc in
/-- Every top form is locally one with values in `p^* M ⊗ P` up to an exact one. -/
theorem epi_inducedUnit_cokernel :
    Epi ((SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
        ((relativeForms p n).map (inducedTensorUnit p P M.obj)) ≫
      cokernel.π ((C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat.d
        ((ComplexShape.up ℕ).prev n) n)) := by
  let L := (C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat
  let d := L.d ((ComplexShape.up ℕ).prev n) n
  let s := (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
    ((relativeForms p n).map (inducedTensorUnit p P M.obj))
  let Q := cokernel d
  let π : L.X n ⟶ Q := cokernel.π d
  refine ((ShortComplex.mk (s ≫ π) (0 : Q ⟶ Q) comp_zero).exact_iff_epi rfl).1
    (exact_of_locally_exact _ fun V c _ x hx => ?_)
  have hπ : (ShortComplex.mk π (0 : Q ⟶ Q) comp_zero).Exact :=
    ((ShortComplex.mk π (0 : Q ⟶ Q) comp_zero).exact_iff_epi rfl).2
      (show Epi (cokernel.π d) from inferInstance)
  obtain ⟨V', hV', hxV', y, hy⟩ := exists_local_preimage_of_exact hπ V c rfl x hx
  obtain ⟨W, U, h, Φ, hWV, hxW, hU, hW, hΦ, hv⟩ := exists_framed_affine F hloc (p := p) hxV'
  obtain ⟨ζ, θ, hζ⟩ := C.exists_inducedUnit_add_formsD F hF h Φ hΦ hv M.obj hU hW
    (resHom (L.X n) hWV y)
  refine ⟨W, hWV.trans hV', hxW, ζ, ?_⟩
  let ζ' : (formsModule p (relativeTensor p M.obj P) q n).val.obj (op W) := ζ
  have e : π.val.app (op W) (d.val.app (op W) θ) = 0 :=
    congr(($(cokernel.condition d)).val.app (op W) θ)
  have e₁ : resHom Q (hWV.trans hV') c = π.val.app (op W) (resHom (L.X n) hWV y) :=
    ((resHom_resHom Q hWV hV' c).symm.trans (congrArg (resHom Q hWV) hy.symm)).trans
      (PresheafOfModules.naturality_apply π.val (homOfLE hWV).op y).symm
  exact (e₁.trans ((congrArg (π.val.app (op W)) hζ).trans
    ((map_add (π.val.app (op W)).hom (s.val.app (op W) ζ') (d.val.app (op W) θ)).trans
      ((congrArg (_ + ·) e).trans (add_zero _))))).symm

include hF hloc in
/-- In the top degree the forms with values in `p^* M ⊗ P` are the cokernel of the differential. -/
theorem isIso_inducedUnit_cokernel :
    IsIso ((SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
        ((relativeForms p n).map (inducedTensorUnit p P M.obj)) ≫
      cokernel.π ((C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat.d
        ((ComplexShape.up ℕ).prev n) n)) :=
  haveI := C.mono_inducedUnit_cokernel F hF hloc M
  haveI := C.epi_inducedUnit_cokernel F hF hloc M
  isIso_of_mono_of_epi _

include hloc in
/-- The top forms with values in `p^* M ⊗ P` resolve `DR(p^*(D ⊗ M) ⊗ P)`. -/
theorem quasiIso_inducedAugmentation : QuasiIso ((C.inducedAugmentation F hF).app M) := by
  let L := (C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat
  let e := ComplexShape.embeddingUpIntGE (-(n : ℤ))
  refine ⟨fun m => ?_⟩
  by_cases hm : m = 0
  · subst hm
    have hn : e.f n = 0 := by simp [e]
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
    refine ShortComplex.quasiIso_of_isIso_comp_cokernel _ (HomologicalComplex.single_obj_d (c := ComplexShape.up ℤ) ..)
      (HomologicalComplex.single_obj_d (c := ComplexShape.up ℤ) ..)
      ((C.isZero_deRhamFunctor_obj_X_one F hF _).eq_of_tgt _ _)
      (HomologicalComplex.extend.rightHomologyData.isColimitCokernelCofork L e hn
        (i := (ComplexShape.up ℕ).prev n) (i' := -1) rfl (by simp) _
        (cokernelIsCokernel _)) ?_
    have := C.isIso_inducedUnit_cokernel F hF hloc M
    change IsIso (((C.inducedAugmentation F hF).app M).f 0 ≫
      ((L.extendXIso e hn).hom ≫ cokernel.π (L.d ((ComplexShape.up ℕ).prev n) n)))
    rw [C.inducedAugmentation_app_f F hF M]
    dsimp only [inducedTopMap]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact IsIso.comp_isIso' inferInstance this
  · refine (quasiIsoAt_iff_exactAt _ _
      (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0 _ m hm)).2 ?_
    by_cases hi : ∃ i, e.f i = m
    · obtain ⟨i, hi⟩ := hi
      refine (HomologicalComplex.extend_exactAt_iff L e hi).2 ?_
      by_cases hin : i < n
      · exact C.exactAt_deRhamComplexNat_induced F hF hloc M hin
      · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_formsModule_of_lt F hF
          (by simp only [e, ComplexShape.embeddingUpIntGE_f] at hi; omega) _)
    · exact HomologicalComplex.extend_exactAt L e m fun i hi' => hi ⟨i, hi'⟩

end ConnectionAlong

end ClassicalLanglands

end
