import Canon.AlgebraicTopology.TQFT.ModularFunctor.BasicDatum
import Canon.Models.ChernSimonsModels
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Schur

section

open CategoryTheory Limits MonoidalCategory Module ExtendedSurface ModularFunctor.LabelSet

universe v u

namespace CategoryTheory.RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section

variable [BalancedCategory C]

/-- The twist acts trivially on invariants of any object. -/
theorem comp_twist_of_unit {x : C} (v : 𝟙_ C ⟶ x) : v ≫ (BalancedCategory.twist x).hom = v := by
  rw [BalancedCategory.twist_naturality, BalancedCategory.twist_unit, Category.id_comp]

/-- Turning both factors round to the front, one after the other, changes nothing: this fails without
the twist in `rotateInvariant`.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
theorem rotateInvariant_rotateInvariant {x y : C} (v : 𝟙_ C ⟶ x ⊗ y) :
    rotateInvariant (rotateInvariant v) = v := by
  have h := comp_twist_of_unit v
  rw [BalancedCategory.twist_tensor, MonoidalCategory.tensorHom_def'] at h
  simpa only [rotateInvariant, Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
    using h

end

variable [RightRigidCategory C] [RibbonCategory C]

/-- On an invariant of `x ⊗ w` the twists of the two factors agree. -/
theorem comp_twist_whiskerRight {x w : C} (v : 𝟙_ C ⟶ x ⊗ w) :
    v ≫ (BalancedCategory.twist x).hom ▷ w = v ≫ x ◁ (BalancedCategory.twist w).hom := by
  obtain ⟨g, rfl⟩ : ∃ g : xᘁ ⟶ w, v = η_ x xᘁ ≫ x ◁ g := by
    obtain ⟨f, rfl⟩ := (tensorLeftHomEquiv (𝟙_ C) x xᘁ w).surjective v
    refine ⟨(ρ_ xᘁ).inv ≫ f, ?_⟩
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalCategory.whiskerLeft_comp]
    monoidal
  rw [Category.assoc, Category.assoc, whisker_exchange, ← MonoidalCategory.whiskerLeft_comp,
    BalancedCategory.twist_naturality, RibbonCategory.twist_rightDual,
    MonoidalCategory.whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc]

/-- The square of the half twist, followed by the twist of the first factor, is the twist of the other
two: the relation between the half twist and the Dehn twists of `P`.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
theorem halfTwist_halfTwist {x y z : C} (v : 𝟙_ C ⟶ x ⊗ y ⊗ z) :
    v ≫ x ◁ (β_ z y).inv ≫ x ◁ (β_ y z).inv ≫ (BalancedCategory.twist x).hom ▷ (y ⊗ z) =
      v ≫ x ◁ ((BalancedCategory.twist y).hom ⊗ₘ (BalancedCategory.twist z).hom) := by
  rw [whisker_exchange, whisker_exchange_assoc, ← Category.assoc, comp_twist_whiskerRight,
    BalancedCategory.twist_tensor]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  congr 2
  rw [BraidedCategory.braiding_inv_naturality_assoc, BraidedCategory.braiding_inv_naturality]
  simp

end CategoryTheory.RibbonCategory

namespace CategoryTheory.RibbonCategory

/-- The twist of an object with scalar endomorphisms is the multiplication by its twist scalar. -/
theorem twist_eq_smul {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C] (x : C)
    [IsAbsolutelySimple ℂ x] : (BalancedCategory.twist x).hom = twistScalar x • 𝟙 x := by
  refine Classical.epsilon_spec (p := fun c : ℂ => (BalancedCategory.twist x).hom = c • 𝟙 x) ?_
  obtain ⟨c, hc⟩ := IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := x)
    (BalancedCategory.twist x).hom
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

/-- `V₁` of `ModuleCat ℂ` (vector spaces) is one-dimensional: it is canonically `ℂ`.
Catalogue: qt-def-basic-datum-v1. -/
theorem finrank_unitSpace_moduleCat : finrank ℂ (unitSpace (ModuleCat.{0} ℂ)) = 1 := by
  rw [(ModuleCat.homLinearEquiv (S := ℂ)).finrank_eq]
  show finrank ℂ (ℂ →ₗ[ℂ] ℂ) = 1
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- `V₁` is one-dimensional whenever the unit object is simple (with finite-dimensional `End 𝟙`).
Catalogue: qt-def-basic-datum-v1. -/
theorem finrank_unitSpace_of_simple [HasKernels C] [Simple (𝟙_ C)]
    [FiniteDimensional ℂ (unitSpace C)] : finrank ℂ (unitSpace C) = 1 :=
  finrank_endomorphism_simple_eq_one ℂ (𝟙_ C)

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Frobenius reciprocity for the basic datum: `V_{a,â} = Hom(𝟙, a ⊗ aᘁ) ≅ End a`, linearly.
Catalogue: qt-def-basic-datum-va. -/
theorem nonempty_dualPairSpace_linearEquiv_end (a : C) [HasRightDual a] :
    Nonempty (dualPairSpace a ≃ₗ[ℂ] (a ⟶ a)) := by
  let e : (𝟙_ C ⊗ a ⟶ a) ≃ₗ[ℂ] dualPairSpace a :=
    { tensorRightHomEquiv (𝟙_ C) a aᘁ a with
      map_add' := fun f g => by
        simp only [tensorRightHomEquiv, id_whiskerLeft, Category.assoc, Equiv.toFun_as_coe,
          Equiv.coe_fn_mk, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
      map_smul' := fun r f => by
        simp only [tensorRightHomEquiv, id_whiskerLeft, Category.assoc, Equiv.toFun_as_coe,
          Equiv.coe_fn_mk, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, RingHom.id_apply] }
  exact ⟨e.symm.trans (Linear.homCongr ℂ (λ_ a) (Iso.refl a))⟩

/-- `V_{a,â}` is one-dimensional for every simple label `a` (canonically `ℂ`).
Catalogue: qt-def-basic-datum-va. -/
theorem finrank_dualPairSpace_of_simple [HasKernels C] (a : C) [HasRightDual a] [Simple a]
    [FiniteDimensional ℂ (a ⟶ a)] : finrank ℂ (dualPairSpace a) = 1 := by
  obtain ⟨e⟩ := nonempty_dualPairSpace_linearEquiv_end a
  rw [e.finrank_eq]
  exact finrank_endomorphism_simple_eq_one ℂ a

end CategoryTheory.RibbonCategory

namespace ModularFunctor.BasicDatumAction

open CategoryTheory.RibbonCategory

variable {L : Type} [ModularFunctor.LabelSet L] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [Preadditive C] [Linear ℂ C] [IsAbsolutelySimple ℂ (𝟙_ C)]
  {P : StandardSurface 3} {A : StandardSurface 2} {D : StandardSurface 1}
  (B : BasicDatumAction L C P A D)

/-- On `V₁ ≅ Hom(𝟙, obj 1)`, the disk space at the trivial label, the central element acts by `C₊`.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
theorem map_central_unitSpace (f : (D.labeled fun _ => one).Hom (D.labeled fun _ => one))
    (hf : f.toExtendedMorphism = D.toExtendedSurface.framingShift) (v : unitSpace C) :
    let e : (𝟙_ C ⟶ tensorFin C 1 (B.obj ∘ fun _ => one)) ≃ₗ[ℂ] unitSpace C :=
      Linear.homCongr ℂ (Iso.refl _) B.unitIso
    e (B.disk.map f (e.symm v)) = framingConstantPlus B.root • v := by
  intro e
  rw [B.disk.map_central f hf, map_smul, LinearEquiv.apply_symm_apply]

/-- On `V_{a,â} ≅ Hom(𝟙, obj a ⊗ obj â)`, the annulus space at `(a, â)`, the central element acts
by `C₊`.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
theorem map_central_dualPairSpace (a : L)
    (f : (A.labeled ![a, dual a]).Hom (A.labeled ![a, dual a]))
    (hf : f.toExtendedMorphism = A.toExtendedSurface.framingShift)
    (v : dualPairSpace (B.obj a)) :
    let e : (𝟙_ C ⟶ tensorFin C 2 (B.obj ∘ ![a, dual a])) ≃ₗ[ℂ] dualPairSpace (B.obj a) :=
      Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso (B.obj a) (B.dualIso a))
    e (B.annulus.map f (e.symm v)) = framingConstantPlus B.root • v := by
  intro e
  rw [B.annulus.map_central f hf, map_smul, LinearEquiv.apply_symm_apply]

include B in
/-- `C₊ ≠ 0` for a category with such actions: the central element acts invertibly on `V₁`.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
theorem framingConstantPlus_ne_zero : framingConstantPlus B.root ≠ 0 := fun h => by
  let f : (D.labeled fun _ => (one : L)).Hom (D.labeled fun _ => one) :=
    ⟨D.toExtendedSurface.framingShift, Homeo.refl _, rfl, fun i => ⟨i, fun _ => rfl, rfl⟩⟩
  have h₁ := (B.map_central_unitSpace f rfl (𝟙 _)).trans
    ((congrArg (· • 𝟙 (𝟙_ C)) h).trans (zero_smul ℂ _))
  rw [LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h₁
  exact id_nonzero (𝟙_ C) h₁

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The half twist of `P`, done twice, acts by `θ_b θ_c / θ_a`.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
theorem twistScalar_smul_map_halfTwist_halfTwist {a b c : L}
    (f : (P.labeled ![a, b, c]).Hom (P.labeled ![a, c, b]))
    (g : (P.labeled ![a, c, b]).Hom (P.labeled ![a, b, c]))
    (hf : f.toExtendedMorphism.framing = 0) (hg : g.toExtendedMorphism.framing = 0)
    (hf' : P.IsHalfTwist f.toExtendedMorphism.mappingClass)
    (hg' : P.IsHalfTwist g.toExtendedMorphism.mappingClass)
    (v : 𝟙_ C ⟶ B.obj a ⊗ B.obj b ⊗ B.obj c) :
    twistScalar (B.obj a) • B.pants.map g (B.pants.map f v) =
      (twistScalar (B.obj b) * twistScalar (B.obj c)) • v := by
  have h := halfTwist_halfTwist v
  have := B.isAbsolutelySimple
  rw [twist_eq_smul (B.obj a), twist_eq_smul (B.obj b), twist_eq_smul (B.obj c)] at h
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.tensorHom_def, Linear.comp_smul,
    Category.comp_id, smul_smul] at h
  rw [B.pants_halfTwist f hf hf', B.pants_halfTwist g hg hg', mul_comm]
  exact (congrArg _ (Category.assoc _ _ _)).trans h

end ModularFunctor.BasicDatumAction

namespace ModularFunctor.BasicDatumAction

open CategoryTheory.RibbonCategory PointedFusion ChernSimonsModels
open scoped PointedFusion.HMat PointedFusion.GMat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The label set with the trivial label alone. -/
instance : ModularFunctor.LabelSet Unit := ⟨id, fun _ => rfl, (), rfl⟩

/-- The twist scalar of the unit object is `1`. -/
theorem twistScalar_unit : twistScalar (𝟙_ C) = 1 := by
  have h := twist_eq_smul (𝟙_ C)
  rw [BalancedCategory.twist_unit] at h
  by_contra hne
  refine id_nonzero (𝟙_ C) ((smul_eq_zero_iff_right (sub_ne_zero.2 hne)).1 ?_)
  rw [sub_smul, one_smul, ← h, sub_self]

/-- The trivial action of the mapping class groupoid of a piece on the invariants of copies of `𝟙`. -/
def trivialAction {n : ℕ} (Q : StandardSurface n) {c : ℂ} (hc : c = 1) :
    InvariantAction Unit C Q (fun _ => 𝟙_ C) c where
  map _ := LinearEquiv.refl ℂ _
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  map_twist j l f _ _ v := by
    rw [twistScalar_unit, one_smul]
    rfl
  map_central _ _ v := by
    rw [hc, one_smul]
    rfl

/-- In `Vec_ℂ` the constant `C₊` is the inverse of the chosen root.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
theorem framingConstantPlus_vec (X : {X : ℂ // X ^ 2 = globalDim VecUnitGraded}) :
    framingConstantPlus X = X.1⁻¹ := by
  have h : ∀ i : SimpleClass VecUnitGraded,
      qdim ℂ i.1.out / X.1 * qtrace (BalancedCategory.twist i.1.out).hom = X.1⁻¹ := fun i => by
    have := i.2
    have ht : (BalancedCategory.twist i.1.out).hom = 𝟙 i.1.out :=
      Subtype.ext <| (GMat.twist_hom_val _).trans <| (HMat.wperm_congr (fun _ => rfl) fun _ => by
        simp [GMat.bc, unitSign]).trans (HMat.id_eq_wperm _).symm
    rw [ht, GMat.qtrace_id, GMat.qdim_simple, mul_one, one_div]
  have : Fintype (SimpleClass VecUnitGraded) := Fintype.ofEquiv Unit GMat.classEquiv
  rw [framingConstantPlus, finsum_congr h, finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_congr GMat.classEquiv.symm]
  simp

/-- The basic data of the modular Hopf algebra `ℂ` have `C₊ = 1` or `C₊ = -1`, whatever the action.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
theorem sq_framingConstantPlus_vec {L : Type} [ModularFunctor.LabelSet L] {P : StandardSurface 3}
    {A : StandardSurface 2} {D : StandardSurface 1} (B : BasicDatumAction L VecUnitGraded P A D) :
    framingConstantPlus B.root ^ 2 = 1 := by
  rw [framingConstantPlus_vec, inv_pow, B.root.2, GMat.globalDim_eq_card]
  simp

omit [Preadditive C] [Linear ℂ C] [IsAbsolutelySimple ℂ (𝟙_ C)] in
/-- Turning a last factor `𝟙` round to the front only moves the unit. -/
theorem rotateInvariant_unit {x : C} (v : 𝟙_ C ⟶ x ⊗ 𝟙_ C) :
    rotateInvariant v = v ≫ (ρ_ x).hom ≫ (λ_ x).inv := by
  rw [rotateInvariant, BalancedCategory.twist_unit, id_whiskerRight, Category.comp_id,
    braiding_tensorUnit_right]

/-- The basic data of the modular Hopf algebra `ℂ`, whose representations are the vector spaces and
whose only label is the trivial one. -/
noncomputable def vec (P : StandardSurface 3) (A : StandardSurface 2) (D : StandardSurface 1) :
    BasicDatumAction Unit VecUnitGraded P A D where
  obj _ := 𝟙_ _
  isAbsolutelySimple _ := inferInstance
  existsUnique_iso X _ := by
    obtain ⟨g, ⟨e⟩⟩ := GMat.exists_iso_simpleObj X
    exact ⟨(), ⟨e⟩, fun _ _ => rfl⟩
  unitIso := Iso.refl _
  dualIso _ := Iso.refl _
  root := ⟨1, by rw [GMat.globalDim_eq_card]; simp⟩
  pants := trivialAction P ((framingConstantPlus_vec _).trans inv_one)
  annulus := trivialAction A ((framingConstantPlus_vec _).trans inv_one)
  disk := trivialAction D ((framingConstantPlus_vec _).trans inv_one)
  pants_rotation f _ _ v := by
    refine Eq.trans ?_ (rotateInvariant_unit _).symm
    show v = _
    monoidal
  pants_halfTwist f _ _ v := by
    show v = _
    rw [braiding_inv_tensorUnit_right]
    monoidal
  annulus_rotation f _ _ v := by
    refine Eq.trans ?_ (rotateInvariant_unit _).symm
    show v = _
    monoidal

end ModularFunctor.BasicDatumAction

end
