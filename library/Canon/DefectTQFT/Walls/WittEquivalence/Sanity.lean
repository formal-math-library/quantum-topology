import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.CraneYetter.VecGTrivialCentre
import Canon.Lemmas.DefectTQFT.Walls.GaussObstruction
import Canon.Lemmas.DefectTQFT.Walls.ReversedThree
import Canon.Lemmas.DefectTQFT.Walls.SemionTwists
import Canon.Lemmas.DefectTQFT.Walls.TransparentWitt
import Canon.Lemmas.DefectTQFT.Walls.ToricLocal
import Canon.Lemmas.DefectTQFT.Walls.TwistOfCenter
import Canon.Lemmas.DefectTQFT.Walls.UnitPhase
import Canon.Lemmas.DefectTQFT.Walls.WittLocalPair
import Canon.Lemmas.DefectTQFT.Walls.WittTrivialisation
import Canon.Lemmas.FurtherTheory.DefectTQFT.ZeroLocalModules
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Colimits
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.TensorCat.RestrictTwist

/-!
# Tests for Witt equivalence of modular fusion categories

* Every modular category trivialises two copies of itself, by itself; so the semion and `ℤ/3` do.
* A spherical fusion category trivialises every non-degenerate fusion subcategory of its Drinfeld
  centre against the centralizer with the reversed braiding and the inverse twist.
* A trivialisation forces `τ⁺(C) τ⁻(D) = τ⁻(C) τ⁺(D)`, so the two ribbon structures of the semion,
  one braided category, are not Witt equivalent.
* The trivialisation is braided: `ℤ/3` with the reversed braiding and the old twist, which is no
  twist for it, is trivialised against `ℤ/3` by nothing.
* A category whose unit object is zero trivialises nothing.
* A modular category and itself arise as local modules over the unit; the two ribbon structures of
  the semion do not arise as local modules in one category.
* Witt equivalent categories arise as local modules in one category.  In the toric code the
  Lagrangian algebras `𝟙 ⊕ e`, `𝟙 ⊕ m` have the vector spaces as local modules, so vector spaces
  and vector spaces, and the toric code and vector spaces, arise as such pairs.
* Conversely categories of local modules in one category are Witt equivalent, so the two relations
  agree and are symmetric; the toric code is Witt equivalent to the vector spaces, on either side,
  and is not ribbon equivalent to them.
* Both members of such a pair are modular, and the relation is symmetric.  The trivially braided
  `ℤ/2` (degenerate ambient category) and the modules over the zero algebra (no haploid algebra)
  are in no pair; nor are the semion and the vector spaces.
-/

noncomputable section

namespace DefectTQFT.WittEquivalenceSanity

open CategoryTheory MonoidalCategory Limits MonObj ComonObj TensorCat SemionTwists
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TensorCat.DrinfeldCenter (ofBraided ofReverseBraided)

universe w v u

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- A modular category trivialises two copies of itself. -/
theorem isRibbonWittTrivialisation_transparent [IsSphericalFusion k C]
    (hC : IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    IsRibbonWittTrivialisation k (pivotalTwist C pivotalIso pivotalIso_naturality)
      (pivotalTwist C pivotalIso pivotalIso_naturality) C :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsSpherical C := IsSphericalFusion.toIsSpherical k
  ⟨inferInstance, inferInstance, inferInstance,
    (ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C), inferInstance,
    DrinfeldCenter.isInherited k C,
    DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist hC,
    DrinfeldCenter.isProdBraided_ofBraided_ofReverseBraided,
    Walls.isProdTwist_transparent hC.1.2⟩

/-- Witt equivalence of modular categories is reflexive. -/
theorem isRibbonWittEquivalent_self [IsSphericalFusion k C]
    (hC : IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    IsRibbonWittEquivalent k (pivotalTwist C pivotalIso pivotalIso_naturality)
      (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  ⟨hC, hC, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isRibbonWittTrivialisation_transparent hC⟩

end General

section Centralizer

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {S : Type u} [Category.{v} S]
  [Preadditive S] [Linear k S] [MonoidalCategory S] [MonoidalPreadditive S] [MonoidalLinear k S]
  [RigidCategory S] [PivotalCategoryB S] [IsSphericalFusion k S]

/-- A spherical fusion category trivialises each non-degenerate fusion subcategory of its Drinfeld
centre, the first factor, and its centralizer with the reversed braiding and the inverse twist. -/
theorem isRibbonWittTrivialisation_centralizer (K : ObjectProperty (DrinfeldCenter S))
    [IsThickMonoidal K] (hK : HasTrivialMugerCenter K.FullSubcategory) :
    letI := reverseBraiding (centralizer K).FullSubcategory
    IsRibbonWittTrivialisation k
      (restrictTwist K (pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality))
      (restrictTwist (centralizer K)
        (pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality)).symm S := by
  have : IsFusion k (DrinfeldCenter S) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : IsFusion k K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k K
  have hKL : ∀ (X : K.FullSubcategory) (Y : (centralizer K).FullSubcategory),
      Centralize X.obj Y.obj := fun X Y => (Y.property X.obj X.property).symm
  refine ⟨inferInstance, inferInstance, inferInstance,
    K.ι.prod (centralizer K).ι ⋙ tensor (DrinfeldCenter S), inferInstance,
    DrinfeldCenter.isInherited k S,
    (isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory K
      ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hK)).1,
    isProdBraided_prod_comp_tensor K.ι (centralizer K).ι hKL, fun X Y => ?_⟩
  refine (isTwist_pivotalTwist (DrinfeldCenter S) X.obj Y.obj).trans ?_
  rw [reassoc_of% hKL X Y]
  rfl

end Centralizer

section Invariant

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- A trivialisation compares the Gauss sums. -/
theorem gaussSum_eq_of_isRibbonWittTrivialisation {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (hC : IsPremodular k θ) (hD : IsPremodular k θ') (S : Type u) [Category.{v} S] [Preadditive S]
    [Linear k S] [MonoidalCategory S] [RigidCategory S] [PivotalCategoryB S]
    (h : IsRibbonWittTrivialisation k θ θ' S) :
    gaussSum k θ 1 * gaussSum k θ' (-1) = gaussSum k θ (-1) * gaussSum k θ' 1 := by
  obtain ⟨hS, P, L, G, _, hI, hG, hb, ht⟩ := h
  exact Walls.gaussSum_mul_eq_of_center hC hD P L hI G hG hb ht

/-- Categories of local modules in one modular category compare their Gauss sums. -/
theorem gaussSum_eq_of_areLocalModulePair {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : AreLocalModulePair k θ θ') :
    gaussSum k θ (-1) ^ 2 * premodularDim k θ' = gaussSum k θ' (-1) ^ 2 * premodularDim k θ := by
  obtain ⟨E, _, _, _, _, _, _, _, _, _, _, _, θE, hE, A, B, _, _, _, _, _, _, θA, θB, hA, hB, hθA,
    hθB, hC, hD⟩ := h
  exact Walls.gaussSum_sq_mul_eq_of_localModules hE A B hA.2 hA.1 hB.2 hB.1 hθA hθB hC hD

omit [IsAlgClosed k] [CharZero k] [RightRigidCategory C] [RightRigidCategory D] in
/-- A trivialisation makes the twist of the first factor a twist, given that of the second is. -/
theorem isTwist_of_isRibbonWittTrivialisation {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (hθ' : IsTwist θ') (hD : (𝟙 (𝟙_ D) : 𝟙_ D ⟶ 𝟙_ D) ≠ 0) (S : Type u) [Category.{v} S]
    [Preadditive S] [Linear k S] [MonoidalCategory S] [RigidCategory S] [PivotalCategoryB S]
    (h : IsRibbonWittTrivialisation k θ θ' S) : IsTwist θ := by
  obtain ⟨-, _, _, G, _, -, hG, hb, ht⟩ := h
  have hθ'' := hθ'.symm_reverseBraiding
  let _ := reverseBraiding D
  exact Walls.isTwist_of_isProdTwist (k := k) G hG hb (isTwist_pivotalTwist _) hθ'' hD ht

end Invariant

/-- A category whose unit object is zero, such as a zero category, trivialises nothing: a spherical
fusion category has a simple unit. -/
theorem not_isRibbonWittTrivialisation_of_isZero {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) {S : Type u} [Category.{v} S]
    [Preadditive S] [Linear k S] [MonoidalCategory S] [RigidCategory S] [PivotalCategoryB S]
    (hS : IsZero (𝟙_ S)) :
    ¬ IsRibbonWittTrivialisation k θ θ' S := fun h => by
  have := h.1
  have := IsFusion.simple_unit k S
  exact id_nonzero (𝟙_ S) (hS.eq_of_src _ _)

/-- Every modular category and itself arise as local modules over the unit. -/
theorem areLocalModulePair_self {k : Type w} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsModular k θ) : AreLocalModulePair k θ θ := by
  have := hC.1.1
  let _ := DomainWallModels.unitFrobenius C
  let _ := UnitLocalModules.rightRigid (C := C)
  have h1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 :=
    have := IsFusion.simple_unit k C
    have := IsLocallyFinite.hasKernels k C
    have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
    finrank_endomorphism_simple_eq_one k (𝟙_ C)
  have hA : IsPhaseAlgebra k θ hC.1.2.1 (𝟙_ C) :=
    ⟨h1, Walls.unit_isDeltaSeparableSymmetric hC.1.2⟩
  have hc := (Walls.isCondensable_and_twist_app_eq_id hC.1.2 (𝟙_ C) hA.2 hA.1).1
  have hR := Walls.isRibbonEquivalent_unit hC.1.2 hc
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    θ, hC, 𝟙_ C, 𝟙_ C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, _, hA, hA, fun _ => rfl, fun _ => rfl, hR, hR⟩

/-- Witt equivalent modular categories arise as local modules in one modular category. -/
theorem areLocalModulePair_of_witt {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θC : 𝟭 C ≅ 𝟭 C}
    {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] {θD : 𝟭 D ≅ 𝟭 D}
    (h : IsRibbonWittEquivalent ℂ θC θD) : AreLocalModulePair ℂ θC θD :=
  TensorCat.areLocalModulePair_of_isRibbonWittEquivalent h

section Toric

open groupCohomology Walls

/-- The Lagrangian example: the toric code has phase algebras `𝟙 ⊕ g`, of dimension `2`, for each
of its two bosons, and their local modules are the vector spaces as a ribbon category. -/
theorem toric_lagrangian (g : Multiplicative (ZMod 2 × ZMod 2))
    (hg : g = Multiplicative.ofAdd (1, 0) ∨ g = Multiplicative.ofAdd (0, 1)) :
    ∃ (A : ToricVec) (_ : FrobeniusObj A) (_ : IsCommMonObj A)
      (_ : RightRigidCategory (LocalMod A)) (θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)),
      IsPhaseAlgebra ℂ (VecG.twist (VecG.toricCocycle ℂ))
          (VecG.isTwist_twist (VecG.toricCocycle ℂ)) A ∧
        FPdim A = 2 ∧
        (∀ N : LocalMod A, (θA.hom.app N).1 = (VecG.twist (VecG.toricCocycle ℂ)).hom.app N.X) ∧
        IsRibbonEquivalent ℂ (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) θA := by
  refine exists_lagrangian_localModules g ?_ ?_ ?_ <;> rcases hg with rfl | rfl <;> decide

/-- The toric code and the vector spaces are local modules in one category, of the unit and of a
Lagrangian algebra. -/
theorem areLocalModulePair_toric_vect :
    AreLocalModulePair ℂ (VecG.twist (VecG.toricCocycle ℂ))
      (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) := by
  have hC : IsModular ℂ (VecG.twist (VecG.toricCocycle ℂ)) :=
    VecG.isModular_twist_toric two_ne_zero
  have : IsFusion ℂ ToricVec := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := ToricVec)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := ToricVec)
  let _ := DomainWallModels.unitFrobenius ToricVec
  let _ := UnitLocalModules.rightRigid (C := ToricVec)
  have h1 : Module.finrank ℂ (𝟙_ ToricVec ⟶ 𝟙_ ToricVec) = 1 :=
    have := IsFusion.simple_unit ℂ ToricVec
    have := IsLocallyFinite.hasKernels ℂ ToricVec
    have := fun X Y : ToricVec => IsLocallyFinite.finite_hom (k := ℂ) X Y
    finrank_endomorphism_simple_eq_one ℂ (𝟙_ ToricVec)
  have hA : IsPhaseAlgebra ℂ (VecG.twist (VecG.toricCocycle ℂ)) hC.1.2.1 (𝟙_ ToricVec) :=
    ⟨h1, Walls.unit_isDeltaSeparableSymmetric hC.1.2⟩
  have hR := Walls.isRibbonEquivalent_unit hC.1.2
    (Walls.isCondensable_and_twist_app_eq_id hC.1.2 (𝟙_ ToricVec) hA.2 hA.1).1
  obtain ⟨B, _, _, _, θB, hB, -, hθB, hRB⟩ := toric_lagrangian _ (Or.inl rfl)
  exact ⟨ToricVec, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, hC, 𝟙_ ToricVec, B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, θB, hA, hB, fun _ => rfl, hθB, hR, hRB⟩

/-- The vector spaces and themselves are local modules of the two Lagrangian algebras of the
toric code. -/
theorem areLocalModulePair_vect_vect :
    AreLocalModulePair ℂ (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))
      (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) := by
  have hC : IsModular ℂ (VecG.twist (VecG.toricCocycle ℂ)) :=
    VecG.isModular_twist_toric two_ne_zero
  have : IsFusion ℂ ToricVec := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := ToricVec)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := ToricVec)
  obtain ⟨A, _, _, _, θA, hA, -, hθA, hRA⟩ := toric_lagrangian _ (Or.inl rfl)
  obtain ⟨B, _, _, _, θB, hB, -, hθB, hRB⟩ := toric_lagrangian _ (Or.inr rfl)
  exact ⟨ToricVec, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, hC, A, B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, θA, θB, hA, hB, hθA, hθB, hRA, hRB⟩

end Toric

/-- The semion trivialises two semions. -/
theorem isRibbonWittTrivialisation_semion :
    IsRibbonWittTrivialisation ℂ theta theta Semion := by
  have : IsSphericalFusion ℂ Semion := { }
  have h := isRibbonWittTrivialisation_transparent (k := ℂ) (C := Semion)
    (by rw [VecG.pivotalTwist_eq_twist]; exact isModular_theta)
  rwa [VecG.pivotalTwist_eq_twist] at h

/-- The semion is Witt equivalent to itself. -/
theorem isRibbonWittEquivalent_semion : IsRibbonWittEquivalent ℂ theta theta :=
  ⟨isModular_theta, isModular_theta, Semion, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, isRibbonWittTrivialisation_semion⟩

/-- The pointed category of `ℤ/3` is Witt equivalent to itself. -/
theorem isRibbonWittEquivalent_three :
    IsRibbonWittEquivalent ℂ
      (pivotalTwist SurfaceDefectModels.three.carrier pivotalIso pivotalIso_naturality)
      (pivotalTwist SurfaceDefectModels.three.carrier pivotalIso pivotalIso_naturality) := by
  let _ : RigidCategory SurfaceDefectModels.three.carrier := inferInstanceAs (RigidCategory
    (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex)))
  have : IsSphericalFusion ℂ SurfaceDefectModels.three.carrier := { }
  exact ⟨SurfaceDefectModels.isModular_three, SurfaceDefectModels.isModular_three,
    SurfaceDefectModels.three.carrier, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isRibbonWittTrivialisation_transparent
      (C := SurfaceDefectModels.three.carrier) SurfaceDefectModels.isModular_three⟩

/-- No spherical fusion category trivialises the two ribbon structures of the semion. -/
theorem not_isRibbonWittTrivialisation_flipped (S : Type 1) [Category.{0} S] [Preadditive S]
    [Linear ℂ S] [MonoidalCategory S] [RigidCategory S] [PivotalCategoryB S] :
    ¬ IsRibbonWittTrivialisation ℂ theta flipped S := fun h =>
  gaussSum_mul_ne (gaussSum_eq_of_isRibbonWittTrivialisation isModular_theta.1
    isModular_flipped.1 S h)

/-- The two ribbon structures of the semion, one braided category, are not Witt equivalent. -/
theorem not_isRibbonWittEquivalent_flipped : ¬ IsRibbonWittEquivalent ℂ theta flipped := by
  rintro ⟨-, -, S, _, _, _, _, _, _, h⟩
  exact not_isRibbonWittTrivialisation_flipped S h

/-- With the braiding of the first factor reversed and its twist kept, nothing trivialises two
copies of `ℤ/3`. -/
theorem not_isRibbonWittTrivialisation_reversedThree (S : Type 1) [Category.{0} S]
    [Preadditive S] [Linear ℂ S] [MonoidalCategory S] [RigidCategory S] [PivotalCategoryB S] :
    ¬ IsRibbonWittTrivialisation ℂ ReversedThree.theta
      (pivotalTwist SurfaceDefectModels.three.carrier pivotalIso pivotalIso_naturality) S := by
  intro h
  have := IsFusion.simple_unit ℂ SurfaceDefectModels.three.carrier
  exact ReversedThree.not_isTwist (isTwist_of_isRibbonWittTrivialisation
    (isTwist_pivotalTwist SurfaceDefectModels.three.carrier) (id_nonzero _) S h)

/-- The semion and itself arise as local modules in one modular category. -/
theorem areLocalModulePair_semion : AreLocalModulePair ℂ theta theta :=
  haveI : IsFusion ℂ Semion := VecG.isFusion
  haveI : HasCoequalizers Semion := VecG.hasCoequalizers _
  haveI := IsMultitensor.preservesColimits_tensorLeft (k := ℂ) (C := Semion)
  haveI := IsMultitensor.preservesColimits_tensorRight (k := ℂ) (C := Semion)
  areLocalModulePair_self isModular_theta

/-- The two ribbon structures of the semion do not arise so. -/
theorem not_areLocalModulePair_flipped : ¬ AreLocalModulePair ℂ theta flipped := fun h =>
  gaussSum_sq_mul_ne (gaussSum_eq_of_areLocalModulePair h)

section Members

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- The two members of a pair of categories of local modules are modular fusion categories. -/
theorem isModular_of_areLocalModulePair {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : AreLocalModulePair k θ θ') : IsModular k θ ∧ IsModular k θ' := by
  obtain ⟨E, _, _, _, _, _, _, _, _, _, _, _, θE, hE, A, B, _, _, _, _, _, _, θA, θB, hA, hB, hθA,
    hθB, hC, hD⟩ := h
  obtain ⟨hc, h0⟩ := Walls.isCondensable_and_twist_app_eq_id hE.1.2 A hA.2 hA.1
  obtain ⟨hc', h0'⟩ := Walls.isCondensable_and_twist_app_eq_id hE.1.2 B hB.2 hB.1
  obtain rfl : θA = LocalMod.twistIso hE.1.2.1 h0 :=
    Iso.ext (NatTrans.ext (funext fun N => LocalMod.hom_ext (hθA N)))
  obtain rfl : θB = LocalMod.twistIso hE.1.2.1 h0' :=
    Iso.ext (NatTrans.ext (funext fun N => LocalMod.hom_ext (hθB N)))
  exact ⟨hC.isModular_iff.2 (Walls.isModular_twistIso hE hc h0),
    hD.isModular_iff.2 (Walls.isModular_twistIso hE hc' h0')⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The order of the two algebras is immaterial. -/
theorem areLocalModulePair_symm {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : AreLocalModulePair k θ θ') : AreLocalModulePair k θ' θ := by
  obtain ⟨E, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, θE, hE, A, B, a, b, a', b', rA, rB, θA,
    θB, hA, hB, hθA, hθB, hC, hD⟩ := h
  exact ⟨E, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, θE, hE, B, A, b, a, b', a', rB, rA, θB,
    θA, hB, hA, hθB, hθA, hD, hC⟩

end Members

open groupCohomology in
/-- The trivially braided category of `ℤ/2`, a degenerate ribbon fusion category, is in no pair
with itself. -/
theorem not_areLocalModulePair_degenerate :
    ¬ AreLocalModulePair ℂ
      (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) := fun h =>
  VecG.not_isModular_twist_one ℂ _ (isModular_of_areLocalModulePair h).1

/-- The modules over the zero algebra, which is commutative Δ-separable symmetric Frobenius but
not haploid, are in no pair with a category, on either side. -/
theorem not_areLocalModulePair_zero {E : Type 1} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [BraidedCategory E]
    [RightRigidCategory E] [HasCoequalizers E]
    [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (θ : 𝟭 E ≅ 𝟭 E) {Z : E}
    (hZ : IsZero Z) :
    letI := FurtherTheory.ZeroLocalModules.frobenius hZ
    letI := FurtherTheory.ZeroLocalModules.isCommMonObj hZ
    letI := FurtherTheory.ZeroLocalModules.rightRigid hZ
    ¬ AreLocalModulePair ℂ θ (Iso.refl (𝟭 (LocalMod Z))) ∧
      ¬ AreLocalModulePair ℂ (Iso.refl (𝟭 (LocalMod Z))) θ :=
  letI := FurtherTheory.ZeroLocalModules.frobenius hZ
  letI := FurtherTheory.ZeroLocalModules.isCommMonObj hZ
  letI := FurtherTheory.ZeroLocalModules.rightRigid hZ
  ⟨fun h => FurtherTheory.ZeroLocalModules.not_isModular hZ ℂ _
      (isModular_of_areLocalModulePair h).2,
    fun h => FurtherTheory.ZeroLocalModules.not_isModular hZ ℂ _
      (isModular_of_areLocalModulePair h).1⟩

open groupCohomology in
/-- The semion and the vector spaces, two modular categories, are in no pair: the semion is not
Witt trivial. -/
theorem not_areLocalModulePair_semion_vect :
    ¬ AreLocalModulePair ℂ theta (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) := by
  intro h
  have e := gaussSum_eq_of_areLocalModulePair h
  rw [gaussSum_theta.2, premodularDim_theta, VecG.premodularDim_twist,
    (VecG.isPremodular_twist _).gaussSum_eq, gaussSumAux,
    VecG.finsum_simpleClass_twist _ fun t d => t ^ ((-1 : ℤˣ) : ℤ) * d ^ 2] at e
  have := congrArg Complex.re e
  simp [sq] at this

section Converse

open Walls groupCohomology

/-- Categories of local modules in one modular category are Witt equivalent. -/
theorem isRibbonWittEquivalent_of_areLocalModulePair {C : Type (u + 1)} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θC : 𝟭 C ≅ 𝟭 C} {D : Type (u + 1)} [Category.{0} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θD : 𝟭 D ≅ 𝟭 D}
    (h : AreLocalModulePair ℂ θC θD) : IsRibbonWittEquivalent ℂ θC θD := by
  refine ⟨(isModular_of_areLocalModulePair h).1, (isModular_of_areLocalModulePair h).2, ?_⟩
  obtain ⟨E, _, _, _, _, _, _, _, _, _, _, _, θE, hE, A, B, _, _, _, _, _, _, θA, θB, hA, hB, hθA,
    hθB, ⟨-, -, F, _, hF, _, hFθ⟩, ⟨-, -, F', _, hF', _, hFθ'⟩⟩ := h
  have := hE.1.1
  have : IsIdempotentComplete E := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite ℂ
  let _ : PivotalCategoryB E := twistPivotal _ hE.1.2.1
  obtain ⟨U, R, hU⟩ := Walls.exists_simple_retract_unit hA.2.comul_mul hB.2.comul_mul ℂ
    (hasTrivialMugerCenter_of_isModular hE) hA.1 hB.1
  obtain ⟨rW, pW, -, hS, P, L, G, _, hI, hG, hb, ht⟩ :=
    Walls.exists_isRibbonWittTrivialisation hE hA hB hθA hθB hA.2.comul_mul hB.2.comul_mul R hU
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, rW, pW, hS, P, L,
    F.prod F' ⋙ G, inferInstance, hI, ?_, ?_, fun X Y => ?_⟩
  · have := hF.1
    have := hF.2.1
    have := hF'.1
    have := hF'.2.1
    exact hG.prod_comp ℂ F F'
  · have hrev : ∀ Y Y', Functor.LaxMonoidal.μ F' Y Y' ≫ F'.map (β_ Y' Y).inv =
        (β_ (F'.obj Y') (F'.obj Y)).inv ≫ Functor.LaxMonoidal.μ F' Y' Y := fun Y Y' => by
      rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← F'.map_comp, Iso.hom_inv_id,
        F'.map_id, Category.comp_id]
    let _ := reverseBraiding D
    let _ := reverseBraiding (LocalMod B)
    let _ : F'.Braided := { braided := hrev }
    exact BraidedDualizability.isProdBraided_prod_comp hb F F'
  · refine (ht (F.obj X) (F'.obj Y)).trans (congrArg G.map (Prod.hom_ext (hFθ X).symm ?_))
    change θB.inv.app (F'.obj Y) = F'.map (θD.inv.app Y)
    rw [← cancel_epi (θB.hom.app (F'.obj Y)), Iso.hom_inv_id_app, ← hFθ' Y, ← F'.map_comp,
      Iso.hom_inv_id_app, F'.map_id]
    rfl

/-- The toric code is Witt equivalent to the vector spaces. -/
theorem isRibbonWittEquivalent_toric_vect :
    IsRibbonWittEquivalent ℂ (VecG.twist (VecG.toricCocycle ℂ))
      (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) :=
  isRibbonWittEquivalent_of_areLocalModulePair areLocalModulePair_toric_vect

/-- The vector spaces are Witt equivalent to the toric code. -/
theorem isRibbonWittEquivalent_vect_toric :
    IsRibbonWittEquivalent ℂ (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))
      (VecG.twist (VecG.toricCocycle ℂ)) :=
  isRibbonWittEquivalent_of_areLocalModulePair
    (areLocalModulePair_symm areLocalModulePair_toric_vect)

/-- Witt equivalence is symmetric. -/
theorem isRibbonWittEquivalent_symm {C : Type (u + 1)} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θC : 𝟭 C ≅ 𝟭 C} {D : Type (u + 1)} [Category.{0} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θD : 𝟭 D ≅ 𝟭 D}
    (h : IsRibbonWittEquivalent ℂ θC θD) : IsRibbonWittEquivalent ℂ θD θC :=
  isRibbonWittEquivalent_of_areLocalModulePair
    (areLocalModulePair_symm (areLocalModulePair_of_witt h))

/-- The toric code, of dimension `4`, is not ribbon equivalent to the vector spaces. -/
theorem not_isRibbonEquivalent_toric_vect :
    ¬ IsRibbonEquivalent ℂ (VecG.twist (VecG.toricCocycle ℂ))
      (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) := fun h => by
  have e := h.premodularDim_eq
  rw [VecG.premodularDim_twist, VecG.premodularDim_twist] at e
  norm_num [Nat.card_eq_fintype_card] at e

end Converse

end DefectTQFT.WittEquivalenceSanity

end
