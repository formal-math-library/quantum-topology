import Canon.AlgebraicTopology.EllipticCohomology.TMF.ModuleAdamsSpectralSequence
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomologicalComplexLimits

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated ZeroObject
open scoped MonObj

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.EllipticCohomology.TMF.ModuleAdamsSpectralSequence

abbrev VZ := ModuleCat.{0} ℤ
abbrev CZ := CochainComplex VZ ℤ

instance (X₁ X₂ : GradedObject ℤ VZ) : GradedObject.HasTensor X₁ X₂ := fun _ => inferInstance

abbrev U : CZ := 𝟙_ CZ

/-- Multiplication by `2` on `ℤ`. -/
abbrev twoU : U ⟶ U := 2 • 𝟙 U

/-- The mod `2` Moore complex `ℤ →2 ℤ` (degrees `-1, 0`). -/
abbrev M : CZ := CochainComplex.mappingCone twoU

open CochainComplex.mappingCone

abbrev e0 : U.X 0 ≅ 𝟙_ VZ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ VZ)

theorem isZero_U_X (i : ℤ) (hi : i ≠ 0) : IsZero (U.X i) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hi

theorem isZero_M_X (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ -1) : IsZero (M.X i) := by
  rw [IsZero.iff_id_eq_zero, ← id_X twoU i (i + 1) rfl]
  rw [(isZero_U_X (i + 1) (by omega)).eq_of_tgt ((fst twoU).1.v i (i + 1) rfl) 0,
    (isZero_U_X i h0).eq_of_tgt ((snd twoU).v i i (add_zero i)) 0]
  simp

theorem fst_inl_M : (fst twoU).1.v (-1) 0 (by omega) ≫ (inl twoU).v 0 (-1) (by omega) = 𝟙 _ := by
  rw [← id_X twoU (-1) 0 (by omega), (isZero_U_X (-1) (by omega)).eq_of_tgt
    ((snd twoU).v (-1) (-1) (add_zero _)) 0]
  simp

theorem snd_inr_M : (snd twoU).v 0 0 (add_zero 0) ≫ (inr twoU).f 0 = 𝟙 _ := by
  rw [← id_X twoU 0 1 (by omega), (isZero_U_X 1 (by omega)).eq_of_tgt
    ((fst twoU).1.v 0 1 rfl) 0]
  simp

theorem d_snd_M : M.d (-1) 0 ≫ (snd twoU).v 0 0 (add_zero 0) =
    2 • (fst twoU).1.v (-1) 0 (by omega) := by
  rw [d_snd_v twoU (-1) 0 (by omega), (isZero_U_X (-1) (by omega)).eq_of_src (U.d (-1) 0) 0]
  simp

theorem inl_d_M : (inl twoU).v 0 (-1) (by omega) ≫ M.d (-1) 0 = 2 • (inr twoU).f 0 := by
  rw [inl_v_d twoU 0 (-1) 1 (by omega) (by omega), (isZero_U_X 1 (by omega)).eq_of_tgt (U.d 0 1) 0]
  simp

theorem isZero_tensor_of_left {A : VZ} (B : VZ) (hA : IsZero A) : IsZero (A ⊗ B) :=
  (tensorRight B).map_isZero hA

theorem isZero_tensor_of_right (A : VZ) {B : VZ} (hB : IsZero B) : IsZero (A ⊗ B) :=
  (tensorLeft A).map_isZero hB

/-- The components of the multiplication `M ⊗ M → M` (`e₁ ⊗ e₀ ↦ e₁`, `e₀ ⊗ m ↦ m`). -/
def qComp (i j n : ℤ) (h : i + j = n) : M.X i ⊗ M.X j ⟶ M.X n :=
  if hi : i = 0 then
    ((snd twoU).v i i (add_zero i) ≫ (U.XIsoOfEq hi).hom ≫ e0.hom) ▷ M.X j ≫ (λ_ _).hom ≫
      (M.XIsoOfEq (show j = n by omega)).hom
  else if hi' : i = -1 then
    ((fst twoU).1.v i 0 (by omega) ≫ e0.hom) ▷ M.X j ≫ (λ_ _).hom ≫
      (snd twoU).v j j (add_zero j) ≫ (inl twoU).v j n (by omega)
  else 0

theorem qComp_zero_left (j n : ℤ) (h : 0 + j = n) : qComp 0 j n h =
    ((snd twoU).v 0 0 (add_zero 0) ≫ e0.hom) ▷ M.X j ≫ (λ_ _).hom ≫
      (M.XIsoOfEq (show j = n by omega)).hom := by
  simp [qComp]

theorem qComp_neg_left (j n : ℤ) (h : -1 + j = n) : qComp (-1) j n h =
    ((fst twoU).1.v (-1) 0 (by omega) ≫ e0.hom) ▷ M.X j ≫ (λ_ _).hom ≫
      (snd twoU).v j j (add_zero j) ≫ (inl twoU).v j n (by omega) := by
  rw [qComp, dif_neg (by omega), dif_pos rfl]

theorem qComp_comm (i i' j j' n n' : ℤ) (hi : i + 1 = i') (hj : j + 1 = j') (hn : n + 1 = n')
    (h : i + j = n) (h₁ : i' + j = n') (h₂ : i + j' = n') :
    qComp i j n h ≫ M.d n n' = (M.d i i' ▷ M.X j) ≫ qComp i' j n' h₁ +
      i.negOnePow • ((M.X i ◁ M.d j j') ≫ qComp i j' n' h₂) := by
  by_cases hn' : n' = 0 ∨ n' = -1
  swap
  · exact (isZero_M_X n' (by omega) (by omega)).eq_of_tgt _ _
  by_cases hi0 : i = 0 ∨ i = -1
  swap
  · exact (isZero_tensor_of_left _ (isZero_M_X i (by omega) (by omega))).eq_of_src _ _
  by_cases hj0 : j = 0 ∨ j = -1
  swap
  · exact (isZero_tensor_of_right _ (isZero_M_X j (by omega) (by omega))).eq_of_src _ _
  rcases hi0 with rfl | rfl <;> rcases hj0 with rfl | rfl
  · omega
  · obtain rfl : i' = 1 := by omega
    obtain rfl : j' = 0 := by omega
    obtain rfl : n = -1 := by omega
    obtain rfl : n' = 0 := by omega
    rw [(isZero_M_X 1 (by omega) (by omega)).eq_of_tgt (M.d 0 1) 0]
    simp only [qComp_zero_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, Int.negOnePow_zero, one_smul, zero_add,
      Category.comp_id, Category.assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality]
  · obtain rfl : i' = 0 := by omega
    obtain rfl : j' = 1 := by omega
    obtain rfl : n = -1 := by omega
    obtain rfl : n' = 0 := by omega
    rw [(isZero_M_X 1 (by omega) (by omega)).eq_of_tgt (M.d 0 1) 0]
    simp only [qComp_zero_left, qComp_neg_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, smul_zero, add_zero,
      Category.comp_id, Category.assoc, inl_d_M]
    rw [← comp_whiskerRight_assoc, reassoc_of% d_snd_M]
    simp only [two_nsmul, Preadditive.comp_add, Preadditive.add_comp,
      MonoidalPreadditive.add_whiskerRight, snd_inr_M, Category.comp_id]
  · obtain rfl : i' = 0 := by omega
    obtain rfl : j' = 0 := by omega
    obtain rfl : n = -2 := by omega
    obtain rfl : n' = -1 := by omega
    rw [qComp_neg_left, (isZero_U_X (-1) (by omega)).eq_of_tgt
      ((snd twoU).v (-1) (-1) (add_zero _)) 0]
    simp only [qComp_zero_left, qComp_neg_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      zero_comp, comp_zero, Category.comp_id]
    rw [← comp_whiskerRight_assoc, reassoc_of% d_snd_M, whisker_exchange_assoc,
      leftUnitor_naturality_assoc, reassoc_of% d_snd_M]
    simp only [two_nsmul, Preadditive.comp_add, Preadditive.add_comp,
      MonoidalPreadditive.add_whiskerRight, fst_inl_M, Category.comp_id]
    rw [show (-1 : ℤ).negOnePow = -1 from rfl, Units.neg_smul, one_smul]
    abel

/-- The multiplication `M ⊗ M → M` of the Koszul dg-algebra `ℤ⟨e₁⟩/(e₁²)`, `d e₁ = 2`. -/
def qC : M ⊗ M ⟶ M where
  f n := HomologicalComplex.mapBifunctorDesc (fun i j h => qComp i j n h)
  comm' n m hnm := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    have hnm' : n + 1 = m := hnm
    change _ = _ ≫ (HomologicalComplex.mapBifunctor.D₁ M M _ _ n m +
      HomologicalComplex.mapBifunctor.D₂ M M _ _ n m) ≫ _
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc,
      HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
        (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) _ _
        (show i + 1 + j = m by have : i + j = n := h; omega),
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _
        (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) _
        (show i + (j + 1) = m by have : i + j = n := h; omega)]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
      HomologicalComplex.ι_mapBifunctorDesc]
    have h' : i + j = n := h
    rw [qComp_comm i (i + 1) j (j + 1) n m rfl rfl hnm' h (by omega) (by omega)]
    simp [Units.smul_def]

theorem ι_qC (i j n : ℤ) (h) :
    HomologicalComplex.ιMapBifunctor M M (curriedTensor VZ) (ComplexShape.up ℤ) i j n h ≫
      qC.f n = qComp i j n h := by
  dsimp only [qC]
  exact HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

theorem leftUnit_qC : inr twoU ▷ M ≫ qC = (λ_ M).hom := by
  rw [← cancel_epi (λ_ M).inv, Iso.inv_hom_id]
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  change (HomologicalComplex.leftUnitor' M).inv n ≫
    (HomologicalComplex.mapBifunctorMap (inr twoU) (𝟙 M) _ _).f n ≫ qC.f n = 𝟙 _
  rw [HomologicalComplex.leftUnitor'_inv, Category.assoc, Category.assoc,
    HomologicalComplex.ι_mapBifunctorMap_assoc, ι_qC, qComp_zero_left]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    whiskerLeft_id, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Category.comp_id]
  erw [Category.id_comp]
  have : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ VZ)).inv ≫
      (inr twoU).f 0) ≫ (snd twoU).v 0 0 (add_zero 0) ≫ e0.hom = 𝟙 _ := by simp
  calc _ = (λ_ (M.X n)).inv ≫ (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ VZ)).inv ≫ (inr twoU).f 0) ≫ (snd twoU).v 0 0 (add_zero 0) ≫ e0.hom) ▷ M.X n ≫
          (λ_ (M.X n)).hom := by simp only [comp_whiskerRight, Category.assoc]
    _ = 𝟙 _ := by rw [this]; simp

theorem rightUnit_qC : M ◁ inr twoU ≫ qC = (ρ_ M).hom := by
  rw [← cancel_epi (ρ_ M).inv, Iso.inv_hom_id]
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  change (HomologicalComplex.rightUnitor' M).inv n ≫
    (HomologicalComplex.mapBifunctorMap (𝟙 M) (inr twoU) _ _).f n ≫ qC.f n = 𝟙 _
  rw [HomologicalComplex.rightUnitor'_inv, Category.assoc, Category.assoc,
    HomologicalComplex.ι_mapBifunctorMap_assoc, ι_qC]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    id_whiskerRight]
  by_cases hn : n = 0 ∨ n = -1
  swap
  · exact (isZero_M_X n (by omega) (by omega)).eq_of_src _ _
  rcases hn with rfl | rfl
  · rw [qComp_zero_left]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    erw [Category.id_comp]
    rw [← whiskerLeft_comp_assoc, whisker_exchange_assoc, leftUnitor_naturality,
      ← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id_assoc]
    simp [snd_inr_M]
  · rw [qComp_neg_left]
    erw [Category.id_comp]
    rw [← whiskerLeft_comp_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
      ← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id_assoc]
    simp [fst_inl_M]

/-- `X ⊗ -` sends a homotopy equivalence to a homotopy equivalence. -/
def whiskerLeftHomotopyEquiv (X : CZ) {Y₁ Y₂ : CZ} (e : HomotopyEquiv Y₁ Y₂) :
    HomotopyEquiv (X ⊗ Y₁) (X ⊗ Y₂) where
  hom := X ◁ e.hom
  inv := X ◁ e.inv
  homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
    (((HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 X) e.homotopyHomInvId
      (curriedTensor VZ) (ComplexShape.up ℤ)) :).trans (Homotopy.ofEq (whiskerLeft_id X Y₁)))
  homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
    (((HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 X) e.homotopyInvHomId
      (curriedTensor VZ) (ComplexShape.up ℤ)) :).trans (Homotopy.ofEq (whiskerLeft_id X Y₂)))

/-- `- ⊗ Y` sends a homotopy equivalence to a homotopy equivalence. -/
def whiskerRightHomotopyEquiv {X₁ X₂ : CZ} (e : HomotopyEquiv X₁ X₂) (Y : CZ) :
    HomotopyEquiv (X₁ ⊗ Y) (X₂ ⊗ Y) where
  hom := e.hom ▷ Y
  inv := e.inv ▷ Y
  homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
    (((HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyHomInvId (𝟙 Y)
      (curriedTensor VZ) (ComplexShape.up ℤ)) :).trans (Homotopy.ofEq (id_whiskerRight X₁ Y)))
  homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
    (((HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyInvHomId (𝟙 Y)
      (curriedTensor VZ) (ComplexShape.up ℤ)) :).trans (Homotopy.ofEq (id_whiskerRight X₂ Y)))

abbrev WZ : MorphismProperty CZ := HomologicalComplex.homotopyEquivalences VZ (ComplexShape.up ℤ)

instance : WZ.IsMonoidal where
  whiskerLeft X _ _ _ := fun ⟨e, he⟩ => ⟨whiskerLeftHomotopyEquiv X e, by
    simp [whiskerLeftHomotopyEquiv, he]⟩
  whiskerRight _ := fun ⟨e, he⟩ Y => ⟨whiskerRightHomotopyEquiv e Y, by
    simp [whiskerRightHomotopyEquiv, he]⟩

instance : (HomotopyCategory.quotient VZ (ComplexShape.up ℤ)).IsLocalization WZ :=
  (ComplexShape.up ℤ).quotient_isLocalization (fun j => ⟨j - 1, by simp⟩) VZ

/-- The homotopy category `K(ℤ)` of cochain complexes of abelian groups. -/
abbrev KZ := HomotopyCategory VZ (ComplexShape.up ℤ)

/-- The quotient functor `Ch(ℤ) ⥤ K(ℤ)`. -/
abbrev QZ : CZ ⥤ KZ := HomotopyCategory.quotient VZ (ComplexShape.up ℤ)

/-- The tensor product on `K(ℤ)`, induced by the tensor product of complexes (unit `ℤ` in degree
`0`); on complexes of free abelian groups, such as all those used here, it is the derived one. -/
instance monoidalKZ : MonoidalCategory KZ :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ)))))

instance : HasColimitsOfSize.{0, 0} CZ := ⟨fun _ _ => inferInstance⟩

/-- The comparison `Q X ⊗ Q Y ≅ Q (X ⊗ Y)`. -/
abbrev μZ (X Y : CZ) : QZ.obj X ⊗ QZ.obj Y ≅ QZ.obj (X ⊗ Y) :=
  Localization.Monoidal.μ QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ))) X Y

/-- `H = HF₂`: the mod `2` Moore complex in `K(ℤ)`. -/
abbrev HZ : KZ := QZ.obj M

/-- The unit `η : 𝕊 = ℤ → H`. -/
abbrev etaZ : 𝟙_ KZ ⟶ HZ := QZ.map (inr twoU)

/-- The multiplication `H ⊗ H → H`. -/
abbrev qK : HZ ⊗ HZ ⟶ HZ := (μZ M M).hom ≫ QZ.map qC

theorem qK_left : (λ_ HZ).inv ≫ etaZ ▷ HZ ≫ qK = 𝟙 HZ := by
  rw [Iso.inv_comp_eq, Category.comp_id]
  have h1 := Localization.Monoidal.leftUnitor_hom_app QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ))) M
  have h2 := Localization.Monoidal.μ_natural_left_assoc QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ)))
    (inr twoU) M (QZ.map qC)
  refine (h2.trans ?_).trans h1.symm
  erw [← QZ.map_comp, leftUnit_qC]
  erw [id_whiskerRight, Category.id_comp]
  rfl

theorem qK_right : HZ ◁ etaZ ≫ qK = (ρ_ HZ).hom := by
  have h1 := Localization.Monoidal.rightUnitor_hom_app QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ))) M
  have h2 := Localization.Monoidal.μ_natural_right_assoc QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ)))
    M (inr twoU) (QZ.map qC)
  refine (h2.trans ?_).trans h1.symm
  erw [← QZ.map_comp, rightUnit_qC]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

theorem U0_end (f : U.X 0 ⟶ U.X 0) : ∃ n : ℤ, f = n • 𝟙 _ := by
  let g : 𝟙_ VZ ⟶ 𝟙_ VZ := e0.inv ≫ f ≫ e0.hom
  refine ⟨(g.hom (1 : ℤ) : ℤ), ?_⟩
  have hg : g = (g.hom (1 : ℤ) : ℤ) • 𝟙 _ := by
    ext
    simp
  calc f = e0.hom ≫ g ≫ e0.inv := by simp [g]
    _ = _ := by rw [hg]; simp; rfl

theorem U0_smul_eq_zero (m : ℤ) (h : m • 𝟙 (U.X 0) = 0) : m = 0 := by
  have h' : m • 𝟙 (𝟙_ VZ) = 0 := by
    have := congrArg (fun f => e0.inv ≫ f ≫ e0.hom) h
    simpa using this
  have := congrArg (fun f : 𝟙_ VZ ⟶ 𝟙_ VZ => (f.hom (1 : ℤ) : ℤ)) h'
  simpa using this

theorem U0_two_cancel (f : U.X 0 ⟶ U.X 0) (h : 2 • f = 0) : f = 0 := by
  obtain ⟨n, rfl⟩ := U0_end f
  have : (2 * n) • 𝟙 (U.X 0) = 0 := by rw [mul_smul, two_zsmul, ← two_nsmul]; exact h
  rw [show n = 0 by have := U0_smul_eq_zero _ this; omega, zero_smul]

/-- The maps of the `2`-adic tower: `2` in filtration `≥ 0`, `1` below. -/
def ψ : ℤ → (U ⟶ U)
  | .ofNat _ => twoU
  | .negSucc _ => 𝟙 U

/-- The `2`-adic tower `⋯ →2 ℤ →2 ℤ` (`Y_s = ℤ`, `K_s = ℤ/2` for `s ≥ 0`) in `K(ℤ)`. -/
def twoAdicTower : TriangleTower KZ where
  Y _ := 𝟙_ KZ
  K s := QZ.obj (CochainComplex.mappingCone (ψ s))
  a s₀ _ _ := QZ.map (ψ s₀)
  b s := QZ.map (inr (ψ s))
  c s₀ _ _ := (CochainComplex.mappingCone.triangleh (ψ s₀)).mor₃
  distinguished s₀ _ _ := HomotopyCategory.mappingCone_triangleh_distinguished (ψ s₀)

theorem homotopy_H_Z (k : ℤ) (hk : k ≠ 0) (f : 𝟙_ KZ ⟶ HZ⟦k⟧) : f = 0 := by
  obtain ⟨g, hg⟩ := QZ.map_surjective (f ≫ ((QZ.commShiftIso k).app M).inv)
  have hg0 : g = 0 := by
    ext i : 1
    by_cases hi : i = 0
    swap
    · exact (isZero_U_X i hi).eq_of_src _ _
    subst hi
    by_cases hk' : k = -1
    swap
    · exact (isZero_M_X (0 + k) (by omega) (by omega)).eq_of_tgt _ _
    subst hk'
    let x : U.X 0 ⟶ M.X (-1) := g.f 0
    have hc := g.comm 0 1
    rw [(isZero_U_X 1 (by omega)).eq_of_tgt (U.d 0 1) 0, zero_comp,
      CochainComplex.shiftFunctor_obj_d'] at hc
    have hc' : x ≫ M.d (-1) 0 = 0 := by
      have := hc
      simp at this
      change x ≫ (-M.d (-1) 0) = 0 at this
      rwa [Preadditive.comp_neg, neg_eq_zero] at this
    have hx : x ≫ (fst twoU).1.v (-1) 0 (by omega) = 0 := by
      apply U0_two_cancel
      rw [← Preadditive.comp_nsmul, ← d_snd_M, reassoc_of% hc', zero_comp]
    change x = 0
    rw [← Category.comp_id x, ← fst_inl_M, reassoc_of% hx, zero_comp]
  have : f = QZ.map g ≫ ((QZ.commShiftIso k).app M).hom := by
    rw [hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [this, hg0, CategoryTheory.Functor.map_zero, zero_comp]

theorem etaZ_two : (2 • etaZ : 𝟙_ KZ ⟶ HZ) = 0 := by
  have := comp_distTriang_mor_zero₁₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished twoU)
  change QZ.map twoU ≫ QZ.map (inr twoU) = 0 at this
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp,
    Category.id_comp] at this
  exact this

theorem etaZ_ne_zero : etaZ ≠ 0 := by
  intro h
  have hom := HomotopyCategory.homotopyOfEq _ _ (h.trans (QZ.map_zero _ _).symm)
  have h0 := hom.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
    (isZero_U_X 1 (by omega)).eq_of_tgt (U.d 0 1) 0] at h0
  simp only [zero_comp, zero_add, HomologicalComplex.zero_f, add_zero] at h0
  have h1 := congrArg (· ≫ (snd twoU).v 0 0 (add_zero 0)) h0
  simp only [inr_f_snd_v, Category.assoc, d_snd_M, Preadditive.comp_nsmul] at h1
  obtain ⟨n, hn⟩ := U0_end (hom.hom 0 (-1) ≫ (fst twoU).1.v (-1) 0 (by omega))
  rw [hn, ← natCast_zsmul, smul_smul] at h1
  have := U0_smul_eq_zero (1 - (2 : ℕ) * n) (by rw [sub_smul, one_smul, ← h1, sub_self])
  omega

/-- The `2`-adic mod `2` Adams resolution of `𝕊 = ℤ` over `H = HF₂ = ℤ/2` (the Moore complex) in
`K(ℤ)`: `Y_s = ℤ` with `a = 2`, `K_s = ℤ/2` (`s ≥ 0`); its spectral sequence is the `h₀`-tower
`E₁^{s,s} = ℤ/2` converging to `ℤ₂^`. -/
def twoAdicRes : AdamsResolution 2 HZ (𝟙_ KZ) where
  toTriangleTower := twoAdicTower
  unitH := etaZ
  homotopy_H := homotopy_H_Z
  pi_zero_H f := by
    obtain ⟨g, rfl⟩ := QZ.map_surjective f
    obtain ⟨n, hn⟩ := U0_end (g.f 0 ≫ (snd twoU).v 0 0 (add_zero 0))
    have hg : g = n • inr twoU := by
      ext i : 1
      by_cases hi : i = 0
      swap
      · exact (isZero_U_X i hi).eq_of_src _ _
      subst hi
      rw [← Category.comp_id (g.f 0), ← snd_inr_M, ← Category.assoc, hn]
      simp
    refine ⟨(n % 2).toNat, ?_⟩
    rw [hg, Functor.map_zsmul]
    have hq : n = n % 2 + 2 * (n / 2) := by omega
    conv_lhs => rw [hq]
    rw [add_smul, mul_comm, mul_smul, two_zsmul, ← two_nsmul, etaZ_two, smul_zero, add_zero,
      ← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  p_smul_unitH := etaZ_two
  unitH_ne_zero := etaZ_ne_zero
  base := Iso.refl _
  isIso_of_neg s₀ s₁ h hs := by
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt hs)
    rcases m with _ | m
    · omega
    · change IsIso (QZ.map (𝟙 U))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
  injective s hs := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    exact ⟨qK, qK_left⟩
  monic s hs n f hf := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    have hr : HZ ◁ etaZ ≫ qK ≫ (ρ_ HZ).inv = 𝟙 _ :=
      (Category.assoc (HZ ◁ etaZ) qK (ρ_ HZ).inv).symm.trans (by rw [qK_right, Iso.hom_inv_id])
    have e : (shiftFunctor KZ n).map (HZ ◁ etaZ ≫ qK ≫ (ρ_ HZ).inv) = 𝟙 _ := by
      rw [hr, CategoryTheory.Functor.map_id]
    rw [← Category.comp_id f]
    erw [← e]
    have h2 : f ≫ (shiftFunctor KZ n).map (HZ ◁ etaZ) = 0 := hf
    rw [Functor.map_comp]
    erw [reassoc_of% h2]
    exact zero_comp

/-- The Koszul-signed braiding `K ⊗ L → L ⊗ K`, `x ⊗ y ↦ (-1)^{|x||y|} y ⊗ x`. -/
def brC (K L : CZ) : K ⊗ L ⟶ L ⊗ K where
  f n := HomologicalComplex.mapBifunctorDesc (fun i j h => (i * j).negOnePow •
    ((β_ (K.X i) (L.X j)).hom ≫ HomologicalComplex.ιMapBifunctor L K (curriedTensor VZ)
      (ComplexShape.up ℤ) j i n (by have : i + j = n := h; change j + i = n; omega)))
  comm' n m hnm := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    have h' : i + j = n := h
    have hnm' : n + 1 = m := hnm
    change _ ≫ _ ≫ (HomologicalComplex.mapBifunctor.D₁ L K (curriedTensor VZ) _ n m +
      HomologicalComplex.mapBifunctor.D₂ L K (curriedTensor VZ) _ n m) =
      _ ≫ (HomologicalComplex.mapBifunctor.D₁ K L (curriedTensor VZ) _ n m +
      HomologicalComplex.mapBifunctor.D₂ K L (curriedTensor VZ) _ n m) ≫ _
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.units_smul_comp,
      Category.assoc, HomologicalComplex.mapBifunctor.ι_D₁,
      HomologicalComplex.mapBifunctor.ι_D₂, HomologicalComplex.mapBifunctor.ι_D₁_assoc,
      HomologicalComplex.mapBifunctor.ι_D₂_assoc]
    rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
        (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) _ _
        (show i + 1 + j = m by omega),
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _
        (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) _
        (show i + (j + 1) = m by omega),
      HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
        (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) _ _
        (show j + 1 + i = m by omega),
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _
        (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) _
        (show j + (i + 1) = m by omega)]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, smul_smul,
      HomologicalComplex.ι_mapBifunctorDesc,
      curriedTensor_map_app, curriedTensor_obj_map, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    rw [add_comm]
    congr 1 <;> congr 1
    · change (i * j).negOnePow * j.negOnePow = 1 * ((i + 1) * j).negOnePow
      rw [one_mul, ← Int.negOnePow_add]
      congr 1
      ring
    · change (i * j).negOnePow * 1 = i.negOnePow * (i * (j + 1)).negOnePow
      rw [mul_one, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨-i, by ring⟩

/-- The summand inclusion `K^i ⊗ L^j → (K ⊗ L)^n`. -/
abbrev ι2 (K L : CZ) (i j n : ℤ) (h : i + j = n) : K.X i ⊗ L.X j ⟶ (K ⊗ L).X n :=
  HomologicalComplex.ιMapBifunctor K L (curriedTensor VZ) (ComplexShape.up ℤ) i j n h

/-- The summand inclusion `(K^i ⊗ L^j) ⊗ N^k → ((K ⊗ L) ⊗ N)^n`. -/
abbrev ι12 (K L N : CZ) (i j k n : ℤ) (h : i + j + k = n) :
    (K.X i ⊗ L.X j) ⊗ N.X k ⟶ ((K ⊗ L) ⊗ N).X n :=
  HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor VZ) (curriedTensor VZ) K L N
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) i j k n h

/-- The summand inclusion `K^i ⊗ (L^j ⊗ N^k) → (K ⊗ (L ⊗ N))^n`. -/
abbrev ι23 (K L N : CZ) (i j k n : ℤ) (h : i + j + k = n) :
    K.X i ⊗ (L.X j ⊗ N.X k) ⟶ (K ⊗ (L ⊗ N)).X n :=
  HomologicalComplex.mapBifunctor₂₃.ι (curriedTensor VZ) (curriedTensor VZ) K L N
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) i j k n h

@[reassoc]
theorem ι_brC (K L : CZ) (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (brC K L).f n =
      (i * j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫ ι2 L K j i n (by omega)) := by
  dsimp only [brC, ι2]
  exact HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

@[reassoc]
theorem ι_whiskerRight {K K' : CZ} (f : K ⟶ K') (L : CZ) (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (f ▷ L).f n = (f.f i ▷ L.X j) ≫ ι2 K' L i j n h := by
  change ι2 K L i j n h ≫ (HomologicalComplex.mapBifunctorMap f (𝟙 L) _ _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

@[reassoc]
theorem ι_whiskerLeft (K : CZ) {L L' : CZ} (g : L ⟶ L') (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (K ◁ g).f n = (K.X i ◁ g.f j) ≫ ι2 K L' i j n h := by
  change ι2 K L i j n h ≫ (HomologicalComplex.mapBifunctorMap (𝟙 K) g _ _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

@[reassoc]
theorem ι12_eq (K L N : CZ) (i j k m n : ℤ) (hm : i + j = m) (h : m + k = n) :
    ι12 K L N i j k n (by omega) = (ι2 K L i j m hm ▷ N.X k) ≫ ι2 (K ⊗ L) N m k n h := by
  subst hm
  exact HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ _ _ _ _ _ rfl h

@[reassoc]
theorem ι23_eq (K L N : CZ) (i j k m n : ℤ) (hm : j + k = m) (h : i + m = n) :
    ι23 K L N i j k n (by omega) = (K.X i ◁ ι2 L N j k m hm) ≫ ι2 K (L ⊗ N) i m n h := by
  subst hm
  exact HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ _ _ _ _ _ rfl h

@[reassoc]
theorem ι12_assoc (K L N : CZ) (i j k n : ℤ) (h : i + j + k = n) :
    ι12 K L N i j k n h ≫ (α_ K L N).hom.f n = (α_ _ _ _).hom ≫ ι23 K L N i j k n h :=
  HomologicalComplex.ι_mapBifunctorAssociatorX_hom _ _ _ _ _ _ _ _ _ _ _ _

@[reassoc]
theorem ι23_assoc_inv (K L N : CZ) (i j k n : ℤ) (h : i + j + k = n) :
    ι23 K L N i j k n h ≫ (α_ K L N).inv.f n = (α_ _ _ _).inv ≫ ι12 K L N i j k n h := by
  rw [Iso.eq_inv_comp, ← ι12_assoc_assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
    HomologicalComplex.id_f, Category.comp_id]

theorem zsmul_wr {A B : VZ} (u : ℤˣ) (f : A ⟶ B) (X : VZ) : (u • f) ▷ X = u • (f ▷ X) := by
  rw [Units.smul_def, Units.smul_def]
  exact (tensorRight X).map_zsmul

theorem wl_zsmul (X : VZ) {A B : VZ} (u : ℤˣ) (f : A ⟶ B) : X ◁ (u • f) = u • (X ◁ f) := by
  rw [Units.smul_def, Units.smul_def]
  exact (tensorLeft X).map_zsmul

theorem brC_hexagon_forward (X Y Z : CZ) :
    (α_ X Y Z).hom ≫ brC X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      (brC X Y ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ brC X Z) := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro i₁ i₂ i₃ h
  have h0 : i₁ + i₂ + i₃ = n := h
  change ι12 X Y Z i₁ i₂ i₃ n h0 ≫ _ = ι12 X Y Z i₁ i₂ i₃ n h0 ≫ _
  simp only [HomologicalComplex.comp_f]
  rw [ι12_assoc_assoc, ι23_eq X Y Z i₁ i₂ i₃ (i₂ + i₃) n rfl (by omega), Category.assoc,
    ι_brC_assoc]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    ← ι12_eq_assoc Y Z X i₂ i₃ i₁ (i₂ + i₃) n rfl (by omega), ι12_assoc]
  rw [ι12_eq X Y Z i₁ i₂ i₃ (i₁ + i₂) n rfl (by omega), Category.assoc, ι_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, ι_brC, zsmul_wr, Linear.units_smul_comp, comp_whiskerRight,
    Category.assoc, ← ι12_eq_assoc Y X Z i₂ i₁ i₃ (i₁ + i₂) n (by omega) (by omega),
    ι12_assoc_assoc, ι23_eq_assoc Y X Z i₂ i₁ i₃ (i₁ + i₃) n (by omega) (by omega),
    ι_whiskerLeft, ← whiskerLeft_comp_assoc, ι_brC, wl_zsmul, Linear.units_smul_comp,
    Linear.comp_units_smul, Linear.comp_units_smul, whiskerLeft_comp_assoc,
    ← ι23_eq Y Z X i₂ i₃ i₁ (i₁ + i₃) n (by omega) (by omega), smul_smul]
  congr 1
  · rw [← Int.negOnePow_add]
    congr 1
    ring
  · have hx := congrArg (· ≫ ι23 Y Z X i₂ i₃ i₁ n (by omega))
      (BraidedCategory.hexagon_forward (X.X i₁) (Y.X i₂) (Z.X i₃))
    simp only [Category.assoc] at hx ⊢
    exact hx

theorem brC_hexagon_reverse (X Y Z : CZ) :
    (α_ X Y Z).inv ≫ brC (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      (X ◁ brC Y Z) ≫ (α_ X Z Y).inv ≫ (brC X Z ▷ Y) := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  apply HomologicalComplex.mapBifunctor₂₃.hom_ext (c₁₂ := ComplexShape.up ℤ)
  intro i₁ i₂ i₃ h
  have h0 : i₁ + i₂ + i₃ = n := h
  change ι23 X Y Z i₁ i₂ i₃ n h0 ≫ _ = ι23 X Y Z i₁ i₂ i₃ n h0 ≫ _
  simp only [HomologicalComplex.comp_f]
  rw [ι23_assoc_inv_assoc, ι12_eq X Y Z i₁ i₂ i₃ (i₁ + i₂) n rfl (by omega), Category.assoc,
    ι_brC_assoc]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    ← ι23_eq_assoc Z X Y i₃ i₁ i₂ (i₁ + i₂) n rfl (by omega), ι23_assoc_inv]
  rw [ι23_eq X Y Z i₁ i₂ i₃ (i₂ + i₃) n rfl (by omega), Category.assoc, ι_whiskerLeft_assoc,
    ← whiskerLeft_comp_assoc, ι_brC, wl_zsmul, Linear.units_smul_comp, whiskerLeft_comp,
    Category.assoc, ← ι23_eq_assoc X Z Y i₁ i₃ i₂ (i₂ + i₃) n (by omega) (by omega),
    ι23_assoc_inv_assoc, ι12_eq_assoc X Z Y i₁ i₃ i₂ (i₁ + i₃) n rfl (by omega),
    ι_whiskerRight, ← comp_whiskerRight_assoc, ι_brC, zsmul_wr, Linear.units_smul_comp,
    Linear.comp_units_smul, Linear.comp_units_smul, comp_whiskerRight_assoc,
    ← ι12_eq Z X Y i₃ i₁ i₂ (i₁ + i₃) n (by omega) (by omega), smul_smul]
  congr 1
  · rw [← Int.negOnePow_add]
    congr 1
    ring
  · have hx := congrArg (· ≫ ι12 Z X Y i₃ i₁ i₂ n (by omega))
      (BraidedCategory.hexagon_reverse (X.X i₁) (Y.X i₂) (Z.X i₃))
    simp only [Category.assoc] at hx ⊢
    exact hx

@[reassoc (attr := simp)]
theorem brC_brC (K L : CZ) : brC K L ≫ brC L K = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  have h0 : i + j = n := h
  change ι2 K L i j n h0 ≫ _ = ι2 K L i j n h0 ≫ _
  rw [HomologicalComplex.comp_f, ι_brC_assoc, Linear.units_smul_comp, Category.assoc, ι_brC,
    Linear.comp_units_smul, smul_smul, SymmetricCategory.symmetry_assoc, mul_comm j i,
    Int.units_mul_self, one_smul, HomologicalComplex.id_f, Category.comp_id]

theorem brC_natural_left {K K' : CZ} (f : K ⟶ K') (L : CZ) :
    f ▷ L ≫ brC K' L = brC K L ≫ L ◁ f := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  have h0 : i + j = n := h
  change ι2 K L i j n h0 ≫ _ = ι2 K L i j n h0 ≫ _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_whiskerRight_assoc, ι_brC,
    ι_brC_assoc, Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc, ι_whiskerLeft,
    BraidedCategory.braiding_naturality_left_assoc]

theorem brC_natural_right (K : CZ) {L L' : CZ} (g : L ⟶ L') :
    K ◁ g ≫ brC K L' = brC K L ≫ g ▷ K := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  have h0 : i + j = n := h
  change ι2 K L i j n h0 ≫ _ = ι2 K L i j n h0 ≫ _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_whiskerLeft_assoc, ι_brC,
    ι_brC_assoc, Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc, ι_whiskerRight,
    BraidedCategory.braiding_naturality_right_assoc]

/-- `Ch(ℤ)` with the Koszul-signed symmetry. -/
instance braidedCZ : BraidedCategory CZ where
  braiding K L := ⟨brC K L, brC L K, brC_brC K L, brC_brC L K⟩
  braiding_naturality_left f L := brC_natural_left f L
  braiding_naturality_right K _ _ g := brC_natural_right K g
  hexagon_forward := brC_hexagon_forward
  hexagon_reverse := brC_hexagon_reverse

/-- `K(ℤ)` with the symmetry induced by that of `Ch(ℤ)`. -/
instance braidedKZ : BraidedCategory KZ :=
  inferInstanceAs (BraidedCategory (LocalizedMonoidal QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ)))))

@[reassoc]
theorem act_assoc {A B C D : VZ} (f : A ⟶ 𝟙_ VZ) (g : B ⊗ C ⟶ D) :
    (α_ A B C).hom ≫ (A ◁ g) ≫ (f ▷ D) ≫ (λ_ D).hom = ((f ▷ B ≫ (λ_ B).hom) ▷ C) ≫ g := by
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  simp

theorem qComp_assoc (i₁ i₂ i₃ m₁ m₂ n : ℤ) (h₁ : i₁ + i₂ = m₁) (h₁' : m₁ + i₃ = n)
    (h₂ : i₂ + i₃ = m₂) (h₂' : i₁ + m₂ = n) :
    (qComp i₁ i₂ m₁ h₁ ▷ M.X i₃) ≫ qComp m₁ i₃ n h₁' =
      (α_ _ _ _).hom ≫ (M.X i₁ ◁ qComp i₂ i₃ m₂ h₂) ≫ qComp i₁ m₂ n h₂' := by
  by_cases hn : n = 0 ∨ n = -1
  swap
  · exact (isZero_M_X n (by omega) (by omega)).eq_of_tgt _ _
  by_cases hi1 : i₁ = 0 ∨ i₁ = -1
  swap
  · exact (isZero_tensor_of_left _ (isZero_tensor_of_left _
      (isZero_M_X i₁ (by omega) (by omega)))).eq_of_src _ _
  by_cases hi2 : i₂ = 0 ∨ i₂ = -1
  swap
  · exact (isZero_tensor_of_left _ (isZero_tensor_of_right _
      (isZero_M_X i₂ (by omega) (by omega)))).eq_of_src _ _
  by_cases hi3 : i₃ = 0 ∨ i₃ = -1
  swap
  · exact (isZero_tensor_of_right _ (isZero_M_X i₃ (by omega) (by omega))).eq_of_src _ _
  have hfi : (inl twoU).v 0 (-1) (by omega) ≫ (fst twoU).1.v (-1) 0 (by omega) = 𝟙 _ :=
    inl_v_fst_v _ _ _ _
  have hfi' : ∀ w, ((fst twoU).1.v (-1) 0 (by omega)) (((inl twoU).v 0 (-1) (by omega)) w)
      = w := fun w => by
    have := congrArg (fun f => ModuleCat.Hom.hom f w) hfi
    exact this
  rcases hn with rfl | rfl <;> rcases hi1 with rfl | rfl <;> rcases hi2 with rfl | rfl <;>
    rcases hi3 with rfl | rfl <;>
    obtain rfl | rfl : m₁ = 0 ∨ m₁ = -1 := (by omega) <;>
    obtain rfl | rfl : m₂ = 0 ∨ m₂ = -1 := (by omega) <;>
    first
    | (exfalso; omega)
    | (simp only [qComp_zero_left, qComp_neg_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
         Category.comp_id, Category.assoc, act_assoc, act_assoc_assoc] <;>
       apply ModuleCat.MonoidalCategory.tensor_ext₃' <;>
       intro x y z <;>
       simp only [qComp_zero_left, qComp_neg_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
         Category.comp_id, comp_whiskerRight, Category.assoc,
         CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
         ModuleCat.MonoidalCategory.whiskerLeft_apply,
         ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
         map_smul, map_zsmul, LinearMap.map_smul_of_tower, hfi',
         TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, smul_smul]
       done)

theorem qC_assoc : (qC ▷ M) ≫ qC = (α_ M M M).hom ≫ (M ◁ qC) ≫ qC := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro i₁ i₂ i₃ h
  have h0 : i₁ + i₂ + i₃ = n := h
  change ι12 M M M i₁ i₂ i₃ n h0 ≫ _ = ι12 M M M i₁ i₂ i₃ n h0 ≫ _
  simp only [HomologicalComplex.comp_f]
  rw [ι12_eq_assoc M M M i₁ i₂ i₃ (i₁ + i₂) n rfl (by omega), ι_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, ι_qC, ι_qC, ι12_assoc_assoc,
    ι23_eq_assoc M M M i₁ i₂ i₃ (i₂ + i₃) n rfl (by omega), ι_whiskerLeft_assoc,
    ← whiskerLeft_comp_assoc, ι_qC, ι_qC]
  exact qComp_assoc _ _ _ _ _ _ _ _ _ _

theorem U0_comm (u v : U.X 0) : e0.hom v • u = e0.hom u • v := by
  apply (ConcreteCategory.injective_of_mono_of_preservesPullback e0.hom)
  simp only [map_smul, smul_eq_mul]
  exact mul_comm _ _

theorem qComp_symm (i j n : ℤ) (h : i + j = n) :
    (i * j).negOnePow • ((β_ (M.X i) (M.X j)).hom ≫ qComp j i n (by omega)) = qComp i j n h := by
  by_cases hn : n = 0 ∨ n = -1
  swap
  · exact (isZero_M_X n (by omega) (by omega)).eq_of_tgt _ _
  by_cases hi : i = 0 ∨ i = -1
  swap
  · exact (isZero_tensor_of_left _ (isZero_M_X i (by omega) (by omega))).eq_of_src _ _
  by_cases hj : j = 0 ∨ j = -1
  swap
  · exact (isZero_tensor_of_right _ (isZero_M_X j (by omega) (by omega))).eq_of_src _ _
  have hsi : ∀ w, (inr twoU).f 0 ((snd twoU).v 0 0 (add_zero 0) w) = w := fun w => by
    have := congrArg (fun f => ModuleCat.Hom.hom f w) snd_inr_M
    exact this
  have hfl : ∀ w, (inl twoU).v 0 (-1) (by omega) ((fst twoU).1.v (-1) 0 (by omega) w) = w :=
    fun w => by
      have := congrArg (fun f => ModuleCat.Hom.hom f w) fst_inl_M
      exact this
  have hif : ∀ w, (fst twoU).1.v (-1) 0 (by omega) ((inl twoU).v 0 (-1) (by omega) w) = w :=
    fun w => by
      have := congrArg (fun f => ModuleCat.Hom.hom f w) (inl_v_fst_v twoU 0 (-1) (by omega))
      exact this
  have injS : Function.Injective ((snd twoU).v 0 0 (add_zero 0)) := fun a b hab => by
    rw [← hsi a, ← hsi b, hab]
  have injF : Function.Injective ((fst twoU).1.v (-1) 0 (by omega)) := fun a b hab => by
    rw [← hfl a, ← hfl b, hab]
  rcases hn with rfl | rfl <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    first
    | (exfalso; omega)
    | (apply ModuleCat.MonoidalCategory.tensor_ext
       intro x y
       simp only [qComp_zero_left, qComp_neg_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
         Category.comp_id, Category.assoc, CategoryTheory.comp_apply, Units.smul_def,
         ModuleCat.MonoidalCategory.whiskerRight_apply,
         ModuleCat.MonoidalCategory.braiding_hom_apply,
         ModuleCat.MonoidalCategory.leftUnitor_hom_apply, Linear.units_smul_comp,
         Preadditive.zsmul_comp, show ((0 : ℤ) * 0).negOnePow = 1 from rfl,
         show ((0 : ℤ) * -1).negOnePow = 1 from rfl, show ((-1 : ℤ) * 0).negOnePow = 1 from rfl,
         one_smul, Units.val_one]
       first
       | (apply injS
          first
          | (erw [LinearMap.map_smul, LinearMap.map_smul]
             first | exact U0_comm _ _ | exact (U0_comm _ _).symm)
          | (erw [map_smul, map_smul]
             first | exact U0_comm _ _ | exact (U0_comm _ _).symm)
          | (erw [LinearMap.map_smul, LinearMap.map_smul]
             first | convert U0_comm _ _ using 2 | convert (U0_comm _ _).symm using 2))
       | (apply injF
          rw [hif]
          first
          | (erw [LinearMap.map_smul, LinearMap.map_smul]
             first | exact U0_comm _ _ | exact (U0_comm _ _).symm)
          | (erw [map_smul, map_smul]
             first | exact U0_comm _ _ | exact (U0_comm _ _).symm)
          | (erw [LinearMap.map_smul, LinearMap.map_smul]
             first | convert U0_comm _ _ using 2 | convert (U0_comm _ _).symm using 2)))

theorem qC_comm : (β_ M M).hom ≫ qC = qC := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  have h0 : i + j = n := h
  change ι2 M M i j n h0 ≫ (brC M M).f n ≫ qC.f n = ι2 M M i j n h0 ≫ qC.f n
  rw [ι_brC_assoc, Linear.units_smul_comp, Category.assoc, ι_qC, ι_qC]
  exact qComp_symm i j n h0

/-- The Koszul dg-algebra `ℤ⟨e₁⟩/(e₁²)`, `d e₁ = 2`, as a monoid in `Ch(ℤ)`. -/
instance monM : MonObj M where
  one := inr twoU
  mul := qC
  one_mul := leftUnit_qC
  mul_one := rightUnit_qC
  mul_assoc := qC_assoc

instance commM : IsCommMonObj M := ⟨qC_comm⟩

instance monoidalPreadditiveCZ : MonoidalPreadditive CZ where
  whiskerLeft_zero := by
    intros
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp [ι_whiskerLeft]
  zero_whiskerRight := by
    intros
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp [ι_whiskerRight]
  whiskerLeft_add := by
    intros
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp [ι_whiskerLeft]
  add_whiskerRight := by
    intros
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp [ι_whiskerRight]

theorem wr_QZ {X₁ X₂ : CZ} (f : X₁ ⟶ X₂) (Y : CZ) :
    QZ.map f ▷ QZ.obj Y = (μZ X₁ Y).hom ≫ QZ.map (f ▷ Y) ≫ (μZ X₂ Y).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Localization.Monoidal.μ_natural_left QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ))) f Y

theorem wl_QZ (X : CZ) {Y₁ Y₂ : CZ} (g : Y₁ ⟶ Y₂) :
    QZ.obj X ◁ QZ.map g = (μZ X Y₁).hom ≫ QZ.map (X ◁ g) ≫ (μZ X Y₂).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Localization.Monoidal.μ_natural_right QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ))) X g

instance monoidalPreadditiveKZ : MonoidalPreadditive KZ where
  whiskerLeft_zero {X Y Z} := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    change QZ.obj X ◁ (0 : QZ.obj Y ⟶ QZ.obj Z) = 0
    rw [← QZ.map_zero, wl_QZ, MonoidalPreadditive.whiskerLeft_zero, QZ.map_zero, zero_comp,
      comp_zero]
  zero_whiskerRight {X Y Z} := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    change (0 : QZ.obj Y ⟶ QZ.obj Z) ▷ QZ.obj X = 0
    rw [← QZ.map_zero, wr_QZ, MonoidalPreadditive.zero_whiskerRight, QZ.map_zero, zero_comp,
      comp_zero]
  whiskerLeft_add {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := QZ.map_surjective (show QZ.obj Y ⟶ QZ.obj Z from f)
    obtain ⟨g, rfl⟩ := QZ.map_surjective (show QZ.obj Y ⟶ QZ.obj Z from g)
    change QZ.obj X ◁ (QZ.map f + QZ.map g) = QZ.obj X ◁ QZ.map f + QZ.obj X ◁ QZ.map g
    rw [← QZ.map_add, wl_QZ, wl_QZ, wl_QZ, MonoidalPreadditive.whiskerLeft_add, QZ.map_add,
      Preadditive.add_comp, Preadditive.comp_add]
  add_whiskerRight {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := QZ.map_surjective (show QZ.obj Y ⟶ QZ.obj Z from f)
    obtain ⟨g, rfl⟩ := QZ.map_surjective (show QZ.obj Y ⟶ QZ.obj Z from g)
    change (QZ.map f + QZ.map g) ▷ QZ.obj X = QZ.map f ▷ QZ.obj X + QZ.map g ▷ QZ.obj X
    rw [← QZ.map_add, wr_QZ, wr_QZ, wr_QZ, MonoidalPreadditive.add_whiskerRight, QZ.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

/-- The localization functor `Ch(ℤ) ⥤ K(ℤ)`, as a (braided) monoidal functor. -/
abbrev FZ : CZ ⥤ LocalizedMonoidal QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ))) :=
  Localization.Monoidal.toMonoidalCategory QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ)))

/-- `H = HF₂` as a monoid in `K(ℤ)`: the image of the Koszul dg-algebra `M`. -/
instance monHZ : MonObj HZ := Functor.monObjObj (F := FZ) M

instance commHZ : IsCommMonObj HZ := Functor.isCommMonObj_obj (F := FZ)

theorem eta_HZ : η[HZ] = etaZ :=
  Category.id_comp _

/-- `HF₂` as a commutative algebra over `R = Hℤ`, in the homotopy category `K(ℤ)` of `Hℤ`-modules:
the mod `2` Moore complex `M = cone(2 : ℤ → ℤ)` with its Koszul multiplication, `π_* M = 𝔽₂` in
degree `0`, generated by the unit `ℤ → M`. -/
def hF2 : EilenbergMacLaneAlgebra 2 KZ where
  obj := HZ
  homotopy_eq_zero k hk f := by
    have h2 : (shiftFunctor KZ (-k)).map f = 0 := by
      rw [← cancel_epi ((shiftFunctorCompIsoId KZ k (-k) (by omega)).inv.app (𝟙_ KZ)), comp_zero]
      exact homotopy_H_Z (-k) (by omega) _
    exact (shiftFunctor KZ (-k)).map_injective (by rw [h2, Functor.map_zero])
  homotopy_zero f := by
    rw [eta_HZ]
    exact twoAdicRes.pi_zero_H f
  p_smul_one := by
    rw [eta_HZ]
    exact etaZ_two
  one_ne_zero := by
    rw [eta_HZ]
    exact etaZ_ne_zero

/-- The `2`-adic Baker–Lazarev (`Hℤ`-module) Adams resolution of `R = ℤ` over `H = HF₂`:
`Y_s = ℤ` with `a = 2`, `K_s = ℤ/2` (`s ≥ 0`), whose `H`-unit is the unit of `HF₂`. -/
def twoAdicModuleRes : hF2.ModuleAdamsResolution (𝟙_ KZ) where
  toAdamsResolution := twoAdicRes
  unitH_eq := eta_HZ.symm

section VOne

open CochainComplex.HomComplex SteenrodAlgebra

/-- `4 × 4` matrices over `𝔽₃`. -/
abbrev Mat4 := Matrix (Fin 4) (Fin 4) (ZMod 3)

/-- `β` on `H^*(V(1)) = 𝔽₃{x₀, x₁, x₅, x₆}`: `x₀ ↦ x₁`, `x₅ ↦ x₆`. -/
def bMat : Mat4 := Matrix.of ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0]]

/-- `P¹` on `H^*(V(1))`: `x₁ ↦ x₅`. -/
def nMat : Mat4 := Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]]

theorem bMat_mul_bMat : bMat * bMat = 0 := by decide
theorem nMat_mul_nMat : nMat * nMat = 0 := by decide
theorem nMat_mul_bMat_mul_nMat : nMat * bMat * nMat = 0 := by decide

/-- `β`, `P⁰`, `P¹`, `Pⁱ` (`i ≥ 2`) on `H^*(V(1))`. -/
def gen : Generator → Mat4
  | .bockstein => bMat
  | .power 0 => 1
  | .power 1 => nMat
  | .power (_ + 2) => 0

theorem gen_power_of_two_le (n : ℕ) (h : 2 ≤ n) : gen (.power n) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rfl

theorem gen_power_mul (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    gen (.power j) * gen (.power k) = 0 := by
  rcases Nat.lt_or_ge j 2 with hj' | hj'
  · rcases Nat.lt_or_ge k 2 with hk' | hk'
    · obtain rfl : j = 1 := by omega
      obtain rfl : k = 1 := by omega
      exact nMat_mul_nMat
    · rw [gen_power_of_two_le k hk', mul_zero]
  · rw [gen_power_of_two_le j hj', zero_mul]

theorem gen_power_mul_bMat_mul (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    gen (.power j) * bMat * gen (.power k) = 0 := by
  rcases Nat.lt_or_ge j 2 with hj' | hj'
  · rcases Nat.lt_or_ge k 2 with hk' | hk'
    · obtain rfl : j = 1 := by omega
      obtain rfl : k = 1 := by omega
      exact nMat_mul_bMat_mul_nMat
    · rw [gen_power_of_two_le k hk', mul_zero]
  · rw [gen_power_of_two_le j hj', zero_mul, zero_mul]

/-- The action of `A` on `H^*(V(1); 𝔽₃)`. -/
def rho : SteenrodAlgebra 3 →ₐ[ZMod 3] Mat4 :=
  RingQuot.liftAlgHom (ZMod 3) ⟨FreeAlgebra.lift (ZMod 3) gen, fun x y h => by
    cases h with
    | power_zero => simp [gen]
    | bockstein_two h => exact absurd h (by decide)
    | adem_two _ _ h => exact absurd h (by decide)
    | bockstein_sq _ => simpa [gen] using bMat_mul_bMat
    | adem_odd a b _ ha hab =>
      simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
      rw [gen_power_mul a b ha (by omega), eq_comm]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [gen_power_of_two_le _ (by omega), zero_mul, smul_zero]
      · rw [gen_power_mul _ _ (by omega) hi0, smul_zero]
    | adem_odd_bockstein a b _ ha hab =>
      simp only [map_mul, map_sum, map_smul, map_add, FreeAlgebra.lift_ι_apply]
      change gen (.power a) * bMat * gen (.power b) = _
      rw [gen_power_mul_bMat_mul a b ha (by omega), eq_comm]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro i hi
        rw [Finset.mem_range] at hi
        change _ • (gen (.power (a + b - i)) * bMat * gen (.power i)) = 0
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [gen_power_of_two_le _ (by omega), zero_mul, zero_mul, smul_zero]
        · rw [gen_power_mul_bMat_mul _ _ (by omega) hi0, smul_zero]
      · intro i hi
        rw [Finset.mem_range] at hi
        change _ • (bMat * gen (.power (a + b - i)) * gen (.power i)) = 0
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [gen_power_of_two_le _ (by omega)]; simp
        · rw [mul_assoc, gen_power_mul _ _ (by omega) hi0, mul_zero, smul_zero]⟩

/-- `β`, `P¹`, `P²`, `Q₁` at `p = 3`. -/
abbrev β3 : SteenrodAlgebra 3 := bockstein 3
abbrev P1 : SteenrodAlgebra 3 := power 3 1
abbrev P2 : SteenrodAlgebra 3 := power 3 2
abbrev Q1 : SteenrodAlgebra 3 := milnorPrimitive 3 1

theorem Q1_eq : Q1 = P1 * β3 - β3 * P1 := rfl

theorem bb : β3 * β3 = 0 := by
  have h := RingQuot.mkAlgHom_rel (ZMod 3) (AdemRel.bockstein_sq (p := 3) (by decide))
  simpa [bockstein] using h

theorem P1P1 : P1 * P1 = -P2 := by
  have h := RingQuot.mkAlgHom_rel (ZMod 3)
    (AdemRel.adem_odd (p := 3) 1 1 (by decide) (by norm_num) (by norm_num))
  have h0 := RingQuot.mkAlgHom_rel (ZMod 3) (AdemRel.power_zero (p := 3))
  simp only [map_mul, map_sum, map_smul, map_one] at h h0
  simp [power] at h ⊢
  rw [h, h0, mul_one]
  exact neg_one_smul (ZMod 3) P2

theorem P1bP1 : P1 * β3 * P1 = β3 * P2 + P2 * β3 := by
  have h := RingQuot.mkAlgHom_rel (ZMod 3)
    (AdemRel.adem_odd_bockstein (p := 3) 1 1 (by decide) (by norm_num) (by norm_num))
  have h0 := RingQuot.mkAlgHom_rel (ZMod 3) (AdemRel.power_zero (p := 3))
  simp only [map_mul, map_sum, map_smul, map_one, map_add] at h h0
  simp only [power, bockstein]
  norm_num at h
  rw [h, h0, show (-2 : ZMod 3) = 1 by decide]
  simp

theorem three_smul_eq (x : SteenrodAlgebra 3) : x + x + x = 0 := by
  have : x + x + x = (3 : ZMod 3) • x := by
    rw [show (3 : ZMod 3) = 1 + 1 + 1 by rfl, add_smul, add_smul, one_smul]
  rw [this, show (3 : ZMod 3) = 0 by rfl, zero_smul]

theorem ring_QQ {R : Type*} [Ring R] (b p q : R) (hb : b * b = 0) (h1 : p * p = -q)
    (h2 : p * b * p = b * q + q * b) (h3 : ∀ x : R, x + x + x = 0) :
    (p * b - b * p) * (p * b - b * p) = 0 :=
  calc (p * b - b * p) * (p * b - b * p)
      = (p * b * p) * b - p * (b * b) * p - b * (p * p) * b + b * (p * b * p) := by noncomm_ring
    _ = (b * q + q * b) * b - p * 0 * p - b * (-q) * b + b * (b * q + q * b) := by
        rw [h1, hb, h2]
    _ = b * q * b + b * q * b + b * q * b + q * (b * b) + (b * b) * q := by noncomm_ring
    _ = 0 := by rw [hb, h3]; simp

theorem ring_Qb {R : Type*} [Ring R] (b p : R) (hb : b * b = 0) :
    (p * b - b * p) * b = -(b * (p * b - b * p)) :=
  calc (p * b - b * p) * b = p * (b * b) - b * p * b := by noncomm_ring
    _ = -(b * p * b) + (b * b) * p := by rw [hb]; simp
    _ = -(b * (p * b - b * p)) := by noncomm_ring

theorem QQ : Q1 * Q1 = 0 := ring_QQ β3 P1 P2 bb P1P1 P1bP1 three_smul_eq

theorem Qb : Q1 * β3 = -(β3 * Q1) := ring_Qb β3 P1 bb

theorem neg_mul' (a b : SteenrodAlgebra 3) : -a * b = -(a * b) := neg_mul a b
theorem mul_neg' (a b : SteenrodAlgebra 3) : a * -b = -(a * b) := mul_neg a b
theorem neg_zero' : -(0 : SteenrodAlgebra 3) = 0 := neg_zero
theorem neg_neg' (a : SteenrodAlgebra 3) : -(-a) = a := neg_neg a

/-- The spanning family `1, Q₀ = β, Q₁, Q₀Q₁` of `E(1)`. -/
def eBasis : Fin 4 → SteenrodAlgebra 3 := ![1, β3, Q1, β3 * Q1]

theorem bb' (x : SteenrodAlgebra 3) : β3 * (β3 * x) = 0 := by rw [← mul_assoc, bb, zero_mul]
theorem QQ' (x : SteenrodAlgebra 3) : Q1 * (Q1 * x) = 0 := by rw [← mul_assoc, QQ, zero_mul]
theorem Qb' (x : SteenrodAlgebra 3) : Q1 * (β3 * x) = -(β3 * (Q1 * x)) := by
  rw [← mul_assoc, Qb, neg_mul', mul_assoc]

theorem eBasis_mul_mem (i j : Fin 4) :
    eBasis i * eBasis j ∈ Submodule.span (ZMod 3) (Set.range eBasis) := by
  have m : ∀ k, eBasis k ∈ Submodule.span (ZMod 3) (Set.range eBasis) :=
    fun k => Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j <;>
    simp only [eBasis, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, one_mul,
      mul_one, mul_assoc, bb, bb', QQ, Qb, Qb', mul_neg', mul_zero,
      neg_zero']
  all_goals first
    | exact Submodule.zero_mem _
    | exact m 0 | exact m 1 | exact m 2 | exact m 3
    | exact Submodule.neg_mem _ (m 3)
theorem exterior_le_span :
    (exteriorSubalgebra 3 1 : Set (SteenrodAlgebra 3)) ⊆
      Submodule.span (ZMod 3) (Set.range eBasis) := by
  let S : Subalgebra (ZMod 3) (SteenrodAlgebra 3) :=
    (Submodule.span (ZMod 3) (Set.range eBasis)).toSubalgebra
      (Submodule.subset_span ⟨0, rfl⟩) (fun x y hx hy => by
        have := Submodule.mul_mem_mul hx hy
        rw [Submodule.span_mul_span] at this
        refine Submodule.span_le.2 ?_ this
        rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
        exact eBasis_mul_mem i j)
  have : exteriorSubalgebra 3 1 ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
  exact this

/-- `E(1) = ⟨Q₀, Q₁⟩`. -/
abbrev E1 := exteriorSubalgebra 3 1

/-- `H^*(V(1); 𝔽₃) = 𝔽₃{x₀, x₁, x₅, x₆}` as a vector space. -/
abbrev VOneCoh : Type := Fin 4 → ZMod 3

instance : Module (SteenrodAlgebra 3) VOneCoh where
  smul a v := (rho a).mulVec v
  one_smul v := by change (rho 1).mulVec v = v; rw [map_one]; exact Matrix.one_mulVec v
  mul_smul a b v := by
    change (rho (a * b)).mulVec v = (rho a).mulVec ((rho b).mulVec v)
    rw [map_mul, Matrix.mulVec_mulVec]
  smul_zero a := Matrix.mulVec_zero (rho a)
  smul_add a v w := Matrix.mulVec_add (rho a) v w
  add_smul a b v := by
    change (rho (a + b)).mulVec v = (rho a).mulVec v + (rho b).mulVec v
    rw [map_add, Matrix.add_mulVec]
  zero_smul v := by change (rho 0).mulVec v = 0; rw [map_zero]; exact Matrix.zero_mulVec v

theorem vOne_smul_def (a : SteenrodAlgebra 3) (v : VOneCoh) : a • v = (rho a).mulVec v := rfl

theorem rho_bockstein : rho β3 = bMat := by
  simp [rho, bockstein, RingQuot.liftAlgHom_mkAlgHom_apply, gen]

theorem rho_P1 : rho P1 = nMat := by
  simp [rho, power, RingQuot.liftAlgHom_mkAlgHom_apply, gen]

/-- The bottom class `x₀`. -/
def x0 : VOneCoh := Pi.single 0 1

theorem rho_eBasis (k : Fin 4) : (rho (eBasis k)).mulVec x0 = Pi.single k 1 := by
  fin_cases k
  · change (rho 1).mulVec x0 = Pi.single 0 1
    rw [map_one, Matrix.one_mulVec]; rfl
  · change (rho β3).mulVec x0 = Pi.single 1 1
    rw [rho_bockstein]; decide
  · change (rho (P1 * β3 - β3 * P1)).mulVec x0 = Pi.single 2 1
    rw [map_sub, map_mul, map_mul, rho_bockstein, rho_P1]; decide
  · change (rho (β3 * (P1 * β3 - β3 * P1))).mulVec x0 = Pi.single 3 1
    rw [map_mul, map_sub, map_mul, map_mul, rho_bockstein, rho_P1]; decide

theorem rho_sum (c : Fin 4 → ZMod 3) : (rho (∑ k, c k • eBasis k)).mulVec x0 = c := by
  have hx : ∀ M : Mat4, M.mulVec x0 = fun j => M j 0 := fun M => by
    ext j; simp [x0, Matrix.mulVec, dotProduct, Pi.single_apply]
  have he : ∀ k j, rho (eBasis k) j 0 = (Pi.single k (1 : ZMod 3) : Fin 4 → ZMod 3) j :=
    fun k j => by
      have := congrFun (rho_eBasis k) j
      rwa [hx] at this
  rw [hx]
  ext j
  simp [Fin.sum_univ_four, he]
  fin_cases j <;> simp

theorem eBasis_mem (k : Fin 4) : eBasis k ∈ E1 := by
  have h0 : β3 ∈ E1 := Algebra.subset_adjoin ⟨0, rfl⟩
  have h1 : Q1 ∈ E1 := Algebra.subset_adjoin ⟨1, rfl⟩
  fin_cases k
  · exact Subalgebra.one_mem _
  · exact h0
  · exact h1
  · exact Subalgebra.mul_mem _ h0 h1

/-- `b ↦ b · x₀ : E(1) → H^*(V(1))`. -/
def toVOne : E1 →ₗ[E1] VOneCoh := LinearMap.toSpanSingleton E1 VOneCoh x0

theorem toVOne_bijective : Function.Bijective toVOne := by
  constructor
  · intro a b h
    obtain ⟨ca, hca⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).1
      (exterior_le_span a.2)
    obtain ⟨cb, hcb⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).1
      (exterior_le_span b.2)
    have ha : toVOne a = ca := by
      change (a : SteenrodAlgebra 3) • x0 = ca
      rw [vOne_smul_def, ← hca, rho_sum]
    have hb : toVOne b = cb := by
      change (b : SteenrodAlgebra 3) • x0 = cb
      rw [vOne_smul_def, ← hcb, rho_sum]
    apply Subtype.ext
    rw [← hca, ← hcb, ← ha, ← hb, h]
  · intro v
    refine ⟨⟨∑ k, v k • eBasis k, Subalgebra.sum_mem _ fun k _ =>
      Subalgebra.smul_mem _ (eBasis_mem k) _⟩, ?_⟩
    change (∑ k, v k • eBasis k : SteenrodAlgebra 3) • x0 = v
    rw [vOne_smul_def, rho_sum]

/-- Multiplication by `3` on `ℤ`. -/
abbrev threeU : U ⟶ U := (3 : ℤ) • 𝟙 U

/-- The mod `3` Moore complex `ℤ →3 ℤ`. -/
abbrev M3 : CZ := CochainComplex.mappingCone threeU

theorem ofHom_zsmul' {F G : CZ} (n : ℤ) (f : F ⟶ G) :
    Cochain.ofHom (n • f) = n • Cochain.ofHom f := by
  ext p
  simp [Cochain.ofHom_v]

/-- `3 ≃ 0` on `M3`: the homotopy `x₀ ↦ e₋₁`. -/
def homotopyThree : Homotopy ((3 : ℤ) • 𝟙 M3) 0 :=
  (Cochain.equivHomotopy _ _).symm ⟨(snd threeU).comp (inl threeU) (zero_add (-1)), by
    rw [δ_comp (snd threeU) (inl threeU) (zero_add (-1)) 1 0 0 (by omega) (by omega)
      (by omega)]
    simp only [δ_inl, δ_snd, Int.reduceNeg, Int.negOnePow_neg, Int.negOnePow_one,
      Cochain.neg_comp, Units.neg_smul, one_smul, neg_neg, Cochain.ofHom_zero, add_zero]
    rw [show threeU ≫ inr threeU = (3 : ℤ) • inr threeU by simp]
    simp only [ofHom_zsmul' 3 (inr threeU), ofHom_zsmul' 3 (𝟙 U), Cochain.comp_smul,
      Cochain.smul_comp, Cochain.comp_id]
    rw [ofHom_zsmul' 3 (𝟙 M3), ← CochainComplex.mappingCone.id, smul_add, add_comm]⟩

/-- `3 = 0` on `S/3 = cone(3)` in `K(ℤ)`. -/
theorem three_smul_M3 : ((3 : ℤ) • 𝟙 (QZ.obj M3)) = 0 := by
  rw [← QZ.map_id, ← Functor.map_zsmul, HomotopyCategory.eq_of_homotopy _ _ homotopyThree,
    QZ.map_zero]

/-- The mod `3` Moore object `S/3 = cone(3 : ℤ → ℤ)` of `K(ℤ)`. -/
def moore3 : MooreSpectrum KZ 3 1 where
  obj := QZ.obj M3
  incl := QZ.map (inr threeU)
  bdry := (CochainComplex.mappingCone.triangleh threeU).mor₃
  distinguished := by
    refine isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished threeU)
      _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · change ((3 : ℤ) ^ 1 • 𝟙 (QZ.obj U)) ≫ 𝟙 _ = 𝟙 _ ≫ QZ.map threeU
      rw [Category.comp_id, Category.id_comp, Functor.map_zsmul, CategoryTheory.Functor.map_id,
        pow_one]
    · change QZ.map (inr threeU) ≫ 𝟙 _ = 𝟙 _ ≫ QZ.map (inr threeU)
      rw [Category.comp_id, Category.id_comp]
    · erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- `V(1) = S/3 ⊕ Σ⁵ S/3`. -/
abbrev V1 : KZ := moore3.obj ⊞ (moore3.obj⟦(4 : ℤ)⟧⟦(1 : ℤ)⟧)

theorem v1_distinguished :
    Triangle.mk (0 : moore3.obj⟦(4 : ℤ)⟧ ⟶ moore3.obj) (biprod.inl : _ ⟶ V1) biprod.snd ∈
      distTriang KZ := by
  refine (rotate_distinguished_triangle _).2 ?_
  refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished _ _) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h0 : -(shiftFunctor KZ (1 : ℤ)).map (0 : moore3.obj⟦(4 : ℤ)⟧ ⟶ moore3.obj) = 0 := by
      rw [CategoryTheory.Functor.map_zero, neg_zero]
    exact (congrArg (· ≫ (shiftFunctor KZ (1 : ℤ)).map (𝟙 moore3.obj)) h0).trans
      (zero_comp.trans comp_zero.symm)

theorem three_smul_V1 : (3 : ℕ) • 𝟙 V1 = 0 := by
  have h : (3 : ℕ) • 𝟙 moore3.obj = 0 := by
    rw [← natCast_zsmul]; exact three_smul_M3
  apply biprod.hom_ext
  · rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp, ← Category.comp_id biprod.fst,
      ← Preadditive.comp_nsmul, h, comp_zero]
  · have h' : (3 : ℕ) • 𝟙 (moore3.obj⟦(4 : ℤ)⟧⟦(1 : ℤ)⟧) = 0 := by
      rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id,
        ← Functor.map_nsmul, ← Functor.map_nsmul, h, CategoryTheory.Functor.map_zero,
        CategoryTheory.Functor.map_zero]
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp, ← Category.comp_id biprod.snd,
      ← Preadditive.comp_nsmul, h', comp_zero]

theorem bijective_nsmul {G : Type*} [AddCommGroup G] (h : ∀ g : G, (3 : ℕ) • g = 0) (q : ℕ)
    (hq : q.Coprime 3) : Function.Bijective fun g : G => q • g := by
  have hq' : q % 3 = 1 ∨ q % 3 = 2 := by
    have : q % 3 ≠ 0 := fun h0 => by
      have := Nat.Coprime.coprime_dvd_right (Nat.dvd_refl 3) hq
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three] at this
      exact this (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hred : ∀ g : G, q • g = (q % 3) • g := fun g => by
    conv_lhs => rw [← Nat.mod_add_div q 3]
    rw [add_smul, mul_comm, mul_smul, h, smul_zero, add_zero]
  have e : (fun g : G => q • g) = fun g => (q % 3) • g := funext hred
  rw [e]
  rcases hq' with h1 | h2
  · simp only [h1, one_smul]; exact Function.bijective_id
  · have : (fun g : G => (q % 3) • g) = fun g => -g := by
      funext g
      rw [h2, eq_neg_iff_add_eq_zero, ← succ_nsmul]
      exact h g
    rw [this]
    exact (Equiv.neg G).bijective

/-- `H^*(V(1)) ≅ E(1)` as `E(1)`-modules, `x₀ ↦ 1`. -/
def isoVOne : VOneCoh ≃ₗ[E1] E1 := (LinearEquiv.ofBijective toVOne toVOne_bijective).symm

/-- The grading of `H^*(V(1))` pulled back from `E(1)`: `x₀, x₁, x₅, x₆` in degrees `0, 1, 5, 6`. -/
def gradingVOne (n : ℤ) : AddSubgroup VOneCoh where
  carrier := {x | isoVOne x ∈ exteriorOneGrading n}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    exact add_mem ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact zero_mem _
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢
    exact neg_mem ha

end VOne

end HT.Witnesses.AlgebraicTopology.EllipticCohomology.TMF.ModuleAdamsSpectralSequence
