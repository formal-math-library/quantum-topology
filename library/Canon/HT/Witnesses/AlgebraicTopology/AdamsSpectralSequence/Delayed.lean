import Canon.AlgebraicTopology.AdamsSpectralSequence.Delayed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Localization.Monoidal.Braided

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated ZeroObject

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.AdamsSpectralSequence.Delayed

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

/-- The tower of triangles on a sequence `Y_{s+1} → Y_s` with chosen cofibres `K_s`. -/
abbrev coneTower (Y : ℤ → KZ) (a : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (Y s₁ ⟶ Y s₀)) :
    TriangleTower KZ where
  Y := Y
  K s := (distinguished_cocone_triangle (a s (s + 1) rfl)).choose
  a := a
  b s := (distinguished_cocone_triangle (a s (s + 1) rfl)).choose_spec.choose
  c s₀ s₁ h := by
    subst h
    exact (distinguished_cocone_triangle (a s₀ (s₀ + 1) rfl)).choose_spec.choose_spec.choose
  distinguished s₀ s₁ h := by
    subst h
    exact (distinguished_cocone_triangle (a s₀ (s₀ + 1) rfl)).choose_spec.choose_spec.choose_spec

/-- Cofibrations of cochain complexes of abelian groups: the degreewise monomorphisms. -/
instance : HomotopicalAlgebra.CategoryWithCofibrations CZ where
  cofibrations := fun _ _ f => ∀ i, Mono (f.f i)

/-- Weak equivalences of cochain complexes: the homotopy equivalences. -/
instance : HomotopicalAlgebra.CategoryWithWeakEquivalences CZ where
  weakEquivalences := WZ

theorem isCofibrant_CZ (X : CZ) : HomotopicalAlgebra.IsCofibrant X :=
  ⟨fun i => ⟨fun g h _ => ((HomologicalComplex.eval _ _ i).map_isZero
    initialIsInitial.isZero).eq_of_tgt g h⟩⟩

theorem two_cancel' {A : VZ} (f : A ⟶ U.X 0) (h : 2 • f = 0) : f = 0 := by
  have h' : f ≫ e0.hom = 0 := by
    ext a
    have := congrArg (fun g => ((g ≫ e0.hom).hom a : ℤ)) h
    simp only [Preadditive.nsmul_comp, ModuleCat.hom_nsmul, LinearMap.smul_apply] at this
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at this ⊢
    change 2 • ((f ≫ e0.hom).hom a : ℤ) = 0 at this
    have h4 : ∀ z : ℤ, (2 : ℕ) • z = 0 → z = 0 := by intro z hz; simp at hz; omega
    exact h4 _ this
  rw [← Category.comp_id f, ← e0.hom_inv_id, reassoc_of% h', zero_comp]

theorem twoU_cofibration : HomotopicalAlgebra.cofibrations CZ twoU := fun i => by
  by_cases hi : i = 0
  · subst hi
    refine Preadditive.mono_of_cancel_zero _ (fun g hg => two_cancel' g ?_)
    rw [← hg]
    simp
  · exact ⟨fun g h _ => (isZero_U_X i hi).eq_of_tgt g h⟩

/-- The point-set `2`-adic tower `S_• = (ℤ ←2 ℤ ←2 ⋯)` of cochain complexes. -/
def twoTower : ℕᵒᵖ ⥤ CZ := Functor.ofOpSequence (X := fun _ => U) (fun _ => twoU)

theorem twoTower_map (k : ℕ) : twoTower.map (homOfLE (Nat.le_succ k)).op = twoU :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

/-- `[𝕊[n], 𝕊] = 0` for `n ≠ 0` in `K(ℤ)`. -/
theorem unit_shift_hom_zero (n : ℤ) (hn : n ≠ 0) (f : (𝟙_ KZ)⟦n⟧ ⟶ 𝟙_ KZ) : f = 0 := by
  have key : ∀ (k : ℤ), k ≠ 0 → ∀ g : 𝟙_ KZ ⟶ (𝟙_ KZ)⟦k⟧, g = 0 := by
    intro k hk g
    obtain ⟨g', hg⟩ := QZ.map_surjective (g ≫ ((QZ.commShiftIso k).app U).inv)
    have hg0 : g' = 0 := by
      ext i : 1
      by_cases hi : i = 0
      · subst hi; exact (isZero_U_X (0 + k) (by omega)).eq_of_tgt _ _
      · exact (isZero_U_X i hi).eq_of_src _ _
    have : g = QZ.map g' ≫ ((QZ.commShiftIso k).app U).hom := by
      rw [hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [this, hg0, CategoryTheory.Functor.map_zero, zero_comp]
  let adj := (shiftEquiv KZ n).toAdjunction
  have h0 : adj.homEquiv _ _ f = 0 := key (-n) (by omega) _
  rw [← (adj.homEquiv _ _).symm_apply_apply f, h0, Adjunction.homEquiv_counit]
  simp only [Functor.map_zero, zero_comp]
  rfl

/-- The convolution `(S ∧ S)_•` of the `2`-adic tower with itself. -/
abbrev convTwo : ℕᵒᵖ ⥤ CZ := MonoidalCategory.towerConvolution twoTower twoTower

/-- The *delayed Adams tower* `(S ∧ Z)_•` of `Z_• = S_•` in `K(ℤ)`, where `S_• = (ℤ ←2 ℤ ←2 ⋯)`
is the point-set tower of cofibrations realising the `2`-adic mod `2` Adams resolution
`twoAdicRes` of `𝕊 = ℤ` over `HF₂`: `Y_k = (S ∧ S)_k = colim_{s₁+s₂ ≥ k} S_{s₁} ⊗ S_{s₂}`. -/
def delayedTowerTwoAdic : DelayedAdamsTower QZ 2 HZ twoTower twoTower where
  toTriangleTower := coneTower (fun s => QZ.obj (convTwo.obj (op s.toNat)))
    (fun s₀ s₁ _ => QZ.map (convTwo.map (homOfLE (by omega : s₀.toNat ≤ s₁.toNat)).op))
  isLocalization := inferInstanceAs (QZ.IsLocalization WZ)
  tensorIso i j := (μZ (twoTower.obj (op i)) (twoTower.obj (op j))).symm
  tensorIso_left i j := (Localization.Monoidal.μ_inv_natural_left QZ WZ (Iso.refl _) _ _).symm
  tensorIso_right i j := (Localization.Monoidal.μ_inv_natural_right QZ WZ (Iso.refl _) _ _).symm
  sphere := twoAdicRes
  sphereIso k := Iso.refl _
  sphereIso_comm k := by
    rw [twoTower_map]
    rfl
  connective k n hn f := unit_shift_hom_zero n (by omega) f
  cofibrant k := ⟨isCofibrant_CZ _, isCofibrant_CZ _⟩
  cofibration k := by
    rw [twoTower_map]
    exact ⟨twoU_cofibration, twoU_cofibration⟩
  iso k := Iso.refl _
  iso_comm k := (Category.comp_id _).trans (Category.id_comp _).symm
  isIso_of_neg s₀ s₁ h hs := by
    have : IsIso (homOfLE (by omega : s₀.toNat ≤ s₁.toNat)).op :=
      ⟨(homOfLE (by omega : s₁.toNat ≤ s₀.toNat)).op,
        Quiver.Hom.unop_inj (Subsingleton.elim _ _), Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
    change IsIso (QZ.map _)
    infer_instance

theorem twoAdic_iterA : ∀ (r : ℕ) (s t : ℤ) (h : s + r = t), 0 ≤ s →
    twoAdicRes.iterA r s t h = QZ.map ((2 ^ r : ℕ) • 𝟙 U)
  | 0, s, t, h, _ => by
    obtain rfl : t = s := by omega
    simp [TriangleTower.iterA]
    rfl
  | r + 1, s, t, h, hs => by
    rw [TriangleTower.iterA, twoAdic_iterA r (s + 1) t _ (by omega)]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    exact (QZ.map_comp ((2 ^ r : ℕ) • 𝟙 U) twoU).symm.trans (congrArg QZ.map (by
      show ((2 ^ r : ℕ) • 𝟙 U) ≫ (2 • 𝟙 U) = _
      rw [Preadditive.nsmul_comp, Category.id_comp, smul_smul, pow_succ]))

theorem U_end (h : U ⟶ U) : ∃ m : ℤ, h = m • 𝟙 U := by
  obtain ⟨m, hm⟩ := U0_end (h.f 0)
  refine ⟨m, ?_⟩
  ext i : 1
  by_cases hi : i = 0
  · subst hi; simpa using hm
  · exact (isZero_U_X i hi).eq_of_src _ _

theorem QZ_smul_eq_zero (m : ℤ) (h : QZ.map (m • 𝟙 U) = 0) : m = 0 := by
  have hom := HomotopyCategory.homotopyOfEq _ _ (h.trans (QZ.map_zero _ _).symm)
  have h0 := hom.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
    (isZero_U_X 1 (by omega)).eq_of_tgt (U.d 0 1) 0,
    (isZero_U_X (-1) (by omega)).eq_of_tgt (hom.hom 0 (-1)) 0] at h0
  simp only [zero_comp, HomologicalComplex.zero_f, add_zero] at h0
  exact U0_smul_eq_zero m (by simpa using h0)

/-- The stages `W_0 = C(2) = ℤ/2` (constant below `0`), `W_s = 0` (`s ≥ 1`). -/
def Wy : ℤ → KZ
  | .ofNat 0 => HZ
  | .ofNat (_ + 1) => 0
  | .negSucc _ => HZ

/-- The maps of the tower `W_•`: identities below `0`, zero above. -/
def Wa : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (Wy s₁ ⟶ Wy s₀)
  | .negSucc 0, .ofNat 0, _ => 𝟙 HZ
  | .negSucc (_ + 1), .negSucc _, _ => 𝟙 HZ
  | _, _, _ => 0

theorem isZero_Wy (s : ℕ) (h : 1 ≤ s) : IsZero (Wy s) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  exact isZero_zero _

/-- A triangle whose first map is an isomorphism and whose third object is zero is
distinguished. -/
theorem dist_of_isIso₁ (T : Triangle KZ) (h₁ : IsIso T.mor₁) (h₃ : IsZero T.obj₃) :
    T ∈ distTriang KZ := by
  refine isomorphic_distinguished _ (contractible_distinguished T.obj₁) _
    (Triangle.isoMk _ _ (Iso.refl _) (asIso T.mor₁).symm h₃.isoZero
      (by simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, contractibleTriangle_mor₁]
          exact (IsIso.hom_inv_id T.mor₁).trans (Category.comp_id _).symm)
      ((isZero_zero _).eq_of_tgt _ _) (h₃.eq_of_src _ _))

theorem whisker_unit (x : 𝟙_ KZ ⟶ 𝟙_ KZ) :
    x ▷ 𝟙_ KZ ≫ (λ_ (𝟙_ KZ)).hom = (λ_ (𝟙_ KZ)).hom ≫ x := by
  rw [unitors_equal]
  exact rightUnitor_naturality x

theorem hast_fac : (λ_ (𝟙_ KZ)).inv ≫ QZ.map twoU ▷ 𝟙_ KZ ≫ 𝟙 (𝟙_ KZ) ▷ 𝟙_ KZ ≫
    (λ_ (𝟙_ KZ)).hom = QZ.map twoU := by
  rw [id_whiskerRight]
  erw [Category.id_comp]
  rw [whisker_unit, Iso.inv_hom_id_assoc]

theorem hast_essential : (λ_ (𝟙_ KZ)).inv ≫ (λ_ (𝟙_ KZ ⊗ 𝟙_ KZ)).inv ≫
    etaZ ▷ (𝟙_ KZ ⊗ 𝟙_ KZ) ≠ 0 := by
  intro h
  apply etaZ_ne_zero
  have key : (λ_ (𝟙_ KZ)).inv ≫ (λ_ (𝟙_ KZ ⊗ 𝟙_ KZ)).inv ≫ etaZ ▷ (𝟙_ KZ ⊗ 𝟙_ KZ) ≫
      HZ ◁ (λ_ (𝟙_ KZ)).hom ≫ (ρ_ HZ).hom = etaZ := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality, ← leftUnitor_inv_naturality_assoc,
      Iso.inv_hom_id_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]
  rw [← key, reassoc_of% h, zero_comp]

theorem hast_maximal : ¬ ∃ g' : 𝟙_ KZ ⟶ 𝟙_ KZ ⊗ 𝟙_ KZ,
    g' ≫ QZ.map ((2 ^ 2 : ℕ) • 𝟙 U) ▷ 𝟙_ KZ ≫ 𝟙 (𝟙_ KZ) ▷ 𝟙_ KZ ≫ (λ_ (𝟙_ KZ)).hom =
      QZ.map twoU := by
  rintro ⟨g', hg'⟩
  rw [id_whiskerRight] at hg'
  erw [Category.id_comp] at hg'
  rw [whisker_unit] at hg'
  obtain ⟨h, hh⟩ := QZ.map_surjective (g' ≫ (λ_ (𝟙_ KZ)).hom)
  obtain ⟨m, rfl⟩ := U_end h
  rw [← Category.assoc, ← hh, ← QZ.map_comp] at hg'
  have : QZ.map ((4 * m - 2) • 𝟙 U) = 0 := by
    have e : (4 * m) • 𝟙 U = (m • 𝟙 U) ≫ ((2 ^ 2 : ℕ) • 𝟙 U) := by
      rw [Preadditive.comp_nsmul, Category.comp_id, ← natCast_zsmul, smul_smul]
      norm_num [mul_comm]
    rw [sub_smul, Functor.map_sub, sub_eq_zero, e, two_zsmul, ← two_nsmul]
    exact hg'
  have := QZ_smul_eq_zero _ this
  omega

theorem hast_dist0 : Triangle.mk ((λ_ (𝟙_ KZ)).inv ≫ QZ.map twoU ▷ 𝟙_ KZ)
    ((λ_ (𝟙_ KZ)).hom ≫ etaZ) (CochainComplex.mappingCone.triangleh twoU).mor₃ ∈ distTriang KZ :=
  isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished twoU) _
    (Triangle.isoMk _ _ (Iso.refl _) (λ_ _) (Iso.refl _)
      (by
        change ((λ_ (𝟙_ KZ)).inv ≫ QZ.map twoU ▷ 𝟙_ KZ) ≫ (λ_ (𝟙_ KZ)).hom = 𝟙 _ ≫ QZ.map twoU
        rw [Category.assoc, whisker_unit, Iso.inv_hom_id_assoc, Category.id_comp])
      (by
        change ((λ_ (𝟙_ KZ)).hom ≫ etaZ) ≫ 𝟙 HZ = (λ_ (𝟙_ KZ)).hom ≫ etaZ
        rw [Category.comp_id])
      (by
        erw [CategoryTheory.Functor.map_id, Category.comp_id]))

theorem hast_comm : QZ.map twoU ▷ 𝟙_ KZ ≫ (λ_ (𝟙_ KZ)).hom ≫ etaZ = 0 := by
  have : (2 • 𝟙 (𝟙_ KZ)) ≫ etaZ = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp, etaZ_two]
  rw [reassoc_of% whisker_unit, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  erw [this, comp_zero]

theorem hast_base : ((λ_ (𝟙_ KZ)).hom ≫ etaZ) ≫ 𝟙 HZ =
    𝟙 (𝟙_ KZ) ▷ 𝟙_ KZ ≫ (λ_ (𝟙_ KZ)).hom ≫ etaZ := by
  rw [id_whiskerRight, Category.comp_id]
  erw [Category.id_comp]

/-- The *hastened Adams tower* of `f = 2 : 𝕊 → 𝕊` in `K(ℤ)` over the `2`-adic resolution `S_•` of
`𝕊 = ℤ`: `f = α g` with `g = 1 : 𝕊 → S_1 ∧ 𝕊`, so `e = σ(2) = 1` (`2` is not `4 g'`), and
`W_0 = C(2) = ℤ/2`, `W_1 = C(g) = 0`, `W_s ≅ S_{s-1} ∧ W_1` (`s ≥ 1`). -/
def hastenedTowerTwo : HastenedAdamsTower (CochainComplex.mappingCone.triangleh twoU).mor₁
    (CochainComplex.mappingCone.triangleh twoU).mor₂
    (CochainComplex.mappingCone.triangleh twoU).mor₃ twoAdicRes where
  toTriangleTower := coneTower Wy Wa
  cofiber_dist := HomotopyCategory.mappingCone_triangleh_distinguished twoU
  base := Iso.refl _
  isIso_of_neg s₀ s₁ h hs := by
    rcases s₀ with m | (_ | m)
    · exact absurd hs (not_lt.2 (Int.natCast_nonneg m))
    · obtain rfl : s₁ = Int.ofNat 0 := by rw [← h]; rfl
      exact (inferInstance : IsIso (𝟙 HZ))
    · obtain rfl : s₁ = Int.negSucc m := by rw [← h]; rfl
      exact (inferInstance : IsIso (𝟙 HZ))
  e := 1
  lift := (λ_ (𝟙_ KZ)).inv
  fac := by
    rw [twoAdic_iterA 1 0 _ _ le_rfl]
    exact hast_fac
  essential := hast_essential
  maximal := by
    rw [twoAdic_iterA 2 0 _ _ le_rfl]
    exact hast_maximal
  upper₂ s _ := match s with
    | 0 => (λ_ _).hom ≫ etaZ
    | _ + 1 => 0
  upper₃ s _ := match s with
    | 0 => (CochainComplex.mappingCone.triangleh twoU).mor₃
    | _ + 1 => 0
  upper_dist s hs := by
    rcases Nat.lt_or_ge s 1 with hs' | hs'
    · obtain rfl : s = 0 := by omega
      rw [twoAdic_iterA (1 - 0) ((0 : ℕ) : ℤ) _ _ (by omega)]
      exact hast_dist0
    · obtain rfl : s = 1 := by omega
      apply dist_of_isIso₁
      · rw [twoAdic_iterA (1 - 1) ((1 : ℕ) : ℤ) _ _ (by omega)]
        change IsIso ((λ_ (𝟙_ KZ)).inv ≫ QZ.map ((2 ^ 0 : ℕ) • 𝟙 U) ▷ 𝟙_ KZ)
        rw [pow_zero, one_smul, CategoryTheory.Functor.map_id, id_whiskerRight]
        infer_instance
      · exact isZero_zero _
  upper₂_comm s hs := by
    obtain rfl : s = 0 := by omega
    exact zero_comp.trans hast_comm.symm
  upper₃_comm s hs := (isZero_Wy (s + 1) (by omega)).eq_of_src _ _
  upper₂_base := hast_base
  lower s hs := (isZero_Wy s hs).iso ((isZero_Wy 1 le_rfl).of_iso (λ_ _))
  lower_comm s hs := (isZero_Wy (s + 1) (by omega)).eq_of_src _ _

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

instance (K L : CZ) : HomologicalComplex.HasMapBifunctor K L (curriedTensor VZ)
    (ComplexShape.up ℤ) := fun _ => inferInstance

/-- `X ⊗ -` on cochain complexes commutes with shifts (`mapBifunctorShift₂Iso`). -/
instance commShiftTensorLeftCZ (X : CZ) : (tensorLeft X ⋙ QZ).CommShift ℤ :=
  have : (tensorLeft X).CommShift ℤ :=
    inferInstanceAs (((curriedTensor VZ).map₂CochainComplex.obj X).CommShift ℤ)
  inferInstance

/-- `- ⊗ Y` on cochain complexes commutes with shifts (`mapBifunctorShift₁Iso`). -/
instance commShiftTensorRightCZ (Y : CZ) : (tensorRight Y ⋙ QZ).CommShift ℤ :=
  have : (tensorRight Y).CommShift ℤ :=
    inferInstanceAs (((curriedTensor VZ).map₂CochainComplex.flip.obj Y).CommShift ℤ)
  inferInstance

/-- `QZ` as the functor to the localized monoidal category. -/
abbrev LMZ : CZ ⥤ LocalizedMonoidal QZ WZ (Iso.refl (QZ.obj (𝟙_ CZ))) :=
  Localization.Monoidal.toMonoidalCategory QZ WZ (Iso.refl _)

/-- `X ⊗ -` on `K(ℤ)` commutes with shifts, by localization. -/
instance commShiftTensorLeftKZ (X : KZ) : (tensorLeft X).CommShift ℤ :=
  haveI : Localization.Lifting QZ WZ (tensorLeft X.as ⋙ QZ) (tensorLeft X) :=
    inferInstanceAs (Localization.Lifting LMZ WZ (tensorLeft X.as ⋙ LMZ)
      ((Localization.Monoidal.tensorBifunctor QZ WZ (Iso.refl _)).obj (LMZ.obj X.as)))
  Functor.commShiftOfLocalization QZ WZ ℤ (tensorLeft X.as ⋙ QZ) (tensorLeft X)

/-- `- ⊗ Y` on `K(ℤ)` commutes with shifts, by localization. -/
instance commShiftTensorRightKZ (Y : KZ) : (tensorRight Y).CommShift ℤ :=
  haveI : Localization.Lifting QZ WZ (tensorRight Y.as ⋙ QZ) (tensorRight Y) :=
    inferInstanceAs (Localization.Lifting LMZ WZ (tensorRight Y.as ⋙ LMZ)
      ((Localization.Monoidal.tensorBifunctor QZ WZ (Iso.refl _)).flip.obj (LMZ.obj Y.as)))
  Functor.commShiftOfLocalization QZ WZ ℤ (tensorRight Y.as ⋙ QZ) (tensorRight Y)

/-- `0 ▷ Y = 0` for cochain complexes. -/
theorem zero_whiskerRight_CZ (X Y : CZ) : (0 : X ⟶ X) ▷ Y = 0 := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  change HomologicalComplex.ιMapBifunctor X Y (curriedTensor VZ) _ i₁ i₂ n h ≫
    (HomologicalComplex.mapBifunctorMap (0 : X ⟶ X) (𝟙 Y) (curriedTensor VZ) _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

/-- In `K(ℤ)`, `0 ⊗ B` is zero. -/
theorem isZero_tensorKZ_left (A B : KZ) (hA : IsZero A) : IsZero (A ⊗ B) := by
  have h1 : Homotopy (𝟙 A.as) 0 := HomotopyCategory.homotopyOfEq _ _ (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hA.eq_of_src _ _)
  have h2 : Homotopy (𝟙 (A.as ⊗ B.as)) 0 :=
    (Homotopy.ofEq (id_whiskerRight A.as B.as).symm).trans
      (((HomologicalComplex.mapBifunctorMapHomotopy₁ h1 (𝟙 B.as)
        (curriedTensor VZ) (ComplexShape.up ℤ)) :).trans
        (Homotopy.ofEq (zero_whiskerRight_CZ A.as B.as)))
  have h3 : IsZero (QZ.obj (A.as ⊗ B.as)) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
      HomotopyCategory.eq_of_homotopy _ _ h2, CategoryTheory.Functor.map_zero]
  exact h3.of_iso (μZ A.as B.as)

/-- In `K(ℤ)`, `A ⊗ 0` is zero. -/
theorem isZero_tensorKZ_right (A B : KZ) (hB : IsZero B) : IsZero (A ⊗ B) :=
  (isZero_tensorKZ_left B A hB).of_iso (β_ A B)

/-- The one-step tower `Y_s = X` (`s ≤ 0`), `Y_s = 0` (`s > 0`). -/
def Ys (X : KZ) (s : ℤ) : KZ := if s ≤ 0 then X else 0

theorem Ys_of_le (X : KZ) {s : ℤ} (h : s ≤ 0) : Ys X s = X := if_pos h

theorem isZero_Ys (X : KZ) {s : ℤ} (h : 0 < s) : IsZero (Ys X s) := by
  rw [Ys, if_neg (by omega)]
  exact isZero_zero _

/-- The maps of the one-step tower. -/
def aYs (X : KZ) (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) : Ys X s₁ ⟶ Ys X s₀ :=
  if hs : s₀ < 0 then eqToHom ((Ys_of_le X (by omega)).trans (Ys_of_le X hs.le).symm) else 0

/-- The tower of triangles of the one-step tower. -/
abbrev oneStep (X : KZ) : TriangleTower KZ := coneTower (Ys X) (aYs X)

theorem isZero_oneStep_K (X : KZ) (n : ℤ) (hn : n ≠ 0) : IsZero ((oneStep X).K n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · refine (Triangle.isZero₃_iff_isIso₁ _ ((oneStep X).distinguished n (n + 1) rfl)).2 ?_
    change IsIso (aYs X n (n + 1) rfl)
    rw [aYs, dif_pos h]
    infer_instance
  · exact Triangle.isZero₃_of_isZero₁₂ _ ((oneStep X).distinguished n (n + 1) rfl)
      (isZero_Ys X (by omega)) (isZero_Ys X h)

/-- `b : Y_0 = X → K_0`, an isomorphism. -/
def b0 (X : KZ) : X ⟶ (oneStep X).K 0 := (oneStep X).b 0

instance isIso_b0 (X : KZ) : IsIso (b0 X) :=
  (Triangle.isZero₁_iff_isIso₂ _ ((oneStep X).distinguished 0 1 rfl)).1 (isZero_Ys X one_pos)

theorem unit_retract {X K : KZ} (e : X ⟶ K) [IsIso e] (q : HZ ⊗ X ⟶ X)
    (hq : (λ_ X).inv ≫ etaZ ▷ X ≫ q = 𝟙 X) :
    (λ_ K).inv ≫ etaZ ▷ K ≫ HZ ◁ inv e ≫ q ≫ e = 𝟙 K := by
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, reassoc_of% hq,
    IsIso.inv_hom_id]

theorem pi_zero_HZ (f : 𝟙_ KZ ⟶ HZ) : ∃ m : ℕ, f = m • etaZ := by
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

/-- The mod `2` Adams resolution `X ← 0 ← 0 ← ⋯` over `H = HF₂` of an `HF₂`-module `X`
(`q : H ∧ X → X` a retraction of the unit): `X` is already `H`-injective. -/
def modRes (X : KZ) (q : HZ ⊗ X ⟶ X) (hq : (λ_ X).inv ≫ etaZ ▷ X ≫ q = 𝟙 X) :
    AdamsResolution 2 HZ X where
  toTriangleTower := oneStep X
  unitH := etaZ
  homotopy_H := homotopy_H_Z
  pi_zero_H := pi_zero_HZ
  p_smul_unitH := etaZ_two
  unitH_ne_zero := etaZ_ne_zero
  base := Iso.refl X
  isIso_of_neg s₀ s₁ h hs := by
    change IsIso (aYs X s₀ s₁ h)
    rw [aYs, dif_pos hs]
    infer_instance
  injective s hs := by
    rcases hs.lt_or_eq with hs | rfl
    · exact ⟨0, (isZero_oneStep_K X s hs.ne').eq_of_src _ _⟩
    · exact ⟨HZ ◁ inv (b0 X) ≫ q ≫ b0 X, unit_retract (b0 X) q hq⟩
  monic s hs n f hf := by
    rcases hs.lt_or_eq with hs | rfl
    · exact ((shiftFunctor KZ n).map_isZero
        (isZero_tensorKZ_right _ _ (isZero_Ys X hs))).eq_of_tgt _ _
    · have : IsIso ((oneStep X).b 0) := isIso_b0 X
      exact (cancel_mono _).1 (hf.trans zero_comp.symm)

/-- `K_n → X`, the inverse of `X = Y_0 ≅ K_0` in degree `0`, zero elsewhere. -/
def kTo (X : KZ) (n : ℤ) : (oneStep X).K n ⟶ X :=
  if h : n = 0 then eqToHom (congrArg (oneStep X).K h) ≫ inv (b0 X) else 0

/-- `X → K_n`, `X = Y_0 ≅ K_0` in degree `0`, zero elsewhere. -/
def toK (X : KZ) (n : ℤ) : X ⟶ (oneStep X).K n :=
  if h : n = 0 then b0 X ≫ eqToHom (congrArg (oneStep X).K h.symm) else 0

instance isIso_kTo_zero (X : KZ) : IsIso (kTo X 0) := by
  rw [kTo, dif_pos rfl]
  infer_instance

instance isIso_toK_zero (X : KZ) : IsIso (toK X 0) := by
  rw [toK, dif_pos rfl]
  infer_instance

theorem b_kTo (X : KZ) : b0 X ≫ kTo X 0 = 𝟙 X := by
  rw [kTo, dif_pos rfl, eqToHom_refl, Category.id_comp, IsIso.hom_inv_id]

theorem toK_eq (X : KZ) : toK X 0 = b0 X := by
  rw [toK, dif_pos rfl, eqToHom_refl, Category.comp_id]

theorem toK_kTo (X : KZ) : toK X 0 ≫ kTo X 0 = 𝟙 X := by
  rw [toK_eq]
  exact b_kTo X

/-- The tower map `Y_s(X) → Y_s(X')` induced by `f : X → X'`. -/
def mapYs {X X' : KZ} (f : X ⟶ X') (s : ℤ) : Ys X s ⟶ Ys X' s :=
  if h : s ≤ 0 then eqToHom (Ys_of_le X h) ≫ f ≫ eqToHom (Ys_of_le X' h).symm else 0

theorem mapYs_comm {X X' : KZ} (f : X ⟶ X') (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) :
    aYs X s₀ s₁ h ≫ mapYs f s₀ = mapYs f s₁ ≫ aYs X' s₀ s₁ h := by
  by_cases hs : s₀ < 0
  · rw [aYs, aYs, dif_pos hs, dif_pos hs, mapYs, mapYs, dif_pos (by omega), dif_pos (by omega)]
    simp
  · rw [aYs, aYs, dif_neg hs, dif_neg hs, zero_comp, comp_zero]

theorem mapYs_zero {X X' : KZ} (f : X ⟶ X') : mapYs f 0 = f := by
  rw [mapYs, dif_pos le_rfl]
  show 𝟙 X ≫ f ≫ 𝟙 X' = f
  simp

instance isIso_kTo_natCast_zero (X : KZ) : IsIso (kTo X ((0 : ℕ) : ℤ)) := by
  rw [kTo, dif_pos (show ((0 : ℕ) : ℤ) = 0 from rfl)]
  infer_instance

theorem cell_twist_zero (X : KZ) :
    ((kTo X ((0 : ℕ) : ℤ) ⊗ₘ kTo X ((0 : ℕ) : ℤ)) ≫ toK (X ⊗ X) 0) ≫ kTo (X ⊗ X) 0 ≫
      (β_ X X).hom ≫ toK (X ⊗ X) 0 =
    (β_ _ _).hom ≫ (kTo X ((0 : ℕ) : ℤ) ⊗ₘ kTo X ((0 : ℕ) : ℤ)) ≫ toK (X ⊗ X) 0 := by
  rw [Category.assoc, reassoc_of% (toK_kTo (X ⊗ X)), BraidedCategory.braiding_naturality_assoc]

/-- The `HF₂`-module structure `H ∧ (H ∧ H) → H ∧ H` (multiplication on the left factor). -/
abbrev qHH : HZ ⊗ (HZ ⊗ HZ) ⟶ HZ ⊗ HZ := (α_ HZ HZ HZ).inv ≫ qK ▷ HZ

theorem qHH_unit : (λ_ (HZ ⊗ HZ)).inv ≫ etaZ ▷ (HZ ⊗ HZ) ≫ qHH = 𝟙 _ := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, leftUnitor_tensor_inv,
    Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, qK_left, id_whiskerRight]

/-- The mod `2` Adams resolution `HF₂ ← 0 ← ⋯` of `HF₂` (the Moore complex `ℤ/2`) in `K(ℤ)`. -/
abbrev resH : AdamsResolution 2 HZ HZ := modRes HZ qK qK_left

/-- The mod `2` Adams resolution `HF₂ ∧ HF₂ ← 0 ← ⋯` of `HF₂ ∧ HF₂ = ℤ/2 ⊗ ℤ/2` in `K(ℤ)`. -/
abbrev resHH : AdamsResolution 2 HZ (HZ ⊗ HZ) := modRes (HZ ⊗ HZ) qHH qHH_unit

/-- The *smash square* `(Y ∧ Y)_•` for the homotopy commutative ring spectrum `Y = HF₂` (the mod
`2` Moore complex `ℤ/2 = cone(2)` in `K(ℤ)`, `φ = qK` its multiplication) over `H = HF₂`: the
Adams resolution `HF₂ ∧ HF₂ ← 0 ← ⋯` of `Y ∧ Y = ℤ/2 ⊗ ℤ/2 ≃ ℤ/2 ⊕ ℤ/2[1]` (`H ∧ H`, the dual
Steenrod algebra of this carrier) with `(Y ∧ Y)_{0,1} = Y_{0,1} ∧ Y_{0,1}`, the lift of `φ`, and
the lift of the Koszul-signed twist `τ`. The resolution `Y_•` of `Y = H` has one stage, so
`F_* ⊗ F_*` is concentrated in filtration `0`.
Catalogue: ht-con-adams-resolution-of-y-y-realizing-the-tensor-square-resoluti. -/
def smashSquareHF2 : resH.SmashSquare qK where
  res := resHH
  cell s q := (kTo HZ q.1.1 ⊗ₘ kTo HZ q.1.2) ≫ toK (HZ ⊗ HZ) s
  isCoproduct s := by
    by_cases hs : s = 0
    · subst hs
      let q₀ : {q : ℕ × ℕ // (q.1 + q.2 : ℤ) = 0} := ⟨(0, 0), rfl⟩
      have hq : ∀ q, q = q₀ := by
        rintro ⟨⟨a, b⟩, h⟩
        have h' : (a : ℤ) + b = 0 := h
        obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        rfl
      have hi : IsIso ((kTo HZ ((0 : ℕ) : ℤ) ⊗ₘ kTo HZ ((0 : ℕ) : ℤ)) ≫ toK (HZ ⊗ HZ) 0) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _
          (MonoidalCategory.tensor_isIso _ _) (isIso_toK_zero (HZ ⊗ HZ))
      let E := asIso ((kTo HZ ((0 : ℕ) : ℤ) ⊗ₘ kTo HZ ((0 : ℕ) : ℤ)) ≫ toK (HZ ⊗ HZ) 0)
      refine Cofan.IsColimit.mk _ (fun t => E.inv ≫ t.inj q₀) (fun t q => ?_) (fun t m hm => ?_)
      · obtain rfl := hq q
        exact E.hom_inv_id_assoc _
      · rw [← hm q₀]
        exact (E.inv_hom_id_assoc _).symm
    · refine Cofan.IsColimit.mk _ (fun _ => 0) (fun t q => ?_) (fun t m _ => ?_)
      · have : IsZero (resH.K q.1.1 ⊗ resH.K q.1.2) := by
          obtain ⟨⟨a, b⟩, h⟩ := q
          have h' : (a : ℤ) + b = s := h
          by_cases ha : a = 0
          · exact isZero_tensorKZ_right _ _ (isZero_oneStep_K _ _ (by simp; omega))
          · exact isZero_tensorKZ_left _ _ (isZero_oneStep_K _ _ (by simp; omega))
        exact this.eq_of_src _ _
      · exact (isZero_oneStep_K _ s hs).eq_of_src _ _
  mul s := mapYs qK s
  mul_comm s₀ s₁ h := mapYs_comm _ s₀ s₁ h
  mul_base := (Category.id_comp _).trans ((Category.comp_id _).trans (mapYs_zero _))
  twist s := mapYs (β_ HZ HZ).hom s
  twist_comm s₀ s₁ h := mapYs_comm _ s₀ s₁ h
  twist_base := (Category.id_comp _).trans ((Category.comp_id _).trans (mapYs_zero _))
  twistK s := kTo (HZ ⊗ HZ) s ≫ (β_ HZ HZ).hom ≫ toK (HZ ⊗ HZ) s
  twistK_b s := by
    by_cases hs : s = 0
    · subst hs
      change b0 (HZ ⊗ HZ) ≫ kTo (HZ ⊗ HZ) 0 ≫ (β_ HZ HZ).hom ≫ toK (HZ ⊗ HZ) 0 =
        mapYs (β_ HZ HZ).hom 0 ≫ b0 (HZ ⊗ HZ)
      rw [mapYs_zero, toK_eq, reassoc_of% (b_kTo (HZ ⊗ HZ))]
      rfl
    · exact (isZero_oneStep_K _ s hs).eq_of_tgt _ _
  twistK_c s₀ s₁ h := by
    by_cases hs : s₀ < 0
    · exact (isZero_oneStep_K _ s₀ (by omega)).eq_of_src _ _
    · exact ((shiftFunctor KZ (1 : ℤ)).map_isZero (isZero_Ys _ (by omega))).eq_of_tgt _ _
  cell_d s q := ((shiftFunctor KZ (1 : ℤ)).map_isZero
    (isZero_oneStep_K _ (s + 1) (by have := q.2; omega))).eq_of_tgt _ _
  cell_twistK s q := by
    obtain ⟨⟨a, b⟩, h⟩ := q
    by_cases hs : s = 0
    · have h' : (a : ℤ) + b = s := h
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      subst hs
      simp only [mul_zero, pow_zero, one_smul]
      exact cell_twist_zero HZ
    · exact (isZero_oneStep_K _ s hs).eq_of_tgt _ _

end HT.Witnesses.AlgebraicTopology.AdamsSpectralSequence.Delayed
