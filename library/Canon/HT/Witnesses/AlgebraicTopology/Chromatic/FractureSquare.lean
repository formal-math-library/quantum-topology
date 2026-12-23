import Canon.AlgebraicTopology.Chromatic.FractureSquare
import Canon.AlgebraicTopology.Chromatic.FractureSquare.Sanity
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.SimpleModule.Basic

open CategoryTheory Limits MonoidalCategory Pretriangulated ZeroObject

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Chromatic.FractureSquare

/-- `ℚ`-vector spaces. -/
abbrev V : Type 1 := ModuleCat.{0} ℚ

/-- Cochain complexes of `ℚ`-vector spaces. -/
abbrev Ch : Type 1 := CochainComplex V ℤ

instance preservesColimits_tensor_flip (Z : V) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor V).flip.obj Z) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Z)

instance (X₁ X₂ : GradedObject ℤ V) : GradedObject.HasTensor X₁ X₂ := fun _ => inferInstance

/-- `K(ℚ)`, cochain complexes of `ℚ`-vector spaces up to homotopy. -/
abbrev KR : Type 1 := HomotopyCategory V (ComplexShape.up ℤ)

/-- The quotient functor `Ch(ℚ) → K(ℚ)`. -/
abbrev Q : Ch ⥤ KR := HomotopyCategory.quotient _ _

/-- Homotopy equivalences of complexes of `ℚ`-vector spaces. -/
abbrev hEq : MorphismProperty Ch := HomologicalComplex.homotopyEquivalences _ _

/-- Left whiskering by a complex preserves homotopies. -/
def whiskerLeftHomotopy (K : Ch) {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) :
    Homotopy (K ◁ f) (K ◁ g) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _

/-- Right whiskering by a complex preserves homotopies. -/
def whiskerRightHomotopy {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) (K : Ch) :
    Homotopy (f ▷ K) (g ▷ K) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) _ _

/-- Homotopy equivalences are stable under tensoring with a complex. -/
instance : hEq.IsMonoidal where
  whiskerLeft K _ _ g := by
    rintro ⟨e, rfl⟩
    exact ⟨{ hom := K ◁ e.hom
             inv := K ◁ e.inv
             homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyHomInvId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _)))
             homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyInvHomId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _))) }, rfl⟩
  whiskerRight _ := by
    rintro ⟨e, rfl⟩ K
    exact ⟨{ hom := e.hom ▷ K
             inv := e.inv ▷ K
             homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyHomInvId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _)))
             homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyInvHomId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _))) }, rfl⟩

instance : Q.IsLocalization hEq :=
  (ComplexShape.up ℤ).quotient_isLocalization (fun j => ⟨j - 1, by simp⟩) V

/-- The tensor product of complexes over `ℚ` descended to `K(ℚ)`, unit `ℚ[0]`. -/
instance monoidalKR : MonoidalCategory KR :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))))

/-- A generalized inverse of a linear map of `ℚ`-vector spaces. -/
theorem exists_genInverse {A B : V} (f : A ⟶ B) : ∃ σ : B ⟶ A, f ≫ σ ≫ f = f := by
  obtain ⟨r, hr⟩ := f.hom.rangeRestrict.exists_rightInverse_of_surjective f.hom.range_rangeRestrict
  obtain ⟨l, hl⟩ := f.hom.range.subtype.exists_leftInverse_of_injective f.hom.range.ker_subtype
  refine ⟨ModuleCat.ofHom (r ∘ₗ l), ?_⟩
  ext a
  have h1 : l (f.hom a) = f.hom.rangeRestrict a :=
    congrArg (fun φ => φ (f.hom.rangeRestrict a)) hl
  have h2 : f.hom.rangeRestrict (r (f.hom.rangeRestrict a)) = f.hom.rangeRestrict a :=
    congrArg (fun φ => φ (f.hom.rangeRestrict a)) hr
  have h3 := congrArg Subtype.val h2
  simp only [LinearMap.codRestrict_apply] at h3
  simp [h1, h3]

/-- If `P` is idempotent and `E = 1 - P - M + MP` satisfies `EP = E`, then
`M(1 - P) + P = 1`. -/
theorem contraction_identity {A : V} (P M : A ⟶ A) (hPP : P ≫ P = P)
    (hE : (𝟙 A - P - M + M ≫ P) ≫ P = 𝟙 A - P - M + M ≫ P) : M ≫ (𝟙 A - P) + P = 𝟙 A := by
  have h : 𝟙 A - P - M + M ≫ P = 0 := by
    rw [← hE]
    simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.id_comp, Category.assoc, hPP]
    abel
  have e : M ≫ (𝟙 A - P) + P - 𝟙 A = -(𝟙 A - P - M + M ≫ P) := by
    rw [Preadditive.comp_sub, Category.comp_id]
    abel
  rw [← sub_eq_zero, e, h, neg_zero]

open CochainComplex.HomComplex in
/-- A cycle of `W` is a boundary when every map `S⁰ → W⟦q⟧` of `K(ℚ)` vanishes. -/
theorem exists_boundary (W : Ch) (hW : ∀ (q : ℤ) (g : 𝟙_ KR ⟶ (Q.obj W)⟦q⟧), g = 0) (q : ℤ)
    (v : W.X q) (hv : (W.d q (q + 1)).hom v = 0) :
    ∃ y : W.X (q - 1), (W.d (q - 1) q).hom y = v := by
  let x : 𝟙_ V ⟶ W.X q := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v)
  have hx : x ≫ W.d q (q + 1) = 0 := by
    ext
    simp [x, hv]
  let α := Cocycle.fromSingleMk x (zero_add q) (q + 1) rfl hx
  have h0 : CohomologyClass.toHom (CohomologyClass.mk α) = 0 := by
    rw [← cancel_mono ((Q.commShiftIso q).hom.app W), zero_comp]
    exact hW q _
  rw [CohomologyClass.toHom_mk_eq_zero_iff,
    Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (q - 1) (by omega)] at h0
  obtain ⟨g, hg⟩ := h0
  refine ⟨g.hom 1, ?_⟩
  have := congrArg (fun φ => φ.hom (1 : ℚ)) hg
  exact this.trans (one_smul ℚ v)

/-- An exact complex of `ℚ`-vector spaces is contractible: it is zero in `K(ℚ)`. -/
theorem isZero_of_exact (W : Ch) (hW : ∀ (q : ℤ) (v : W.X q), (W.d q (q + 1)).hom v = 0 →
    ∃ y : W.X (q - 1), (W.d (q - 1) q).hom y = v) : IsZero (Q.obj W) := by
  choose σ hσ using fun a b => exists_genInverse (W.d a b)
  let h : ∀ i j, (ComplexShape.up ℤ).Rel j i → (W.X i ⟶ W.X j) := fun i j _ =>
    σ j i ≫ (𝟙 _ - σ (j - 1) j ≫ W.d (j - 1) j)
  have ex : ∀ (i : ℤ) (g : W.X i ⟶ W.X i), g ≫ W.d i (i + 1) = 0 →
      g ≫ σ (i - 1) i ≫ W.d (i - 1) i = g := by
    intro i g hg
    ext v
    obtain ⟨y, hy⟩ := hW i (g.hom v) (by simpa using congrArg (fun φ => φ.hom v) hg)
    have := congrArg (fun φ => φ.hom y) (hσ (i - 1) i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ← hy]
    exact this
  have key : ∀ i, (Homotopy.nullHomotopicMap' h).f i = 𝟙 _ := by
    intro i
    rw [Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp)]
    have hP : (σ (i - 1) i ≫ (𝟙 _ - σ (i - 1 - 1) (i - 1) ≫ W.d (i - 1 - 1) (i - 1))) ≫
        W.d (i - 1) i = σ (i - 1) i ≫ W.d (i - 1) i := by
      simp [Preadditive.sub_comp, Preadditive.comp_sub]
    rw [hP, ← Category.assoc]
    refine contraction_identity _ _ ?_ (ex i _ ?_)
    · simp only [Category.assoc]
      rw [hσ (i - 1) i]
    · simp [Preadditive.sub_comp, Preadditive.add_comp, hσ]
  rw [HomotopyCategory.isZero_quotient_obj_iff]
  exact ⟨(Homotopy.ofEq (by ext i : 1; exact (key i).symm)).trans (Homotopy.nullHomotopy' h)⟩

/-- The comparison `Q X ⊗ Q Y ≅ Q (X ⊗ Y)`. -/
abbrev μQ (X Y : Ch) : Q.obj X ⊗ Q.obj Y ≅ Q.obj (X ⊗ Y) :=
  Localization.Monoidal.μ Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) X Y

/-- The summand inclusion `K^i ⊗ L^j → (K ⊗ L)^n`. -/
abbrev ι2 (K L : Ch) (i j n : ℤ) (h : i + j = n) : K.X i ⊗ L.X j ⟶ (K ⊗ L).X n :=
  HomologicalComplex.ιMapBifunctor K L (curriedTensor V) (ComplexShape.up ℤ) i j n h

@[reassoc]
theorem ι_whiskerRight {K K' : Ch} (f : K ⟶ K') (L : Ch) (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (f ▷ L).f n = (f.f i ▷ L.X j) ≫ ι2 K' L i j n h := by
  change ι2 K L i j n h ≫ (HomologicalComplex.mapBifunctorMap f (𝟙 L) _ _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

@[reassoc]
theorem ι_whiskerLeft (K : Ch) {L L' : Ch} (g : L ⟶ L') (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (K ◁ g).f n = (K.X i ◁ g.f j) ≫ ι2 K L' i j n h := by
  change ι2 K L i j n h ≫ (HomologicalComplex.mapBifunctorMap (𝟙 K) g _ _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

instance monoidalPreadditiveCh : MonoidalPreadditive Ch where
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

theorem wr_Q {X₁ X₂ : Ch} (f : X₁ ⟶ X₂) (Y : Ch) :
    Q.map f ▷ Q.obj Y = (μQ X₁ Y).hom ≫ Q.map (f ▷ Y) ≫ (μQ X₂ Y).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Localization.Monoidal.μ_natural_left Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) f Y

theorem wl_Q (X : Ch) {Y₁ Y₂ : Ch} (g : Y₁ ⟶ Y₂) :
    Q.obj X ◁ Q.map g = (μQ X Y₁).hom ≫ Q.map (X ◁ g) ≫ (μQ X Y₂).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Localization.Monoidal.μ_natural_right Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) X g

/-- `K(ℚ)` is monoidal preadditive: the tensor product is additive in each variable. -/
instance monoidalPreadditiveKR : MonoidalPreadditive KR where
  whiskerLeft_zero {X Y Z} := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    change Q.obj X ◁ (0 : Q.obj Y ⟶ Q.obj Z) = 0
    rw [← Q.map_zero, wl_Q, MonoidalPreadditive.whiskerLeft_zero, Q.map_zero, zero_comp,
      comp_zero]
  zero_whiskerRight {X Y Z} := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    change (0 : Q.obj Y ⟶ Q.obj Z) ▷ Q.obj X = 0
    rw [← Q.map_zero, wr_Q, MonoidalPreadditive.zero_whiskerRight, Q.map_zero, zero_comp,
      comp_zero]
  whiskerLeft_add {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from f)
    obtain ⟨g, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from g)
    change Q.obj X ◁ (Q.map f + Q.map g) = Q.obj X ◁ Q.map f + Q.obj X ◁ Q.map g
    rw [← Q.map_add, wl_Q, wl_Q, wl_Q, MonoidalPreadditive.whiskerLeft_add, Q.map_add,
      Preadditive.add_comp, Preadditive.comp_add]
  add_whiskerRight {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from f)
    obtain ⟨g, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from g)
    change (Q.map f + Q.map g) ▷ Q.obj X = Q.map f ▷ Q.obj X + Q.map g ▷ Q.obj X
    rw [← Q.map_add, wr_Q, wr_Q, wr_Q, MonoidalPreadditive.add_whiskerRight, Q.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

/-- `H⁰ : K(ℚ) ⥤ Mod(ℚ)`, degree-`0` cohomology. -/
abbrev homology0 : KR ⥤ V :=
  HomotopyCategory.homologyFunctor V (ComplexShape.up ℤ) 0

/-- `H⁰(M[0]) ≅ M`, naturally in `M`. -/
def heartHomologyIso :
    (HomologicalComplex.single V (ComplexShape.up ℤ) 0 ⋙ Q) ⋙ homology0 ≅ 𝟭 _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (HomotopyCategory.homologyFunctorFactors _ _ 0) ≪≫
      HomologicalComplex.homologyFunctorSingleIso _ _ _

/-- The sphere `S⁰ = ℚ[0]` of `K(ℚ)` is not zero: its `H⁰` is `ℚ`. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ KR) := by
  intro h
  have h₁ : IsZero (homology0.obj (Q.obj ((HomologicalComplex.single V _ 0).obj (𝟙_ V)))) :=
    homology0.map_isZero h
  have h₂ : IsZero (𝟙_ V) := h₁.of_iso (heartHomologyIso.app (𝟙_ V)).symm
  rw [ModuleCat.isZero_iff_subsingleton] at h₂
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- If `π_*(S⁰ ⊗ W) = 0` then every map `S⁰ → W⟦q⟧` vanishes. -/
theorem hom_eq_zero_of_acyclic (W : KR)
    (hW : ∀ (k : ℤ) (f : (𝟙_ KR)⟦k⟧ ⟶ 𝟙_ KR ⊗ W), f = 0) (q : ℤ) (g : 𝟙_ KR ⟶ W⟦q⟧) :
    g = 0 := by
  apply (shiftFunctor KR (-q)).map_injective
  rw [Functor.map_zero, ← cancel_mono
    ((shiftFunctorCompIsoId KR q (-q) (add_neg_cancel q)).hom.app W ≫ (λ_ W).inv), zero_comp]
  exact hW (-q) _

/-- An object `W` of `K(ℚ)` with `π_*(S⁰ ⊗ W) = 0` is zero. -/
theorem isZero_of_acyclic (W : KR) (hW : ∀ (k : ℤ) (f : (𝟙_ KR)⟦k⟧ ⟶ 𝟙_ KR ⊗ W), f = 0) :
    IsZero W := by
  obtain ⟨W', rfl⟩ : ∃ W', Q.obj W' = W := ⟨W.as, rfl⟩
  exact isZero_of_exact W' (exists_boundary W' (hom_eq_zero_of_acyclic _ hW))

/-- The rational Morava `K`-theories: `K(0)_ℚ = HQ = S⁰_ℚ` and `K(n)_ℚ = K(n) ∧ HQ = 0` for
`n ≥ 1`. -/
def moravaK : ℕ → KR
  | 0 => 𝟙_ KR
  | _ + 1 => 0

theorem moravaK_succ (n : ℕ) : moravaK (n + 1) = 0 := rfl

/-- Rationally every object is `L_n`-local for `n ≥ 0`. -/
theorem chromaticLocal_moravaK (n : ℤ) (hn : 0 ≤ n) (Y : KR) : chromaticLocal moravaK n Y :=
  fun W _ hW => (isZero_of_acyclic W (hW 0 (by omega))).eq_of_src _ _

/-- Rationally every object is `K(0)`-local. -/
theorem moravaLocal_moravaK_zero (Y : KR) : moravaLocal moravaK 0 Y :=
  fun W _ hW => (isZero_of_acyclic W hW).eq_of_src _ _

/-- Rationally only the zero objects are `K(n+1)`-local. -/
theorem moravaLocal_moravaK_succ_iff (n : ℕ) (Y : KR) :
    moravaLocal moravaK (n + 1) Y ↔ IsZero Y :=
  FractureSquareSanity.moravaLocal_iff_isZero_of_isZero moravaK (n + 1)
    (by rw [moravaK_succ]; exact isZero_zero KR) Y

/-- The inclusion of a property holding for every object is reflective (the identity
localization). -/
abbrev reflectiveOfAll (P : ObjectProperty KR) (hP : ∀ Y, P Y) : Reflective P.ι :=
  have : P.ι.EssSurj := ⟨fun Y => ⟨⟨Y, hP Y⟩, ⟨Iso.refl _⟩⟩⟩
  have : P.ι.IsEquivalence := { }
  { L := P.ι.asEquivalence.inverse
    adj := P.ι.asEquivalence.symm.toAdjunction }

/-- The inclusion of the zero objects is reflective (the zero localization). -/
abbrev reflectiveOfZero (P : ObjectProperty KR) (hP : ∀ Y, P Y ↔ IsZero Y) : Reflective P.ι where
  L := (Functor.const KR).obj ⟨0, (hP 0).2 (isZero_zero KR)⟩
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y => (ObjectProperty.fullyFaithfulι P).homEquiv.trans
        { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => ((hP _).1 Y.2).eq_of_tgt _ _
          right_inv := fun _ => ((hP _).1 Y.2).eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := fun {_ _ Y} _ _ =>
        (ObjectProperty.fullyFaithfulι P).map_injective (((hP _).1 Y.property).eq_of_tgt _ _)
      homEquiv_naturality_right := fun {_ _ Y} _ _ => ((hP _).1 Y.property).eq_of_tgt _ _ }

instance : Reflective (chromaticLocal moravaK ((0 : ℕ) : ℤ)).ι :=
  reflectiveOfAll _ (chromaticLocal_moravaK _ (by omega))

instance : Reflective (chromaticLocal moravaK (((0 : ℕ) : ℤ) - 1)).ι :=
  reflectiveOfZero _ (FractureSquareSanity.chromaticLocal_iff_isZero_of_neg moravaK (by omega))

instance : Reflective (chromaticLocal moravaK (((1 : ℕ) : ℤ) - 1)).ι :=
  reflectiveOfAll _ (chromaticLocal_moravaK _ (by omega))

instance : Reflective (moravaLocal moravaK 0).ι :=
  reflectiveOfAll _ moravaLocal_moravaK_zero

instance : Reflective (moravaLocal moravaK 1).ι :=
  reflectiveOfZero _ (moravaLocal_moravaK_succ_iff 0)

/-- The unit of a localization onto a property holding for every object is invertible. -/
theorem isIso_unit_app (P : ObjectProperty KR) [Reflective P.ι] (hP : ∀ Y, P Y) (X : KR) :
    IsIso ((reflectorAdjunction P.ι).unit.app X) :=
  Functor.essImage.unit_isIso (P.ι.obj_mem_essImage ⟨X, hP X⟩)

/-- `A → B → Z → A⟦1⟧` is distinguished when `A → B` is invertible and `Z = 0`. -/
theorem distinguished_of_isIso {A B Z : KR} (u : A ⟶ B) [IsIso u] (v : B ⟶ Z)
    (w : Z ⟶ A⟦(1 : ℤ)⟧) (hZ : IsZero Z) : Triangle.mk u v w ∈ distTriang KR :=
  isomorphic_distinguished _ (contractible_distinguished A) _
    (Triangle.isoMk _ _ (Iso.refl A) (asIso u).symm (hZ.iso (isZero_zero KR))
      (by dsimp; exact (IsIso.hom_inv_id u).trans (Category.comp_id _).symm)
      ((isZero_zero KR).eq_of_tgt _ _) (hZ.eq_of_src _ _))

/-- The height-`0` monochromatic layer of a rational spectrum `X`: `M_0 X = X`, with
`X → L_0 X` the (invertible) unit and `L_{-1} X = 0`. -/
def monochromaticLayer (X : KR) : MonochromaticLayer moravaK 0 X where
  obj := X
  toLocalization := (reflectorAdjunction (chromaticLocal moravaK ((0 : ℕ) : ℤ)).ι).unit.app X
  δ := 0
  distinguished := by
    have := isIso_unit_app _ (chromaticLocal_moravaK ((0 : ℕ) : ℤ) (by omega)) X
    exact distinguished_of_isIso _ _ _
      ((FractureSquareSanity.chromaticLocal_iff_isZero_of_neg moravaK (by omega) _).1
        ((reflector (chromaticLocal moravaK (((0 : ℕ) : ℤ) - 1)).ι).obj X).property)

/-- The height-`0` monochromatic layer of the rational sphere: `M_0 S⁰_ℚ = L_0 S⁰_ℚ = HQ`
(`ℚ[0]` in `K(ℚ)`), in the rational chromatic tower (`K(ℚ)`, `K(0) = HQ`,
`K(n) = 0` for `n ≥ 1`). -/
def sphereMonochromaticLayer : MonochromaticLayer moravaK 0 (𝟙_ KR) :=
  monochromaticLayer (𝟙_ KR)

/-- Nondegeneracy: `M_0 S⁰_ℚ = HQ` is not zero. -/
theorem not_isZero_sphereMonochromaticLayer : ¬ IsZero sphereMonochromaticLayer.obj :=
  not_isZero_unit

/-- `F_1` of the rational chromatic tower: `L_{K(1)} S⁰_ℚ = 0`, so `F_1` is the fibre of
`L_0 S⁰_ℚ → 0`, i.e. `F_1 = L_0 S⁰_ℚ = HQ`, with `F_1 → L_0 S⁰_ℚ` the identity. -/
def chromaticSplittingFiber : ChromaticSplittingFiber moravaK 1 where
  obj := (chromaticLocal moravaK (((1 : ℕ) : ℤ) - 1)).ι.obj
    ((reflector (chromaticLocal moravaK (((1 : ℕ) : ℤ) - 1)).ι).obj (𝟙_ KR))
  toLocalization := 𝟙 _
  δ := 0
  distinguished := by
    have hZ : IsZero ((moravaLocal moravaK 1).ι.obj
        ((reflector (moravaLocal moravaK 1).ι).obj (𝟙_ KR))) :=
      (moravaLocal_moravaK_succ_iff 0 _).1
        ((reflector (moravaLocal moravaK 1).ι).obj (𝟙_ KR)).property
    have := isIso_unit_app _ (chromaticLocal_moravaK (((1 : ℕ) : ℤ) - 1) (by omega))
      ((moravaLocal moravaK 1).ι.obj ((reflector (moravaLocal moravaK 1).ι).obj (𝟙_ KR)))
    exact distinguished_of_isIso _ _ _ (hZ.of_iso (@asIso _ _ _ _
      ((reflectorAdjunction (chromaticLocal moravaK (((1 : ℕ) : ℤ) - 1)).ι).unit.app
        ((moravaLocal moravaK 1).ι.obj ((reflector (moravaLocal moravaK 1).ι).obj (𝟙_ KR))))
      this).symm)

/-- Nondegeneracy: `F_1 = L_0 S⁰_ℚ ≅ HQ` is not zero. -/
theorem not_isZero_chromaticSplittingFiber : ¬ IsZero chromaticSplittingFiber.obj := by
  have := isIso_unit_app _ (chromaticLocal_moravaK (((1 : ℕ) : ℤ) - 1) (by omega)) (𝟙_ KR)
  exact fun h => not_isZero_unit (h.of_iso (@asIso _ _ _ _
    ((reflectorAdjunction (chromaticLocal moravaK (((1 : ℕ) : ℤ) - 1)).ι).unit.app (𝟙_ KR)) this))

/-- Every rational spectrum lies in `M_0`. -/
theorem monochromaticSpectra_moravaK (Y : KR) : monochromaticSpectra moravaK 0 Y :=
  ⟨Y, monochromaticLayer Y, ⟨Iso.refl _⟩⟩

/-- `M_0 ≤ Sp_{K(0)}` (both are all rational spectra). -/
theorem monochromaticSpectra_le : monochromaticSpectra moravaK 0 ≤ moravaLocal moravaK 0 :=
  fun Y _ => moravaLocal_moravaK_zero Y

instance : (ObjectProperty.ιOfLE monochromaticSpectra_le).IsEquivalence :=
  (ObjectProperty.isEquivalence_ιOfLE_iff monochromaticSpectra_le).2
    fun Y _ => ⟨Y, monochromaticSpectra_moravaK Y, ⟨Iso.refl _⟩⟩

/-- The unit `𝟭 ≅ L_{K(0)}` of rational `K(0)`-localization. -/
def moravaUnitIso : 𝟭 KR ≅
    reflector (moravaLocal moravaK 0).ι ⋙ (moravaLocal moravaK 0).ι :=
  NatIso.ofComponents
    (fun X => @asIso _ _ _ _ ((reflectorAdjunction (moravaLocal moravaK 0).ι).unit.app X)
      (isIso_unit_app _ moravaLocal_moravaK_zero X))
    (fun f => (reflectorAdjunction (moravaLocal moravaK 0).ι).unit.naturality f)

/-- Local duality at height `0` for rational spectra: `M_0 ≃ Sp_{K(0)}` (both all of `K(ℚ)`),
with functor `L_{K(0)} ≅ id` and inverse `M_0 Y = Y`. -/
def localDuality : LocalDuality moravaK 0 where
  equivalence := (ObjectProperty.ιOfLE monochromaticSpectra_le).asEquivalence
  functorIso := ObjectProperty.ιOfLECompιIso monochromaticSpectra_le ≪≫
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ moravaUnitIso
  layer Y := monochromaticLayer Y.obj
  inverseIso Y := (moravaLocal moravaK 0).ι.mapIso
    ((ObjectProperty.ιOfLE monochromaticSpectra_le).asEquivalence.counitIso.app Y)

/-- Nondegeneracy: the local duality identifies the nonzero `K(0)`-local sphere. -/
theorem not_isZero_localDuality_sphere :
    ¬ IsZero (localDuality.layer ⟨𝟙_ KR, moravaLocal_moravaK_zero _⟩).obj :=
  not_isZero_unit

/-- The action `Y → Y` of an endomorphism of the unit, through the left unitor. -/
def act {C : Type*} [Category C] [MonoidalCategory C] (f : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : Y ⟶ Y :=
  (λ_ Y).inv ≫ f ▷ Y ≫ (λ_ Y).hom

section Act

variable {C : Type*} [Category C] [MonoidalCategory C]

@[reassoc]
theorem act_natural (f : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (g : X ⟶ Y) : act f X ≫ g = g ≫ act f Y := by
  simp only [act, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

theorem act_comp (f g : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : act (f ≫ g) Y = act f Y ≫ act g Y := by
  simp [act]

theorem act_id (Y : C) : act (𝟙 (𝟙_ C)) Y = 𝟙 Y := by
  simp [act]

theorem act_unit (f : 𝟙_ C ⟶ 𝟙_ C) : act f (𝟙_ C) = f := by
  simp [act, unitors_equal, unitors_inv_equal]

theorem act_tensor (f : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) : act f (X ⊗ Y) = act f X ▷ Y := by
  simp only [act, comp_whiskerRight, leftUnitor_whiskerRight, leftUnitor_inv_whiskerRight,
    whiskerRight_tensor, Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C]

theorem act_add (f g : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : act (f + g) Y = act f Y + act g Y := by
  simp [act]

theorem act_sub (f g : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : act (f - g) Y = act f Y - act g Y := by
  rw [eq_sub_iff_add_eq, ← act_add, sub_add_cancel]

theorem act_zero (Y : C) : act (0 : 𝟙_ C ⟶ 𝟙_ C) Y = 0 := by
  simp [act]

end Act

namespace Split

/-- The semisimple ring `ℚ³`. -/
abbrev R : Type := ℚ × ℚ × ℚ

/-- `R`-modules. -/
abbrev V : Type 1 := ModuleCat.{0} R

/-- Cochain complexes of `R`-modules. -/
abbrev Ch : Type 1 := CochainComplex V ℤ

instance preservesColimits_tensor_flip (Z : V) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor V).flip.obj Z) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Z)

instance (X₁ X₂ : GradedObject ℤ V) : GradedObject.HasTensor X₁ X₂ := fun _ => inferInstance

/-- `K(R)`, cochain complexes of `R`-modules up to homotopy. -/
abbrev KR : Type 1 := HomotopyCategory V (ComplexShape.up ℤ)

/-- The quotient functor `Ch(R) → K(R)`. -/
abbrev Q : Ch ⥤ KR := HomotopyCategory.quotient _ _

/-- Homotopy equivalences of complexes of `R`-modules. -/
abbrev hEq : MorphismProperty Ch := HomologicalComplex.homotopyEquivalences _ _

/-- Left whiskering by a complex preserves homotopies. -/
def whiskerLeftHomotopy (K : Ch) {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) :
    Homotopy (K ◁ f) (K ◁ g) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _

/-- Right whiskering by a complex preserves homotopies. -/
def whiskerRightHomotopy {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) (K : Ch) :
    Homotopy (f ▷ K) (g ▷ K) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) _ _

/-- Homotopy equivalences are stable under tensoring with a complex. -/
instance : hEq.IsMonoidal where
  whiskerLeft K _ _ g := by
    rintro ⟨e, rfl⟩
    exact ⟨{ hom := K ◁ e.hom
             inv := K ◁ e.inv
             homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyHomInvId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _)))
             homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyInvHomId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _))) }, rfl⟩
  whiskerRight _ := by
    rintro ⟨e, rfl⟩ K
    exact ⟨{ hom := e.hom ▷ K
             inv := e.inv ▷ K
             homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyHomInvId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _)))
             homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyInvHomId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _))) }, rfl⟩

instance : Q.IsLocalization hEq :=
  (ComplexShape.up ℤ).quotient_isLocalization (fun j => ⟨j - 1, by simp⟩) V

/-- The tensor product of complexes over `R` descended to `K(R)`, unit `R[0]`. -/
instance monoidalKR : MonoidalCategory KR :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))))

/-- A generalized inverse of a linear map of modules over the semisimple ring `R`. -/
theorem exists_genInverse {A B : V} (f : A ⟶ B) : ∃ σ : B ⟶ A, f ≫ σ ≫ f = f := by
  obtain ⟨r, hr⟩ := IsSemisimpleModule.lifting_property f.hom.rangeRestrict
    f.hom.surjective_rangeRestrict LinearMap.id
  obtain ⟨l, hl⟩ := IsSemisimpleModule.extension_property f.hom.range.subtype
    f.hom.range.injective_subtype LinearMap.id
  refine ⟨ModuleCat.ofHom (r ∘ₗ l), ?_⟩
  ext a
  have h1 : l (f.hom a) = f.hom.rangeRestrict a :=
    congrArg (fun φ => φ (f.hom.rangeRestrict a)) hl
  have h2 : f.hom.rangeRestrict (r (f.hom.rangeRestrict a)) = f.hom.rangeRestrict a :=
    congrArg (fun φ => φ (f.hom.rangeRestrict a)) hr
  have h3 := congrArg Subtype.val h2
  simp only [LinearMap.codRestrict_apply] at h3
  simp [h1, h3]

/-- If `P` is idempotent and `E = 1 - P - M + MP` satisfies `EP = E`, then
`M(1 - P) + P = 1`. -/
theorem contraction_identity {A : V} (P M : A ⟶ A) (hPP : P ≫ P = P)
    (hE : (𝟙 A - P - M + M ≫ P) ≫ P = 𝟙 A - P - M + M ≫ P) : M ≫ (𝟙 A - P) + P = 𝟙 A := by
  have h : 𝟙 A - P - M + M ≫ P = 0 := by
    rw [← hE]
    simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.id_comp, Category.assoc, hPP]
    abel
  have e : M ≫ (𝟙 A - P) + P - 𝟙 A = -(𝟙 A - P - M + M ≫ P) := by
    rw [Preadditive.comp_sub, Category.comp_id]
    abel
  rw [← sub_eq_zero, e, h, neg_zero]

open CochainComplex.HomComplex in
/-- A cycle of `W` is a boundary when every map `S⁰ → W⟦q⟧` of `K(R)` vanishes. -/
theorem exists_boundary (W : Ch) (hW : ∀ (q : ℤ) (g : 𝟙_ KR ⟶ (Q.obj W)⟦q⟧), g = 0) (q : ℤ)
    (v : W.X q) (hv : (W.d q (q + 1)).hom v = 0) :
    ∃ y : W.X (q - 1), (W.d (q - 1) q).hom y = v := by
  let x : 𝟙_ V ⟶ W.X q := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ v)
  have hx : x ≫ W.d q (q + 1) = 0 := by
    ext
    simp [x, hv]
  let α := Cocycle.fromSingleMk x (zero_add q) (q + 1) rfl hx
  have h0 : CohomologyClass.toHom (CohomologyClass.mk α) = 0 := by
    rw [← cancel_mono ((Q.commShiftIso q).hom.app W), zero_comp]
    exact hW q _
  rw [CohomologyClass.toHom_mk_eq_zero_iff,
    Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (q - 1) (by omega)] at h0
  obtain ⟨g, hg⟩ := h0
  refine ⟨g.hom 1, ?_⟩
  have := congrArg (fun φ => φ.hom (1 : R)) hg
  exact this.trans (one_smul R v)

/-- An exact complex of `R`-modules is contractible: it is zero in `K(R)`. -/
theorem isZero_of_exact (W : Ch) (hW : ∀ (q : ℤ) (v : W.X q), (W.d q (q + 1)).hom v = 0 →
    ∃ y : W.X (q - 1), (W.d (q - 1) q).hom y = v) : IsZero (Q.obj W) := by
  choose σ hσ using fun a b => exists_genInverse (W.d a b)
  let h : ∀ i j, (ComplexShape.up ℤ).Rel j i → (W.X i ⟶ W.X j) := fun i j _ =>
    σ j i ≫ (𝟙 _ - σ (j - 1) j ≫ W.d (j - 1) j)
  have ex : ∀ (i : ℤ) (g : W.X i ⟶ W.X i), g ≫ W.d i (i + 1) = 0 →
      g ≫ σ (i - 1) i ≫ W.d (i - 1) i = g := by
    intro i g hg
    ext v
    obtain ⟨y, hy⟩ := hW i (g.hom v) (by simpa using congrArg (fun φ => φ.hom v) hg)
    have := congrArg (fun φ => φ.hom y) (hσ (i - 1) i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ← hy]
    exact this
  have key : ∀ i, (Homotopy.nullHomotopicMap' h).f i = 𝟙 _ := by
    intro i
    rw [Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp)]
    have hP : (σ (i - 1) i ≫ (𝟙 _ - σ (i - 1 - 1) (i - 1) ≫ W.d (i - 1 - 1) (i - 1))) ≫
        W.d (i - 1) i = σ (i - 1) i ≫ W.d (i - 1) i := by
      simp [Preadditive.sub_comp, Preadditive.comp_sub]
    rw [hP, ← Category.assoc]
    refine contraction_identity _ _ ?_ (ex i _ ?_)
    · simp only [Category.assoc]
      rw [hσ (i - 1) i]
    · simp [Preadditive.sub_comp, Preadditive.add_comp, hσ]
  rw [HomotopyCategory.isZero_quotient_obj_iff]
  exact ⟨(Homotopy.ofEq (by ext i : 1; exact (key i).symm)).trans (Homotopy.nullHomotopy' h)⟩

/-- The comparison `Q X ⊗ Q Y ≅ Q (X ⊗ Y)`. -/
abbrev μQ (X Y : Ch) : Q.obj X ⊗ Q.obj Y ≅ Q.obj (X ⊗ Y) :=
  Localization.Monoidal.μ Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) X Y

/-- The summand inclusion `K^i ⊗ L^j → (K ⊗ L)^n`. -/
abbrev ι2 (K L : Ch) (i j n : ℤ) (h : i + j = n) : K.X i ⊗ L.X j ⟶ (K ⊗ L).X n :=
  HomologicalComplex.ιMapBifunctor K L (curriedTensor V) (ComplexShape.up ℤ) i j n h

@[reassoc]
theorem ι_whiskerRight {K K' : Ch} (f : K ⟶ K') (L : Ch) (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (f ▷ L).f n = (f.f i ▷ L.X j) ≫ ι2 K' L i j n h := by
  change ι2 K L i j n h ≫ (HomologicalComplex.mapBifunctorMap f (𝟙 L) _ _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

@[reassoc]
theorem ι_whiskerLeft (K : Ch) {L L' : Ch} (g : L ⟶ L') (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (K ◁ g).f n = (K.X i ◁ g.f j) ≫ ι2 K L' i j n h := by
  change ι2 K L i j n h ≫ (HomologicalComplex.mapBifunctorMap (𝟙 K) g _ _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

instance monoidalPreadditiveCh : MonoidalPreadditive Ch where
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

theorem wr_Q {X₁ X₂ : Ch} (f : X₁ ⟶ X₂) (Y : Ch) :
    Q.map f ▷ Q.obj Y = (μQ X₁ Y).hom ≫ Q.map (f ▷ Y) ≫ (μQ X₂ Y).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Localization.Monoidal.μ_natural_left Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) f Y

theorem wl_Q (X : Ch) {Y₁ Y₂ : Ch} (g : Y₁ ⟶ Y₂) :
    Q.obj X ◁ Q.map g = (μQ X Y₁).hom ≫ Q.map (X ◁ g) ≫ (μQ X Y₂).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Localization.Monoidal.μ_natural_right Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) X g

/-- `K(R)` is monoidal preadditive: the tensor product is additive in each variable. -/
instance monoidalPreadditiveKR : MonoidalPreadditive KR where
  whiskerLeft_zero {X Y Z} := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    change Q.obj X ◁ (0 : Q.obj Y ⟶ Q.obj Z) = 0
    rw [← Q.map_zero, wl_Q, MonoidalPreadditive.whiskerLeft_zero, Q.map_zero, zero_comp,
      comp_zero]
  zero_whiskerRight {X Y Z} := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    change (0 : Q.obj Y ⟶ Q.obj Z) ▷ Q.obj X = 0
    rw [← Q.map_zero, wr_Q, MonoidalPreadditive.zero_whiskerRight, Q.map_zero, zero_comp,
      comp_zero]
  whiskerLeft_add {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from f)
    obtain ⟨g, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from g)
    change Q.obj X ◁ (Q.map f + Q.map g) = Q.obj X ◁ Q.map f + Q.obj X ◁ Q.map g
    rw [← Q.map_add, wl_Q, wl_Q, wl_Q, MonoidalPreadditive.whiskerLeft_add, Q.map_add,
      Preadditive.add_comp, Preadditive.comp_add]
  add_whiskerRight {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from f)
    obtain ⟨g, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from g)
    change (Q.map f + Q.map g) ▷ Q.obj X = Q.map f ▷ Q.obj X + Q.map g ▷ Q.obj X
    rw [← Q.map_add, wr_Q, wr_Q, wr_Q, MonoidalPreadditive.add_whiskerRight, Q.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

/-- `H⁰ : K(R) ⥤ Mod(R)`, degree-`0` cohomology. -/
abbrev homology0 : KR ⥤ V :=
  HomotopyCategory.homologyFunctor V (ComplexShape.up ℤ) 0

/-- `M ↦ M[0]`, modules into `K(R)`. -/
abbrev single0 : V ⥤ KR := HomologicalComplex.single V (ComplexShape.up ℤ) 0 ⋙ Q

/-- `H⁰(M[0]) ≅ M`, naturally in `M`. -/
def heartHomologyIso : single0 ⋙ homology0 ≅ 𝟭 _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (HomotopyCategory.homologyFunctorFactors _ _ 0) ≪≫
      HomologicalComplex.homologyFunctorSingleIso _ _ _

instance : (single0 ⋙ homology0).Faithful := Functor.Faithful.of_iso heartHomologyIso.symm

instance : single0.Faithful := Functor.Faithful.of_comp _ homology0

/-- An object `W` of `K(R)` with `π_* W = 0` is zero. -/
theorem isZero_of_homotopy (W : KR) (hW : ∀ (k : ℤ) (f : (𝟙_ KR)⟦k⟧ ⟶ W), f = 0) :
    IsZero W := by
  obtain ⟨W', rfl⟩ : ∃ W', Q.obj W' = W := ⟨W.as, rfl⟩
  refine isZero_of_exact W' (exists_boundary W' fun q g => ?_)
  apply (shiftFunctor KR (-q)).map_injective
  rw [Functor.map_zero, ← cancel_mono
    ((shiftFunctorCompIsoId KR q (-q) (add_neg_cancel q)).hom.app (Q.obj W')), zero_comp]
  exact hW (-q) _

/-- Multiplication by `r : R` on the sphere `S⁰ = R[0]`. -/
def sc (r : R) : 𝟙_ KR ⟶ 𝟙_ KR := single0.map (ModuleCat.ofHom (LinearMap.mulLeft R r))

theorem sc_mul (r s : R) : sc (r * s) = sc s ≫ sc r := by
  rw [sc, sc, sc, ← Functor.map_comp]
  congr 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x => by simp [mul_assoc])

theorem sc_one : sc 1 = 𝟙 _ := by
  have h : ModuleCat.ofHom (LinearMap.mulLeft R 1) = 𝟙 (ModuleCat.of R R) :=
    ModuleCat.hom_ext (LinearMap.ext fun x => by simp)
  exact (congrArg single0.map h).trans (single0.map_id _)

theorem sc_sub (r s : R) : sc (r - s) = sc r - sc s := by
  rw [sc, sc, sc, ← Functor.map_sub]
  congr 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x => by simp [sub_mul])

theorem sc_zero : sc 0 = 0 := by
  rw [← sub_self (0 : R), sc_sub, sub_self]

theorem sc_injective {r s : R} (h : sc r = sc s) : r = s := by
  have := congrArg (fun φ => φ.hom 1) (single0.map_injective h)
  simpa using this

/-- The submodule `eR` of `R`. -/
abbrev eR (e : R) : Submodule R R := LinearMap.range (LinearMap.mulLeft R e)

/-- The summand `e S⁰ = (eR)[0]` of the sphere. -/
abbrev piece (e : R) : KR := single0.obj (ModuleCat.of R (eR e))

/-- The inclusion `e S⁰ → S⁰`. -/
def incl (e : R) : piece e ⟶ 𝟙_ KR := single0.map (ModuleCat.ofHom (eR e).subtype)

/-- The projection `S⁰ → e S⁰`. -/
def proj (e : R) : 𝟙_ KR ⟶ piece e :=
  single0.map (ModuleCat.ofHom (LinearMap.mulLeft R e).rangeRestrict)

theorem incl_proj {e : R} (he : IsIdempotentElem e) : incl e ≫ proj e = 𝟙 _ := by
  rw [incl, proj, ← Functor.map_comp]
  have h : ModuleCat.ofHom (eR e).subtype ≫ ModuleCat.ofHom (LinearMap.mulLeft R e).rangeRestrict =
      𝟙 (ModuleCat.of R (eR e)) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun ⟨x, y, hy⟩ => Subtype.ext ?_)
    subst hy
    simp [← mul_assoc, he.eq]
  exact (congrArg single0.map h).trans (single0.map_id _)

theorem proj_incl (e : R) : proj e ≫ incl e = sc e := by
  rw [incl, proj, sc, ← Functor.map_comp]
  rfl

theorem incl_sc {e r : R} (h : r * e = 0) : incl e ≫ sc r = 0 := by
  rw [incl, sc, ← Functor.map_comp, ← single0.map_zero]
  congr 1
  refine ModuleCat.hom_ext (LinearMap.ext fun ⟨x, y, hy⟩ => ?_)
  subst hy
  simp [← mul_assoc, h]

theorem cancel_incl {e : R} (he : IsIdempotentElem e) {X : KR} {a b : X ⟶ piece e}
    (h : a ≫ incl e = b ≫ incl e) : a = b := by
  simpa [incl_proj he] using congrArg (· ≫ proj e) h

/-- `r` acts on `e S⁰` as `r e`. -/
theorem act_piece {e : R} (he : IsIdempotentElem e) (r : R) :
    act (sc r) (piece e) ≫ incl e = incl e ≫ sc (r * e) := by
  have h : incl e ≫ sc e = incl e := by
    rw [← proj_incl, ← Category.assoc, incl_proj he, Category.id_comp]
  rw [act_natural, act_unit, sc_mul, ← Category.assoc, h]

theorem act_piece_eq_id {e r : R} (he : IsIdempotentElem e) (h : r * e = e) :
    act (sc r) (piece e) = 𝟙 _ := by
  refine cancel_incl he ?_
  rw [act_piece he, h, ← proj_incl, ← Category.assoc, incl_proj he, Category.id_comp]

theorem act_piece_eq_zero {e r : R} (he : IsIdempotentElem e) (h : r * e = 0) :
    act (sc r) (piece e) = 0 := by
  refine cancel_incl he ?_
  rw [act_piece he, h, sc_zero, comp_zero, zero_comp]

/-- `W` is `e S⁰`-acyclic exactly when `e` acts on it by zero. -/
theorem act_eq_zero_of_isZero (e : R) {W : KR} (hW : IsZero (piece e ⊗ W)) :
    act (sc e) W = 0 := by
  have : incl e ▷ W = 0 := hW.eq_of_src _ _
  simp [act, ← proj_incl, this]

theorem isZero_of_act_eq_zero {e : R} (he : IsIdempotentElem e) {W : KR}
    (hW : act (sc e) W = 0) : IsZero (piece e ⊗ W) := by
  have h : proj e ▷ W ≫ incl e ▷ W = 0 := by
    have := congrArg (fun φ => (λ_ W).hom ≫ φ ≫ (λ_ W).inv) hW
    simpa [act, ← proj_incl] using this
  have hu : incl e ▷ W ≫ proj e ▷ W = 𝟙 _ := by
    rw [← comp_whiskerRight, incl_proj he, id_whiskerRight]
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (piece e ⊗ W) = (incl e ▷ W ≫ proj e ▷ W) ≫ (incl e ▷ W ≫ proj e ▷ W) := by
        rw [hu, Category.comp_id]
    _ = incl e ▷ W ≫ (proj e ▷ W ≫ incl e ▷ W) ≫ proj e ▷ W := by simp only [Category.assoc]
    _ = 0 := by rw [h, zero_comp, comp_zero]

/-- The `e S⁰`-local objects are those on which `e` acts as the identity. -/
theorem local_iff {e : R} (he : IsIdempotentElem e) (Y : KR) :
    ObjectProperty.rightOrthogonal
        (fun W => ∀ (k : ℤ) (f : (𝟙_ KR)⟦k⟧ ⟶ piece e ⊗ W), f = 0) Y ↔
      act (sc e) Y = 𝟙 Y := by
  constructor
  · intro hY
    have hB : act (sc e) (piece (1 - e)) = 0 :=
      act_piece_eq_zero he.one_sub (by rw [mul_sub, mul_one, he.eq, sub_self])
    have hBY : IsZero (piece e ⊗ (piece (1 - e) ⊗ Y)) :=
      isZero_of_act_eq_zero he (by rw [act_tensor, hB, MonoidalPreadditive.zero_whiskerRight])
    have h0 : incl (1 - e) ▷ Y ≫ (λ_ Y).hom = 0 :=
      hY _ fun k f => hBY.eq_of_tgt _ _
    have h1 : act (sc (1 - e)) Y = 0 := by
      simp only [act, ← proj_incl, comp_whiskerRight, Category.assoc, h0, comp_zero]
    rw [sc_sub, sc_one, act_sub, act_id, sub_eq_zero] at h1
    exact h1.symm
  · intro hY W f hW
    have h := act_eq_zero_of_isZero e (isZero_of_homotopy _ hW)
    rw [← Category.comp_id f, ← hY, ← act_natural, h, zero_comp]

/-- The inclusion of a property holding for every object is reflective. -/
abbrev reflectiveOfAll (P : ObjectProperty KR) (hP : ∀ Y, P Y) : Reflective P.ι :=
  have : P.ι.EssSurj := ⟨fun Y => ⟨⟨Y, hP Y⟩, ⟨Iso.refl _⟩⟩⟩
  have : P.ι.IsEquivalence := { }
  { L := P.ι.asEquivalence.inverse
    adj := P.ι.asEquivalence.symm.toAdjunction }

/-- The inclusion of the objects on which the idempotent `e` acts as the identity is
reflective, with reflector `e S⁰ ⊗ −` and unit `Y ≅ S⁰ ⊗ Y → e S⁰ ⊗ Y`. -/
abbrev reflectiveOfPiece {e : R} (he : IsIdempotentElem e) (P : ObjectProperty KR)
    (hP : ∀ Y, P Y ↔ act (sc e) Y = 𝟙 Y) : Reflective P.ι where
  L := P.lift (tensorLeft (piece e)) fun Y => (hP _).2 (by
    show act (sc e) (piece e ⊗ Y) = 𝟙 (piece e ⊗ Y)
    rw [act_tensor, act_piece_eq_id he he.eq, id_whiskerRight])
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun g => (λ_ X).inv ≫ proj e ▷ X ≫ g.hom
          invFun := fun h => ObjectProperty.homMk (incl e ▷ X ≫ (λ_ X).hom ≫ h)
          left_inv := fun g => by
            apply ObjectProperty.hom_ext
            simp [← comp_whiskerRight_assoc, incl_proj he]
          right_inv := fun h => by
            have hY : act (sc e) (P.ι.obj Y) = 𝟙 _ := (hP _).1 Y.property
            have e1 : (λ_ X).inv ≫ proj e ▷ X ≫ incl e ▷ X ≫ (λ_ X).hom = act (sc e) X := by
              simp [act, ← proj_incl]
            calc _ = ((λ_ X).inv ≫ proj e ▷ X ≫ incl e ▷ X ≫ (λ_ X).hom) ≫ h := by
                  simp
              _ = h := by rw [e1, act_natural, hY, Category.comp_id] }
      homEquiv_naturality_left_symm := fun {X X' Y} f g => by
        apply ObjectProperty.hom_ext
        simp only [Equiv.coe_fn_symm_mk, ObjectProperty.homMk_hom,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.lift_map]
        change incl e ▷ X ≫ (λ_ X).hom ≫ f ≫ g = piece e ◁ f ≫ incl e ▷ X' ≫ (λ_ X').hom ≫ g
        rw [whisker_exchange_assoc]
        simp
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        simp }

/-- `e₁₂ = (1, 1, 0)`. -/
def e₁₂ : R := (1, 1, 0)

/-- `e₂₃ = (0, 1, 1)`. -/
def e₂₃ : R := (0, 1, 1)

/-- `e₁ = (1, 0, 0)`. -/
def e₁ : R := (1, 0, 0)

/-- `e₂ = (0, 1, 0)`. -/
def e₂ : R := (0, 1, 0)

theorem idem₁₂ : IsIdempotentElem e₁₂ := by simp [IsIdempotentElem, e₁₂]
theorem idem₂₃ : IsIdempotentElem e₂₃ := by simp [IsIdempotentElem, e₂₃]
theorem idem₁ : IsIdempotentElem e₁ := by simp [IsIdempotentElem, e₁]
theorem idem₂ : IsIdempotentElem e₂ := by simp [IsIdempotentElem, e₂]

/-- The family: `K(0) = e₁₂ S⁰`, `K(1) = e₂₃ S⁰`, `K(n) = 0` for `n ≥ 2`. -/
def splitK : ℕ → KR
  | 0 => piece e₁₂
  | 1 => piece e₂₃
  | _ + 2 => 0

/-- Every object is `L_1`-local: a `K(0)`- and `K(1)`-acyclic object is zero. -/
theorem chromaticLocal_splitK_one (Y : KR) : chromaticLocal splitK ((1 : ℕ) : ℤ) Y := by
  intro W f hW
  have h0 := act_eq_zero_of_isZero e₁₂ (isZero_of_homotopy _ (hW 0 (by omega)))
  have h1 := act_eq_zero_of_isZero e₂₃ (isZero_of_homotopy _ (hW 1 (by omega)))
  have h : act (sc ((1 - e₁₂) * (1 - e₂₃))) W = 𝟙 W := by
    rw [sc_mul, act_comp, sc_sub, sc_sub, sc_one, act_sub, act_sub, act_id, h0, h1, sub_zero,
      Category.comp_id]
  have hz : (1 - e₁₂) * (1 - e₂₃) = 0 := by ext <;> simp [e₁₂, e₂₃]
  rw [hz, sc_zero, act_zero] at h
  exact (IsZero.of_iso (IsZero.iff_id_eq_zero _ |>.2 h.symm) (Iso.refl W)).eq_of_src _ _

theorem chromaticLocal_splitK_zero_iff (Y : KR) :
    chromaticLocal splitK (((1 : ℕ) : ℤ) - 1) Y ↔ act (sc e₁₂) Y = 𝟙 Y := by
  rw [show (((1 : ℕ) : ℤ) - 1) = 0 by norm_num, FractureSquareSanity.chromaticLocal_zero_eq]
  exact local_iff idem₁₂ Y

theorem moravaLocal_splitK_one_iff (Y : KR) :
    moravaLocal splitK 1 Y ↔ act (sc e₂₃) Y = 𝟙 Y :=
  local_iff idem₂₃ Y

instance : Reflective (chromaticLocal splitK ((1 : ℕ) : ℤ)).ι :=
  reflectiveOfAll _ chromaticLocal_splitK_one

instance : Reflective (chromaticLocal splitK (((1 : ℕ) : ℤ) - 1)).ι :=
  reflectiveOfPiece idem₁₂ _ chromaticLocal_splitK_zero_iff

instance : Reflective (moravaLocal splitK 1).ι :=
  reflectiveOfPiece idem₂₃ _ moravaLocal_splitK_one_iff

/-- The unit of a localization onto a property holding for every object is invertible. -/
theorem isIso_unit_app (P : ObjectProperty KR) [Reflective P.ι] (hP : ∀ Y, P Y) (X : KR) :
    IsIso ((reflectorAdjunction P.ι).unit.app X) :=
  Functor.essImage.unit_isIso (P.ι.obj_mem_essImage ⟨X, hP X⟩)

theorem e₁₂_ne_zero : e₁₂ ≠ 0 := by simp [e₁₂]
theorem e₁₂_ne_one : e₁₂ ≠ 1 := by simp [e₁₂]
theorem e₁_ne_zero : e₁ ≠ 0 := by simp [e₁]
theorem e₂_ne_zero : e₂ ≠ 0 := by simp [e₂]

theorem proj_ne_zero {e : R} (he : e ≠ 0) : proj e ≠ 0 := fun h =>
  he (sc_injective (by rw [← proj_incl, h, zero_comp, ← sc_zero]))

end Split

open Split

/-- Shorthand: the unit of `L_0` in the `ℚ³` model. -/
abbrev unit₀ := (reflectorAdjunction
  (chromaticLocal splitK (((1 : ℕ) : ℤ) - 1)).ι).unit

/-- Shorthand: the unit of `L_{K(1)}` in the `ℚ³` model. -/
abbrev unitK₁ := (reflectorAdjunction (moravaLocal splitK 1).ι).unit

/-- The unit `X → L_0 X` is zero only on objects without a map to `e₁₂ S⁰`: at the sphere it is
not zero. -/
theorem unit₀_sphere_ne_zero : unit₀.app (𝟙_ Split.KR) ≠ 0 := fun h =>
  proj_ne_zero e₁₂_ne_zero (by
    rw [← FractureSquareSanity.unit_comp_map_homEquiv_symm _
      ((chromaticLocal_splitK_zero_iff _).2 (act_piece_eq_id idem₁₂ idem₁₂.eq)) (proj e₁₂),
      h, zero_comp])

/-- The height-`1` monochromatic layer of the sphere in the `ℚ³` model: a fibre of the tower map
`L_1 S⁰ = S⁰ → L_0 S⁰ = e₁₂ S⁰` (so `M_1 S⁰ ≅ e₃ S⁰`), with `K(0) = e₁₂ S⁰`, `K(1) = e₂₃ S⁰`. -/
def monochromaticLayerQ3 : MonochromaticLayer splitK 1 (𝟙_ Split.KR) :=
  Classical.choice (FractureSquareSanity.monochromaticLayer_nonempty splitK 1 (𝟙_ Split.KR))

/-- Nondegeneracy: the tower map `L_1 S⁰ → L_0 S⁰` of the model is not zero. -/
theorem chromaticTowerMap_splitK_ne_zero :
    chromaticTowerMap splitK ((1 : ℕ) : ℤ) (𝟙_ Split.KR) ≠ 0 :=
  fun h => unit₀_sphere_ne_zero (by
    rw [← FractureSquareSanity.unit_comp_chromaticTowerMap splitK ((1 : ℕ) : ℤ), h, comp_zero])

/-- Nondegeneracy: the tower map `L_1 S⁰ → L_0 S⁰` of the model is not invertible. -/
theorem not_isIso_chromaticTowerMap_splitK :
    ¬ IsIso (chromaticTowerMap splitK ((1 : ℕ) : ℤ) (𝟙_ Split.KR)) := by
  intro ht
  have := Split.isIso_unit_app _ chromaticLocal_splitK_one (𝟙_ Split.KR)
  have hu : IsIso (unit₀.app (𝟙_ Split.KR)) := by
    rw [← FractureSquareSanity.unit_comp_chromaticTowerMap splitK ((1 : ℕ) : ℤ)]
    infer_instance
  have hL := (chromaticLocal_splitK_zero_iff _).1
    ((reflector (chromaticLocal splitK (((1 : ℕ) : ℤ) - 1)).ι).obj (𝟙_ Split.KR)).property
  have h1 : act (sc e₁₂) (𝟙_ Split.KR) = 𝟙 _ := by
    rw [← cancel_mono (unit₀.app (𝟙_ Split.KR)), act_natural]
    exact (congrArg (_ ≫ ·) hL).trans (by simp)
  rw [act_unit, ← sc_one] at h1
  exact e₁₂_ne_one (sc_injective h1)

/-- Nondegeneracy: `M_1 S⁰` of the model is not zero. -/
theorem not_isZero_monochromaticLayerQ3 : ¬ IsZero monochromaticLayerQ3.obj := fun h =>
  not_isIso_chromaticTowerMap_splitK
    ((Triangle.isZero₁_iff_isIso₂ _ monochromaticLayerQ3.distinguished).1 h)

/-- `F_1` in the `ℚ³` model: a fibre of `L_0 S⁰ = e₁₂ S⁰ → L_0 L_{K(1)} S⁰ = e₂ S⁰` (so
`F_1 ≅ e₁ S⁰`), with `K(0) = e₁₂ S⁰`, `K(1) = e₂₃ S⁰`. -/
def chromaticSplittingFiberQ3 : ChromaticSplittingFiber splitK 1 :=
  Classical.choice (FractureSquareSanity.chromaticSplittingFiber_nonempty splitK 1)

/-- The middle map `L_0 S⁰ → L_0 L_{K(1)} S⁰` of `F_1`. -/
abbrev splittingMap :=
  (reflector (chromaticLocal splitK (((1 : ℕ) : ℤ) - 1)).ι ⋙
    (chromaticLocal splitK (((1 : ℕ) : ℤ) - 1)).ι).map (unitK₁.app (𝟙_ Split.KR))

/-- The middle map of `F_1` is `L_0` of the `K(1)`-unit. -/
theorem chromaticSplittingFiberQ3_mor₂ :
    (Triangle.mk chromaticSplittingFiberQ3.toLocalization splittingMap
      chromaticSplittingFiberQ3.δ).mor₂ = splittingMap := rfl

/-- `L_{K(1)} S⁰` in the `ℚ³` model. -/
abbrev LK₁S : Split.KR :=
  (moravaLocal splitK 1).ι.obj ((reflector (moravaLocal splitK 1).ι).obj (𝟙_ Split.KR))

/-- Nondegeneracy: the map `L_0 S⁰ → L_0 L_{K(1)} S⁰` of the model is not zero. -/
theorem splittingMap_ne_zero : splittingMap ≠ 0 := by
  intro h
  have hn : unitK₁.app (𝟙_ Split.KR) ≫ unit₀.app LK₁S = unit₀.app (𝟙_ Split.KR) ≫ splittingMap :=
    unit₀.naturality _
  rw [h, comp_zero] at hn
  have hZ0 := (chromaticLocal_splitK_zero_iff _).2
    (act_piece_eq_id idem₂ (show e₁₂ * e₂ = e₂ by ext <;> simp [e₁₂, e₂]))
  have hZ1 := (moravaLocal_splitK_one_iff _).2
    (act_piece_eq_id idem₂ (show e₂₃ * e₂ = e₂ by ext <;> simp [e₂₃, e₂]))
  apply proj_ne_zero e₂_ne_zero
  obtain ⟨g1, hg1⟩ : ∃ g1 : LK₁S ⟶ piece e₂, unitK₁.app (𝟙_ Split.KR) ≫ g1 = proj e₂ :=
    ⟨_, FractureSquareSanity.unit_comp_map_homEquiv_symm _ hZ1 (proj e₂)⟩
  obtain ⟨g2, hg2⟩ : ∃ g2, unit₀.app LK₁S ≫ g2 = g1 :=
    ⟨_, FractureSquareSanity.unit_comp_map_homEquiv_symm _ hZ0 g1⟩
  rw [← hg1, ← hg2, ← Category.assoc, hn, zero_comp]

/-- Nondegeneracy: the map `L_0 S⁰ → L_0 L_{K(1)} S⁰` of the model is not invertible. -/
theorem not_isIso_splittingMap : ¬ IsIso splittingMap := by
  intro hm
  have hn : unitK₁.app (𝟙_ Split.KR) ≫ unit₀.app LK₁S = unit₀.app (𝟙_ Split.KR) ≫ splittingMap :=
    unit₀.naturality _
  have hZ0 := (chromaticLocal_splitK_zero_iff _).2
    (act_piece_eq_id idem₁ (show e₁₂ * e₁ = e₁ by ext <;> simp [e₁₂, e₁]))
  have hZ1 : act (sc e₂₃) (piece e₁) = 0 :=
    act_piece_eq_zero idem₁ (show e₂₃ * e₁ = 0 by ext <;> simp [e₂₃, e₁])
  have hL : act (sc e₂₃) LK₁S = 𝟙 _ := (moravaLocal_splitK_one_iff _).1
    ((reflector (moravaLocal splitK 1).ι).obj (𝟙_ Split.KR)).property
  apply proj_ne_zero e₁_ne_zero
  obtain ⟨g, hg⟩ : ∃ g, unit₀.app (𝟙_ Split.KR) ≫ g = proj e₁ :=
    ⟨_, FractureSquareSanity.unit_comp_map_homEquiv_symm _ hZ0 (proj e₁)⟩
  have hk : unit₀.app LK₁S ≫ inv splittingMap ≫ g = 0 := by
    have := act_natural (sc e₂₃) (X := LK₁S) (Y := piece e₁)
      (unit₀.app LK₁S ≫ inv splittingMap ≫ g)
    rw [hL, hZ1, comp_zero, Category.id_comp] at this
    exact this
  calc proj e₁ = unit₀.app (𝟙_ Split.KR) ≫ splittingMap ≫ inv splittingMap ≫ g := by
        rw [IsIso.hom_inv_id_assoc, hg]
    _ = unitK₁.app (𝟙_ Split.KR) ≫ (unit₀.app LK₁S ≫ inv splittingMap ≫ g) := by
        rw [← Category.assoc, ← hn, Category.assoc]
    _ = 0 := by rw [hk, comp_zero]

/-- Nondegeneracy: `F_1` of the model is not zero. -/
theorem not_isZero_chromaticSplittingFiberQ3 : ¬ IsZero chromaticSplittingFiberQ3.obj :=
  fun h => not_isIso_splittingMap
    ((Triangle.isZero₁_iff_isIso₂ _ chromaticSplittingFiberQ3.distinguished).1 h)

end HT.Witnesses.AlgebraicTopology.Chromatic.FractureSquare
