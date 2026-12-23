import Canon.AlgebraicTopology.KTheory.Connective.ChernCharacter
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

open CategoryTheory Limits MonoidalCategory CategoryTheory.Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.KTheory.Connective.ChernCharacter

/-- Cochain complexes of abelian groups, with Mathlib's tensor product. -/
abbrev Ch : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The chain homotopy equivalences. -/
abbrev hEq : MorphismProperty Ch := HomologicalComplex.homotopyEquivalences _ _

theorem whiskerRight_hEq {X₁ X₂ : Ch} (f : X₁ ⟶ X₂) (hf : hEq f) (Y : Ch) : hEq (f ▷ Y) := by
  obtain ⟨e, rfl⟩ := hf
  refine ⟨⟨e.hom ▷ Y, e.inv ▷ Y, ?_, ?_⟩, rfl⟩
  · rw [← comp_whiskerRight, ← id_whiskerRight]
    exact HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyHomInvId _ _ _
  · rw [← comp_whiskerRight, ← id_whiskerRight]
    exact HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyInvHomId _ _ _

theorem whiskerLeft_hEq (X : Ch) {Y₁ Y₂ : Ch} (g : Y₁ ⟶ Y₂) (hg : hEq g) : hEq (X ◁ g) := by
  obtain ⟨e, rfl⟩ := hg
  refine ⟨⟨X ◁ e.hom, X ◁ e.inv, ?_, ?_⟩, rfl⟩
  · rw [← whiskerLeft_comp, ← whiskerLeft_id]
    exact HomologicalComplex.mapBifunctorMapHomotopy₂ _ e.homotopyHomInvId _ _
  · rw [← whiskerLeft_comp, ← whiskerLeft_id]
    exact HomologicalComplex.mapBifunctorMapHomotopy₂ _ e.homotopyInvHomId _ _

instance : hEq.IsMonoidal where
  whiskerLeft := whiskerLeft_hEq
  whiskerRight := whiskerRight_hEq

/-- The quotient `Ch → K(Ab)`. -/
abbrev qK : Ch ⥤ HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient _ _

/-- `K(Ab)` with the tensor product of complexes descended along `qK`. -/
abbrev KT : Type 1 := LocalizedMonoidal qK hEq (Iso.refl (qK.obj (𝟙_ Ch)))

abbrev KAb : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

instance : MonoidalCategory KT := inferInstance
instance : Preadditive KT := inferInstanceAs (Preadditive KAb)
instance : HasZeroObject KT := inferInstanceAs (HasZeroObject KAb)
instance : HasShift KT ℤ := inferInstanceAs (HasShift KAb ℤ)
instance (n : ℤ) : (shiftFunctor KT n).Additive :=
  inferInstanceAs (shiftFunctor KAb n).Additive
instance : Pretriangulated KT := inferInstanceAs (Pretriangulated KAb)

abbrev qT : Ch ⥤ KT := Localization.Monoidal.toMonoidalCategory qK hEq (Iso.refl _)

instance : qT.Additive := inferInstanceAs qK.Additive
instance : qT.Full := inferInstanceAs qK.Full

/-- An abelian group placed in degree `0`. -/
abbrev deg0 (A : ModuleCat.{0} ℤ) : Ch := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A

/-- Homotopic maps between complexes concentrated in degree `0` are equal. -/
theorem eq_of_qK_map_eq {A B : ModuleCat.{0} ℤ} (f g : deg0 A ⟶ deg0 B)
    (h : qT.map f = qT.map g) : f = g := by
  have H := HomotopyCategory.homotopyOfEq _ _ h
  ext
  rw [H.comm 0]
  simp [dNext, prevD, HomologicalComplex.single_obj_d]

/-- `A ≅ Hom(ℤ, A)`, `a ↦ (1 ↦ a)`. -/
def pointEquiv (A : ModuleCat.{0} ℤ) : A ≃+ (𝟙_ (ModuleCat.{0} ℤ) ⟶ A) where
  toFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)
  invFun f := f.hom (1 : ℤ)
  left_inv a := (LinearMap.toSpanSingleton_apply ℤ A a 1).trans (A.isModule.one_smul a)
  right_inv f := by ext; exact A.isModule.one_smul _
  map_add' a b := by ext; simp

/-- `π_0 (A[0]) ≅ A` in `K(Ab)`: `a ↦ (𝟙⟦0⟧ ≅ ℤ[0] --(1 ↦ a)[0]--> A[0])`. -/
def homKZero (A : ModuleCat.{0} ℤ) : A ≃+ ((𝟙_ KT)⟦(0 : ℤ)⟧ ⟶ qT.obj (deg0 A)) :=
  (pointEquiv A).trans
    (((AddEquiv.ofBijective
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).mapAddHom
        (X := 𝟙_ (ModuleCat.{0} ℤ)) (Y := A))
      ⟨Functor.map_injective _, Functor.map_surjective _⟩).trans
      (AddEquiv.ofBijective (qT.mapAddHom (X := deg0 (𝟙_ _)) (Y := deg0 A))
        ⟨fun f g h => eq_of_qK_map_eq f g h, Functor.map_surjective _⟩)).trans
      { toFun := fun x => ((shiftFunctorZero KT ℤ).app (𝟙_ KT)).hom ≫ x
        invFun := fun y => ((shiftFunctorZero KT ℤ).app (𝟙_ KT)).inv ≫ y
        left_inv := fun x => Iso.inv_hom_id_app_assoc (shiftFunctorZero KT ℤ) (𝟙_ KT) x
        right_inv := fun y => Iso.hom_inv_id_app_assoc (shiftFunctorZero KT ℤ) (𝟙_ KT) y
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ })

theorem homKZero_apply (A : ModuleCat.{0} ℤ) (a : A) :
    homKZero A a = ((shiftFunctorZero KT ℤ).app (𝟙_ KT)).hom ≫
      qT.map ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a))) :=
  rfl

/-- Every subring `R ⊆ ℚ` is the localization of `ℤ` at the integers invertible in `R`. -/
theorem isLocalization_subring (R : Subring ℚ) :
    IsLocalization ((IsUnit.submonoid R).comap (Int.castRingHom R)) R where
  map_units y := by
    rw [algebraMap_int_eq]
    exact y.2
  surj z := by
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (z : ℚ).num * u + ((z : ℚ).den : ℤ) * v = 1 := by
      refine ⟨Int.gcdA (z : ℚ).num (z : ℚ).den, Int.gcdB (z : ℚ).num (z : ℚ).den, ?_⟩
      rw [← Int.gcd_eq_gcd_ab]
      exact_mod_cast (z : ℚ).reduced
    have hd : ((z : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (z : ℚ).den_ne_zero
    have hinv : ((z : ℚ).den : ℚ)⁻¹ ∈ R := by
      have e : ((z : ℚ).den : ℚ)⁻¹ = u • (z : ℚ) + v • (1 : ℚ) := by
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
        nth_rw 2 [← Rat.num_div_den (z : ℚ)]
        field_simp
        exact_mod_cast (by linarith : (1 : ℤ) = u * (z : ℚ).num + ((z : ℚ).den : ℤ) * v)
      rw [e]
      exact R.add_mem (R.zsmul_mem z.2 u) (R.zsmul_mem R.one_mem v)
    refine ⟨⟨(z : ℚ).num, ⟨((z : ℚ).den : ℤ), ?_⟩⟩, ?_⟩
    · show IsUnit ((((z : ℚ).den : ℤ) : R))
      exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (by simp [hd]))
    · apply Subtype.ext
      simp only [algebraMap_int_eq, eq_intCast, Subring.coe_mul, Subring.coe_intCast]
      push_cast
      exact Rat.mul_den_eq_num (z : ℚ)
  exists_of_eq {x y} h := by
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [algebraMap_int_eq] at h
    have := congrArg (fun r : R => (r : ℚ)) h
    simpa using this

/-- `IsLocalizedModule` holds trivially between subsingleton modules. -/
theorem isLocalizedModule_of_subsingleton (S : Submonoid ℤ) {M M' : Type*} [AddCommGroup M]
    [AddCommGroup M'] [Subsingleton M] [Subsingleton M'] (f : M →ₗ[ℤ] M') :
    IsLocalizedModule S f where
  map_units _ := isUnit_of_subsingleton _
  surj _ := ⟨(0, 1), Subsingleton.elim _ _⟩
  exists_of_eq _ := ⟨1, Subsingleton.elim _ _⟩

/-- In `Ch`, `𝟙⟦k⟧ = ℤ[-k]` has no nonzero map to `A[0]` for `k ≠ 0`. -/
theorem subsingleton_hom_shift_ch (k : ℤ) (hk : k ≠ 0) (A : ModuleCat.{0} ℤ) :
    Subsingleton ((𝟙_ Ch)⟦k⟧ ⟶ deg0 A) := by
  constructor
  intro f g
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    apply IsZero.eq_of_src
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} ℤ))
      (0 + k) (by simpa using hk)
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _

/-- In `KT`, `π_k (A[0]) = 0` for `k ≠ 0`. -/
theorem subsingleton_hom_shift (k : ℤ) (hk : k ≠ 0) (A : ModuleCat.{0} ℤ) :
    Subsingleton ((𝟙_ KT)⟦k⟧ ⟶ qT.obj (deg0 A)) := by
  have := subsingleton_hom_shift_ch k hk A
  constructor
  intro f g
  have e : (𝟙_ KT)⟦k⟧ ≅ qT.obj ((𝟙_ Ch)⟦k⟧) := (qK.commShiftIso k).symm.app (𝟙_ Ch)
  obtain ⟨f', hf'⟩ := qT.map_surjective (e.inv ≫ f)
  obtain ⟨g', hg'⟩ := qT.map_surjective (e.inv ≫ g)
  have h : e.inv ≫ f = e.inv ≫ g := by rw [← hf', ← hg', Subsingleton.elim f' g']
  simpa using h

/-- The inclusion `ℤ → R` as a map of abelian groups. -/
def castHom (R : Subring ℚ) : 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ R :=
  ModuleCat.ofHom (Algebra.linearMap ℤ R)

/-- The unit `ℤ[0] → R[0]` in `KT`. -/
def unitK (R : Subring ℚ) : 𝟙_ KT ⟶ qT.obj (deg0 (ModuleCat.of ℤ R)) :=
  qT.map ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (castHom R))

theorem homKZero_comp (R : Subring ℚ) (n : ℤ) :
    homKZero (𝟙_ (ModuleCat.{0} ℤ)) n ≫ unitK R = homKZero (ModuleCat.of ℤ R) (n : R) := by
  rw [homKZero_apply, homKZero_apply, unitK]
  refine (Category.assoc _ _ _).trans (congrArg _ ((qT.map_comp _ _).symm.trans
    (congrArg qT.map (((HomologicalComplex.single _ _ 0).map_comp _ _).symm.trans
      (congrArg _ ?_)))))
  ext
  simp only [castHom]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
    one_smul, one_smul]
  show (((algebraMap ℤ R n : R)) : ℚ) = ((n : R) : ℚ)
  rw [algebraMap_int_eq, eq_intCast]

/-- The Moore object `S_R = R[0]` in `KT` with unit `(ℤ ↪ R)[0]`. -/
def subringMooreK (R : Subring ℚ) : SubringMooreSpectrum KT R where
  obj := qT.obj (deg0 (ModuleCat.of ℤ R))
  unit := unitK R
  isLocalizedModule k := by
    by_cases hk : k = 0
    · subst hk
      have := isLocalization_subring R
      have e : (Preadditive.rightComp ((𝟙_ KT)⟦(0 : ℤ)⟧) (unitK R)).toIntLinearMap =
          (homKZero (ModuleCat.of ℤ R)).toIntLinearEquiv.toLinearMap ∘ₗ
            (Algebra.linearMap ℤ R ∘ₗ
              (homKZero (𝟙_ (ModuleCat.{0} ℤ))).symm.toIntLinearEquiv.toLinearMap) := by
        refine LinearMap.ext fun x => ?_
        obtain ⟨n, rfl⟩ := (homKZero (𝟙_ (ModuleCat.{0} ℤ))).surjective x
        show homKZero _ n ≫ unitK R = homKZero (ModuleCat.of ℤ R)
          (Algebra.linearMap ℤ R ((homKZero (𝟙_ (ModuleCat.{0} ℤ))).symm (homKZero _ n)))
        rw [AddEquiv.symm_apply_apply, homKZero_comp, Algebra.linearMap_apply, algebraMap_int_eq,
          eq_intCast]
      rw [e]
      have h₁ := IsLocalizedModule.of_linearEquiv_right
        ((IsUnit.submonoid R).comap (Int.castRingHom R)) (Algebra.linearMap ℤ R)
        (homKZero (𝟙_ (ModuleCat.{0} ℤ))).symm.toIntLinearEquiv
      exact IsLocalizedModule.of_linearEquiv _ _ _ (hf := h₁)
    · have : Subsingleton ((𝟙_ KT)⟦k⟧ ⟶ 𝟙_ KT) := subsingleton_hom_shift k hk (𝟙_ _)
      have := subsingleton_hom_shift k hk (ModuleCat.of ℤ R)
      exact isLocalizedModule_of_subsingleton _ _

/-- The rationalization Moore object `S_ℚ = ℚ[0]` in `KT`, unit `ℤ[0] → ℚ[0]`. -/
def rationalMooreK : SubringMooreSpectrum KT ⊤ :=
  subringMooreK ⊤

/-- `ℤ[0] → ℚ[0]` is not an isomorphism in `K(Ab)`: `1/2` is not in the image of `π_0`. -/
theorem unitK_not_isIso : ¬ IsIso (unitK ⊤) := by
  rintro ⟨v, -, hv⟩
  let half : (⊤ : Subring ℚ) := ⟨1 / 2, Subring.mem_top _⟩
  let y := homKZero (ModuleCat.of ℤ (⊤ : Subring ℚ)) half
  let n : ℤ := (homKZero (𝟙_ (ModuleCat.{0} ℤ))).symm (y ≫ v)
  have h1 : homKZero (ModuleCat.of ℤ (⊤ : Subring ℚ)) (n : (⊤ : Subring ℚ)) = y := by
    rw [← homKZero_comp, AddEquiv.apply_symm_apply]
    exact (Category.assoc _ _ _).trans ((congrArg _ hv).trans (Category.comp_id _))
  have h2 : ((n : ℤ) : ℚ) = 1 / 2 := congrArg Subtype.val ((homKZero _).injective h1)
  have h3 : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [h2]; norm_num
    exact_mod_cast this
  omega

/-- The rationalization `ℤ[0] → ℚ[0] ⊗ ℤ[0]` of the unit is not an isomorphism. -/
theorem hurewicz_not_isIso : ¬ IsIso (rationalMooreK.hurewicz (𝟙_ KT)) := by
  intro h
  apply unitK_not_isIso
  have e : unitK ⊤ = (ρ_ (𝟙_ KT)).inv ≫ ((λ_ (𝟙_ KT)).hom ≫
      rationalMooreK.hurewicz (𝟙_ KT)) ≫ (ρ_ rationalMooreK.obj).hom := by
    simp [SubringMooreSpectrum.hurewicz, rationalMooreK, subringMooreK]
  rw [e]
  exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso'
    (IsIso.comp_isIso' (Iso.isIso_hom _) h) (Iso.isIso_hom (ρ_ rationalMooreK.obj)))

/-- `S_{ℚ/ℤ}` in `K(Ab)`: the cofiber of the rationalization `ℤ[0] → S_ℚ ⊗ ℤ[0]` of the unit
(a cone, chosen by the triangulated structure: it is `ℚ/ℤ` up to isomorphism), with its triangle
`ℤ[0] → ℚ[0] ⊗ ℤ[0] → S_{ℚ/ℤ} → ℤ[1]`. -/
def ratModIntCofiber : RationalizationCofiber rationalMooreK (𝟙_ KT) :=
  let h := distinguished_cocone_triangle (rationalMooreK.hurewicz (𝟙_ KT))
  { obj := h.choose
    quot := h.choose_spec.choose
    bdry := h.choose_spec.choose_spec.choose
    distinguished := h.choose_spec.choose_spec.choose_spec }

/-- Non-degeneracy: `S_{ℚ/ℤ}` is not a zero object (`ℤ[0]` is not rational). -/
theorem ratModIntCofiber_not_isZero : ¬ IsZero ratModIntCofiber.obj := fun hz =>
  hurewicz_not_isIso ((Triangle.isZero₃_iff_isIso₁ _ ratModIntCofiber.distinguished).1 hz)

end HT.Witnesses.AlgebraicTopology.KTheory.Connective.ChernCharacter
