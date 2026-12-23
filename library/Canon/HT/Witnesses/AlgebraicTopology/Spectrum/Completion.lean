import Canon.AlgebraicTopology.Spectrum.Completion
import Canon.AlgebraicTopology.Spectrum.Completion.Sanity
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.CategoryTheory.Limits.Preserves.Finite

open CategoryTheory Limits MonoidalCategory CategoryTheory.Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Completion


abbrev Ch : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

abbrev KH : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

abbrev Q : Ch ⥤ KH := HomotopyCategory.quotient _ _

abbrev hEq : MorphismProperty Ch := HomologicalComplex.homotopyEquivalences _ _

def whiskerLeftHomotopy (K : Ch) {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) :
    Homotopy (K ◁ f) (K ◁ g) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _

def whiskerRightHomotopy {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) (K : Ch) :
    Homotopy (f ▷ K) (g ▷ K) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) _ _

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

abbrev KAb : Type 1 := LocalizedMonoidal Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))

instance : HasZeroObject KAb := inferInstanceAs (HasZeroObject KH)

instance : Preadditive KAb := inferInstanceAs (Preadditive KH)

instance : HasShift KAb ℤ := inferInstanceAs (HasShift KH ℤ)

instance (n : ℤ) : (shiftFunctor KAb n).Additive :=
  inferInstanceAs (shiftFunctor KH n).Additive

instance : Pretriangulated KAb := inferInstanceAs (Pretriangulated KH)


def piEvalIsLimit (F : ℕ → Ch) (i : ℤ) :
    IsLimit ((HomologicalComplex.eval _ _ i).mapCone (limit.cone (Discrete.functor F))) :=
  isLimitOfPreserves _ (limit.isLimit _)

def piHomotopyHom {F : ℕ → Ch} {Y : Ch} (h : ∀ n, ∀ i j, Y.X i ⟶ (F n).X j) (i j : ℤ) :
    Y.X i ⟶ (∏ᶜ F).X j :=
  (piEvalIsLimit F j).lift ⟨Y.X i, Discrete.natTrans fun n => h n.as i j⟩

@[reassoc]
theorem piHomotopyHom_π {F : ℕ → Ch} {Y : Ch} (h : ∀ n, ∀ i j, Y.X i ⟶ (F n).X j)
    (i j : ℤ) (n : ℕ) : piHomotopyHom h i j ≫ (Pi.π F n).f j = h n i j :=
  (piEvalIsLimit F j).fac _ ⟨n⟩

theorem pi_hom_ext {F : ℕ → Ch} {A : ModuleCat.{0} ℤ} {i : ℤ} {a b : A ⟶ (∏ᶜ F).X i}
    (hab : ∀ n, a ≫ (Pi.π F n).f i = b ≫ (Pi.π F n).f i) : a = b :=
  (piEvalIsLimit F i).hom_ext fun n => hab n.as

def piHomotopy {F : ℕ → Ch} {Y : Ch} (g g' : Y ⟶ ∏ᶜ F)
    (h : ∀ n, Homotopy (g ≫ Pi.π F n) (g' ≫ Pi.π F n)) : Homotopy g g' where
  hom := piHomotopyHom fun n => (h n).hom
  zero i j hij := pi_hom_ext fun n => by
    rw [piHomotopyHom_π, (h n).zero i j hij, zero_comp]
  comm i := pi_hom_ext fun n => by
    have hc := (h n).comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at hc ⊢
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hc
    rw [hc, Preadditive.add_comp, Preadditive.add_comp, Category.assoc, piHomotopyHom_π,
      Category.assoc, ← HomologicalComplex.Hom.comm, piHomotopyHom_π_assoc]

def piIsLimit (F : ℕ → Ch) :
    IsLimit (Fan.mk (Q.obj (∏ᶜ F)) fun n => Q.map (Pi.π F n) :
      Fan fun n => (Q.obj (F n) : KH)) :=
  Fan.IsLimit.mk _
    (fun t => Q.map (Pi.lift fun n => (Q.map_surjective (t.proj n)).choose))
    (fun t n => (Q.map_comp _ _).symm.trans (by
      rw [Pi.lift_π]
      exact (Q.map_surjective (t.proj n)).choose_spec))
    (fun t m hm => by
      obtain ⟨m', rfl⟩ := Q.map_surjective m
      refine HomotopyCategory.eq_of_homotopy _ _ (piHomotopy _ _ fun n =>
        HomotopyCategory.homotopyOfEq _ _ ?_)
      rw [Pi.lift_π, (Q.map_surjective (t.proj n)).choose_spec, Q.map_comp]
      exact hm n)

instance (f : ℕ → KH) : HasLimit (Discrete.functor f) :=
  HasLimit.mk ⟨_, piIsLimit fun n => (f n).as⟩

instance : HasProductsOfShape ℕ KH :=
  ⟨fun G => hasLimit_of_iso (Discrete.natIsoFunctor (F := G)).symm⟩

instance : HasProductsOfShape ℕ KAb := inferInstanceAs (HasProductsOfShape ℕ KH)


section Generic

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  (p : ℕ) [Fact p.Prime]

def mooreOf (n : ℕ) : MooreSpectrum C p n :=
  let h := distinguished_cocone_triangle (((p : ℤ) ^ n) • 𝟙 (𝟙_ C))
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

theorem exists_reduction (n : ℕ) : ∃ r : (mooreOf (C := C) p (n + 1)).obj ⟶ (mooreOf p n).obj,
    (mooreOf p (n + 1)).incl ≫ r = 𝟙 _ ≫ (mooreOf p n).incl ∧
    (mooreOf p (n + 1)).bdry ≫ ((p : ℤ) • 𝟙 (𝟙_ C))⟦(1 : ℤ)⟧' = r ≫ (mooreOf p n).bdry :=
  complete_distinguished_triangle_morphism _ _ (mooreOf p (n + 1)).distinguished
    (mooreOf p n).distinguished ((p : ℤ) • 𝟙 (𝟙_ C)) (𝟙 _) (by
      show ((p : ℤ) ^ (n + 1) • 𝟙 (𝟙_ C)) ≫ 𝟙 _ = ((p : ℤ) • 𝟙 (𝟙_ C)) ≫ ((p : ℤ) ^ n • 𝟙 _)
      rw [Category.comp_id, Preadditive.zsmul_comp, Category.id_comp, smul_smul, pow_succ'])

def mooreTowerOf : MooreTower C p where
  moore n := mooreOf p n
  tower n := (exists_reduction p n).choose
  incl_tower n := by rw [(exists_reduction p n).choose_spec.1, Category.id_comp]
  tower_bdry n := (exists_reduction p n).choose_spec.2.symm

variable [HasProductsOfShape ℕ C]

theorem reductions_oneSubShift (T : MooreTower C p) (X : C) :
    (Pi.lift fun n => (ρ_ X).inv ≫ X ◁ (T.moore n).incl) ≫ (𝟙 _ - T.towerShift X) = 0 := by
  refine Pi.hom_ext _ _ fun n => ?_
  simp only [Category.assoc, Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp,
    MooreTower.towerShift, Pi.lift_π, Pi.lift_π_assoc, zero_comp,
    ← MonoidalCategory.whiskerLeft_comp, T.incl_tower, sub_self]

def pCompletionOf (T : MooreTower C p) (X : C) : PCompletion T X :=
  let h := distinguished_cocone_triangle₁ (𝟙 _ - T.towerShift X)
  let hη := Triangle.coyoneda_exact₂ _ h.choose_spec.choose_spec.choose_spec _
    (reductions_oneSubShift p T X)
  { obj := h.choose
    toProd := h.choose_spec.choose
    δ := h.choose_spec.choose_spec.choose
    distinguished := h.choose_spec.choose_spec.choose_spec
    η := hη.choose
    η_toProd := hη.choose_spec.symm }

end Generic


theorem zsmul_id_comp_zsmul_id {D : Type*} [Category* D] [Preadditive D] (X : D) (a b : ℤ) :
    (a • 𝟙 X) ≫ (b • 𝟙 X) = (b * a) • 𝟙 X := by
  rw [Preadditive.comp_zsmul, Category.comp_id, smul_smul]

abbrev deg0 (A : ModuleCat.{0} ℤ) : Ch := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A

def pointEquiv (A : ModuleCat.{0} ℤ) : A ≃+ (𝟙_ (ModuleCat.{0} ℤ) ⟶ A) where
  toFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)
  invFun f := f.hom (1 : ℤ)
  left_inv a := (LinearMap.toSpanSingleton_apply ℤ A a 1).trans (A.isModule.one_smul a)
  right_inv f := by ext; exact A.isModule.one_smul _
  map_add' a b := by ext; simp

def singleEquiv (A : ModuleCat.{0} ℤ) : (𝟙_ (ModuleCat.{0} ℤ) ⟶ A) ≃+ (𝟙_ Ch ⟶ deg0 A) :=
  AddEquiv.ofBijective
    ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).mapAddHom
      (X := 𝟙_ (ModuleCat.{0} ℤ)) (Y := A))
    ⟨fun _ _ h =>
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_injective h,
      fun g => (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_surjective g⟩

theorem eq_of_homotopy_deg0 {A : ModuleCat.{0} ℤ} {f g : 𝟙_ Ch ⟶ deg0 A} (h : Homotopy f g) :
    f = g := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    rw [h.comm 0, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)]
    have h₁ : h.hom 1 0 = 0 := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{0} ℤ)) 1 (by decide)).eq_of_src _ _
    have h₂ : h.hom 0 (-1) = 0 := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      A (-1) (by decide)).eq_of_tgt _ _
    rw [h₁, h₂, comp_zero, zero_comp, zero_add, zero_add]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _

def kHomEquiv (A : ModuleCat.{0} ℤ) : (𝟙_ Ch ⟶ deg0 A) ≃+ (Q.obj (𝟙_ Ch) ⟶ Q.obj (deg0 A)) :=
  AddEquiv.ofBijective (Q.mapAddHom (X := 𝟙_ Ch) (Y := deg0 A))
    ⟨fun _ _ hfg => eq_of_homotopy_deg0 (HomotopyCategory.homotopyOfEq _ _ hfg),
      Functor.map_surjective _⟩

def unitEquiv : ℤ ≃+ (𝟙_ KAb ⟶ 𝟙_ KAb) :=
  (pointEquiv (𝟙_ (ModuleCat.{0} ℤ))).trans ((singleEquiv _).trans (kHomEquiv _))

theorem unitEquiv_one : unitEquiv (1 : ℤ) = 𝟙 (𝟙_ KAb) := by
  have hp : pointEquiv (𝟙_ (ModuleCat.{0} ℤ)) (1 : ℤ) = 𝟙 _ := by
    ext
    simp [pointEquiv]
  change Q.map ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
    (pointEquiv (𝟙_ (ModuleCat.{0} ℤ)) (1 : ℤ))) = 𝟙 (Q.obj (𝟙_ Ch))
  rw [hp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem unitEquiv_apply (a : ℤ) : unitEquiv a = a • 𝟙 (𝟙_ KAb) := by
  rw [← unitEquiv_one, ← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]

theorem unit_endo_eq_zsmul (g : 𝟙_ KAb ⟶ 𝟙_ KAb) : ∃ n : ℤ, g = n • 𝟙 (𝟙_ KAb) := by
  obtain ⟨a, rfl⟩ := unitEquiv.surjective g
  exact ⟨a, unitEquiv_apply a⟩

theorem zsmul_unit_eq_zero {a : ℤ} (h : a • 𝟙 (𝟙_ KAb) = 0) : a = 0 :=
  unitEquiv.injective (by rw [unitEquiv_apply, h, map_zero])

theorem moore_incl_ne_zero (M : MooreSpectrum KAb 2 1) : M.incl ≠ 0 := fun h0 => by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ M.distinguished (𝟙 (𝟙_ KAb))
    (by simp only [Triangle.mk_mor₂, h0]; exact Category.id_comp _)
  obtain ⟨a, rfl⟩ := unit_endo_eq_zsmul g
  simp only [Triangle.mk_mor₁, pow_one] at hg
  have h2 : 𝟙 (𝟙_ KAb) = (2 * a) • 𝟙 (𝟙_ KAb) := hg.trans (zsmul_id_comp_zsmul_id _ _ _)
  have h1 : (2 * a - 1) • 𝟙 (𝟙_ KAb) = 0 := by
    rw [sub_smul, one_smul, ← h2, sub_self]
  have := zsmul_unit_eq_zero h1
  omega


def moore2 : MooreSpectrum KAb 2 1 := mooreOf 2 1

theorem moore2_not_isZero : ¬ IsZero moore2.obj := fun hz =>
  moore_incl_ne_zero moore2 (hz.eq_of_tgt _ _)

def tower2 : MooreTower KAb 2 := mooreTowerOf 2

def unitHat2 : PCompletion tower2 (𝟙_ KAb) := pCompletionOf 2 tower2 (𝟙_ KAb)

theorem unitHat2_not_isZero : ¬ IsZero unitHat2.obj := fun hz => by
  have h := Sanity.pCompletion_η_π unitHat2 1
  rw [hz.eq_of_tgt unitHat2.η 0, zero_comp] at h
  apply moore_incl_ne_zero (tower2.moore 1)
  have h' := congrArg (· ≫ (λ_ (tower2.moore 1).obj).hom) h
  simp only [zero_comp, Category.assoc, leftUnitor_naturality, ← unitors_inv_equal,
    Iso.inv_hom_id_assoc] at h'
  exact h'.symm

end HT.Witnesses.AlgebraicTopology.Spectrum.Completion
