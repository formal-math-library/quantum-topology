import Canon.CategoryTheory.Dagger.Pivotal
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CategoryTheory.DaggerPivotalWidening.DaggerPivot

open MonoidalCategory

noncomputable section

structure Par where
  r : ℂ
  c : ℂ
  hr : r ≠ 0
  hc : c ≠ 0

structure WL (p : Par) where
  as : ℤ

structure WL.Hom {p : Par} (X Y : WL p) where
  eq : X.as = Y.as
  val : ℂ

instance WL.categoryStruct (p : Par) : CategoryStruct (WL p) where
  Hom := WL.Hom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨(WL.Hom.eq f).trans (WL.Hom.eq g), WL.Hom.val f * WL.Hom.val g⟩

namespace WL

variable {p : Par}

def v {X Y : WL p} (f : X ⟶ Y) : ℂ := WL.Hom.val f

def mk' {X Y : WL p} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y := WL.Hom.mk h z

theorem v_eq {X Y : WL p} (f : X ⟶ Y) : X.as = Y.as := WL.Hom.eq f

theorem hom_ext' {X Y : WL p} : ∀ {f g : WL.Hom X Y}, f.val = g.val → f = g
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem hom_ext {X Y : WL p} {f g : X ⟶ Y} (h : v f = v g) : f = g := hom_ext' h

@[simp] theorem v_mk' {X Y : WL p} (h : X.as = Y.as) (z : ℂ) : v (mk' h z) = z := rfl
@[simp] theorem v_id (X : WL p) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : WL p} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

instance category : Category (WL p) where
  id_comp _ := hom_ext (by simp)
  comp_id _ := hom_ext (by simp)
  assoc _ _ _ := hom_ext (by simp [mul_assoc])

def isoOfEq {X Y : WL p} (h : X.as = Y.as) (z : ℂ) (hz : z ≠ 0) : X ≅ Y where
  hom := mk' h z
  inv := mk' h.symm z⁻¹
  hom_inv_id := hom_ext (by simp [hz])
  inv_hom_id := hom_ext (by simp [hz])

instance monoidalStruct : MonoidalCategoryStruct (WL p) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := mk' (congrArg (X.as + ·) (v_eq f)) (v f)
  whiskerRight f Y := mk' (congrArg (· + Y.as) (v_eq f)) (v f)
  tensorHom f g := mk' (congrArg₂ (· + ·) (v_eq f) (v_eq g)) (v f * v g)
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as) 1 one_ne_zero
  leftUnitor X := isoOfEq (zero_add X.as) p.c p.hc
  rightUnitor X := isoOfEq (add_zero X.as) p.c p.hc

@[simp] theorem tensorObj_as (X Y : WL p) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem tensorUnit_as : (𝟙_ (WL p)).as = 0 := rfl
@[simp] theorem v_whiskerLeft (X : WL p) {Y Z : WL p} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : WL p} (f : X ⟶ Y) (Z : WL p) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : WL p} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : WL p) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : WL p) : v (α_ X Y Z).inv = 1⁻¹ := rfl
@[simp] theorem v_leftUnitor_hom (X : WL p) : v (λ_ X).hom = p.c := rfl
@[simp] theorem v_leftUnitor_inv (X : WL p) : v (λ_ X).inv = p.c⁻¹ := rfl
@[simp] theorem v_rightUnitor_hom (X : WL p) : v (ρ_ X).hom = p.c := rfl
@[simp] theorem v_rightUnitor_inv (X : WL p) : v (ρ_ X).inv = p.c⁻¹ := rfl

instance monoidal : MonoidalCategory (WL p) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp [mul_comm])
  rightUnitor_naturality _ := hom_ext (by simp [mul_comm])
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

instance dagger : DaggerCategory (WL p) where
  dagger f := mk' (v_eq f).symm (star (v f))
  dagger_id _ := hom_ext (by simp)
  dagger_comp _ _ := hom_ext (by simp [mul_comm])
  dagger_dagger _ := hom_ext (by simp)

@[simp] theorem v_dagger {X Y : WL p} (f : X ⟶ Y) : v f† = star (v f) := rfl

@[instance_reducible] def pairing (X : WL p) : ExactPairing (⟨-X.as⟩ : WL p) X where
  coevaluation' := mk' (neg_add_cancel X.as).symm (p.r ^ X.as)
  evaluation' := mk' (add_neg_cancel X.as) (p.r ^ X.as)⁻¹
  coevaluation_evaluation' := hom_ext (by simp [zpow_ne_zero X.as p.hr, p.hc])
  evaluation_coevaluation' := hom_ext (by simp [zpow_ne_zero X.as p.hr, p.hc])

instance leftRigid : LeftRigidCategory (WL p) where
  leftDual X := { leftDual := ⟨-X.as⟩, exact := pairing X }

@[simp] theorem leftDual_as (X : WL p) : (ᘁX).as = -X.as := rfl
@[simp] theorem v_coev (X : WL p) : v (η_ (ᘁX) X) = p.r ^ X.as := rfl
@[simp] theorem v_ev (X : WL p) : v (ε_ (ᘁX) X) = (p.r ^ X.as)⁻¹ := rfl

end WL

open WL

def pWide : Par := ⟨Complex.I, 2, Complex.I_ne_zero, two_ne_zero⟩
def pPrint : Par := ⟨Complex.I, 1, Complex.I_ne_zero, one_ne_zero⟩

@[simp] theorem pWide_r : pWide.r = Complex.I := rfl
@[simp] theorem pWide_c : pWide.c = 2 := rfl
@[simp] theorem pPrint_r : pPrint.r = Complex.I := rfl
@[simp] theorem pPrint_c : pPrint.c = 1 := rfl

theorem star_I : star Complex.I = -Complex.I := by
  rw [Complex.star_def, Complex.conj_I]

theorem v_daggerPivot {p : Par} (A : WL p) :
    v (daggerPivot A) = p.c⁻¹ * p.r ^ (-A.as) * star (p.r ^ A.as) * p.c := by
  simp [daggerPivot]
  ring

theorem v_daggerPivot_pWide : v (daggerPivot (⟨1⟩ : WL pWide)) = -1 := by
  rw [v_daggerPivot]
  simp [star_I]
  field_simp
  norm_num

theorem not_isDaggerMonoidal_pWide : ¬ IsDaggerMonoidal (WL pWide) := by
  intro h
  have := congrArg v (h.isUnitary_leftUnitor (⟨0⟩ : WL pWide)).hom_dagger_id
  norm_num at this

theorem daggerPivot_pWide_and_not_isDaggerMonoidal :
    v (daggerPivot (⟨1⟩ : WL pWide)) = -1 ∧ ¬ IsDaggerMonoidal (WL pWide) :=
  ⟨v_daggerPivot_pWide, not_isDaggerMonoidal_pWide⟩

theorem dagger_tensorHom_pWide {X₁ Y₁ X₂ Y₂ : WL pWide} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g)† = f† ⊗ₘ g† :=
  hom_ext (by simp)

theorem isDaggerMonoidal_pPrint : IsDaggerMonoidal (WL pPrint) where
  dagger_tensorHom _ _ := hom_ext (by simp)
  isUnitary_associator _ _ _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_leftUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_rightUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩

theorem v_daggerPivot_pPrint : v (daggerPivot (⟨1⟩ : WL pPrint)) = -1 := by
  rw [v_daggerPivot]
  simp [star_I]

end

end CategoryTheory.DaggerPivotalWidening.DaggerPivot
