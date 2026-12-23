import Canon.CategoryTheory.Dagger.Pivotal
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CategoryTheory.DaggerPivotalWidening.DaggerTrace

open MonoidalCategory

noncomputable section

structure Par where
  c : ℂ
  w : ℂ
  hc : c ≠ 0
  hw : w ≠ 0

structure WT (p : Par) where
  as : ℤ

structure WT.Hom {p : Par} (X Y : WT p) where
  eq : X.as = Y.as
  val : ℂ

instance WT.categoryStruct (p : Par) : CategoryStruct (WT p) where
  Hom := WT.Hom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨(WT.Hom.eq f).trans (WT.Hom.eq g), WT.Hom.val f * WT.Hom.val g⟩

namespace WT

variable {p : Par}

def v {X Y : WT p} (f : X ⟶ Y) : ℂ := WT.Hom.val f

def mk' {X Y : WT p} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y := WT.Hom.mk h z

theorem v_eq {X Y : WT p} (f : X ⟶ Y) : X.as = Y.as := WT.Hom.eq f

theorem hom_ext' {X Y : WT p} : ∀ {f g : WT.Hom X Y}, f.val = g.val → f = g
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem hom_ext {X Y : WT p} {f g : X ⟶ Y} (h : v f = v g) : f = g := hom_ext' h

@[simp] theorem v_mk' {X Y : WT p} (h : X.as = Y.as) (z : ℂ) : v (mk' h z) = z := rfl
@[simp] theorem v_id (X : WT p) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : WT p} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

instance category : Category (WT p) where
  id_comp _ := hom_ext (by simp)
  comp_id _ := hom_ext (by simp)
  assoc _ _ _ := hom_ext (by simp [mul_assoc])

def isoOfEq {X Y : WT p} (h : X.as = Y.as) (z : ℂ) (hz : z ≠ 0) : X ≅ Y where
  hom := mk' h z
  inv := mk' h.symm z⁻¹
  hom_inv_id := hom_ext (by simp [hz])
  inv_hom_id := hom_ext (by simp [hz])

instance monoidalStruct : MonoidalCategoryStruct (WT p) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := mk' (congrArg (X.as + ·) (v_eq f)) (v f)
  whiskerRight f Y := mk' (congrArg (· + Y.as) (v_eq f)) (v f)
  tensorHom f g := mk' (congrArg₂ (· + ·) (v_eq f) (v_eq g)) (v f * v g)
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as) 1 one_ne_zero
  leftUnitor X := isoOfEq (zero_add X.as) p.c p.hc
  rightUnitor X := isoOfEq (add_zero X.as) p.c p.hc

@[simp] theorem tensorObj_as (X Y : WT p) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem tensorUnit_as : (𝟙_ (WT p)).as = 0 := rfl
@[simp] theorem v_whiskerLeft (X : WT p) {Y Z : WT p} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : WT p} (f : X ⟶ Y) (Z : WT p) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : WT p} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : WT p) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : WT p) : v (α_ X Y Z).inv = 1⁻¹ := rfl
@[simp] theorem v_leftUnitor_hom (X : WT p) : v (λ_ X).hom = p.c := rfl
@[simp] theorem v_leftUnitor_inv (X : WT p) : v (λ_ X).inv = p.c⁻¹ := rfl
@[simp] theorem v_rightUnitor_hom (X : WT p) : v (ρ_ X).hom = p.c := rfl
@[simp] theorem v_rightUnitor_inv (X : WT p) : v (ρ_ X).inv = p.c⁻¹ := rfl

instance monoidal : MonoidalCategory (WT p) where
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

instance dagger : DaggerCategory (WT p) where
  dagger f := mk' (v_eq f).symm (star (v f))
  dagger_id _ := hom_ext (by simp)
  dagger_comp _ _ := hom_ext (by simp [mul_comm])
  dagger_dagger _ := hom_ext (by simp)

@[simp] theorem v_dagger {X Y : WT p} (f : X ⟶ Y) : v f† = star (v f) := rfl

theorem eq_inv_mul_mul (z : ℂ) : z = p.c⁻¹ * (z * p.c) := by
  rw [mul_comm z, ← mul_assoc, inv_mul_cancel₀ p.hc, one_mul]

def rightTrace (p : Par) : RightTrace (WT p) where
  trace X A B f := mk' (by
      have h : A.as + X.as = B.as + X.as := v_eq f
      exact add_right_cancel h) (p.w ^ X.as * v f)
  tightening _ _ _ _ _ _ _ _ := hom_ext (by simp only [v_comp, v_mk', v_whiskerRight]; ring)
  sliding {X Y A B} f g := by
    obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    obtain rfl : y = x := v_eq g
    exact hom_ext (by simp only [v_comp, v_mk', v_whiskerLeft]; ring)
  vanishing_unit _ := hom_ext (by simp; exact eq_inv_mul_mul _)
  vanishing_tensor _ _ _ _ _ := hom_ext (by simp [zpow_add₀ p.hw]; ring)
  strength _ _ _ _ _ _ _ := hom_ext (by simp; ring)

def leftTrace (p : Par) : LeftTrace (WT p) where
  trace X A B f := mk' (by
      have h : X.as + A.as = X.as + B.as := v_eq f
      exact add_left_cancel h) (p.w ^ X.as * v f)
  tightening _ _ _ _ _ _ _ _ := hom_ext (by simp only [v_comp, v_mk', v_whiskerLeft]; ring)
  sliding {X Y A B} f g := by
    obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    obtain rfl : y = x := v_eq g
    exact hom_ext (by simp only [v_comp, v_mk', v_whiskerRight]; ring)
  vanishing_unit _ := hom_ext (by simp; exact eq_inv_mul_mul _)
  vanishing_tensor _ _ _ _ _ := hom_ext (by simp [zpow_add₀ p.hw]; ring)
  strength _ _ _ _ _ _ _ := hom_ext (by simp; ring)

@[simp] theorem v_rightTrace (X : WT p) {A B : WT p} (f : A ⊗ X ⟶ B ⊗ X) :
    v ((rightTrace p).trace X f) = p.w ^ X.as * v f := rfl
@[simp] theorem v_leftTrace (X : WT p) {A B : WT p} (f : X ⊗ A ⟶ X ⊗ B) :
    v ((leftTrace p).trace X f) = p.w ^ X.as * v f := rfl

end WT

open WT

def pWide : Par := ⟨2, 2, two_ne_zero, two_ne_zero⟩
def pPrint : Par := ⟨1, 2, one_ne_zero, two_ne_zero⟩

@[simp] theorem pWide_c : pWide.c = 2 := rfl
@[simp] theorem pWide_w : pWide.w = 2 := rfl
@[simp] theorem pPrint_c : pPrint.c = 1 := rfl
@[simp] theorem pPrint_w : pPrint.w = 2 := rfl

theorem rightTrace_isDagger_pWide : (rightTrace pWide).IsDagger := fun _ _ _ _ =>
  hom_ext (by simp [star_zpow₀])

theorem leftTrace_isDagger_pWide : (leftTrace pWide).IsDagger := fun _ _ _ _ =>
  hom_ext (by simp [star_zpow₀])

theorem not_isDaggerMonoidal_pWide : ¬ IsDaggerMonoidal (WT pWide) := by
  intro h
  have := congrArg v (h.isUnitary_leftUnitor (⟨0⟩ : WT pWide)).hom_dagger_id
  norm_num at this

theorem isDagger_pWide_and_not_isDaggerMonoidal :
    (rightTrace pWide).IsDagger ∧ (leftTrace pWide).IsDagger ∧
      ¬ IsDaggerMonoidal (WT pWide) :=
  ⟨rightTrace_isDagger_pWide, leftTrace_isDagger_pWide, not_isDaggerMonoidal_pWide⟩

theorem not_rightTrace_isDagger_weightI :
    ¬ (rightTrace ⟨2, Complex.I, two_ne_zero, Complex.I_ne_zero⟩).IsDagger := by
  intro h
  have := congrArg v (h ⟨1⟩ (𝟙 ((⟨0⟩ : WT ⟨2, Complex.I, two_ne_zero, Complex.I_ne_zero⟩) ⊗ ⟨1⟩)))
  simp [Complex.star_def, Complex.conj_I] at this
  norm_num [Complex.ext_iff] at this

theorem isDaggerMonoidal_pPrint : IsDaggerMonoidal (WT pPrint) where
  dagger_tensorHom _ _ := hom_ext (by simp)
  isUnitary_associator _ _ _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_leftUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_rightUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩

theorem isDagger_pPrint : (rightTrace pPrint).IsDagger ∧ (leftTrace pPrint).IsDagger :=
  ⟨fun _ _ _ _ => hom_ext (by simp [star_zpow₀]), fun _ _ _ _ => hom_ext (by simp [star_zpow₀])⟩

end

end CategoryTheory.DaggerPivotalWidening.DaggerTrace
