import Canon.CategoryTheory.Monoidal.Center.Unitary

namespace UnitaryDiscrete

open CategoryTheory MonoidalCategory

structure Lines where
  n : ℤ

abbrev LHom (a b : Lines) : Type := {c : ℂ // a.n ≠ b.n → c = 0}

instance : Category Lines where
  Hom := LHom
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {a b _} f g := ⟨f.1 * g.1, fun h => by
    by_cases hab : a.n = b.n
    · rw [g.2 (fun e => h (hab.trans e)), mul_zero]
    · rw [f.2 hab, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

@[simp] theorem val_id (a : Lines) : (𝟙 a : a ⟶ a).1 = 1 := rfl

@[simp] theorem val_comp {a b c : Lines} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).1 = f.1 * g.1 := rfl

def eqIso {a b : Lines} (h : a.n = b.n) : a ≅ b where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := Subtype.ext (mul_one 1)
  inv_hom_id := Subtype.ext (mul_one 1)

instance linesStruct : MonoidalCategoryStruct Lines where
  tensorObj a b := ⟨a.n + b.n⟩
  whiskerLeft a _ _ f := ⟨f.1, fun h => f.2 (fun e => h (congrArg (fun t => a.n + t) e))⟩
  whiskerRight f b := ⟨f.1, fun h => f.2 (fun e => h (congrArg (fun t => t + b.n) e))⟩
  tensorHom {a a' _ _} f g := ⟨f.1 * g.1, fun h => by
    by_cases ha : a.n = a'.n
    · rw [g.2 (fun e => h (congrArg₂ (· + ·) ha e)), mul_zero]
    · rw [f.2 ha, zero_mul]⟩
  tensorUnit := ⟨0⟩
  associator a b c := eqIso (add_assoc a.n b.n c.n)
  leftUnitor a := eqIso (zero_add a.n)
  rightUnitor a := eqIso (add_zero a.n)

@[simp] theorem tensorObj_n (a b : Lines) : (a ⊗ b).n = a.n + b.n := rfl

@[simp] theorem val_whiskerLeft (a : Lines) {b b' : Lines} (f : b ⟶ b') : (a ◁ f).1 = f.1 := rfl

@[simp] theorem val_whiskerRight {a a' : Lines} (f : a ⟶ a') (b : Lines) : (f ▷ b).1 = f.1 := rfl

@[simp] theorem val_tensorHom {a a' b b' : Lines} (f : a ⟶ a') (g : b ⟶ b') :
    (f ⊗ₘ g).1 = f.1 * g.1 := rfl

@[simp] theorem val_structure (a b c : Lines) :
    (α_ a b c).hom.1 = 1 ∧ (α_ a b c).inv.1 = 1 ∧ (λ_ a).hom.1 = 1 ∧ (λ_ a).inv.1 = 1 ∧
      (ρ_ a).hom.1 = 1 ∧ (ρ_ a).inv.1 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

instance : MonoidalCategory Lines where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Subtype.ext (mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (by
    simp only [val_comp, val_tensorHom]
    ring)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := Subtype.ext (by
    simp only [val_comp, val_tensorHom, val_structure]
    ring)
  leftUnitor_naturality f := Subtype.ext (by
    change f.1 * 1 = 1 * f.1
    ring)
  rightUnitor_naturality f := Subtype.ext (by
    change f.1 * 1 = 1 * f.1
    ring)
  pentagon _ _ _ _ := Subtype.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_structure]
    ring)
  triangle _ _ := Subtype.ext (mul_one 1)

instance daggerLines : DaggerCategory Lines where
  dagger f := ⟨star f.1, fun h => by rw [f.2 (Ne.symm h), star_zero]⟩
  dagger_id _ := Subtype.ext (star_one ℂ)
  dagger_comp f g := Subtype.ext (star_mul f.1 g.1)
  dagger_dagger f := Subtype.ext (star_star f.1)

noncomputable def lineHB (z : ℂ) (hz : z ≠ 0) (X : Lines) : HalfBraiding X where
  β U :=
    { hom := ⟨z ^ U.n, fun h => absurd (add_comm X.n U.n) h⟩
      inv := ⟨(z ^ U.n)⁻¹, fun h => absurd (add_comm U.n X.n) h⟩
      hom_inv_id := Subtype.ext (mul_inv_cancel₀ (zpow_ne_zero _ hz))
      inv_hom_id := Subtype.ext (inv_mul_cancel₀ (zpow_ne_zero _ hz)) }
  monoidal U U' := Subtype.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_structure]
    change z ^ (U.n + U'.n) = _
    rw [zpow_add₀ hz]
    ring)
  naturality {U U'} f := Subtype.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight]
    by_cases h : U.n = U'.n
    · have e : z ^ U.n = z ^ U'.n := by rw [h]
      rw [e, mul_comm]
    · rw [f.2 h, zero_mul, mul_zero])

theorem isUnitary_lineHB_I (X U : Lines) :
    IsUnitary ((lineHB Complex.I Complex.I_ne_zero X).β U).hom := by
  have key : Complex.I ^ U.n * star (Complex.I ^ U.n) = 1 := by
    rw [star_zpow₀, ← mul_zpow, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I,
      neg_neg, one_zpow]
  exact ⟨Subtype.ext key, Subtype.ext ((mul_comm _ _).trans key)⟩

theorem not_isUnitary_lineHB_two (X : Lines) :
    ¬ IsUnitary ((lineHB 2 two_ne_zero X).β ⟨1⟩).hom := fun h => by
  have h' := congrArg Subtype.val h.hom_dagger_id
  change (2 : ℂ) ^ (1 : ℤ) * star ((2 : ℂ) ^ (1 : ℤ)) = 1 at h'
  rw [zpow_one, Complex.star_def, map_ofNat] at h'
  norm_num at h'

abbrev Z2 : Type := Multiplicative (ZMod 2)

abbrev g : Z2 := Multiplicative.ofAdd 1

instance discreteDagger (α : Type) : DaggerCategory (Discrete α) where
  dagger f := Discrete.eqToHom (Discrete.eq_of_hom f).symm
  dagger_id _ := Subsingleton.elim _ _
  dagger_comp _ _ := Subsingleton.elim _ _
  dagger_dagger _ := Subsingleton.elim _ _

abbrev C : Type := Lines × Discrete Z2

instance daggerC : DaggerCategory C where
  dagger f := (f.1†, f.2†)
  dagger_id X :=
    Prod.hom_ext (DaggerCategory.dagger_id X.1) (DaggerCategory.dagger_id X.2)
  dagger_comp f g :=
    Prod.hom_ext (DaggerCategory.dagger_comp f.1 g.1) (DaggerCategory.dagger_comp f.2 g.2)
  dagger_dagger f :=
    Prod.hom_ext (DaggerCategory.dagger_dagger f.1) (DaggerCategory.dagger_dagger f.2)

noncomputable def prodHB (z : ℂ) (hz : z ≠ 0) (X : C) : HalfBraiding X where
  β U := Iso.prod ((lineHB z hz X.1).β U.1) (Discrete.eqToIso (mul_comm X.2.as U.2.as))
  monoidal U U' := Prod.hom_ext ((lineHB z hz X.1).monoidal U.1 U'.1) (Subsingleton.elim _ _)
  naturality f := Prod.hom_ext ((lineHB z hz X.1).naturality f.1) (Subsingleton.elim _ _)

abbrev X0 : C := (⟨1⟩, ⟨g⟩)

noncomputable def iZ : Center C := ⟨X0, prodHB Complex.I Complex.I_ne_zero X0⟩

noncomputable def twoZ : Center C := ⟨X0, prodHB 2 two_ne_zero X0⟩

theorem unitary_iZ : Center.unitary C iZ := fun U =>
  ⟨Prod.hom_ext (isUnitary_lineHB_I X0.1 U.1).hom_dagger_id (Subsingleton.elim _ _),
    Prod.hom_ext (isUnitary_lineHB_I X0.1 U.1).dagger_hom_id (Subsingleton.elim _ _)⟩

noncomputable def iZUnitary : Center.Unitary C := ⟨iZ, unitary_iZ⟩

theorem not_unitary_twoZ : ¬ Center.unitary C twoZ := fun h => by
  have hu := h (⟨1⟩, ⟨1⟩)
  exact not_isUnitary_lineHB_two X0.1
    ⟨congrArg Prod.fst hu.hom_dagger_id, congrArg Prod.fst hu.dagger_hom_id⟩

theorem isEmpty_preadditive : IsEmpty (Preadditive C) := by
  refine ⟨fun P => ?_⟩
  have h : (1 : Z2) = g :=
    Discrete.eq_of_hom (0 : ((⟨0⟩, ⟨1⟩) : C) ⟶ (⟨0⟩, ⟨g⟩)).2
  exact absurd h (by decide)

end UnitaryDiscrete
