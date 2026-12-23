import Canon.CategoryTheory.Monoidal.Traced.Basic
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Relation

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal HasLeftDual PivotalCategory

section Scalar

variable (M : Type) [CommMonoid M]

def scalarIso (X Y : SingleObj M) : X ≅ Y where
  hom := (1 : M)
  inv := (1 : M)
  hom_inv_id := mul_one (1 : M)
  inv_hom_id := mul_one (1 : M)

instance scalarMonoidal : MonoidalCategory (SingleObj M) where
  tensorObj _ _ := SingleObj.star M
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := ((f : M) * (g : M) : M)
  tensorUnit := SingleObj.star M
  associator _ _ _ := scalarIso M _ _
  leftUnitor _ := scalarIso M _ _
  rightUnitor _ := scalarIso M _ _
  tensorHom_def f g := mul_comm (f : M) g
  id_tensorHom_id _ _ := mul_one (1 : M)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (g₁ : M) g₂ f₁ f₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (one_mul _).trans ((mul_assoc (f₁ : M) f₂ f₃).trans (mul_one _).symm)
  leftUnitor_naturality f := (one_mul (f : M)).trans (mul_one (f : M)).symm
  rightUnitor_naturality f := (one_mul (f : M)).trans (mul_one (f : M)).symm
  pentagon _ _ _ _ := mul_one ((1 : M) * 1)
  triangle _ _ := mul_one (1 : M)

end Scalar

section CharModel

variable {M G : Type} [CommMonoid M] [Group G]

variable (M G) in
abbrev CharModel := SingleObj M × Discrete G

def sc {X Y : CharModel M G} (f : X ⟶ Y) : M := f.1

abbrev charObj (g : G) : CharModel M G := (SingleObj.star M, Discrete.mk g)

def mkHom (m : M) {X Y : CharModel M G} (h : X.2.as = Y.2.as) : X ⟶ Y := (m, Discrete.eqToHom h)

def homOf (m : M) (X : CharModel M G) : X ⟶ X := mkHom m rfl

omit [Group G] in
lemma sc_ext {X Y : CharModel M G} {f g : X ⟶ Y} (h : sc f = sc g) : f = g :=
  Prod.hom_ext h (Subsingleton.elim _ _)

omit [Group G] in
@[simp] lemma sc_comp {X Y Z : CharModel M G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sc (f ≫ g) = sc g * sc f := rfl
omit [Group G] in
@[simp] lemma sc_id (X : CharModel M G) : sc (𝟙 X) = 1 := rfl
omit [Group G] in
@[simp] lemma sc_homOf (m : M) (X : CharModel M G) : sc (homOf m X) = m := rfl
@[simp] lemma sc_whiskerLeft (X : CharModel M G) {Y Z : CharModel M G} (f : Y ⟶ Z) :
    sc (X ◁ f) = sc f := rfl
@[simp] lemma sc_whiskerRight {Y Z : CharModel M G} (f : Y ⟶ Z) (X : CharModel M G) :
    sc (f ▷ X) = sc f := rfl
@[simp] lemma sc_tensorHom {X₁ Y₁ X₂ Y₂ : CharModel M G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    sc (f ⊗ₘ g) = sc f * sc g := rfl
@[simp] lemma sc_associator_hom (X Y Z : CharModel M G) : sc (α_ X Y Z).hom = 1 := rfl
@[simp] lemma sc_associator_inv (X Y Z : CharModel M G) : sc (α_ X Y Z).inv = 1 := rfl
@[simp] lemma sc_leftUnitor_hom (X : CharModel M G) : sc (λ_ X).hom = 1 := rfl
@[simp] lemma sc_leftUnitor_inv (X : CharModel M G) : sc (λ_ X).inv = 1 := rfl
@[simp] lemma sc_rightUnitor_hom (X : CharModel M G) : sc (ρ_ X).hom = 1 := rfl
@[simp] lemma sc_rightUnitor_inv (X : CharModel M G) : sc (ρ_ X).inv = 1 := rfl
@[simp] lemma tensor_as (X Y : CharModel M G) : (X ⊗ Y).2.as = X.2.as * Y.2.as := rfl
@[simp] lemma unit_as : (𝟙_ (CharModel M G)).2.as = 1 := rfl

def charTrR (χ : G →* M) (X : CharModel M G) {A B : CharModel M G} (f : A ⊗ X ⟶ B ⊗ X) :
    A ⟶ B :=
  mkHom (sc f * χ X.2.as)
    (mul_right_cancel (a := A.2.as) (b := X.2.as) (c := B.2.as) (Discrete.eq_of_hom f.2))

def charTrL (ψ : G →* M) (X : CharModel M G) {A B : CharModel M G} (f : X ⊗ A ⟶ X ⊗ B) :
    A ⟶ B :=
  mkHom (sc f * ψ X.2.as)
    (mul_left_cancel (a := X.2.as) (b := A.2.as) (c := B.2.as) (Discrete.eq_of_hom f.2))

@[simp] lemma sc_charTrR (χ : G →* M) (X : CharModel M G) {A B : CharModel M G}
    (f : A ⊗ X ⟶ B ⊗ X) : sc (charTrR χ X f) = sc f * χ X.2.as := rfl
@[simp] lemma sc_charTrL (ψ : G →* M) (X : CharModel M G) {A B : CharModel M G}
    (f : X ⊗ A ⟶ X ⊗ B) : sc (charTrL ψ X f) = sc f * ψ X.2.as := rfl

def charRightTrace (χ : G →* M) : RightTrace (CharModel M G) where
  trace := charTrR χ
  tightening := by
    intros; exact sc_ext (by simp only [sc_charTrR, sc_comp, sc_whiskerRight]; ac_rfl)
  sliding := by
    intro X Y A B f g
    refine sc_ext ?_
    simp only [sc_charTrR, sc_comp, sc_whiskerLeft]
    rw [Discrete.eq_of_hom g.2]; ac_rfl
  vanishing_unit := by
    intros; exact sc_ext (by simp only [sc_charTrR, sc_comp, sc_rightUnitor_hom,
      sc_rightUnitor_inv, unit_as, map_one, mul_one, one_mul])
  vanishing_tensor := by
    intros; exact sc_ext (by simp only [sc_charTrR, sc_comp, sc_associator_hom,
      sc_associator_inv, tensor_as, map_mul, one_mul, mul_one]; ac_rfl)
  strength := by
    intros; exact sc_ext (by simp only [sc_charTrR, sc_comp, sc_associator_hom,
      sc_associator_inv, sc_tensorHom, one_mul, mul_one]; ac_rfl)

def charLeftTrace (ψ : G →* M) : LeftTrace (CharModel M G) where
  trace := charTrL ψ
  tightening := by
    intros; exact sc_ext (by simp only [sc_charTrL, sc_comp, sc_whiskerLeft]; ac_rfl)
  sliding := by
    intro X Y A B f g
    refine sc_ext ?_
    simp only [sc_charTrL, sc_comp, sc_whiskerRight]
    rw [Discrete.eq_of_hom g.2]; ac_rfl
  vanishing_unit := by
    intros; exact sc_ext (by simp only [sc_charTrL, sc_comp, sc_leftUnitor_hom,
      sc_leftUnitor_inv, unit_as, map_one, mul_one, one_mul])
  vanishing_tensor := by
    intros; exact sc_ext (by simp only [sc_charTrL, sc_comp, sc_associator_hom,
      sc_associator_inv, tensor_as, map_mul, one_mul, mul_one]; ac_rfl)
  strength := by
    intros; exact sc_ext (by simp only [sc_charTrL, sc_comp, sc_associator_hom,
      sc_associator_inv, sc_tensorHom, one_mul, mul_one]; ac_rfl)

@[simp] lemma sc_charRightTrace (χ : G →* M) (X : CharModel M G) {A B : CharModel M G}
    (f : A ⊗ X ⟶ B ⊗ X) : sc ((charRightTrace χ).trace X f) = sc f * χ X.2.as := rfl
@[simp] lemma sc_charLeftTrace (ψ : G →* M) (X : CharModel M G) {A B : CharModel M G}
    (f : X ⊗ A ⟶ X ⊗ B) : sc ((charLeftTrace ψ).trace X f) = sc f * ψ X.2.as := rfl

def charPlanarTrace (χ ψ : G →* M) (hψ : ∀ a, ψ a = χ a⁻¹) : PlanarTrace (CharModel M G) where
  right := charRightTrace χ
  left := charLeftTrace ψ
  interchange := by
    intros; exact sc_ext (by simp only [sc_charRightTrace, sc_charLeftTrace, sc_comp,
      sc_associator_hom, sc_associator_inv, one_mul, mul_one]; ac_rfl)
  left_pivoting := by
    intro A B f
    have hab : A.2.as * B.2.as = 1 := (Discrete.eq_of_hom f.2).symm
    exact sc_ext (by simp only [sc_charRightTrace, sc_charLeftTrace, sc_comp, sc_whiskerLeft,
      sc_whiskerRight, sc_leftUnitor_hom, sc_leftUnitor_inv, sc_rightUnitor_hom,
      sc_rightUnitor_inv, sc_associator_hom, sc_associator_inv, one_mul, mul_one, hψ,
      inv_eq_of_mul_eq_one_right hab])
  right_pivoting := by
    intro A B f
    have hab : A.2.as * B.2.as = 1 := Discrete.eq_of_hom f.2
    exact sc_ext (by simp only [sc_charRightTrace, sc_charLeftTrace, sc_comp, sc_whiskerLeft,
      sc_whiskerRight, sc_leftUnitor_hom, sc_leftUnitor_inv, sc_rightUnitor_hom,
      sc_rightUnitor_inv, sc_associator_hom, sc_associator_inv, one_mul, mul_one, hψ,
      inv_eq_of_mul_eq_one_right hab])

@[simp] lemma charPlanarTrace_right (χ ψ : G →* M) (hψ : ∀ a, ψ a = χ a⁻¹) :
    (charPlanarTrace χ ψ hψ).right = charRightTrace χ := rfl
@[simp] lemma charPlanarTrace_left (χ ψ : G →* M) (hψ : ∀ a, ψ a = χ a⁻¹) :
    (charPlanarTrace χ ψ hψ).left = charLeftTrace ψ := rfl

def charSpacialTrace (χ ψ : G →* M) (hψ : ∀ a, ψ a = χ a⁻¹) (hs : ∀ a, χ a⁻¹ = χ a) :
    SpacialTrace (CharModel M G) where
  toPlanarTrace := charPlanarTrace χ ψ hψ
  spacial := ⟨fun _ _ => sc_ext (by simp only [sc_comp, sc_whiskerLeft, sc_whiskerRight,
    sc_leftUnitor_hom, sc_leftUnitor_inv, sc_rightUnitor_hom, sc_rightUnitor_inv, one_mul,
    mul_one])⟩
  spherical := by
    intros; exact sc_ext (by simp only [charPlanarTrace_right, charPlanarTrace_left,
      sc_charRightTrace, sc_charLeftTrace, sc_comp, sc_leftUnitor_hom, sc_leftUnitor_inv,
      sc_rightUnitor_hom, sc_rightUnitor_inv, one_mul, mul_one, hψ, hs])

@[simp] lemma sc_μ_id (X Y : CharModel M G) : sc (μ (𝟭 (CharModel M G)) X Y) = 1 := rfl
@[simp] lemma sc_δ_id (X Y : CharModel M G) : sc (δ (𝟭 (CharModel M G)) X Y) = 1 := rfl

omit [Group G] in
@[simp] lemma sc_mkHom (m : M) {X Y : CharModel M G} (h : X.2.as = Y.2.as) :
    sc (mkHom m h) = m := rfl

instance charExactPairing (X : CharModel M G) :
    ExactPairing ((X.1, Discrete.mk X.2.as⁻¹) : CharModel M G) X where
  coevaluation' := mkHom 1 (inv_mul_cancel X.2.as).symm
  evaluation' := mkHom 1 (mul_inv_cancel X.2.as)
  coevaluation_evaluation' := sc_ext (by simp only [sc_comp, sc_whiskerLeft, sc_whiskerRight,
    sc_mkHom, sc_associator_inv, sc_leftUnitor_inv, sc_rightUnitor_hom, mul_one])
  evaluation_coevaluation' := sc_ext (by simp only [sc_comp, sc_whiskerLeft, sc_whiskerRight,
    sc_mkHom, sc_associator_hom, sc_leftUnitor_hom, sc_rightUnitor_inv, mul_one])

instance charLeftRigid : LeftRigidCategory (CharModel M G) where
  leftDual X := ⟨(X.1, Discrete.mk X.2.as⁻¹)⟩

@[simp] lemma charLeftDual_as (X : CharModel M G) : (ᘁX).2.as = X.2.as⁻¹ := rfl
@[simp] lemma sc_coevaluation (X : CharModel M G) : sc (η_ (ᘁX) X) = 1 := rfl
@[simp] lemma sc_evaluation (X : CharModel M G) : sc (ε_ (ᘁX) X) = 1 := rfl

@[simp] lemma sc_leftAdjointMate {X Y : CharModel M G} [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) : sc (ᘁf) = sc (η_ (ᘁX) X) * sc f * sc (ε_ (ᘁY) Y) := by
  simp only [leftAdjointMate, sc_comp, sc_whiskerLeft, sc_whiskerRight, sc_associator_hom,
    sc_leftUnitor_inv, sc_rightUnitor_hom, mul_one, one_mul]
  ac_rfl

@[simp] lemma sc_leftDualTensorIso_hom (X Y : CharModel M G) :
    sc (leftDualTensorIso X Y).hom = 1 := by
  simp only [leftDualTensorIso, leftDualIso, sc_leftAdjointMate,
    ExactPairing.tensor_coevaluation, monoidalComp, MonoidalCoherence.refl_iso,
    MonoidalCoherence.whiskerLeft_iso, MonoidalCoherence.whiskerRight_iso,
    MonoidalCoherence.right'_iso, MonoidalCoherence.assoc_iso, MonoidalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, sc_comp,
    sc_id, sc_whiskerLeft, sc_whiskerRight, sc_associator_hom, sc_associator_inv,
    sc_rightUnitor_inv, sc_coevaluation, sc_evaluation, mul_one]

@[simp] lemma sc_leftDualTensorIso_inv (X Y : CharModel M G) :
    sc (leftDualTensorIso X Y).inv = 1 := by
  simpa only [sc_comp, sc_id, sc_leftDualTensorIso_hom, mul_one] using
    congrArg sc (leftDualTensorIso X Y).hom_inv_id

instance charPivotal : PivotalCategory (CharModel M G) where
  pivot X :=
    { hom := mkHom 1 (inv_inv X.2.as).symm
      inv := mkHom 1 (inv_inv X.2.as)
      hom_inv_id := sc_ext (by simp only [sc_comp, sc_mkHom, sc_id, mul_one])
      inv_hom_id := sc_ext (by simp only [sc_comp, sc_mkHom, sc_id, mul_one]) }
  pivot_naturality f := sc_ext (by
    simp only [sc_comp, sc_mkHom, sc_leftAdjointMate, sc_coevaluation, sc_evaluation, mul_one,
      one_mul])
  pivot_tensor A B := sc_ext (by
    simp only [sc_comp, sc_mkHom, sc_tensorHom, sc_leftAdjointMate, sc_coevaluation,
      sc_evaluation, sc_leftDualTensorIso_hom, sc_leftDualTensorIso_inv, mul_one])

@[simp] lemma sc_pivot_inv (X : CharModel M G) : sc (pivot X).inv = 1 := rfl

end CharModel

theorem RightTrace.not_forall_trace_eq_zero :
    ¬∃ T : RightTrace (CharModel ℕ (Multiplicative ℤ)),
      ∀ (X A B : CharModel ℕ (Multiplicative ℤ)) (f : A ⊗ X ⟶ B ⊗ X), sc (T.trace X f) = 0 := by
  rintro ⟨T, hT⟩
  have h := congrArg sc (T.vanishing_unit (A := 𝟙_ _) (B := 𝟙_ _) (𝟙 _))
  rw [hT] at h
  exact absurd h (by decide)

theorem RightTrace.exists_char {M G : Type} [CommMonoid M] [Group G] (χ : G →* M) :
    ∃ T : RightTrace (CharModel M G), ∀ (X A B : CharModel M G) (f : A ⊗ X ⟶ B ⊗ X),
      sc (T.trace X f) = sc f * χ X.2.as :=
  ⟨charRightTrace χ, fun _ _ _ _ => rfl⟩

theorem RightTrace.charRightTrace_one_eq_pivotal {M G : Type} [CommMonoid M] [Group G]
    (X A B : CharModel M G) (f : A ⊗ X ⟶ B ⊗ X) :
    (charRightTrace 1).trace X f = (ρ_ A).inv ≫ A ◁ η_ (ᘁ(ᘁX) : CharModel M G) (ᘁX) ≫
      (α_ A _ _).inv ≫ (A ◁ (pivot X).inv) ▷ (ᘁX : CharModel M G) ≫ f ▷ (ᘁX : CharModel M G) ≫
      (α_ B X (ᘁX : CharModel M G)).hom ≫ B ◁ ε_ (ᘁX : CharModel M G) X ≫ (ρ_ B).hom :=
  sc_ext (by
    simp only [sc_charRightTrace, MonoidHom.one_apply, sc_comp, sc_whiskerLeft, sc_whiskerRight,
      sc_rightUnitor_hom, sc_rightUnitor_inv, sc_associator_hom, sc_associator_inv,
      sc_coevaluation, sc_evaluation, sc_pivot_inv, mul_one, one_mul])

theorem LeftTrace.not_forall_trace_eq_zero :
    ¬∃ T : LeftTrace (CharModel ℕ (Multiplicative ℤ)),
      ∀ (X A B : CharModel ℕ (Multiplicative ℤ)) (f : X ⊗ A ⟶ X ⊗ B), sc (T.trace X f) = 0 := by
  rintro ⟨T, hT⟩
  have h := congrArg sc (T.vanishing_unit (A := 𝟙_ _) (B := 𝟙_ _) (𝟙 _))
  rw [hT] at h
  exact absurd h (by decide)

theorem LeftTrace.exists_char {M G : Type} [CommMonoid M] [Group G] (ψ : G →* M) :
    ∃ T : LeftTrace (CharModel M G), ∀ (X A B : CharModel M G) (f : X ⊗ A ⟶ X ⊗ B),
      sc (T.trace X f) = sc f * ψ X.2.as :=
  ⟨charLeftTrace ψ, fun _ _ _ _ => rfl⟩

theorem PlanarTrace.exists_char {M G : Type} [CommMonoid M] [Group G] (χ ψ : G →* M)
    (hψ : ∀ a, ψ a = χ a⁻¹) :
    ∃ P : PlanarTrace (CharModel M G), P.right = charRightTrace χ ∧ P.left = charLeftTrace ψ :=
  ⟨charPlanarTrace χ ψ hψ, rfl, rfl⟩

theorem PlanarTrace.not_exists_id_id :
    ¬∃ P : PlanarTrace (CharModel (Multiplicative ℤ) (Multiplicative ℤ)),
      P.right = charRightTrace (MonoidHom.id _) ∧ P.left = charLeftTrace (MonoidHom.id _) := by
  rintro ⟨P, hR, hL⟩
  have h := congrArg sc (P.left_pivoting
    (mkHom (X := 𝟙_ _)
      (Y := charObj (Multiplicative.ofAdd (1 : ℤ)) ⊗ charObj (Multiplicative.ofAdd 1)⁻¹)
      (1 : Multiplicative ℤ) (mul_inv_cancel (Multiplicative.ofAdd (1 : ℤ))).symm))
  rw [hR, hL] at h
  exact absurd h (by decide)

theorem SpacialTrace.exists_char {M G : Type} [CommMonoid M] [Group G] (χ ψ : G →* M)
    (hψ : ∀ a, ψ a = χ a⁻¹) (hs : ∀ a, χ a⁻¹ = χ a) :
    ∃ S : SpacialTrace (CharModel M G), S.toPlanarTrace = charPlanarTrace χ ψ hψ :=
  ⟨charSpacialTrace χ ψ hψ hs, rfl⟩

theorem SpacialTrace.not_exists_id :
    ¬∃ S : SpacialTrace (CharModel (Multiplicative ℤ) (Multiplicative ℤ)),
      S.toPlanarTrace = charPlanarTrace (MonoidHom.id _) (MonoidHom.id _)⁻¹ (fun _ => rfl) := by
  rintro ⟨S, hS⟩
  have h := congrArg sc (S.spherical (𝟙 (charObj (M := Multiplicative ℤ)
    (Multiplicative.ofAdd (1 : ℤ)))))
  rw [hS] at h
  exact absurd h (by decide)

theorem Functor.preservesRightTrace_id {C : Type*} [Category C] [MonoidalCategory C]
    (T : RightTrace C) : (𝟭 C).PreservesRightTrace T T := by
  intro X A B f
  simp only [id_obj, id_map, id_μ, id_δ, Category.comp_id, Category.id_comp]

theorem Functor.not_preservesRightTrace_one_id :
    ¬(𝟭 (CharModel (Multiplicative ℤ) (Multiplicative ℤ))).PreservesRightTrace
      (charRightTrace 1) (charRightTrace (MonoidHom.id _)) := by
  intro hF
  have h := congrArg sc (hF (charObj (M := Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)))
    (𝟙 (𝟙_ _ ⊗ charObj (M := Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)))))
  exact absurd h (by decide)

theorem Functor.not_preservesLeftTrace_one_id :
    ¬(𝟭 (CharModel (Multiplicative ℤ) (Multiplicative ℤ))).PreservesLeftTrace
      (charLeftTrace 1) (charLeftTrace (MonoidHom.id _)) := by
  intro hF
  have h := congrArg sc (hF (charObj (M := Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)))
    (𝟙 (charObj (M := Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) ⊗ 𝟙_ _)))
  exact absurd h (by decide)

theorem RightTrace.isUniform_isomorphisms {C : Type*} [Category C] [MonoidalCategory C]
    (T : RightTrace C) : T.IsUniform (MorphismProperty.isomorphisms C) := by
  intro A B X Y f g h hh e
  have : IsIso h := hh
  have hg : g = A ◁ inv h ≫ (f ≫ B ◁ h) := by
    rw [e, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [hg, T.sliding, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem RightTrace.not_isUniform_top :
    ¬(charRightTrace (1 : Multiplicative ℤ →* ℕ)).IsUniform ⊤ := by
  intro hU
  have e : homOf (1 : ℕ) (𝟙_ (CharModel ℕ (Multiplicative ℤ)) ⊗ 𝟙_ _) ≫ 𝟙_ _ ◁ homOf 0 (𝟙_ _) =
      𝟙_ _ ◁ homOf 0 (𝟙_ _) ≫ homOf 2 (𝟙_ _ ⊗ 𝟙_ _) :=
    sc_ext rfl
  have h := congrArg sc (hU _ _ _ (MorphismProperty.top_apply _) e)
  exact absurd h (by decide)

def signRightTrace : RightTrace (CharModel ℤˣ ℤˣ) := charRightTrace (MonoidHom.id ℤˣ)

def signLeftTrace : LeftTrace (CharModel ℤˣ ℤˣ) := charLeftTrace (MonoidHom.id ℤˣ)

def signPlanarTrace : PlanarTrace (CharModel ℤˣ ℤˣ) :=
  charPlanarTrace (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ) fun a => (Int.units_inv_eq_self a).symm

def signSpacialTrace : SpacialTrace (CharModel ℤˣ ℤˣ) :=
  charSpacialTrace (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ) (fun a => (Int.units_inv_eq_self a).symm)
    Int.units_inv_eq_self

theorem signRightTrace_odd :
    signRightTrace.trace (charObj (-1)) (𝟙 (𝟙_ (CharModel ℤˣ ℤˣ) ⊗ charObj (-1))) =
      homOf (-1) (𝟙_ _) :=
  sc_ext (by simp only [signRightTrace, sc_charRightTrace, sc_id, one_mul, MonoidHom.id_apply,
    sc_homOf])

theorem charRightTrace_one_odd :
    (charRightTrace (1 : ℤˣ →* ℤˣ)).trace (charObj (-1))
      (𝟙 (𝟙_ (CharModel ℤˣ ℤˣ) ⊗ charObj (-1))) = homOf 1 (𝟙_ _) :=
  sc_ext (by simp only [sc_charRightTrace, sc_id, one_mul, MonoidHom.one_apply, sc_homOf])

theorem homOf_neg_one_ne_homOf_one :
    homOf (-1) (𝟙_ (CharModel ℤˣ ℤˣ)) ≠ homOf 1 (𝟙_ _) := fun h =>
  absurd (congrArg sc h) (by decide)

end CategoryTheory

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

theorem not_forall_rightTrace_eq_zero_natScalars :
    letI : MonoidalCategory (SingleObj ℕ) :=
      { tensorObj := fun _ _ => SingleObj.star ℕ
        whiskerLeft := fun _ _ _ f => f
        whiskerRight := fun f _ => f
        tensorHom := fun (f g : ℕ) => f * g
        tensorUnit := SingleObj.star ℕ
        associator := fun _ _ _ => Iso.refl _
        leftUnitor := fun _ => Iso.refl _
        rightUnitor := fun _ => Iso.refl _
        tensorHom_def := fun (f g : ℕ) => mul_comm f g
        id_tensorHom_id := fun _ _ => mul_one (1 : ℕ)
        tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : ℕ) => mul_mul_mul_comm g₁ g₂ f₁ f₂
        whiskerLeft_id := fun _ _ => rfl
        id_whiskerRight := fun _ _ => rfl
        associator_naturality := fun (f₁ f₂ f₃ : ℕ) => (one_mul (f₁ * f₂ * f₃)).trans
          ((mul_assoc f₁ f₂ f₃).trans (mul_one (f₁ * (f₂ * f₃))).symm)
        leftUnitor_naturality := fun (f : ℕ) => (one_mul f).trans (mul_one f).symm
        rightUnitor_naturality := fun (f : ℕ) => (one_mul f).trans (mul_one f).symm
        pentagon := fun _ _ _ _ => mul_one ((1 : ℕ) * 1)
        triangle := fun _ _ => mul_one (1 : ℕ) }
    ¬∃ T : RightTrace (SingleObj ℕ),
      ∀ (X A B : SingleObj ℕ) (f : A ⊗ X ⟶ B ⊗ X), T.trace X f = (0 : ℕ) := by
  rintro ⟨T, hT⟩
  have h : (0 : ℕ) = 1 := (hT (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙 _)).symm.trans
    (T.vanishing_unit (A := 𝟙_ _) (B := 𝟙_ _) (𝟙 _))
  exact absurd h (by decide)

theorem not_forall_leftTrace_eq_zero_natScalars :
    letI : MonoidalCategory (SingleObj ℕ) :=
      { tensorObj := fun _ _ => SingleObj.star ℕ
        whiskerLeft := fun _ _ _ f => f
        whiskerRight := fun f _ => f
        tensorHom := fun (f g : ℕ) => f * g
        tensorUnit := SingleObj.star ℕ
        associator := fun _ _ _ => Iso.refl _
        leftUnitor := fun _ => Iso.refl _
        rightUnitor := fun _ => Iso.refl _
        tensorHom_def := fun (f g : ℕ) => mul_comm f g
        id_tensorHom_id := fun _ _ => mul_one (1 : ℕ)
        tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : ℕ) => mul_mul_mul_comm g₁ g₂ f₁ f₂
        whiskerLeft_id := fun _ _ => rfl
        id_whiskerRight := fun _ _ => rfl
        associator_naturality := fun (f₁ f₂ f₃ : ℕ) => (one_mul (f₁ * f₂ * f₃)).trans
          ((mul_assoc f₁ f₂ f₃).trans (mul_one (f₁ * (f₂ * f₃))).symm)
        leftUnitor_naturality := fun (f : ℕ) => (one_mul f).trans (mul_one f).symm
        rightUnitor_naturality := fun (f : ℕ) => (one_mul f).trans (mul_one f).symm
        pentagon := fun _ _ _ _ => mul_one ((1 : ℕ) * 1)
        triangle := fun _ _ => mul_one (1 : ℕ) }
    ¬∃ T : LeftTrace (SingleObj ℕ),
      ∀ (X A B : SingleObj ℕ) (f : X ⊗ A ⟶ X ⊗ B), T.trace X f = (0 : ℕ) := by
  rintro ⟨T, hT⟩
  have h : (0 : ℕ) = 1 := (hT (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙 _)).symm.trans
    (T.vanishing_unit (A := 𝟙_ _) (B := 𝟙_ _) (𝟙 _))
  exact absurd h (by decide)

theorem planarTrace_leftDim_eq_rightDim_inv_intScalars :
    letI : MonoidalCategory (SingleObj (Multiplicative ℤ)) :=
      { tensorObj := fun _ _ => SingleObj.star (Multiplicative ℤ)
        whiskerLeft := fun _ _ _ f => f
        whiskerRight := fun f _ => f
        tensorHom := fun (f g : Multiplicative ℤ) => f * g
        tensorUnit := SingleObj.star (Multiplicative ℤ)
        associator := fun _ _ _ => Iso.refl _
        leftUnitor := fun _ => Iso.refl _
        rightUnitor := fun _ => Iso.refl _
        tensorHom_def := fun (f g : Multiplicative ℤ) => mul_comm f g
        id_tensorHom_id := fun _ _ => mul_one (1 : Multiplicative ℤ)
        tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : Multiplicative ℤ) =>
          mul_mul_mul_comm g₁ g₂ f₁ f₂
        whiskerLeft_id := fun _ _ => rfl
        id_whiskerRight := fun _ _ => rfl
        associator_naturality := fun (f₁ f₂ f₃ : Multiplicative ℤ) =>
          (one_mul (f₁ * f₂ * f₃)).trans
            ((mul_assoc f₁ f₂ f₃).trans (mul_one (f₁ * (f₂ * f₃))).symm)
        leftUnitor_naturality := fun (f : Multiplicative ℤ) => (one_mul f).trans (mul_one f).symm
        rightUnitor_naturality := fun (f : Multiplicative ℤ) => (one_mul f).trans (mul_one f).symm
        pentagon := fun _ _ _ _ => mul_one ((1 : Multiplicative ℤ) * 1)
        triangle := fun _ _ => mul_one (1 : Multiplicative ℤ) }
    ∀ P : PlanarTrace (SingleObj (Multiplicative ℤ) × Discrete (Multiplicative ℤ)),
      P.left.trace (SingleObj.star _, ⟨Multiplicative.ofAdd (1 : ℤ)⟩) (A := 𝟙_ _) (B := 𝟙_ _)
          (𝟙 _) =
        P.right.trace (SingleObj.star _, ⟨(Multiplicative.ofAdd (1 : ℤ))⁻¹⟩) (A := 𝟙_ _)
          (B := 𝟙_ _) (𝟙 _) := by
  intro P
  let a : CharModel (Multiplicative ℤ) (Multiplicative ℤ) := charObj (Multiplicative.ofAdd 1)
  let b : CharModel (Multiplicative ℤ) (Multiplicative ℤ) := charObj (Multiplicative.ofAdd 1)⁻¹
  let f : 𝟙_ _ ⟶ a ⊗ b := mkHom 1 (mul_inv_cancel (Multiplicative.ofAdd (1 : ℤ))).symm
  let k : 𝟙_ _ ⟶ b ⊗ a := mkHom 1 (inv_mul_cancel (Multiplicative.ofAdd (1 : ℤ))).symm
  have hk : sc k = 1 := rfl
  have hp := P.left_pivoting f
  have e1 : P.right.trace b ((λ_ b).hom ≫ (ρ_ b).inv ≫ b ◁ f ≫ (α_ b a b).inv) =
      𝟙 _ ≫ P.right.trace b (A := 𝟙_ _) (B := 𝟙_ _) (𝟙 _) ≫ k :=
    (congrArg (P.right.trace b) (sc_ext rfl)).trans (P.right.tightening b (𝟙 _) (𝟙 _) k)
  have e2 : P.left.trace a ((ρ_ a).hom ≫ (λ_ a).inv ≫ f ▷ a ≫ (α_ a b a).hom) =
      𝟙 _ ≫ P.left.trace a (A := 𝟙_ _) (B := 𝟙_ _) (𝟙 _) ≫ k :=
    (congrArg (P.left.trace a) (sc_ext rfl)).trans (P.left.tightening a (𝟙 _) (𝟙 _) k)
  have hs := congrArg sc ((e1.symm.trans hp).trans e2)
  simp only [sc_comp, sc_id, hk, one_mul, mul_one] at hs
  exact sc_ext hs.symm

theorem spacialTrace_rightDim_eq_rightDim_inv_intScalars :
    letI : MonoidalCategory (SingleObj (Multiplicative ℤ)) :=
      { tensorObj := fun _ _ => SingleObj.star (Multiplicative ℤ)
        whiskerLeft := fun _ _ _ f => f
        whiskerRight := fun f _ => f
        tensorHom := fun (f g : Multiplicative ℤ) => f * g
        tensorUnit := SingleObj.star (Multiplicative ℤ)
        associator := fun _ _ _ => Iso.refl _
        leftUnitor := fun _ => Iso.refl _
        rightUnitor := fun _ => Iso.refl _
        tensorHom_def := fun (f g : Multiplicative ℤ) => mul_comm f g
        id_tensorHom_id := fun _ _ => mul_one (1 : Multiplicative ℤ)
        tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : Multiplicative ℤ) =>
          mul_mul_mul_comm g₁ g₂ f₁ f₂
        whiskerLeft_id := fun _ _ => rfl
        id_whiskerRight := fun _ _ => rfl
        associator_naturality := fun (f₁ f₂ f₃ : Multiplicative ℤ) =>
          (one_mul (f₁ * f₂ * f₃)).trans
            ((mul_assoc f₁ f₂ f₃).trans (mul_one (f₁ * (f₂ * f₃))).symm)
        leftUnitor_naturality := fun (f : Multiplicative ℤ) => (one_mul f).trans (mul_one f).symm
        rightUnitor_naturality := fun (f : Multiplicative ℤ) => (one_mul f).trans (mul_one f).symm
        pentagon := fun _ _ _ _ => mul_one ((1 : Multiplicative ℤ) * 1)
        triangle := fun _ _ => mul_one (1 : Multiplicative ℤ) }
    ∀ S : SpacialTrace (SingleObj (Multiplicative ℤ) × Discrete (Multiplicative ℤ)),
      S.right.trace (SingleObj.star _, ⟨Multiplicative.ofAdd (1 : ℤ)⟩) (A := 𝟙_ _) (B := 𝟙_ _)
          (𝟙 _) =
        S.right.trace (SingleObj.star _, ⟨(Multiplicative.ofAdd (1 : ℤ))⁻¹⟩) (A := 𝟙_ _)
          (B := 𝟙_ _) (𝟙 _) := by
  intro S
  have h3 := planarTrace_leftDim_eq_rightDim_inv_intScalars S.toPlanarTrace
  have hs := S.spherical (𝟙 (charObj (M := Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ))))
  simp only [Category.id_comp, Iso.hom_inv_id] at hs
  exact hs.symm.trans h3

theorem rightTrace_eq_of_preservesRightTrace_id_intScalars :
    letI : MonoidalCategory (SingleObj (Multiplicative ℤ)) :=
      { tensorObj := fun _ _ => SingleObj.star (Multiplicative ℤ)
        whiskerLeft := fun _ _ _ f => f
        whiskerRight := fun f _ => f
        tensorHom := fun (f g : Multiplicative ℤ) => f * g
        tensorUnit := SingleObj.star (Multiplicative ℤ)
        associator := fun _ _ _ => Iso.refl _
        leftUnitor := fun _ => Iso.refl _
        rightUnitor := fun _ => Iso.refl _
        tensorHom_def := fun (f g : Multiplicative ℤ) => mul_comm f g
        id_tensorHom_id := fun _ _ => mul_one (1 : Multiplicative ℤ)
        tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : Multiplicative ℤ) =>
          mul_mul_mul_comm g₁ g₂ f₁ f₂
        whiskerLeft_id := fun _ _ => rfl
        id_whiskerRight := fun _ _ => rfl
        associator_naturality := fun (f₁ f₂ f₃ : Multiplicative ℤ) =>
          (one_mul (f₁ * f₂ * f₃)).trans
            ((mul_assoc f₁ f₂ f₃).trans (mul_one (f₁ * (f₂ * f₃))).symm)
        leftUnitor_naturality := fun (f : Multiplicative ℤ) => (one_mul f).trans (mul_one f).symm
        rightUnitor_naturality := fun (f : Multiplicative ℤ) => (one_mul f).trans (mul_one f).symm
        pentagon := fun _ _ _ _ => mul_one ((1 : Multiplicative ℤ) * 1)
        triangle := fun _ _ => mul_one (1 : Multiplicative ℤ) }
    ∀ T T' : RightTrace (SingleObj (Multiplicative ℤ) × Discrete (Multiplicative ℤ)),
      (𝟭 _).PreservesRightTrace T T' → T = T' := by
  rintro ⟨t, _, _, _, _, _⟩ ⟨t', _, _, _, _, _⟩ hF
  congr
  funext X A B f
  simpa only [prod_Hom, Functor.id_obj, Functor.id_map, prodMonoidal_tensorObj, id_μ, prod_id, id_δ,
    prod_comp, Category.comp_id, Prod.mk.eta, Category.id_comp] using hF X f

theorem leftTrace_eq_of_preservesLeftTrace_id_intScalars :
    letI : MonoidalCategory (SingleObj (Multiplicative ℤ)) :=
      { tensorObj := fun _ _ => SingleObj.star (Multiplicative ℤ)
        whiskerLeft := fun _ _ _ f => f
        whiskerRight := fun f _ => f
        tensorHom := fun (f g : Multiplicative ℤ) => f * g
        tensorUnit := SingleObj.star (Multiplicative ℤ)
        associator := fun _ _ _ => Iso.refl _
        leftUnitor := fun _ => Iso.refl _
        rightUnitor := fun _ => Iso.refl _
        tensorHom_def := fun (f g : Multiplicative ℤ) => mul_comm f g
        id_tensorHom_id := fun _ _ => mul_one (1 : Multiplicative ℤ)
        tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : Multiplicative ℤ) =>
          mul_mul_mul_comm g₁ g₂ f₁ f₂
        whiskerLeft_id := fun _ _ => rfl
        id_whiskerRight := fun _ _ => rfl
        associator_naturality := fun (f₁ f₂ f₃ : Multiplicative ℤ) =>
          (one_mul (f₁ * f₂ * f₃)).trans
            ((mul_assoc f₁ f₂ f₃).trans (mul_one (f₁ * (f₂ * f₃))).symm)
        leftUnitor_naturality := fun (f : Multiplicative ℤ) => (one_mul f).trans (mul_one f).symm
        rightUnitor_naturality := fun (f : Multiplicative ℤ) => (one_mul f).trans (mul_one f).symm
        pentagon := fun _ _ _ _ => mul_one ((1 : Multiplicative ℤ) * 1)
        triangle := fun _ _ => mul_one (1 : Multiplicative ℤ) }
    ∀ T T' : LeftTrace (SingleObj (Multiplicative ℤ) × Discrete (Multiplicative ℤ)),
      (𝟭 _).PreservesLeftTrace T T' → T = T' := by
  rintro ⟨t, _, _, _, _, _⟩ ⟨t', _, _, _, _, _⟩ hF
  congr
  funext X A B f
  simpa only [prod_Hom, Functor.id_obj, Functor.id_map, prodMonoidal_tensorObj, id_μ, prod_id, id_δ,
    prod_comp, Category.comp_id, Prod.mk.eta, Category.id_comp] using hF X f

theorem rightTrace_isUniform_isomorphisms_natScalars :
    letI : MonoidalCategory (SingleObj ℕ) :=
      { tensorObj := fun _ _ => SingleObj.star ℕ
        whiskerLeft := fun _ _ _ f => f
        whiskerRight := fun f _ => f
        tensorHom := fun (f g : ℕ) => f * g
        tensorUnit := SingleObj.star ℕ
        associator := fun _ _ _ => Iso.refl _
        leftUnitor := fun _ => Iso.refl _
        rightUnitor := fun _ => Iso.refl _
        tensorHom_def := fun (f g : ℕ) => mul_comm f g
        id_tensorHom_id := fun _ _ => mul_one (1 : ℕ)
        tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : ℕ) => mul_mul_mul_comm g₁ g₂ f₁ f₂
        whiskerLeft_id := fun _ _ => rfl
        id_whiskerRight := fun _ _ => rfl
        associator_naturality := fun (f₁ f₂ f₃ : ℕ) => (one_mul (f₁ * f₂ * f₃)).trans
          ((mul_assoc f₁ f₂ f₃).trans (mul_one (f₁ * (f₂ * f₃))).symm)
        leftUnitor_naturality := fun (f : ℕ) => (one_mul f).trans (mul_one f).symm
        rightUnitor_naturality := fun (f : ℕ) => (one_mul f).trans (mul_one f).symm
        pentagon := fun _ _ _ _ => mul_one ((1 : ℕ) * 1)
        triangle := fun _ _ => mul_one (1 : ℕ) }
    ∀ T : RightTrace (SingleObj ℕ), T.IsUniform (MorphismProperty.isomorphisms (SingleObj ℕ)) :=
  fun T => RightTrace.isUniform_isomorphisms T

end CategoryTheory

namespace TracedBasicLitModels

open CategoryTheory MonoidalCategory

structure RelObj : Type 1 where
  carrier : Type

structure RelHom (X Y : RelObj) : Type where
  rel : X.carrier → Y.carrier → Prop

theorem RelHom.ext' {X Y : RelObj} {f g : RelHom X Y}
    (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g := by
  cases f; cases g
  congr
  funext x y
  exact propext (h x y)

scoped instance relCategory : Category RelObj where
  Hom := RelHom
  id X := ⟨fun x y => x = y⟩
  comp f g := ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z⟩
  id_comp f := RelHom.ext' fun x y => by
    constructor
    · rintro ⟨_, rfl, h⟩; exact h
    · intro h; exact ⟨x, rfl, h⟩
  comp_id f := RelHom.ext' fun x y => by
    constructor
    · rintro ⟨_, h, rfl⟩; exact h
    · intro h; exact ⟨y, h, rfl⟩
  assoc f g h := RelHom.ext' fun x w => by
    constructor
    · rintro ⟨z, ⟨y, hf, hg⟩, hh⟩; exact ⟨y, hf, z, hg, hh⟩
    · rintro ⟨y, hf, z, hg, hh⟩; exact ⟨z, ⟨y, hf, hg⟩, hh⟩

theorem hom_ext {X Y : RelObj} {f g : X ⟶ Y} (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g :=
  RelHom.ext' h

@[simp] theorem rel_comp {X Y Z : RelObj} (f : X ⟶ Y) (g : Y ⟶ Z) (x z) :
    (f ≫ g).rel x z ↔ ∃ y, f.rel x y ∧ g.rel y z := Iff.rfl

@[simp] theorem rel_id {X : RelObj} (x y : X.carrier) : (𝟙 X : X ⟶ X).rel x y ↔ x = y := Iff.rfl

def graphIso {X Y : RelObj} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := ⟨fun x y => e x = y⟩
  inv := ⟨fun y x => e.symm y = x⟩
  hom_inv_id := hom_ext fun x y => by
    simp only [rel_comp, rel_id]
    exact ⟨fun ⟨_, h1, h2⟩ => by subst h1; simpa only [Equiv.symm_apply_apply] using h2,
        fun h => ⟨e x, rfl, by simp only [h, Equiv.symm_apply_apply]⟩⟩
  inv_hom_id := hom_ext fun x y => by
    simp only [rel_comp, rel_id]
    exact ⟨fun ⟨_, h1, h2⟩ => by subst h1; simpa only [Equiv.apply_symm_apply] using h2,
        fun h => ⟨e.symm x, rfl, by simp only [h, Equiv.apply_symm_apply]⟩⟩

scoped instance relSumStruct : MonoidalCategoryStruct RelObj where
  tensorObj X Y := ⟨X.carrier ⊕ Y.carrier⟩
  whiskerLeft _ _ _ f := ⟨Sum.LiftRel (· = ·) f.rel⟩
  whiskerRight f _ := ⟨Sum.LiftRel f.rel (· = ·)⟩
  tensorHom f g := ⟨Sum.LiftRel f.rel g.rel⟩
  tensorUnit := ⟨Empty⟩
  associator X Y Z := graphIso (Equiv.sumAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := graphIso (Equiv.emptySum Empty X.carrier)
  rightUnitor X := graphIso (Equiv.sumEmpty X.carrier Empty)

@[simp] theorem tensorObj_carrier (X Y : RelObj) : (X ⊗ Y).carrier = (X.carrier ⊕ Y.carrier) :=
  rfl

@[simp] theorem tensorUnit_carrier : (𝟙_ RelObj).carrier = Empty := rfl

scoped instance isEmpty_unit : IsEmpty (𝟙_ RelObj).carrier := inferInstanceAs (IsEmpty Empty)

@[simp] theorem rel_whiskerLeft {X Y Z : RelObj} (f : Y ⟶ Z) (p q) :
    (X ◁ f).rel p q ↔ Sum.LiftRel (· = ·) f.rel p q := Iff.rfl

@[simp] theorem rel_whiskerRight {X Y Z : RelObj} (f : Y ⟶ Z) (p q) :
    (f ▷ X).rel p q ↔ Sum.LiftRel f.rel (· = ·) p q := Iff.rfl

@[simp] theorem rel_tensorHom {X Y X' Y' : RelObj} (f : X ⟶ Y) (g : X' ⟶ Y') (p q) :
    (f ⊗ₘ g).rel p q ↔ Sum.LiftRel f.rel g.rel p q := Iff.rfl

@[simp] theorem rel_assoc_hom {X Y Z : RelObj} (p q) :
    (α_ X Y Z).hom.rel p q ↔ Equiv.sumAssoc X.carrier Y.carrier Z.carrier p = q := Iff.rfl

@[simp] theorem rel_assoc_inv {X Y Z : RelObj} (p q) :
    (α_ X Y Z).inv.rel p q ↔ (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).symm p = q :=
  Iff.rfl

@[simp] theorem rel_leftUnitor_hom {X : RelObj} (p q) :
    (λ_ X).hom.rel p q ↔ Equiv.emptySum Empty X.carrier p = q := Iff.rfl

@[simp] theorem rel_leftUnitor_inv {X : RelObj} (p q) :
    (λ_ X).inv.rel p q ↔ (Equiv.emptySum Empty X.carrier).symm p = q := Iff.rfl

@[simp] theorem rel_rightUnitor_hom {X : RelObj} (p q) :
    (ρ_ X).hom.rel p q ↔ Equiv.sumEmpty X.carrier Empty p = q := Iff.rfl

@[simp] theorem rel_rightUnitor_inv {X : RelObj} (p q) :
    (ρ_ X).inv.rel p q ↔ (Equiv.sumEmpty X.carrier Empty).symm p = q := Iff.rfl

scoped instance relSumMonoidal : MonoidalCategory RelObj where
  tensorHom_def _ _ := hom_ext fun p q => by
    rcases p with p | p <;> rcases q with q | q <;> simp only [rel_tensorHom, Sum.liftRel_inl_inl,
        rel_comp, tensorObj_carrier, rel_whiskerRight, rel_whiskerLeft, Sum.exists,
        exists_eq_right, Sum.not_liftRel_inl_inr, Sum.not_liftRel_inr_inl, and_self, exists_false,
        or_false, and_false, Sum.liftRel_inr_inr, false_and, or_self, exists_eq_left',
        false_or]
  id_tensorHom_id _ _ := hom_ext fun p q => by
    rcases p with p | p <;> rcases q with q | q <;> simp only [rel_tensorHom, Sum.liftRel_inl_inl,
        rel_id, tensorObj_carrier, Sum.inl.injEq, Sum.not_liftRel_inl_inr, reduceCtorEq,
        Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, Sum.inr.injEq]
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun p q => by
    rcases p with p | p <;> rcases q with q | q <;> simp only [rel_comp, tensorObj_carrier,
        rel_tensorHom, Sum.exists, Sum.liftRel_inl_inl, Sum.not_liftRel_inl_inr,
        Sum.not_liftRel_inr_inl, and_self, exists_false, or_false, and_false, Sum.liftRel_inr_inr,
        false_and, or_self, false_or]
  whiskerLeft_id _ _ := hom_ext fun p q => by
    rcases p with p | p <;> rcases q with q | q <;> simp only [rel_whiskerLeft,
        Sum.liftRel_inl_inl, rel_id, tensorObj_carrier, Sum.inl.injEq, Sum.not_liftRel_inl_inr,
        reduceCtorEq, Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, Sum.inr.injEq]
  id_whiskerRight _ _ := hom_ext fun p q => by
    rcases p with p | p <;> rcases q with q | q <;> simp only [rel_whiskerRight,
        Sum.liftRel_inl_inl, rel_id, tensorObj_carrier, Sum.inl.injEq, Sum.not_liftRel_inl_inr,
        reduceCtorEq, Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, Sum.inr.injEq]
  associator_naturality _ _ _ := hom_ext fun p q => by
    rcases p with (p | p) | p <;> rcases q with q | q | q <;> simp only [tensorObj_carrier,
        rel_comp, rel_tensorHom, rel_assoc_hom, Sum.exists, Sum.liftRel_inl_inl,
        Equiv.sumAssoc_apply_inl_inl, Sum.inl.injEq, exists_eq_right, Sum.not_liftRel_inl_inr,
        Equiv.sumAssoc_apply_inl_inr, reduceCtorEq, and_self, exists_false, or_false,
        Equiv.sumAssoc_apply_inr, exists_eq_left', and_false, Sum.inr.injEq, false_and, or_self,
        Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, false_or]
  leftUnitor_naturality _ := hom_ext fun p q => by
    rcases p with p | p <;> simp only [tensorUnit_carrier, rel_comp, tensorObj_carrier,
        rel_whiskerLeft, rel_leftUnitor_hom, Sum.exists, Sum.liftRel_inl_inl, IsEmpty.exists_iff,
        Sum.not_liftRel_inl_inr, Equiv.emptySum_apply_inr, false_and, exists_false, or_self,
        exists_eq_left', false_iff, Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, exists_eq_right,
        false_or]
    exact (show Empty from p).elim
  rightUnitor_naturality _ := hom_ext fun p q => by
    rcases p with p | p <;> simp only [tensorUnit_carrier, rel_comp, tensorObj_carrier,
        rel_whiskerRight, rel_rightUnitor_hom, Sum.exists, Sum.liftRel_inl_inl,
        Equiv.sumEmpty_apply_inl, exists_eq_right, Sum.not_liftRel_inl_inr, false_and,
        IsEmpty.exists_iff, or_false, exists_eq_left', Sum.not_liftRel_inr_inl, exists_false,
        Sum.liftRel_inr_inr, or_self, false_iff]
    exact (show Empty from p).elim
  pentagon _ _ _ _ := hom_ext fun p q => by
    rcases p with ((p | p) | p) | p <;> rcases q with q | q | q | q <;>
        simp only [tensorObj_carrier, rel_comp, rel_whiskerRight, rel_assoc_hom, rel_whiskerLeft,
        exists_eq_left', Sum.exists, Sum.liftRel_inl_inl, Equiv.sumAssoc_apply_inl_inl,
        Sum.not_liftRel_inl_inr, Equiv.sumAssoc_apply_inr, Sum.not_liftRel_inr_inl, and_self,
        exists_false, or_false, Sum.inl.injEq, Sum.liftRel_inr_inr, reduceCtorEq, or_self,
        Sum.inr.injEq, false_and, Equiv.sumAssoc_apply_inl_inr, and_false,
        false_or]
  triangle _ _ := hom_ext fun p q => by
    rcases p with (p | p) | p <;> rcases q with q | q <;> simp only [tensorObj_carrier,
        tensorUnit_carrier, rel_comp, rel_assoc_hom, Equiv.sumAssoc_apply_inl_inl, rel_whiskerLeft,
        exists_eq_left', Sum.liftRel_inl_inl, rel_whiskerRight, rel_rightUnitor_hom,
        Equiv.sumEmpty_apply_inl, Sum.not_liftRel_inl_inr, Equiv.sumAssoc_apply_inl_inr,
        Sum.not_liftRel_inr_inl, false_iff, Sum.liftRel_inr_inr, rel_leftUnitor_hom, iff_false,
        Equiv.sumAssoc_apply_inr, Equiv.emptySum_apply_inr] <;>
      exact (show Empty from p).elim

inductive Reach {A B X : RelObj} (f : A ⊗ X ⟶ B ⊗ X) : (A ⊗ X).carrier → B.carrier → Prop
  | done {s : (A ⊗ X).carrier} {b : B.carrier} : f.rel s (Sum.inl b) → Reach f s b
  | step {s : (A ⊗ X).carrier} {x : X.carrier} {b : B.carrier} :
      f.rel s (Sum.inr x) → Reach f (Sum.inr x) b → Reach f s b

def relTr (X : RelObj) {A B : RelObj} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  ⟨fun a b => Reach f (Sum.inl a) b⟩

@[simp] theorem rel_relTr (X : RelObj) {A B : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (a b) :
    (relTr X f).rel a b ↔ Reach f (Sum.inl a) b := Iff.rfl

def loop {A B X : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (x y : X.carrier) : Prop :=
  f.rel (Sum.inr x) (Sum.inr y)

theorem reach_iff {A B X : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (s : (A ⊗ X).carrier) (b : B.carrier) :
    Reach f s b ↔ f.rel s (Sum.inl b) ∨ ∃ x y, f.rel s (Sum.inr x) ∧
      Relation.ReflTransGen (loop f) x y ∧ f.rel (Sum.inr y) (Sum.inl b) := by
  constructor
  · intro h
    induction h with
    | done h => exact Or.inl h
    | step h _ ih =>
      refine Or.inr ?_
      rcases ih with ih | ⟨x, y, h1, h2, h3⟩
      · exact ⟨_, _, h, Relation.ReflTransGen.refl, ih⟩
      · exact ⟨_, y, h, Relation.ReflTransGen.head h1 h2, h3⟩
  · rintro (h | ⟨x, y, h1, h2, h3⟩)
    · exact Reach.done h
    · refine Reach.step h1 ?_
      clear h1
      induction h2 using Relation.ReflTransGen.head_induction_on with
      | refl => exact Reach.done h3
      | head h _ ih => exact Reach.step h ih

theorem rel_assoc_conj {A X Y B X' Y' : RelObj} (k : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X' ⊗ Y')) (s t) :
    ((α_ A X Y).hom ≫ k ≫ (α_ B X' Y').inv).rel s t ↔
      k.rel (Equiv.sumAssoc A.carrier X.carrier Y.carrier s)
        (Equiv.sumAssoc B.carrier X'.carrier Y'.carrier t) := by
  simp only [rel_comp, rel_assoc_hom, rel_assoc_inv]
  constructor
  · rintro ⟨_, rfl, u, hk, rfl⟩
    simpa only [Equiv.apply_symm_apply] using hk
  · intro hk
    exact ⟨_, rfl, _, hk, by simp only [Equiv.symm_apply_apply]⟩

theorem rtg_slide {X Y : Type} (p : Y → X → Prop) (q : X → Y → Prop) (y : Y) (x' : X) :
    (∃ y', Relation.ReflTransGen (fun a c => ∃ b, p a b ∧ q b c) y y' ∧ p y' x') ↔
      ∃ x, p y x ∧ Relation.ReflTransGen (fun a c => ∃ b, q a b ∧ p b c) x x' := by
  constructor
  · rintro ⟨y', h, hp⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨x', hp, Relation.ReflTransGen.refl⟩
    | head h _ ih =>
      obtain ⟨b, hpb, hqb⟩ := h
      obtain ⟨x, hx, hr⟩ := ih
      exact ⟨b, hpb, Relation.ReflTransGen.head ⟨_, hqb, hx⟩ hr⟩
  · rintro ⟨x, hp, h⟩
    induction h using Relation.ReflTransGen.head_induction_on generalizing y with
    | refl => exact ⟨y, Relation.ReflTransGen.refl, hp⟩
    | head h _ ih =>
      obtain ⟨b, hqb, hpb⟩ := h
      obtain ⟨y', hr, hy'⟩ := ih b hpb
      exact ⟨y', Relation.ReflTransGen.head ⟨_, hp, hqb⟩ hr, hy'⟩

theorem relTr_tightening (X : RelObj) {A' A B B' : RelObj} (h : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X)
    (g : B ⟶ B') : relTr X (h ▷ X ≫ f ≫ g ▷ X) = h ≫ relTr X f ≫ g := hom_ext fun a' b' => by
  have hl : loop (h ▷ X ≫ f ≫ g ▷ X) = loop f := by
    funext x y; simp only [loop, rel_comp, tensorObj_carrier, rel_whiskerRight, Sum.exists,
        Sum.not_liftRel_inl_inr, and_false, exists_false, Sum.liftRel_inr_inr, exists_eq_right,
        false_or, Sum.not_liftRel_inr_inl, false_and, exists_eq_left']
  simp only [rel_relTr, rel_comp, reach_iff, hl]
  simp only [tensorObj_carrier, rel_whiskerRight, Sum.exists, Sum.liftRel_inl_inl,
      Sum.not_liftRel_inr_inl, and_false, exists_false, or_false, Sum.not_liftRel_inl_inr,
      false_and, Sum.liftRel_inr_inr, exists_eq_right, false_or, exists_eq_left', exists_and_left]
  aesop

theorem relTr_vanishing_unit {A B : RelObj} (f : A ⊗ 𝟙_ RelObj ⟶ B ⊗ 𝟙_ RelObj) :
    relTr (𝟙_ RelObj) f = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom := hom_ext fun a b => by
  simp only [rel_relTr, rel_comp, reach_iff]
  simp only [tensorUnit_carrier, IsEmpty.exists_iff, or_false, tensorObj_carrier,
      rel_rightUnitor_inv, Equiv.sumEmpty_symm_apply, rel_rightUnitor_hom, Sum.exists,
      Equiv.sumEmpty_apply_inl, exists_eq_right, exists_eq_left']

theorem relTr_strength (X : RelObj) {A B A' B' : RelObj} (g : A' ⟶ B') (f : A ⊗ X ⟶ B ⊗ X) :
    relTr X ((α_ A' A X).hom ≫ (g ⊗ₘ f) ≫ (α_ B' B X).inv) = g ⊗ₘ relTr X f :=
  hom_ext fun a b => by
    have hl : loop ((α_ A' A X).hom ≫ (g ⊗ₘ f) ≫ (α_ B' B X).inv) = loop f := by
      funext x y; simp only [loop, tensorObj_carrier, rel_comp, rel_assoc_hom,
          Equiv.sumAssoc_apply_inr, rel_tensorHom, rel_assoc_inv, Sum.exists,
          Equiv.sumAssoc_symm_apply_inl, reduceCtorEq, and_false, exists_false,
          Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr, Sum.inr.injEq,
          exists_eq_right, false_or, exists_eq_left', Sum.liftRel_inr_inr]
    simp only [rel_relTr, reach_iff, hl, rel_tensorHom]
    rcases a with a | a <;> rcases b with b | b <;> simp only [tensorObj_carrier, rel_comp,
        rel_assoc_hom, Equiv.sumAssoc_apply_inl_inl, rel_tensorHom, rel_assoc_inv, Sum.exists,
        Equiv.sumAssoc_symm_apply_inl, Sum.inl.injEq, exists_eq_right,
        Equiv.sumAssoc_symm_apply_inr_inl, reduceCtorEq, and_false, exists_false,
        Equiv.sumAssoc_symm_apply_inr_inr, or_self, or_false, exists_eq_left', Sum.liftRel_inl_inl,
        Sum.inr.injEq, false_or, Sum.not_liftRel_inl_inr, Equiv.sumAssoc_apply_inr,
        Sum.not_liftRel_inr_inl, and_self, Sum.liftRel_inr_inr, false_and,
        Equiv.sumAssoc_apply_inl_inr, exists_and_left, rel_relTr, reach_iff]

theorem relTr_sliding {X Y A B : RelObj} (f : A ⊗ X ⟶ B ⊗ Y) (g : Y ⟶ X) :
    relTr Y (A ◁ g ≫ f) = relTr X (f ≫ B ◁ g) := hom_ext fun a b => by
  have h1 : loop (A ◁ g ≫ f) = fun y y' => ∃ x, g.rel y x ∧ f.rel (Sum.inr x) (Sum.inr y') := by
    funext y y'; simp only [loop, rel_comp, tensorObj_carrier, rel_whiskerLeft, Sum.exists,
        Sum.not_liftRel_inr_inl, false_and, exists_false, Sum.liftRel_inr_inr, false_or]
  have h2 : loop (f ≫ B ◁ g) = fun x x' => ∃ y, f.rel (Sum.inr x) (Sum.inr y) ∧ g.rel y x' := by
    funext x x'; simp only [loop, rel_comp, tensorObj_carrier, rel_whiskerLeft, Sum.exists,
        Sum.not_liftRel_inl_inr, and_false, exists_false, Sum.liftRel_inr_inr, false_or]
  simp only [rel_relTr, reach_iff, h1, h2]
  simp only [rel_comp, tensorObj_carrier, rel_whiskerLeft, Sum.exists, Sum.liftRel_inl_inl,
      exists_eq_left', Sum.not_liftRel_inl_inr, false_and, exists_false, or_false,
      Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, false_or, exists_and_left, exists_eq_right,
      and_false]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, hy, y', hr, x, hg, hx⟩
    obtain ⟨x0, hg0, hr0⟩ := (rtg_slide g.rel (fun x y => f.rel (Sum.inr x) (Sum.inr y)) y x).1
      ⟨y', hr, hg⟩
    exact ⟨x0, ⟨y, hy, hg0⟩, x, hr0, hx⟩
  · rintro ⟨x0, ⟨y, hy, hg0⟩, x, hr0, hx⟩
    obtain ⟨y', hr, hg⟩ := (rtg_slide g.rel (fun x y => f.rel (Sum.inr x) (Sum.inr y)) y x).2
      ⟨x0, hg0, hr0⟩
    exact ⟨y, hy, y', hr, x, hg, hx⟩

abbrev innerTr (X Y : RelObj) {A B : RelObj} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    A ⊗ X ⟶ B ⊗ X :=
  relTr Y ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv)

theorem reach_tensor_mp (X Y : RelObj) {A B : RelObj} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y))
    (b : B.carrier) (t : (A ⊗ (X ⊗ Y)).carrier) (h : Reach f t b) :
    (∀ u : (A ⊗ X).carrier, t = Equiv.sumAssoc A.carrier X.carrier Y.carrier (Sum.inl u) →
      Reach (innerTr X Y f) u b) ∧
    (∀ y : Y.carrier, t = Sum.inr (Sum.inr y) →
      ∃ v : (B ⊗ X).carrier, Reach ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) (Sum.inr y) v ∧
        Sum.elim (· = b) (fun x => Reach (innerTr X Y f) (Sum.inr x) b) v) := by
  induction h with
  | done hf =>
    refine ⟨?_, ?_⟩
    · rintro u rfl
      exact Reach.done (Reach.done (by rw [rel_assoc_conj]; simpa only [tensorObj_carrier,
          Equiv.sumAssoc_apply_inl_inl] using hf))
    · rintro y rfl
      exact ⟨Sum.inl _, Reach.done (by rw [rel_assoc_conj]; simpa only [tensorObj_carrier,
          Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_apply_inl_inl] using hf), rfl⟩
  | @step t z b hf _ ih =>
    rcases z with x | y'
    · have ih1 := ih.1 (Sum.inr x) (by simp only [tensorObj_carrier, Equiv.sumAssoc_apply_inl_inr])
      refine ⟨?_, ?_⟩
      · rintro u rfl
        exact Reach.step (Reach.done (by rw [rel_assoc_conj]; simpa only [tensorObj_carrier,
            Equiv.sumAssoc_apply_inl_inr] using hf)) ih1
      · rintro y rfl
        exact ⟨Sum.inr x, Reach.done (by rw [rel_assoc_conj]; simpa only [tensorObj_carrier,
            Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_apply_inl_inr] using hf), ih1⟩
    · obtain ⟨v, hv, hK⟩ := ih.2 y' rfl
      refine ⟨?_, ?_⟩
      · rintro u rfl
        have hG : Reach ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) (Sum.inl u) v :=
          Reach.step (by rw [rel_assoc_conj]; simpa only [tensorObj_carrier,
              Equiv.sumAssoc_apply_inr] using hf) hv
        rcases v with b' | x
        · obtain rfl : b' = b := hK
          exact Reach.done hG
        · exact Reach.step hG hK
      · rintro y rfl
        exact ⟨v, Reach.step (by rw [rel_assoc_conj]; simpa only [tensorObj_carrier,
            Equiv.sumAssoc_apply_inr] using hf) hv, hK⟩

theorem reach_tensor_mpr_inner (X Y : RelObj) {A B : RelObj}
    (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) (b : B.carrier) (u : ((A ⊗ X) ⊗ Y).carrier)
    (v : (B ⊗ X).carrier) (h : Reach ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) u v)
    (hK : Sum.elim (· = b) (fun x => Reach f (Sum.inr (Sum.inl x)) b) v) :
    Reach f (Equiv.sumAssoc A.carrier X.carrier Y.carrier u) b := by
  induction h with
  | done hG =>
    rw [rel_assoc_conj] at hG
    rename_i v'
    rcases v' with b' | x
    · obtain rfl : b' = b := hK
      exact Reach.done (by simpa only [tensorObj_carrier, Equiv.sumAssoc_apply_inl_inl] using hG)
    · exact Reach.step (by simpa only [tensorObj_carrier, Equiv.sumAssoc_apply_inl_inr] using hG) hK
  | step hG _ ih =>
    rw [rel_assoc_conj] at hG
    exact Reach.step (by simpa only [tensorObj_carrier, Equiv.sumAssoc_apply_inr] using hG) (by
        simpa only [tensorObj_carrier, Equiv.sumAssoc_apply_inr] using ih hK)

theorem reach_tensor_mpr (X Y : RelObj) {A B : RelObj} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y))
    (b : B.carrier) (s : (A ⊗ X).carrier) (h : Reach (innerTr X Y f) s b) :
    Reach f (Equiv.sumAssoc A.carrier X.carrier Y.carrier (Sum.inl s)) b := by
  induction h with
  | done hH => exact reach_tensor_mpr_inner X Y f _ _ _ hH rfl
  | step hH _ ih => exact reach_tensor_mpr_inner X Y f _ _ _ hH (by simpa only [tensorObj_carrier,
      Sum.elim_inr, Equiv.sumAssoc_apply_inl_inr] using ih)

theorem relTr_vanishing_tensor (X Y : RelObj) {A B : RelObj}
    (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    relTr (X ⊗ Y) f = relTr X (relTr Y ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv)) :=
  hom_ext fun a b => by
    simp only [rel_relTr]
    exact ⟨fun h => (reach_tensor_mp X Y f b _ h).1 (Sum.inl a) rfl,
      fun h => by simpa only [tensorObj_carrier, Equiv.sumAssoc_apply_inl_inl]
          using reach_tensor_mpr X Y f b _ h⟩

def relSumRightTrace : RightTrace RelObj where
  trace := relTr
  tightening := relTr_tightening
  sliding := relTr_sliding
  vanishing_unit := relTr_vanishing_unit
  vanishing_tensor := relTr_vanishing_tensor
  strength := relTr_strength

def Path {A B X : RelObj} (f : A ⊗ X ⟶ B ⊗ X) :
    (A ⊗ X).carrier → List X.carrier → B.carrier → Prop
  | s, [], b => f.rel s (Sum.inl b)
  | s, x :: xs, b => f.rel s (Sum.inr x) ∧ Path f (Sum.inr x) xs b

theorem reach_iff_path {A B X : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (s : (A ⊗ X).carrier)
    (b : B.carrier) : Reach f s b ↔ ∃ xs, Path f s xs b := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨[], h⟩
    | step h _ ih =>
      obtain ⟨xs, hxs⟩ := ih
      exact ⟨_ :: xs, h, hxs⟩
  · rintro ⟨xs, hxs⟩
    induction xs generalizing s with
    | nil => exact Reach.done hxs
    | cons x xs ih => exact Reach.step hxs.1 (ih _ hxs.2)

theorem relSumRightTrace_chain {A B X : RelObj} (R : A ⊗ X ⟶ B ⊗ X) (a : A.carrier)
    (b : B.carrier) :
    (relSumRightTrace.trace X R).rel a b ↔ ∃ xs : List X.carrier, Path R (Sum.inl a) xs b :=
  reach_iff_path R (Sum.inl a) b

theorem relSumRightTrace_not_compactClosed (X Y : RelObj) (x : X.carrier) :
    IsEmpty (ExactPairing X Y) := by
  refine ⟨fun P => ?_⟩
  have h := congrArg (fun k : 𝟙_ RelObj ⊗ X ⟶ X ⊗ 𝟙_ RelObj => k.rel (Sum.inr x) (Sum.inl x))
    P.evaluation_coevaluation'
  simp only [tensorUnit_carrier, rel_comp, tensorObj_carrier, rel_whiskerRight, rel_assoc_hom,
      rel_whiskerLeft, exists_eq_left', Sum.exists, Sum.not_liftRel_inr_inl, false_and,
      exists_false, Sum.liftRel_inr_inr, Equiv.sumAssoc_apply_inr, and_false, or_self,
      rel_leftUnitor_hom, Equiv.emptySum_apply_inr, rel_rightUnitor_inv, Equiv.sumEmpty_symm_apply,
      Sum.inl.injEq, eq_iff_iff, iff_true] at h

def onePt : RelObj := ⟨Unit⟩

def exchange : onePt ⊗ onePt ⟶ onePt ⊗ onePt := ⟨fun s t => s.isLeft ≠ t.isLeft⟩

theorem relSumRightTrace_sep_loop :
    (relSumRightTrace.trace onePt exchange).rel () () ∧
      ¬ exchange.rel (Sum.inl ()) (Sum.inl ()) := by
  refine ⟨?_, by simp only [exchange, tensorObj_carrier, ne_eq, not_true_eq_false,
      not_false_eq_true]⟩
  exact Reach.step (x := ())
    (by simp only [exchange, tensorObj_carrier, ne_eq]; decide)
    (Reach.done (by simp only [exchange, tensorObj_carrier, ne_eq]; decide))

def twoStep : onePt ⊗ ⟨Bool⟩ ⟶ onePt ⊗ ⟨Bool⟩ :=
  ⟨fun s t => (s = Sum.inl () ∧ t = Sum.inr false) ∨ (s = Sum.inr false ∧ t = Sum.inr true) ∨
    (s = Sum.inr true ∧ t = Sum.inl ())⟩

theorem relSumRightTrace_sep_twoStep :
    (relSumRightTrace.trace (⟨Bool⟩ : RelObj) twoStep).rel () () ∧
      ¬ twoStep.rel (Sum.inl ()) (Sum.inl ()) ∧
      ¬ ∃ x, twoStep.rel (Sum.inl ()) (Sum.inr x) ∧ twoStep.rel (Sum.inr x) (Sum.inl ()) := by
  refine ⟨?_, by simp only [twoStep, tensorObj_carrier, reduceCtorEq, and_false, and_self,
      false_and, or_self, not_false_eq_true], by simp only [twoStep, tensorObj_carrier,
      Sum.inr.injEq, reduceCtorEq, false_and, and_self, or_self, or_false, and_false, false_or,
      Bool.exists_bool, and_true, Bool.false_eq_true, Bool.true_eq_false, true_and,
      not_false_eq_true]⟩
  exact Reach.step (x := false) (Or.inl ⟨rfl, rfl⟩)
    (Reach.step (x := true) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Reach.done (Or.inr (Or.inr ⟨rfl, rfl⟩))))

theorem relSumRightTrace_sep_empty :
    ¬ (relSumRightTrace.trace onePt (⟨fun _ _ => False⟩ : onePt ⊗ onePt ⟶ onePt ⊗ onePt)).rel
      () () := by
  intro h
  cases h with
  | done h => exact h
  | step h _ => exact h

def swapHom (A X : RelObj) : A ⊗ X ⟶ X ⊗ A := ⟨fun s t => s.swap = t⟩

theorem rel_swapHom (A X : RelObj) (s t) : (swapHom A X).rel s t ↔ s.swap = t := Iff.rfl

theorem rel_swap_conj {A B X Y : RelObj} (k : X ⊗ A ⟶ Y ⊗ B) (s t) :
    (swapHom A X ≫ k ≫ swapHom Y B).rel s t ↔ k.rel s.swap t.swap := by
  simp only [rel_comp, rel_swapHom]
  constructor
  · rintro ⟨_, rfl, u, hk, rfl⟩
    simpa only [Sum.swap_swap] using hk
  · intro hk
    exact ⟨_, rfl, _, hk, Sum.swap_swap t⟩

def LPath {A B X : RelObj} (f : X ⊗ A ⟶ X ⊗ B) :
    (X ⊗ A).carrier → List X.carrier → B.carrier → Prop
  | s, [], b => f.rel s (Sum.inr b)
  | s, x :: xs, b => f.rel s (Sum.inl x) ∧ LPath f (Sum.inl x) xs b

def relTrL (X : RelObj) {A B : RelObj} (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  ⟨fun a b => ∃ xs, LPath f (Sum.inr a) xs b⟩

theorem path_swap_conj {A B X : RelObj} (f : X ⊗ A ⟶ X ⊗ B) (s : (A ⊗ X).carrier)
    (xs : List X.carrier) (b : B.carrier) :
    Path (swapHom A X ≫ f ≫ swapHom X B) s xs b ↔ LPath f s.swap xs b := by
  induction xs generalizing s with
  | nil => exact rel_swap_conj f s (Sum.inl b)
  | cons x xs ih => exact and_congr (rel_swap_conj f s (Sum.inr x)) (ih (Sum.inr x))

theorem relTrL_eq (X : RelObj) {A B : RelObj} (f : X ⊗ A ⟶ X ⊗ B) :
    relTrL X f = relTr X (swapHom A X ≫ f ≫ swapHom X B) := hom_ext fun a b => by
  rw [rel_relTr, reach_iff_path]
  exact exists_congr fun xs => (path_swap_conj f (Sum.inl a) xs b).symm

theorem swap_whiskerLeft_swap {X A B : RelObj} (h : A ⟶ B) :
    swapHom A X ≫ X ◁ h ≫ swapHom X B = h ▷ X := hom_ext fun s t => by
  rw [rel_swap_conj]
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [Sum.swap_inl, Sum.swap_inr, rel_whiskerLeft, rel_whiskerRight, Sum.liftRel_inl_inl,
      Sum.liftRel_inr_inr, Sum.not_liftRel_inl_inr, Sum.not_liftRel_inr_inl]

theorem swap_comp_swap (A X : RelObj) : swapHom A X ≫ swapHom X A = 𝟙 _ :=
  hom_ext fun s t => by
    simp only [rel_comp, rel_swapHom, rel_id]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      exact (Sum.swap_swap s).symm
    · rintro rfl
      exact ⟨_, rfl, Sum.swap_swap s⟩

theorem swap_comp_swap_assoc {A X Z : RelObj} (k : A ⊗ X ⟶ Z) :
    swapHom A X ≫ swapHom X A ≫ k = k := by
  rw [← Category.assoc, swap_comp_swap, Category.id_comp]

theorem swap_whiskerRight {A X Y : RelObj} (g : Y ⟶ X) :
    swapHom A Y ≫ g ▷ A = A ◁ g ≫ swapHom A X := hom_ext fun s t => by
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [rel_comp, tensorObj_carrier, rel_swapHom, Sum.swap_inl, rel_whiskerRight,
      exists_eq_left', Sum.not_liftRel_inr_inl, rel_whiskerLeft, Sum.exists, Sum.liftRel_inl_inl,
      reduceCtorEq, and_false, exists_false, Sum.not_liftRel_inl_inr, Sum.swap_inr, Sum.inl.injEq,
      false_and, or_self, Sum.liftRel_inr_inr, Sum.inr.injEq, exists_eq_right, and_self, or_false,
      false_or]

theorem whiskerRight_swap {B X Y : RelObj} (g : Y ⟶ X) :
    g ▷ B ≫ swapHom X B = swapHom Y B ≫ B ◁ g := hom_ext fun s t => by
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [rel_comp, tensorObj_carrier, rel_swapHom, Sum.swap_inl, rel_whiskerRight,
      exists_eq_left', Sum.not_liftRel_inr_inl, rel_whiskerLeft, Sum.exists, Sum.liftRel_inl_inl,
      reduceCtorEq, and_false, exists_false, Sum.not_liftRel_inl_inr, Sum.swap_inr, Sum.inl.injEq,
      false_and, or_self, Sum.liftRel_inr_inr, Sum.inr.injEq, exists_eq_right, and_self, or_false,
      false_or]

theorem relTrL_tightening (X : RelObj) {A' A B B' : RelObj} (h : A' ⟶ A) (f : X ⊗ A ⟶ X ⊗ B)
    (g : B ⟶ B') : relTrL X (X ◁ h ≫ f ≫ X ◁ g) = h ≫ relTrL X f ≫ g := by
  rw [relTrL_eq, relTrL_eq, ← relTr_tightening, ← swap_whiskerLeft_swap h,
    ← swap_whiskerLeft_swap g]
  simp only [Category.assoc, swap_comp_swap_assoc]

theorem relTrL_sliding {X Y A B : RelObj} (f : X ⊗ A ⟶ Y ⊗ B) (g : Y ⟶ X) :
    relTrL Y (g ▷ A ≫ f) = relTrL X (f ≫ g ▷ B) := by
  rw [relTrL_eq, relTrL_eq, Category.assoc, ← Category.assoc (swapHom A Y) (g ▷ A),
    swap_whiskerRight, Category.assoc, relTr_sliding]
  simp only [Category.assoc, whiskerRight_swap]

theorem relTrL_vanishing_unit {A B : RelObj} (f : 𝟙_ RelObj ⊗ A ⟶ 𝟙_ RelObj ⊗ B) :
    relTrL (𝟙_ RelObj) f = (λ_ A).inv ≫ f ≫ (λ_ B).hom := by
  rw [relTrL_eq, relTr_vanishing_unit]
  exact hom_ext fun a b => by
    simp only [Category.assoc, rel_comp, tensorObj_carrier, tensorUnit_carrier, rel_rightUnitor_inv,
      Equiv.sumEmpty_symm_apply, rel_swapHom, rel_rightUnitor_hom, exists_eq_left', Sum.exists,
      Sum.swap_inl, IsEmpty.exists_iff, Sum.swap_inr, Equiv.sumEmpty_apply_inl, exists_eq_right,
      false_or, rel_leftUnitor_inv, Equiv.emptySum_symm_apply, rel_leftUnitor_hom,
      Equiv.emptySum_apply_inr]

theorem relTr_swap_wire (X Y : RelObj) {A B : RelObj} (k : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    relTr (X ⊗ Y) k = relTr (Y ⊗ X) (A ◁ swapHom Y X ≫ k ≫ B ◁ swapHom X Y) := by
  rw [relTr_sliding, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, swap_comp_swap,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem relTrL_vanishing_tensor (X Y : RelObj) {A B : RelObj}
    (f : (X ⊗ Y) ⊗ A ⟶ (X ⊗ Y) ⊗ B) :
    relTrL (X ⊗ Y) f = relTrL Y (relTrL X ((α_ X Y A).inv ≫ f ≫ (α_ X Y B).hom)) := by
  rw [relTrL_eq, relTrL_eq, relTrL_eq, relTr_swap_wire, relTr_vanishing_tensor,
    ← relTr_tightening]
  congr 2
  refine hom_ext fun s t => ?_
  rcases s with (s | s) | s <;> rcases t with (t | t) | t <;>
    simp only [Category.assoc, tensorObj_carrier, rel_comp, rel_assoc_hom,
      Equiv.sumAssoc_apply_inl_inl, rel_whiskerLeft, rel_swapHom, rel_assoc_inv, Sum.exists,
      Equiv.sumAssoc_symm_apply_inl, Sum.inl.injEq, exists_eq_right,
      Equiv.sumAssoc_symm_apply_inr_inl, reduceCtorEq, and_false, exists_false,
      Equiv.sumAssoc_symm_apply_inr_inr, or_self, or_false, exists_eq_left', Sum.swap_inl,
      Sum.not_liftRel_inr_inl, Sum.swap_inr, Sum.liftRel_inl_inl, false_or, Sum.not_liftRel_inl_inr,
      false_and, rel_whiskerRight, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
      Sum.inr.injEq, Sum.liftRel_inr_inr]

theorem tensorHom_swap {A B A' B' : RelObj} (h : A ⟶ B) (g : A' ⟶ B') :
    h ⊗ₘ g = swapHom A A' ≫ (g ⊗ₘ h) ≫ swapHom B' B := hom_ext fun s t => by
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [rel_tensorHom, Sum.liftRel_inl_inl, rel_comp, tensorObj_carrier, rel_swapHom,
      Sum.swap_inl, Sum.exists, reduceCtorEq, and_false, exists_false, Sum.swap_inr, Sum.inl.injEq,
      exists_eq_right, false_or, exists_eq_left', Sum.liftRel_inr_inr, Sum.not_liftRel_inl_inr,
      Sum.inr.injEq, or_false, Sum.not_liftRel_inr_inl]

theorem relTrL_strength (X : RelObj) {A B A' B' : RelObj} (f : X ⊗ A ⟶ X ⊗ B) (g : A' ⟶ B') :
    relTrL X ((α_ X A A').inv ≫ (f ⊗ₘ g) ≫ (α_ X B B').hom) = relTrL X f ⊗ₘ g := by
  rw [relTrL_eq, relTrL_eq, tensorHom_swap (relTr X _) g, ← relTr_strength, ← relTr_tightening]
  congr 1
  refine hom_ext fun s t => ?_
  rcases s with (s | s) | s <;> rcases t with (t | t) | t <;>
    simp only [Category.assoc, tensorObj_carrier, rel_comp, rel_swapHom, Sum.swap_inl,
      rel_assoc_inv, rel_tensorHom, rel_assoc_hom, exists_eq_left', Sum.exists,
      Equiv.sumAssoc_apply_inl_inl, reduceCtorEq, and_false, exists_false,
      Equiv.sumAssoc_apply_inl_inr, Sum.swap_inr, Sum.inl.injEq, exists_eq_right, false_or,
      Equiv.sumAssoc_apply_inr, or_false, Equiv.sumAssoc_symm_apply_inr_inl, Sum.liftRel_inl_inl,
      rel_whiskerRight, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inr,
      Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, Sum.not_liftRel_inl_inr, false_and, or_self,
      Sum.inr.injEq, and_self]

def relSumLeftTrace : LeftTrace RelObj where
  trace := relTrL
  tightening := relTrL_tightening
  sliding := relTrL_sliding
  vanishing_unit := relTrL_vanishing_unit
  vanishing_tensor := relTrL_vanishing_tensor
  strength := relTrL_strength

theorem relSumLeftTrace_chain_iff {A B X : RelObj} (R : X ⊗ A ⟶ X ⊗ B) (a : A.carrier)
    (b : B.carrier) :
    (relSumLeftTrace.trace X R).rel a b ↔ ∃ xs : List X.carrier, LPath R (Sum.inr a) xs b :=
  Iff.rfl

theorem relSumLeftTrace_first_swap {A B X : RelObj} (R : X ⊗ A ⟶ X ⊗ B) :
    relSumLeftTrace.trace X R = relSumRightTrace.trace X (swapHom A X ≫ R ≫ swapHom X B) :=
  relTrL_eq X R

def leftLoop : onePt ⊗ onePt ⟶ onePt ⊗ onePt := ⟨fun s t => s = Sum.inl () ∧ t = Sum.inl ()⟩

theorem relSumLeftTrace_sep_side :
    (relSumRightTrace.trace onePt leftLoop).rel () () ∧
      ¬ (relSumLeftTrace.trace onePt leftLoop).rel () () := by
  refine ⟨Reach.done ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨xs, hxs⟩
  cases xs with
  | nil => exact absurd hxs.1 Sum.inr_ne_inl
  | cons x xs => exact absurd hxs.1.1 Sum.inr_ne_inl

theorem relSumLeftTrace_sep_loop :
    (relSumLeftTrace.trace onePt exchange).rel () () ∧
      ¬ exchange.rel (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨[()], Bool.false_ne_true, Bool.false_ne_true.symm⟩, fun h => h rfl⟩

def twoStepL : (⟨Bool⟩ : RelObj) ⊗ onePt ⟶ (⟨Bool⟩ : RelObj) ⊗ onePt :=
  ⟨fun s t => (s = Sum.inr () ∧ t = Sum.inl false) ∨ (s = Sum.inl false ∧ t = Sum.inl true) ∨
    (s = Sum.inl true ∧ t = Sum.inr ())⟩

theorem relSumLeftTrace_sep_twoStep :
    (relSumLeftTrace.trace (⟨Bool⟩ : RelObj) twoStepL).rel () () ∧
      ¬ twoStepL.rel (Sum.inr ()) (Sum.inr ()) ∧
      ¬ ∃ x, twoStepL.rel (Sum.inr ()) (Sum.inl x) ∧ twoStepL.rel (Sum.inl x) (Sum.inr ()) := by
  refine ⟨⟨[false, true], Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩),
    Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_, ?_⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h
  · rintro ⟨x, (⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩), (⟨h2, -⟩ | ⟨-, h2⟩ | ⟨h2, -⟩)⟩ <;> cases h1 <;>
      cases h2

theorem relSumRightTrace_yanking (X : RelObj) :
    relSumRightTrace.trace X (swapHom X X) = 𝟙 X := hom_ext fun a b => by
  refine ⟨fun h => ?_, fun h => Reach.step (x := a) rfl (Reach.done (congrArg Sum.inl h))⟩
  cases h with
  | done h => exact absurd h Sum.inr_ne_inl
  | step h h' =>
    cases h
    cases h' with
    | done h' => exact Sum.inl.inj h'
    | step h' _ => exact absurd h' Sum.inl_ne_inr

theorem relSumLeftTrace_yanking (X : RelObj) :
    relSumLeftTrace.trace X (swapHom X X) = 𝟙 X := by
  rw [relSumLeftTrace_first_swap, swap_comp_swap_assoc]
  exact relSumRightTrace_yanking X

def ich {A Y X : Type} : A ⊕ (Y ⊕ X) → Y ⊕ (A ⊕ X)
  | Sum.inl a => Sum.inr (Sum.inl a)
  | Sum.inr (Sum.inl y) => Sum.inl y
  | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)

theorem rel_ich_left {X Y A B : RelObj} (f : Y ⊗ (A ⊗ X) ⟶ Y ⊗ (B ⊗ X)) (s t) :
    (A ◁ swapHom Y X ≫ ((α_ A X Y).inv ≫ swapHom (A ⊗ X) Y ≫ f ≫ swapHom Y (B ⊗ X) ≫
      (α_ B X Y).hom) ≫ B ◁ swapHom X Y).rel s t ↔ f.rel (ich s) (ich t) := by
  rcases s with a | y | x <;> rcases t with b | y' | x' <;>
    simp only [Category.assoc, tensorObj_carrier, rel_comp, rel_whiskerLeft, rel_assoc_inv,
      rel_swapHom, rel_assoc_hom, exists_eq_left', Sum.exists, Sum.swap_inl,
      Equiv.sumAssoc_apply_inr, Sum.not_liftRel_inr_inl, and_false, exists_false, Sum.swap_inr,
      Equiv.sumAssoc_apply_inl_inl, Sum.liftRel_inl_inl, exists_eq_right,
      Equiv.sumAssoc_apply_inl_inr, or_false, false_or, Equiv.sumAssoc_symm_apply_inl,
      Sum.not_liftRel_inl_inr, false_and, ich, Sum.liftRel_inr_inr, Sum.inl.injEq, reduceCtorEq,
      or_self, Sum.inr.injEq, Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumAssoc_symm_apply_inr_inl]

theorem rel_ich_right {X Y A B : RelObj} (f : Y ⊗ (A ⊗ X) ⟶ Y ⊗ (B ⊗ X)) (s t) :
    ((α_ A Y X).inv ≫ swapHom A Y ▷ X ≫ (α_ Y A X).hom ≫ f ≫ (α_ Y B X).inv ≫
      swapHom Y B ▷ X ≫ (α_ B Y X).hom).rel s t ↔ f.rel (ich s) (ich t) := by
  rcases s with a | y | x <;> rcases t with b | y' | x' <;>
    simp only [tensorObj_carrier, rel_comp, rel_assoc_inv, Equiv.sumAssoc_symm_apply_inl,
      rel_whiskerRight, rel_assoc_hom, Sum.exists, Equiv.sumAssoc_apply_inl_inl, Sum.inl.injEq,
      exists_eq_right, Equiv.sumAssoc_apply_inl_inr, reduceCtorEq, and_false, exists_false,
      or_false, Equiv.sumAssoc_apply_inr, exists_eq_left', Sum.liftRel_inl_inl, rel_swapHom,
      Sum.swap_inl, Equiv.sumAssoc_symm_apply_inr_inl, Sum.swap_inr,
      Equiv.sumAssoc_symm_apply_inr_inr, Sum.not_liftRel_inr_inl, false_or, false_and,
      Sum.inr.injEq, Sum.not_liftRel_inl_inr, ich, or_self, Sum.liftRel_inr_inr]

theorem relSum_interchange {X Y A B : RelObj} (f : Y ⊗ (A ⊗ X) ⟶ Y ⊗ (B ⊗ X)) :
    relSumRightTrace.trace X (relSumLeftTrace.trace Y f) =
      relSumLeftTrace.trace Y
        (relSumRightTrace.trace X ((α_ Y A X).hom ≫ f ≫ (α_ Y B X).inv)) := by
  change relTr X (relTrL Y f) = relTrL Y (relTr X _)
  rw [relTrL_eq, relTrL_eq, ← relTr_tightening]
  have hL := relTr_vanishing_tensor X Y
    ((α_ A X Y).inv ≫ swapHom (A ⊗ X) Y ≫ f ≫ swapHom Y (B ⊗ X) ≫ (α_ B X Y).hom)
  have hR := relTr_vanishing_tensor Y X ((α_ A Y X).inv ≫ swapHom A Y ▷ X ≫
    ((α_ Y A X).hom ≫ f ≫ (α_ Y B X).inv) ≫ swapHom Y B ▷ X ≫ (α_ B Y X).hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at hL hR
  rw [Category.assoc, Category.assoc, ← hL, ← hR, relTr_swap_wire X Y]
  exact congrArg (relTr (Y ⊗ X))
    (hom_ext fun s t => (rel_ich_left f s t).trans (rel_ich_right f s t).symm)

theorem uniform_reach_fwd {A B X Y : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (g : A ⊗ Y ⟶ B ⊗ Y)
    (h : X ⟶ Y) (e : f ≫ B ◁ h = A ◁ h ≫ g) (s : (A ⊗ X).carrier) (b : B.carrier)
    (hr : Reach f s b) : ∃ t, (A ◁ h).rel s t ∧ Reach g t b := by
  have key : ∀ s t, (f ≫ B ◁ h).rel s t ↔ (A ◁ h ≫ g).rel s t := fun s t => by rw [e]
  induction hr with
  | done hf =>
    obtain ⟨t, ht, hg⟩ := (key _ _).1 ⟨_, hf, Sum.LiftRel.inl rfl⟩
    exact ⟨t, ht, Reach.done hg⟩
  | step hf _ ih =>
    obtain ⟨t, ht, hr⟩ := ih
    cases ht with
    | inr hxy =>
      obtain ⟨t', ht', hg⟩ := (key _ _).1 ⟨_, hf, Sum.LiftRel.inr hxy⟩
      exact ⟨t', ht', Reach.step hg hr⟩

theorem uniform_reach_bwd {A B X Y : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (g : A ⊗ Y ⟶ B ⊗ Y)
    (h : X ⟶ Y) (e : f ≫ B ◁ h = A ◁ h ≫ g) (t : (A ⊗ Y).carrier) (b : B.carrier)
    (hr : Reach g t b) : ∀ s, (A ◁ h).rel s t → Reach f s b := by
  have key : ∀ s t, (f ≫ B ◁ h).rel s t ↔ (A ◁ h ≫ g).rel s t := fun s t => by rw [e]
  induction hr with
  | done hg =>
    intro s hs
    obtain ⟨u, hu, hl⟩ := (key _ _).2 ⟨_, hs, hg⟩
    cases hl with
    | inl hb => exact hb ▸ Reach.done hu
  | step hg _ ih =>
    intro s hs
    obtain ⟨u, hu, hl⟩ := (key _ _).2 ⟨_, hs, hg⟩
    cases hl with
    | inr hxy => exact Reach.step hu (ih _ (Sum.LiftRel.inr hxy))

theorem relSumRightTrace_isUniform_top : relSumRightTrace.IsUniform ⊤ := by
  intro A B X Y f g h _ e
  refine hom_ext fun a b => ⟨fun hf => ?_, fun hg => uniform_reach_bwd f g h e _ b hg _ ?_⟩
  · obtain ⟨t, ht, hr⟩ := uniform_reach_fwd f g h e _ b hf
    cases ht with
    | inl ha => exact ha ▸ hr
  · exact Sum.LiftRel.inl rfl

abbrev doubling : RelObj ⥤ RelObj where
  obj X := ⟨X.carrier × Bool⟩
  map R := ⟨fun p q => R.rel p.1 q.1 ∧ p.2 = q.2⟩
  map_id X := hom_ext fun p q => by
    simp only [rel_id, Prod.ext_iff]
  map_comp R S := hom_ext fun p q => by
    simp only [rel_comp]
    exact ⟨fun ⟨⟨y, h1, h2⟩, h3⟩ => ⟨(y, p.2), ⟨h1, rfl⟩, h2, h3⟩,
      fun ⟨y, ⟨h1, h3⟩, h2, h4⟩ => ⟨⟨y.1, h1, h2⟩, h3.trans h4⟩⟩

def doublingCore : doubling.CoreMonoidal where
  εIso := graphIso (Equiv.equivEmpty ((⟨Empty⟩ : RelObj).carrier × Bool)).symm
  μIso X Y := graphIso (Equiv.sumProdDistrib X.carrier Y.carrier Bool).symm
  μIso_hom_natural_left f X' := hom_ext fun p q => by
    simp only [rel_comp, rel_whiskerRight, graphIso]
    rcases p with ⟨p, i⟩ | ⟨p, i⟩ <;> rcases q with ⟨q | q, j⟩ <;>
      simp only [tensorObj_carrier, Prod.ext_iff, Sum.exists, Sum.liftRel_inl_inl,
        Equiv.sumProdDistrib_symm_apply_left, Sum.inl.injEq, Prod.exists, exists_eq_right_right,
        exists_eq_right, Sum.not_liftRel_inl_inr, Equiv.sumProdDistrib_symm_apply_right,
        reduceCtorEq, false_and, and_self, exists_false, or_false, ↓existsAndEq, true_and,
        and_false, Sum.inr.injEq, or_self, Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, false_or]
  μIso_hom_natural_right X' f := hom_ext fun p q => by
    simp only [rel_comp, rel_whiskerLeft, graphIso]
    rcases p with ⟨p, i⟩ | ⟨p, i⟩ <;> rcases q with ⟨q | q, j⟩ <;>
      simp only [tensorObj_carrier, Prod.ext_iff, Sum.exists, Sum.liftRel_inl_inl,
        Equiv.sumProdDistrib_symm_apply_left, Sum.inl.injEq, Prod.exists, exists_eq_right_right,
        exists_eq_right, Sum.not_liftRel_inl_inr, Equiv.sumProdDistrib_symm_apply_right,
        reduceCtorEq, false_and, and_self, exists_false, or_false, ↓existsAndEq, true_and,
        and_false, Sum.inr.injEq, or_self, Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, false_or]
  associativity X Y Z := hom_ext fun p q => by
    simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_assoc_hom, graphIso]
    rcases p with (⟨p, i⟩ | ⟨p, i⟩) | ⟨p, i⟩ <;> rcases q with ⟨q | q | q, j⟩ <;>
      simp only [tensorObj_carrier, Prod.ext_iff, ↓existsAndEq, true_and, Sum.exists,
        Sum.liftRel_inl_inl, Equiv.sumProdDistrib_symm_apply_left, Prod.exists,
        exists_eq_right_right, Sum.inl.injEq, Equiv.sumAssoc_apply_inl_inl, exists_eq_right,
        reduceCtorEq, false_and, Equiv.sumAssoc_apply_inl_inr, and_self, exists_false, or_false,
        Sum.not_liftRel_inl_inr, Equiv.sumProdDistrib_symm_apply_right, Equiv.sumAssoc_apply_inr,
        and_false, Sum.inr.injEq, or_self, Sum.not_liftRel_inr_inl, Sum.liftRel_inr_inr, false_or]
  left_unitality X := hom_ext fun p q => by
    simp only [rel_comp, rel_whiskerRight, rel_leftUnitor_hom, graphIso]
    rcases p with ⟨p, i⟩ | ⟨p, i⟩
    simp only [tensorUnit_carrier, Equiv.emptySum_apply_inr, Prod.ext_iff, tensorObj_carrier,
      ↓existsAndEq, true_and, Sum.exists, Sum.not_liftRel_inr_inl,
      Equiv.sumProdDistrib_symm_apply_left, false_and, IsEmpty.exists_iff, Sum.liftRel_inr_inr,
      Equiv.sumProdDistrib_symm_apply_right, Prod.exists, exists_eq_right_right, exists_eq_right,
      false_or]
  right_unitality X := hom_ext fun p q => by
    simp only [rel_comp, rel_whiskerLeft, rel_rightUnitor_hom, graphIso]
    rcases p with ⟨p, i⟩ | ⟨p, i⟩
    simp only [tensorUnit_carrier, Equiv.sumEmpty_apply_inl, Prod.ext_iff, tensorObj_carrier,
      ↓existsAndEq, true_and, Sum.exists, Sum.liftRel_inl_inl, Equiv.sumProdDistrib_symm_apply_left,
      Prod.exists, exists_eq_right_right, exists_eq_right, Sum.not_liftRel_inl_inr,
      Equiv.sumProdDistrib_symm_apply_right, false_and, IsEmpty.exists_iff, or_false]

scoped instance doublingMonoidal : doubling.Monoidal := doublingCore.toMonoidal

theorem rel_doubling_conj {A B X Y : RelObj} (f : A ⊗ X ⟶ B ⊗ Y) (u v) :
    (Functor.LaxMonoidal.μ doubling A X ≫ doubling.map f ≫
      Functor.OplaxMonoidal.δ doubling B Y).rel u v ↔
    f.rel ((Equiv.sumProdDistrib _ _ Bool).symm u).1 ((Equiv.sumProdDistrib _ _ Bool).symm v).1 ∧
      ((Equiv.sumProdDistrib _ _ Bool).symm u).2 = ((Equiv.sumProdDistrib _ _ Bool).symm v).2 := by
  refine ⟨?_, fun h => ⟨_, rfl, _, h, Equiv.apply_symm_apply _ v⟩⟩
  rintro ⟨_, rfl, w, h, rfl⟩
  rwa [Equiv.symm_symm, Equiv.symm_apply_apply]

theorem reach_doubling_fwd {A B X : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (u) (v : (doubling.obj B).carrier)
    (h : Reach (Functor.LaxMonoidal.μ doubling A X ≫ doubling.map f ≫
      Functor.OplaxMonoidal.δ doubling B X) u v) :
    Reach f ((Equiv.sumProdDistrib _ _ Bool).symm u).1 v.1 ∧
      ((Equiv.sumProdDistrib _ _ Bool).symm u).2 = v.2 := by
  induction h with
  | done hg =>
    rw [rel_doubling_conj] at hg
    exact ⟨Reach.done hg.1, hg.2⟩
  | step hg _ ih =>
    rw [rel_doubling_conj] at hg
    exact ⟨Reach.step hg.1 ih.1, hg.2.trans ih.2⟩

theorem reach_doubling_bwd {A B X : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (s) (b : B.carrier)
    (h : Reach f s b) (i : Bool) :
    Reach (Functor.LaxMonoidal.μ doubling A X ≫ doubling.map f ≫
      Functor.OplaxMonoidal.δ doubling B X) (Equiv.sumProdDistrib _ _ Bool (s, i)) (b, i) := by
  induction h with
  | done hf =>
    refine Reach.done ((rel_doubling_conj f _ _).2 ?_)
    rw [Equiv.symm_apply_apply]
    exact ⟨hf, rfl⟩
  | @step s x b hf _ ih =>
    refine Reach.step (x := (x, i)) ((rel_doubling_conj f _ _).2 ?_) ih
    rw [Equiv.symm_apply_apply]
    exact ⟨hf, rfl⟩

theorem doubling_preservesRightTrace :
    doubling.PreservesRightTrace relSumRightTrace relSumRightTrace := by
  intro X A B f
  refine hom_ext fun ⟨a, i⟩ ⟨b, j⟩ => ⟨fun h => ?_, fun h => reach_doubling_fwd f _ (b, j) h⟩
  obtain ⟨hr, rfl⟩ := h
  exact reach_doubling_bwd f _ _ hr i

theorem doubling_preservesLeftTrace :
    doubling.PreservesLeftTrace relSumLeftTrace relSumLeftTrace := by
  intro X A B f
  change doubling.map (relTrL X f) = relTrL (doubling.obj X) _
  rw [relTrL_eq, relTrL_eq]
  refine (doubling_preservesRightTrace X (swapHom A X ≫ f ≫ swapHom X B)).trans
    (congrArg (relTr (doubling.obj X)) (hom_ext fun u v => ?_))
  rw [rel_doubling_conj, rel_swap_conj, rel_swap_conj, rel_doubling_conj]
  rcases u with ⟨a, i⟩ | ⟨x, i⟩ <;> rcases v with ⟨b, j⟩ | ⟨y, j⟩ <;> exact Iff.rfl

theorem doubling_obj_onePt_not_iso : IsEmpty (doubling.obj onePt ≅ onePt) := by
  refine ⟨fun e => ?_⟩
  have key : ∀ p q, (e.hom ≫ e.inv).rel p q ↔ p = q := fun p q => by
    rw [e.hom_inv_id]
    exact Iff.rfl
  obtain ⟨⟨⟩, h1, -⟩ := (key ((), false) ((), false)).2 rfl
  obtain ⟨⟨⟩, -, h2⟩ := (key ((), true) ((), true)).2 rfl
  exact Bool.false_ne_true (congrArg Prod.snd ((key ((), false) ((), true)).1 ⟨(), h1, h2⟩))

end TracedBasicLitModels

namespace TracedRelProd

open CategoryTheory MonoidalCategory

structure RelObj : Type 1 where
  carrier : Type

structure RelHom (X Y : RelObj) : Type where
  rel : X.carrier → Y.carrier → Prop

theorem RelHom.ext' {X Y : RelObj} {f g : RelHom X Y}
    (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g := by
  cases f; cases g
  congr
  funext x y
  exact propext (h x y)

scoped instance relCategory : Category RelObj where
  Hom := RelHom
  id X := ⟨fun x y => x = y⟩
  comp f g := ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z⟩
  id_comp f := RelHom.ext' fun x y => by
    constructor
    · rintro ⟨_, rfl, h⟩; exact h
    · intro h; exact ⟨x, rfl, h⟩
  comp_id f := RelHom.ext' fun x y => by
    constructor
    · rintro ⟨_, h, rfl⟩; exact h
    · intro h; exact ⟨y, h, rfl⟩
  assoc f g h := RelHom.ext' fun x w => by
    constructor
    · rintro ⟨z, ⟨y, hf, hg⟩, hh⟩; exact ⟨y, hf, z, hg, hh⟩
    · rintro ⟨y, hf, z, hg, hh⟩; exact ⟨z, ⟨y, hf, hg⟩, hh⟩

theorem hom_ext {X Y : RelObj} {f g : X ⟶ Y} (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g :=
  RelHom.ext' h

theorem rel_comp {X Y Z : RelObj} (f : X ⟶ Y) (g : Y ⟶ Z) (x z) :
    (f ≫ g).rel x z ↔ ∃ y, f.rel x y ∧ g.rel y z := Iff.rfl

theorem rel_id {X : RelObj} (x y : X.carrier) : (𝟙 X : X ⟶ X).rel x y ↔ x = y := Iff.rfl

def graphIso {X Y : RelObj} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := ⟨fun x y => e x = y⟩
  inv := ⟨fun y x => e.symm y = x⟩
  hom_inv_id := hom_ext fun x y => by
    constructor
    · rintro ⟨_, rfl, rfl⟩; exact (e.symm_apply_apply x).symm
    · rintro rfl; exact ⟨e x, rfl, e.symm_apply_apply x⟩
  inv_hom_id := hom_ext fun x y => by
    constructor
    · rintro ⟨_, rfl, rfl⟩; exact (e.apply_symm_apply x).symm
    · rintro rfl; exact ⟨e.symm x, rfl, e.apply_symm_apply x⟩

scoped instance relProdStruct : MonoidalCategoryStruct RelObj where
  tensorObj X Y := ⟨X.carrier × Y.carrier⟩
  whiskerLeft _ _ _ f := ⟨fun p q => p.1 = q.1 ∧ f.rel p.2 q.2⟩
  whiskerRight f _ := ⟨fun p q => f.rel p.1 q.1 ∧ p.2 = q.2⟩
  tensorHom f g := ⟨fun p q => f.rel p.1 q.1 ∧ g.rel p.2 q.2⟩
  tensorUnit := ⟨Unit⟩
  associator X Y Z := graphIso (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := graphIso (Equiv.punitProd X.carrier)
  rightUnitor X := graphIso (Equiv.prodPUnit X.carrier)

theorem rel_whiskerLeft {X Y Z : RelObj} (f : Y ⟶ Z) (p : (X ⊗ Y).carrier) (q : (X ⊗ Z).carrier) :
    (X ◁ f).rel p q ↔ p.1 = q.1 ∧ f.rel p.2 q.2 := Iff.rfl

theorem rel_whiskerRight {X Y Z : RelObj} (f : Y ⟶ Z) (p : (Y ⊗ X).carrier)
    (q : (Z ⊗ X).carrier) : (f ▷ X).rel p q ↔ f.rel p.1 q.1 ∧ p.2 = q.2 := Iff.rfl

theorem rel_tensorHom {X Y X' Y' : RelObj} (f : X ⟶ Y) (g : X' ⟶ Y') (p : (X ⊗ X').carrier)
    (q : (Y ⊗ Y').carrier) : (f ⊗ₘ g).rel p q ↔ f.rel p.1 q.1 ∧ g.rel p.2 q.2 := Iff.rfl

theorem rel_assoc_hom {X Y Z : RelObj} (p : ((X ⊗ Y) ⊗ Z).carrier) (q : (X ⊗ (Y ⊗ Z)).carrier) :
    (α_ X Y Z).hom.rel p q ↔ (p.1.1, p.1.2, p.2) = q := Iff.rfl

theorem rel_assoc_inv {X Y Z : RelObj} (p : (X ⊗ (Y ⊗ Z)).carrier) (q : ((X ⊗ Y) ⊗ Z).carrier) :
    (α_ X Y Z).inv.rel p q ↔ ((p.1, p.2.1), p.2.2) = q := Iff.rfl

theorem rel_leftUnitor_hom {X : RelObj} (p : (𝟙_ RelObj ⊗ X).carrier) (x : X.carrier) :
    (λ_ X).hom.rel p x ↔ p.2 = x := Iff.rfl

theorem rel_leftUnitor_inv {X : RelObj} (x : X.carrier) (p : (𝟙_ RelObj ⊗ X).carrier) :
    (λ_ X).inv.rel x p ↔ ((), x) = p := Iff.rfl

theorem rel_rightUnitor_hom {X : RelObj} (p : (X ⊗ 𝟙_ RelObj).carrier) (x : X.carrier) :
    (ρ_ X).hom.rel p x ↔ p.1 = x := Iff.rfl

theorem rel_rightUnitor_inv {X : RelObj} (x : X.carrier) (p : (X ⊗ 𝟙_ RelObj).carrier) :
    (ρ_ X).inv.rel x p ↔ (x, ()) = p := Iff.rfl

scoped instance relProdMonoidal : MonoidalCategory RelObj where
  tensorHom_def _ _ := hom_ext fun ⟨a, c⟩ ⟨b, d⟩ => by
    constructor
    · rintro ⟨hf, hg⟩; exact ⟨(b, c), ⟨hf, rfl⟩, rfl, hg⟩
    · rintro ⟨⟨b', c'⟩, ⟨hf, ⟨⟩⟩, ⟨⟩, hg⟩; exact ⟨hf, hg⟩
  id_tensorHom_id _ _ := hom_ext fun _ _ => Prod.ext_iff.symm
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨⟨y, z⟩, ⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨y, h1, h3⟩, z, h2, h4⟩
    · rintro ⟨⟨y, h1, h3⟩, z, h2, h4⟩; exact ⟨(y, z), ⟨h1, h2⟩, h3, h4⟩
  whiskerLeft_id _ _ := hom_ext fun _ _ => Prod.ext_iff.symm
  id_whiskerRight _ _ := hom_ext fun _ _ => Prod.ext_iff.symm
  associator_naturality _ _ _ := hom_ext fun ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩ => by
    constructor
    · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨⟩⟩; exact ⟨(a, b, c), rfl, h1, h2, h3⟩
    · rintro ⟨_, ⟨⟩, h1, h2, h3⟩; exact ⟨((a', b'), c'), ⟨⟨h1, h2⟩, h3⟩, rfl⟩
  leftUnitor_naturality _ := hom_ext fun ⟨u, x⟩ y => by
    constructor
    · rintro ⟨⟨_, z⟩, ⟨_, h⟩, ⟨⟩⟩; exact ⟨x, rfl, h⟩
    · rintro ⟨_, ⟨⟩, h⟩; exact ⟨(u, y), ⟨rfl, h⟩, rfl⟩
  rightUnitor_naturality _ := hom_ext fun ⟨x, u⟩ y => by
    constructor
    · rintro ⟨⟨z, _⟩, ⟨h, _⟩, ⟨⟩⟩; exact ⟨x, rfl, h⟩
    · rintro ⟨_, ⟨⟩, h⟩; exact ⟨(y, u), ⟨h, rfl⟩, rfl⟩
  pentagon _ _ _ _ := hom_ext fun ⟨⟨⟨w, x⟩, y⟩, z⟩ ⟨w', x', y', z'⟩ => by
    constructor
    · rintro ⟨⟨m, n⟩, ⟨h1, h2⟩, ⟨k, l⟩, h3, h4, h5⟩
      cases h1; cases h2; cases h3; cases h4; cases h5
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨_, ⟨⟩, ⟨⟩⟩
      exact ⟨((w, x, y), z), ⟨rfl, rfl⟩, (w, (x, y), z), rfl, rfl, rfl⟩
  triangle _ _ := hom_ext fun ⟨⟨x, u⟩, y⟩ ⟨x', y'⟩ => by
    constructor
    · rintro ⟨_, ⟨⟩, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨_, rfl, h1, h2⟩

def relProdTr (X : RelObj) {A B : RelObj} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  ⟨fun a b => ∃ x, f.rel (a, x) (b, x)⟩

def relProdTrL (X : RelObj) {A B : RelObj} (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  ⟨fun a b => ∃ x, f.rel (x, a) (x, b)⟩

def relProdRightTrace : RightTrace RelObj where
  trace := relProdTr
  tightening := fun X {_ _ _ _} h f g => hom_ext fun a' b' => by
    constructor
    · rintro ⟨x, ⟨a, x₁⟩, ⟨ha, h1⟩, ⟨b, x₂⟩, hf, hg, h2⟩
      cases h1; cases h2
      exact ⟨a, ha, b, ⟨_, hf⟩, hg⟩
    · rintro ⟨a, ha, b, ⟨x, hf⟩, hg⟩
      exact ⟨x, (a, x), ⟨ha, rfl⟩, (b, x), hf, hg, rfl⟩
  sliding f g := hom_ext fun a b => by
    constructor
    · rintro ⟨y, ⟨a₁, x⟩, ⟨h1, hg⟩, hf⟩
      cases h1
      exact ⟨x, (b, y), hf, rfl, hg⟩
    · rintro ⟨x, ⟨b₁, y⟩, hf, h1, hg⟩
      cases h1
      exact ⟨y, (a, x), ⟨rfl, hg⟩, hf⟩
  vanishing_unit f := hom_ext fun a b => by
    constructor
    · rintro ⟨⟨⟩, hf⟩; exact ⟨_, rfl, _, hf, rfl⟩
    · rintro ⟨_, ⟨⟩, ⟨b₁, ⟨⟩⟩, hf, h⟩
      cases h
      exact ⟨(), hf⟩
  vanishing_tensor := fun X Y {_ _} f => hom_ext fun a b => by
    constructor
    · rintro ⟨⟨x, y⟩, hf⟩; exact ⟨x, y, _, rfl, _, hf, rfl⟩
    · rintro ⟨x, y, _, ⟨⟩, ⟨b₁, x₁, y₁⟩, hf, h⟩
      cases h
      exact ⟨(_, _), hf⟩
  strength := fun X {_ _ _ _} g f => hom_ext fun ⟨a', a⟩ ⟨b', b⟩ => by
    constructor
    · rintro ⟨x, _, ⟨⟩, ⟨b₁, b₂, x₁⟩, ⟨hg, hf⟩, h⟩
      cases h
      exact ⟨hg, _, hf⟩
    · rintro ⟨hg, x, hf⟩
      exact ⟨x, _, rfl, (b', b, x), ⟨hg, hf⟩, rfl⟩

def relProdLeftTrace : LeftTrace RelObj where
  trace := relProdTrL
  tightening := fun X {_ _ _ _} h f g => hom_ext fun a' b' => by
    constructor
    · rintro ⟨x, ⟨x₁, a⟩, ⟨h1, ha⟩, ⟨x₂, b⟩, hf, h2, hg⟩
      cases h1; cases h2
      exact ⟨a, ha, b, ⟨_, hf⟩, hg⟩
    · rintro ⟨a, ha, b, ⟨x, hf⟩, hg⟩
      exact ⟨x, (x, a), ⟨rfl, ha⟩, (x, b), hf, rfl, hg⟩
  sliding f g := hom_ext fun a b => by
    constructor
    · rintro ⟨y, ⟨x, a₁⟩, ⟨hg, h1⟩, hf⟩
      cases h1
      exact ⟨x, (y, b), hf, hg, rfl⟩
    · rintro ⟨x, ⟨y, b₁⟩, hf, hg, h1⟩
      cases h1
      exact ⟨y, (x, a), ⟨hg, rfl⟩, hf⟩
  vanishing_unit f := hom_ext fun a b => by
    constructor
    · rintro ⟨⟨⟩, hf⟩; exact ⟨_, rfl, _, hf, rfl⟩
    · rintro ⟨_, ⟨⟩, ⟨⟨⟩, b₁⟩, hf, h⟩
      cases h
      exact ⟨(), hf⟩
  vanishing_tensor := fun X Y {_ _} f => hom_ext fun a b => by
    constructor
    · rintro ⟨⟨x, y⟩, hf⟩; exact ⟨y, x, _, rfl, _, hf, rfl⟩
    · rintro ⟨y, x, _, ⟨⟩, ⟨⟨x₁, y₁⟩, b₁⟩, hf, h⟩
      cases h
      exact ⟨(_, _), hf⟩
  strength := fun X {_ _ _ _} f g => hom_ext fun ⟨a, a'⟩ ⟨b, b'⟩ => by
    constructor
    · rintro ⟨x, _, ⟨⟩, ⟨⟨x₁, b₁⟩, b₂⟩, ⟨hf, hg⟩, h⟩
      cases h
      exact ⟨⟨_, hf⟩, hg⟩
    · rintro ⟨⟨x, hf⟩, hg⟩
      exact ⟨x, _, rfl, ((x, b), b'), ⟨hf, hg⟩, rfl⟩

theorem rel_relProdRightTrace (X : RelObj) {A B : RelObj} (f : A ⊗ X ⟶ B ⊗ X) (a b) :
    (relProdRightTrace.trace X f).rel a b ↔ ∃ x, f.rel (a, x) (b, x) := Iff.rfl

theorem rel_relProdLeftTrace (X : RelObj) {A B : RelObj} (f : X ⊗ A ⟶ X ⊗ B) (a b) :
    (relProdLeftTrace.trace X f).rel a b ↔ ∃ x, f.rel (x, a) (x, b) := Iff.rfl

def cup (X : RelObj) : 𝟙_ RelObj ⟶ X ⊗ X := ⟨fun _ p => p.1 = p.2⟩

def cap (X : RelObj) : X ⊗ X ⟶ 𝟙_ RelObj := ⟨fun p _ => p.1 = p.2⟩

theorem rel_cup (X : RelObj) (u : Unit) (p : (X ⊗ X).carrier) : (cup X).rel u p ↔ p.1 = p.2 :=
  Iff.rfl

theorem rel_cap (X : RelObj) (p : (X ⊗ X).carrier) (u : Unit) : (cap X).rel p u ↔ p.1 = p.2 :=
  Iff.rfl

theorem cup_cap_zigzag_left (X : RelObj) :
    (ρ_ X).inv ≫ X ◁ cup X ≫ (α_ X X X).inv ≫ cap X ▷ X ≫ (λ_ X).hom = 𝟙 X :=
  hom_ext fun x y => by
    simp only [rel_comp, rel_rightUnitor_inv, rel_whiskerLeft, rel_cup, rel_assoc_inv,
      rel_whiskerRight, rel_cap, rel_leftUnitor_hom, rel_id]
    constructor
    · rintro ⟨_, rfl, ⟨x₁, a, b⟩, ⟨h1, h2⟩, _, rfl, ⟨u, c⟩, ⟨h3, h4⟩, h5⟩
      dsimp only at h1 h2 h3 h4 h5 ⊢
      subst_vars
      rfl
    · rintro rfl
      exact ⟨_, rfl, (x, x, x), ⟨rfl, rfl⟩, _, rfl, ((), x), ⟨rfl, rfl⟩, rfl⟩

theorem cup_cap_zigzag_right (X : RelObj) :
    (λ_ X).inv ≫ cup X ▷ X ≫ (α_ X X X).hom ≫ X ◁ cap X ≫ (ρ_ X).hom = 𝟙 X :=
  hom_ext fun x y => by
    simp only [rel_comp, rel_leftUnitor_inv, rel_whiskerRight, rel_cup, rel_assoc_hom,
      rel_whiskerLeft, rel_cap, rel_rightUnitor_hom, rel_id]
    constructor
    · rintro ⟨_, rfl, ⟨⟨a, b⟩, x₁⟩, ⟨h1, h2⟩, _, rfl, ⟨c, u⟩, ⟨h3, h4⟩, h5⟩
      dsimp only at h1 h2 h3 h4 h5 ⊢
      subst_vars
      rfl
    · rintro rfl
      exact ⟨_, rfl, ((x, x), x), ⟨rfl, rfl⟩, _, rfl, (x, ()), ⟨rfl, rfl⟩, rfl⟩

theorem relProdRightTrace_eq_remark55 (X : RelObj) {A B : RelObj} (f : A ⊗ X ⟶ B ⊗ X) :
    relProdRightTrace.trace X f =
      (ρ_ A).inv ≫ A ◁ cup X ≫ (α_ A X X).inv ≫ f ▷ X ≫ (α_ B X X).hom ≫ B ◁ cap X ≫
        (ρ_ B).hom :=
  hom_ext fun a b => by
    simp only [rel_relProdRightTrace, rel_comp, rel_rightUnitor_inv, rel_whiskerLeft, rel_cup,
      rel_assoc_inv, rel_whiskerRight, rel_assoc_hom, rel_cap, rel_rightUnitor_hom]
    constructor
    · rintro ⟨x, hf⟩
      exact ⟨_, rfl, (a, x, x), ⟨rfl, rfl⟩, _, rfl, ((b, x), x), ⟨hf, rfl⟩, _, rfl,
        (b, ()), ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, rfl, ⟨a₁, x, x'⟩, ⟨h1, h2⟩, _, rfl, ⟨⟨b₁, y⟩, y'⟩, ⟨hf, h3⟩, _, rfl,
        ⟨b₂, u⟩, ⟨h4, h5⟩, h6⟩
      dsimp only at h1 h2 h3 h4 h5 h6
      subst_vars
      exact ⟨_, hf⟩

theorem relProdLeftTrace_eq_remark55 (X : RelObj) {A B : RelObj} (f : X ⊗ A ⟶ X ⊗ B) :
    relProdLeftTrace.trace X f =
      (λ_ A).inv ≫ cup X ▷ A ≫ (α_ X X A).hom ≫ X ◁ f ≫ (α_ X X B).inv ≫ cap X ▷ B ≫
        (λ_ B).hom :=
  hom_ext fun a b => by
    simp only [rel_relProdLeftTrace, rel_comp, rel_leftUnitor_inv, rel_whiskerRight, rel_cup,
      rel_assoc_hom, rel_whiskerLeft, rel_assoc_inv, rel_cap, rel_leftUnitor_hom]
    constructor
    · rintro ⟨x, hf⟩
      exact ⟨_, rfl, ((x, x), a), ⟨rfl, rfl⟩, _, rfl, (x, x, b), ⟨rfl, hf⟩, _, rfl,
        ((), b), ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, rfl, ⟨⟨x, x'⟩, a₁⟩, ⟨h1, h2⟩, _, rfl, ⟨y, y', b₁⟩, ⟨h3, hf⟩, _, rfl,
        ⟨u, b₂⟩, ⟨h4, h5⟩, h6⟩
      dsimp only at h1 h2 h3 h4 h5 h6
      subst_vars
      exact ⟨_, hf⟩

theorem rel_leftPivot_right {A B : RelObj} (f : 𝟙_ RelObj ⟶ A ⊗ B) (u : Unit) (b : B.carrier)
    (a : A.carrier) :
    (relProdRightTrace.trace B ((λ_ B).hom ≫ (ρ_ B).inv ≫ B ◁ f ≫ (α_ B A B).inv)).rel u (b, a) ↔
      f.rel () (a, b) := by
  simp only [rel_relProdRightTrace, rel_comp, rel_leftUnitor_hom, rel_rightUnitor_inv,
    rel_whiskerLeft, rel_assoc_inv]
  constructor
  · rintro ⟨b₀, m, h0, ⟨m₁, m₂⟩, h0', ⟨b₁, a₁, b₂⟩, ⟨h1, hf⟩, h⟩
    simp only [Prod.mk.injEq] at h0 h0' h1 h hf
    casesm* _ ∧ _
    subst_vars
    exact hf
  · intro hf
    exact ⟨b, _, rfl, _, rfl, (b, a, b), ⟨rfl, hf⟩, rfl⟩

theorem rel_leftPivot_left {A B : RelObj} (f : 𝟙_ RelObj ⟶ A ⊗ B) (u : Unit) (b : B.carrier)
    (a : A.carrier) :
    (relProdLeftTrace.trace A ((ρ_ A).hom ≫ (λ_ A).inv ≫ f ▷ A ≫ (α_ A B A).hom)).rel u (b, a) ↔
      f.rel () (a, b) := by
  simp only [rel_relProdLeftTrace, rel_comp, rel_rightUnitor_hom, rel_leftUnitor_inv,
    rel_whiskerRight, rel_assoc_hom]
  constructor
  · rintro ⟨a₀, m, h0, ⟨m₁, m₂⟩, h0', ⟨⟨a₁, b₁⟩, a₂⟩, ⟨hf, h1⟩, h⟩
    simp only [Prod.mk.injEq] at h0 h0' h1 h hf
    casesm* _ ∧ _
    subst_vars
    exact hf
  · intro hf
    exact ⟨a, _, rfl, _, rfl, ((a, b), a), ⟨hf, rfl⟩, rfl⟩

theorem rel_rightPivot_right {A B : RelObj} (f : A ⊗ B ⟶ 𝟙_ RelObj) (b : B.carrier)
    (a : A.carrier) (u : Unit) :
    (relProdRightTrace.trace B ((α_ B A B).hom ≫ B ◁ f ≫ (ρ_ B).hom ≫ (λ_ B).inv)).rel (b, a) u ↔
      f.rel (a, b) () := by
  simp only [rel_relProdRightTrace, rel_comp, rel_assoc_hom, rel_whiskerLeft,
    rel_rightUnitor_hom, rel_leftUnitor_inv]
  constructor
  · rintro ⟨b₀, ⟨m₁, m₂⟩, h0, ⟨n₁, n₂⟩, ⟨h1, hf⟩, k, h2, h⟩
    simp only [Prod.mk.injEq] at h0 h1 h2 h hf
    casesm* _ ∧ _
    subst_vars
    exact hf
  · intro hf
    exact ⟨b, _, rfl, (b, ()), ⟨rfl, hf⟩, _, rfl, rfl⟩

theorem rel_rightPivot_left {A B : RelObj} (f : A ⊗ B ⟶ 𝟙_ RelObj) (b : B.carrier)
    (a : A.carrier) (u : Unit) :
    (relProdLeftTrace.trace A ((α_ A B A).inv ≫ f ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv)).rel (b, a) u ↔
      f.rel (a, b) () := by
  simp only [rel_relProdLeftTrace, rel_comp, rel_assoc_inv, rel_whiskerRight,
    rel_leftUnitor_hom, rel_rightUnitor_inv]
  constructor
  · rintro ⟨a₀, ⟨m₁, m₂⟩, h0, ⟨n₁, n₂⟩, ⟨hf, h1⟩, k, h2, h⟩
    simp only [Prod.mk.injEq] at h0 h1 h2 h hf
    casesm* _ ∧ _
    subst_vars
    exact hf
  · intro hf
    exact ⟨a, _, rfl, ((), a), ⟨hf, rfl⟩, _, rfl, rfl⟩

def relProdPlanarTrace : PlanarTrace RelObj where
  right := relProdRightTrace
  left := relProdLeftTrace
  interchange f := hom_ext fun a b => by
    constructor
    · rintro ⟨x, y, hf⟩; exact ⟨y, x, _, rfl, _, hf, rfl⟩
    · rintro ⟨y, x, _, ⟨⟩, ⟨y₁, b₁, x₁⟩, hf, h⟩
      cases h
      exact ⟨_, _, hf⟩
  left_pivoting f := hom_ext fun u ⟨b, a⟩ =>
    (rel_leftPivot_right f u b a).trans (rel_leftPivot_left f u b a).symm
  right_pivoting f := hom_ext fun ⟨b, a⟩ u =>
    (rel_rightPivot_right f b a u).trans (rel_rightPivot_left f b a u).symm

theorem relProd_isSpacial : IsSpacial RelObj where
  slide _ h := hom_ext fun a a' => by
    constructor
    · rintro ⟨_, ⟨⟩, ⟨a₁, u⟩, ⟨h1, hh⟩, h2⟩; exact ⟨_, rfl, (u, a₁), ⟨hh, h1⟩, h2⟩
    · rintro ⟨_, ⟨⟩, ⟨u, a₁⟩, ⟨hh, h1⟩, h2⟩; exact ⟨_, rfl, (a₁, u), ⟨h1, hh⟩, h2⟩

theorem rel_spherical_left {A : RelObj} (f : A ⟶ A) (u v : Unit) :
    (relProdLeftTrace.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv)).rel u v ↔ ∃ a, f.rel a a := by
  constructor
  · rintro ⟨a, _, ⟨⟩, _, hf, h⟩
    cases h
    exact ⟨_, hf⟩
  · rintro ⟨a, hf⟩
    exact ⟨a, _, rfl, _, hf, rfl⟩

theorem rel_spherical_right {A : RelObj} (f : A ⟶ A) (u v : Unit) :
    (relProdRightTrace.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv)).rel u v ↔ ∃ a, f.rel a a := by
  constructor
  · rintro ⟨a, _, ⟨⟩, _, hf, h⟩
    cases h
    exact ⟨_, hf⟩
  · rintro ⟨a, hf⟩
    exact ⟨a, _, rfl, _, hf, rfl⟩

def relProdSpacialTrace : SpacialTrace RelObj where
  toPlanarTrace := relProdPlanarTrace
  spacial := relProd_isSpacial
  spherical f := hom_ext fun u v =>
    (rel_spherical_left f u v).trans (rel_spherical_right f u v).symm

theorem relProdRightTrace_trace_id_eq_id_iff (X : RelObj) :
    relProdRightTrace.trace X (𝟙 (𝟙_ RelObj ⊗ X)) = 𝟙 (𝟙_ RelObj) ↔ Nonempty X.carrier := by
  constructor
  · intro h
    have h' : (relProdRightTrace.trace X (𝟙 (𝟙_ RelObj ⊗ X))).rel () () := by
      rw [h]; exact rfl
    obtain ⟨x, _⟩ := h'
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact hom_ext fun _ _ => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩

theorem relProdRightTrace_trace_endo_iff {A : RelObj} (f : A ⟶ A) :
    (relProdRightTrace.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv)).rel () () ↔ ∃ a, f.rel a a :=
  rel_spherical_right f () ()

theorem relProdLeftTrace_trace_id_eq_id_iff (X : RelObj) :
    relProdLeftTrace.trace X (𝟙 (X ⊗ 𝟙_ RelObj)) = 𝟙 (𝟙_ RelObj) ↔ Nonempty X.carrier := by
  constructor
  · intro h
    have h' : (relProdLeftTrace.trace X (𝟙 (X ⊗ 𝟙_ RelObj))).rel () () := by
      rw [h]; exact rfl
    obtain ⟨x, _⟩ := h'
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact hom_ext fun _ _ => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩

def relSwap (A B : RelObj) : A ⊗ B ⟶ B ⊗ A := ⟨fun p q => (p.2, p.1) = q⟩

theorem rel_comp_relSwap {A B : RelObj} (f : 𝟙_ RelObj ⟶ A ⊗ B) (u : Unit) (b : B.carrier)
    (a : A.carrier) : (f ≫ relSwap A B).rel u (b, a) ↔ f.rel () (a, b) :=
  ⟨fun ⟨_, hf, h⟩ => by cases h; exact hf, fun hf => ⟨(a, b), hf, rfl⟩⟩

theorem rel_relSwap_comp {A B : RelObj} (f : A ⊗ B ⟶ 𝟙_ RelObj) (b : B.carrier)
    (a : A.carrier) (u : Unit) : (relSwap B A ≫ f).rel (b, a) u ↔ f.rel (a, b) () :=
  ⟨fun ⟨_, h, hf⟩ => by cases h; exact hf, fun hf => ⟨(a, b), rfl, hf⟩⟩

theorem relProdPlanarTrace_pivot_transpose {A B : RelObj} :
    (∀ f : 𝟙_ RelObj ⟶ A ⊗ B,
      relProdPlanarTrace.right.trace B ((λ_ B).hom ≫ (ρ_ B).inv ≫ B ◁ f ≫ (α_ B A B).inv) =
          f ≫ relSwap A B ∧
        relProdPlanarTrace.left.trace A ((ρ_ A).hom ≫ (λ_ A).inv ≫ f ▷ A ≫ (α_ A B A).hom) =
          f ≫ relSwap A B) ∧
    (∀ f : A ⊗ B ⟶ 𝟙_ RelObj,
      relProdPlanarTrace.right.trace B ((α_ B A B).hom ≫ B ◁ f ≫ (ρ_ B).hom ≫ (λ_ B).inv) =
          relSwap B A ≫ f ∧
        relProdPlanarTrace.left.trace A ((α_ A B A).inv ≫ f ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv) =
          relSwap B A ≫ f) :=
  ⟨fun f => ⟨hom_ext fun u ⟨b, a⟩ =>
      (rel_leftPivot_right f u b a).trans (rel_comp_relSwap f u b a).symm,
    hom_ext fun u ⟨b, a⟩ => (rel_leftPivot_left f u b a).trans (rel_comp_relSwap f u b a).symm⟩,
   fun f => ⟨hom_ext fun ⟨b, a⟩ u =>
      (rel_rightPivot_right f b a u).trans (rel_relSwap_comp f b a u).symm,
    hom_ext fun ⟨b, a⟩ u =>
      (rel_rightPivot_left f b a u).trans (rel_relSwap_comp f b a u).symm⟩⟩

def fixScalar {A : RelObj} (f : A ⟶ A) : 𝟙_ RelObj ⟶ 𝟙_ RelObj := ⟨fun _ _ => ∃ a, f.rel a a⟩

theorem relProdSpacialTrace_fixedPoint {A : RelObj} (f : A ⟶ A) :
    relProdSpacialTrace.left.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv) = fixScalar f ∧
      relProdSpacialTrace.right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv) = fixScalar f :=
  ⟨hom_ext fun u v => rel_spherical_left f u v, hom_ext fun u v => rel_spherical_right f u v⟩

def boolObj : RelObj := ⟨Bool⟩

def negRel : boolObj ⟶ boolObj := ⟨fun x y => x ≠ y⟩

theorem negRel_comp_negRel : negRel ≫ negRel = 𝟙 boolObj := hom_ext fun x z => by
  show (∃ y, x ≠ y ∧ y ≠ z) ↔ x = z
  constructor
  · rintro ⟨y, h1, h2⟩
    cases x <;> cases y <;> cases z <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · rintro rfl
    exact ⟨!x, by cases x <;> exact fun h => Bool.noConfusion h,
      by cases x <;> exact fun h => Bool.noConfusion h⟩

theorem isIso_negRel : IsIso negRel := ⟨⟨negRel, negRel_comp_negRel, negRel_comp_negRel⟩⟩

theorem relProdRightTrace_sep_empty :
    ((λ_ boolObj).hom ≫ negRel ≫ (λ_ boolObj).inv).rel ((), false) ((), true) ∧
      ¬ (relProdRightTrace.trace boolObj
        ((λ_ boolObj).hom ≫ negRel ≫ (λ_ boolObj).inv)).rel () () := by
  refine ⟨⟨false, rfl, true, Bool.false_ne_true, rfl⟩, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (relProdRightTrace_trace_endo_iff negRel).1 h
  exact ha rfl

def emptyScalar : 𝟙_ RelObj ⟶ 𝟙_ RelObj := ⟨fun _ _ => False⟩

theorem not_isIso_emptyScalar : ¬ IsIso emptyScalar := by
  intro h
  have h' : (inv emptyScalar ≫ emptyScalar).rel () () := by
    rw [IsIso.inv_hom_id]; exact rfl
  obtain ⟨_, _, h''⟩ := h'
  exact h''

theorem relProdSpacialTrace_sep_iso_trace_empty :
    IsIso negRel ∧
      relProdSpacialTrace.left.trace boolObj ((ρ_ boolObj).hom ≫ negRel ≫ (ρ_ boolObj).inv) =
        emptyScalar ∧
      relProdSpacialTrace.right.trace boolObj ((λ_ boolObj).hom ≫ negRel ≫ (λ_ boolObj).inv) =
        emptyScalar ∧
      ¬ IsIso emptyScalar := by
  have h0 : fixScalar negRel = emptyScalar :=
    hom_ext fun _ _ => ⟨fun ⟨_, ha⟩ => ha rfl, False.elim⟩
  obtain ⟨hl, hr⟩ := relProdSpacialTrace_fixedPoint negRel
  exact ⟨isIso_negRel, hl.trans h0, hr.trans h0, not_isIso_emptyScalar⟩

theorem subsingleton_nonempty_of_iso_unit {Z : RelObj} (e : Z ≅ 𝟙_ RelObj) :
    Subsingleton Z.carrier ∧ Nonempty Z.carrier := by
  have h1 : ∀ p, e.hom.rel p () ∧ e.inv.rel () p := fun p => by
    have h : (e.hom ≫ e.inv).rel p p := by rw [e.hom_inv_id]; exact rfl
    obtain ⟨⟨⟩, h, h'⟩ := h
    exact ⟨h, h'⟩
  refine ⟨⟨fun p q => ?_⟩, ?_⟩
  · have h : (e.hom ≫ e.inv).rel p q := ⟨(), (h1 p).1, (h1 q).2⟩
    rw [e.hom_inv_id] at h
    exact h
  · have h : (e.inv ≫ e.hom).rel () () := by rw [e.inv_hom_id]; exact rfl
    obtain ⟨p, _⟩ := h
    exact ⟨p⟩

theorem boolObj_not_invertible (Y : RelObj) :
    IsEmpty (boolObj ⊗ Y ≅ 𝟙_ RelObj) ∧ IsEmpty (Y ⊗ boolObj ≅ 𝟙_ RelObj) := by
  refine ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · obtain ⟨hs, ⟨⟨_, y⟩⟩⟩ := subsingleton_nonempty_of_iso_unit e
    exact Bool.false_ne_true (congrArg Prod.fst (hs.elim (false, y) (true, y)))
  · obtain ⟨hs, ⟨⟨y, _⟩⟩⟩ := subsingleton_nonempty_of_iso_unit e
    exact Bool.false_ne_true (congrArg Prod.snd (hs.elim (y, false) (y, true)))

theorem relProdPlanarTrace_sep_dim_one_not_invertible :
    relProdPlanarTrace.right.trace boolObj (𝟙 (𝟙_ RelObj ⊗ boolObj)) = 𝟙 (𝟙_ RelObj) ∧
      relProdPlanarTrace.left.trace boolObj (𝟙 (boolObj ⊗ 𝟙_ RelObj)) = 𝟙 (𝟙_ RelObj) ∧
      ∀ Y : RelObj, IsEmpty (boolObj ⊗ Y ≅ 𝟙_ RelObj) ∧ IsEmpty (Y ⊗ boolObj ≅ 𝟙_ RelObj) :=
  ⟨(relProdRightTrace_trace_id_eq_id_iff boolObj).2 ⟨false⟩,
    (relProdLeftTrace_trace_id_eq_id_iff boolObj).2 ⟨false⟩, boolObj_not_invertible⟩

def keepFirst : boolObj ⊗ boolObj ⟶ boolObj ⊗ boolObj := ⟨fun p q => p.1 = q.1 ∧ q.2 = true⟩

theorem relProdLeftTrace_sep_ne_right :
    relProdLeftTrace.trace boolObj keepFirst ≠ relProdRightTrace.trace boolObj keepFirst := by
  intro h
  have h' : (relProdLeftTrace.trace boolObj keepFirst).rel false false := by
    rw [h]; exact ⟨true, rfl, rfl⟩
  obtain ⟨_, _, hb⟩ := h'
  exact Bool.false_ne_true hb

end TracedRelProd

open TensorProduct

namespace TracedFdVect

variable {A B X Y A' B' : Type} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
  [AddCommGroup B] [Module ℚ B]
  [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [FiniteDimensional ℚ Y]
  [AddCommGroup A'] [Module ℚ A'] [FiniteDimensional ℚ A']
  [AddCommGroup B'] [Module ℚ B']

theorem hom_induction {M N P Q : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N] [AddCommGroup P] [Module ℚ P]
    [AddCommGroup Q] [Module ℚ Q] {motive : (M ⊗[ℚ] N →ₗ[ℚ] P ⊗[ℚ] Q) → Prop}
    (f : M ⊗[ℚ] N →ₗ[ℚ] P ⊗[ℚ] Q) (hmap : ∀ g h, motive (TensorProduct.map g h))
    (hadd : ∀ f f', motive f → motive f' → motive (f + f')) : motive f := by
  rw [← (homTensorHomEquiv ℚ M N P Q).apply_symm_apply f]
  induction (homTensorHomEquiv ℚ M N P Q).symm f using TensorProduct.induction_on with
  | zero => simpa only [homTensorHomEquiv_apply, map_zero, map_zero_right] using hmap 0 0
  | tmul g h => simpa only [homTensorHomEquiv_apply, homTensorHomMap_apply] using hmap g h
  | add s t hs ht => simpa only [map_add, homTensorHomEquiv_apply] using hadd _ _ hs ht

noncomputable def ptrR (X : Type) [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X] :
    (A ⊗[ℚ] X →ₗ[ℚ] B ⊗[ℚ] X) →ₗ[ℚ] (A →ₗ[ℚ] B) :=
  (TensorProduct.rid ℚ (A →ₗ[ℚ] B)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (LinearMap.trace ℚ X) ∘ₗ
      (homTensorHomEquiv ℚ A X B X).symm.toLinearMap

noncomputable def ptrL (X : Type) [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X] :
    (X ⊗[ℚ] A →ₗ[ℚ] X ⊗[ℚ] B) →ₗ[ℚ] (A →ₗ[ℚ] B) :=
  (TensorProduct.lid ℚ (A →ₗ[ℚ] B)).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.trace ℚ X) LinearMap.id ∘ₗ
      (homTensorHomEquiv ℚ X A X B).symm.toLinearMap

theorem ptrR_map (g : A →ₗ[ℚ] B) (h : X →ₗ[ℚ] X) :
    ptrR X (TensorProduct.map g h) = LinearMap.trace ℚ X h • g := by
  have e : TensorProduct.map g h = homTensorHomEquiv ℚ A X B X (g ⊗ₜ h) := by
    simp only [homTensorHomEquiv_apply, homTensorHomMap_apply]
  rw [e]
  simp only [ptrR, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    map_tmul, LinearMap.id_apply, rid_tmul]

theorem ptrL_map (h : X →ₗ[ℚ] X) (g : A →ₗ[ℚ] B) :
    ptrL X (TensorProduct.map h g) = LinearMap.trace ℚ X h • g := by
  have e : TensorProduct.map h g = homTensorHomEquiv ℚ X A X B (h ⊗ₜ g) := by
    simp only [homTensorHomEquiv_apply, homTensorHomMap_apply]
  rw [e]
  simp only [ptrL, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    map_tmul, LinearMap.id_apply, lid_tmul]

theorem trace_self (q : ℚ →ₗ[ℚ] ℚ) : LinearMap.trace ℚ ℚ q = q 1 := by
  have e : q = q 1 • LinearMap.id := by ext; simp only [LinearMap.smul_apply, LinearMap.id_coe,
      id_eq, smul_eq_mul, mul_one]
  rw [e]; simp only [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul,
      mul_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq]

theorem ptrR_tightening (h : A' →ₗ[ℚ] A) (f : A ⊗[ℚ] X →ₗ[ℚ] B ⊗[ℚ] X) (g : B →ₗ[ℚ] B') :
    ptrR X (g.rTensor X ∘ₗ f ∘ₗ h.rTensor X) = g ∘ₗ ptrR X f ∘ₗ h := by
  induction f using hom_induction with
  | hmap p q =>
    have e : g.rTensor X ∘ₗ TensorProduct.map p q ∘ₗ h.rTensor X =
        TensorProduct.map (g ∘ₗ p ∘ₗ h) q := by
      apply TensorProduct.ext'; intro a x; simp only [LinearMap.map_comp_rTensor,
          LinearMap.rTensor_comp_map, map_tmul, LinearMap.coe_comp, Function.comp_apply]
    rw [e, ptrR_map, ptrR_map]; ext; simp only [LinearMap.smul_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_smul, Pi.smul_apply, map_smul]
  | hadd f f' h1 h2 => simp only [LinearMap.add_comp, LinearMap.comp_add, map_add, h1, h2]

theorem ptrR_sliding (f : A ⊗[ℚ] X →ₗ[ℚ] B ⊗[ℚ] Y) (g : Y →ₗ[ℚ] X) :
    ptrR Y (f ∘ₗ g.lTensor A) = ptrR X (g.lTensor B ∘ₗ f) := by
  induction f using hom_induction with
  | hmap p q =>
    have e1 : TensorProduct.map p q ∘ₗ g.lTensor A = TensorProduct.map p (q ∘ₗ g) := by
      apply TensorProduct.ext'; intro a x; simp only [LinearMap.map_comp_lTensor, map_tmul,
          LinearMap.coe_comp, Function.comp_apply]
    have e2 : g.lTensor B ∘ₗ TensorProduct.map p q = TensorProduct.map p (g ∘ₗ q) := by
      apply TensorProduct.ext'; intro a x; simp only [LinearMap.lTensor_comp_map, map_tmul,
          LinearMap.coe_comp, Function.comp_apply]
    rw [e1, e2, ptrR_map, ptrR_map, LinearMap.trace_comp_comm']
  | hadd f f' h1 h2 => simp only [LinearMap.add_comp, map_add, h1, h2, LinearMap.comp_add]

theorem ptrR_unit (f : A ⊗[ℚ] ℚ →ₗ[ℚ] B ⊗[ℚ] ℚ) :
    ptrR ℚ f = (TensorProduct.rid ℚ B).toLinearMap ∘ₗ f ∘ₗ (TensorProduct.rid ℚ A).symm := by
  induction f using hom_induction with
  | hmap p q => ext a; simp only [ptrR_map, trace_self, LinearMap.smul_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, rid_symm_apply, map_tmul, rid_tmul]
  | hadd f f' h1 h2 => simp only [map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]

theorem ptrR_tensor (f : A ⊗[ℚ] (X ⊗[ℚ] Y) →ₗ[ℚ] B ⊗[ℚ] (X ⊗[ℚ] Y)) :
    ptrR (X ⊗[ℚ] Y) f = ptrR X (ptrR Y ((TensorProduct.assoc ℚ B X Y).symm.toLinearMap ∘ₗ
      f ∘ₗ (TensorProduct.assoc ℚ A X Y).toLinearMap)) := by
  induction f using hom_induction with
  | hmap p s =>
    induction s using hom_induction with
    | hmap q r =>
      have e : (TensorProduct.assoc ℚ B X Y).symm.toLinearMap ∘ₗ
          TensorProduct.map p (TensorProduct.map q r) ∘ₗ
            (TensorProduct.assoc ℚ A X Y).toLinearMap =
          TensorProduct.map (TensorProduct.map p q) r := by
        apply TensorProduct.ext_threefold; intro a x y; simp only [LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, assoc_tmul, map_tmul, assoc_symm_tmul]
      rw [e, ptrR_map, ptrR_map, map_smul, ptrR_map, LinearMap.trace_tensorProduct', smul_smul,
        mul_comm]
    | hadd s s' h1 h2 =>
      simp only [map_add_right, map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]
  | hadd f f' h1 h2 => simp only [map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]

theorem ptrR_strength (g : A' →ₗ[ℚ] B') (f : A ⊗[ℚ] X →ₗ[ℚ] B ⊗[ℚ] X) :
    ptrR X ((TensorProduct.assoc ℚ B' B X).symm.toLinearMap ∘ₗ TensorProduct.map g f ∘ₗ
      (TensorProduct.assoc ℚ A' A X).toLinearMap) = TensorProduct.map g (ptrR X f) := by
  induction f using hom_induction with
  | hmap p q =>
    have e : (TensorProduct.assoc ℚ B' B X).symm.toLinearMap ∘ₗ
        TensorProduct.map g (TensorProduct.map p q) ∘ₗ
          (TensorProduct.assoc ℚ A' A X).toLinearMap =
        TensorProduct.map (TensorProduct.map g p) q := by
      apply TensorProduct.ext_threefold; intro a x y; simp only [LinearMap.coe_comp,
          LinearEquiv.coe_coe, Function.comp_apply, assoc_tmul, map_tmul, assoc_symm_tmul]
    rw [e, ptrR_map, ptrR_map, TensorProduct.map_smul_right]
  | hadd f f' h1 h2 =>
    simp only [map_add_right, LinearMap.add_comp, LinearMap.comp_add, map_add, h1, h2]

theorem ptrL_tightening (h : A' →ₗ[ℚ] A) (f : X ⊗[ℚ] A →ₗ[ℚ] X ⊗[ℚ] B) (g : B →ₗ[ℚ] B') :
    ptrL X (g.lTensor X ∘ₗ f ∘ₗ h.lTensor X) = g ∘ₗ ptrL X f ∘ₗ h := by
  induction f using hom_induction with
  | hmap q p =>
    have e : g.lTensor X ∘ₗ TensorProduct.map q p ∘ₗ h.lTensor X =
        TensorProduct.map q (g ∘ₗ p ∘ₗ h) := by
      apply TensorProduct.ext'; intro a x; simp only [LinearMap.map_comp_lTensor,
          LinearMap.lTensor_comp_map, map_tmul, LinearMap.coe_comp, Function.comp_apply]
    rw [e, ptrL_map, ptrL_map]; ext; simp only [LinearMap.smul_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_smul, Pi.smul_apply, map_smul]
  | hadd f f' h1 h2 => simp only [LinearMap.add_comp, LinearMap.comp_add, map_add, h1, h2]

theorem ptrL_sliding (f : X ⊗[ℚ] A →ₗ[ℚ] Y ⊗[ℚ] B) (g : Y →ₗ[ℚ] X) :
    ptrL Y (f ∘ₗ g.rTensor A) = ptrL X (g.rTensor B ∘ₗ f) := by
  induction f using hom_induction with
  | hmap q p =>
    have e1 : TensorProduct.map q p ∘ₗ g.rTensor A = TensorProduct.map (q ∘ₗ g) p := by
      apply TensorProduct.ext'; intro a x; simp only [LinearMap.map_comp_rTensor, map_tmul,
          LinearMap.coe_comp, Function.comp_apply]
    have e2 : g.rTensor B ∘ₗ TensorProduct.map q p = TensorProduct.map (g ∘ₗ q) p := by
      apply TensorProduct.ext'; intro a x; simp only [LinearMap.rTensor_comp_map, map_tmul,
          LinearMap.coe_comp, Function.comp_apply]
    rw [e1, e2, ptrL_map, ptrL_map, LinearMap.trace_comp_comm']
  | hadd f f' h1 h2 => simp only [LinearMap.add_comp, map_add, h1, h2, LinearMap.comp_add]

theorem ptrL_unit (f : ℚ ⊗[ℚ] A →ₗ[ℚ] ℚ ⊗[ℚ] B) :
    ptrL ℚ f = (TensorProduct.lid ℚ B).toLinearMap ∘ₗ f ∘ₗ (TensorProduct.lid ℚ A).symm := by
  induction f using hom_induction with
  | hmap q p => ext a; simp only [ptrL_map, trace_self, LinearMap.smul_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, lid_symm_apply, map_tmul, lid_tmul]
  | hadd f f' h1 h2 => simp only [map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]

theorem ptrL_tensor (f : (X ⊗[ℚ] Y) ⊗[ℚ] A →ₗ[ℚ] (X ⊗[ℚ] Y) ⊗[ℚ] B) :
    ptrL (X ⊗[ℚ] Y) f = ptrL Y (ptrL X ((TensorProduct.assoc ℚ X Y B).toLinearMap ∘ₗ
      f ∘ₗ (TensorProduct.assoc ℚ X Y A).symm.toLinearMap)) := by
  induction f using hom_induction with
  | hmap s p =>
    induction s using hom_induction with
    | hmap q r =>
      have e : (TensorProduct.assoc ℚ X Y B).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map q r) p ∘ₗ
            (TensorProduct.assoc ℚ X Y A).symm.toLinearMap =
          TensorProduct.map q (TensorProduct.map r p) := by
        apply TensorProduct.ext_threefold'; intro a x y; simp only [LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, assoc_symm_tmul, map_tmul, assoc_tmul]
      rw [e, ptrL_map, ptrL_map, map_smul, ptrL_map, LinearMap.trace_tensorProduct', smul_smul]
    | hadd s s' h1 h2 =>
      simp only [map_add_left, map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]
  | hadd f f' h1 h2 => simp only [map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]

theorem ptrL_strength (f : X ⊗[ℚ] A →ₗ[ℚ] X ⊗[ℚ] B) (g : A' →ₗ[ℚ] B') :
    ptrL X ((TensorProduct.assoc ℚ X B B').toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ
      (TensorProduct.assoc ℚ X A A').symm.toLinearMap) = TensorProduct.map (ptrL X f) g := by
  induction f using hom_induction with
  | hmap q p =>
    have e : (TensorProduct.assoc ℚ X B B').toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map q p) g ∘ₗ
          (TensorProduct.assoc ℚ X A A').symm.toLinearMap =
        TensorProduct.map q (TensorProduct.map p g) := by
      apply TensorProduct.ext_threefold'; intro a x y; simp only [LinearMap.coe_comp,
          LinearEquiv.coe_coe, Function.comp_apply, assoc_symm_tmul, map_tmul, assoc_tmul]
    rw [e, ptrL_map, ptrL_map, TensorProduct.map_smul_left]
  | hadd f f' h1 h2 =>
    simp only [map_add_left, LinearMap.add_comp, LinearMap.comp_add, map_add, h1, h2]

theorem ptr_interchange (f : Y ⊗[ℚ] (A ⊗[ℚ] X) →ₗ[ℚ] Y ⊗[ℚ] (B ⊗[ℚ] X)) :
    ptrR X (ptrL Y f) = ptrL Y (ptrR X ((TensorProduct.assoc ℚ Y B X).symm.toLinearMap ∘ₗ
      f ∘ₗ (TensorProduct.assoc ℚ Y A X).toLinearMap)) := by
  induction f using hom_induction with
  | hmap q s =>
    induction s using hom_induction with
    | hmap p r =>
      have e : (TensorProduct.assoc ℚ Y B X).symm.toLinearMap ∘ₗ
          TensorProduct.map q (TensorProduct.map p r) ∘ₗ
            (TensorProduct.assoc ℚ Y A X).toLinearMap =
          TensorProduct.map (TensorProduct.map q p) r := by
        apply TensorProduct.ext_threefold; intro a x y; simp only [LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, assoc_tmul, map_tmul, assoc_symm_tmul]
      rw [e, ptrL_map, map_smul, ptrR_map, ptrR_map, map_smul, ptrL_map, smul_comm]
    | hadd s s' h1 h2 =>
      simp only [map_add_right, map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]
  | hadd f f' h1 h2 => simp only [map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]

theorem ptrR_apply_basis {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ X)
    (u : A ⊗[ℚ] X →ₗ[ℚ] B ⊗[ℚ] X) (a : A) :
    ptrR X u a = ∑ i, TensorProduct.rid ℚ B ((b.coord i).lTensor B (u (a ⊗ₜ b i))) := by
  induction u using hom_induction with
  | hmap p q =>
    simp only [ptrR_map, LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace, Matrix.diag_apply,
        LinearMap.toMatrix_apply, Finset.sum_smul, LinearMap.coe_sum, LinearMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, map_tmul, LinearMap.lTensor_tmul, Module.Basis.coord_apply,
        rid_tmul]
  | hadd f f' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, Finset.sum_add_distrib]

theorem ptrL_apply_basis {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ X)
    (u : X ⊗[ℚ] A →ₗ[ℚ] X ⊗[ℚ] B) (a : A) :
    ptrL X u a = ∑ i, TensorProduct.lid ℚ B ((b.coord i).rTensor B (u (b i ⊗ₜ a))) := by
  induction u using hom_induction with
  | hmap q p =>
    simp only [ptrL_map, LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace, Matrix.diag_apply,
        LinearMap.toMatrix_apply, Finset.sum_smul, LinearMap.coe_sum, LinearMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, map_tmul, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
        lid_tmul]
  | hadd f f' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, Finset.sum_add_distrib]

theorem ptrR_endo (f : A →ₗ[ℚ] A) :
    ptrR A ((TensorProduct.lid ℚ A).symm.toLinearMap ∘ₗ f ∘ₗ (TensorProduct.lid ℚ A).toLinearMap) =
      LinearMap.trace ℚ A f • LinearMap.id := by
  have e : (TensorProduct.lid ℚ A).symm.toLinearMap ∘ₗ f ∘ₗ (TensorProduct.lid ℚ A).toLinearMap =
      TensorProduct.map LinearMap.id f := by
    apply TensorProduct.ext'; intro c a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
      TensorProduct.lid_symm_apply, map_tmul, LinearMap.id_apply, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  rw [e, ptrR_map]

theorem ptrL_endo (f : A →ₗ[ℚ] A) :
    ptrL A ((TensorProduct.rid ℚ A).symm.toLinearMap ∘ₗ f ∘ₗ (TensorProduct.rid ℚ A).toLinearMap) =
      LinearMap.trace ℚ A f • LinearMap.id := by
  have e : (TensorProduct.rid ℚ A).symm.toLinearMap ∘ₗ f ∘ₗ (TensorProduct.rid ℚ A).toLinearMap =
      TensorProduct.map f LinearMap.id := by
    apply TensorProduct.ext'; intro a c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul,
      TensorProduct.rid_symm_apply, map_tmul, LinearMap.id_apply, ← TensorProduct.tmul_smul,
      smul_eq_mul, mul_one]
  rw [e, ptrL_map]

omit [FiniteDimensional ℚ A] in
theorem slide_scalar (h : ℚ →ₗ[ℚ] ℚ) :
    (TensorProduct.rid ℚ A).toLinearMap ∘ₗ h.lTensor A ∘ₗ (TensorProduct.rid ℚ A).symm.toLinearMap =
      (TensorProduct.lid ℚ A).toLinearMap ∘ₗ h.rTensor A ∘ₗ
        (TensorProduct.lid ℚ A).symm.toLinearMap := by
  ext a; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, rid_symm_apply,
      LinearMap.lTensor_tmul, rid_tmul, lid_symm_apply, LinearMap.rTensor_tmul, lid_tmul]

theorem ptr_left_pivoting [FiniteDimensional ℚ B] (f : ℚ →ₗ[ℚ] A ⊗[ℚ] B) :
    ptrR B ((TensorProduct.assoc ℚ B A B).symm.toLinearMap ∘ₗ f.lTensor B ∘ₗ
        (TensorProduct.rid ℚ B).symm.toLinearMap ∘ₗ (TensorProduct.lid ℚ B).toLinearMap) =
      ptrL A ((TensorProduct.assoc ℚ A B A).toLinearMap ∘ₗ f.rTensor A ∘ₗ
        (TensorProduct.lid ℚ A).symm.toLinearMap ∘ₗ (TensorProduct.rid ℚ A).toLinearMap) := by
  ext
  rw [ptrR_apply_basis (Module.finBasis ℚ B), ptrL_apply_basis (Module.finBasis ℚ A)]
  simp only [LinearEquiv.comp_coe, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.trans_apply, lid_tmul, one_smul, rid_symm_apply, LinearMap.lTensor_tmul, rid_tmul,
      lid_symm_apply, LinearMap.rTensor_tmul]
  generalize f 1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero, Finset.sum_const_zero, zero_tmul]
  | tmul a b =>
    simp only [assoc_symm_tmul, LinearMap.lTensor_tmul, Module.Basis.coord_apply, rid_tmul,
        assoc_tmul, LinearMap.rTensor_tmul, lid_tmul]
    calc ∑ x, (Module.finBasis ℚ B).repr b x • (Module.finBasis ℚ B) x ⊗ₜ[ℚ] a
        = (∑ x, (Module.finBasis ℚ B).repr b x • (Module.finBasis ℚ B) x) ⊗ₜ[ℚ] a := by
          rw [TensorProduct.sum_tmul]; simp only [TensorProduct.smul_tmul']
      _ = b ⊗ₜ[ℚ] (∑ x, (Module.finBasis ℚ A).repr a x • (Module.finBasis ℚ A) x) := by
          rw [Module.Basis.sum_repr, Module.Basis.sum_repr]
      _ = _ := by rw [TensorProduct.tmul_sum]; simp only [TensorProduct.tmul_smul]
  | add s t h1 h2 => simp only [tmul_add, map_add, Finset.sum_add_distrib, h1, h2, add_tmul]

theorem ptr_right_pivoting [FiniteDimensional ℚ B] (f : A ⊗[ℚ] B →ₗ[ℚ] ℚ) :
    ptrR B ((TensorProduct.lid ℚ B).symm.toLinearMap ∘ₗ (TensorProduct.rid ℚ B).toLinearMap ∘ₗ
        f.lTensor B ∘ₗ (TensorProduct.assoc ℚ B A B).toLinearMap) =
      ptrL A ((TensorProduct.rid ℚ A).symm.toLinearMap ∘ₗ (TensorProduct.lid ℚ A).toLinearMap ∘ₗ
        f.rTensor A ∘ₗ (TensorProduct.assoc ℚ A B A).symm.toLinearMap) := by
  apply TensorProduct.ext'
  intro y a
  rw [ptrR_apply_basis (Module.finBasis ℚ B), ptrL_apply_basis (Module.finBasis ℚ A)]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, assoc_tmul,
      LinearMap.lTensor_tmul, rid_tmul, map_smul, lid_symm_apply, Module.Basis.coord_apply,
      smul_eq_mul, mul_one, assoc_symm_tmul, LinearMap.rTensor_tmul, lid_tmul, rid_symm_apply]
  calc ∑ x, f (a ⊗ₜ[ℚ] (Module.finBasis ℚ B) x) * (Module.finBasis ℚ B).repr y x
      = f (a ⊗ₜ[ℚ] ∑ x, (Module.finBasis ℚ B).repr y x • (Module.finBasis ℚ B) x) := by
        rw [TensorProduct.tmul_sum, map_sum]
        simp only [TensorProduct.tmul_smul, map_smul, smul_eq_mul, mul_comm]
    _ = f ((∑ x, (Module.finBasis ℚ A).repr a x • (Module.finBasis ℚ A) x) ⊗ₜ[ℚ] y) := by
        rw [Module.Basis.sum_repr, Module.Basis.sum_repr]
    _ = _ := by
        rw [TensorProduct.sum_tmul, map_sum]
        simp only [← TensorProduct.smul_tmul', map_smul, smul_eq_mul, mul_comm]

omit [FiniteDimensional ℚ A] in
theorem ptrR_left_pivot [FiniteDimensional ℚ B] (f : ℚ →ₗ[ℚ] A ⊗[ℚ] B) :
    ptrR B ((TensorProduct.assoc ℚ B A B).symm.toLinearMap ∘ₗ f.lTensor B ∘ₗ
        (TensorProduct.rid ℚ B).symm.toLinearMap ∘ₗ (TensorProduct.lid ℚ B).toLinearMap) =
      (TensorProduct.comm ℚ A B).toLinearMap ∘ₗ f := by
  ext
  rw [ptrR_apply_basis (Module.finBasis ℚ B)]
  simp only [LinearEquiv.comp_coe, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.trans_apply, lid_tmul, one_smul, rid_symm_apply, LinearMap.lTensor_tmul]
  generalize f 1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero, Finset.sum_const_zero]
  | tmul a b =>
    simp only [assoc_symm_tmul, LinearMap.lTensor_tmul, Module.Basis.coord_apply, rid_tmul,
        comm_tmul]
    calc ∑ x, (Module.finBasis ℚ B).repr b x • (Module.finBasis ℚ B) x ⊗ₜ[ℚ] a
        = (∑ x, (Module.finBasis ℚ B).repr b x • (Module.finBasis ℚ B) x) ⊗ₜ[ℚ] a := by
          rw [TensorProduct.sum_tmul]; simp only [TensorProduct.smul_tmul']
      _ = b ⊗ₜ[ℚ] a := by rw [Module.Basis.sum_repr]
  | add s t h1 h2 => simp only [tmul_add, map_add, Finset.sum_add_distrib, h1, h2]

theorem ptrR_comm : ptrR X (TensorProduct.comm ℚ X X).toLinearMap = LinearMap.id := by
  ext a
  rw [ptrR_apply_basis (Module.finBasis ℚ X)]
  simp only [LinearEquiv.coe_coe, comm_tmul, LinearMap.lTensor_tmul, Module.Basis.coord_apply,
      rid_tmul, LinearMap.id_coe, id_eq]
  exact (Module.finBasis ℚ X).sum_repr a

theorem ptrL_eq_ptrR_comm (f : X ⊗[ℚ] A →ₗ[ℚ] X ⊗[ℚ] B) :
    ptrL X f = ptrR X ((TensorProduct.comm ℚ X B).toLinearMap ∘ₗ f ∘ₗ
      (TensorProduct.comm ℚ A X).toLinearMap) := by
  induction f using hom_induction with
  | hmap q p =>
    have e : (TensorProduct.comm ℚ X B).toLinearMap ∘ₗ TensorProduct.map q p ∘ₗ
        (TensorProduct.comm ℚ A X).toLinearMap = TensorProduct.map p q := by
      apply TensorProduct.ext'; intro a x; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, comm_tmul, map_tmul]
    rw [e, ptrL_map, ptrR_map]
  | hadd f f' h1 h2 => simp only [map_add, h1, h2, LinearMap.add_comp, LinearMap.comp_add]

section FG

open CategoryTheory MonoidalCategory

variable {M N M' N' P : FGModuleCat.{0} ℚ}

theorem hh_whiskerRight (h : M ⟶ N) (P : FGModuleCat.{0} ℚ) :
    (h ▷ P).hom.hom = h.hom.hom.rTensor P := rfl

theorem hh_whiskerLeft (P : FGModuleCat.{0} ℚ) (h : M ⟶ N) :
    (P ◁ h).hom.hom = h.hom.hom.lTensor P := rfl

theorem hh_tensorHom (f : M ⟶ N) (g : M' ⟶ N') :
    (f ⊗ₘ g).hom.hom = TensorProduct.map f.hom.hom g.hom.hom := rfl

noncomputable def fgRightTrace : RightTrace (FGModuleCat.{0} ℚ) where
  trace X A B f := ObjectProperty.homMk (ModuleCat.ofHom (ptrR (A := A) (B := B) X f.hom.hom))
  tightening X A' A B B' h f g := by
    apply FGModuleCat.hom_ext
    exact ptrR_tightening h.hom.hom f.hom.hom g.hom.hom
  sliding f g := by
    apply FGModuleCat.hom_ext
    exact ptrR_sliding f.hom.hom g.hom.hom
  vanishing_unit f := by
    apply FGModuleCat.hom_ext
    exact ptrR_unit f.hom.hom
  vanishing_tensor X Y A B f := by
    apply FGModuleCat.hom_ext
    exact ptrR_tensor f.hom.hom
  strength X A B A' B' g f := by
    apply FGModuleCat.hom_ext
    exact ptrR_strength g.hom.hom f.hom.hom

noncomputable def fgLeftTrace : LeftTrace (FGModuleCat.{0} ℚ) where
  trace X A B f := ObjectProperty.homMk (ModuleCat.ofHom (ptrL (A := A) (B := B) X f.hom.hom))
  tightening X A' A B B' h f g := by
    apply FGModuleCat.hom_ext
    exact ptrL_tightening h.hom.hom f.hom.hom g.hom.hom
  sliding f g := by
    apply FGModuleCat.hom_ext
    exact ptrL_sliding f.hom.hom g.hom.hom
  vanishing_unit f := by
    apply FGModuleCat.hom_ext
    exact ptrL_unit f.hom.hom
  vanishing_tensor X Y A B f := by
    apply FGModuleCat.hom_ext
    exact ptrL_tensor f.hom.hom
  strength X A B A' B' f g := by
    apply FGModuleCat.hom_ext
    exact ptrL_strength f.hom.hom g.hom.hom

theorem fgRightTrace_yanking (X : FGModuleCat.{0} ℚ) :
    fgRightTrace.trace X (β_ X X).hom = 𝟙 X := by
  apply FGModuleCat.hom_ext
  exact ptrR_comm

theorem fgLeftTrace_eq_fgRightTrace {X A B : FGModuleCat.{0} ℚ} (f : X ⊗ A ⟶ X ⊗ B) :
    fgLeftTrace.trace X f = fgRightTrace.trace X ((β_ A X).hom ≫ f ≫ (β_ X B).hom) := by
  apply FGModuleCat.hom_ext
  exact ptrL_eq_ptrR_comm f.hom.hom

noncomputable def fgPlanarTrace : PlanarTrace (FGModuleCat.{0} ℚ) where
  right := fgRightTrace
  left := fgLeftTrace
  interchange f := by
    apply FGModuleCat.hom_ext
    exact ptr_interchange f.hom.hom
  left_pivoting f := by
    apply FGModuleCat.hom_ext
    exact ptr_left_pivoting f.hom.hom
  right_pivoting f := by
    apply FGModuleCat.hom_ext
    exact ptr_right_pivoting f.hom.hom

theorem fgPlanarTrace_left_pivoting_eq_braiding {A B : FGModuleCat.{0} ℚ}
    (f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A ⊗ B) :
    fgPlanarTrace.right.trace B ((λ_ B).hom ≫ (ρ_ B).inv ≫ B ◁ f ≫ (α_ B A B).inv) =
        f ≫ (β_ A B).hom ∧
      fgPlanarTrace.left.trace A ((ρ_ A).hom ≫ (λ_ A).inv ≫ f ▷ A ≫ (α_ A B A).hom) =
        f ≫ (β_ A B).hom := by
  have h : fgPlanarTrace.right.trace B ((λ_ B).hom ≫ (ρ_ B).inv ≫ B ◁ f ≫ (α_ B A B).inv) =
      f ≫ (β_ A B).hom := by
    apply FGModuleCat.hom_ext
    exact ptrR_left_pivot f.hom.hom
  exact ⟨h, (fgPlanarTrace.left_pivoting f).symm.trans h⟩

theorem fg_isSpacial : IsSpacial (FGModuleCat.{0} ℚ) where
  slide A h := by
    apply FGModuleCat.hom_ext
    exact slide_scalar h.hom.hom

noncomputable def fgSpacialTrace : SpacialTrace (FGModuleCat.{0} ℚ) where
  toPlanarTrace := fgPlanarTrace
  spacial := fg_isSpacial
  spherical {A} f := by
    apply FGModuleCat.hom_ext
    exact (ptrL_endo f.hom.hom).trans (ptrR_endo f.hom.hom).symm

theorem fgLeftTrace_endo {A : FGModuleCat.{0} ℚ} (f : A ⟶ A) :
    (fgLeftTrace.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv)).hom.hom =
      LinearMap.trace ℚ A f.hom.hom • LinearMap.id :=
  ptrL_endo f.hom.hom

theorem fgPlanarTrace_endo {A : FGModuleCat.{0} ℚ} (f : A ⟶ A) :
    (fgPlanarTrace.right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv)).hom.hom =
        LinearMap.trace ℚ A f.hom.hom • LinearMap.id ∧
      (fgPlanarTrace.left.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv)).hom.hom =
        LinearMap.trace ℚ A f.hom.hom • LinearMap.id :=
  ⟨ptrR_endo f.hom.hom, ptrL_endo f.hom.hom⟩

theorem fgSpacialTrace_endo {A : FGModuleCat.{0} ℚ} (f : A ⟶ A) :
    (fgSpacialTrace.right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv)).hom.hom =
      LinearMap.trace ℚ A f.hom.hom • LinearMap.id :=
  ptrR_endo f.hom.hom

abbrev plane : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

abbrev line : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 1 → ℚ)

theorem fgSpacialTrace_right_id (n : ℕ) :
    (fgSpacialTrace.right.trace (FGModuleCat.of ℚ (Fin n → ℚ))
      ((λ_ _).hom ≫ 𝟙 _ ≫ (λ_ _).inv)).hom.hom = (n : ℚ) • LinearMap.id := by
  rw [fgSpacialTrace_endo, FGModuleCat.hom_hom_id, LinearMap.trace_id, Module.finrank_fin_fun]

theorem fgSpacialTrace_left_id (n : ℕ) :
    (fgSpacialTrace.left.trace (FGModuleCat.of ℚ (Fin n → ℚ))
      ((ρ_ _).hom ≫ 𝟙 _ ≫ (ρ_ _).inv)).hom.hom = (n : ℚ) • LinearMap.id := by
  refine (fgLeftTrace_endo (A := FGModuleCat.of ℚ (Fin n → ℚ)) (𝟙 _)).trans ?_
  rw [FGModuleCat.hom_hom_id, LinearMap.trace_id, Module.finrank_fin_fun]

theorem fgSpacialTrace_trace_id_plane :
    (fgSpacialTrace.right.trace plane ((λ_ plane).hom ≫ 𝟙 plane ≫ (λ_ plane).inv)).hom.hom =
        (2 : ℚ) • LinearMap.id ∧
      (fgSpacialTrace.left.trace plane ((ρ_ plane).hom ≫ 𝟙 plane ≫ (ρ_ plane).inv)).hom.hom =
        (2 : ℚ) • LinearMap.id :=
  ⟨(fgSpacialTrace_right_id 2).trans (by rw [Nat.cast_ofNat]),
    (fgSpacialTrace_left_id 2).trans (by rw [Nat.cast_ofNat])⟩

noncomputable abbrev nilPlane : plane ⟶ plane := FGModuleCat.ofHom (Matrix.toLin' !![0, 1; 0, 0])

theorem fgSpacialTrace_nilPlane :
    nilPlane.hom.hom ≠ 0 ∧
      (fgSpacialTrace.right.trace plane ((λ_ plane).hom ≫ nilPlane ≫ (λ_ plane).inv)).hom.hom = 0 ∧
      (fgSpacialTrace.left.trace plane ((ρ_ plane).hom ≫ nilPlane ≫ (ρ_ plane).inv)).hom.hom
        = 0 := by
  have htr : LinearMap.trace ℚ plane nilPlane.hom.hom = 0 := by
    change LinearMap.trace ℚ (Fin 2 → ℚ) (Matrix.toLin' !![(0 : ℚ), 1; 0, 0]) = 0
    rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
    simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun (LinearMap.congr_fun h (Pi.single 1 1)) 0
    change Matrix.toLin' !![(0 : ℚ), 1; 0, 0] (Pi.single 1 1) 0 = (0 : Fin 2 → ℚ) 0 at h1
    simp only [Fin.isValue, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, ne_eq,
        zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Matrix.cons_val_one,
        Pi.single_eq_same, mul_one, zero_add, Pi.zero_apply, one_ne_zero] at h1
  · rw [fgSpacialTrace_endo, htr, zero_smul]
  · exact (fgLeftTrace_endo nilPlane).trans (by rw [htr, zero_smul])

theorem fgSpacialTrace_trace_id_separates :
    fgSpacialTrace.right.trace line ((λ_ line).hom ≫ 𝟙 line ≫ (λ_ line).inv) ≠
        fgSpacialTrace.right.trace plane ((λ_ plane).hom ≫ 𝟙 plane ≫ (λ_ plane).inv) ∧
      (fgSpacialTrace.right.trace plane ((λ_ plane).hom ≫ 𝟙 plane ≫ (λ_ plane).inv)).hom.hom ≠
        LinearMap.id ∧
      (fgSpacialTrace.right.trace plane ((λ_ plane).hom ≫ 𝟙 plane ≫ (λ_ plane).inv)).hom.hom ≠
        -LinearMap.id := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := LinearMap.congr_fun (congrArg (fun g => g.hom.hom) h) (1 : ℚ)
    rw [fgSpacialTrace_right_id 1, fgSpacialTrace_right_id 2] at h1
    simp only [ObjectProperty.tensorUnit_obj, Nat.cast_one, one_smul, LinearMap.id_coe, id_eq,
        Nat.cast_ofNat, LinearMap.smul_apply, smul_eq_mul, mul_one] at h1
    change (1 : ℚ) = 2 at h1
    linarith
  · have h1 := LinearMap.congr_fun h (1 : ℚ)
    rw [fgSpacialTrace_right_id 2] at h1
    simp only [ObjectProperty.tensorUnit_obj, Nat.cast_ofNat, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul, mul_one] at h1
    change (2 : ℚ) = 1 at h1
    linarith
  · have h1 := LinearMap.congr_fun h (1 : ℚ)
    rw [fgSpacialTrace_right_id 2] at h1
    simp only [ObjectProperty.tensorUnit_obj, Nat.cast_ofNat, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul, mul_one, LinearMap.neg_apply] at h1
    change (2 : ℚ) = -1 at h1
    linarith

end FG

end TracedFdVect

namespace TracedNonSpherical

open CategoryTheory MonoidalCategory

abbrev lineT : CharModel (Multiplicative ℤ) (Multiplicative ℤ) :=
  charObj (Multiplicative.ofAdd (1 : ℤ))

def intPlanarTrace : PlanarTrace (CharModel (Multiplicative ℤ) (Multiplicative ℤ)) :=
  charPlanarTrace (MonoidHom.id _) (MonoidHom.id _)⁻¹ fun _ => rfl

theorem intPlanarTrace_right_id :
    intPlanarTrace.right.trace lineT ((λ_ lineT).hom ≫ 𝟙 lineT ≫ (λ_ lineT).inv) =
      homOf (Multiplicative.ofAdd (1 : ℤ)) (𝟙_ _) :=
  sc_ext rfl

theorem intPlanarTrace_left_id :
    intPlanarTrace.left.trace lineT ((ρ_ lineT).hom ≫ 𝟙 lineT ≫ (ρ_ lineT).inv) =
      homOf (Multiplicative.ofAdd (-1 : ℤ)) (𝟙_ _) :=
  sc_ext rfl

theorem intPlanarTrace_left_ne_right :
    intPlanarTrace.left.trace lineT ((ρ_ lineT).hom ≫ 𝟙 lineT ≫ (ρ_ lineT).inv) ≠
      intPlanarTrace.right.trace lineT ((λ_ lineT).hom ≫ 𝟙 lineT ≫ (λ_ lineT).inv) := by
  rw [intPlanarTrace_left_id, intPlanarTrace_right_id]
  exact fun h => absurd (congrArg sc h) (by decide)

theorem intPlanarTrace_not_spherical :
    ¬∃ S : SpacialTrace (CharModel (Multiplicative ℤ) (Multiplicative ℤ)),
      S.toPlanarTrace = intPlanarTrace := by
  rintro ⟨S, hS⟩
  have h := S.spherical (𝟙 lineT)
  rw [hS] at h
  exact intPlanarTrace_left_ne_right h

def cupT : 𝟙_ (CharModel (Multiplicative ℤ) (Multiplicative ℤ)) ⟶
    lineT ⊗ charObj (Multiplicative.ofAdd (1 : ℤ))⁻¹ :=
  mkHom 1 (mul_inv_cancel (Multiplicative.ofAdd (1 : ℤ))).symm

theorem id_id_left_pivoting_fails :
    (charRightTrace (MonoidHom.id _)).trace _
        ((λ_ _).hom ≫ (ρ_ _).inv ≫ _ ◁ cupT ≫ (α_ _ _ _).inv) ≠
      (charLeftTrace (MonoidHom.id _)).trace lineT
        ((ρ_ _).hom ≫ (λ_ _).inv ≫ cupT ▷ _ ≫ (α_ _ _ _).hom) :=
  fun h => absurd (congrArg sc h) (by decide)

theorem not_planar_id_id :
    ¬∃ P : PlanarTrace (CharModel (Multiplicative ℤ) (Multiplicative ℤ)),
      P.right = charRightTrace (MonoidHom.id _) ∧ P.left = charLeftTrace (MonoidHom.id _) := by
  rintro ⟨P, hR, hL⟩
  have h := P.left_pivoting cupT
  rw [hR, hL] at h
  exact id_id_left_pivoting_fails h

structure MatObj : Type 1 where
  obj : Bool → Bool → Type

structure MatHom (X Y : MatObj) : Type where
  rel : ∀ i j, X.obj i j → Y.obj i j → Prop

theorem MatHom.ext' {X Y : MatObj} {f g : MatHom X Y}
    (h : ∀ i j x y, f.rel i j x y ↔ g.rel i j x y) : f = g := by
  cases f; cases g
  congr
  funext i j x y
  exact propext (h i j x y)

instance matCategory : Category MatObj where
  Hom := MatHom
  id _ := ⟨fun _ _ x y => x = y⟩
  comp f g := ⟨fun i j x z => ∃ y, f.rel i j x y ∧ g.rel i j y z⟩
  id_comp _ := MatHom.ext' fun _ _ x _ => by
    constructor
    · rintro ⟨_, rfl, h⟩; exact h
    · intro h; exact ⟨x, rfl, h⟩
  comp_id _ := MatHom.ext' fun _ _ _ y => by
    constructor
    · rintro ⟨_, h, rfl⟩; exact h
    · intro h; exact ⟨y, h, rfl⟩
  assoc _ _ _ := MatHom.ext' fun _ _ _ _ => by
    constructor
    · rintro ⟨z, ⟨y, hf, hg⟩, hh⟩; exact ⟨y, hf, z, hg, hh⟩
    · rintro ⟨y, hf, z, hg, hh⟩; exact ⟨z, ⟨y, hf, hg⟩, hh⟩

theorem hom_ext {X Y : MatObj} {f g : X ⟶ Y} (h : ∀ i j x y, f.rel i j x y ↔ g.rel i j x y) :
    f = g :=
  MatHom.ext' h

def graph {X Y : MatObj} (φ : ∀ i j, X.obj i j → Y.obj i j) : X ⟶ Y :=
  ⟨fun i j x y => φ i j x = y⟩

theorem graph_comp {X Y Z : MatObj} (φ : ∀ i j, X.obj i j → Y.obj i j)
    (ψ : ∀ i j, Y.obj i j → Z.obj i j) :
    graph φ ≫ graph ψ = graph fun i j x => ψ i j (φ i j x) :=
  hom_ext fun _ _ _ _ => ⟨by rintro ⟨_, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨_, rfl, rfl⟩⟩

def graphIso {X Y : MatObj} (e : ∀ i j, X.obj i j ≃ Y.obj i j) : X ≅ Y where
  hom := graph fun i j => e i j
  inv := graph fun i j => (e i j).symm
  hom_inv_id := by
    rw [graph_comp]
    exact hom_ext fun i j x y => by
      change (e i j).symm (e i j x) = y ↔ x = y
      rw [Equiv.symm_apply_apply]
  inv_hom_id := by
    rw [graph_comp]
    exact hom_ext fun i j x y => by
      change e i j ((e i j).symm x) = y ↔ x = y
      rw [Equiv.apply_symm_apply]

def tensorObj' (X Y : MatObj) : MatObj := ⟨fun i k => Σ j, X.obj i j × Y.obj j k⟩

def unitObj : MatObj := ⟨fun i j => PLift (i = j)⟩

def assocEquiv (X Y Z : MatObj) (i l : Bool) :
    (tensorObj' (tensorObj' X Y) Z).obj i l ≃ (tensorObj' X (tensorObj' Y Z)).obj i l where
  toFun | ⟨k, ⟨j, x, y⟩, z⟩ => ⟨j, x, ⟨k, y, z⟩⟩
  invFun | ⟨j, x, ⟨k, y, z⟩⟩ => ⟨k, ⟨j, x, y⟩, z⟩
  left_inv | ⟨_, ⟨_, _, _⟩, _⟩ => rfl
  right_inv | ⟨_, _, ⟨_, _, _⟩⟩ => rfl

def leftUnitEquiv (X : MatObj) (i k : Bool) : (tensorObj' unitObj X).obj i k ≃ X.obj i k where
  toFun | ⟨_, ⟨rfl⟩, x⟩ => x
  invFun x := ⟨i, ⟨rfl⟩, x⟩
  left_inv | ⟨_, ⟨rfl⟩, _⟩ => rfl
  right_inv _ := rfl

def rightUnitEquiv (X : MatObj) (i k : Bool) : (tensorObj' X unitObj).obj i k ≃ X.obj i k where
  toFun | ⟨_, x, ⟨rfl⟩⟩ => x
  invFun x := ⟨k, x, ⟨rfl⟩⟩
  left_inv | ⟨_, _, ⟨rfl⟩⟩ => rfl
  right_inv _ := rfl

instance matMonoidalStruct : MonoidalCategoryStruct MatObj where
  tensorObj := tensorObj'
  whiskerLeft _ _ _ g := ⟨fun _ k p q =>
    ∃ j x y y', p = ⟨j, x, y⟩ ∧ q = ⟨j, x, y'⟩ ∧ g.rel j k y y'⟩
  whiskerRight f _ := ⟨fun i _ p q =>
    ∃ j x x' y, p = ⟨j, x, y⟩ ∧ q = ⟨j, x', y⟩ ∧ f.rel i j x x'⟩
  tensorHom f g := ⟨fun i k p q =>
    ∃ j x x' y y', p = ⟨j, x, y⟩ ∧ q = ⟨j, x', y'⟩ ∧ f.rel i j x x' ∧ g.rel j k y y'⟩
  tensorUnit := unitObj
  associator X Y Z := graphIso (assocEquiv X Y Z)
  leftUnitor X := graphIso (leftUnitEquiv X)
  rightUnitor X := graphIso (rightUnitEquiv X)

theorem whiskerRight_graph {X Y : MatObj} (φ : ∀ i j, X.obj i j → Y.obj i j) (Z : MatObj) :
    graph φ ▷ Z =
      graph (X := tensorObj' X Z) (Y := tensorObj' Y Z) fun i _ p => ⟨p.1, φ i p.1 p.2.1, p.2.2⟩ :=
  hom_ext fun _ _ p _ => by
    constructor
    · rintro ⟨_, _, _, _, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨p.1, p.2.1, _, p.2.2, rfl, rfl, rfl⟩

theorem whiskerLeft_graph (Z : MatObj) {X Y : MatObj} (φ : ∀ i j, X.obj i j → Y.obj i j) :
    Z ◁ graph φ =
      graph (X := tensorObj' Z X) (Y := tensorObj' Z Y) fun _ k p => ⟨p.1, p.2.1, φ p.1 k p.2.2⟩ :=
  hom_ext fun _ _ p _ => by
    constructor
    · rintro ⟨_, _, _, _, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨p.1, p.2.1, p.2.2, _, rfl, rfl, rfl⟩

instance matMonoidal : MonoidalCategory MatObj where
  tensorHom_def _ _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨j, x, x', y, y', rfl, rfl, hf, hg⟩
      exact ⟨⟨j, x', y⟩, ⟨j, x, x', y, rfl, rfl, hf⟩, ⟨j, x', y, y', rfl, rfl, hg⟩⟩
    · rintro ⟨_, ⟨j, x, x', y, rfl, rfl, hf⟩, ⟨_, _, _, y', ⟨⟩, rfl, hg⟩⟩
      exact ⟨_, _, _, _, _, rfl, rfl, hf, hg⟩
  id_tensorHom_id _ _ := hom_ext fun _ _ p _ => by
    constructor
    · rintro ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨p.1, p.2.1, _, p.2.2, _, rfl, rfl, rfl, rfl⟩
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨_, ⟨j, x, x', y, y', rfl, rfl, h1, h2⟩, ⟨_, _, x'', _, y'', ⟨⟩, rfl, h3, h4⟩⟩
      exact ⟨_, _, _, _, _, rfl, rfl, ⟨_, h1, h3⟩, ⟨_, h2, h4⟩⟩
    · rintro ⟨j, x, x'', y, y'', rfl, rfl, ⟨x', h1, h3⟩, ⟨y', h2, h4⟩⟩
      exact ⟨⟨j, x', y'⟩, ⟨_, _, _, _, _, rfl, rfl, h1, h2⟩, ⟨_, _, _, _, _, rfl, rfl, h3, h4⟩⟩
  whiskerLeft_id _ _ := hom_ext fun _ _ p _ => by
    constructor
    · rintro ⟨_, _, _, _, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨p.1, p.2.1, p.2.2, _, rfl, rfl, rfl⟩
  id_whiskerRight _ _ := hom_ext fun _ _ p _ => by
    constructor
    · rintro ⟨_, _, _, _, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨p.1, p.2.1, _, p.2.2, rfl, rfl, rfl⟩
  associator_naturality _ _ _ := hom_ext fun _ _ p _ => by
    obtain ⟨k, ⟨j, x, y⟩, z⟩ := p
    constructor
    · rintro ⟨_, ⟨_, _, _, _, z', ⟨⟩, rfl, ⟨_, _, x', _, y', ⟨⟩, rfl, h1, h2⟩, h3⟩, rfl⟩
      exact ⟨_, rfl, _, _, _, _, _, rfl, rfl, h1, _, _, _, _, _, rfl, rfl, h2, h3⟩
    · rintro ⟨_, rfl, _, _, _, _, _, ⟨⟩, rfl, h1, _, _, _, _, _, ⟨⟩, rfl, h2, h3⟩
      exact ⟨_, ⟨_, _, _, _, _, rfl, rfl, ⟨_, _, _, _, _, rfl, rfl, h1, h2⟩, h3⟩, rfl⟩
  leftUnitor_naturality _ := hom_ext fun _ _ p _ => by
    obtain ⟨_, ⟨h⟩, x⟩ := p
    cases h
    constructor
    · rintro ⟨_, ⟨_, _, _, _, ⟨⟩, rfl, hf⟩, rfl⟩; exact ⟨_, rfl, hf⟩
    · rintro ⟨_, rfl, hf⟩; exact ⟨_, ⟨_, _, _, _, rfl, rfl, hf⟩, rfl⟩
  rightUnitor_naturality _ := hom_ext fun _ _ p _ => by
    obtain ⟨_, x, ⟨h⟩⟩ := p
    cases h
    constructor
    · rintro ⟨_, ⟨_, _, _, _, ⟨⟩, rfl, hf⟩, rfl⟩; exact ⟨_, rfl, hf⟩
    · rintro ⟨_, rfl, hf⟩; exact ⟨_, ⟨_, _, _, _, rfl, rfl, hf⟩, rfl⟩
  pentagon W X Y Z := by
    change graph _ ▷ Z ≫ graph _ ≫ W ◁ graph _ = graph _ ≫ graph _
    rw [whiskerRight_graph, whiskerLeft_graph]
    exact hom_ext fun _ _ p _ => by
      obtain ⟨_, ⟨_, ⟨_, _, _⟩, _⟩, _⟩ := p
      exact ⟨by rintro ⟨_, rfl, _, rfl, rfl⟩; exact ⟨_, rfl, rfl⟩,
        by rintro ⟨_, rfl, rfl⟩; exact ⟨_, rfl, _, rfl, rfl⟩⟩
  triangle X Y := by
    change graph _ ≫ X ◁ graph _ = graph _ ▷ Y
    rw [whiskerRight_graph, whiskerLeft_graph]
    exact hom_ext fun _ _ p _ => by
      obtain ⟨_, ⟨_, _, ⟨h⟩⟩, _⟩ := p
      cases h
      exact ⟨by rintro ⟨_, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨_, rfl, rfl⟩⟩

def matTrR (X : MatObj) {A B : MatObj} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  ⟨fun i j a b => ∃ k, ∃ x : X.obj j k, f.rel i k ⟨j, a, x⟩ ⟨j, b, x⟩⟩

def matTrL (X : MatObj) {A B : MatObj} (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  ⟨fun i j a b => ∃ k, ∃ x : X.obj k i, f.rel k j ⟨i, x, a⟩ ⟨i, x, b⟩⟩

def matRightTrace : RightTrace MatObj where
  trace := matTrR
  tightening _ _ _ _ _ _ _ _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨k, x, _, ⟨_, _, a, _, ⟨⟩, rfl, ha⟩, _, hf, ⟨_, b, _, _, rfl, ⟨⟩, hg⟩⟩
      exact ⟨a, ha, b, ⟨k, x, hf⟩, hg⟩
    · rintro ⟨a, ha, b, ⟨k, x, hf⟩, hg⟩
      exact ⟨k, x, _, ⟨_, _, _, _, rfl, rfl, ha⟩, _, hf, ⟨_, _, _, _, rfl, rfl, hg⟩⟩
  sliding _ _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨k, _, _, ⟨_, _, _, x, ⟨⟩, rfl, hg⟩, hf⟩
      exact ⟨k, x, _, hf, ⟨_, _, _, _, rfl, rfl, hg⟩⟩
    · rintro ⟨k, _, _, hf, ⟨_, _, y, _, rfl, ⟨⟩, hg⟩⟩
      exact ⟨k, y, _, ⟨_, _, _, _, rfl, rfl, hg⟩, hf⟩
  vanishing_unit _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨_, ⟨h⟩, hf⟩
      cases h
      exact ⟨_, rfl, _, hf, rfl⟩
    · rintro ⟨_, rfl, ⟨_, _, ⟨h⟩⟩, hf, rfl⟩
      cases h
      exact ⟨_, ⟨rfl⟩, hf⟩
  vanishing_tensor _ _ _ _ _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨l, ⟨k, x, y⟩, hf⟩
      exact ⟨k, x, l, y, _, rfl, _, hf, rfl⟩
    · rintro ⟨k, x, l, y, _, rfl, ⟨_, _, _, _, _⟩, hf, ⟨⟩⟩
      exact ⟨_, _, hf⟩
  strength _ _ _ _ _ _ _ := hom_ext fun _ _ p q => by
    obtain ⟨m, a', a⟩ := p
    obtain ⟨m', b', b⟩ := q
    constructor
    · rintro ⟨k, x, _, rfl, _, ⟨_, _, _, _, ⟨_, _, _⟩, ⟨⟩, rfl, hg, hf⟩, hs⟩
      cases hs
      exact ⟨_, _, _, _, _, rfl, rfl, hg, _, _, hf⟩
    · rintro ⟨_, _, _, _, _, ⟨⟩, ⟨⟩, hg, k, x, hf⟩
      exact ⟨k, x, _, rfl, _, ⟨_, _, _, _, _, rfl, rfl, hg, hf⟩, rfl⟩

def matLeftTrace : LeftTrace MatObj where
  trace := matTrL
  tightening _ _ _ _ _ _ _ _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨k, x, _, ⟨_, _, _, a, ⟨⟩, rfl, ha⟩, _, hf, ⟨_, _, b, _, rfl, ⟨⟩, hg⟩⟩
      exact ⟨a, ha, b, ⟨k, x, hf⟩, hg⟩
    · rintro ⟨a, ha, b, ⟨k, x, hf⟩, hg⟩
      exact ⟨k, x, _, ⟨_, _, _, _, rfl, rfl, ha⟩, _, hf, ⟨_, _, _, _, rfl, rfl, hg⟩⟩
  sliding _ _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨k, _, _, ⟨_, _, x, _, ⟨⟩, rfl, hg⟩, hf⟩
      exact ⟨k, x, _, hf, ⟨_, _, _, _, rfl, rfl, hg⟩⟩
    · rintro ⟨k, _, _, hf, ⟨_, y, _, _, rfl, ⟨⟩, hg⟩⟩
      exact ⟨k, y, _, ⟨_, _, _, _, rfl, rfl, hg⟩, hf⟩
  vanishing_unit _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨_, ⟨h⟩, hf⟩
      cases h
      exact ⟨_, rfl, _, hf, rfl⟩
    · rintro ⟨_, rfl, ⟨_, ⟨h⟩, _⟩, hf, rfl⟩
      cases h
      exact ⟨_, ⟨rfl⟩, hf⟩
  vanishing_tensor _ _ _ _ _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨k, ⟨m, x, y⟩, hf⟩
      exact ⟨m, y, k, x, _, rfl, _, hf, rfl⟩
    · rintro ⟨m, y, k, x, _, rfl, ⟨_, ⟨_, _, _⟩, _⟩, hf, ⟨⟩⟩
      exact ⟨_, _, hf⟩
  strength _ _ _ _ _ _ _ := hom_ext fun _ _ p q => by
    obtain ⟨m, a, a'⟩ := p
    obtain ⟨m', b, b'⟩ := q
    constructor
    · rintro ⟨k, x, _, rfl, _, ⟨_, _, _, _, _, ⟨⟩, rfl, hf, hg⟩, hs⟩
      cases hs
      exact ⟨_, _, _, _, _, rfl, rfl, ⟨_, _, hf⟩, hg⟩
    · rintro ⟨_, _, _, _, _, ⟨⟩, ⟨⟩, ⟨k, x, hf⟩, hg⟩
      exact ⟨k, x, _, rfl, _, ⟨_, _, _, _, _, rfl, rfl, hf, hg⟩, rfl⟩

def matPlanarTrace : PlanarTrace MatObj where
  right := matRightTrace
  left := matLeftTrace
  interchange _ := hom_ext fun _ _ _ _ => by
    constructor
    · rintro ⟨l, x, k, y, hf⟩
      exact ⟨k, y, l, x, _, rfl, _, hf, rfl⟩
    · rintro ⟨k, y, l, x, _, rfl, ⟨_, _, _, _, _⟩, hf, ⟨⟩⟩
      exact ⟨_, _, _, _, hf⟩
  left_pivoting _ := hom_ext fun _ _ u w => by
    obtain ⟨h⟩ := u
    cases h
    obtain ⟨k, x, a⟩ := w
    constructor
    · rintro ⟨_, _, _, rfl, _, rfl, _, ⟨_, _, _, ⟨_, _, _⟩, ⟨⟩, rfl, hf⟩, ⟨⟩⟩
      exact ⟨_, _, _, rfl, _, rfl, _, ⟨_, _, _, _, rfl, rfl, hf⟩, rfl⟩
    · rintro ⟨_, _, _, rfl, _, rfl, _, ⟨_, _, ⟨_, _, _⟩, _, ⟨⟩, rfl, hf⟩, ⟨⟩⟩
      exact ⟨_, _, _, rfl, _, rfl, _, ⟨_, _, _, _, rfl, rfl, hf⟩, rfl⟩
  right_pivoting _ := hom_ext fun _ _ w u => by
    obtain ⟨h⟩ := u
    cases h
    obtain ⟨m, b, a⟩ := w
    constructor
    · rintro ⟨_, _, _, rfl, _, ⟨_, _, _, ⟨rfl⟩, ⟨⟩, rfl, hf⟩, _, rfl, ⟨⟩⟩
      exact ⟨_, _, _, rfl, _, ⟨_, _, _, _, rfl, rfl, hf⟩, _, rfl, rfl⟩
    · rintro ⟨_, _, _, rfl, _, ⟨_, _, ⟨rfl⟩, _, ⟨⟩, rfl, hf⟩, _, rfl, ⟨⟩⟩
      exact ⟨_, _, _, rfl, _, ⟨_, _, _, _, rfl, rfl, hf⟩, _, rfl, rfl⟩

def elem (i j : Bool) : MatObj := ⟨fun a b => PLift (a = i ∧ b = j)⟩

abbrev E01 : MatObj := elem false true

abbrev E10 : MatObj := elem true false

def scalar (p q : Prop) : 𝟙_ MatObj ⟶ 𝟙_ MatObj := ⟨fun i _ _ _ => cond i q p⟩

theorem not_isSpacial : ¬IsSpacial MatObj := by
  intro hS
  have h := congrArg (fun g => g.rel false true ⟨⟨rfl, rfl⟩⟩ ⟨⟨rfl, rfl⟩⟩)
    (hS.slide E01 (scalar True False))
  have hR : ((λ_ E01).inv ≫ scalar True False ▷ E01 ≫ (λ_ E01).hom).rel false true
      ⟨⟨rfl, rfl⟩⟩ ⟨⟨rfl, rfl⟩⟩ :=
    ⟨_, rfl, ⟨false, ⟨rfl⟩, ⟨⟨rfl, rfl⟩⟩⟩, ⟨_, _, _, _, rfl, rfl, trivial⟩, rfl⟩
  obtain ⟨_, rfl, _, ⟨_, _, _, _, ⟨⟩, rfl, hf⟩, _⟩ := Eq.mpr h hR
  exact hf

theorem isEmpty_spacialTrace : IsEmpty (SpacialTrace MatObj) :=
  ⟨fun S => not_isSpacial S.spacial⟩

theorem nonempty_of_iso {X Y : MatObj} (e : X ≅ Y) {i j : Bool} (x : X.obj i j) :
    Nonempty (Y.obj i j) := by
  have h : (e.hom ≫ e.inv).rel i j x x := by
    rw [e.hom_inv_id]
    exact rfl
  obtain ⟨y, _, _⟩ := h
  exact ⟨y⟩

theorem isEmpty_iso_E01_E10 : IsEmpty (E01 ⊗ E10 ≅ E10 ⊗ E01) :=
  ⟨fun e => by
    obtain ⟨⟨_, ⟨⟨h, _⟩⟩, _⟩⟩ :=
      nonempty_of_iso e (i := false) (j := false) ⟨true, ⟨⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩⟩⟩
    cases h⟩

theorem isEmpty_braided : IsEmpty (BraidedCategory MatObj) :=
  ⟨fun B => isEmpty_iso_E01_E10.false (@BraidedCategory.braiding MatObj _ _ B E01 E10)⟩

theorem matPlanarTrace_right_id (X : MatObj) (i : Bool) :
    (matPlanarTrace.right.trace X ((λ_ X).hom ≫ 𝟙 X ≫ (λ_ X).inv)).rel i i ⟨rfl⟩ ⟨rfl⟩ ↔
      ∃ k, Nonempty (X.obj i k) := by
  constructor
  · rintro ⟨k, x, _⟩; exact ⟨k, ⟨x⟩⟩
  · rintro ⟨k, ⟨x⟩⟩; exact ⟨k, x, _, rfl, _, rfl, rfl⟩

theorem matPlanarTrace_left_id (X : MatObj) (j : Bool) :
    (matPlanarTrace.left.trace X ((ρ_ X).hom ≫ 𝟙 X ≫ (ρ_ X).inv)).rel j j ⟨rfl⟩ ⟨rfl⟩ ↔
      ∃ k, Nonempty (X.obj k j) := by
  constructor
  · rintro ⟨k, x, _⟩; exact ⟨k, ⟨x⟩⟩
  · rintro ⟨k, ⟨x⟩⟩; exact ⟨k, x, _, rfl, _, rfl, rfl⟩

theorem matPlanarTrace_right_id_E01 :
    matPlanarTrace.right.trace E01 ((λ_ E01).hom ≫ 𝟙 E01 ≫ (λ_ E01).inv) = scalar True False :=
  hom_ext fun i _ u v => by
    obtain ⟨h⟩ := u
    cases h
    obtain ⟨_⟩ := v
    refine (matPlanarTrace_right_id E01 i).trans ?_
    cases i
    · exact ⟨fun _ => trivial, fun _ => ⟨true, ⟨⟨rfl, rfl⟩⟩⟩⟩
    · exact ⟨fun ⟨_, ⟨⟨h, _⟩⟩⟩ => Bool.noConfusion h, False.elim⟩

theorem matPlanarTrace_left_id_E01 :
    matPlanarTrace.left.trace E01 ((ρ_ E01).hom ≫ 𝟙 E01 ≫ (ρ_ E01).inv) = scalar False True :=
  hom_ext fun i _ u v => by
    obtain ⟨h⟩ := u
    cases h
    obtain ⟨_⟩ := v
    refine (matPlanarTrace_left_id E01 i).trans ?_
    cases i
    · exact ⟨fun ⟨_, ⟨⟨_, h⟩⟩⟩ => Bool.noConfusion h, False.elim⟩
    · exact ⟨fun _ => trivial, fun _ => ⟨false, ⟨⟨rfl, rfl⟩⟩⟩⟩

theorem matPlanarTrace_not_spherical :
    ¬∀ (A : MatObj) (f : A ⟶ A), matPlanarTrace.left.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv) =
      matPlanarTrace.right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv) := fun h => by
  have e := h E01 (𝟙 E01)
  rw [matPlanarTrace_left_id_E01, matPlanarTrace_right_id_E01] at e
  exact Eq.mpr (congrArg (fun g => g.rel false false ⟨rfl⟩ ⟨rfl⟩) e) trivial

def cup01 : 𝟙_ MatObj ⟶ E01 ⊗ E10 := ⟨fun _ _ _ _ => True⟩

def cup10 : 𝟙_ MatObj ⟶ E10 ⊗ E01 := ⟨fun _ _ _ _ => True⟩

def cap01 : E01 ⊗ E10 ⟶ 𝟙_ MatObj := ⟨fun _ _ _ _ => True⟩

def cap10 : E10 ⊗ E01 ⟶ 𝟙_ MatObj := ⟨fun _ _ _ _ => True⟩

theorem matPlanarTrace_pivot_cup_cap :
    matPlanarTrace.right.trace E10
        ((λ_ _).hom ≫ (ρ_ _).inv ≫ E10 ◁ cup01 ≫ (α_ _ _ _).inv) = cup10 ∧
      matPlanarTrace.left.trace E01
        ((ρ_ _).hom ≫ (λ_ _).inv ≫ cup01 ▷ E01 ≫ (α_ _ _ _).hom) = cup10 ∧
      matPlanarTrace.right.trace E10
        ((α_ _ _ _).hom ≫ E10 ◁ cap01 ≫ (ρ_ _).hom ≫ (λ_ _).inv) = cap10 ∧
      matPlanarTrace.left.trace E01
        ((α_ _ _ _).inv ≫ cap01 ▷ E01 ≫ (λ_ _).hom ≫ (ρ_ _).inv) = cap10 := by
  have hcup : matPlanarTrace.right.trace E10
      ((λ_ _).hom ≫ (ρ_ _).inv ≫ E10 ◁ cup01 ≫ (α_ _ _ _).inv) = cup10 :=
    hom_ext fun _ _ u w => by
      obtain ⟨h⟩ := u
      cases h
      obtain ⟨k, x, a⟩ := w
      exact ⟨fun _ => trivial, fun _ =>
        ⟨k, x, _, rfl, _, rfl, ⟨k, x, ⟨_, a, x⟩⟩, ⟨_, _, _, _, rfl, rfl, trivial⟩, rfl⟩⟩
  have hcap : matPlanarTrace.right.trace E10
      ((α_ _ _ _).hom ≫ E10 ◁ cap01 ≫ (ρ_ _).hom ≫ (λ_ _).inv) = cap10 :=
    hom_ext fun _ _ w u => by
      obtain ⟨h⟩ := u
      cases h
      obtain ⟨m, b, a⟩ := w
      exact ⟨fun _ => trivial, fun _ =>
        ⟨m, b, _, rfl, ⟨m, b, ⟨rfl⟩⟩, ⟨_, _, _, _, rfl, rfl, trivial⟩, _, rfl, rfl⟩⟩
  exact ⟨hcup, matPlanarTrace.left_pivoting cup01 ▸ hcup, hcap,
    matPlanarTrace.right_pivoting cap01 ▸ hcap⟩

def dual (X : MatObj) : MatObj := ⟨fun i j => X.obj j i⟩

def cup (X : MatObj) : 𝟙_ MatObj ⟶ X ⊗ dual X := ⟨fun _ _ _ p => HEq p.2.1 p.2.2⟩

def cap (X : MatObj) : dual X ⊗ X ⟶ 𝟙_ MatObj := ⟨fun _ _ p _ => HEq p.2.1 p.2.2⟩

theorem cup_cap_zigzag_left (X : MatObj) :
    (λ_ X).inv ≫ cup X ▷ X ≫ (α_ X (dual X) X).hom ≫ X ◁ cap X ≫ (ρ_ X).hom = 𝟙 X :=
  hom_ext fun i j x y => by
    constructor
    · rintro ⟨_, rfl, _, ⟨_, _, ⟨k, a, b⟩, _, ⟨⟩, rfl, hc⟩, _, rfl, _,
        ⟨_, _, _, z', ⟨⟩, rfl, hk⟩, hρ⟩
      obtain ⟨h⟩ := z'
      cases h
      exact (eq_of_heq (hc.trans hk)).symm.trans hρ
    · rintro rfl
      exact ⟨_, rfl, _, ⟨i, ⟨rfl⟩, ⟨j, x, x⟩, x, rfl, rfl, HEq.rfl⟩, _, rfl, _,
        ⟨j, x, ⟨i, x, x⟩, ⟨rfl⟩, rfl, rfl, HEq.rfl⟩, rfl⟩

theorem cup_cap_zigzag_right (X : MatObj) :
    (ρ_ (dual X)).inv ≫ dual X ◁ cup X ≫ (α_ (dual X) X (dual X)).inv ≫ cap X ▷ dual X ≫
      (λ_ (dual X)).hom = 𝟙 (dual X) :=
  hom_ext fun i j x y => by
    constructor
    · rintro ⟨_, rfl, _, ⟨_, _, _, ⟨k, a, b⟩, ⟨⟩, rfl, hc⟩, _, rfl, _,
        ⟨_, _, z', _, ⟨⟩, rfl, hk⟩, hl⟩
      obtain ⟨h⟩ := z'
      cases h
      exact (eq_of_heq (hk.trans hc)).trans hl
    · rintro rfl
      exact ⟨_, rfl, _, ⟨j, x, ⟨rfl⟩, ⟨i, x, x⟩, rfl, rfl, HEq.rfl⟩, _, rfl, _,
        ⟨i, ⟨j, x, x⟩, ⟨rfl⟩, x, rfl, rfl, HEq.rfl⟩, rfl⟩

theorem matRightTrace_eq_remark55 (X : MatObj) {A B : MatObj} (f : A ⊗ X ⟶ B ⊗ X) :
    matRightTrace.trace X f =
      (ρ_ A).inv ≫ A ◁ cup X ≫ (α_ A X (dual X)).inv ≫ f ▷ dual X ≫ (α_ B X (dual X)).hom ≫
        B ◁ (cap (dual X) : X ⊗ dual X ⟶ 𝟙_ MatObj) ≫ (ρ_ B).hom :=
  hom_ext fun i j a b => by
    constructor
    · rintro ⟨k, x, hf⟩
      exact ⟨_, rfl, _, ⟨j, a, ⟨rfl⟩, ⟨k, x, x⟩, rfl, rfl, HEq.rfl⟩, _, rfl, _,
        ⟨k, ⟨j, a, x⟩, ⟨j, b, x⟩, x, rfl, rfl, hf⟩, _, rfl, _,
        ⟨j, b, ⟨k, x, x⟩, ⟨rfl⟩, rfl, rfl, HEq.rfl⟩, rfl⟩
    · rintro ⟨_, rfl, _, ⟨_, _, _, ⟨k, x, x'⟩, ⟨⟩, rfl, hc⟩, _, rfl, _,
        ⟨_, _, ⟨j', b', x''⟩, _, ⟨⟩, rfl, hf⟩, _, rfl, _, ⟨_, _, _, z', ⟨⟩, rfl, hk⟩, hρ⟩
      obtain ⟨h⟩ := z'
      cases h
      cases eq_of_heq (hc.trans hk.symm)
      cases hρ
      exact ⟨k, x, hf⟩

theorem matLeftTrace_eq_remark55 (X : MatObj) {A B : MatObj} (f : X ⊗ A ⟶ X ⊗ B) :
    matLeftTrace.trace X f =
      (λ_ A).inv ≫ (cup (dual X) : 𝟙_ MatObj ⟶ dual X ⊗ X) ▷ A ≫ (α_ (dual X) X A).hom ≫
        dual X ◁ f ≫ (α_ (dual X) X B).inv ≫ cap X ▷ B ≫ (λ_ B).hom :=
  hom_ext fun i j a b => by
    constructor
    · rintro ⟨k, x, hf⟩
      exact ⟨_, rfl, _, ⟨i, ⟨rfl⟩, ⟨k, x, x⟩, a, rfl, rfl, HEq.rfl⟩, _, rfl, _,
        ⟨k, x, ⟨i, x, a⟩, ⟨i, x, b⟩, rfl, rfl, hf⟩, _, rfl, _,
        ⟨i, ⟨k, x, x⟩, ⟨rfl⟩, b, rfl, rfl, HEq.rfl⟩, rfl⟩
    · rintro ⟨_, rfl, _, ⟨_, _, ⟨k, x', x⟩, _, ⟨⟩, rfl, hc⟩, _, rfl, _,
        ⟨_, _, _, ⟨i', x'', b'⟩, ⟨⟩, rfl, hf⟩, _, rfl, _, ⟨_, _, z', _, ⟨⟩, rfl, hk⟩, hl⟩
      obtain ⟨h⟩ := z'
      cases h
      cases eq_of_heq (hc.symm.trans hk)
      cases hl
      exact ⟨k, x, hf⟩

end TracedNonSpherical

namespace TracedSpacialGraded

open CategoryTheory MonoidalCategory

variable {G : Type} [Group G]

structure GrObj (G : Type) [Group G] : Type 1 where
  carrier : Type
  deg : carrier → G

instance grCoeSort : CoeSort (GrObj G) Type := ⟨GrObj.carrier⟩

structure GrHom (X Y : GrObj G) : Type where
  rel : X → Y → Prop
  deg_eq : ∀ x y, rel x y → X.deg x = Y.deg y

theorem GrHom.ext' {X Y : GrObj G} {f g : GrHom X Y} (h : ∀ x y, f.rel x y ↔ g.rel x y) :
    f = g := by
  cases f; cases g
  congr
  funext x y
  exact propext (h x y)

instance grCategory : Category (GrObj G) where
  Hom := GrHom
  id _ := ⟨fun x y => x = y, by rintro _ _ rfl; rfl⟩
  comp f g := ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z,
    by rintro _ _ ⟨_, h1, h2⟩; exact (f.deg_eq _ _ h1).trans (g.deg_eq _ _ h2)⟩
  id_comp _ := GrHom.ext' fun x _ => by
    constructor
    · rintro ⟨_, rfl, h⟩; exact h
    · intro h; exact ⟨x, rfl, h⟩
  comp_id _ := GrHom.ext' fun _ y => by
    constructor
    · rintro ⟨_, h, rfl⟩; exact h
    · intro h; exact ⟨y, h, rfl⟩
  assoc _ _ _ := GrHom.ext' fun _ _ => by
    constructor
    · rintro ⟨z, ⟨y, hf, hg⟩, hh⟩; exact ⟨y, hf, z, hg, hh⟩
    · rintro ⟨y, hf, z, hg, hh⟩; exact ⟨z, ⟨y, hf, hg⟩, hh⟩

theorem hom_ext {X Y : GrObj G} {f g : X ⟶ Y} (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g :=
  GrHom.ext' h

def graph {X Y : GrObj G} (φ : X → Y) (hφ : ∀ x, Y.deg (φ x) = X.deg x) : X ⟶ Y :=
  ⟨fun x y => φ x = y, by rintro x _ rfl; exact (hφ x).symm⟩

def graphIso {X Y : GrObj G} (φ : X → Y) (ψ : Y → X) (hφ : ∀ x, Y.deg (φ x) = X.deg x)
    (hψφ : ∀ x, ψ (φ x) = x) (hφψ : ∀ y, φ (ψ y) = y) : X ≅ Y where
  hom := graph φ hφ
  inv := graph ψ fun y => by rw [← hφ (ψ y), hφψ]
  hom_inv_id := hom_ext fun x y => by
    constructor
    · rintro ⟨_, rfl, rfl⟩; exact (hψφ x).symm
    · rintro rfl; exact ⟨φ x, rfl, hψφ x⟩
  inv_hom_id := hom_ext fun x y => by
    constructor
    · rintro ⟨_, rfl, rfl⟩; exact (hφψ x).symm
    · rintro rfl; exact ⟨ψ x, rfl, hφψ x⟩

def tensorObj' (X Y : GrObj G) : GrObj G := ⟨X × Y, fun p => X.deg p.1 * Y.deg p.2⟩

def unitObj : GrObj G := ⟨PUnit, fun _ => 1⟩

instance grMonoidalStruct : MonoidalCategoryStruct (GrObj G) where
  tensorObj := tensorObj'
  whiskerLeft Z _ _ g := ⟨fun p q => p.1 = q.1 ∧ g.rel p.2 q.2, by
    rintro ⟨z, x⟩ ⟨_, y⟩ ⟨rfl, h⟩
    exact congrArg (Z.deg z * ·) (g.deg_eq _ _ h)⟩
  whiskerRight f Z := ⟨fun p q => f.rel p.1 q.1 ∧ p.2 = q.2, by
    rintro ⟨x, z⟩ ⟨y, _⟩ ⟨h, rfl⟩
    exact congrArg (· * Z.deg z) (f.deg_eq _ _ h)⟩
  tensorHom f g := ⟨fun p q => f.rel p.1 q.1 ∧ g.rel p.2 q.2, by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨h1, h2⟩
    exact congrArg₂ (· * ·) (f.deg_eq _ _ h1) (g.deg_eq _ _ h2)⟩
  tensorUnit := unitObj
  associator X Y Z := graphIso (X := tensorObj' (tensorObj' X Y) Z)
    (Y := tensorObj' X (tensorObj' Y Z)) (fun p => (p.1.1, (p.1.2, p.2)))
    (fun p => ((p.1, p.2.1), p.2.2))
    (fun p => (mul_assoc (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2)).symm) (fun _ => rfl)
    (fun _ => rfl)
  leftUnitor X := graphIso (X := tensorObj' unitObj X) (fun p => p.2) (fun x => (PUnit.unit, x))
    (fun p => (one_mul (X.deg p.2)).symm) (fun _ => rfl) (fun _ => rfl)
  rightUnitor X := graphIso (X := tensorObj' X unitObj) (fun p => p.1) (fun x => (x, PUnit.unit))
    (fun p => (mul_one (X.deg p.1)).symm) (fun _ => rfl) (fun _ => rfl)

theorem whiskerRight_graph {X Y : GrObj G} (φ : X → Y) (hφ : ∀ x, Y.deg (φ x) = X.deg x)
    (Z : GrObj G) :
    graph φ hφ ▷ Z = graph (X := tensorObj' X Z) (Y := tensorObj' Y Z) (fun p => (φ p.1, p.2))
      fun p => congrArg (· * Z.deg p.2) (hφ p.1) :=
  hom_ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; cases h; exact ⟨rfl, rfl⟩

theorem whiskerLeft_graph (Z : GrObj G) {X Y : GrObj G} (φ : X → Y)
    (hφ : ∀ x, Y.deg (φ x) = X.deg x) :
    Z ◁ graph φ hφ = graph (X := tensorObj' Z X) (Y := tensorObj' Z Y) (fun p => (p.1, φ p.2))
      fun p => congrArg (Z.deg p.1 * ·) (hφ p.2) :=
  hom_ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; cases h; exact ⟨rfl, rfl⟩

instance grMonoidal : MonoidalCategory (GrObj G) where
  tensorHom_def _ _ := hom_ext fun ⟨_, _⟩ ⟨b, _⟩ => by
    constructor
    · rintro ⟨hf, hg⟩; exact ⟨(b, _), ⟨hf, rfl⟩, rfl, hg⟩
    · rintro ⟨⟨_, _⟩, ⟨hf, rfl⟩, rfl, hg⟩; exact ⟨hf, hg⟩
  id_tensorHom_id _ _ := hom_ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; cases h; exact ⟨rfl, rfl⟩
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    constructor
    · rintro ⟨⟨_, _⟩, ⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨_, h1, h3⟩, ⟨_, h2, h4⟩⟩
    · rintro ⟨⟨_, h1, h3⟩, ⟨_, h2, h4⟩⟩; exact ⟨(_, _), ⟨h1, h2⟩, h3, h4⟩
  whiskerLeft_id _ _ := hom_ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; cases h; exact ⟨rfl, rfl⟩
  id_whiskerRight _ _ := hom_ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; cases h; exact ⟨rfl, rfl⟩
  associator_naturality _ _ _ := hom_ext fun ⟨⟨_, _⟩, _⟩ ⟨_, _, _⟩ => by
    constructor
    · rintro ⟨⟨⟨_, _⟩, _⟩, ⟨⟨h1, h2⟩, h3⟩, h⟩; cases h; exact ⟨_, rfl, h1, h2, h3⟩
    · rintro ⟨_, rfl, h1, h2, h3⟩; exact ⟨((_, _), _), ⟨⟨h1, h2⟩, h3⟩, rfl⟩
  leftUnitor_naturality _ := hom_ext fun ⟨⟨⟩, _⟩ _ => by
    constructor
    · rintro ⟨⟨⟨⟩, _⟩, ⟨_, h⟩, rfl⟩; exact ⟨_, rfl, h⟩
    · rintro ⟨_, rfl, h⟩; exact ⟨(PUnit.unit, _), ⟨rfl, h⟩, rfl⟩
  rightUnitor_naturality _ := hom_ext fun ⟨_, ⟨⟩⟩ _ => by
    constructor
    · rintro ⟨⟨_, ⟨⟩⟩, ⟨h, _⟩, rfl⟩; exact ⟨_, rfl, h⟩
    · rintro ⟨_, rfl, h⟩; exact ⟨(_, PUnit.unit), ⟨h, rfl⟩, rfl⟩
  pentagon _ _ _ _ := hom_ext fun ⟨⟨⟨w, x⟩, y⟩, z⟩ ⟨w', x', y', z'⟩ => by
    constructor
    · rintro ⟨⟨⟨a1, a2, a3⟩, a4⟩, ⟨h1, h2⟩, ⟨b1, ⟨b2, b3⟩, b4⟩, h3, h4, h5⟩
      change (w, x, y) = (a1, a2, a3) at h1
      change (a1, (a2, a3), a4) = (b1, (b2, b3), b4) at h3
      change (b2, b3, b4) = (x', y', z') at h5
      cases h1; cases h2; cases h3; cases h4; cases h5
      exact ⟨((w, x), (y, z)), rfl, rfl⟩
    · rintro ⟨⟨⟨c1, c2⟩, c3, c4⟩, h1, h2⟩
      change ((w, x), (y, z)) = ((c1, c2), (c3, c4)) at h1
      change (c1, c2, c3, c4) = (w', x', y', z') at h2
      cases h1; cases h2
      exact ⟨((w, (x, y)), z), ⟨rfl, rfl⟩, (w, ((x, y), z)), rfl, rfl, rfl⟩
  triangle X Y := by
    change graph _ ?_ ≫ X ◁ graph _ ?_ = graph _ ?_ ▷ Y
    · rw [whiskerRight_graph, whiskerLeft_graph]
      exact hom_ext fun ⟨⟨_, ⟨⟩⟩, _⟩ _ =>
        ⟨by rintro ⟨_, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨_, rfl, rfl⟩⟩
    · exact fun _ => (mul_assoc _ _ _).symm
    · exact fun _ => (one_mul _).symm
    · exact fun _ => (mul_one _).symm

def grTrR (X : GrObj G) {A B : GrObj G} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  ⟨fun a b => ∃ x, f.rel (a, x) (b, x), by
    rintro a b ⟨x, h⟩
    exact mul_right_cancel (f.deg_eq _ _ h)⟩

def grTrL (X : GrObj G) {A B : GrObj G} (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  ⟨fun a b => ∃ x, f.rel (x, a) (x, b), by
    rintro a b ⟨x, h⟩
    exact mul_left_cancel (f.deg_eq _ _ h)⟩

variable (G) in
def grRightTrace : RightTrace (GrObj G) where
  trace := grTrR
  tightening _ _ _ _ _ _ _ _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨_, ⟨_, _⟩, ⟨ha, rfl⟩, ⟨_, _⟩, hf, hg, rfl⟩
      exact ⟨_, ha, _, ⟨_, hf⟩, hg⟩
    · rintro ⟨_, ha, _, ⟨x, hf⟩, hg⟩
      exact ⟨x, (_, x), ⟨ha, rfl⟩, (_, x), hf, hg, rfl⟩
  sliding _ _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨_, ⟨_, _⟩, ⟨rfl, hg⟩, hf⟩
      exact ⟨_, (_, _), hf, rfl, hg⟩
    · rintro ⟨_, ⟨_, _⟩, hf, rfl, hg⟩
      exact ⟨_, (_, _), ⟨rfl, hg⟩, hf⟩
  vanishing_unit _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨⟨⟩, hf⟩
      exact ⟨_, rfl, _, hf, rfl⟩
    · rintro ⟨_, rfl, ⟨_, ⟨⟩⟩, hf, rfl⟩
      exact ⟨_, hf⟩
  vanishing_tensor _ _ _ _ _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨⟨_, _⟩, hf⟩
      exact ⟨_, _, _, rfl, _, hf, rfl⟩
    · rintro ⟨_, _, _, rfl, ⟨_, _, _⟩, hf, h⟩
      cases h
      exact ⟨_, hf⟩
  strength _ _ _ _ _ _ _ := hom_ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    constructor
    · rintro ⟨_, _, rfl, ⟨_, _, _⟩, ⟨hg, hf⟩, h⟩
      cases h
      exact ⟨hg, _, hf⟩
    · rintro ⟨hg, x, hf⟩
      exact ⟨x, _, rfl, (_, _, x), ⟨hg, hf⟩, rfl⟩

variable (G) in
def grLeftTrace : LeftTrace (GrObj G) where
  trace := grTrL
  tightening _ _ _ _ _ _ _ _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨_, ⟨_, _⟩, ⟨rfl, ha⟩, ⟨_, _⟩, hf, rfl, hg⟩
      exact ⟨_, ha, _, ⟨_, hf⟩, hg⟩
    · rintro ⟨_, ha, _, ⟨x, hf⟩, hg⟩
      exact ⟨x, (x, _), ⟨rfl, ha⟩, (x, _), hf, rfl, hg⟩
  sliding _ _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨_, ⟨_, _⟩, ⟨hg, rfl⟩, hf⟩
      exact ⟨_, (_, _), hf, hg, rfl⟩
    · rintro ⟨_, ⟨_, _⟩, hf, hg, rfl⟩
      exact ⟨_, (_, _), ⟨hg, rfl⟩, hf⟩
  vanishing_unit _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨⟨⟩, hf⟩
      exact ⟨_, rfl, _, hf, rfl⟩
    · rintro ⟨_, rfl, ⟨⟨⟩, _⟩, hf, rfl⟩
      exact ⟨_, hf⟩
  vanishing_tensor _ _ _ _ _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨⟨_, _⟩, hf⟩
      exact ⟨_, _, _, rfl, _, hf, rfl⟩
    · rintro ⟨_, _, _, rfl, ⟨⟨_, _⟩, _⟩, hf, h⟩
      cases h
      exact ⟨_, hf⟩
  strength _ _ _ _ _ _ _ := hom_ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    constructor
    · rintro ⟨_, _, rfl, ⟨⟨_, _⟩, _⟩, ⟨hf, hg⟩, h⟩
      cases h
      exact ⟨⟨_, hf⟩, hg⟩
    · rintro ⟨⟨x, hf⟩, hg⟩
      exact ⟨x, _, rfl, ((x, _), _), ⟨hf, hg⟩, rfl⟩

variable (G) in
def grPlanarTrace : PlanarTrace (GrObj G) where
  right := grRightTrace G
  left := grLeftTrace G
  interchange _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨_, _, hf⟩
      exact ⟨_, _, _, rfl, _, hf, rfl⟩
    · rintro ⟨_, _, _, rfl, ⟨_, _, _⟩, hf, h⟩
      cases h
      exact ⟨_, _, hf⟩
  left_pivoting _ := hom_ext fun ⟨⟩ ⟨b, a⟩ => by
    constructor
    · rintro ⟨b0, r, h1, ⟨r', ⟨⟩⟩, h2, ⟨b', a', b''⟩, ⟨h3, hf⟩, h4⟩
      change b0 = r at h1
      change (r, PUnit.unit) = (r', PUnit.unit) at h2
      change ((b', a'), b'') = ((b, a), b0) at h4
      cases h1; cases h2; cases h3; cases h4
      exact ⟨a, a, rfl, (PUnit.unit, a), rfl, ((a, b), a), ⟨hf, rfl⟩, rfl⟩
    · rintro ⟨a0, r, h1, ⟨⟨⟩, r'⟩, h2, ⟨⟨a', b'⟩, a''⟩, ⟨hf, h3⟩, h4⟩
      change a0 = r at h1
      change (PUnit.unit, r) = (PUnit.unit, r') at h2
      change (a', b', a'') = (a0, b, a) at h4
      cases h1; cases h2; cases h3; cases h4
      exact ⟨b, b, rfl, (b, PUnit.unit), rfl, (b, (a, b)), ⟨rfl, hf⟩, rfl⟩
  right_pivoting _ := hom_ext fun ⟨b, a⟩ ⟨⟩ => by
    constructor
    · rintro ⟨b0, ⟨b', a', b''⟩, h1, ⟨b''', ⟨⟩⟩, ⟨h2, hf⟩, t, h3, h4⟩
      change (b, a, b0) = (b', a', b'') at h1
      change b''' = t at h3
      change (PUnit.unit, t) = (PUnit.unit, b0) at h4
      cases h1; cases h2; cases h3; cases h4
      exact ⟨a, ((a, b), a), rfl, (PUnit.unit, a), ⟨hf, rfl⟩, a, rfl, rfl⟩
    · rintro ⟨a0, ⟨⟨a', b'⟩, a''⟩, h1, ⟨⟨⟩, a'''⟩, ⟨hf, h2⟩, t, h3, h4⟩
      change ((a0, b), a) = ((a', b'), a'') at h1
      change a''' = t at h3
      change (t, PUnit.unit) = (a0, PUnit.unit) at h4
      cases h1; cases h2; cases h3; cases h4
      exact ⟨b, (b, (a, b)), rfl, (b, PUnit.unit), ⟨rfl, hf⟩, b, rfl, rfl⟩

variable (G) in
theorem grIsSpacial : IsSpacial (GrObj G) where
  slide _ _ := hom_ext fun _ _ => by
    constructor
    · rintro ⟨_, rfl, ⟨_, ⟨⟩⟩, ⟨rfl, hh⟩, rfl⟩
      exact ⟨_, rfl, (PUnit.unit, _), ⟨hh, rfl⟩, rfl⟩
    · rintro ⟨_, rfl, ⟨⟨⟩, _⟩, ⟨hh, rfl⟩, rfl⟩
      exact ⟨_, rfl, (_, PUnit.unit), ⟨rfl, hh⟩, rfl⟩

def scalar (p : Prop) : 𝟙_ (GrObj G) ⟶ 𝟙_ (GrObj G) := ⟨fun _ _ => p, fun _ _ _ => rfl⟩

theorem grLeftTrace_endo {A : GrObj G} (f : A ⟶ A) :
    (grLeftTrace G).trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv) = scalar (∃ a, f.rel a a) :=
  hom_ext fun ⟨⟩ ⟨⟩ => by
    constructor
    · rintro ⟨_, _, rfl, _, hf, h⟩
      cases h
      exact ⟨_, hf⟩
    · rintro ⟨a, hf⟩
      exact ⟨a, _, rfl, _, hf, rfl⟩

theorem grRightTrace_endo {A : GrObj G} (f : A ⟶ A) :
    (grRightTrace G).trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv) = scalar (∃ a, f.rel a a) :=
  hom_ext fun ⟨⟩ ⟨⟩ => by
    constructor
    · rintro ⟨_, _, rfl, _, hf, h⟩
      cases h
      exact ⟨_, hf⟩
    · rintro ⟨a, hf⟩
      exact ⟨a, _, rfl, _, hf, rfl⟩

variable (G) in
def grSpacialTrace : SpacialTrace (GrObj G) where
  toPlanarTrace := grPlanarTrace G
  spacial := grIsSpacial G
  spherical f := (grLeftTrace_endo f).trans (grRightTrace_endo f).symm

theorem eq_scalar (s : 𝟙_ (GrObj G) ⟶ 𝟙_ (GrObj G)) :
    s = scalar (s.rel PUnit.unit PUnit.unit) :=
  hom_ext fun ⟨⟩ ⟨⟩ => Iff.rfl

def delta (g : G) : GrObj G := ⟨PUnit, fun _ => g⟩

theorem exists_deg_eq_of_iso {X Y : GrObj G} (e : X ≅ Y) (x : X) :
    ∃ y : Y, Y.deg y = X.deg x := by
  have h : (e.hom ≫ e.inv).rel x x := by
    rw [e.hom_inv_id]
    exact rfl
  obtain ⟨y, hy, _⟩ := h
  exact ⟨y, (e.hom.deg_eq _ _ hy).symm⟩

theorem isEmpty_iso_delta {g h : G} (hgh : g * h ≠ h * g) :
    IsEmpty (delta g ⊗ delta h ≅ delta h ⊗ delta g) :=
  ⟨fun e => by
    obtain ⟨_, hy⟩ := exists_deg_eq_of_iso e (PUnit.unit, PUnit.unit)
    exact hgh hy.symm⟩

theorem swap_mul_swap_ne :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

theorem isEmpty_braided : IsEmpty (BraidedCategory (GrObj (Equiv.Perm (Fin 3)))) :=
  ⟨fun B => (isEmpty_iso_delta swap_mul_swap_ne).false
    (@BraidedCategory.braiding _ _ _ B (delta (Equiv.swap 0 1)) (delta (Equiv.swap 1 2)))⟩

def permRightTrace : RightTrace (GrObj (Equiv.Perm (Fin 3))) := grRightTrace _

def permLeftTrace : LeftTrace (GrObj (Equiv.Perm (Fin 3))) := grLeftTrace _

def permPlanarTrace : PlanarTrace (GrObj (Equiv.Perm (Fin 3))) := grPlanarTrace _

def permSpacialTrace : SpacialTrace (GrObj (Equiv.Perm (Fin 3))) := grSpacialTrace _

theorem permSpacialTrace_spherical {A : GrObj (Equiv.Perm (Fin 3))} (f : A ⟶ A) :
    permSpacialTrace.left.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv) = scalar (∃ a, f.rel a a) ∧
      permSpacialTrace.right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv) = scalar (∃ a, f.rel a a) :=
  ⟨grLeftTrace_endo f, grRightTrace_endo f⟩

def twoPt : GrObj G := ⟨Bool, fun _ => 1⟩

def flipHom : (twoPt : GrObj G) ⟶ twoPt := ⟨fun a b => b = !a, fun _ _ _ => rfl⟩

theorem isEmpty_iso_twoPt_tensor (Y : GrObj G) : IsEmpty ((twoPt : GrObj G) ⊗ Y ≅ 𝟙_ _) :=
  ⟨fun e => by
    have h1 : (e.inv ≫ e.hom).rel PUnit.unit PUnit.unit := by
      rw [e.inv_hom_id]
      exact rfl
    obtain ⟨⟨b, y⟩, _, hh⟩ := h1
    have h2 : (e.hom ≫ e.inv).rel (!b, y) (!b, y) := by
      rw [e.hom_inv_id]
      exact rfl
    obtain ⟨⟨⟩, _, hi⟩ := h2
    have h3 : (e.hom ≫ e.inv).rel (b, y) (!b, y) := ⟨PUnit.unit, hh, hi⟩
    rw [e.hom_inv_id] at h3
    cases b <;> cases congrArg Prod.fst h3⟩

theorem not_isIso_scalar_false : ¬IsIso (scalar (G := G) False) := fun ⟨⟨g, hg, _⟩⟩ => by
  have h : (scalar False ≫ g).rel PUnit.unit PUnit.unit := by
    rw [hg]
    exact rfl
  obtain ⟨_, hF, _⟩ := h
  exact hF

theorem sign_isIso {X : CharModel ℤˣ ℤˣ} (f : X ⟶ X) : IsIso f :=
  ⟨⟨homOf (sc f)⁻¹ X, sc_ext (by simp only [sc_comp, sc_homOf, inv_mul_cancel, sc_id]),
    sc_ext (by simp only [sc_comp, sc_homOf, mul_inv_cancel, sc_id])⟩⟩

theorem permSpacialTrace_separation :
    permSpacialTrace.right.trace twoPt ((λ_ _).hom ≫ 𝟙 twoPt ≫ (λ_ _).inv) = 𝟙 (𝟙_ _) ∧
      (∀ Y : GrObj (Equiv.Perm (Fin 3)), IsEmpty (twoPt ⊗ Y ≅ 𝟙_ _)) ∧
      (flipHom : twoPt (G := Equiv.Perm (Fin 3)) ⟶ twoPt).rel true false ∧
      permSpacialTrace.right.trace twoPt ((λ_ _).hom ≫ flipHom ≫ (λ_ _).inv) = scalar False ∧
      ¬IsIso (scalar (G := Equiv.Perm (Fin 3)) False) ∧
      ∀ (A : CharModel ℤˣ ℤˣ) (f : A ⟶ A),
        IsIso (signSpacialTrace.right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv)) :=
  ⟨(grRightTrace_endo _).trans (hom_ext fun ⟨⟩ ⟨⟩ => ⟨fun _ => rfl, fun _ => ⟨true, rfl⟩⟩),
    isEmpty_iso_twoPt_tensor, rfl,
    (grRightTrace_endo _).trans (hom_ext fun ⟨⟩ ⟨⟩ =>
      ⟨fun ⟨a, h⟩ => (by cases a <;> cases h), False.elim⟩),
    not_isIso_scalar_false, fun _ _ => sign_isIso _⟩

section Product

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

def prodRightTrace (T : RightTrace C) (T' : RightTrace D) : RightTrace (C × D) where
  trace X _ _ f := (T.trace X.1 f.1, T'.trace X.2 f.2)
  tightening X _ _ _ _ h f g :=
    Prod.hom_ext (T.tightening X.1 h.1 f.1 g.1) (T'.tightening X.2 h.2 f.2 g.2)
  sliding f g := Prod.hom_ext (T.sliding f.1 g.1) (T'.sliding f.2 g.2)
  vanishing_unit f := Prod.hom_ext (T.vanishing_unit f.1) (T'.vanishing_unit f.2)
  vanishing_tensor X Y _ _ f :=
    Prod.hom_ext (T.vanishing_tensor X.1 Y.1 f.1) (T'.vanishing_tensor X.2 Y.2 f.2)
  strength X _ _ _ _ g f := Prod.hom_ext (T.strength X.1 g.1 f.1) (T'.strength X.2 g.2 f.2)

def prodLeftTrace (T : LeftTrace C) (T' : LeftTrace D) : LeftTrace (C × D) where
  trace X _ _ f := (T.trace X.1 f.1, T'.trace X.2 f.2)
  tightening X _ _ _ _ h f g :=
    Prod.hom_ext (T.tightening X.1 h.1 f.1 g.1) (T'.tightening X.2 h.2 f.2 g.2)
  sliding f g := Prod.hom_ext (T.sliding f.1 g.1) (T'.sliding f.2 g.2)
  vanishing_unit f := Prod.hom_ext (T.vanishing_unit f.1) (T'.vanishing_unit f.2)
  vanishing_tensor X Y _ _ f :=
    Prod.hom_ext (T.vanishing_tensor X.1 Y.1 f.1) (T'.vanishing_tensor X.2 Y.2 f.2)
  strength X _ _ _ _ f g := Prod.hom_ext (T.strength X.1 f.1 g.1) (T'.strength X.2 f.2 g.2)

def prodPlanarTrace (P : PlanarTrace C) (P' : PlanarTrace D) : PlanarTrace (C × D) where
  right := prodRightTrace P.right P'.right
  left := prodLeftTrace P.left P'.left
  interchange f := Prod.hom_ext (P.interchange f.1) (P'.interchange f.2)
  left_pivoting f := Prod.hom_ext (P.left_pivoting f.1) (P'.left_pivoting f.2)
  right_pivoting f := Prod.hom_ext (P.right_pivoting f.1) (P'.right_pivoting f.2)

theorem prodIsSpacial (h : IsSpacial C) (h' : IsSpacial D) : IsSpacial (C × D) where
  slide A s := Prod.hom_ext (h.slide A.1 s.1) (h'.slide A.2 s.2)

def prodSpacialTrace (S : SpacialTrace C) (S' : SpacialTrace D) : SpacialTrace (C × D) where
  toPlanarTrace := prodPlanarTrace S.toPlanarTrace S'.toPlanarTrace
  spacial := prodIsSpacial S.spacial S'.spacial
  spherical f := Prod.hom_ext (S.spherical f.1) (S'.spherical f.2)

end Product

def thickSpacialTrace :
    SpacialTrace (GrObj (Equiv.Perm (Fin 3)) × GrObj (Equiv.Perm (Fin 3))) :=
  prodSpacialTrace permSpacialTrace permSpacialTrace

theorem isEmpty_braided_thick :
    IsEmpty (BraidedCategory (GrObj (Equiv.Perm (Fin 3)) × GrObj (Equiv.Perm (Fin 3)))) :=
  ⟨fun B => (isEmpty_iso_delta swap_mul_swap_ne).false
    ((CategoryTheory.Prod.fst _ _).mapIso (@BraidedCategory.braiding _ _ _ B
      (delta (Equiv.swap 0 1), delta (Equiv.swap 0 1))
      (delta (Equiv.swap 1 2), delta (Equiv.swap 1 2))))⟩

theorem thick_scalars :
    (∀ s : 𝟙_ (GrObj (Equiv.Perm (Fin 3)) × GrObj (Equiv.Perm (Fin 3))) ⟶ 𝟙_ _,
      s = (scalar (s.1.rel PUnit.unit PUnit.unit), scalar (s.2.rel PUnit.unit PUnit.unit))) ∧
      ∀ p q p' q' : Bool,
        ((scalar (p = true), scalar (q = true)) :
            𝟙_ (GrObj (Equiv.Perm (Fin 3)) × GrObj (Equiv.Perm (Fin 3))) ⟶ 𝟙_ _) =
          (scalar (p' = true), scalar (q' = true)) → p = p' ∧ q = q' := by
  refine ⟨fun s => Prod.hom_ext (eq_scalar s.1) (eq_scalar s.2), fun p q p' q' h => ?_⟩
  have h1 := congrArg (fun s => s.1.rel PUnit.unit PUnit.unit) h
  have h2 := congrArg (fun s => s.2.rel PUnit.unit PUnit.unit) h
  exact ⟨Bool.eq_iff_iff.mpr (Iff.of_eq h1), Bool.eq_iff_iff.mpr (Iff.of_eq h2)⟩

theorem thickSpacialTrace_spherical {A : GrObj (Equiv.Perm (Fin 3)) × GrObj (Equiv.Perm (Fin 3))}
    (f : A ⟶ A) :
    thickSpacialTrace.left.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv) =
        (scalar (∃ a, f.1.rel a a), scalar (∃ b, f.2.rel b b)) ∧
      thickSpacialTrace.right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv) =
        (scalar (∃ a, f.1.rel a a), scalar (∃ b, f.2.rel b b)) :=
  ⟨Prod.hom_ext (grLeftTrace_endo f.1) (grLeftTrace_endo f.2),
    Prod.hom_ext (grRightTrace_endo f.1) (grRightTrace_endo f.2)⟩

end TracedSpacialGraded
