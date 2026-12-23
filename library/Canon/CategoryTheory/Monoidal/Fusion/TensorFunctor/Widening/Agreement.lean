import Canon.CategoryTheory.Monoidal.Fusion.TensorFunctor
import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.CategoryTheory.Preadditive.Schur

noncomputable section

universe w w₁ v u

namespace CategoryTheory

open MonoidalCategory Limits

namespace SemisimpleHull

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

variable (C) in
def IsSemisimple : Prop :=
  ∀ X : C, ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)

theorem retract_i_ne_zero {Z X : C} [Simple Z] (r : Retract Z X) : r.i ≠ 0 := fun h =>
  id_nonzero Z (by rw [← r.retract, h, zero_comp])

theorem exists_comp_π_ne_zero {n : ℕ} {S : Fin n → C} {A : C} {f : A ⟶ ⨁ S} (hf : f ≠ 0) :
    ∃ i, f ≫ biproduct.π S i ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (biproduct.hom_ext _ _ fun i => by rw [h i, zero_comp])

theorem retract_of_ne_zero (hss : IsSemisimple C) {A X : C} [Simple A] {f : A ⟶ X}
    (hf : f ≠ 0) : Nonempty (Retract A X) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := hss X
  have h : f ≫ e.hom ≠ 0 := fun h => hf (by simpa using congrArg (· ≫ e.inv) h)
  obtain ⟨i, hi⟩ := exists_comp_π_ne_zero h
  have := hS i
  have := isIso_of_hom_simple hi
  exact ⟨{ i := f
           r := e.hom ≫ biproduct.π S i ≫ inv ((f ≫ e.hom) ≫ biproduct.π S i)
           retract := by rw [← Category.assoc, ← Category.assoc, IsIso.hom_inv_id] }⟩

theorem simpleClass_ext {Z Z' : SimpleClass C} (e : Z.1.out ≅ Z'.1.out) : Z = Z' :=
  Subtype.ext (_root_.Quotient.out_equiv_out.mp ⟨e⟩)

theorem exists_simpleClass_iso (X : C) [Simple X] :
    ∃ Z : SimpleClass C, Nonempty (X ≅ Z.1.out) :=
  ⟨⟨_root_.Quotient.mk _ X,
      Simple.of_iso (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) X).some⟩,
    ⟨(_root_.Quotient.mk_out (s := isIsomorphicSetoid C) X).some.symm⟩⟩

theorem hull_iff (hss : IsSemisimple C) (P : SimpleClass C → Prop) (W : C) :
    (∀ Z : SimpleClass C, Nonempty (Retract Z.1.out W) → P Z) ↔
      ∃ (n : ℕ) (S : Fin n → C),
        (∀ i, ∃ Z : SimpleClass C, Nonempty (S i ≅ Z.1.out) ∧ P Z) ∧ Nonempty (W ≅ ⨁ S) := by
  constructor
  · intro h
    obtain ⟨n, S, hS, ⟨e⟩⟩ := hss W
    refine ⟨n, S, fun i => ?_, ⟨e⟩⟩
    have := hS i
    obtain ⟨Z, ⟨eZ⟩⟩ := exists_simpleClass_iso (S i)
    exact ⟨Z, ⟨eZ⟩, h Z ⟨{ i := eZ.inv ≫ biproduct.ι S i ≫ e.inv
                           r := e.hom ≫ biproduct.π S i ≫ eZ.hom
                           retract := by simp }⟩⟩
  · rintro ⟨n, S, hS, ⟨e⟩⟩ Z ⟨r⟩
    have := Z.2
    have h : r.i ≫ e.hom ≠ 0 := fun h =>
      retract_i_ne_zero r (by simpa using congrArg (· ≫ e.inv) h)
    obtain ⟨i, hi⟩ := exists_comp_π_ne_zero h
    obtain ⟨Z', ⟨eZ'⟩, hZ'⟩ := hS i
    have := Z'.2
    have : Simple (S i) := Simple.of_iso eZ'
    have := isIso_of_hom_simple hi
    rw [simpleClass_ext (asIso ((r.i ≫ e.hom) ≫ biproduct.π S i) ≪≫ eZ')]
    exact hZ'

theorem hull_isStableUnderRetracts (P : SimpleClass C → Prop) :
    ObjectProperty.IsStableUnderRetracts
      (fun W : C => ∀ Z : SimpleClass C, Nonempty (Retract Z.1.out W) → P Z) where
  of_retract e h Z := fun ⟨r⟩ => h Z ⟨r.trans e⟩

theorem hull_isClosedUnderLimitsOfShape (hss : IsSemisimple C) (P : SimpleClass C → Prop)
    (J : Type*) [Category J] :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (fun W : C => ∀ Z : SimpleClass C, Nonempty (Retract Z.1.out W) → P Z) J where
  limitsOfShape_le := by
    rintro X ⟨p⟩ Z ⟨r⟩
    have := Z.2
    have : ∃ j, r.i ≫ p.π.app j ≠ 0 := by
      by_contra h
      push Not at h
      exact retract_i_ne_zero r (p.isLimit.hom_ext fun j => by simpa using h j)
    obtain ⟨j, hj⟩ := this
    obtain ⟨r'⟩ := retract_of_ne_zero hss hj
    exact p.prop_diag_obj j Z ⟨r'⟩

variable [MonoidalCategory C] [MonoidalPreadditive C]

theorem hull_tensor (hss : IsSemisimple C) (P : SimpleClass C → Prop)
    (hP : ∀ X Y Z : SimpleClass C, P X → P Y →
      Nonempty (Retract Z.1.out (X.1.out ⊗ Y.1.out)) → P Z) {W W' : C}
    (hW : ∀ Z : SimpleClass C, Nonempty (Retract Z.1.out W) → P Z)
    (hW' : ∀ Z : SimpleClass C, Nonempty (Retract Z.1.out W') → P Z) :
    ∀ Z : SimpleClass C, Nonempty (Retract Z.1.out (W ⊗ W')) → P Z := by
  rintro Z ⟨r⟩
  have := Z.2
  obtain ⟨n, S, hS, ⟨e⟩⟩ := hss W
  obtain ⟨m, T, hT, ⟨e'⟩⟩ := hss W'
  have hg : r.i ≫ (e.hom ⊗ₘ e'.hom) ≠ 0 := fun h =>
    retract_i_ne_zero r (by simpa using congrArg (· ≫ (e.inv ⊗ₘ e'.inv)) h)
  have : ∃ i j, (r.i ≫ (e.hom ⊗ₘ e'.hom)) ≫ (biproduct.π S i ⊗ₘ biproduct.π T j) ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    have htot : 𝟙 ((⨁ S) ⊗ (⨁ T)) = ∑ i, ∑ j,
        (biproduct.π S i ⊗ₘ biproduct.π T j) ≫ (biproduct.ι S i ⊗ₘ biproduct.ι T j) := by
      rw [← id_tensorHom_id, ← biproduct.total (f := S), ← biproduct.total (f := T), sum_tensor]
      simp only [tensor_sum, tensorHom_comp_tensorHom]
    rw [← Category.comp_id (r.i ≫ _), htot]
    simp only [Preadditive.comp_sum, ← Category.assoc, h, zero_comp, Finset.sum_const_zero]
  obtain ⟨i, j, hij⟩ := this
  obtain ⟨r'⟩ := retract_of_ne_zero hss hij
  have := hS i
  have := hT j
  obtain ⟨X, ⟨eX⟩⟩ := exists_simpleClass_iso (S i)
  obtain ⟨Y, ⟨eY⟩⟩ := exists_simpleClass_iso (T j)
  have hX : P X := hW X ⟨{ i := eX.inv ≫ biproduct.ι S i ≫ e.inv
                           r := e.hom ≫ biproduct.π S i ≫ eX.hom
                           retract := by simp }⟩
  have hY : P Y := hW' Y ⟨{ i := eY.inv ≫ biproduct.ι T j ≫ e'.inv
                            r := e'.hom ≫ biproduct.π T j ≫ eY.hom
                            retract := by simp }⟩
  exact hP X Y Z hX hY ⟨r'.trans (Retract.ofIso (tensorIso eX eY))⟩

omit [MonoidalPreadditive C] in
theorem retract_unit (k : Type w) [Field k] [Linear k C]
    (hk : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) {A : C} (r : Retract A (𝟙_ C)) :
    IsZero A ∨ Nonempty (A ≅ 𝟙_ C) := by
  by_cases hA : IsZero A
  · exact Or.inl hA
  right
  have hi0 : r.i ≠ 0 := fun h => hA (by rw [IsZero.iff_id_eq_zero, ← r.retract, h, zero_comp])
  have hid : 𝟙 (𝟙_ C) ≠ 0 := fun h => hi0 (by rw [← Category.comp_id r.i, h, comp_zero])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (𝟙_ C)) hid).mp hk (r.r ≫ r.i)
  have h1 : r.i = c • r.i := by
    calc r.i = r.i ≫ (r.r ≫ r.i) := by simp
      _ = c • r.i := by rw [← hc, Linear.comp_smul, Category.comp_id]
  have hc1 : c = 1 := by
    have : (c - 1) • r.i = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hi0
  exact ⟨{ hom := r.i, inv := r.r, hom_inv_id := r.retract
           inv_hom_id := by rw [← hc, hc1, one_smul] }⟩

omit [MonoidalPreadditive C] in
theorem simple_unit (k : Type w) [Field k] [Linear k C]
    (hk : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) (hss : IsSemisimple C) : Simple (𝟙_ C) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := hss (𝟙_ C)
  cases n with
  | zero =>
    exfalso
    have h0 : e.hom = 0 := biproduct.hom_ext _ _ fun i => Fin.elim0 i
    have : Subsingleton (𝟙_ C ⟶ 𝟙_ C) := ⟨fun a b => by
      rw [← Category.comp_id a, ← Category.comp_id b, ← e.hom_inv_id, h0]
      simp⟩
    rw [Module.finrank_zero_of_subsingleton] at hk
    exact zero_ne_one hk
  | succ n =>
    have := hS 0
    rcases retract_unit k hk ⟨biproduct.ι S 0 ≫ e.inv, e.hom ≫ biproduct.π S 0, by simp⟩ with
      h | ⟨⟨f⟩⟩
    · exact absurd h (Simple.not_isZero _)
    · exact Simple.of_iso f.symm

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem retract_of_ne_zero' (hss : IsSemisimple C) {X A : C} [Simple A] {g : X ⟶ A}
    (hg : g ≠ 0) : Nonempty (Retract A X) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := hss X
  have h : e.inv ≫ g ≠ 0 := fun h => hg (by simpa using congrArg (e.hom ≫ ·) h)
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι S i ≫ e.inv ≫ g ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h (biproduct.hom_ext' _ _ fun i => by rw [h' i, comp_zero])
  have := hS i
  have := isIso_of_hom_simple hi
  exact ⟨{ i := inv (biproduct.ι S i ≫ e.inv ≫ g) ≫ biproduct.ι S i ≫ e.inv
           r := g
           retract := by simp only [Category.assoc, IsIso.inv_hom_id] }⟩

theorem exists_ne_zero_of_retract_rightDual {Z W : C} [Simple Z] [HasRightDual W]
    (r : Retract Z (Wᘁ)) : ∃ f : Z ⊗ W ⟶ 𝟙_ C, f ≠ 0 := by
  refine ⟨(tensorRightHomEquiv Z W (Wᘁ) (𝟙_ C)).symm (r.i ≫ (λ_ _).inv), fun h => ?_⟩
  have h' := (tensorRightHomEquiv Z W (Wᘁ) (𝟙_ C)).apply_symm_apply (r.i ≫ (λ_ _).inv)
  have h2 : r.i ≫ (λ_ _).inv = 0 := by
    rw [← h', h]
    simp [tensorRightHomEquiv]
  exact retract_i_ne_zero r (by simpa using congrArg (· ≫ (λ_ _).hom) h2)

theorem exists_ne_zero_of_retract_leftDual {Z W : C} [Simple Z] [HasLeftDual W]
    (r : Retract Z (ᘁW)) : ∃ f : W ⊗ Z ⟶ 𝟙_ C, f ≠ 0 := by
  refine ⟨(tensorLeftHomEquiv Z (ᘁW) W (𝟙_ C)).symm (r.i ≫ (ρ_ _).inv), fun h => ?_⟩
  have h' := (tensorLeftHomEquiv Z (ᘁW) W (𝟙_ C)).apply_symm_apply (r.i ≫ (ρ_ _).inv)
  have h2 : r.i ≫ (ρ_ _).inv = 0 := by
    rw [← h', h]
    simp [tensorLeftHomEquiv]
  exact retract_i_ne_zero r (by simpa using congrArg (· ≫ (ρ_ _).hom) h2)

theorem exists_simple_retract_tensor_right (hss : IsSemisimple C) {X W : C}
    {f : X ⊗ W ⟶ 𝟙_ C} (hf : f ≠ 0) :
    ∃ Y : SimpleClass C, Nonempty (Retract Y.1.out W) ∧ ∃ g : X ⊗ Y.1.out ⟶ 𝟙_ C, g ≠ 0 := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := hss W
  have hf' : X ◁ e.inv ≫ f ≠ 0 := fun h => hf (by simpa using congrArg (X ◁ e.hom ≫ ·) h)
  obtain ⟨i, hi⟩ : ∃ i, X ◁ biproduct.ι S i ≫ X ◁ e.inv ≫ f ≠ 0 := by
    by_contra h
    push Not at h
    apply hf'
    rw [← Category.id_comp (X ◁ e.inv ≫ f), ← whiskerLeft_id, ← biproduct.total (f := S),
      whiskerLeft_sum, Preadditive.sum_comp]
    simp only [whiskerLeft_comp, Category.assoc, h, comp_zero, Finset.sum_const_zero]
  have := hS i
  obtain ⟨Y, ⟨eY⟩⟩ := exists_simpleClass_iso (S i)
  refine ⟨Y, ⟨{ i := eY.inv ≫ biproduct.ι S i ≫ e.inv
                r := e.hom ≫ biproduct.π S i ≫ eY.hom
                retract := by simp }⟩,
    X ◁ eY.inv ≫ X ◁ biproduct.ι S i ≫ X ◁ e.inv ≫ f, fun h => hi ?_⟩
  simpa using congrArg (X ◁ eY.hom ≫ ·) h

theorem exists_simple_retract_tensor_left (hss : IsSemisimple C) {X W : C}
    {f : W ⊗ X ⟶ 𝟙_ C} (hf : f ≠ 0) :
    ∃ Y : SimpleClass C, Nonempty (Retract Y.1.out W) ∧ ∃ g : Y.1.out ⊗ X ⟶ 𝟙_ C, g ≠ 0 := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := hss W
  have hf' : e.inv ▷ X ≫ f ≠ 0 := fun h => hf (by simpa using congrArg (e.hom ▷ X ≫ ·) h)
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι S i ▷ X ≫ e.inv ▷ X ≫ f ≠ 0 := by
    by_contra h
    push Not at h
    apply hf'
    rw [← Category.id_comp (e.inv ▷ X ≫ f), ← id_whiskerRight, ← biproduct.total (f := S),
      sum_whiskerRight, Preadditive.sum_comp]
    simp only [comp_whiskerRight, Category.assoc, h, comp_zero, Finset.sum_const_zero]
  have := hS i
  obtain ⟨Y, ⟨eY⟩⟩ := exists_simpleClass_iso (S i)
  refine ⟨Y, ⟨{ i := eY.inv ≫ biproduct.ι S i ≫ e.inv
                r := e.hom ≫ biproduct.π S i ≫ eY.hom
                retract := by simp }⟩,
    eY.inv ▷ X ≫ biproduct.ι S i ▷ X ≫ e.inv ▷ X ≫ f, fun h => hi ?_⟩
  simpa using congrArg (eY.hom ▷ X ≫ ·) h

end SemisimpleHull

namespace MonoidalCategory

attribute [local instance] Abelian.hasFiniteBiproducts

namespace FusionGrading

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  {G : Type w₁} [Group G] (γ : FusionGrading G C)

def printedComponent (g : G) : ObjectProperty C := fun W =>
  ∃ (n : ℕ) (S : Fin n → C),
    (∀ i, ∃ Z : SimpleClass C, Nonempty (S i ≅ Z.1.out) ∧ γ.deg Z = g) ∧ Nonempty (W ≅ ⨁ S)

def PrintedIsTrivial : Prop := γ.printedComponent 1 = ⊤

section Fusion

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFusionCategory k C]

include k in
theorem isSemisimple_of_isFusionCategory : SemisimpleHull.IsSemisimple C :=
  IsMultifusionCategory.exists_iso_biproduct_simple (k := k)

omit [MonoidalPreadditive C] [RigidCategory C] in
theorem deg_eq_one_of_iso_unit {U : SimpleClass C} (f : U.1.out ≅ 𝟙_ C) : γ.deg U = 1 := by
  have h := γ.deg_mul U U U
    ⟨Retract.ofIso (f ≪≫ (λ_ (𝟙_ C)).symm ≪≫ tensorIso f.symm f.symm)⟩
  simpa using h

end Fusion

end FusionGrading

end MonoidalCategory

section TrivialFusion

variable {C : Type u} [Category.{v} C]

theorem isTrivialFusionCategory_iff_printed [Preadditive C] [MonoidalCategory C] :
    IsTrivialFusionCategory C ↔
      ∃ U : SimpleClass C, Nonempty (U.1.out ≅ 𝟙_ C) ∧ ∀ Z : SimpleClass C, Z = U := by
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨e₁⟩ := _root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)
    refine ⟨⟨_root_.Quotient.mk _ (𝟙_ C), Simple.of_iso e₁⟩, ⟨e₁⟩, fun Z => ?_⟩
    obtain ⟨e⟩ := h _ Z.2
    exact Subtype.ext (_root_.Quotient.out_equiv_out.mp ⟨e ≪≫ e₁.symm⟩)
  · rintro ⟨U, ⟨e⟩, hU⟩
    have := U.2
    refine ⟨Simple.of_iso e.symm, fun X hX => ?_⟩
    obtain ⟨e₁⟩ := _root_.Quotient.mk_out (s := isIsomorphicSetoid C) X
    have hZ := hU ⟨_root_.Quotient.mk _ X, Simple.of_iso e₁⟩
    exact ⟨e₁.symm ≪≫ eqToIso (congrArg (fun W : SimpleClass C => W.1.out) hZ) ≪≫ e⟩

variable [Abelian C] [MonoidalCategory C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]

include k in
theorem isTrivialFusionCategory_iff_subsingleton :
    IsTrivialFusionCategory C ↔ Subsingleton (SimpleClass C) := by
  have hss : SemisimpleHull.IsSemisimple C :=
    IsMultifusionCategory.exists_iso_biproduct_simple (k := k)
  have hk : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := IsFusionCategory.finrank_end_tensorUnit
  have := SemisimpleHull.simple_unit k hk hss
  rw [isTrivialFusionCategory_iff_printed]
  constructor
  · rintro ⟨U, _, hU⟩
    exact ⟨fun a b => (hU a).trans (hU b).symm⟩
  · intro hsub
    obtain ⟨U, ⟨eU⟩⟩ := SemisimpleHull.exists_simpleClass_iso (𝟙_ C)
    exact ⟨U, ⟨eU.symm⟩, fun Z => Subsingleton.elim Z U⟩

end TrivialFusion

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] (k : Type w) [Field k] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

theorem doubleBraidingScalar_spec [IsAlgClosed k] {X Y : C} [Simple (X ⊗ Y)]
    [FiniteDimensional k (X ⊗ Y ⟶ X ⊗ Y)] :
    (β_ X Y).hom ≫ (β_ Y X).hom = (doubleBraidingScalar k X Y : k) • 𝟙 (X ⊗ Y) ∧
      ∀ s : kˣ, (β_ X Y).hom ≫ (β_ Y X).hom = (s : k) • 𝟙 (X ⊗ Y) →
        s = doubleBraidingScalar k X Y := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k ((β_ X Y).hom ≫ (β_ Y X).hom)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h1 : ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ ((β_ Y X).inv ≫ (β_ X Y).inv) = 𝟙 _ := by simp
    rw [← hc, zero_smul, zero_comp] at h1
    exact id_nonzero (X ⊗ Y) h1.symm
  have uniq : ∀ s t : kˣ, (β_ X Y).hom ≫ (β_ Y X).hom = (s : k) • 𝟙 (X ⊗ Y) →
      (β_ X Y).hom ≫ (β_ Y X).hom = (t : k) • 𝟙 (X ⊗ Y) → s = t := fun s t hs ht => by
    by_contra hne
    have hne' : ((s : k) - t) ≠ 0 := sub_ne_zero.2 fun h' => hne (Units.ext h')
    have h0 : ((s : k) - t) • 𝟙 (X ⊗ Y) = 0 := by rw [sub_smul, ← hs, ← ht, sub_self]
    apply id_nonzero (X ⊗ Y)
    rw [← one_smul k (𝟙 (X ⊗ Y)), ← inv_mul_cancel₀ hne', mul_smul, h0, smul_zero]
  have hex : ∃ s : kˣ, (β_ X Y).hom ≫ (β_ Y X).hom = (s : k) • 𝟙 (X ⊗ Y) :=
    ⟨Units.mk0 c hc0, hc.symm⟩
  have hd : (β_ X Y).hom ≫ (β_ Y X).hom = (doubleBraidingScalar k X Y : k) • 𝟙 (X ⊗ Y) := by
    rw [doubleBraidingScalar, dif_pos hex]
    exact hex.choose_spec
  exact ⟨hd, fun s hs => uniq s _ hs hd⟩

end BraidedCategory

end CategoryTheory
