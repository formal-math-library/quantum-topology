import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite


noncomputable section

namespace Canon.Models.GradedMatVec

open CategoryTheory MonoidalCategory PivotalCategory Matrix

structure Obj : Type 1 where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  deg : I → ZMod 2

instance (X : Obj) : Fintype X.I := X.fin

instance (X : Obj) : DecidableEq X.I := X.dec

def sg (d : ZMod 2) : ℚ := if d = 0 then 1 else -1

lemma parity_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma one_ne_zero' : (1 : ZMod 2) ≠ 0 := by decide

lemma add_self (a : ZMod 2) : a + a = 0 := by
  rcases parity_cases a with rfl | rfl
  · rfl
  · decide

lemma sg_zero : sg 0 = 1 := if_pos rfl

lemma sg_one : sg 1 = -1 := if_neg one_ne_zero'

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases parity_cases a with rfl | rfl <;> rcases parity_cases b with rfl | rfl
  · rw [add_zero, sg_zero, one_mul]
  · rw [zero_add, sg_zero, one_mul]
  · rw [add_zero, sg_zero, mul_one]
  · rw [add_self, sg_zero, sg_one, neg_mul_neg, one_mul]

lemma sg_mul_self (a : ZMod 2) : sg a * sg a = 1 := by
  rcases parity_cases a with rfl | rfl
  · rw [sg, if_pos rfl, one_mul]
  · rw [sg, if_neg one_ne_zero', neg_mul_neg, one_mul]

def homSpace (X Y : Obj) : Submodule ℚ (Matrix X.I Y.I ℚ) where
  carrier := {f | ∀ i j, X.deg i ≠ Y.deg j → f i j = 0}
  add_mem' {a b} ha hb i j h := by rw [Matrix.add_apply, ha i j h, hb i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c x hx i j h := by rw [Matrix.smul_apply, hx i j h, smul_zero]

lemma one_mem (X : Obj) : (1 : Matrix X.I X.I ℚ) ∈ homSpace X X := fun i j h => by
  rw [Matrix.one_apply, if_neg fun e => h (congrArg X.deg e)]

lemma mul_mem {X Y Z : Obj} {f : Matrix X.I Y.I ℚ} {g : Matrix Y.I Z.I ℚ} (hf : f ∈ homSpace X Y)
    (hg : g ∈ homSpace Y Z) : f * g ∈ homSpace X Z := fun i k h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases e : X.deg i = Y.deg j
  · rw [hg j k (fun e' => h (e.trans e')), mul_zero]
  · rw [hf i j e, zero_mul]

instance : Category Obj where
  Hom X Y := ↥(homSpace X Y)
  id X := ⟨1, one_mem X⟩
  comp f g := ⟨f.1 * g.1, mul_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.one_mul f.1)
  comp_id f := Subtype.ext (Matrix.mul_one f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.1 g.1 h.1)

def mat {X Y : Obj} (f : X ⟶ Y) : Matrix X.I Y.I ℚ := f.1

lemma hom_ext {X Y : Obj} {f g : X ⟶ Y} (h : ∀ i j, mat f i j = mat g i j) : f = g :=
  Subtype.ext (Matrix.ext h)

lemma mat_eq_zero {X Y : Obj} (f : X ⟶ Y) {i : X.I} {j : Y.I} (h : X.deg i ≠ Y.deg j) :
    mat f i j = 0 :=
  f.2 i j h

@[simp] lemma mat_comp {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (i j) :
    mat (f ≫ g) i j = ∑ y, mat f i y * mat g y j := rfl
@[simp] lemma mat_id (X : Obj) (i j) : mat (𝟙 X) i j = if i = j then 1 else 0 := rfl

def pm {X Y : Obj} (e : X.I ≃ Y.I) (he : ∀ i, Y.deg (e i) = X.deg i) : X ⟶ Y :=
  ⟨fun i j => if e i = j then 1 else 0, fun i j h => by
    show (if e i = j then (1 : ℚ) else 0) = 0
    rw [if_neg fun e' => h (by rw [← e', he])]⟩

def permIso {X Y : Obj} (e : X.I ≃ Y.I) (he : ∀ i, Y.deg (e i) = X.deg i) : X ≅ Y where
  hom := pm e he
  inv := pm e.symm fun j => by rw [← he (e.symm j), Equiv.apply_symm_apply]
  hom_inv_id := hom_ext fun i j => by
    rw [mat_comp, mat_id]; simp only [mat, pm, eq_comm, Equiv.eq_symm_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq]
  inv_hom_id := hom_ext fun i j => by
    rw [mat_comp, mat_id, Finset.sum_eq_single (e.symm i)]
    · simp only [mat, pm, ↓reduceIte, Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero]
    · intro b _ hb
      simp only [mat, pm, Ne.symm hb, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_self]
    · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]

@[simp] lemma mat_permIso_hom {X Y : Obj} (e : X.I ≃ Y.I) (he) (i j) :
    mat (permIso e he).hom i j = if e i = j then 1 else 0 := rfl
@[simp] lemma mat_permIso_inv {X Y : Obj} (e : X.I ≃ Y.I) (he) (i j) :
    mat (permIso e he).inv i j = if e.symm i = j then 1 else 0 := rfl

instance monoidalStruct : MonoidalCategoryStruct Obj where
  tensorObj X Y := ⟨X.I × Y.I, fun p => X.deg p.1 + Y.deg p.2⟩
  whiskerLeft X Y Z f := ⟨fun i j => (if i.1 = j.1 then 1 else 0) * f.1 i.2 j.2, fun i j h => by
    have h' : X.deg i.1 + Y.deg i.2 ≠ X.deg j.1 + Z.deg j.2 := h
    show (if i.1 = j.1 then (1 : ℚ) else 0) * f.1 i.2 j.2 = 0
    by_cases e : i.1 = j.1
    · rw [f.2 i.2 j.2 fun e' => h' (by rw [e, e']), mul_zero]
    · rw [if_neg e, zero_mul]⟩
  whiskerRight {X Y} f Z := ⟨fun i j => f.1 i.1 j.1 * (if i.2 = j.2 then 1 else 0), fun i j h => by
    have h' : X.deg i.1 + Z.deg i.2 ≠ Y.deg j.1 + Z.deg j.2 := h
    show f.1 i.1 j.1 * (if i.2 = j.2 then (1 : ℚ) else 0) = 0
    by_cases e : i.2 = j.2
    · rw [f.2 i.1 j.1 fun e' => h' (by rw [e, e']), zero_mul]
    · rw [if_neg e, mul_zero]⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨fun i j => f.1 i.1 j.1 * g.1 i.2 j.2, fun i j h => by
    have h' : X₁.deg i.1 + X₂.deg i.2 ≠ Y₁.deg j.1 + Y₂.deg j.2 := h
    show f.1 i.1 j.1 * g.1 i.2 j.2 = 0
    by_cases e : X₁.deg i.1 = Y₁.deg j.1
    · rw [g.2 i.2 j.2 fun e' => h' (by rw [e, e']), mul_zero]
    · rw [f.2 i.1 j.1 e, zero_mul]⟩
  tensorUnit := ⟨PUnit, fun _ => 0⟩
  associator X Y Z := permIso (Equiv.prodAssoc X.I Y.I Z.I) fun i => (add_assoc _ _ _).symm
  leftUnitor X := permIso (Equiv.punitProd X.I) fun i => (zero_add _).symm
  rightUnitor X := permIso (Equiv.prodPUnit X.I) fun i => (add_zero _).symm

@[simp] lemma mat_whiskerLeft (X : Obj) {Y Z : Obj} (f : Y ⟶ Z) (i j) :
    mat (X ◁ f) i j = (if i.1 = j.1 then 1 else 0) * mat f i.2 j.2 := rfl
@[simp] lemma mat_whiskerRight {X Y : Obj} (f : X ⟶ Y) (Z : Obj) (i j) :
    mat (f ▷ Z) i j = mat f i.1 j.1 * (if i.2 = j.2 then 1 else 0) := rfl
@[simp] lemma mat_tensorHom {X₁ Y₁ X₂ Y₂ : Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (i j) :
    mat (f ⊗ₘ g) i j = mat f i.1 j.1 * mat g i.2 j.2 := rfl
@[simp] lemma mat_associator_hom (X Y Z : Obj) (i j) :
    mat (α_ X Y Z).hom i j = if (i.1.1, i.1.2, i.2) = j then 1 else 0 := rfl
@[simp] lemma mat_associator_inv (X Y Z : Obj) (i j) :
    mat (α_ X Y Z).inv i j = if ((i.1, i.2.1), i.2.2) = j then 1 else 0 := rfl
@[simp] lemma mat_leftUnitor_hom (X : Obj) (i j) :
    mat (λ_ X).hom i j = if i.2 = j then 1 else 0 := rfl
@[simp] lemma mat_leftUnitor_inv (X : Obj) (i j) :
    mat (λ_ X).inv i j = if (PUnit.unit, i) = j then 1 else 0 := rfl
@[simp] lemma mat_rightUnitor_hom (X : Obj) (i j) :
    mat (ρ_ X).hom i j = if i.1 = j then 1 else 0 := rfl
@[simp] lemma mat_rightUnitor_inv (X : Obj) (i j) :
    mat (ρ_ X).inv i j = if (i, PUnit.unit) = j then 1 else 0 := rfl

lemma sum_tensor (X Y : Obj) (F : (X ⊗ Y).I → ℚ) : ∑ y, F y = ∑ a : X.I, ∑ b : Y.I, F (a, b) :=
  Fintype.sum_prod_type _

lemma sum_unit (F : (𝟙_ Obj).I → ℚ) : ∑ y, F y = F PUnit.unit :=
  haveI : Unique (𝟙_ Obj).I := inferInstanceAs (Unique PUnit)
  Fintype.sum_unique _

lemma tensor_eq_iff {X Y : Obj} (i j : (X ⊗ Y).I) : i = j ↔ i.1 = j.1 ∧ i.2 = j.2 := Prod.ext_iff

lemma punit_eq_left (u : (𝟙_ Obj).I) : (PUnit.unit = u) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩
lemma punit_eq_right (u : (𝟙_ Obj).I) : (u = PUnit.unit) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩

lemma unit_eq_iff (u v : (𝟙_ Obj).I) : (u = v) = True := propext ⟨fun _ => trivial, fun _ => rfl⟩

lemma card_ite (p : Prop) [Decidable p] :
    (if p then (Finset.univ : Finset (𝟙_ Obj).I) else ∅).card = if p then 1 else 0 := by
  split_ifs <;> rfl

lemma card_unit : Fintype.card (𝟙_ Obj).I = 1 := rfl

attribute [local simp] card_unit card_ite unit_eq_iff punit_eq_left punit_eq_right sum_tensor
  sum_unit tensor_eq_iff
  ite_and Prod.ext_iff Finset.sum_ite_eq Finset.sum_ite_eq' Finset.mul_sum Finset.sum_mul

instance monoidal : MonoidalCategory Obj where
  tensorHom_def _ _ := hom_ext fun _ _ => by
    simp only [mat_tensorHom, mat_comp, mat_whiskerRight, mul_comm, ite_mul, one_mul, zero_mul,
        mat_whiskerLeft, mul_ite, mul_zero, ite_self, sum_tensor, Finset.sum_ite_irrel,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq']
  id_tensorHom_id _ _ := hom_ext fun _ _ => by
    simp only [mat_tensorHom, mat_id, mul_ite, mul_one, mul_zero, tensor_eq_iff,
        ite_and]; try (split_ifs <;> simp_all only)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_tensorHom, mul_mul_mul_comm, sum_tensor, Finset.mul_sum,
        Finset.sum_mul]; exact Finset.sum_comm
  whiskerLeft_id _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerLeft, mat_id, mul_ite, mul_one, mul_zero, tensor_eq_iff,
        ite_and]; try (split_ifs <;> simp_all only)
  id_whiskerRight _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_id, mul_ite, mul_one, mul_zero, tensor_eq_iff,
        ite_and]; try (split_ifs <;> simp_all only)
  associator_naturality _ _ _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_tensorHom, mul_assoc, mat_associator_hom, Prod.ext_iff, ite_and,
        mul_ite, mul_one, mul_zero, sum_tensor, Finset.sum_ite_irrel, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq]
  leftUnitor_naturality _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_whiskerLeft, unit_eq_iff, ↓reduceIte, one_mul, mat_leftUnitor_hom,
        mul_ite, mul_one, mul_zero, sum_tensor, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const, Finset.card_univ, card_unit, one_smul, ite_mul, zero_mul,
        Finset.sum_ite_eq]
  rightUnitor_naturality _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_whiskerRight, unit_eq_iff, ↓reduceIte, mul_one, mat_rightUnitor_hom,
        mul_ite, mul_zero, sum_tensor, Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ,
        card_unit, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq]
  pentagon _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_whiskerRight, mat_associator_hom, Prod.ext_iff, ite_and, mul_ite,
        mul_one, mul_zero, tensor_eq_iff, mat_whiskerLeft, sum_tensor, Finset.sum_ite_irrel,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero]; try (split_ifs <;> simp_all only)
  triangle _ _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_associator_hom, Prod.ext_iff, unit_eq_iff, true_and, ite_and,
        mat_whiskerLeft, mat_leftUnitor_hom, mul_ite, mul_one, mul_zero, sum_tensor,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_boole,
        Finset.filter_const, card_ite, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero,
        Finset.sum_const_zero, mat_whiskerRight,
        mat_rightUnitor_hom]; try (split_ifs <;> simp_all only)

instance preadditive : Preadditive Obj where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(homSpace X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.1 g.1 g'.1)

instance linear : Linear ℚ Obj where
  homModule X Y := inferInstanceAs (Module ℚ ↥(homSpace X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.smul_mul r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.mul_smul f.1 r g.1)

@[simp] lemma mat_add {X Y : Obj} (f g : X ⟶ Y) (i j) : mat (f + g) i j = mat f i j + mat g i j :=
  rfl
@[simp] lemma mat_zero {X Y : Obj} (i j) : mat (0 : X ⟶ Y) i j = 0 := rfl
@[simp] lemma mat_smul {X Y : Obj} (r : ℚ) (f : X ⟶ Y) (i j) : mat (r • f) i j = r * mat f i j :=
  rfl
@[simp] lemma mat_neg {X Y : Obj} (f : X ⟶ Y) (i j) : mat (-f) i j = -mat f i j := rfl
lemma mat_sum {X Y : Obj} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (i j) :
    mat (∑ a ∈ s, f a) i j = ∑ a ∈ s, mat (f a) i j := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mat_add, ih]

instance monoidalPreadditive : MonoidalPreadditive Obj where
  whiskerLeft_zero := hom_ext fun _ _ => by simp only [mat_whiskerLeft, mat_zero, mul_zero]
  zero_whiskerRight := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_zero, mul_ite, mul_one, mul_zero, ite_self]
  whiskerLeft_add _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerLeft, mat_add, mul_add, ite_mul, one_mul, zero_mul]
  add_whiskerRight _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_add, mul_ite, mul_one,
        mul_zero]; try (split_ifs <;> simp only [add_zero])

instance monoidalLinear : MonoidalLinear ℚ Obj where
  whiskerLeft_smul _ _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerLeft, mat_smul, mul_left_comm, ite_mul, one_mul, zero_mul, mul_ite,
        mul_zero]
  smul_whiskerRight _ _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_smul, mul_ite, mul_one, mul_zero]

def coev (X : Obj) : 𝟙_ Obj ⟶ (⟨X.I, X.deg⟩ : Obj) ⊗ X :=
  ⟨fun _ p => if p.1 = p.2 then 1 else 0, fun u p h => by
    show (if p.1 = p.2 then (1 : ℚ) else 0) = 0
    rw [if_neg fun e => h (by show (0 : ZMod 2) = X.deg p.1 + X.deg p.2; rw [e, add_self])]⟩

def ev (X : Obj) : X ⊗ (⟨X.I, X.deg⟩ : Obj) ⟶ 𝟙_ Obj :=
  ⟨fun p _ => if p.1 = p.2 then 1 else 0, fun p u h => by
    show (if p.1 = p.2 then (1 : ℚ) else 0) = 0
    rw [if_neg fun e => h (by show X.deg p.1 + X.deg p.2 = (0 : ZMod 2); rw [e, add_self])]⟩

@[simp] lemma mat_coev (X : Obj) (u i) : mat (coev X) u i = if i.1 = i.2 then 1 else 0 := rfl
@[simp] lemma mat_ev (X : Obj) (i u) : mat (ev X) i u = if i.1 = i.2 then 1 else 0 := rfl

instance leftRigid : LeftRigidCategory Obj where
  leftDual X :=
    { leftDual := ⟨X.I, X.deg⟩
      exact :=
        { coevaluation' := coev X
          evaluation' := ev X
          coevaluation_evaluation' := hom_ext fun _ _ => by
            simp only [mat_comp, mat_whiskerLeft, mat_coev, mul_ite, mul_one, mul_zero,
                mat_associator_inv, Prod.ext_iff, ite_and, mat_whiskerRight, mat_ev, sum_tensor,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq,
                Finset.sum_ite_irrel, Finset.sum_const_zero, mat_rightUnitor_hom,
                mat_leftUnitor_inv, punit_eq_left, true_and]
          evaluation_coevaluation' := hom_ext fun _ _ => by
            simp only [mat_comp, mat_whiskerRight, mat_coev, mul_ite, mul_one, mul_zero,
                mat_associator_hom, Prod.ext_iff, ite_and, mat_whiskerLeft, mat_ev, sum_tensor,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
                Finset.sum_const_zero, Finset.sum_ite_eq', mat_leftUnitor_hom, mat_rightUnitor_inv,
                punit_eq_left, and_true]; try (split_ifs <;> simp_all only [not_true_eq_false]) } }

@[simp] lemma leftDual_I (X : Obj) : (ᘁX).I = X.I := rfl
@[simp] lemma leftDual_deg (X : Obj) : (ᘁX).deg = X.deg := rfl
@[simp] lemma mat_coevaluation (X : Obj) (u i) :
    mat (η_ (ᘁX) X) u i = if i.1 = i.2 then 1 else 0 := rfl
@[simp] lemma mat_evaluation (X : Obj) (i u) :
    mat (ε_ (ᘁX) X) i u = if i.1 = i.2 then 1 else 0 := rfl
@[simp] lemma mat_coevaluation' (X : Obj) (u i) :
    mat (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) u i = if i.1 = i.2 then 1 else 0 := rfl
@[simp] lemma mat_evaluation' (X : Obj) (i u) :
    mat (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) i u = if i.1 = i.2 then 1 else 0 := rfl

lemma mat_leftAdjointMate {X Y : Obj} (f : X ⟶ Y) (i : (ᘁY).I) (j : (ᘁX).I) :
    mat (leftAdjointMate f) i j = mat f j i := by
  simp only [leftAdjointMate, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc, mat_comp,
      mat_leftUnitor_inv, leftDual_I, Prod.ext_iff, punit_eq_left, true_and, mat_whiskerRight,
      mat_coevaluation, mul_ite, mul_one, mul_zero, mat_associator_hom, ite_and, mat_whiskerLeft,
      ite_mul, one_mul, zero_mul, mat_evaluation, mat_rightUnitor_hom, sum_tensor,
      Finset.sum_ite_irrel, Finset.sum_boole, Finset.filter_const, card_ite, Nat.cast_ite,
      Nat.cast_one, CharP.cast_eq_zero, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ, card_unit, one_smul]

lemma mat_leftDualTensorIso_hom (A B : Obj) (i : (ᘁ(A ⊗ B)).I) (j : ((ᘁB) ⊗ (ᘁA)).I) :
    mat (leftDualTensorIso A B).hom i j = if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0 := by
  simp only [leftDualTensorIso, leftDualIso, leftAdjointMate, ExactPairing.tensor_coevaluation,
      monoidalComp, MonoidalCoherence.whiskerRight_iso, MonoidalCoherence.right'_iso,
      MonoidalCoherence.refl_iso, Iso.refl_trans, whiskerRightIso_hom, Iso.symm_hom, whisker_assoc,
      MonoidalCoherence.assoc_iso, MonoidalCoherence.assoc'_iso, MonoidalCoherence.whiskerLeft_iso,
      whiskerRightIso_refl, Iso.trans_refl, Iso.trans_hom, whiskerLeftIso_hom,
      pentagon_hom_hom_inv_inv_hom, Category.comp_id, Category.assoc, pentagon_inv_inv_hom_hom_inv,
      triangle_assoc_comp_right_inv_assoc, comp_whiskerRight, leftUnitor_inv_whiskerRight,
      whiskerLeft_comp, Iso.inv_hom_id_assoc, whiskerLeft_id, id_whiskerRight, tensor_whiskerLeft,
      Category.id_comp, pentagon_inv_hom_hom_hom_hom_assoc, whiskerRight_tensor, Iso.inv_hom_id,
      ExactPairing.tensor_evaluation, MonoidalCoherence.left_iso, mat_comp, mat_leftUnitor_inv,
      leftDual_I, Prod.ext_iff, punit_eq_left, tensor_eq_iff, true_and, ite_and, mat_whiskerRight,
      mat_coevaluation, mul_ite, mul_one, mul_zero, mat_associator_hom, mat_whiskerLeft,
      mat_associator_inv, unit_eq_iff, mat_evaluation, and_true, mat_rightUnitor_hom, sum_tensor,
      Finset.sum_ite_irrel, Finset.sum_boole, Finset.filter_const, card_ite, Nat.cast_ite,
      Nat.cast_one, CharP.cast_eq_zero, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sum_unit, Finset.sum_ite_eq]

lemma mat_leftDualTensorIso_inv (A B : Obj) (i : ((ᘁB) ⊗ (ᘁA)).I) (j : (ᘁ(A ⊗ B)).I) :
    mat (leftDualTensorIso A B).inv i j = if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0 := by
  simp only [leftDualTensorIso, leftDualIso, leftAdjointMate, ExactPairing.tensor_coevaluation,
      monoidalComp, MonoidalCoherence.whiskerRight_iso, MonoidalCoherence.right'_iso,
      MonoidalCoherence.refl_iso, Iso.refl_trans, whiskerRightIso_hom, Iso.symm_hom, whisker_assoc,
      MonoidalCoherence.assoc_iso, MonoidalCoherence.assoc'_iso, MonoidalCoherence.whiskerLeft_iso,
      whiskerRightIso_refl, Iso.trans_refl, Iso.trans_hom, whiskerLeftIso_hom,
      pentagon_hom_hom_inv_inv_hom, Category.comp_id, Category.assoc, pentagon_inv_inv_hom_hom_inv,
      triangle_assoc_comp_right_inv_assoc, comp_whiskerRight, leftUnitor_inv_whiskerRight,
      whiskerLeft_comp, Iso.inv_hom_id_assoc, whiskerLeft_id, id_whiskerRight, tensor_whiskerLeft,
      Category.id_comp, pentagon_inv_hom_hom_hom_hom_assoc, whiskerRight_tensor, Iso.inv_hom_id,
      ExactPairing.tensor_evaluation, MonoidalCoherence.left_iso, mat_comp, mat_leftUnitor_inv,
      Prod.ext_iff, punit_eq_left, tensor_eq_iff, leftDual_I, true_and, ite_and,
      mat_associator_inv, unit_eq_iff, mat_whiskerRight, mat_coevaluation, mul_ite, mul_one,
      mul_zero, mat_associator_hom, mat_whiskerLeft, mat_evaluation, mat_leftUnitor_hom,
      mat_rightUnitor_hom, sum_tensor, Finset.sum_ite_irrel, Finset.sum_boole, Finset.filter_const,
      card_ite, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq, sum_unit]

def sgnHom (X : Obj) : X ⟶ X :=
  ⟨fun i j => if i = j then sg (X.deg i) else 0, fun i j h => by
    show (if i = j then sg (X.deg i) else 0) = 0
    rw [if_neg fun e => h (congrArg X.deg e)]⟩

@[simp] lemma mat_sgnHom (X : Obj) (i j) :
    mat (sgnHom X) i j = if i = j then sg (X.deg i) else 0 := rfl

lemma sgnHom_comp_sgnHom (X : Obj) : sgnHom X ≫ sgnHom X = 𝟙 X := hom_ext fun i j => by
  rw [mat_comp, Finset.sum_eq_single i]
  · rw [mat_sgnHom, mat_sgnHom, if_pos rfl, mat_id]
    by_cases h : i = j
    · rw [if_pos h, if_pos h, sg_mul_self]
    · rw [if_neg h, if_neg h, mul_zero]
  · intro b _ hb
    rw [mat_sgnHom, if_neg (Ne.symm hb), zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, mat_sgnHom, ↓reduceIte, mul_ite, mul_zero,
      ite_eq_right_iff, mul_eq_zero, or_self, IsEmpty.forall_iff]

instance pivotal : PivotalCategory Obj where
  pivot X := ⟨sgnHom X, sgnHom X, sgnHom_comp_sgnHom X, sgnHom_comp_sgnHom X⟩
  pivot_naturality {X Y} f := hom_ext fun i j => by
    simp only [mat_comp, mat_sgnHom, mat_leftAdjointMate, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : X.deg i = Y.deg j
    · show mat f i j * sg (Y.deg j) = sg (X.deg i) * mat f i j
      rw [h, mul_comm]
    · show mat f i j * sg (Y.deg j) = sg (X.deg i) * mat f i j
      rw [mat_eq_zero f h, zero_mul, mul_zero]
  pivot_tensor X Y := hom_ext fun a b => by
    simp only [mat_sgnHom, tensor_eq_iff, ite_and, mat_comp, mat_tensorHom, leftDual_I, mul_ite,
        ite_mul, zero_mul, mul_zero, mat_leftDualTensorIso_inv, mat_leftAdjointMate,
        mat_leftDualTensorIso_hom, mul_one, sum_tensor, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero]
    show (if a.1 = b.1 then if a.2 = b.2 then sg (X.deg a.1 + Y.deg a.2) else 0 else 0) = _
    rw [sg_add]
    split_ifs <;> rfl

@[simp] lemma mat_pivot_hom (X : Obj) (i j) :
    mat (pivot X).hom i j = if i = j then sg (X.deg i) else 0 := rfl
@[simp] lemma mat_pivot_inv (X : Obj) (i j) :
    mat (pivot X).inv i j = if i = j then sg (X.deg i) else 0 := rfl

lemma mat_leftTrace {X : Obj} (f : X ⟶ X) (u v) :
    mat (leftTrace f) u v = ∑ i, mat f i i * sg (X.deg i) := by
  simp only [leftTrace, whiskerLeft_comp, Category.assoc, mat_comp, mat_coevaluation, leftDual_I,
      mat_whiskerLeft, ite_mul, one_mul, zero_mul, mat_pivot_hom, mul_ite, mul_zero,
      mat_evaluation, mul_one, sum_tensor, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma mat_rightTrace {X : Obj} (f : X ⟶ X) (u v) :
    mat (rightTrace f) u v = ∑ i, sg (X.deg i) * mat f i i := by
  simp only [rightTrace, comp_whiskerRight, Category.assoc, mat_comp, mat_coevaluation, leftDual_I,
      mat_whiskerRight, mat_pivot_inv, mul_ite, mul_one, mul_zero, mat_evaluation, sum_tensor,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, one_mul]

instance finiteDimensional (X Y : Obj) : FiniteDimensional ℚ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℚ ↥(homSpace X Y))

lemma sg_ne_zero (a : ZMod 2) : sg a ≠ 0 := fun h => by
  have := sg_mul_self a
  rw [h, zero_mul] at this
  exact zero_ne_one this

def elem {X Y : Obj} (i : X.I) (j : Y.I) (h : X.deg i = Y.deg j) : X ⟶ Y :=
  ⟨fun a b => if a = i ∧ b = j then 1 else 0, fun a b hab => by
    show (if a = i ∧ b = j then (1 : ℚ) else 0) = 0
    rw [if_neg fun e => hab (by rw [e.1, e.2, h])]⟩

@[simp] lemma mat_elem {X Y : Obj} (i : X.I) (j : Y.I) (h) (a b) :
    mat (elem i j h) a b = if a = i ∧ b = j then 1 else 0 := rfl

theorem isNondegenerateSpherical : IsNondegenerateSpherical Obj ℚ := {
  leftTrace_eq_rightTrace := fun f => hom_ext fun u v => by
    rw [mat_leftTrace, mat_rightTrace]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  bijective_smul_id := ⟨fun a b h => by
      simpa only [mat_smul, mat_id, ↓reduceIte,
          mul_one] using congrArg (fun f : 𝟙_ Obj ⟶ 𝟙_ Obj => mat f PUnit.unit PUnit.unit) h,
    fun f => ⟨mat f PUnit.unit PUnit.unit, hom_ext fun u v => by
      simp only [mat_smul, mat_id, unit_eq_iff, ↓reduceIte, mul_one]; rfl⟩⟩
  finiteDimensional_hom := fun X Y => inferInstance
  nondegenerate := fun A B => by
    constructor
    · intro f hf
      refine hom_ext fun i j => ?_
      by_cases hij : A.deg i = B.deg j
      · have h : leftTrace (f ≫ elem j i hij.symm) = 0 := hf _
        have h' := congrArg (fun h => mat h PUnit.unit PUnit.unit) h
        simp only [mat_leftTrace, mat_comp, mat_elem, mul_ite, mul_one, mul_zero, ite_and,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, zero_mul] at h'
        exact (mul_eq_zero.1 h').resolve_right (sg_ne_zero _)
      · rw [mat_eq_zero f hij]; rfl
    · intro g hg
      refine hom_ext fun j i => ?_
      by_cases hij : A.deg i = B.deg j
      · have h : leftTrace (elem i j hij ≫ g) = 0 := hg _
        have h' := congrArg (fun h => mat h PUnit.unit PUnit.unit) h
        simp only [mat_leftTrace, mat_comp, mat_elem, ite_mul, one_mul, zero_mul, ite_and,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, mat_zero] at h'
        exact (mul_eq_zero.1 h').resolve_right (sg_ne_zero _)
      · rw [mat_eq_zero g fun e => hij e.symm]; rfl }

abbrev line (d : ZMod 2) : Obj := ⟨PUnit, fun _ => d⟩

lemma line_zero : line 0 = 𝟙_ Obj := rfl

theorem leftDim_line (d : ZMod 2) : leftDim (line d) = sg d • 𝟙 (𝟙_ Obj) :=
  hom_ext fun u v => by
    rw [leftDim, mat_leftTrace, mat_smul, mat_id, if_pos (Subsingleton.elim (α := PUnit) u v),
      mul_one, Fintype.sum_unique, mat_id, if_pos rfl, one_mul]

theorem leftDim_line_zero : leftDim (line 0) = (1 : ℚ) • 𝟙 (𝟙_ Obj) := by
  rw [leftDim_line, sg_zero]

theorem leftDim_line_one : leftDim (line 1) = (-1 : ℚ) • 𝟙 (𝟙_ Obj) := by
  rw [leftDim_line, sg_one]

theorem bijective_line (d : ZMod 2) : Function.Bijective fun c : ℚ => c • 𝟙 (line d) :=
  ⟨fun a b h => by
      have h' := congrArg (fun f : line d ⟶ line d => mat f PUnit.unit PUnit.unit) h
      simp only [mat_smul, mat_id, ↓reduceIte, mul_one] at h'
      exact h',
    fun f => ⟨mat f PUnit.unit PUnit.unit, hom_ext fun u v => by
      rw [mat_smul, mat_id, if_pos (Subsingleton.elim (α := PUnit) u v), mul_one]⟩⟩

lemma hom_line_eq_zero {d e : ZMod 2} (h : d ≠ e) (f : line d ⟶ line e) : f = 0 :=
  hom_ext fun _ _ => mat_eq_zero f h

theorem isEmpty_line_iso {d e : ZMod 2} (h : d ≠ e) : IsEmpty (line d ≅ line e) :=
  ⟨fun φ => by
    have h1 := φ.hom_inv_id
    rw [hom_line_eq_zero h φ.hom, Limits.zero_comp] at h1
    have h2 := congrArg (fun f : line d ⟶ line d => mat f PUnit.unit PUnit.unit) h1
    simp only [mat_zero, mat_id, ↓reduceIte, zero_ne_one] at h2⟩

theorem not_isZero_line (d : ZMod 2) : ¬ Limits.IsZero (line d) := fun h => by
  simpa only [mat_id, ↓reduceIte, mat_zero,
      one_ne_zero] using congrArg (fun f : line d ⟶ line d => mat f PUnit.unit PUnit.unit)
    ((Limits.IsZero.iff_id_eq_zero _).1 h)

lemma line_injective : Function.Injective line := fun d e h => by
  by_contra hde
  exact (isEmpty_line_iso hde).false (eqToIso h)

def col {X : Obj} (i : X.I) (d : ZMod 2) : X ⟶ line d :=
  ⟨fun a _ => if a = i ∧ X.deg i = d then 1 else 0, fun a u h => by
    show (if a = i ∧ X.deg i = d then (1 : ℚ) else 0) = 0
    rw [if_neg fun e => h (by rw [e.1]; exact e.2)]⟩

def row {Y : Obj} (j : Y.I) : line (Y.deg j) ⟶ Y :=
  ⟨fun _ b => if b = j then 1 else 0, fun u b h => by
    show (if b = j then (1 : ℚ) else 0) = 0
    rw [if_neg fun e => h (by rw [e])]⟩

@[simp] lemma mat_col {X : Obj} (i : X.I) (d : ZMod 2) (a u) :
    mat (col i d) a u = if a = i ∧ X.deg i = d then 1 else 0 := rfl
@[simp] lemma mat_row {Y : Obj} (j : Y.I) (u b) : mat (row j) u b = if b = j then 1 else 0 := rfl

def lines : Set Obj := Set.range line

open scoped Classical in
theorem surjective_compSum_lines (X Y : Obj) :
    Function.Surjective (DirectSum.toModule ℚ lines (X ⟶ Y)
      fun a => TensorProduct.lift (Linear.comp X a.1 Y)) := fun f => by
    refine ⟨∑ i : X.I, ∑ j : Y.I, mat f i j • DirectSum.lof ℚ lines
      (fun a : lines => TensorProduct ℚ (X ⟶ a.1) (a.1 ⟶ Y)) ⟨line (Y.deg j), Y.deg j, rfl⟩
      (TensorProduct.tmul ℚ (col i (Y.deg j)) (row j)), ?_⟩
    simp only [map_sum, map_smul, DirectSum.toModule_lof, TensorProduct.lift.tmul,
      Linear.comp_apply]
    refine hom_ext fun a b => ?_
    simp only [Linear.leftComp_apply, mat_sum, mat_smul, mat_comp, Finset.univ_unique,
        PUnit.default_eq_unit, mat_col, ite_and, mat_row, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_irrel, Finset.sum_const, Finset.card_singleton, one_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_eq_left_iff]
    exact fun h => (mat_eq_zero f h).symm

def homEquiv (X Y : Obj) : (X ⟶ Y) ≃ₗ[ℚ] ({p : X.I × Y.I // X.deg p.1 = Y.deg p.2} → ℚ) where
  toFun f p := mat f p.1.1 p.1.2
  invFun v := ⟨fun i j => if h : X.deg i = Y.deg j then v ⟨(i, j), h⟩ else 0, fun i j h => by
    show (if h : X.deg i = Y.deg j then v ⟨(i, j), h⟩ else 0) = 0
    rw [dif_neg h]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := hom_ext fun i j => by
    show (if h : X.deg i = Y.deg j then mat f i j else 0) = mat f i j
    split_ifs with h
    · rfl
    · exact (mat_eq_zero f h).symm
  right_inv v := funext fun p => by
    show (if h : X.deg p.1.1 = Y.deg p.1.2 then v ⟨(p.1.1, p.1.2), h⟩ else 0) = v p
    rw [dif_pos p.2]

lemma finrank_hom (X Y : Obj) :
    Module.finrank ℚ (X ⟶ Y) = Fintype.card {p : X.I × Y.I // X.deg p.1 = Y.deg p.2} :=
  (homEquiv X Y).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℚ)

def paritySplit (X Y : Obj) (d : ZMod 2) :
    {a : {p : X.I × Y.I // X.deg p.1 = Y.deg p.2} // X.deg a.1.1 = d} ≃
      {p : X.I × (line d).I // X.deg p.1 = (line d).deg p.2} ×
        {p : (line d).I × Y.I // (line d).deg p.1 = Y.deg p.2} where
  toFun a := (⟨(a.1.1.1, PUnit.unit), a.2⟩, ⟨(PUnit.unit, a.1.1.2), a.2.symm.trans a.1.2⟩)
  invFun x := ⟨⟨(x.1.1.1, x.2.1.2), x.1.2.trans x.2.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_split (X Y : Obj) :
    Fintype.card {p : X.I × Y.I // X.deg p.1 = Y.deg p.2} =
      ∑ d : ZMod 2, Fintype.card {p : X.I × (line d).I // X.deg p.1 = (line d).deg p.2} *
        Fintype.card {p : (line d).I × Y.I // (line d).deg p.1 = Y.deg p.2} := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv
    fun a : {p : X.I × Y.I // X.deg p.1 = Y.deg p.2} => X.deg a.1.1), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun d _ => by
    rw [Fintype.card_congr (paritySplit X Y d), Fintype.card_prod]

open scoped Classical in
theorem bijective_compSum_lines (X Y : Obj) :
    Function.Bijective (DirectSum.toModule ℚ lines (X ⟶ Y)
      fun a => TensorProduct.lift (Linear.comp X a.1 Y)) := by
  have hs := surjective_compSum_lines X Y
  letI : Fintype lines := Set.fintypeRange line
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [Module.finrank_directSum, finrank_hom]
  simp only [Module.finrank_tensorProduct, finrank_hom]
  rw [card_split]
  refine Fintype.sum_equiv (M := ℕ) (Equiv.ofInjective line line_injective).symm _ _ fun a => ?_
  obtain ⟨_, d, rfl⟩ := a
  rw [Equiv.ofInjective_symm_apply]

def both : Obj := ⟨ZMod 2, id⟩

theorem finrank_end_both : Module.finrank ℚ (both ⟶ both) = 2 := by
  rw [finrank_hom]
  decide

theorem not_bijective_both : ¬ Function.Bijective fun c : ℚ => c • 𝟙 both := fun h => by
  have e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ (both ⟶ both) (𝟙 both)) h
  have h1 := e.finrank_eq
  rw [Module.finrank_self, finrank_end_both] at h1
  exact absurd h1 (by decide)

end Canon.Models.GradedMatVec
