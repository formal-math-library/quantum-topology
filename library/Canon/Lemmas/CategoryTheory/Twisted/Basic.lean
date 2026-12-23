/-
Objects of a dg symmetric monoidal category with a twisted differential.
-/
import Canon.CategoryTheory.Linear.QuasiIsomorphism

/-!
# Twisted objects of a dg symmetric monoidal category

A twisted object is an object `X` with an endomorphism `δ` of degree `-1` that solves the
Maurer–Cartan equation `d δ + δ ≫ δ = 0`.  The morphisms are those of the category, with the
differential `f ↦ d f + f ≫ δ - (-1)^|f| δ ≫ f`.

## Main definitions

* `CategoryTheory.Twisted`: the twisted objects, a dg symmetric monoidal category.
-/

universe w v u

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

namespace ChainDGCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

theorem gradedScale_apply (c : ℤ → R) {X Y : C} {n : ℤ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y n) :
    gradedScale c X Y f = c n • f := by
  obtain ⟨m, rfl⟩ : ∃ m : homDeg X Y n, (m : X ⟶ Y) = f := ⟨⟨f, hf⟩, rfl⟩
  simp only [gradedScale, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]

/-- What is true of homogeneous morphisms and of sums is true of all morphisms. -/
theorem hom_induction {X Y : C} {P : (X ⟶ Y) → Prop} (f : X ⟶ Y) (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g)) (homogeneous : ∀ n, ∀ f ∈ homDeg X Y n, P f) : P f :=
  DirectSum.Decomposition.inductionOn (homDeg X Y) zero (fun m => homogeneous _ _ m.2) add f

theorem d_id (X : C) : d X X (𝟙 X) = 0 := (closed C).id_mem X

theorem negOnePow_smul_cast {M : Type*} [AddCommGroup M] [Module R M] (a : ℤ) (x : M) :
    ((a.negOnePow : ℤ) : R) • x = a.negOnePow • x := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

theorem map_negOnePow_smul {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (F : M →ₗ[R] N) (a : ℤ) (x : M) : F (a.negOnePow • x) = a.negOnePow • F x := by
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]

end ChainDGCategory

variable (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- An object with a twist of its differential. -/
structure Twisted where
  /-- The object. -/
  obj : C
  /-- The twist. -/
  twist : obj ⟶ obj
  twist_mem : twist ∈ homDeg obj obj (-1)
  maurerCartan : d obj obj twist + twist ≫ twist = 0

namespace Twisted

variable {R C}

instance : Category.{v} (Twisted R C) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

instance : Preadditive (Twisted R C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.obj ⟶ Y.obj))
  add_comp X Y Z f f' g := Preadditive.add_comp X.obj Y.obj Z.obj f f' g
  comp_add X Y Z f g g' := Preadditive.comp_add X.obj Y.obj Z.obj f g g'

instance : Linear R (Twisted R C) where
  homModule X Y := inferInstanceAs (Module R (X.obj ⟶ Y.obj))
  smul_comp X Y Z r f g := Linear.smul_comp X.obj Y.obj Z.obj r f g
  comp_smul X Y Z f r g := Linear.comp_smul X.obj Y.obj Z.obj f r g

variable (X Y : Twisted R C)

/-- The twisted differential. -/
def diff : (X.obj ⟶ Y.obj) →ₗ[R] (X.obj ⟶ Y.obj) :=
  d X.obj Y.obj + Linear.rightComp R X.obj Y.twist -
    Linear.leftComp R Y.obj X.twist ∘ₗ gradedScale (fun n => ((n.negOnePow : ℤ) : R)) X.obj Y.obj

variable {X Y}

theorem diff_apply {n : ℤ} {f : X.obj ⟶ Y.obj} (hf : f ∈ homDeg X.obj Y.obj n) :
    diff X Y f = d X.obj Y.obj f + f ≫ Y.twist - n.negOnePow • (X.twist ≫ f) := by
  rw [diff, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, gradedScale_apply _ hf,
    map_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  rfl

theorem diff_mem {n : ℤ} {f : X.obj ⟶ Y.obj} (hf : f ∈ homDeg X.obj Y.obj n) :
    diff X Y f ∈ homDeg X.obj Y.obj (n - 1) := by
  rw [diff_apply hf, Units.smul_def]
  refine sub_mem (add_mem (d_mem hf) ?_) (zsmul_mem ?_ _)
  · exact comp_mem hf Y.twist_mem
  · have h := comp_mem X.twist_mem hf
    rwa [neg_add_eq_sub] at h

theorem d_twist (X : Twisted R C) : d X.obj X.obj X.twist = -(X.twist ≫ X.twist) :=
  eq_neg_of_add_eq_zero_left X.maurerCartan

theorem diff_diff (f : X.obj ⟶ Y.obj) : diff X Y (diff X Y f) = 0 := by
  induction f using hom_induction with
  | zero => rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | homogeneous n f hf =>
    rw [diff_apply (diff_mem hf), diff_apply hf, Int.negOnePow_sub, Int.negOnePow_one]
    rcases Int.units_eq_one_or n.negOnePow with h | h <;>
      simp [h, d_comp f Y.twist_mem, d_comp X.twist hf, d_d, d_twist, Int.negOnePow_neg] <;> abel

theorem diff_comp {Z : Twisted R C} {q : ℤ} (f : X.obj ⟶ Y.obj) {g : Y.obj ⟶ Z.obj}
    (hg : g ∈ homDeg Y.obj Z.obj q) :
    diff X Z (f ≫ g) = f ≫ diff Y Z g + q.negOnePow • (diff X Y f ≫ g) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' =>
    simp only [Preadditive.add_comp, map_add, hf, hf', smul_add]
    abel
  | homogeneous n f hf =>
    rw [diff_apply (comp_mem hf hg), diff_apply hf, diff_apply hg, Int.negOnePow_add, d_comp f hg]
    rcases Int.units_eq_one_or n.negOnePow with h | h <;>
      rcases Int.units_eq_one_or q.negOnePow with h' | h' <;> simp [h, h'] <;> abel

instance : ChainDGCategory R (Twisted R C) where
  homDeg X Y := homDeg X.obj Y.obj
  decomposition X Y := decomposition X.obj Y.obj
  d := diff
  d_mem := diff_mem
  d_d := diff_diff
  id_mem X := id_mem X.obj
  comp_mem := comp_mem (C := C)
  d_comp := diff_comp

section Monoidal

variable [DGSymmetricMonoidalCategory R C]

theorem tensor_mem (X Y : Twisted R C) :
    tensorHom X.twist (𝟙 Y.obj) + tensorHom (𝟙 X.obj) Y.twist ∈
      homDeg (tensorObj X.obj Y.obj) (tensorObj X.obj Y.obj) (-1) :=
  add_mem (by simpa using tensorHom_mem X.twist_mem (id_mem Y.obj))
    (by simpa using tensorHom_mem (id_mem X.obj) Y.twist_mem)

/-- The tensor product of twisted objects. -/
abbrev tensor (X Y : Twisted R C) : Twisted R C where
  obj := tensorObj X.obj Y.obj
  twist := tensorHom X.twist (𝟙 Y.obj) + tensorHom (𝟙 X.obj) Y.twist
  twist_mem := tensor_mem X Y
  maurerCartan := by
    have h₁ := tensorHom_comp (X.twist) (𝟙 Y.obj) X.twist_mem (id_mem Y.obj)
    have h₂ := tensorHom_comp (𝟙 X.obj) (𝟙 Y.obj) X.twist_mem Y.twist_mem
    have h₃ := tensorHom_comp X.twist Y.twist (id_mem X.obj) (id_mem Y.obj)
    have h₄ := tensorHom_comp (𝟙 X.obj) Y.twist (id_mem X.obj) Y.twist_mem
    simp only [map_add, d_tensorHom _ X.twist_mem, d_tensorHom _ (id_mem X.obj), d_id, d_twist,
      Preadditive.add_comp, Preadditive.comp_add, h₁, h₂, h₃, h₄]
    simp [Int.negOnePow_neg]
    abel

theorem diff_tensorHom {X X' Y Y' : Twisted R C} {p : ℤ} {f : X.obj ⟶ X'.obj}
    (g : Y.obj ⟶ Y'.obj) (hf : f ∈ homDeg X.obj X'.obj p) :
    diff (X.tensor Y) (X'.tensor Y') (tensorHom f g) =
      tensorHom (diff X X' f) g + p.negOnePow • tensorHom f (diff Y Y' g) := by
  induction g using hom_induction with
  | zero => simp
  | add g g' hg hg' =>
    simp only [map_add, hg, hg', smul_add]
    abel
  | homogeneous q g hg =>
    have h₁ := tensorHom_comp X'.twist g hf (id_mem Y'.obj)
    have h₂ := tensorHom_comp (𝟙 X'.obj) g hf Y'.twist_mem
    have h₃ := tensorHom_comp f (𝟙 Y.obj) X.twist_mem hg
    have h₄ := tensorHom_comp f Y.twist (id_mem X.obj) hg
    rw [diff_apply (X := X.tensor Y) (tensorHom_mem hf hg), diff_apply hf, diff_apply hg,
      Int.negOnePow_add, d_tensorHom g hf]
    simp only [tensor, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂, h₃, h₄]
    rcases Int.units_eq_one_or p.negOnePow with h | h <;>
      rcases Int.units_eq_one_or q.negOnePow with h' | h' <;>
        simp [h, h', Int.negOnePow_neg] <;> abel

theorem diff_associator (X Y Z : Twisted R C) : diff ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z))
    (associator X.obj Y.obj Z.obj).hom = 0 := by
  have h := associator_mem X.obj Y.obj Z.obj
  rw [diff_apply h.1, h.2]
  simp only [← tensorHom_id, map_add, LinearMap.add_apply, Preadditive.add_comp,
    Preadditive.comp_add, associator_naturality]
  simp [add_assoc]

theorem diff_braiding (X Y : Twisted R C) :
    diff (X.tensor Y) (Y.tensor X) (braiding X.obj Y.obj).hom = 0 := by
  have h := braiding_mem X.obj Y.obj
  rw [diff_apply h.1, h.2]
  simp only [Preadditive.add_comp, Preadditive.comp_add,
    braiding_naturality X.twist_mem (id_mem Y.obj), braiding_naturality (id_mem X.obj) Y.twist_mem]
  simp [add_comm]

instance : DGSymmetricMonoidalCategory R (Twisted R C) where
  tensorObj := tensor
  tensorHom {X X' Y Y'} := tensorHom (X := X.obj) (X' := X'.obj) (Y := Y.obj) (Y' := Y'.obj)
  tensorHom_mem := tensorHom_mem (C := C)
  d_tensorHom := diff_tensorHom
  tensorHom_id X Y := tensorHom_id X.obj Y.obj
  tensorHom_comp := tensorHom_comp (C := C)
  associator X Y Z :=
    { hom := (associator X.obj Y.obj Z.obj).hom
      inv := (associator X.obj Y.obj Z.obj).inv
      hom_inv_id := (associator X.obj Y.obj Z.obj).hom_inv_id
      inv_hom_id := (associator X.obj Y.obj Z.obj).inv_hom_id }
  associator_mem X Y Z := ⟨(associator_mem X.obj Y.obj Z.obj).1, diff_associator X Y Z⟩
  associator_naturality := associator_naturality (C := C)
  braiding X Y :=
    { hom := (braiding X.obj Y.obj).hom
      inv := (braiding X.obj Y.obj).inv
      hom_inv_id := (braiding X.obj Y.obj).hom_inv_id
      inv_hom_id := (braiding X.obj Y.obj).inv_hom_id }
  braiding_mem X Y := ⟨(braiding_mem X.obj Y.obj).1, diff_braiding X Y⟩
  braiding_naturality := braiding_naturality (C := C)
  pentagon W X Y Z := pentagon W.obj X.obj Y.obj Z.obj
  hexagon X Y Z := hexagon X.obj Y.obj Z.obj
  symmetry X Y := symmetry X.obj Y.obj

end Monoidal

section Inclusion

variable (R C)

/-- Every object, with the twist zero. -/
@[simps] def ofObj (X : C) : Twisted R C := ⟨X, 0, zero_mem _, by simp⟩

end Inclusion

end Twisted

end CategoryTheory
