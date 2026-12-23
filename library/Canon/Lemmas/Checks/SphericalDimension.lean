/-
Spherical tensor categories, by the dimensions of the objects and of their duals.
-/
import Canon.Lemmas.Checks.NegligibleMorphism
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.KrullSchmidt

/-!
# Spherical categories and the dimensions of dual objects

A pivotal tensor category over an algebraically closed field is spherical as soon as every object
and its dual have the same dimension. Every object is a direct sum of indecomposable objects, an
endomorphism of an indecomposable object is the sum of a scalar and a nilpotent endomorphism, and
both traces vanish on nilpotent endomorphisms.

## Main results

* `Checks.rightTrace_eq_zero_of_isNilpotent`: a nilpotent endomorphism has right trace zero.
* `Checks.isSpherical_iff_forall_dim_rightDual`: a pivotal tensor category is spherical exactly when
  each object has the dimension of its dual.
-/

open CategoryTheory Limits MonoidalCategory PivotalCategoryB TensorCat

universe w v u

namespace Checks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The left trace of the mate of an endomorphism is the right trace of the endomorphism. -/
theorem leftTrace_mate {X : C} (f : X ⟶ X) : leftTrace (fᘁ) = rightTrace f :=
  Pivotal.RigidDuals.loop_left_rightAdjointMate (fun X : C ↦ pivotalIso X)
    (fun f ↦ pivotalIso_naturality f) (fun X Y ↦ pivotalIso_tensor X Y) f

/-- The dimension of the dual of an object is the right trace of the identity of the object. -/
theorem dim_rightDual_eq_rightTrace_id (X : C) : dim (Xᘁ : C) = rightTrace (𝟙 X) := by
  rw [← leftTrace_mate, rightAdjointMate_id, dim]

/-- A nilpotent endomorphism of an object of an abelian pivotal category has right trace zero: its
right trace is the left trace of its mate, which is nilpotent as well. -/
theorem rightTrace_eq_zero_of_isNilpotent {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] {X : C}
    {f : X ⟶ X} (hf : IsNilpotent (End.of f)) : rightTrace f = 0 := by
  rw [← leftTrace_mate]
  obtain ⟨n, hn⟩ := hf
  have h (n : ℕ) : End.of (fᘁ : (Xᘁ : C) ⟶ Xᘁ) ^ n = (End.of f ^ n : X ⟶ X)ᘁ := by
    induction n with
    | zero => exact rightAdjointMate_id.symm
    | succ n ih =>
      rw [pow_succ', pow_succ, ih]
      exact (comp_rightAdjointMate (f := f) (g := (End.of f ^ n : X ⟶ X))).symm
  refine leftTrace_eq_zero_of_isNilpotent ⟨n, ?_⟩
  rw [h, hn]
  exact by simp [rightAdjointMate]

/-- In an abelian pivotal category over an algebraically closed field, the two traces agree on the
endomorphisms of an indecomposable object that has the dimension of its dual. -/
theorem leftTrace_eq_rightTrace_of_indecomposable (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] {X : C}
    [Module.Finite k (X ⟶ X)] (hX : Indecomposable X) (h : dim (Xᘁ : C) = dim X) (f : X ⟶ X) :
    leftTrace f = rightTrace f := by
  obtain ⟨c, hc⟩ := exists_isNilpotent_sub_smul_id (k := k)
    (fun h ↦ hX.1 ((IsZero.iff_id_eq_zero X).2 h)) (eq_zero_or_eq_id_of_comp_self hX) f
  rw [← sub_add_cancel f (c • 𝟙 X), leftTrace_add, rightTrace_add, leftTrace_smul, rightTrace_smul,
    leftTrace_eq_zero_of_isNilpotent hc, rightTrace_eq_zero_of_isNilpotent hc,
    ← dim_rightDual_eq_rightTrace_id, h, dim]

/-- A pivotal multitensor category over an algebraically closed field is spherical exactly when each
of its objects has the dimension of its dual (EGNO Theorem 4.7.15). -/
theorem isSpherical_iff_forall_dim_rightDual (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C]
    [Linear k C] [IsMultitensor k C] : IsSpherical C ↔ ∀ X : C, dim (Xᘁ : C) = dim X := by
  refine ⟨fun h X ↦ ?_, fun h ↦ ⟨fun {X} f ↦ ?_⟩⟩
  · rw [dim_rightDual_eq_rightTrace_id, ← IsSpherical.leftTrace_eq_rightTrace, dim]
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨N, hN⟩ := (hasFiniteLength_iff_exists_compositionValue (fun _ : C ↦ (1 : ℕ)) X).1
    (IsLocallyFinite.hasFiniteLength (k := k) X)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_indecomposable_of_length N hN
  have hf : f = ∑ i, (f ≫ e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv := by
    have h1 := congrArg (fun g ↦ (f ≫ e.hom) ≫ g ≫ e.inv) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h1.symm
  have hl : leftTrace f = ∑ i, leftTrace ((f ≫ e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv) := by
    conv_lhs => rw [hf]
    simp only [leftTrace, Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum]
  have hr : rightTrace f = ∑ i, rightTrace ((f ≫ e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv) := by
    conv_lhs => rw [hf]
    simp only [rightTrace, Preadditive.sum_comp, Preadditive.comp_sum, sum_whiskerRight]
  rw [hl, hr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := IsLocallyFinite.finite_hom (k := k) (S i) (S i)
  rw [leftTrace_comp_comm, rightTrace_comp_comm]
  exact leftTrace_eq_rightTrace_of_indecomposable k (hS i) (h _) _

end Checks
