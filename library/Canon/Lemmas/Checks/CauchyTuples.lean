/-
The Cauchy completion with numbered families.
-/
import Canon.CategoryTheory.Linear.CauchyCompletion
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The Cauchy completion on tuples

An object of the Cauchy completion is an idempotent matrix on a family of objects indexed by any
finite type.  Every one is isomorphic to an idempotent matrix on a tuple of objects, so the tuples
give an equivalent category.

## Main results

* `Checks.CauchyTuples.exists_iso_tuple`: every object is isomorphic to one on a tuple.
* `Checks.CauchyTuples.isEquivalence_ι`: the category on tuples is equivalent to the whole.
-/

open CategoryTheory Idempotents

noncomputable section

universe w v u

namespace Checks.CauchyTuples

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Numbering a finite family of objects gives an isomorphic one. -/
theorem nonempty_iso_tuple (M : Mat_ C) :
    ∃ (n : ℕ) (x : Fin n → C), Nonempty (M ≅ (⟨Fin n, x⟩ : Mat_ C)) := by
  classical
  let e := Fintype.equivFin M.ι
  let N : Mat_ C := ⟨Fin (Fintype.card M.ι), fun a => M.X (e.symm a)⟩
  let f : M ⟶ N := fun i a => if h : i = e.symm a then eqToHom (congrArg M.X h) else 0
  let g : N ⟶ M := fun a i => if h : e.symm a = i then eqToHom (congrArg M.X h) else 0
  refine ⟨_, N.X, ⟨⟨f, g, Mat_.hom_ext _ _ fun i j => ?_, Mat_.hom_ext _ _ fun a b => ?_⟩⟩⟩
  · rw [Mat_.comp_apply, Mat_.id_apply, Finset.sum_eq_single (e i)]
    · by_cases h : i = j <;> simp [f, g, h]
    · intro a _ ha
      have h : i ≠ e.symm a := fun h => ha (by rw [h, Equiv.apply_symm_apply])
      simp [f, h]
    · simp
  · rw [Mat_.comp_apply, Mat_.id_apply, Finset.sum_eq_single (e.symm a)]
    · by_cases h : a = b <;> simp [f, g, h]
    · intro i _ hi
      simp [g, hi.symm]
    · simp

variable (k : Type w) [CommRing k]

/-- The objects of the Cauchy completion that are idempotent matrices on a tuple. -/
def IsOnTuple (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] :
    ObjectProperty (cauchyCompletion k C) := fun P =>
  ∃ n, (P : Karoubi (Mat_ C)).X.ι = Fin n

variable [Linear k C]

/-- Every object of the Cauchy completion is isomorphic to an idempotent matrix on a tuple. -/
theorem exists_iso_tuple (P : cauchyCompletion k C) :
    ∃ (n : ℕ) (x : Fin n → C) (p : (⟨Fin n, x⟩ : Mat_ C) ⟶ ⟨Fin n, x⟩) (hp : p ≫ p = p),
      Nonempty (P ≅ ((⟨⟨Fin n, x⟩, p, hp⟩ : Karoubi (Mat_ C)) : cauchyCompletion k C)) := by
  let Q : Karoubi (Mat_ C) := P
  obtain ⟨n, x, ⟨e⟩⟩ := nonempty_iso_tuple Q.X
  have hp : (e.inv ≫ Q.p ≫ e.hom) ≫ e.inv ≫ Q.p ≫ e.hom = e.inv ≫ Q.p ≫ e.hom := by simp
  refine ⟨n, x, e.inv ≫ Q.p ≫ e.hom, hp, ⟨?_⟩⟩
  let R : Karoubi (Mat_ C) := ⟨⟨Fin n, x⟩, e.inv ≫ Q.p ≫ e.hom, hp⟩
  exact (show Q ≅ R from {
    hom := ⟨Q.p ≫ e.hom, by simp [R]⟩
    inv := ⟨e.inv ≫ Q.p, by simp [R]⟩
    hom_inv_id := by ext1; simp
    inv_hom_id := by ext1; simp [R] })

/-- **The category on tuples is equivalent to the Cauchy completion.** -/
theorem isEquivalence_ι (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] :
    (IsOnTuple k C).ι.IsEquivalence := by
  have : (IsOnTuple k C).ι.EssSurj := ⟨fun P => by
    obtain ⟨n, x, p, hp, ⟨e⟩⟩ := exists_iso_tuple k P
    exact ⟨⟨_, n, rfl⟩, ⟨e.symm⟩⟩⟩
  exact { }

end Checks.CauchyTuples
