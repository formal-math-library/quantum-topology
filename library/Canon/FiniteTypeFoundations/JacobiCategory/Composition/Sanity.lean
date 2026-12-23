import Canon.FiniteTypeFoundations.JacobiCategory.Composition
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PairingValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PartsValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree

/-!
# Tests for the composition of the category of top-substantial diagrams

The composition is the gluing of series, struts compose along the middle colour, and the category
is neither thin nor discrete.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi CategoryTheory DiagramSpace

namespace JacobiCategoryCompositionSanity

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The objects are the natural numbers, one for each. -/
theorem object_bijective : Function.Bijective (fun n : ℕ => (TsAObj.of (k := k) n : TsACat k)) :=
  ⟨fun _ _ h => congrArg (TsAObj.genus (k := k)) h, fun a => ⟨TsAObj.genus (k := k) a, rfl⟩⟩

/-- The morphisms from `g` to `f` are the top-substantial series from `g` to `f`. -/
theorem hom_eq (g f : ℕ) : ((TsAObj.of g : TsAObj k) ⟶ TsAObj.of f) = TsA k g f := rfl

/-- The bundled category has these objects, morphisms, composites and identities. -/
theorem tsACat_eq {a b c : TsACat k} (y : a ⟶ b) (x : b ⟶ c) :
    (a ⟶ b) = TsA k (TsAObj.genus (k := k) a) (TsAObj.genus (k := k) b) ∧
      y ≫ x = TsA.comp (g := TsAObj.genus (k := k) b) x y ∧
      (𝟙 a : a ⟶ a) = TsA.id k (TsAObj.genus (k := k) a) :=
  ⟨rfl, rfl, rfl⟩

/-- The composite `y ≫ x` is `x ∘ y`, and the identity is the exponential of struts. -/
theorem category_operations {h g f : ℕ} (y : (TsAObj.of h : TsAObj k) ⟶ TsAObj.of g)
    (x : (TsAObj.of g : TsAObj k) ⟶ TsAObj.of f) :
    y ≫ x = TsA.comp x y ∧ 𝟙 (TsAObj.of g : TsAObj k) = TsA.id k g :=
  ⟨rfl, rfl⟩

/-- Every natural number is an object, zero included. -/
theorem genus_surjective : ∀ n : ℕ, ∃ a : TsACat ℚ, TsAObj.genus (k := ℚ) a = n :=
  fun n => ⟨TsAObj.of (k := ℚ) n, rfl⟩

/-- The empty diagram is an endomorphism of `1`. -/
def emptyEnd : (TsAObj.of 1 : TsAObj ℚ) ⟶ TsAObj.of 1 :=
  ⟨1, JacobiSeries.one_mem_substantial _⟩

/-- The empty diagram is not the identity of `1`: the category is not thin. -/
theorem emptyEnd_ne_id : emptyEnd ≠ 𝟙 (TsAObj.of 1 : TsAObj ℚ) := by
  intro h
  have h1 : GradedCompletion.component _ 1 (1 : JacobiSeries ℚ (Fin 1 ⊕ Fin 1)) =
      GradedCompletion.component _ 1 (TsA.id ℚ 1).1 :=
    congrArg (fun z : TsA ℚ 1 1 => GradedCompletion.component _ 1 z.1) h
  simp only [GradedCompletion.component_one, if_neg (show (1 : ℕ) ≠ 0 by decide), TsA.id,
    JacobiSeries.component_exp_ofHomogeneous] at h1
  have h' := congrArg (crossEval ℚ fun _ _ => 1) h1
  simp [crossEval_strut] at h'

/-- The bundled category is not thin. -/
theorem tsACat_not_thin : ∃ (a : TsACat ℚ) (x y : a ⟶ a), x ≠ y :=
  ⟨TsAObj.of (k := ℚ) 1, emptyEnd, _, emptyEnd_ne_id⟩

/-- The strut from the top colour to the bottom colour, as an endomorphism of `1`. -/
def strutEnd : (TsAObj.of 1 : TsAObj ℚ) ⟶ TsAObj.of 1 :=
  ⟨GradedCompletion.ofHomogeneous (degreePart ℚ (Fin 1 ⊕ Fin 1)) 1
      ⟨strut ℚ (Sum.inl 0) (Sum.inr 0), strut_mem_degreePart _ _⟩, by
    refine JacobiSeries.mem_substantial.mpr fun d => ?_
    rw [GradedCompletion.component_ofHomogeneous]
    split_ifs
    · exact of_mem_substantialPart (V := Empty) (L := Fin 2) (by simp [isSubstantial_strut_iff])
    · exact Submodule.zero_mem _⟩

/-- Two such struts compose to a strut in degree one. -/
theorem component_one_strutEnd_comp :
    GradedCompletion.component _ 1 (strutEnd ≫ strutEnd).1 =
      strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) := by
  classical
  show GradedCompletion.component _ 1 (TsA.comp (g := 1) strutEnd strutEnd).1 = _
  simp only [TsA.comp, strutEnd, JacobiSeries.recolour, GradedCompletion.component_map,
    JacobiSeries.component_pairing, GradedCompletion.component_ofHomogeneous]
  rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1]
  · simp only [if_true, recolour_strut, Sum.swap_inl, Sum.swap_inr]
    rw [strut_swap (Sum.inr 0) (Sum.inl 0), pairing_strut_strut, strut_eq_of_strutGraph,
      degreeProj_of, if_pos (by simp), ← strut_eq_of_strutGraph, recolour_strut, Sum.swap_inl,
      Sum.swap_inr, strut_swap]
  · intro j _ hj
    simp [hj]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The composition of `TsACat.category` sends two struts to their strut through the middle. -/
theorem category_comp_strutEnd :
    GradedCompletion.component _ 1
        ((TsACat.category (k := ℚ)).comp strutEnd strutEnd).1 =
      strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) :=
  component_one_strutEnd_comp

/-- The identity of `TsACat.category` at `1` is not the empty diagram. -/
theorem category_id_ne : emptyEnd ≠ (TsACat.category (k := ℚ)).id (TsAObj.of 1) :=
  emptyEnd_ne_id

/-- A strut between two bottom colours followed by the empty diagram has no term of degree one:
its two bottom legs meet nothing. -/
theorem category_comp_bottom :
    GradedCompletion.component _ 1
        ((TsACat.category (k := ℚ)).comp (X := TsAObj.of 1) (Y := TsAObj.of 1) (Z := TsAObj.of 1)
          (⟨GradedCompletion.ofHomogeneous (degreePart ℚ (Fin 1 ⊕ Fin 1)) 1
              ⟨strut ℚ (Sum.inr 0) (Sum.inr 0), strut_mem_degreePart _ _⟩,
            JacobiSeries.ofHomogeneous_mem_substantial 1 (strut_mem_substantialPart (by simp))⟩ :
            TsA ℚ 1 1)
          (⟨1, JacobiSeries.one_mem_substantial _⟩ : TsA ℚ 1 1)).1 = 0 := by
  classical
  change GradedCompletion.component _ 1 (TsA.comp (⟨_, _⟩ : TsA ℚ 1 1) (⟨_, _⟩ : TsA ℚ 1 1)).1 = 0
  simp only [TsA.comp, map_one, JacobiSeries.recolour, GradedCompletion.component_map,
    JacobiSeries.component_pairing, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_one]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 1]
  · simp only [if_true]
    rw [one_def, strut_eq_of_strutGraph, pairing_of_of_eq_zero _ _
      ⟨fun φ => (φ.1.symm ⟨(0 : Fin 2), rfl⟩).1.elim0⟩, map_zero, map_zero]
  · intro j _ hj
    simp [hj]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The bundled category composes in this order too: the bottom strut followed by the empty
diagram has no term of degree one. -/
theorem tsACat_comp_bottom :
    GradedCompletion.component _ 1
        (CategoryStruct.comp (obj := TsACat ℚ) (X := TsAObj.of (k := ℚ) 1) (Y := TsAObj.of (k := ℚ) 1)
          (Z := TsAObj.of (k := ℚ) 1)
          (⟨GradedCompletion.ofHomogeneous (degreePart ℚ (Fin 1 ⊕ Fin 1)) 1
              ⟨strut ℚ (Sum.inr 0) (Sum.inr 0), strut_mem_degreePart _ _⟩,
            JacobiSeries.ofHomogeneous_mem_substantial 1 (strut_mem_substantialPart (by simp))⟩ :
            TsA ℚ 1 1)
          (⟨1, JacobiSeries.one_mem_substantial _⟩ : TsA ℚ 1 1)).1 = 0 :=
  category_comp_bottom

end JacobiCategoryCompositionSanity

end FiniteTypeFoundations

end
