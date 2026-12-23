/-
The categories of 1-cells of the pointed line model.
-/
import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.Bicategory.Presemisimple.PointedLineModel

/-!
# The categories of 1-cells of the pointed line model

A category of 1-cells of the pointed line model (`Canon.PointedLineModel.Pt K P`) has a zero
1-cell and at most one more object, the line, whose endomorphisms are the scalars.  The line is
a simple object and every object is a direct sum of at most one simple object, but the line has
no direct sum with itself: these categories are not additive, hence not semisimple.

## Main results

* `Canon.PointedLineModel.simple_of_isLine`: the line is a simple object.
* `Canon.PointedLineModel.isPresemisimple_hom`: every 1-cell is a finite direct sum of simple
  1-cells, and composites of nonzero 2-cells between simple 1-cells are nonzero.
* `Canon.PointedLineModel.not_isSemisimpleCategory_hom`: the category of 1-endomorphisms of an
  object is not semisimple.
-/

open CategoryTheory Bicategory Limits

namespace Canon.PointedLineModel

universe u v

variable {K : Type u} [Field K] {P : Type v} [Preorder P]

/-- A 2-cell of the pointed line model whose scalar is zero is the zero 2-cell. -/
theorem eq_zero_of_val_eq_zero {a b : Pt K P} {f g : a ⟶ b} (x : f ⟶ g) (h : val x = 0) :
    x = 0 :=
  hom_ext (by rw [h, val_zero])

/-- The line is a simple object of its category of 1-cells. -/
theorem simple_of_isLine {a b : Pt K P} (f : a ⟶ b) (h : f.isLine = true) : Simple f where
  mono_isIso_iff_nonzero {Y} g _ := by
    constructor
    · intro hg h0
      have h1 : val (inv g) * val g = one K f.isLine := congrArg val (IsIso.inv_hom_id g)
      have h2 : val g = 0 := by rw [h0, val_zero]
      rw [h2, mul_zero, h] at h1
      simp [one] at h1
    · intro hg
      have hv : val g ≠ 0 := fun h0 => hg (eq_zero_of_val_eq_zero g h0)
      have hY : Y.isLine = true := by
        by_contra hY
        rw [Bool.not_eq_true] at hY
        exact hv (val_eq_zero g (by rw [hY]; rfl))
      refine ⟨cell (val g)⁻¹ (mem_cells_iff.2 fun e => by simp [h, hY] at e), ?_, ?_⟩
      · apply hom_ext
        change val g * (val g)⁻¹ = one K Y.isLine
        rw [mul_inv_cancel₀ hv, hY]
        simp [one]
      · apply hom_ext
        change (val g)⁻¹ * val g = one K f.isLine
        rw [inv_mul_cancel₀ hv, h]
        simp [one]

/-- In a category of 1-cells of the pointed line model, every object is a direct sum of at most
one simple object, and a composite of nonzero 2-cells is nonzero. -/
theorem isPresemisimple_hom (a b : Pt K P) : IsPresemisimple (a ⟶ b) where
  isSemisimpleObject X := by
    by_cases hX : X.isLine = true
    · let c : Bicone fun _ : Fin 1 => X :=
        { pt := X
          π := fun _ => 𝟙 X
          ι := fun _ => 𝟙 X
          ι_π := fun j j' => by
            rw [dif_pos (Subsingleton.elim j j'), Category.comp_id, eqToHom_refl] }
      exact ⟨1, _, c, fun _ => simple_of_isLine X hX,
        ⟨isBilimitOfTotal c (by simp [c])⟩, ⟨Iso.refl _⟩⟩
    · rw [Bool.not_eq_true] at hX
      let c : Bicone fun i : Fin 0 => (i.elim0 : a ⟶ b) :=
        { pt := X
          π := fun i => i.elim0
          ι := fun i => i.elim0
          ι_π := fun i => i.elim0 }
      exact ⟨0, _, c, fun i => i.elim0,
        ⟨isBilimitOfTotal c ((isZero_of_isLine_eq_false X hX).eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩
  comp_ne_zero {X Y Z} _ _ _ f g hf hg h := by
    have h1 : val f * val g = 0 := by rw [← val_comp, h, val_zero]
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact hf (eq_zero_of_val_eq_zero f h0)
    · exact hg (eq_zero_of_val_eq_zero g h0)

/-- The identity 1-cell of an object of the pointed line model has no direct sum with itself. -/
theorem not_hasBinaryBiproduct_id (a : Pt K P) : ¬HasBinaryBiproduct (𝟙 a) (𝟙 a) := fun _ => by
  let i₁ : 𝟙 a ⟶ 𝟙 a ⊞ 𝟙 a := biprod.inl
  let i₂ : 𝟙 a ⟶ 𝟙 a ⊞ 𝟙 a := biprod.inr
  let p₁ : 𝟙 a ⊞ 𝟙 a ⟶ 𝟙 a := biprod.fst
  let p₂ : 𝟙 a ⊞ 𝟙 a ⟶ 𝟙 a := biprod.snd
  have e1 : i₁ ≫ p₁ = 𝟙 (𝟙 a) := biprod.inl_fst
  have e2 : i₁ ≫ p₂ = 0 := biprod.inl_snd
  have e3 : i₂ ≫ p₂ = 𝟙 (𝟙 a) := biprod.inr_snd
  have hid : val (𝟙 (𝟙 a)) = 1 := by simp [one]
  have h1 : val i₁ * val p₁ = 1 := (congrArg val e1).trans hid
  have h2 : val i₁ * val p₂ = 0 := (congrArg val e2).trans (val_zero _ _)
  have h3 : val i₂ * val p₂ = 1 := (congrArg val e3).trans hid
  rcases mul_eq_zero.1 h2 with h0 | h0
  · rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · rw [h0, mul_zero] at h3
    exact zero_ne_one h3

/-- The category of 1-endomorphisms of an object of the pointed line model is not semisimple:
it has no direct sum of the identity 1-cell with itself. -/
theorem not_isSemisimpleCategory_hom (a : Pt K P) : ¬IsSemisimpleCategory (a ⟶ a) := fun h =>
  have := h.toHasFiniteBiproducts
  have := hasBinaryBiproducts_of_finite_biproducts (a ⟶ a)
  not_hasBinaryBiproduct_id a inferInstance

end Canon.PointedLineModel
