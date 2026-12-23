import Canon.CategoryTheory.Monoidal.Traced.Compact
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

namespace FGModuleCat.DimSquareWidening

open CategoryTheory MonoidalCategory

/-- `𝔽₂ⁿ` as an object of `C∼` over `ZMod 2`, given that it is positive-dimensional.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
abbrev f2Space (n : ℕ)
    (hn : finrankPos (ZMod 2) (FGModuleCat.of (ZMod 2) (Fin n → ZMod 2)) := by
      show 0 < Module.finrank (ZMod 2) (Fin _ → ZMod 2); rw [Module.finrank_fin_fun]; norm_num) :
    DimSquareSubcategory (ZMod 2) :=
  ⟨⟨FGModuleCat.of (ZMod 2) (Fin n → ZMod 2), hn⟩⟩

/-- The field `ZMod 2` is not `ℝ`: no ring isomorphism joins them (one is finite, the other is
not). This negates, for this field, the source's standing assumption `K = ℝ`.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
theorem not_nonempty_ringEquiv_zmod_two_real : ¬ Nonempty (ZMod 2 ≃+* ℝ) :=
  fun ⟨e⟩ => by
    have : Finite ℝ := Finite.of_equiv (ZMod 2) e.toEquiv
    exact not_finite ℝ

/-- Over `ZMod 2`, `𝔽₂¹ ∼ 𝔽₂⁴` (`1 · 4 = 2²`) and `𝔽₂² ≁ 𝔽₂¹` (`2 · 1` is not a square): `C∼`
over `ZMod 2` has a morphism between spaces of different dimension and none between some
pair of spaces.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
theorem nonempty_hom_one_four_and_isEmpty_hom_two_one :
    Nonempty (f2Space 1 ⟶ f2Space 4) ∧ IsEmpty (f2Space 2 ⟶ f2Space 1) := by
  refine ⟨⟨⟨ObjectProperty.homMk 0, ?_⟩⟩, ⟨fun f => ?_⟩⟩
  · show IsSquare (Module.finrank (ZMod 2) (Fin 1 → ZMod 2) *
      Module.finrank (ZMod 2) (Fin 4 → ZMod 2))
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]; exact ⟨2, rfl⟩
  · have h := f.property
    change IsSquare (Module.finrank (ZMod 2) (Fin 2 → ZMod 2) *
      Module.finrank (ZMod 2) (Fin 1 → ZMod 2)) at h
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    obtain ⟨r, hr⟩ := h
    have hr1 : r ≤ 1 := by nlinarith
    interval_cases r <;> omega

/-- Over `ZMod 2` the unit of `C∼` (the monoidal structure that the declarations give) is related
exactly to the spaces of square dimension: for `n > 0`, `C∼` has a morphism `𝟙 → 𝔽₂ⁿ` iff `n` is a
perfect square.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
theorem nonempty_hom_unit_f2Space_iff (n : ℕ) (hn : 0 < n) :
    Nonempty (𝟙_ (DimSquareSubcategory (ZMod 2)) ⟶ f2Space n
      (by show 0 < Module.finrank (ZMod 2) (Fin n → ZMod 2); rw [Module.finrank_fin_fun]; exact hn))
      ↔ IsSquare n := by
  have e : Module.finrank (ZMod 2) (𝟙_ (FGModuleCat (ZMod 2)) : FGModuleCat (ZMod 2)) = 1 :=
    Module.finrank_self (ZMod 2)
  constructor
  · rintro ⟨f⟩
    have h := f.property
    change IsSquare (Module.finrank (ZMod 2) (𝟙_ (FGModuleCat (ZMod 2)) : FGModuleCat (ZMod 2)) *
      Module.finrank (ZMod 2) (Fin n → ZMod 2)) at h
    rwa [e, Module.finrank_fin_fun, one_mul] at h
  · intro h
    refine ⟨⟨ObjectProperty.homMk 0, ?_⟩⟩
    change IsSquare (Module.finrank (ZMod 2) (𝟙_ (FGModuleCat (ZMod 2)) : FGModuleCat (ZMod 2)) *
      Module.finrank (ZMod 2) (Fin n → ZMod 2))
    rwa [e, Module.finrank_fin_fun, one_mul]

/-- `C∼` over `ZMod 2` is the instance that the source excludes, and its relation is not trivial
there: `𝔽₂¹ ∼ 𝔽₂⁴` and `𝔽₂² ≁ 𝔽₂¹`, while `ZMod 2` is not (isomorphic to) `ℝ`.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
theorem zmod_two_instance_and_not_real :
    (Nonempty (f2Space 1 ⟶ f2Space 4) ∧ IsEmpty (f2Space 2 ⟶ f2Space 1)) ∧
      ¬ Nonempty (ZMod 2 ≃+* ℝ) :=
  ⟨nonempty_hom_one_four_and_isEmpty_hom_two_one, not_nonempty_ringEquiv_zmod_two_real⟩

/-- Over `ℝ`, for positive-dimensional `A` and `B`, `A ∼ B` holds iff `dim(A ⊗ B)` is a perfect
square. The zero space, included in the printed statement, is
not treated here.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
theorem dimSquareRel_real_iff {X Y : (finrankPos ℝ).FullSubcategory} (f : X ⟶ Y) :
    dimSquareRel ℝ f ↔ ∃ m : ℕ, Module.finrank ℝ (X ⊗ Y).obj = m ^ 2 := by
  have h : Module.finrank ℝ (X ⊗ Y).obj = Module.finrank ℝ X.obj * Module.finrank ℝ Y.obj :=
    Module.finrank_tensorProduct (R := ℝ) (S := ℝ) (M := X.obj) (M' := Y.obj)
  show IsSquare (Module.finrank ℝ X.obj * Module.finrank ℝ Y.obj) ↔ _
  rw [h]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm, sq]⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm, sq]⟩

end FGModuleCat.DimSquareWidening
