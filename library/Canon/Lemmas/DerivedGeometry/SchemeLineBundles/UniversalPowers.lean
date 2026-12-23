import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Slots
import Canon.Lemmas.ClassicalLanglands.Mukai.LineComplex
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.HorizontalUniversal

/-!
# Universal multilinear maps to tensor powers

## Main results

* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.exists_isUniversal_tensorPower`.
-/

universe u

open CategoryTheory AlgebraicGeometry HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.ComplexMultilinearMap

open Scheme.Modules DerivedGeometry

variable {X : Scheme.{u}}

/-- **The universal multilinear map of copies of a module in degree zero** has the tensor power in
degree zero as target. -/
theorem exists_isUniversal_tensorPower (M : X.Modules) (n : ℕ) {ι : Type} [Fintype ι]
    [LinearOrder ι] (hι : Fintype.card ι = n) :
    ∃ u : ComplexMultilinearMap (𝟙 X) (fun _ : ι => (single X.Modules (.up ℤ) 0).obj M)
      ((single X.Modules (.up ℤ) 0).obj (tensorPower M n)), u.IsUniversal := by
  induction n generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hι
    exact ⟨toUnit _ _, isUniversal_toUnit _ _⟩
  | succ n ih =>
    have : Nonempty ι := Fintype.card_pos_iff.1 (hι ▸ n.succ_pos)
    let a₀ : ι := Classical.arbitrary ι
    let π : ι → Fin 2 := fun a => if a = a₀ then 1 else 0
    let e : (Σ j, {a : ι // π a = j}) ≃ ι := Equiv.sigmaFiberEquiv π
    have he : ∀ j, StrictMono fun a : {a : ι // π a = j} => e ⟨j, a⟩ := fun j _ _ h => h
    let C : Fin 2 → CochainComplex X.Modules ℤ :=
      ![(single X.Modules (.up ℤ) 0).obj (tensorPower M n), (single X.Modules (.up ℤ) 0).obj M]
    have key : ∀ j, ∃ u : ComplexMultilinearMap (𝟙 X)
        (fun _ : {a : ι // π a = j} => (single X.Modules (.up ℤ) 0).obj M) (C j),
          u.IsUniversal := by
      refine Fin.forall_fin_two.2 ⟨ih ?_, ?_⟩
      · have h : ∀ a, π a = 0 ↔ a ≠ a₀ := fun a => by by_cases h : a = a₀ <;> simp [π, h]
        rw [Fintype.card_subtype, Finset.filter_congr fun a _ => h a, Finset.filter_ne',
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hι, Nat.add_sub_cancel]
      · let : Unique {a : ι // π a = (1 : Fin 2)} :=
          { default := ⟨a₀, if_pos rfl⟩
            uniq := fun a => Subtype.ext (by_contra fun h => by simpa [π, h] using a.2) }
        exact ⟨ofUnique fun _ : {a : ι // π a = (1 : Fin 2)} => _, isUniversal_ofUnique _⟩
    choose u hu using key
    obtain ⟨i⟩ := nonempty_tensorComplex_single_iso (tensorPower M n) M (add_zero (0 : ℤ))
    have h : ∃ v : ComplexMultilinearMap (𝟙 X ≫ 𝟙 X)
        (fun _ : ι => (single X.Modules (.up ℤ) 0).obj M) (tensorComplex (C 0) (C 1)),
          v.IsUniversal :=
      ⟨comp e he u (toTensor C), isUniversal_comp hu he (isUniversal_toTensor C)⟩
    rw [Category.id_comp] at h
    obtain ⟨v, hv⟩ := h
    exact ⟨mapTarget v i.hom, isUniversal_mapTarget hv i⟩

end AlgebraicGeometry.Scheme.ComplexMultilinearMap
