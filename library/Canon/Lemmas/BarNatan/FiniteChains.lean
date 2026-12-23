/-
Chains of finite length are formal complexes.
-/
import Canon.BarNatan.FormalComplex

/-!
# Chains of finite length are formal complexes

Over a category with a zero object the formal complexes of `BarNatan.Kom` are the finite chains
`Ωᵃ ⟶ Ωᵃ⁺¹ ⟶ ⋯ ⟶ Ωᵇ` of objects and morphisms with `d ≫ d = 0`.

* `BarNatan.Kom.exists_chain_iso`: every finite chain is one.
* `BarNatan.Kom.nonempty_iso_of_chain`: two formal complexes with the same chain are isomorphic.
-/

open CategoryTheory Limits

open scoped ZeroObject

namespace BarNatan.Kom

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {a b : ℤ}

/-- **Every chain of finite length is a formal complex.**  Objects `X r`, `a ≤ r ≤ b`, and morphisms
between neighbours with `d ≫ d = 0` are, over a category with a zero object, the terms and the
differentials of a formal complex whose other terms are zero objects. -/
theorem exists_chain_iso [HasZeroObject C] (X : ℤ → C) (d : ∀ r, X r ⟶ X (r + 1))
    (hd : ∀ r, a ≤ r → r + 1 + 1 ≤ b → d r ≫ d (r + 1) = 0) :
    ∃ (K : Kom C) (e : ∀ r, a ≤ r ∧ r ≤ b → (K.obj.X r ≅ X r)),
      (∀ r (h : a ≤ r ∧ r ≤ b) (h' : a ≤ r + 1 ∧ r + 1 ≤ b),
        K.obj.d r (r + 1) ≫ (e (r + 1) h').hom = (e r h).hom ≫ d r) ∧
      ∀ r, r < a ∨ b < r → IsZero (K.obj.X r) := by
  classical
  have h0 (r : ℤ) (h : a ≤ r ∧ r ≤ b) : (if a ≤ r ∧ r ≤ b then X r else (0 : C)) = X r := if_pos h
  have hz (r : ℤ) (h : r < a ∨ b < r) : IsZero (if a ≤ r ∧ r ≤ b then X r else (0 : C)) := by
    rw [if_neg (by omega)]
    exact isZero_zero C
  let D (r : ℤ) : (if a ≤ r ∧ r ≤ b then X r else (0 : C)) ⟶
      (if a ≤ r + 1 ∧ r + 1 ≤ b then X (r + 1) else (0 : C)) :=
    if h : a ≤ r ∧ r + 1 ≤ b then
      eqToHom (h0 r ⟨h.1, by omega⟩) ≫ d r ≫ eqToHom (h0 (r + 1) ⟨by omega, h.2⟩).symm
    else 0
  have hD (r : ℤ) : D r ≫ D (r + 1) = 0 := by
    by_cases h : a ≤ r ∧ r + 1 + 1 ≤ b
    · simp only [D, dif_pos (show a ≤ r ∧ r + 1 ≤ b by omega),
        dif_pos (show a ≤ r + 1 ∧ r + 1 + 1 ≤ b by omega), Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hd r h.1 h.2]
      simp
    · by_cases h' : a ≤ r ∧ r + 1 ≤ b
      · rw [show D (r + 1) = 0 from dif_neg (by omega), comp_zero]
      · rw [show D r = 0 from dif_neg h', zero_comp]
  have hK (r : ℤ) (h : a ≤ r ∧ r + 1 ≤ b) : (CochainComplex.of _ D hD).d r (r + 1) =
      eqToHom (h0 r ⟨h.1, by omega⟩) ≫ d r ≫ eqToHom (h0 (r + 1) ⟨by omega, h.2⟩).symm :=
    (CochainComplex.of_d _ D r).trans (dif_pos h)
  refine ⟨⟨CochainComplex.of _ D hD, a, b, hz⟩, fun r h => eqToIso (h0 r h), fun r h h' => ?_, hz⟩
  exact (congrArg (· ≫ eqToHom (h0 (r + 1) h')) (hK r ⟨h.1, h'.2⟩)).trans (by simp)

/-- **A formal complex is determined by its chain**: two of them that are zero outside `a ≤ r ≤ b`
and have isomorphic chains there are isomorphic. -/
theorem nonempty_iso_of_chain {K L : Kom C} (hK : ∀ r, r < a ∨ b < r → IsZero (K.obj.X r))
    (hL : ∀ r, r < a ∨ b < r → IsZero (L.obj.X r))
    (e : ∀ r, a ≤ r ∧ r ≤ b → (K.obj.X r ≅ L.obj.X r))
    (he : ∀ r (h : a ≤ r ∧ r ≤ b) (h' : a ≤ r + 1 ∧ r + 1 ≤ b),
      K.obj.d r (r + 1) ≫ (e (r + 1) h').hom = (e r h).hom ≫ L.obj.d r (r + 1)) :
    Nonempty (K ≅ L) := by
  classical
  refine ⟨(finiteLength C).isoMk (HomologicalComplex.Hom.isoOfComponents (fun r =>
    if h : a ≤ r ∧ r ≤ b then e r h else
      (hK r (by omega)).iso (hL r (by omega))) ?_)⟩
  rintro r _ rfl
  by_cases h : a ≤ r ∧ r + 1 ≤ b
  · rw [dif_pos (show a ≤ r ∧ r ≤ b by omega), dif_pos (show a ≤ r + 1 ∧ r + 1 ≤ b by omega)]
    exact (he r _ _).symm
  · by_cases h' : r < a ∨ b < r
    · exact (hK r h').eq_of_src _ _
    · exact (hL (r + 1) (by omega)).eq_of_tgt _ _

end BarNatan.Kom
