import Canon.Lemmas.Bicategory.GradedWords.Simple

/-!
# Morphisms between words with one multi-index

A word with exactly one multi-index, such as a line or a concatenation of lines, is an
invertible object of the category of words.  The space of morphisms between two such words is
a line when their multi-indices have the same degree and is zero otherwise.

## Main results

* `GradedWords.eq_of_line_iso_line`: isomorphic lines have the same degree.
* `GradedWords.finrank_hom_of_Ix_eq_singleton`: the dimension of the space of morphisms between
  two words with one multi-index each.
* `GradedWords.simple_of_Ix_eq_singleton`: a word with exactly one multi-index is simple.
-/

universe u v

open CategoryTheory Limits

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- A morphism between words with one multi-index each is determined by one entry. -/
theorem hom_ext_of_Ix_eq_singleton {S T : Word G k} {x y : List (G × ℕ)}
    (hS : Ix S.letters = {x}) (hT : Ix T.letters = {y}) {φ ψ : S ⟶ T}
    (h : φ.toFun x y = ψ.toFun x y) : φ = ψ := by
  apply hom_ext_valid
  intro u hu v hv
  rw [hS, Finset.mem_singleton] at hu
  rw [hT, Finset.mem_singleton] at hv
  rw [hu, hv, h]

/-- The morphisms between two words with one multi-index each vanish when the degrees of the
multi-indices differ. -/
theorem eq_zero_of_Ix_eq_singleton {S T : Word G k} {x y : List (G × ℕ)}
    (hS : Ix S.letters = {x}) (hT : Ix T.letters = {y}) (hdeg : deg x ≠ deg y) (φ : S ⟶ T) :
    φ = 0 :=
  hom_ext_of_Ix_eq_singleton hS hT (by rw [φ.eq_zero_of_deg_ne hdeg, zero_toFun])

/-- The entry of a morphism between two words with one multi-index each, as a linear
isomorphism from the space of morphisms to the field, when the multi-indices have the same
degree. -/
def entryEquiv {S T : Word G k} {x y : List (G × ℕ)} (hS : Ix S.letters = {x})
    (hT : Ix T.letters = {y}) (hdeg : deg x = deg y) : (S ⟶ T) ≃ₗ[k] k where
  toFun φ := φ.toFun x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := r • unitHom S T (hS ▸ Finset.mem_singleton_self x)
    (hT ▸ Finset.mem_singleton_self y) hdeg
  left_inv φ := hom_ext_of_Ix_eq_singleton hS hT (by simp [unitHom])
  right_inv r := by simp [unitHom]

/-- The dimension of the space of morphisms between two words with one multi-index each: `1`
when the multi-indices have the same degree, and `0` otherwise. -/
theorem finrank_hom_of_Ix_eq_singleton {S T : Word G k} {x y : List (G × ℕ)}
    (hS : Ix S.letters = {x}) (hT : Ix T.letters = {y}) :
    Module.finrank k (S ⟶ T) = if deg x = deg y then 1 else 0 := by
  by_cases hdeg : deg x = deg y
  · rw [if_pos hdeg, (entryEquiv hS hT hdeg).finrank_eq, Module.finrank_self]
  · rw [if_neg hdeg]
    have : Subsingleton (S ⟶ T) :=
      ⟨fun φ ψ => by
        rw [eq_zero_of_Ix_eq_singleton hS hT hdeg φ, eq_zero_of_Ix_eq_singleton hS hT hdeg ψ]⟩
    exact Module.finrank_zero_of_subsingleton

/-- A word with exactly one multi-index is simple: it is isomorphic to a line. -/
theorem simple_of_Ix_eq_singleton {S : Word G k} {x : List (G × ℕ)} (hS : Ix S.letters = {x}) :
    Simple S :=
  haveI := simple_line (k := k) (deg x)
  Simple.of_iso (isoOfIxEqSingleton hS (Ix_line (deg x)) (by simp))

/-- Isomorphic lines have the same degree. -/
theorem eq_of_line_iso_line {g g' : G} (e : (line g : Word G k) ≅ line g') : g = g' := by
  by_contra hne
  have h0 : e.hom = 0 :=
    eq_zero_of_Ix_eq_singleton (Ix_line g) (Ix_line g') (by simpa using hne) e.hom
  refine not_isZero_line (k := k) g ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← e.hom_inv_id, h0, zero_comp]

/-- A word isomorphic to a word with exactly one multi-index, and with exactly one multi-index
itself, has its multi-index in the same degree. -/
theorem deg_eq_of_iso_of_Ix_eq_singleton {S T : Word G k} {x y : List (G × ℕ)}
    (hS : Ix S.letters = {x}) (hT : Ix T.letters = {y}) (e : S ≅ T) : deg x = deg y := by
  by_contra hne
  have h0 : e.hom = 0 := eq_zero_of_Ix_eq_singleton hS hT hne e.hom
  have := simple_of_Ix_eq_singleton (k := k) hS
  refine Simple.not_isZero S ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← e.hom_inv_id, h0, zero_comp]

/-- The line of degree `g` with the label `n`: a second word isomorphic to the line of degree
`g`, and different from it for `n ≠ 0`. -/
def lineAt (g : G) (n : ℕ) : Word G k :=
  Word.of [{(g, n)}]

omit [AddCommGroup G] [Field k] in
/-- The multi-indices of the line of degree `g` with the label `n` form the set of the one list
`[(g, n)]`. -/
theorem Ix_lineAt (g : G) (n : ℕ) : Ix (lineAt g n : Word G k).letters = {[(g, n)]} := by
  ext u
  change u ∈ Ix [{(g, n)}] ↔ _
  rw [mem_Ix_cons]
  simp

omit [DecidableEq G] [AddCommGroup G] [Field k] in
/-- The line of degree `g` with a label other than zero is not the line of degree `g`. -/
theorem lineAt_ne_line (g : G) {n : ℕ} (hn : n ≠ 0) : (lineAt g n : Word G k) ≠ line g := by
  intro h
  have h1 : ({(g, n)} : Finset (G × ℕ)) = {(g, 0)} := List.head_eq_of_cons_eq h
  exact hn (Prod.mk.inj (Finset.singleton_injective h1)).2

/-- The line with a label is isomorphic to the line of the same degree. -/
def lineAtIso (g : G) (n : ℕ) : (lineAt g n : Word G k) ≅ line g :=
  isoOfIxEqSingleton (Ix_lineAt g n) (Ix_line g) (by simp)

end GradedWords
