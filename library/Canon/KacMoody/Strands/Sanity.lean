/-
Tests for the 2-categories `Ũ⁻`, `U⁻` and `U⁺`.
-/
import Canon.KacMoody.StandardDatum
import Canon.KacMoody.Strands
import Canon.Lemmas.KacMoody.Strands

/-!
# Tests for the 2-categories `Ũ⁻`, `U⁻` and `U⁺`

The three 2-categories are the entries of `KacMoody.strandTwoCategories k α Q`, named
`UTildeMinus k α Q`, `UMinus k α Q` and `UPlus k α Q`.  The sequence of strands of a word `w` is
`UMinus.F k α Q w h` in `U⁻`, `UPlus.E k α Q w h` in `U⁺` and `UTildeMinus.F k α Q w h` in `Ũ⁻`;
`UMinus.dot k α Q u i v h` is the dot on the strand of colour `i` between the words `u` and `v`,
and `UMinus.cross k α Q u i j v h` the crossing of the strands of colours `i`, `j` there.

* Objects and 1-morphisms: every object is a weight exactly once; the 1-morphisms of `U⁻` and
  of `Ũ⁻` from `λ` to `μ` are the words with `λ - ∑ α = μ`, those of `U⁺` the words with
  `λ + ∑ α = μ`; composition concatenates words; for `sl₂` no 1-morphism of `U⁻` goes from `0`
  to `2`, and one of `U⁺` does; `U⁺` for the roots `α` is `U⁻` for the roots `-α`.
* The relations of `U⁻` and `U⁺`: two strands of one colour that cross twice give zero; the
  two nil Hecke relations between a dot and a crossing of strands of one colour; dots slide
  through crossings of strands of different colours; two strands of different colours that
  cross twice give `Q`, which is the sum of the two dots when `Q i j = u + v` and the identity
  when `Q i j = 1`, as for the matrix `KacMoody.standardDatum` of Khovanov and Lauda of a
  Cartan datum when `a i j = a j i = -1` and when `a i j = 0`; the two ways of crossing three
  strands agree.
* Non-degeneracy, for one colour over a nontrivial ring: the identity of two strands and their
  crossing are not zero, and the dot is not a multiple of the identity.
* `Ũ⁻` has no relations and does not depend on `Q`: over a nontrivial ring no dot and no
  crossing is zero, and two strands of one colour that cross twice do not give zero; the
  strict 2-functor from `Ũ⁻` to `U⁻` is the identity on weights and words, sends dots and
  crossings to dots and crossings, is surjective on 2-morphisms and kills the square of a
  crossing of strands of one colour.
-/

namespace KacMoody.StrandsSanity

universe u v w

open CategoryTheory PresentedBicategory Bicategory

open KacMoody.strandTwoCategories

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-! ### Objects and 1-morphisms -/

/-- Every object of `U⁻` is a weight exactly once. -/
theorem UMinus_obj_bijective : Function.Bijective (UMinus.obj k α Q) :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun a => ⟨a.1, rfl⟩⟩

/-- Every object of `U⁺` is a weight exactly once. -/
theorem UPlus_obj_bijective : Function.Bijective (UPlus.obj k α Q) :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun a => ⟨a.1, rfl⟩⟩

/-- Every object of `Ũ⁻` is a weight exactly once. -/
theorem UTildeMinus_obj_bijective : Function.Bijective (UTildeMinus.obj k α Q) :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun a => ⟨a.1, rfl⟩⟩

/-- The 1-morphisms of `U⁻` from `λ` to `μ` are the sequences `F_{i₁} ⋯ F_{iₙ}` of downward
strands with `μ = λ - α i₁ - ⋯ - α iₙ`: each strand `F_i` lowers the weight by `α i`. -/
theorem UMinus_exists_hom_word_eq_iff (lam mu : X) (w : List I) :
    (∃ f : UMinus.obj k α Q lam ⟶ UMinus.obj k α Q mu, UMinus.word f = w) ↔
      lam - (w.map α).sum = mu := by
  rw [← wordAct_neg_eq]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun h => ⟨UMinus.F k α Q w h, rfl⟩⟩

/-- The 1-morphisms of `U⁺` from `λ` to `μ` are the sequences `E_{i₁} ⋯ E_{iₙ}` of upward
strands with `μ = λ + α i₁ + ⋯ + α iₙ`: each strand `E_i` raises the weight by `α i`. -/
theorem UPlus_exists_hom_word_eq_iff (lam mu : X) (w : List I) :
    (∃ f : UPlus.obj k α Q lam ⟶ UPlus.obj k α Q mu, UPlus.word f = w) ↔
      lam + (w.map α).sum = mu := by
  rw [← wordAct_add_eq]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun h => ⟨UPlus.E k α Q w h, rfl⟩⟩

/-- The 1-morphisms of `Ũ⁻` from `λ` to `μ` are the sequences of downward strands with
`μ = λ - α i₁ - ⋯ - α iₙ`. -/
theorem UTildeMinus_exists_hom_word_eq_iff (lam mu : X) (w : List I) :
    (∃ f : UTildeMinus.obj k α Q lam ⟶ UTildeMinus.obj k α Q mu, UTildeMinus.word f = w) ↔
      lam - (w.map α).sum = mu := by
  rw [← wordAct_neg_eq]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun h => ⟨UTildeMinus.F k α Q w h, rfl⟩⟩

/-- A word of downward strands leads from `λ` to `μ` in `U⁻` and in `Ũ⁻` when
`μ = λ - α i₁ - ⋯ - α iₙ`, and a word of upward strands leads from `λ` to `μ` in `U⁺` when
`μ = λ + α i₁ + ⋯ + α iₙ`. -/
theorem leads_iff (lam mu : X) (w : List I) :
    (UMinus.Leads k α Q w lam mu ↔ lam - (w.map α).sum = mu) ∧
      (UTildeMinus.Leads k α Q w lam mu ↔ lam - (w.map α).sum = mu) ∧
      (UPlus.Leads k α Q w lam mu ↔ lam + (w.map α).sum = mu) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← wordAct_neg_eq]
    exact Iff.rfl
  · rw [← wordAct_neg_eq]
    exact Iff.rfl
  · rw [← wordAct_add_eq]
    exact Iff.rfl

/-- The word of the sequence of strands of a word is that word. -/
theorem word_F_and_word_E {lam mu : X} (w : List I) (h : UMinus.Leads k α Q w lam mu)
    (h' : UPlus.Leads k α Q w lam mu) :
    UMinus.word (UMinus.F k α Q w h) = w ∧ UPlus.word (UPlus.E k α Q w h') = w :=
  ⟨rfl, rfl⟩

/-- A 1-morphism of `U⁻` is determined by its word. -/
theorem UMinus_hom_ext {a b : UMinus k α Q} (f g : a ⟶ b)
    (h : UMinus.word f = UMinus.word g) : f = g :=
  Subtype.ext h

/-- In `U⁻` the word of a composite is the word of the second 1-morphism followed by the word
of the first, and the word of an identity is empty. -/
theorem UMinus_word_comp_and_word_id {a b c : UMinus k α Q} (f : a ⟶ b) (g : b ⟶ c) :
    UMinus.word (f ≫ g) = UMinus.word g ++ UMinus.word f ∧ UMinus.word (𝟙 a) = [] :=
  ⟨rfl, rfl⟩

/-- In `U⁺` the word of a composite is the word of the second 1-morphism followed by the word
of the first, and the word of an identity is empty. -/
theorem UPlus_word_comp_and_word_id {a b c : UPlus k α Q} (f : a ⟶ b) (g : b ⟶ c) :
    UPlus.word (f ≫ g) = UPlus.word g ++ UPlus.word f ∧ UPlus.word (𝟙 a) = [] :=
  ⟨rfl, rfl⟩

/-- `U⁺` for the roots `α i` is `U⁻` for the roots `-α i`: an upward strand of colour `i` raises
the weight by `α i`, and a downward strand lowers it. -/
theorem UPlus_eq_UMinus_neg : UPlus k α Q = UMinus k (fun i => -α i) Q := by
  show Strands k α _ = Strands k (fun i => - -α i) _
  simp only [neg_neg]

/-- For `sl₂`, with weights `ℤ` and the simple root `2`: in `U⁻` the strand `F` goes from `0` to
`-2` and no 1-morphism goes from `0` to `2`; in `U⁺` the strand `E` goes from `0` to `2`. -/
theorem UMinus_and_UPlus_sl2 (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    Nonempty (UMinus.obj k (fun _ : Unit => (2 : ℤ)) Q 0 ⟶
        UMinus.obj k (fun _ : Unit => (2 : ℤ)) Q (-2)) ∧
      IsEmpty (UMinus.obj k (fun _ : Unit => (2 : ℤ)) Q 0 ⟶
        UMinus.obj k (fun _ : Unit => (2 : ℤ)) Q 2) ∧
      Nonempty (UPlus.obj k (fun _ : Unit => (2 : ℤ)) Q 0 ⟶
        UPlus.obj k (fun _ : Unit => (2 : ℤ)) Q 2) := by
  refine ⟨⟨UMinus.F k _ Q [()] rfl⟩, ⟨fun f => ?_⟩, ⟨UPlus.E k _ Q [()] rfl⟩⟩
  have h := (UMinus_exists_hom_word_eq_iff k (fun _ : Unit => (2 : ℤ)) Q 0 2
    (UMinus.word f)).1 ⟨f, rfl⟩
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, zero_sub] at h
  omega

/-! ### The relations of `U⁻` -/

section Minus

variable {k α Q} {i j l : I} {lam mu : X}

/-- In `U⁻`, two downward strands of one colour that cross twice give zero. -/
theorem UMinus_cross_comp_cross_self (h : lam + -α i + -α i = mu) :
    UMinus.cross k α Q [] i i [] h ≫ UMinus.cross k α Q [] i i [] h = 0 :=
  Strands.cross_comp_cross_self (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) i h

/-- In `U⁻`, on two strands of one colour: the dot on the first strand followed by the crossing,
minus the crossing followed by the dot on the second strand, is the identity. -/
theorem UMinus_dot_comp_cross_self (h : lam + -α i + -α i = mu) :
    (UMinus.dot k α Q [] i [i] h ≫ UMinus.cross k α Q [] i i [] h :
        UMinus.F k α Q [i, i] h ⟶ UMinus.F k α Q [i, i] h) -
      (UMinus.cross k α Q [] i i [] h ≫ UMinus.dot k α Q [i] i [] h :
        UMinus.F k α Q [i, i] h ⟶ UMinus.F k α Q [i, i] h) = 𝟙 _ :=
  Strands.dot_comp_cross_self (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) i h

/-- In `U⁻`, on two strands of one colour: the dot on the second strand followed by the
crossing, minus the crossing followed by the dot on the first strand, is minus the identity. -/
theorem UMinus_dot_comp_cross_self' (h : lam + -α i + -α i = mu) :
    (UMinus.dot k α Q [i] i [] h ≫ UMinus.cross k α Q [] i i [] h :
        UMinus.F k α Q [i, i] h ⟶ UMinus.F k α Q [i, i] h) -
      (UMinus.cross k α Q [] i i [] h ≫ UMinus.dot k α Q [] i [i] h :
        UMinus.F k α Q [i, i] h ⟶ UMinus.F k α Q [i, i] h) = -𝟙 _ :=
  Strands.dot_comp_cross_self' (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) i h

/-- In `U⁻`, a dot on the first of two strands of different colours slides through their
crossing, onto the second strand. -/
theorem UMinus_dot_comp_cross (hij : i ≠ j) (h : lam + -α j + -α i = mu) :
    (UMinus.dot k α Q [] i [j] h ≫ UMinus.cross k α Q [] i j [] h :
        UMinus.F k α Q [i, j] h ⟶ _) =
      UMinus.cross k α Q [] i j [] h ≫ UMinus.dot k α Q [j] i [] _ :=
  Strands.dot_comp_cross (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij h

/-- In `U⁻`, a dot on the second of two strands of different colours slides through their
crossing, onto the first strand. -/
theorem UMinus_dot_comp_cross' (hij : i ≠ j) (h : lam + -α j + -α i = mu) :
    (UMinus.dot k α Q [i] j [] h ≫ UMinus.cross k α Q [] i j [] h :
        UMinus.F k α Q [i, j] h ⟶ _) =
      UMinus.cross k α Q [] i j [] h ≫ UMinus.dot k α Q [] j [i] _ :=
  Strands.dot_comp_cross' (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij h

/-- In `U⁻`, two strands of different colours `i`, `j` that cross twice give `Q i j` in the dot
on the first strand and the dot on the second: the sum over the monomials `c u^p v^q` of `Q i j`
of `c` times `p` dots on the first strand followed by `q` dots on the second. -/
theorem UMinus_cross_comp_cross (hij : i ≠ j) (h : lam + -α j + -α i = mu) :
    (UMinus.cross k α Q [] i j [] h ≫ UMinus.cross k α Q [] j i [] _ :
        UMinus.F k α Q [i, j] h ⟶ UMinus.F k α Q [i, j] h) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        ((End.of (UMinus.dot k α Q [] i [j] h :
            UMinus.F k α Q [i, j] h ⟶ UMinus.F k α Q [i, j] h) ^ m 0) ≫
          (End.of (UMinus.dot k α Q [i] j [] h :
            UMinus.F k α Q [i, j] h ⟶ UMinus.F k α Q [i, j] h) ^ m 1)) :=
  Strands.cross_comp_cross (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij h

/-- In `U⁻`, when `Q i j = u + v`, as for two vertices joined by one edge, two strands of
colours `i ≠ j` that cross twice give the dot on the first strand plus the dot on the second. -/
theorem UMinus_cross_comp_cross_of_eq_X_add_X (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1) (h : lam + -α j + -α i = mu) :
    (UMinus.cross k α Q [] i j [] h ≫ UMinus.cross k α Q [] j i [] _ :
        UMinus.F k α Q [i, j] h ⟶ UMinus.F k α Q [i, j] h) =
      HAdd.hAdd (α := UMinus.F k α Q [i, j] h ⟶ UMinus.F k α Q [i, j] h)
        (β := UMinus.F k α Q [i, j] h ⟶ UMinus.F k α Q [i, j] h)
        (UMinus.dot k α Q [] i [j] h) (UMinus.dot k α Q [i] j [] h) :=
  Strands.cross_comp_cross_of_eq_X_add_X (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij hQ h

/-- In `U⁻`, when `Q i j = 1`, as for two vertices not joined by an edge, two strands of colours
`i ≠ j` that cross twice give the identity. -/
theorem UMinus_cross_comp_cross_of_eq_one (hij : i ≠ j) (hQ : Q i j = 1)
    (h : lam + -α j + -α i = mu) :
    (UMinus.cross k α Q [] i j [] h ≫ UMinus.cross k α Q [] j i [] _ :
        UMinus.F k α Q [i, j] h ⟶ UMinus.F k α Q [i, j] h) = 𝟙 _ :=
  Strands.cross_comp_cross_of_eq_one (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij hQ h

/-- For the matrix `Q` of Khovanov and Lauda of a Cartan datum with Cartan matrix `a`: in `U⁻`,
two strands of colours `i ≠ j` with `a i j = 0` that cross twice give the identity. -/
theorem UMinus_standardDatum_cross_comp_cross_of_cartan_eq_zero
    (C : QuantumGroup.CartanDatum I) (hij : i ≠ j) (hC : C.cartan i j = 0)
    (h : lam + -α j + -α i = mu) :
    (UMinus.cross k α (standardDatum k C) [] i j [] h ≫
        UMinus.cross k α (standardDatum k C) [] j i [] _ :
      UMinus.F k α (standardDatum k C) [i, j] h ⟶ UMinus.F k α (standardDatum k C) [i, j] h) =
      𝟙 _ :=
  UMinus_cross_comp_cross_of_eq_one hij (by simp [standardDatum, hij, hC]) h

/-- For the matrix `Q` of Khovanov and Lauda of a Cartan datum with Cartan matrix `a`: in `U⁻`,
two strands of colours `i ≠ j` with `a i j = a j i = -1` that cross twice give the dot on the
first strand plus the dot on the second. -/
theorem UMinus_standardDatum_cross_comp_cross_of_cartan_eq_neg_one
    (C : QuantumGroup.CartanDatum I) (hij : i ≠ j) (hC : C.cartan i j = -1)
    (hC' : C.cartan j i = -1) (h : lam + -α j + -α i = mu) :
    (UMinus.cross k α (standardDatum k C) [] i j [] h ≫
        UMinus.cross k α (standardDatum k C) [] j i [] _ :
      UMinus.F k α (standardDatum k C) [i, j] h ⟶ UMinus.F k α (standardDatum k C) [i, j] h) =
      HAdd.hAdd
        (α := UMinus.F k α (standardDatum k C) [i, j] h ⟶ UMinus.F k α (standardDatum k C) [i, j] h)
        (β := UMinus.F k α (standardDatum k C) [i, j] h ⟶ UMinus.F k α (standardDatum k C) [i, j] h)
        (UMinus.dot k α (standardDatum k C) [] i [j] h)
        (UMinus.dot k α (standardDatum k C) [i] j [] h) :=
  UMinus_cross_comp_cross_of_eq_X_add_X hij (by simp [standardDatum, hij, hC, hC']) h

/-- In `U⁻`, the two ways of crossing three strands of colours `i`, `j`, `l` agree when `i ≠ l`,
and when the three colours are equal. -/
theorem UMinus_cross_braid (hijl : i ≠ l ∨ (i = j ∧ j = l))
    (h : lam + -α l + -α j + -α i = mu) :
    (UMinus.cross k α Q [] i j [l] h ≫ UMinus.cross k α Q [j] i l [] _ ≫
          UMinus.cross k α Q [] j l [i] _ :
        UMinus.F k α Q [i, j, l] h ⟶ UMinus.F k α Q [l, j, i] _) =
      UMinus.cross k α Q [i] j l [] h ≫ UMinus.cross k α Q [] i l [j] _ ≫
        UMinus.cross k α Q [l] i j [] _ :=
  Strands.cross_braid (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) hijl h

/-- In `U⁻`, when `Q i j = u + v`, the two ways of crossing three strands of colours `i`, `j`,
`i` with `i ≠ j` do not agree: they differ by the identity, the divided difference of `u + v`
in its first variable. -/
theorem UMinus_cross_braid_of_eq_X_add_X (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1) (h : lam + -α i + -α j + -α i = mu) :
    (UMinus.cross k α Q [] i j [i] h ≫ UMinus.cross k α Q [j] i i [] _ ≫
          UMinus.cross k α Q [] j i [i] _ :
        UMinus.F k α Q [i, j, i] h ⟶ UMinus.F k α Q [i, j, i] h) -
      (UMinus.cross k α Q [i] j i [] h ≫ UMinus.cross k α Q [] i i [j] _ ≫
          UMinus.cross k α Q [i] i j [] _ :
        UMinus.F k α Q [i, j, i] h ⟶ UMinus.F k α Q [i, j, i] h) = 𝟙 _ :=
  Strands.cross_braid_of_eq_X_add_X (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij hQ h

end Minus

/-! ### The relations of `U⁺` -/

section Plus

variable {k α Q} {i j : I} {lam mu : X}

/-- In `U⁺`, two upward strands of one colour that cross twice give zero. -/
theorem UPlus_cross_comp_cross_self (h : lam + α i + α i = mu) :
    UPlus.cross k α Q [] i i [] h ≫ UPlus.cross k α Q [] i i [] h = 0 :=
  Strands.cross_comp_cross_self (a := UPlus.obj k α Q lam) (b := UPlus.obj k α Q mu)
    (fun _ _ => subset_rfl) i h

/-- In `U⁺`, on two strands of one colour: the dot on the first strand followed by the crossing,
minus the crossing followed by the dot on the second strand, is the identity. -/
theorem UPlus_dot_comp_cross_self (h : lam + α i + α i = mu) :
    (UPlus.dot k α Q [] i [i] h ≫ UPlus.cross k α Q [] i i [] h :
        UPlus.E k α Q [i, i] h ⟶ UPlus.E k α Q [i, i] h) -
      (UPlus.cross k α Q [] i i [] h ≫ UPlus.dot k α Q [i] i [] h :
        UPlus.E k α Q [i, i] h ⟶ UPlus.E k α Q [i, i] h) = 𝟙 _ :=
  Strands.dot_comp_cross_self (a := UPlus.obj k α Q lam) (b := UPlus.obj k α Q mu)
    (fun _ _ => subset_rfl) i h

/-- In `U⁺`, a dot on the first of two strands of different colours slides through their
crossing, onto the second strand. -/
theorem UPlus_dot_comp_cross (hij : i ≠ j) (h : lam + α j + α i = mu) :
    (UPlus.dot k α Q [] i [j] h ≫ UPlus.cross k α Q [] i j [] h : UPlus.E k α Q [i, j] h ⟶ _) =
      UPlus.cross k α Q [] i j [] h ≫ UPlus.dot k α Q [j] i [] _ :=
  Strands.dot_comp_cross (a := UPlus.obj k α Q lam) (b := UPlus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij h

/-- In `U⁺`, two strands of different colours `i`, `j` that cross twice give `Q i j` in the dot
on the first strand and the dot on the second. -/
theorem UPlus_cross_comp_cross (hij : i ≠ j) (h : lam + α j + α i = mu) :
    (UPlus.cross k α Q [] i j [] h ≫ UPlus.cross k α Q [] j i [] _ :
        UPlus.E k α Q [i, j] h ⟶ UPlus.E k α Q [i, j] h) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        ((End.of (UPlus.dot k α Q [] i [j] h :
            UPlus.E k α Q [i, j] h ⟶ UPlus.E k α Q [i, j] h) ^ m 0) ≫
          (End.of (UPlus.dot k α Q [i] j [] h :
            UPlus.E k α Q [i, j] h ⟶ UPlus.E k α Q [i, j] h) ^ m 1)) :=
  Strands.cross_comp_cross (a := UPlus.obj k α Q lam) (b := UPlus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij h

/-- In `U⁺`, when `Q i j = u + v`, two strands of colours `i ≠ j` that cross twice give the dot
on the first strand plus the dot on the second. -/
theorem UPlus_cross_comp_cross_of_eq_X_add_X (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1) (h : lam + α j + α i = mu) :
    (UPlus.cross k α Q [] i j [] h ≫ UPlus.cross k α Q [] j i [] _ :
        UPlus.E k α Q [i, j] h ⟶ UPlus.E k α Q [i, j] h) =
      HAdd.hAdd (α := UPlus.E k α Q [i, j] h ⟶ UPlus.E k α Q [i, j] h)
        (β := UPlus.E k α Q [i, j] h ⟶ UPlus.E k α Q [i, j] h)
        (UPlus.dot k α Q [] i [j] h) (UPlus.dot k α Q [i] j [] h) :=
  Strands.cross_comp_cross_of_eq_X_add_X (a := UPlus.obj k α Q lam) (b := UPlus.obj k α Q mu)
    (fun _ _ => subset_rfl) hij hQ h

end Plus

/-! ### Non-degeneracy -/

section OneColour

variable {k} [Nontrivial k] (α : Unit → X) (Q : Unit → Unit → MvPolynomial (Fin 2) k)
  {lam mu : X}

/-- For one colour over a nontrivial ring, the identity of two downward strands of `U⁻` is not
zero. -/
theorem UMinus_id_ne_zero (h : lam + -α () + -α () = mu) : 𝟙 (UMinus.F k α Q [(), ()] h) ≠ 0 :=
  Strands.id_ofWord_two_ne_zero (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu) Q h

/-- For one colour over a nontrivial ring, the crossing of two downward strands of `U⁻` is not
zero, although its square is. -/
theorem UMinus_cross_ne_zero (h : lam + -α () + -α () = mu) :
    UMinus.cross k α Q [] () () [] h ≠ 0 :=
  Strands.cross_ne_zero (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu) Q h

/-- For one colour over a nontrivial ring, the dot on a downward strand of `U⁻` is not a
multiple of the identity. -/
theorem UMinus_dot_ne_smul_id (r : k) (h : lam + -α () = mu) :
    UMinus.dot k α Q [] () [] h ≠ r • 𝟙 _ :=
  Strands.dot_ne_smul_id (a := UMinus.obj k α Q lam) (b := UMinus.obj k α Q mu) Q r h

/-- For one colour over a nontrivial ring, the identity of two upward strands of `U⁺` is not
zero. -/
theorem UPlus_id_ne_zero (h : lam + α () + α () = mu) : 𝟙 (UPlus.E k α Q [(), ()] h) ≠ 0 :=
  Strands.id_ofWord_two_ne_zero (a := UPlus.obj k α Q lam) (b := UPlus.obj k α Q mu) Q h

/-- For one colour over a nontrivial ring, the crossing of two upward strands of `U⁺` is not
zero. -/
theorem UPlus_cross_ne_zero (h : lam + α () + α () = mu) :
    UPlus.cross k α Q [] () () [] h ≠ 0 :=
  Strands.cross_ne_zero (a := UPlus.obj k α Q lam) (b := UPlus.obj k α Q mu) Q h

end OneColour

/-! ### The free 2-category `Ũ⁻` and its quotient `U⁻` -/

section Tilde

variable {k α} {i j : I} {lam mu : X}

/-- `Ũ⁻` does not depend on the matrix `Q`. -/
theorem UTildeMinus_eq (Q' : I → I → MvPolynomial (Fin 2) k) :
    UTildeMinus k α Q = UTildeMinus k α Q' :=
  rfl

/-- `Ũ⁻` has no relations: over a nontrivial ring, no dot on a downward strand is zero,
whatever strands stand on its two sides. -/
theorem UTildeMinus_dot_ne_zero [Nontrivial k] (u : List I) (i : I) (v : List I)
    (h : UTildeMinus.Leads k α Q (u ++ [i] ++ v) lam mu) :
    UTildeMinus.dot k α Q u i v h ≠ 0 :=
  Strands.dot_ne_zero_of_free (a := UTildeMinus.obj k α Q lam) (b := UTildeMinus.obj k α Q mu)
    u i v h

/-- `Ũ⁻` has no relations: over a nontrivial ring, no crossing of two downward strands is zero,
whatever their colours. -/
theorem UTildeMinus_cross_ne_zero [Nontrivial k] (u : List I) (i j : I) (v : List I)
    (h : UTildeMinus.Leads k α Q (u ++ [i, j] ++ v) lam mu) :
    UTildeMinus.cross k α Q u i j v h ≠ 0 :=
  Strands.cross_ne_zero_of_free (a := UTildeMinus.obj k α Q lam)
    (b := UTildeMinus.obj k α Q mu) u i j v h

/-- `Ũ⁻` has no relations: over a nontrivial ring, two downward strands of one colour that cross
twice do not give zero. -/
theorem UTildeMinus_cross_comp_cross_self_ne_zero [Nontrivial k] (h : lam + -α i + -α i = mu) :
    UTildeMinus.cross k α Q [] i i [] h ≫ UTildeMinus.cross k α Q [] i i [] h ≠ 0 :=
  Strands.cross_comp_cross_self_ne_zero (a := UTildeMinus.obj k α Q lam)
    (b := UTildeMinus.obj k α Q mu) i h

variable (k α)

/-- The strict 2-functor from `Ũ⁻` to its quotient `U⁻`. -/
def toUMinus : StrictPseudofunctor (UTildeMinus k α Q) (UMinus k α Q) :=
  Strands.quotient fun _ _ => Set.empty_subset _

/-- The 2-functor from `Ũ⁻` to `U⁻` is the identity on the weights. -/
theorem toUMinus_obj (lam : X) :
    (toUMinus k α Q).obj (UTildeMinus.obj k α Q lam) = UMinus.obj k α Q lam :=
  rfl

/-- The 2-functor from `Ũ⁻` to `U⁻` is the identity on the sequences of strands. -/
theorem toUMinus_map_word {a b : UTildeMinus k α Q} (f : a ⟶ b) :
    UMinus.word ((toUMinus k α Q).map f) = UTildeMinus.word f :=
  rfl

variable {k α}

/-- The 2-functor from `Ũ⁻` to `U⁻` sends a dot to the dot. -/
theorem toUMinus_map₂_dot (u : List I) (i : I) (v : List I)
    (h : UTildeMinus.Leads k α Q (u ++ [i] ++ v) lam mu) :
    (toUMinus k α Q).map₂ (UTildeMinus.dot k α Q u i v h) = UMinus.dot k α Q u i v h :=
  Strands.quotient_map₂_dot _ u i v (a := UTildeMinus.obj k α Q lam)
    (b := UTildeMinus.obj k α Q mu) h

/-- The 2-functor from `Ũ⁻` to `U⁻` sends a crossing to the crossing. -/
theorem toUMinus_map₂_cross (u : List I) (i j : I) (v : List I)
    (h : UTildeMinus.Leads k α Q (u ++ [i, j] ++ v) lam mu) :
    (toUMinus k α Q).map₂ (UTildeMinus.cross k α Q u i j v h) = UMinus.cross k α Q u i j v h :=
  Strands.quotient_map₂_cross _ u i j v (a := UTildeMinus.obj k α Q lam)
    (b := UTildeMinus.obj k α Q mu) h

/-- Every 2-morphism of `U⁻` is the class of a 2-morphism of `Ũ⁻`: the 2-functor from `Ũ⁻` to
`U⁻` is surjective on the 2-morphisms between two sequences of strands. -/
theorem toUMinus_map₂_surjective {a b : UTildeMinus k α Q} (f g : a ⟶ b) :
    Function.Surjective fun η : f ⟶ g => (toUMinus k α Q).map₂ η :=
  Strands.quotient_map₂_surjective _ f g

/-- The 2-functor from `Ũ⁻` to `U⁻` is not injective on 2-morphisms: it kills the square of a
crossing of two strands of one colour, which is not zero in `Ũ⁻` over a nontrivial ring. -/
theorem toUMinus_map₂_cross_comp_cross_self (h : lam + -α i + -α i = mu) :
    (toUMinus k α Q).map₂
      (UTildeMinus.cross k α Q [] i i [] h ≫ UTildeMinus.cross k α Q [] i i [] h) = 0 := by
  have e := toUMinus_map₂_cross Q [] i i [] h
  exact ((toUMinus k α Q).map₂_comp _ _).trans
    ((congrArg₂ (fun x y : UMinus.F k α Q [i, i] h ⟶ UMinus.F k α Q [i, i] h => x ≫ y) e e).trans
      (UMinus_cross_comp_cross_self h))

end Tilde

end KacMoody.StrandsSanity
