import Canon.Lemmas.Bicategory.GradedWords.Twist
import Mathlib.Algebra.Group.AddChar

/-!
# The coevaluation and the evaluation of words twisted by a character

A character `χ` of the group `G` with values in the field `k` gives every word of graded
finite sets an automorphism, the diagonal matrix with the entries `χ (deg x)` at the
multi-indices `x` of the word.  It is natural and monoidal.  Composing the coevaluation of a
word with this automorphism, and the evaluation with its inverse, gives a second exact pairing
of the word with its dual: the coevaluation and the evaluation twisted by `χ`.

## Main definitions and results

* `GradedWords.degTwist χ X`: the automorphism of the word `X`.
* `GradedWords.cupT χ l`, `GradedWords.capT χ l`: the twisted coevaluation and evaluation.
* `GradedWords.cupT_whiskerRight_comp_whiskerLeft_capT`,
  `GradedWords.whiskerLeft_cupT_comp_capT_whiskerRight`: the zigzag identities.
* `GradedWords.cupTMat`, `GradedWords.capTMat`: the matrices, with their rows.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The row of a diagonal matrix at a multi-index of the word is a multiple of the basis
vector. -/
theorem diag_toFun_eq_smul_single (X : Word G k) (φ : List (G × ℕ) → k) {x : List (G × ℕ)}
    (hx : x ∈ Ix X.letters) :
    (diag X φ).toFun x = φ x • (Pi.single x 1 : List (G × ℕ) → k) := by
  funext y
  rw [diag_toFun, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : x = y
  · subst h
    rw [if_pos ⟨rfl, hx⟩, if_pos rfl]
  · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.symm]

variable (χ : AddChar G k)

/-- The automorphism of a word for a character `χ`: the diagonal matrix with the entries
`χ (deg x)` at the multi-indices `x` of the word. -/
def degTwist (X : Word G k) : X ≅ X where
  hom := diag X fun x => χ (deg x)
  inv := diag X fun x => χ (-deg x)
  hom_inv_id := by
    rw [diag_comp_diag, ← diag_one]
    refine congrArg (diag X) (funext fun x => ?_)
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  inv_hom_id := by
    rw [diag_comp_diag, ← diag_one]
    refine congrArg (diag X) (funext fun x => ?_)
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- The automorphisms of the words for a character are natural. -/
theorem degTwist_hom_naturality {X Y : Word G k} (α : X ⟶ Y) :
    α ≫ (degTwist χ Y).hom = (degTwist χ X).hom ≫ α :=
  comp_diag_of_deg α fun g => χ g

/-- The row of the automorphism of a word at a multi-index. -/
theorem degTwist_hom_toFun {X : Word G k} {x : List (G × ℕ)} (hx : x ∈ Ix X.letters) :
    (degTwist χ X).hom.toFun x = χ (deg x) • (Pi.single x 1 : List (G × ℕ) → k) :=
  diag_toFun_eq_smul_single X _ hx

/-- The row of the inverse of the automorphism of a word at a multi-index. -/
theorem degTwist_inv_toFun {X : Word G k} {x : List (G × ℕ)} (hx : x ∈ Ix X.letters) :
    (degTwist χ X).inv.toFun x = χ (-deg x) • (Pi.single x 1 : List (G × ℕ) → k) :=
  diag_toFun_eq_smul_single X _ hx

/-- The coevaluation of a word twisted by a character `χ`: the coevaluation followed by the
automorphism of the word for `χ`, on the first factor. -/
def cupT (l : Word G k) : (Word.nil : Word G k) ⟶ l.append l.dual :=
  cup l ≫ (degTwist χ l).hom ▷ l.dual

/-- The evaluation of a word twisted by a character `χ`: the inverse of the automorphism of
the word for `χ`, on the second factor, followed by the evaluation. -/
def capT (l : Word G k) : l.dual.append l ⟶ (Word.nil : Word G k) :=
  l.dual ◁ (degTwist χ l).inv ≫ cap l

/-- The exact pairing of a word with its dual by the twisted coevaluation and evaluation. -/
@[instance_reducible]
def exactPairingT (l : Word G k) : ExactPairing l l.dual :=
  exactPairingCongrLeft (X' := l) (degTwist χ l).symm

/-- The first zigzag identity of the twisted coevaluation and evaluation. -/
theorem cupT_whiskerRight_comp_whiskerLeft_capT (l : Word G k) :
    cupT χ l ▷ l ≫ (α_ l l.dual l).hom ≫ l ◁ capT χ l = (λ_ l).hom ≫ (ρ_ l).inv :=
  (exactPairingT χ l).evaluation_coevaluation'

/-- The second zigzag identity of the twisted coevaluation and evaluation. -/
theorem whiskerLeft_cupT_comp_capT_whiskerRight (l : Word G k) :
    l.dual ◁ cupT χ l ≫ (α_ l.dual l l.dual).inv ≫ capT χ l ▷ l.dual =
      (ρ_ l.dual).hom ≫ (λ_ l.dual).inv :=
  (exactPairingT χ l).coevaluation_evaluation'

/-- The row of the twisted coevaluation. -/
theorem cupT_toFun_nil (l : Word G k) :
    (cupT χ l).toFun [] =
      ∑ x ∈ Ix l.letters, χ (deg x) • (Pi.single (x ++ dualIx x) 1 : List (G × ℕ) → k) := by
  rw [cupT, comp_toFun_eq_app, cup_toFun_nil, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [app_single, whiskerRight_eq, tensorHom_toFun_append_eq_conc _ _ (length_eq_of_mem_Ix ha),
    degTwist_hom_toFun χ ha, id_toFun_eq_single (dualIx_mem_Ix_dual ha), map_smul,
    LinearMap.smul_apply, conc_single_single (length_eq_of_mem_Ix ha)]

/-- The rows of the twisted evaluation. -/
theorem capT_toFun_append {l : Word G k} {y x : List (G × ℕ)} (hy : y ∈ Ix l.dual.letters)
    (hx : x ∈ Ix l.letters) :
    (capT χ l).toFun (y ++ x) =
      if y = dualIx x then χ (-deg x) • (Pi.single [] 1 : List (G × ℕ) → k) else 0 := by
  rw [capT, comp_toFun_eq_app, whiskerLeft_eq,
    tensorHom_toFun_append_eq_conc _ _ (length_eq_of_mem_Ix hy), id_toFun_eq_single hy,
    degTwist_inv_toFun χ hx, map_smul, conc_single_single (length_eq_of_mem_Ix hy), map_smul,
    app_single, cap_toFun_append hy hx, smul_ite, smul_zero]

/-- A multiple of a vector by an entry of a morphism of words, by the value of a character at
the degree of the row and by its value at the negative of the degree of the column is the
multiple by the entry: the entry vanishes unless the two degrees are equal. -/
theorem char_smul_entry_smul_char_neg {l l' : Word G k} (T : l ⟶ l') (x y : List (G × ℕ))
    {V : Type*} [AddCommGroup V] [Module k V] (v : V) :
    χ (deg x) • T.entry x y • χ (-deg y) • v = T.entry x y • v := by
  by_cases h : deg x = deg y
  · rw [smul_comm (χ (deg x)), smul_smul (χ (deg x)), h, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one, one_smul]
  · rw [Hom.entry, Hom.eq_zero_of_deg_ne T h, zero_smul, zero_smul, smul_zero]

/-- A multiple of a vector by an entry of a morphism of words, by the value of a character at
the negative of the degree of the column and by its value at the degree of the row is the
multiple by the entry. -/
theorem char_neg_smul_entry_smul_char {l l' : Word G k} (T : l ⟶ l') (x y : List (G × ℕ))
    {V : Type*} [AddCommGroup V] [Module k V] (v : V) :
    χ (-deg y) • T.entry x y • χ (deg x) • v = T.entry x y • v := by
  by_cases h : deg x = deg y
  · rw [smul_comm (χ (-deg y)), smul_smul (χ (-deg y)), h, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one, one_smul]
  · rw [Hom.entry, Hom.eq_zero_of_deg_ne T h, zero_smul, zero_smul, smul_zero]

section Matrices

/-- The matrix of the twisted coevaluation of a word, as a function of the list of its
letters. -/
def cupTMat (L : List (Finset (G × ℕ))) : List (G × ℕ) → List (G × ℕ) → k :=
  (cupT χ (Word.of L : Word G k)).toFun

/-- The matrix of the twisted evaluation of a word, as a function of the list of its letters. -/
def capTMat (L : List (Finset (G × ℕ))) : List (G × ℕ) → List (G × ℕ) → k :=
  (capT χ (Word.of L : Word G k)).toFun

/-- The matrix of the twisted coevaluation of a word is the function `cupTMat` of its
letters. -/
theorem toFun_cupT (l : Word G k) : (cupT χ l).toFun = cupTMat χ l.letters :=
  rfl

/-- The matrix of the twisted evaluation of a word is the function `capTMat` of its letters. -/
theorem toFun_capT (l : Word G k) : (capT χ l).toFun = capTMat χ l.letters :=
  rfl

variable (l : Word G k)

/-- The row of the twisted coevaluation of a word. -/
theorem cupTMat_row :
    cupTMat χ l.letters [] = ∑ a : ↥(Ix l.letters),
      χ (deg (a : List (G × ℕ))) •
        (Pi.single ((a : List (G × ℕ)) ++ dualIx ↑a) 1 : List (G × ℕ) → k) := by
  rw [Finset.sum_coe_sort (Ix l.letters)
    fun a => χ (deg a) • (Pi.single (a ++ dualIx a) 1 : List (G × ℕ) → k)]
  exact cupT_toFun_nil χ l

/-- The row of the twisted coevaluation of the dual of a word. -/
theorem cupTMat_dual_row :
    cupTMat χ (dualLetters l.letters) [] = ∑ a : ↥(Ix l.letters),
      χ (-deg (a : List (G × ℕ))) •
        (Pi.single (dualIx (a : List (G × ℕ)) ++ ↑a) 1 : List (G × ℕ) → k) := by
  rw [Finset.sum_coe_sort (Ix l.letters)
    fun a => χ (-deg a) • (Pi.single (dualIx a ++ a) 1 : List (G × ℕ) → k)]
  have h := cupT_toFun_nil χ l.dual
  rw [sum_Ix_dual] at h
  simp only [dualIx_dualIx, deg_dualIx] at h
  exact h

/-- The row of the twisted coevaluation of the empty word. -/
theorem cupTMat_nil_row :
    (cupTMat χ ([] : List (Finset (G × ℕ))) [] : List (G × ℕ) → k) = Pi.single [] 1 := by
  have h := cupT_toFun_nil χ (Word.nil : Word G k)
  rw [Word.letters_nil, sum_Ix_nil, deg_nil, AddChar.map_zero_eq_one, one_smul] at h
  exact h

/-- The row of the twisted evaluation of the empty word. -/
theorem capTMat_nil_row :
    (capTMat χ ([] : List (Finset (G × ℕ))) [] : List (G × ℕ) → k) = Pi.single [] 1 := by
  have h := capT_toFun_append χ (l := (Word.nil : Word G k)) (y := []) (x := [])
    (mem_Ix_nil.2 rfl) (mem_Ix_nil.2 rfl)
  rw [dualIx_nil, if_pos rfl, deg_nil, neg_zero, AddChar.map_zero_eq_one, one_smul] at h
  exact h

/-- The row of the twisted coevaluation of a concatenation of two words. -/
theorem cupTMat_append_row (l' : Word G k) :
    cupTMat χ (l.letters ++ l'.letters) [] = ∑ a : ↥(Ix l.letters), ∑ b : ↥(Ix l'.letters),
      (χ (deg (a : List (G × ℕ))) * χ (deg (b : List (G × ℕ)))) •
        (Pi.single ((a : List (G × ℕ)) ++ ((b : List (G × ℕ)) ++
          (dualIx (b : List (G × ℕ)) ++ dualIx (a : List (G × ℕ))))) 1 :
            List (G × ℕ) → k) := by
  have h := cupT_toFun_nil χ (l.append l')
  rw [Word.letters_append, sum_Ix_append] at h
  rw [Finset.sum_coe_sort (Ix l.letters) fun a => ∑ b : ↥(Ix l'.letters),
    (χ (deg a) * χ (deg (b : List (G × ℕ)))) •
      (Pi.single (a ++ ((b : List (G × ℕ)) ++ (dualIx (b : List (G × ℕ)) ++ dualIx a))) 1 :
        List (G × ℕ) → k)]
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_coe_sort (Ix l'.letters) fun b =>
    (χ (deg a) * χ (deg b)) •
      (Pi.single (a ++ (b ++ (dualIx b ++ dualIx a))) 1 : List (G × ℕ) → k)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dualIx_append, List.append_assoc, deg_append, AddChar.map_add_eq_mul]

variable {l}

/-- The rows of the twisted evaluation of a concatenation of two words. -/
theorem capTMat_append_row {l' : Word G k} (a a' : ↥(Ix l.letters)) (b b' : ↥(Ix l'.letters)) :
    capTMat χ (l.letters ++ l'.letters)
        (dualIx (b : List (G × ℕ)) ++ (dualIx (a : List (G × ℕ)) ++
          ((a' : List (G × ℕ)) ++ (b' : List (G × ℕ))))) =
      if a = a' ∧ b = b' then
        (χ (-deg (a : List (G × ℕ))) * χ (-deg (b : List (G × ℕ)))) •
          (Pi.single [] 1 : List (G × ℕ) → k)
      else 0 := by
  have hy : dualIx ((a : List (G × ℕ)) ++ (b : List (G × ℕ))) ∈ Ix (l.append l').dual.letters :=
    dualIx_mem_Ix_dual (l := l.append l') (append_mem_Ix_append a.2 b.2)
  have hx : (a' : List (G × ℕ)) ++ (b' : List (G × ℕ)) ∈ Ix (l.append l').letters :=
    append_mem_Ix_append a'.2 b'.2
  have h := capT_toFun_append χ hy hx
  simp only [dualIx_append, List.append_assoc, dualIx_coe_append_inj, dualIx_inj,
    Subtype.coe_inj] at h
  refine h.trans ?_
  by_cases hab : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := hab
    rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, deg_append, neg_add, AddChar.map_add_eq_mul]
  · rw [if_neg hab, if_neg fun h' => hab ⟨h'.2, h'.1⟩]

/-- The rows of the twisted evaluation of a word. -/
theorem capTMat_row (a b : ↥(Ix l.letters)) :
    capTMat χ l.letters (dualIx (a : List (G × ℕ)) ++ ↑b) =
      if a = b then χ (-deg (a : List (G × ℕ))) • (Pi.single [] 1 : List (G × ℕ) → k)
      else 0 := by
  have h := capT_toFun_append χ (dualIx_mem_Ix_dual a.2) b.2
  simp only [dualIx_inj, Subtype.coe_inj] at h
  refine h.trans ?_
  by_cases hab : a = b
  · subst hab
    rfl
  · rw [if_neg hab, if_neg hab]

/-- The rows of the twisted evaluation of the dual of a word. -/
theorem capTMat_dual_row (a b : ↥(Ix l.letters)) :
    capTMat χ (dualLetters l.letters) ((a : List (G × ℕ)) ++ dualIx ↑b) =
      if a = b then χ (deg (a : List (G × ℕ))) • (Pi.single [] 1 : List (G × ℕ) → k)
      else 0 := by
  have ha : (a : List (G × ℕ)) ∈ Ix l.dual.dual.letters := by
    rw [Word.dual_dual]
    exact a.2
  have h := capT_toFun_append χ ha (dualIx_mem_Ix_dual b.2)
  simp only [dualIx_dualIx, Subtype.coe_inj, deg_dualIx, neg_neg] at h
  refine h.trans ?_
  by_cases hab : a = b
  · subst hab
    rfl
  · rw [if_neg hab, if_neg hab]

end Matrices

end GradedWords
