import Canon.Lemmas.Bicategory.GradedWords.Pivotal
import Canon.Lemmas.Bicategory.GradedWords.Semisimple

/-!
# The twist of the category of words

The category of words of graded finite sets has, for a bicharacter `c`, a twist: the natural
automorphism of the identity functor whose matrix at a word is diagonal, with the entry
`c (deg x) (deg x)` at a multi-index `x`.  It is the right-over twist of the pivotal structure
of the 2-category of words.

## Main definitions and results

* `GradedWords.diag X φ`: the diagonal matrix of a function `φ` on the multi-indices.
* `GradedWords.twist c X`: the twist of the word `X`.
* `GradedWords.toFun_eq_twist_of_isRightOverTwist`: a right-over twist of a word for the
  pivotal structure has the matrix of the twist.
* `GradedWords.exists_mem_Ix_of_iso_line`: a word isomorphic to the line of `g` has a
  multi-index of degree `g`.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

open SemistrictMonoidal

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The endomorphism of a word with the diagonal matrix of a function on the multi-indices. -/
def diag (X : Word G k) (φ : List (G × ℕ) → k) : X ⟶ X where
  toFun x y := if x = y ∧ x ∈ Ix X.letters then φ x else 0
  supp x y h := by
    have h' : x = y ∧ x ∈ Ix X.letters := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨rfl, hx⟩ := h'
    exact ⟨hx, hx, rfl⟩

/-- The entry at `(x, y)` of the diagonal matrix of `φ` is `φ x` when `x = y` is a multi-index of
the word, and zero if not. -/
theorem diag_toFun (X : Word G k) (φ : List (G × ℕ) → k) (x y : List (G × ℕ)) :
    (diag X φ).toFun x y = if x = y ∧ x ∈ Ix X.letters then φ x else 0 :=
  rfl

/-- The entry of a diagonal matrix at a multi-index. -/
theorem diag_toFun_self (X : Word G k) (φ : List (G × ℕ) → k) {x : List (G × ℕ)}
    (hx : x ∈ Ix X.letters) : (diag X φ).toFun x x = φ x :=
  if_pos ⟨rfl, hx⟩

/-- The diagonal matrix of the function `1` is the identity. -/
theorem diag_one (X : Word G k) : diag X (fun _ => 1) = 𝟙 X :=
  rfl

/-- The product of a diagonal matrix and a matrix. -/
theorem diag_comp_toFun {X Y : Word G k} (φ : List (G × ℕ) → k) (α : X ⟶ Y)
    (x y : List (G × ℕ)) : (diag X φ ≫ α).toFun x y = φ x * α.toFun x y := by
  rw [comp_toFun]
  by_cases hx : x ∈ Ix X.letters
  · rw [Finset.sum_eq_single x]
    · rw [diag_toFun_self X φ hx]
    · intro b _ hb
      rw [diag_toFun, if_neg fun h => hb h.1.symm, zero_mul]
    · intro h
      exact absurd hx h
  · rw [Hom.eq_zero_of_not_mem_left α hx, mul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [diag_toFun, if_neg fun h => hx h.2, zero_mul]

/-- The product of a matrix and a diagonal matrix. -/
theorem comp_diag_toFun {X Y : Word G k} (α : X ⟶ Y) (φ : List (G × ℕ) → k)
    (x y : List (G × ℕ)) : (α ≫ diag Y φ).toFun x y = α.toFun x y * φ y := by
  rw [comp_toFun]
  by_cases hy : y ∈ Ix Y.letters
  · rw [Finset.sum_eq_single y]
    · rw [diag_toFun_self Y φ hy]
    · intro b _ hb
      rw [diag_toFun, if_neg fun h => hb h.1, mul_zero]
    · intro h
      exact absurd hy h
  · rw [Hom.eq_zero_of_not_mem_right α x hy, zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [diag_toFun, if_neg, mul_zero]
    rintro ⟨rfl, hb⟩
    exact hy hb

/-- The product of two diagonal matrices is the diagonal matrix of the product. -/
theorem diag_comp_diag (X : Word G k) (φ ψ : List (G × ℕ) → k) :
    diag X φ ≫ diag X ψ = diag X fun x => φ x * ψ x := by
  apply hom_ext
  funext x y
  rw [diag_comp_toFun, diag_toFun, diag_toFun, mul_ite, mul_zero]

/-- A diagonal matrix whose entries depend only on the degree commutes with all matrices. -/
theorem comp_diag_of_deg {X Y : Word G k} (α : X ⟶ Y) (ψ : G → k) :
    α ≫ diag Y (fun y => ψ (deg y)) = diag X (fun x => ψ (deg x)) ≫ α := by
  apply hom_ext
  funext x y
  rw [comp_diag_toFun, diag_comp_toFun]
  by_cases h : deg x = deg y
  · rw [h, mul_comm]
  · rw [Hom.eq_zero_of_deg_ne α h, zero_mul, mul_zero]

variable (c : Bichar G k)

/-- The twist of a word for a bicharacter `c`: the automorphism with the diagonal matrix of
the values `c (deg x) (deg x)` at the multi-indices `x` of the word. -/
def twist (X : Word G k) : X ≅ X where
  hom := diag X fun x => c (deg x) (deg x)
  inv := diag X fun x => (c (deg x) (deg x))⁻¹
  hom_inv_id := by
    rw [diag_comp_diag, ← diag_one]
    exact congrArg (diag X) (funext fun x => mul_inv_cancel₀ (c.ne_zero _ _))
  inv_hom_id := by
    rw [diag_comp_diag, ← diag_one]
    exact congrArg (diag X) (funext fun x => inv_mul_cancel₀ (c.ne_zero _ _))

/-- The twist is natural. -/
theorem twist_hom_naturality {X Y : Word G k} (α : X ⟶ Y) :
    α ≫ (twist c Y).hom = (twist c X).hom ≫ α :=
  comp_diag_of_deg α fun g => c g g

/-- The entry of the twist at a multi-index. -/
theorem twist_hom_toFun_self (X : Word G k) {x : List (G × ℕ)} (hx : x ∈ Ix X.letters) :
    (twist c X).hom.toFun x x = c (deg x) (deg x) :=
  diag_toFun_self X _ hx

/-- The entry of the inverse of the twist at a multi-index. -/
theorem twist_inv_toFun_self (X : Word G k) {x : List (G × ℕ)} (hx : x ∈ Ix X.letters) :
    (twist c X).inv.toFun x x = (c (deg x) (deg x))⁻¹ :=
  diag_toFun_self X _ hx

/-- Two 2-morphisms of the 2-category of words between equal 1-morphisms are equal when their
matrices are. -/
theorem heq_of_toFun_eq {a b : Deloop G k} {f f' g g' : a ⟶ b} (hf : f = f') (hg : g = g')
    (α : f ⟶ g) (β : f' ⟶ g') (h : Hom.toFun α = Hom.toFun β) : HEq α β := by
  subst hf hg
  exact heq_of_eq (hom_ext h)

/-- Equal 2-morphisms of the 2-category of words have the same matrix. -/
theorem toFun_eq_of_heq {a b : Deloop G k} {f f' g g' : a ⟶ b} (hf : f = f') (hg : g = g')
    (α : f ⟶ g) (β : f' ⟶ g') (h : HEq α β) : Hom.toFun α = Hom.toFun β := by
  subst hf hg
  rw [eq_of_heq h]

/-- A right-over twist of a word for the pivotal structure of the 2-category of words has the
matrix of the twist of the word. -/
theorem toFun_eq_twist_of_isRightOverTwist {A X : Deloop G k} (f : A ⟶ X)
    {θ : leftMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
        (pivotal c).dualObj_dualObj f ⟶
      rightMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev f}
    (h : IsRightOverTwist (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
      (pivotal c).dualObj_dualObj (planarMonoidal c) (pivotal c).cuspC (pivotal c).cuspD f θ) :
    Hom.toFun θ = Hom.toFun (twist c (f : Word G k)).hom := by
  funext u v
  rw [toFun_of_isRightOverTwist_apply c _ _ _ (fun _ => letters_fold _ _)
    (fun _ => letters_fold _ _) _ _ _ (toFun_cuspC_inv c) (toFun_cuspD_hom c) f h u v]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hu, rfl⟩
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨hu, rfl⟩

/-- Every word has a right-over twist for the pivotal structure of the 2-category of words,
and it is the twist of the word. -/
theorem exists_isRightOverTwist_heq_twist {A X : Deloop G k} (f : A ⟶ X) :
    ∃ θ : leftMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
          (pivotal c).dualObj_dualObj f ⟶
        rightMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev f,
      IsRightOverTwist (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
          (pivotal c).dualObj_dualObj (planarMonoidal c) (pivotal c).cuspC (pivotal c).cuspD f θ ∧
        HEq θ (twist c (f : Word G k)).hom := by
  obtain ⟨θ, hθ⟩ := exists_isRightOverTwist c (pivotal c).dualObj (pivotal c).coev
    (pivotal c).ev (fun _ => rfl) (fun _ => rfl)
    (pivotal c).dualObj_dualObj (pivotal c).cuspC (pivotal c).cuspD f
  exact ⟨θ, hθ, heq_of_toFun_eq (hom_eq_of_letters_eq (letters_leftMate_fold c f))
    (hom_eq_of_letters_eq (letters_rightMate_fold c f)) θ _
    (toFun_eq_twist_of_isRightOverTwist c f hθ)⟩

/-- A right-over twist of a word with a multi-index `x` at which the bicharacter is not `1` is
not an identity. -/
theorem not_heq_id_of_isRightOverTwist {A X : Deloop G k} (f : A ⟶ X)
    {θ : leftMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
        (pivotal c).dualObj_dualObj f ⟶
      rightMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev f}
    (h : IsRightOverTwist (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
      (pivotal c).dualObj_dualObj (planarMonoidal c) (pivotal c).cuspC (pivotal c).cuspD f θ)
    {x : List (G × ℕ)} (hx : x ∈ Ix (Word.letters f)) (hc : c (deg x) (deg x) ≠ 1) :
    ¬HEq θ (𝟙 f) := fun hθ => by
  have h1 := toFun_eq_of_heq (hom_eq_of_letters_eq (letters_leftMate_fold c f))
    (hom_eq_of_letters_eq (letters_rightMate_fold c f)) θ (𝟙 f) hθ
  rw [toFun_eq_twist_of_isRightOverTwist c f h] at h1
  have h2 := congrFun (congrFun h1 x) x
  rw [twist_hom_toFun_self c _ hx] at h2
  exact hc (h2.trans (if_pos ⟨rfl, hx⟩))

/-- A word isomorphic to the line of `g` has a multi-index of degree `g`. -/
theorem exists_mem_Ix_of_iso_line {X : Word G k} {g : G} (e : X ≅ line g) :
    ∃ x ∈ Ix X.letters, deg x = g := by
  have h := congrFun (congrFun (congrArg Hom.toFun e.inv_hom_id) [(g, 0)]) [(g, 0)]
  rw [comp_toFun, id_toFun, if_pos ⟨rfl, mem_Ix_line.2 rfl⟩] at h
  have h' : (∑ y ∈ Ix X.letters, e.inv.toFun [(g, 0)] y * e.hom.toFun y [(g, 0)]) ≠ 0 := by
    rw [h]
    exact one_ne_zero
  obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact ⟨x, hx, ((e.hom.supp x _ (right_ne_zero_of_mul hx')).2.2).trans (deg_singleton _)⟩

/-- Every multi-index of a word isomorphic to the line of `g` has degree `g`. -/
theorem deg_eq_of_iso_line {X : Word G k} {g : G} (e : X ≅ line g) {y : List (G × ℕ)}
    (hy : y ∈ Ix X.letters) : deg y = g := by
  have h := congrFun (congrFun (congrArg Hom.toFun e.hom_inv_id) y) y
  rw [comp_toFun, id_toFun, if_pos ⟨rfl, hy⟩, sum_Ix_line] at h
  have h' : e.hom.toFun y [(g, 0)] ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  exact ((e.hom.supp y _ h').2.2).trans (deg_singleton _)

/-- The twist of a word whose multi-indices all have the degree `g` is the multiple of the
identity by `c g g`. -/
theorem twist_hom_eq_smul (X : Word G k) {g : G} (h : ∀ y ∈ Ix X.letters, deg y = g) :
    (twist c X).hom = c g g • 𝟙 X := by
  apply hom_ext_valid
  intro x hx y _
  rw [smul_toFun, id_toFun, mul_ite, mul_one, mul_zero, ← h x hx]
  rfl

/-- The identity of a word without multi-indices is zero. -/
theorem id_eq_zero_of_Ix_eq_empty (X : Word G k) (h : Ix X.letters = ∅) : 𝟙 X = 0 :=
  hom_ext_valid fun x hx => absurd hx (by rw [h]; exact Finset.notMem_empty x)

end GradedWords
