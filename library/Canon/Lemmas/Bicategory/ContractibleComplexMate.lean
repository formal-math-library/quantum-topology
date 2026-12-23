/-
The right adjoints of the terms of a contractible complex of images of idempotents.
-/
import Canon.Lemmas.Bicategory.ContractibleComplex
import Canon.Lemmas.Bicategory.Graded
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Mates of a contractible complex

Let `f 0, …, f (M + 1)` be 1-morphisms with idempotents `e i` and a contraction `d`, `s`
(`CategoryTheory.Bicategory.IsContraction`), and let `g i` be a right adjoint of `f i`. Taking
mates (`CategoryTheory.Bicategory.conjugateEquiv`) is additive and reverses the vertical
composition, and the conditions of a contraction are the same read backwards, so the mates of
the `e i` are idempotents of the `g i` and the mates of the `s i` and of the `d i` are a
contraction of them, with the two roles exchanged.

* `CategoryTheory.Bicategory.Grading.conjugateEquiv_mem`: in a graded bicategory, for a unit of
  degree `p` and a counit of degree `q`, the mate of a 2-morphism of degree `n` has degree
  `p + n + q`.
* `CategoryTheory.Bicategory.IsContraction.conjugate`: the mates of a contraction are a
  contraction of the right adjoints.
* `CategoryTheory.Bicategory.IsContraction.sum_neg_one_pow_smul_classOfShiftedIdem_conjugate`:
  in a graded bicategory, for adjunctions with homogeneous units and counits, the alternating
  sum of the classes of the shifted images of the mates of the `e i` vanishes.
-/

namespace CategoryTheory.Bicategory

open Bicategory

universe w v u

section Degree

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}

/-- In a graded bicategory, the mate of a 2-morphism `α : l₂ ⟶ l₁` of degree `n`, for
adjunctions `l₁ ⊣ r₁` with a counit of degree `q` and `l₂ ⊣ r₂` with a unit of degree `p`, is
a 2-morphism `r₁ ⟶ r₂` of degree `p + n + q`. -/
theorem Grading.conjugateEquiv_mem (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) {p q n : ℤ}
    (hη : adj₂.unit ∈ Grading.deg (𝟙 a) (l₂ ≫ r₂) p)
    (hε : adj₁.counit ∈ Grading.deg (r₁ ≫ l₁) (𝟙 b) q) {α : l₂ ⟶ l₁}
    (hα : α ∈ Grading.deg l₂ l₁ n) :
    conjugateEquiv adj₁ adj₂ α ∈ Grading.deg r₁ r₂ (p + n + q) := by
  rw [conjugateEquiv_apply']
  exact Grading.mem_of_eq (by ring)
    (Grading.comp_mem (Grading.rightUnitor_inv_mem r₁)
      (Grading.comp_mem (Grading.whiskerLeft_mem r₁ hη)
        (Grading.comp_mem (Grading.whiskerLeft_mem r₁ (Grading.whiskerRight_mem r₂ hα))
          (Grading.comp_mem (Grading.associator_inv_mem r₁ l₁ r₂)
            (Grading.comp_mem (Grading.whiskerRight_mem r₂ hε)
              (Grading.leftUnitor_hom_mem r₂))))))

end Degree

/-- The mate of an idempotent, for one adjunction on both sides, is an idempotent. -/
theorem conjugateEquiv_comp_self {B : Type u} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b}
    {r : b ⟶ a} (adj : l ⊣ r) {e : l ⟶ l} (he : e ≫ e = e) :
    conjugateEquiv adj adj e ≫ conjugateEquiv adj adj e = conjugateEquiv adj adj e := by
  rw [conjugateEquiv_comp, he]

section Contraction

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B] {a b : B}

variable {M : ℕ} {f : ℕ → (a ⟶ b)} {g : ℕ → (b ⟶ a)} {e : ∀ i, f i ⟶ f i}
  {d : ∀ i, f i ⟶ f (i + 1)} {s : ∀ i, f (i + 1) ⟶ f i}

/-- The right adjoints of the terms of a contraction: for 1-morphisms `g i` right adjoint to
the `f i`, the mates of the idempotents `e i` with the mates of the `s i`, from `g i` to
`g (i + 1)`, and of the `d i`, from `g (i + 1)` to `g i`, are a contraction. -/
theorem IsContraction.conjugate (h : IsContraction M f e d s) (adj : ∀ i, f i ⊣ g i) :
    IsContraction M g (fun i => conjugateEquiv (adj i) (adj i) (e i))
      (fun i => conjugateEquiv (adj i) (adj (i + 1)) (s i))
      (fun i => conjugateEquiv (adj (i + 1)) (adj i) (d i)) where
  idem_comp_d i hi := by rw [conjugateEquiv_comp, h.s_comp_idem i hi]
  d_comp_idem i hi := by rw [conjugateEquiv_comp, h.idem_comp_s i hi]
  idem_comp_s i hi := by rw [conjugateEquiv_comp, h.d_comp_idem i hi]
  s_comp_idem i hi := by rw [conjugateEquiv_comp, h.idem_comp_d i hi]
  s_s_d_d i hi := by
    have h0 : ∀ {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂),
        conjugateEquiv adj₁ adj₂ (0 : l₂ ⟶ l₁) = 0 := by
      intro l₁ l₂ r₁ r₂ adj₁ adj₂
      have h1 : conjugateEquiv adj₁ adj₂ ((0 : l₂ ⟶ l₁) + 0) =
          conjugateEquiv adj₁ adj₂ 0 + conjugateEquiv adj₁ adj₂ 0 := by
        simp only [conjugateEquiv_apply', LocallyPreadditive.whiskerLeft_add,
          LocallyPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]
      rw [add_zero] at h1
      exact left_eq_add.1 h1
    rw [conjugateEquiv_comp, conjugateEquiv_comp, conjugateEquiv_comp, Category.assoc,
      Category.assoc, h.s_s_d_d i hi, h0]
  d_comp_s_zero := by rw [conjugateEquiv_comp, h.d_comp_s_zero]
  s_comp_d_add i hi := by
    rw [conjugateEquiv_comp, conjugateEquiv_comp, ← h.s_comp_d_add i hi]
    simp only [conjugateEquiv_apply', LocallyPreadditive.whiskerLeft_add,
      LocallyPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]
  s_comp_d_last := by rw [conjugateEquiv_comp, h.s_comp_d_last]

end Contraction

section Graded

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B}

/-- In a graded bicategory, the mate of an endomorphism of degree zero, for one adjunction on
both sides whose unit and counit have opposite degrees, has degree zero. -/
theorem Grading.conjugateEquiv_self_mem {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) {p : ℤ}
    (hη : adj.unit ∈ Grading.deg (𝟙 a) (l ≫ r) p)
    (hε : adj.counit ∈ Grading.deg (r ≫ l) (𝟙 b) (-p)) {e : l ⟶ l}
    (he : e ∈ Grading.deg l l 0) : conjugateEquiv adj adj e ∈ Grading.deg r r 0 :=
  Grading.mem_of_eq (by ring) (Grading.conjugateEquiv_mem adj adj hη hε he)

/-- The alternating sum of the classes of the right adjoints of the terms of a contractible
complex vanishes: in a graded bicategory, let `f 0, …, f (M + 1)` with idempotents `e i` of
degree zero have a contraction by a differential `d i` of degree `t i - t (i + 1)` and a
homotopy `s i` of degree `t (i + 1) - t i`, and let `g i` be right adjoint to `f i` with a
unit of degree `p i` and a counit of degree `-p i`. Then for grading shifts `t' i` that
decrease as the `t i + p i` increase, the alternating sum of the classes of the images of the
mates of the `e i` on the `g i` shifted by `t' i` is zero. -/
theorem IsContraction.sum_neg_one_pow_smul_classOfShiftedIdem_conjugate {M : ℕ}
    {f : ℕ → (a ⟶ b)} {g : ℕ → (b ⟶ a)} {e : ∀ i, f i ⟶ f i} {d : ∀ i, f i ⟶ f (i + 1)}
    {s : ∀ i, f (i + 1) ⟶ f i} (h : IsContraction M f e d s) (adj : ∀ i, f i ⊣ g i)
    (he : ∀ i, e i ≫ e i = e i) (t p t' : ℕ → ℤ)
    (hedeg : ∀ i, e i ∈ Grading.deg (f i) (f i) 0)
    (hddeg : ∀ i, d i ∈ Grading.deg (f i) (f (i + 1)) (t i - t (i + 1)))
    (hsdeg : ∀ i, s i ∈ Grading.deg (f (i + 1)) (f i) (t (i + 1) - t i))
    (hunit : ∀ i, (adj i).unit ∈ Grading.deg (𝟙 a) (f i ≫ g i) (p i))
    (hcounit : ∀ i, (adj i).counit ∈ Grading.deg (g i ≫ f i) (𝟙 b) (-p i))
    (ht' : ∀ i, t' i - t' (i + 1) = t (i + 1) + p (i + 1) - (t i + p i)) :
    ∑ i ∈ Finset.range (M + 2), ((-1 : ℤ) ^ i) •
      SplitGrothendieck.classOfShiftedIdem (g i) (t' i) (conjugateEquiv (adj i) (adj i) (e i))
        (conjugateEquiv_comp_self (adj i) (he i))
        (Grading.conjugateEquiv_self_mem (adj i) (hunit i) (hcounit i) (hedeg i)) = 0 :=
  (h.conjugate adj).sum_neg_one_pow_smul_classOfShiftedIdem _ t' _
    (fun i => Grading.mem_of_eq (by rw [ht' i]; ring)
      (Grading.conjugateEquiv_mem (adj i) (adj (i + 1)) (hunit (i + 1)) (hcounit i) (hsdeg i)))
    (fun i => Grading.mem_of_eq (by linarith [ht' i])
      (Grading.conjugateEquiv_mem (adj (i + 1)) (adj i) (hunit i) (hcounit (i + 1)) (hddeg i)))

end Graded

end CategoryTheory.Bicategory
