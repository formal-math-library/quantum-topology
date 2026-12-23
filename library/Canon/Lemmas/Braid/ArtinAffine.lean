/-
Braid words whose Artin presentation has a commutator subgroup that is not finitely generated.
-/
import Canon.Lemmas.Braid.ArtinWord
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Artin presentations with infinitely generated commutator subgroup

A braid word `w` on `n` strands acts on the free group on `x_0, …, x_{n-1}` by Artin
automorphisms (`Braid.artinWordEquiv`), and the group of its closed braid is presented by the
generators `x_k` and the relators `x_k⁻¹ * w(x_k)` (`Braid.artinRelator`).  A homomorphism of
the free group to the affine group of the rational line that sends every `x_k` to a map
`x ↦ 2 * x + b k` is transformed by the Artin automorphism of a letter into another one of the
same kind; the tuple `b` changes by an affine-linear rule (the Burau matrix of the letter at
`t = 2`).  If `b` is fixed by the whole word, the homomorphism kills the relators.  If moreover
`b` is not constant, the image of the commutator subgroup of the presented group is a nonzero
group of translations that is stable under halving, so the commutator subgroup is not finitely
generated.

## Main definitions and results

* `Braid.RatAffine`: the affine group of the rational line.
* `Braid.affineHom`, `Braid.affineLetter`, `Braid.affineWord`: the homomorphisms and the action
  of braid words on tuples.
* `Braid.affineHom_artinWordEquiv`: the Artin automorphism of a word acts on these
  homomorphisms through `Braid.affineWord`.
* `Braid.not_fg_commutator_presentedGroup_artinRelator`: if a non-constant tuple is fixed by
  the word, the commutator subgroup of the presented group is not finitely generated.
* `Braid.stevedoreWord`, `Braid.affineWord_stevedoreWord`: the word
  `σ₀ σ₀ σ₁ σ₀⁻¹ σ₂⁻¹ σ₁ σ₂⁻¹` on four strands fixes the tuple `(3, -1, 2, 0)`.
-/

open scoped commutatorElement

namespace Braid

/-- The affine maps `x ↦ slope * x + shift` of the rational line, with `slope ≠ 0`. -/
@[ext]
structure RatAffine where
  /-- The slope of the affine map. -/
  slope : ℚˣ
  /-- The value of the affine map at `0`. -/
  shift : ℚ

namespace RatAffine

/-- The affine maps of the rational line form a group under composition. -/
instance : Group RatAffine where
  mul f g := ⟨f.slope * g.slope, f.shift + f.slope * g.shift⟩
  one := ⟨1, 0⟩
  inv f := ⟨f.slope⁻¹, -((f.slope⁻¹ : ℚˣ) * f.shift)⟩
  mul_assoc f g h := by
    ext
    · exact congrArg Units.val (mul_assoc f.slope g.slope h.slope)
    · change f.shift + f.slope * g.shift + ((f.slope * g.slope : ℚˣ) : ℚ) * h.shift =
        f.shift + f.slope * (g.shift + g.slope * h.shift)
      push_cast
      ring
  one_mul f := by
    ext
    · exact congrArg Units.val (one_mul f.slope)
    · change (0 : ℚ) + ((1 : ℚˣ) : ℚ) * f.shift = f.shift
      simp
  mul_one f := by
    ext
    · exact congrArg Units.val (mul_one f.slope)
    · change f.shift + f.slope * (0 : ℚ) = f.shift
      simp
  inv_mul_cancel f := by
    ext
    · exact congrArg Units.val (inv_mul_cancel f.slope)
    · change -((f.slope⁻¹ : ℚˣ) * f.shift) + (f.slope⁻¹ : ℚˣ) * f.shift = 0
      ring

/-- The slope of a composite. -/
@[simp] theorem mul_slope (f g : RatAffine) : (f * g).slope = f.slope * g.slope := rfl

/-- The value at `0` of a composite. -/
@[simp] theorem mul_shift (f g : RatAffine) : (f * g).shift = f.shift + f.slope * g.shift := rfl

/-- The slope of the identity. -/
@[simp] theorem one_slope : (1 : RatAffine).slope = 1 := rfl

/-- The value at `0` of the identity. -/
@[simp] theorem one_shift : (1 : RatAffine).shift = 0 := rfl

/-- The slope of the inverse. -/
@[simp] theorem inv_slope (f : RatAffine) : f⁻¹.slope = f.slope⁻¹ := rfl

/-- The value at `0` of the inverse. -/
@[simp] theorem inv_shift (f : RatAffine) : f⁻¹.shift = -((f.slope⁻¹ : ℚˣ) * f.shift) := rfl

/-- The slope, as a homomorphism to the units of the rationals. -/
def slopeHom : RatAffine →* ℚˣ where
  toFun := slope
  map_one' := rfl
  map_mul' _ _ := rfl

end RatAffine

variable {n : ℕ}

/-- The affine map `x ↦ 2 * x + c`. -/
def doubling (c : ℚ) : RatAffine := ⟨Units.mk0 2 two_ne_zero, c⟩

/-- The homomorphism of the free group on `x_0, …, x_{n-1}` to the affine group of the rational
line that sends `x_k` to `x ↦ 2 * x + c k`. -/
def affineHom (c : Fin n → ℚ) : FreeGroup (Fin n) →* RatAffine :=
  FreeGroup.lift fun k => doubling (c k)

/-- The value of `affineHom c` at a generator. -/
@[simp]
theorem affineHom_of (c : Fin n → ℚ) (k : Fin n) : affineHom c (FreeGroup.of k) = doubling (c k) :=
  FreeGroup.lift_apply_of

/-- Conjugating `x ↦ 2 * x + d` by `x ↦ 2 * x + c`. -/
theorem doubling_mul_doubling_mul_inv (c d : ℚ) :
    doubling c * doubling d * (doubling c)⁻¹ = doubling (2 * d - c) := by
  ext
  · simp [doubling]
  · simp [doubling]
    ring

/-- Conjugating `x ↦ 2 * x + c` by the inverse of `x ↦ 2 * x + d`. -/
theorem inv_doubling_mul_doubling_mul (c d : ℚ) :
    (doubling d)⁻¹ * doubling c * doubling d = doubling ((c + d) / 2) := by
  ext
  · simp [doubling]
  · simp [doubling]
    ring

/-- The action of a letter of a braid word on the tuples of rationals that makes
`affineHom_artinLetterEquiv` true: the letter `(i, true)` replaces `(c i, c (i + 1))` by
`(2 * c (i + 1) - c i, c i)`, and the letter `(i, false)` replaces it by
`(c (i + 1), (c i + c (i + 1)) / 2)`. -/
def affineLetter (a : Fin (n - 1) × Bool) (c : Fin n → ℚ) : Fin n → ℚ :=
  bif a.2 then
    Function.update (Function.update c ⟨a.1.val, by have := a.1.isLt; omega⟩
      (2 * c ⟨a.1.val + 1, by have := a.1.isLt; omega⟩ - c ⟨a.1.val, by have := a.1.isLt; omega⟩))
      ⟨a.1.val + 1, by have := a.1.isLt; omega⟩ (c ⟨a.1.val, by have := a.1.isLt; omega⟩)
  else
    Function.update (Function.update c ⟨a.1.val, by have := a.1.isLt; omega⟩
      (c ⟨a.1.val + 1, by have := a.1.isLt; omega⟩))
      ⟨a.1.val + 1, by have := a.1.isLt; omega⟩
      ((c ⟨a.1.val, by have := a.1.isLt; omega⟩ + c ⟨a.1.val + 1, by have := a.1.isLt; omega⟩) / 2)

/-- The action of a braid word on the tuples of rationals: the last letter acts first. -/
def affineWord : List (Fin (n - 1) × Bool) → (Fin n → ℚ) → Fin n → ℚ
  | [], c => c
  | a :: w, c => affineLetter a (affineWord w c)

/-- The Artin automorphism of a letter, followed by `affineHom c`, sends the generators to the
maps `x ↦ 2 * x + affineLetter a c k`. -/
theorem affineHom_artinLetterEquiv (a : Fin (n - 1) × Bool) (c : Fin n → ℚ) (k : Fin n) :
    affineHom c (artinLetterEquiv a (FreeGroup.of k)) = doubling (affineLetter a c k) := by
  obtain ⟨i, b⟩ := a
  have hne : (⟨i.val, by have := i.isLt; omega⟩ : Fin n) ≠
      ⟨i.val + 1, by have := i.isLt; omega⟩ := by
    simp [Fin.ext_iff]
  cases b
  · rw [artinLetterEquiv_false]
    by_cases h1 : k = ⟨i.val, by have := i.isLt; omega⟩
    · subst h1
      rw [FreeGroup.artinInvHom_of_left]
      simp [affineLetter]
    · by_cases h2 : k = ⟨i.val + 1, by have := i.isLt; omega⟩
      · subst h2
        rw [FreeGroup.artinInvHom_of_right hne]
        simp [affineLetter, inv_doubling_mul_doubling_mul]
      · rw [FreeGroup.artinInvHom_of_ne h1 h2]
        simp [affineLetter, Function.update_of_ne h1, Function.update_of_ne h2]
  · rw [artinLetterEquiv_true]
    by_cases h1 : k = ⟨i.val, by have := i.isLt; omega⟩
    · subst h1
      rw [FreeGroup.artinHom_of_left]
      simp [affineLetter, doubling_mul_doubling_mul_inv]
    · by_cases h2 : k = ⟨i.val + 1, by have := i.isLt; omega⟩
      · subst h2
        rw [FreeGroup.artinHom_of_right hne]
        simp [affineLetter]
      · rw [FreeGroup.artinHom_of_ne h1 h2]
        simp [affineLetter, Function.update_of_ne h1, Function.update_of_ne h2]

/-- The Artin automorphism of a word, followed by `affineHom c`, is `affineHom (affineWord w c)`. -/
theorem affineHom_artinWordEquiv (w : List (Fin (n - 1) × Bool)) (c : Fin n → ℚ)
    (g : FreeGroup (Fin n)) :
    affineHom c (artinWordEquiv w g) = affineHom (affineWord w c) g := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    have h : (affineHom c).comp ((artinWordEquiv (a :: w)).toMonoidHom) =
        affineHom (affineWord (a :: w) c) := by
      refine FreeGroup.ext_hom _ _ fun k => ?_
      change affineHom c (artinWordEquiv w (artinLetterEquiv a (FreeGroup.of k))) = _
      rw [ih, affineHom_artinLetterEquiv, affineHom_of]
      rfl
    exact DFunLike.congr_fun h g

/-- Conjugating a translation `x ↦ x + c` by the inverse of `x ↦ 2 * x + d` halves `c`. -/
theorem inv_doubling_mul_mul_doubling {f : RatAffine} (hf : f.slope = 1) (d : ℚ) :
    ((doubling d)⁻¹ * f * doubling d).slope = 1 ∧
      ((doubling d)⁻¹ * f * doubling d).shift = f.shift / 2 := by
  constructor
  · simp [doubling, hf]
  · simp [doubling, hf]
    ring

/-- **A group with infinitely generated commutator subgroup.**  Let `w` be a braid word on `n`
strands and `b` a tuple of `n` rationals, not all equal, that is fixed by the action
`affineWord w` of the word.  Then the commutator subgroup of the group presented by the
generators `x_0, …, x_{n-1}` and the relators `x_k⁻¹ * w(x_k)` is not finitely generated: the
group maps to the affine group of the rational line by `x_k ↦ (x ↦ 2 * x + b k)`, and the image
of its commutator subgroup is a nonzero group of translations that is stable under halving. -/
theorem not_fg_commutator_presentedGroup_artinRelator (w : List (Fin (n - 1) × Bool))
    (b : Fin n → ℚ) (hb : affineWord w b = b) {j k : Fin n} (hjk : b j ≠ b k) :
    ¬ (commutator (PresentedGroup (Set.range (artinRelator w)))).FG := by
  intro hfg
  have hrel : ∀ r ∈ Set.range (artinRelator w),
      FreeGroup.lift (fun i => doubling (b i)) r = 1 := by
    rintro _ ⟨i, rfl⟩
    change affineHom b (artinRelator w i) = 1
    rw [artinRelator, map_mul, map_inv, affineHom_artinWordEquiv, hb, inv_mul_cancel]
  let ρ : PresentedGroup (Set.range (artinRelator w)) →* RatAffine :=
    PresentedGroup.toGroup hrel
  have hρ : ∀ i, ρ (PresentedGroup.of i) = doubling (b i) := fun i => by
    change PresentedGroup.toGroup hrel (PresentedGroup.of i) = _
    rw [PresentedGroup.toGroup.of]
  have hslope : ∀ g ∈ commutator (PresentedGroup (Set.range (artinRelator w))),
      (ρ g).slope = 1 := fun g hg =>
    Abelianization.commutator_subset_ker (RatAffine.slopeHom.comp ρ) hg
  -- the translations in the image of the commutator subgroup have bounded denominators
  obtain ⟨S, hS⟩ := hfg
  set N : ℕ := ∏ s ∈ S, (ρ s).shift.den with hN
  have hN0 : (N : ℚ) ≠ 0 := by
    rw [hN]
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun s _ => (ρ s).shift.den_nz
  have key : ∀ g ∈ commutator (PresentedGroup (Set.range (artinRelator w))),
      ∃ m : ℤ, (ρ g).shift = m / N := by
    intro g hg
    rw [← hS] at hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun s => (ρ s).shift.den) hs
      refine ⟨(ρ s).shift.num * q, ?_⟩
      have hden : ((ρ s).shift.den : ℚ) ≠ 0 := by exact_mod_cast (ρ s).shift.den_nz
      rw [eq_div_iff hN0, hN, hq]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    | one => exact ⟨0, by simp⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨m, hm⟩ := ihx
      obtain ⟨m', hm'⟩ := ihy
      refine ⟨m + m', ?_⟩
      rw [map_mul, RatAffine.mul_shift, hm, hm', hslope x (hS ▸ hx)]
      push_cast
      ring
    | inv x hx ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨-m, ?_⟩
      rw [map_inv, RatAffine.inv_shift, hm, hslope x (hS ▸ hx)]
      push_cast
      ring
  -- a nonzero translation in the image, and its halves
  set u : PresentedGroup (Set.range (artinRelator w)) := PresentedGroup.of j with hu
  have hseq : ∀ i : ℕ, ∃ g ∈ commutator (PresentedGroup (Set.range (artinRelator w))),
      (ρ g).shift = (b k - b j) / 2 ^ i := by
    intro i
    induction i with
    | zero =>
      refine ⟨⁅(PresentedGroup.of j : PresentedGroup (Set.range (artinRelator w))),
        PresentedGroup.of k⁆, ?_, ?_⟩
      · rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hρ, hρ,
          doubling_mul_doubling_mul_inv]
        simp [doubling]
        ring
    | succ i ih =>
      obtain ⟨g, hg, hgs⟩ := ih
      have hn : (commutator (PresentedGroup (Set.range (artinRelator w)))).Normal :=
        inferInstance
      refine ⟨u⁻¹ * g * u, hn.conj_mem' g hg u, ?_⟩
      rw [map_mul, map_mul, map_inv, hu, hρ,
        (inv_doubling_mul_mul_doubling (hslope g hg) (b j)).2, hgs, pow_succ]
      ring
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (|(N : ℚ) * (b k - b j)|) (one_lt_two)
  obtain ⟨g, hg, hgs⟩ := hseq i
  obtain ⟨m, hm⟩ := key g hg
  have h2 : (2 : ℚ) ^ i ≠ 0 := by positivity
  have hm1 : (m : ℚ) * 2 ^ i = N * (b k - b j) := by
    rw [hgs] at hm
    field_simp at hm
    linarith
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at hm1
    exact (mul_ne_zero hN0 (sub_ne_zero.2 (Ne.symm hjk))) hm1.symm
  have hm2 : (1 : ℚ) ≤ |(m : ℚ)| := by
    exact_mod_cast Int.one_le_abs hm0
  have h3 : |(N : ℚ) * (b k - b j)| = |(m : ℚ)| * 2 ^ i := by
    rw [← hm1, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ i)]
  rw [h3] at hi
  nlinarith [pow_pos (two_pos : (0 : ℚ) < 2) i]

/-- The braid word `σ₀ σ₀ σ₁ σ₀⁻¹ σ₂⁻¹ σ₁ σ₂⁻¹` on four strands. -/
def stevedoreWord : List (Fin (4 - 1) × Bool) :=
  [((0 : Fin 3), true), ((0 : Fin 3), true), ((1 : Fin 3), true), ((0 : Fin 3), false),
    ((2 : Fin 3), false), ((1 : Fin 3), true), ((2 : Fin 3), false)]

/-- The tuple `(3, -1, 2, 0)` is fixed by the action of `stevedoreWord`. -/
theorem affineWord_stevedoreWord : affineWord stevedoreWord ![3, -1, 2, 0] = ![3, -1, 2, 0] := by
  funext k
  fin_cases k <;> simp [stevedoreWord, affineWord, affineLetter, Function.update] <;> norm_num

end Braid
