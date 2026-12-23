/-
The Hochschild complex of a small linear category with coefficients in a bimodule.
-/
import Canon.CategoryTheory.Linear.Bimodule
import Canon.Lemmas.CategoryTheory.ArrowWord
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Data.Fin.SuccPred

/-!
# The Hochschild complex of a linear category with coefficients in a bimodule

A bimodule `M` over a `k`-linear category `C` (`CategoryTheory.Linear.IsBimodule`) has the
modules `M(x, y) = (M.obj y).obj (op x)`.  The chains of degree `m` are the
tensors `x ⊗ a₁ ⊗ ⋯ ⊗ aₘ` of an `x ∈ M(c₁, c₀)` and a cyclic string of morphisms
`a₁ : c₂ ⟶ c₁`, …, `aₘ : c₀ ⟶ cₘ`.  The faces let `x` absorb a neighbour by the actions or
compose two neighbouring morphisms.  The bimodule `linearYoneda k C` is `C` itself.

The faces are those of the square-zero extension `C + M`, the category with the morphisms
`C(x, y) × M(x, y)`: a chain with coefficients is the cyclic string of that category whose first
entry lies in `M` and whose other entries lie in `C`.

## Main definitions

* `CategoryTheory.Linear.hochschildComplexWith k M`: the Hochschild complex `HC_*(M)` with
  coefficients in `M`.
* `CategoryTheory.Linear.hochschildComplex k C`: the Hochschild complex `HC_*(C)`, that of the
  bimodule `C`.

The cyclic strings, the extension, the faces and the differential are the helpers of the
namespace `CategoryTheory.Hochschild`.
-/

open Function TensorProduct DirectSum

universe u v w w'

noncomputable section

namespace CategoryTheory

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

namespace Hochschild

open Classical

/-- The chains of degree `m`: the sum over the cyclic tuples `(c₀, …, cₘ)` of objects of the
tensor products of the `C(cᵢ₊₁, cᵢ)`. -/
abbrev Chains (m : ℕ) : Type (max u v w) :=
  ⨁ c : Fin (m + 1) → C, ⨂[k] i, (c (i + 1) ⟶ c i)

variable {C} {m : ℕ}

/-- The chain `a₀ ⊗ ⋯ ⊗ aₘ` in the summand of `c`, as a multilinear map in the `aᵢ`. -/
def of (c : Fin (m + 1) → C) :
    MultilinearMap k (fun i => c (i + 1) ⟶ c i) (Chains k C m) :=
  (DirectSum.lof k _ _ c).compMultilinearMap (PiTensorProduct.tprod k)

/-- The place `j` after deleting the place after `i`. -/
theorem val_succAbove_succ (i j : Fin (m + 1)) :
    (i.succ.succAbove j : ℕ) = if (j : ℕ) ≤ i then (j : ℕ) else j + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val,
    Nat.lt_succ_iff]

/-- The place into which `l` is merged. -/
theorem val_predAbove (i : Fin (m + 1)) (l : Fin (m + 2)) :
    (i.predAbove l : ℕ) = if (l : ℕ) ≤ i then (l : ℕ) else l - 1 := by
  rcases le_or_gt (l : ℕ) i with h | h
  · rw [if_pos h, Fin.predAbove_of_le_castSucc _ _ h]; rfl
  · rw [if_neg h.not_ge, Fin.predAbove_of_castSucc_lt _ _ h]; rfl

/-- Successor and `succAbove` commute away from the deleted place. -/
theorem succAbove_add_one (i j : Fin (m + 1)) (h : j ≠ i) :
    i.succ.succAbove (j + 1) = i.succ.succAbove j + 1 := by
  have := i.isLt; have := j.isLt
  have := Fin.val_ne_of_ne h
  apply Fin.ext
  simp only [val_succAbove_succ, Fin.val_add_one, Fin.ext_iff, Fin.val_last]
  grind

/-- The place after the merged pair. -/
theorem succAbove_self_add_one (i : Fin (m + 1)) :
    i.succ.succAbove (i + 1) = i.succ + 1 := by
  have := i.isLt
  apply Fin.ext
  simp only [val_succAbove_succ, Fin.val_succ, Fin.val_add_one, Fin.ext_iff, Fin.val_last]
  grind

/-- The entries after composing those at `i` and `i + 1`. -/
def innerEntry (c : Fin (m + 2) → C) (i : Fin (m + 1)) (a : ∀ l, c (l + 1) ⟶ c l)
    (j : Fin (m + 1)) : c (i.succ.succAbove (j + 1)) ⟶ c (i.succ.succAbove j) :=
  if h : j = i then
    eqToHom (by rw [h, succAbove_self_add_one]) ≫ a i.succ ≫
      eqToHom (congrArg c (Fin.coeSucc_eq_succ).symm) ≫ a i.castSucc ≫
      eqToHom (by rw [h, Fin.succAbove_succ_self])
  else eqToHom (congrArg c (succAbove_add_one i j h)) ≫ a (i.succ.succAbove j)

omit [Preadditive C] in
/-- Only the entry at `predAbove` depends on the `l`th morphism. -/
theorem innerEntry_update_of_ne [DecidableEq (Fin (m + 2))] (c : Fin (m + 2) → C)
    (i : Fin (m + 1)) (a : ∀ l, c (l + 1) ⟶ c l) (l : Fin (m + 2)) (v : c (l + 1) ⟶ c l)
    (j : Fin (m + 1)) (hj : j ≠ i.predAbove l) :
    innerEntry c i (update a l v) j = innerEntry c i a j := by
  have := Fin.val_ne_of_ne hj
  simp only [val_predAbove] at this
  unfold innerEntry
  split_ifs with h
  · subst h
    rw [update_of_ne (by rintro rfl; simp at this),
      update_of_ne (by rintro rfl; simp at this)]
  · have hne : i.succ.succAbove j ≠ l := by
      rintro rfl
      simp only [val_succAbove_succ] at this
      grind
    rw [update_of_ne hne]

omit [Preadditive C] in
/-- The entry at `predAbove` depends on the `l`th morphism by pre- and postcomposition. -/
theorem exists_innerEntry_update [DecidableEq (Fin (m + 2))] (c : Fin (m + 2) → C)
    (i : Fin (m + 1)) (a : ∀ l, c (l + 1) ⟶ c l) (l : Fin (m + 2)) :
    ∃ (p : c (i.succ.succAbove (i.predAbove l + 1)) ⟶ c (l + 1))
      (q : c l ⟶ c (i.succ.succAbove (i.predAbove l))),
      ∀ v, innerEntry c i (update a l v) (i.predAbove l) = p ≫ v ≫ q := by
  suffices ∀ j, j = i.predAbove l → ∃ (p : c (i.succ.succAbove (j + 1)) ⟶ c (l + 1))
      (q : c l ⟶ c (i.succ.succAbove j)),
      ∀ v, innerEntry c i (update a l v) j = p ≫ v ≫ q from this _ rfl
  intro j hj
  have hv := congrArg Fin.val hj
  simp only [val_predAbove] at hv
  unfold innerEntry
  by_cases h : j = i
  · subst h
    simp only [dif_pos]
    have : l = j.castSucc ∨ l = j.succ ∨ False := by
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      have := j.isLt
      grind
    rcases this with rfl | rfl | hf
    · exact ⟨eqToHom (by rw [succAbove_self_add_one]) ≫ a j.succ ≫
        eqToHom (congrArg c (Fin.coeSucc_eq_succ).symm), eqToHom (by
          rw [Fin.succAbove_succ_self]), fun v => by
            simp [update_of_ne (Fin.castSucc_lt_succ (i := j)).ne']⟩
    · exact ⟨eqToHom (by rw [succAbove_self_add_one]),
        eqToHom (congrArg c (Fin.coeSucc_eq_succ).symm) ≫ a j.castSucc ≫
          eqToHom (by rw [Fin.succAbove_succ_self]), fun v => by
            simp [update_of_ne (Fin.castSucc_lt_succ (i := j)).ne]⟩
    · exact hf.elim
  · obtain rfl : i.succ.succAbove j = l := by
      have := Fin.val_ne_of_ne h
      rw [Fin.ext_iff, val_succAbove_succ]
      grind
    exact ⟨eqToHom (congrArg c (succAbove_add_one i j h)), 𝟙 _, fun v => by simp [h]⟩

variable (C) in
/-- The face `dᵢ`, `i ≤ m`, which composes the entries at `i` and `i + 1`:
`a₀ ⊗ ⋯ ⊗ aᵢ ∘ aᵢ₊₁ ⊗ ⋯ ⊗ aₘ₊₁`. -/
def innerFace (i : Fin (m + 1)) : Chains k C (m + 1) →ₗ[k] Chains k C m :=
  DirectSum.toModule k _ _ fun c => PiTensorProduct.lift
    ((DirectSum.lof k _ _ fun j => c (i.succ.succAbove j)).compMultilinearMap
      (Linear.mergeTensor k i.predAbove (innerEntry c i)
        (fun a l v j hj => innerEntry_update_of_ne c i a l v j hj)
        (fun a l => exists_innerEntry_update c i a l)))

variable (C) in
/-- The rotation `a₀ ⊗ ⋯ ⊗ aₘ ↦ aₘ ⊗ a₀ ⊗ ⋯ ⊗ aₘ₋₁`. -/
def rotate : Chains k C m →ₗ[k] Chains k C m :=
  DirectSum.toModule k _ _ fun c => PiTensorProduct.lift
    ((DirectSum.lof k _ _ fun j => c (j - 1)).compMultilinearMap
      (Linear.mergeTensor k (x' := fun j => c (j + 1 - 1)) (y' := fun j => c (j - 1)) (· + 1)
        (fun a j => eqToHom (congrArg c (by simp)) ≫ a (j - 1))
        (fun a l v j hj => by rw [update_of_ne]; rintro rfl; simp at hj)
        (fun a l => ⟨eqToHom (congrArg c (by simp)), eqToHom (congrArg c (by simp)),
          fun v => by grind [eqToHom_refl]⟩)))

variable (C) in
/-- The faces `d₀, …, dₘ₊₁`; the last is `(aₘ₊₁ ∘ a₀) ⊗ a₁ ⊗ ⋯ ⊗ aₘ`. -/
def face : Fin (m + 2) → (Chains k C (m + 1) →ₗ[k] Chains k C m) :=
  Fin.lastCases (innerFace k C 0 ∘ₗ rotate k C) (innerFace k C)

variable (C) in
/-- The Hochschild differential `b = Σ (-1)ⁱ dᵢ`. -/
def differential (m : ℕ) : Chains k C (m + 1) →ₗ[k] Chains k C m :=
  ∑ i : Fin (m + 2), (-1 : k) ^ (i : ℕ) • face k C i

/-! ### The square of the differential -/

open ArrowWord (mk)

/-- Chains with the same entries, as morphisms of `C`, are equal. -/
theorem of_ext {c c' : Fin (m + 1) → C} {a : ∀ i, c (i + 1) ⟶ c i} {a' : ∀ i, c' (i + 1) ⟶ c' i}
    (h : ∀ i, mk (a i) = mk (a' i)) : of k c a = of k c' a' := by
  obtain rfl : c = c' := funext fun i => (ArrowWord.eq_of_mk_eq (h i)).2
  exact congrArg _ (funext fun i => ArrowWord.mk_injective (h i))

/-- The entries of a chain as a sequence of words. -/
def word (c : Fin (m + 1) → C) (a : ∀ i, c (i + 1) ⟶ c i) (l : ℕ) : ArrowWord C :=
  if h : l < m + 1 then mk (a ⟨l, h⟩) else 1

/-- Merging the entries at `i` and `i + 1`. -/
def mergeWord (i : ℕ) (e : ℕ → ArrowWord C) (l : ℕ) : ArrowWord C :=
  if l < i then e l else if l = i then e (i + 1) * e i else e (l + 1)

/-- Merging the last entry, at `N`, into the first. -/
def closeWord (N : ℕ) (e : ℕ → ArrowWord C) (l : ℕ) : ArrowWord C :=
  if l = 0 then e 0 * e N else e l

/-- The face `j` on the words of the entries `0, …, N`. -/
def faceWord (N j : ℕ) (e : ℕ → ArrowWord C) : ℕ → ArrowWord C :=
  if j < N then mergeWord j e else closeWord N e

omit [Preadditive C] in
/-- The simplicial identity on words. -/
theorem faceWord_faceWord (N i j l : ℕ) (hij : i ≤ j) (hj : j ≤ N) (hl : l < N)
    (e : ℕ → ArrowWord C) :
    faceWord N i (faceWord (N + 1) (j + 1) e) l = faceWord N j (faceWord (N + 1) i e) l := by
  rcases hj.lt_or_eq with hjN | rfl
  · simp only [faceWord, if_pos hjN, if_pos (hij.trans_lt hjN),
      if_pos (show j + 1 < N + 1 by omega), if_pos (show i < N + 1 by omega)]
    rcases lt_trichotomy l i with h | rfl | h
    · simp [mergeWord, h, h.trans_le hij, show l < j + 1 by omega]
    · rcases hij.lt_or_eq with h' | rfl
      · simp [mergeWord, h', show l < j + 1 by omega, show l + 1 < j + 1 by omega]
      · simp [mergeWord, mul_assoc]
    · rcases lt_trichotomy l j with h' | rfl | h'
      · simp [mergeWord, h.not_gt, h.ne', h', show l + 1 < j + 1 by omega]
      · simp [mergeWord, h.not_gt, h.ne', show ¬l + 1 < i by omega, show l + 1 ≠ i by omega]
      · simp [mergeWord, h.not_gt, h.ne', h'.not_gt, h'.ne', show ¬l + 1 < i by omega,
          show l + 1 ≠ i by omega, show ¬l + 1 < j + 1 by omega]
  · rcases hij.lt_or_eq with hiN | rfl
    · simp only [faceWord, if_pos hiN, lt_irrefl, if_false,
        if_pos (show i < j + 1 by omega)]
      rcases Nat.eq_zero_or_pos l with rfl | h0
      · rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [mergeWord, closeWord, hiN.ne', mul_assoc]
        · simp [mergeWord, closeWord, hi, hiN.not_gt, hiN.ne']
      · rcases lt_trichotomy l i with h | rfl | h
        · simp [mergeWord, closeWord, h, h0.ne']
        · simp [mergeWord, closeWord, h0.ne']
        · simp [mergeWord, closeWord, h.not_gt, h.ne', h0.ne']
    · simp only [faceWord, lt_irrefl, if_false, if_pos (Nat.lt_succ_self i)]
      rcases Nat.eq_zero_or_pos l with rfl | h0
      · simp [mergeWord, closeWord, hl, hl.ne', mul_assoc]
      · simp [mergeWord, closeWord, hl, h0.ne']

omit [Preadditive C] in
/-- A face only reads the words at `0, …, N`. -/
theorem faceWord_congr (N j l : ℕ) (hl : l < N) {e e' : ℕ → ArrowWord C}
    (h : ∀ p ≤ N, e p = e' p) : faceWord N j e l = faceWord N j e' l := by
  unfold faceWord
  split_ifs with hj <;> simp only [mergeWord, closeWord] <;> split_ifs <;> grind

/-- A face of a chain is the chain of the merged words. -/
theorem face_of (j : Fin (m + 2)) (c : Fin (m + 2) → C) (a : ∀ i, c (i + 1) ⟶ c i) :
    ∃ (c' : Fin (m + 1) → C) (a' : ∀ i, c' (i + 1) ⟶ c' i),
      face k C j (of k c a) = of k c' a' ∧
        ∀ l : Fin (m + 1), mk (a' l) = faceWord (m + 1) j (word c a) l := by
  have inner : ∀ (i : Fin (m + 1)) (c : Fin (m + 2) → C) (a : ∀ l, c (l + 1) ⟶ c l),
      innerFace k C i (of k c a) = of k (fun j => c (i.succ.succAbove j)) (innerEntry c i a) := fun i c a => by
    simp [innerFace, of]
  have words : ∀ (i : Fin (m + 1)) (c : Fin (m + 2) → C) (a : ∀ l, c (l + 1) ⟶ c l) (l),
      mk (innerEntry c i a l) = mergeWord i (word c a) l := fun i c a l => by
    have := i.isLt; have := l.isLt
    unfold innerEntry mergeWord word
    split_ifs with h h₁ h₂ h₃ <;> (try subst h) <;> (try omega)
    · rw [ArrowWord.mk_eqToHom_comp, ← ArrowWord.mk_mul_mk]
      erw [ArrowWord.mk_eqToHom_comp, ArrowWord.mk_comp_eqToHom]
      rfl
    all_goals
      have := Fin.val_ne_of_ne h
      simp only [ArrowWord.mk_eqToHom_comp]
      have key : ∀ {p q : Fin (m + 2)}, p = q → mk (a p) = mk (a q) := fun h => by rw [h]
      exact key (by simp only [Fin.succAbove, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc,
        Fin.val_succ]; grind)
  refine Fin.lastCases ?_ ?_ j
  · have rot : rotate k C (of k c a) = of k (fun j => c (j - 1))
        (fun j => eqToHom (congrArg c (by simp)) ≫ a (j - 1)) := by simp [rotate, of]
    refine ⟨_, _, by rw [face, Fin.lastCases_last, LinearMap.comp_apply, rot, inner], fun l => ?_⟩
    rw [words]
    have := l.isLt
    have hsub : ∀ p : Fin (m + 2), ((p - 1 : Fin (m + 2)) : ℕ) =
        if (p : ℕ) = 0 then m + 1 else (p : ℕ) - 1 := fun p => by
      rw [Fin.coe_sub_one]; simp only [Fin.ext_iff, Fin.val_zero]
    unfold faceWord mergeWord closeWord word
    simp only [Fin.val_last, Fin.val_zero, lt_irrefl, if_false, ArrowWord.mk_eqToHom_comp]
    have key : ∀ {p q : Fin (m + 2)}, p.val = q.val → mk (a p) = mk (a q) := fun h => by
      rw [Fin.ext h]
    rcases Nat.eq_zero_or_pos (l : ℕ) with h | h
    · simp (disch := omega) only [if_neg, if_pos]
      split_ifs
      all_goals first | omega | skip
      refine congrArg₂ (· * ·) ((ArrowWord.mk_eqToHom_comp _ _).trans ?_)
        ((ArrowWord.mk_eqToHom_comp _ _).trans ?_) <;>
        simp (disch := omega) only [dif_pos] <;> refine key ?_ <;> rw [hsub] <;> simp
    · simp (disch := omega) only [dif_pos, if_neg]
      exact key (by rw [hsub]; simp)
  · intro i
    refine ⟨_, _, by rw [face, Fin.lastCases_castSucc, inner], fun l => ?_⟩
    rw [words, faceWord, Fin.val_castSucc, if_pos i.isLt]

/-- The simplicial identity `dᵢ dⱼ₊₁ = dⱼ dᵢ` for `i ≤ j`. -/
theorem face_comp_face (i j : Fin (m + 2)) (h : i ≤ j) :
    face k C i ∘ₗ face k C j.succ = face k C j ∘ₗ face k C i.castSucc := by
  refine DirectSum.linearMap_ext k fun c => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  show face k C i (face k C j.succ (of k c a)) = face k C j (face k C i.castSucc (of k c a))
  obtain ⟨c₁, a₁, h₁, w₁⟩ := face_of k j.succ c a
  obtain ⟨c₂, a₂, h₂, w₂⟩ := face_of k i c₁ a₁
  obtain ⟨c₃, a₃, h₃, w₃⟩ := face_of k i.castSucc c a
  obtain ⟨c₄, a₄, h₄, w₄⟩ := face_of k j c₃ a₃
  rw [h₁, h₂, h₃, h₄]
  refine of_ext k fun l => ?_
  have hw : ∀ {c' : Fin (m + 2) → C} (a' : ∀ i, c' (i + 1) ⟶ c' i) (e : ℕ → ArrowWord C),
      (∀ p : Fin (m + 2), mk (a' p) = e p) → ∀ p ≤ m + 1, word c' a' p = e p := fun a' e he p hp => by
    rw [word, dif_pos (Nat.lt_succ_of_le hp)]
    exact he ⟨p, _⟩
  rw [w₂, w₄, faceWord_congr _ _ _ l.isLt (hw a₁ _ w₁),
    faceWord_congr _ _ _ l.isLt (hw a₃ _ w₃)]
  exact faceWord_faceWord (m + 1) i j l h (Nat.le_of_lt_succ j.isLt) l.isLt (word c a)

variable (C) in
/-- The differential squares to zero. -/
theorem differential_comp (m : ℕ) : differential k C m ∘ₗ differential k C (m + 1) = 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [differential, LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, ← Finset.sum_product']
  let S : Finset (Fin (m + 2) × Fin (m + 3)) := {p | (p.2 : ℕ) ≤ (p.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Equiv.sum_comp (Equiv.prodComm (Fin (m + 2)) (Fin (m + 3))), ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (⟨p.2, by have := p.1.isLt; simp [S] at hp; omega⟩, p.1.succ))
    (fun p hp => (⟨p.2 - 1, by have := p.2.isLt; simp [S] at hp; omega⟩, p.1.castSucc))
    (fun p hp => by simp [S] at hp ⊢; omega) (fun p hp => by simp [S] at hp ⊢; omega)
    (fun p hp => by simp) (fun p hp => by simp [S] at hp; ext <;> simp; omega) fun p hp => ?_
  simp [S] at hp
  have h := face_comp_face k (C := C) ⟨p.2, by have := p.1.isLt; omega⟩ p.1 hp
  simp only [Fin.castSucc_mk, Fin.eta] at h
  have hx := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply] at hx
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hx, ← neg_smul]
  congr 1
  simp only [Fin.val_succ, pow_succ]
  ring

end Hochschild

namespace Hochschild

open Classical Opposite

variable {C} (M : C ⥤ Cᵒᵖ ⥤ ModuleCat.{w'} k) [Linear.IsBimodule k M]

/-- The objects of the square-zero extension `C + M`: those of `C`. -/
def Extension (_M : C ⥤ Cᵒᵖ ⥤ ModuleCat.{w'} k) : Type u := C

namespace Extension

variable {k M}

/-- An object of `C` as an object of `C + M`. -/
abbrev mk (X : C) : Extension k M := X

/-- The object of `C` of an object of `C + M`. -/
abbrev base (X : Extension k M) : C := X

/-- The morphisms of `C + M` are pairs of a morphism and an element of `M`. -/
instance : CategoryStruct.{max v w'} (Extension k M) where
  Hom X Y := (X.base ⟶ Y.base) × ((M.obj Y.base).obj (op X.base))
  id X := (𝟙 X.base, 0)
  comp {X Y Z} f g :=
    (f.1 ≫ g.1, (M.map g.1).app (op X.base) f.2 + (M.obj Z.base).map f.1.op g.2)

omit [Preadditive C] [Linear k C] [Linear.IsBimodule k M] in
theorem comp_fst {X Y Z : Extension k M} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

omit [Preadditive C] [Linear k C] [Linear.IsBimodule k M] in
theorem comp_snd {X Y Z : Extension k M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).2 = (M.map g.1).app (op X.base) f.2 + (M.obj Z.base).map f.1.op g.2 :=
  rfl

omit [Preadditive C] [Linear k C] [Linear.IsBimodule k M] in
/-- The two actions commute. -/
theorem action_comm {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (x : (M.obj Y).obj (op X')) :
    (M.map g).app (op X) ((M.obj Y).map f.op x) = (M.obj Y').map f.op ((M.map g).app (op X') x) :=
  (ConcreteCategory.congr_hom ((M.map g).naturality f.op) x :)

instance : Category.{max v w'} (Extension k M) where
  id_comp {X Y} f := Prod.ext (Category.id_comp f.1) (by
    show (M.map f.1).app (op X.base) 0 + (M.obj Y.base).map (𝟙 X.base).op f.2 = f.2
    simp)
  comp_id {X Y} f := Prod.ext (Category.comp_id f.1) (by
    show (M.map (𝟙 Y.base)).app (op X.base) f.2 + (M.obj Y.base).map f.1.op 0 = f.2
    simp)
  assoc {W X Y Z} f g h := Prod.ext (Category.assoc f.1 g.1 h.1) (by
    simp only [comp_snd, comp_fst, map_add, action_comm, add_assoc]
    simp)

instance (X Y : Extension k M) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup ((X.base ⟶ Y.base) × ((M.obj Y.base).obj (op X.base))))

instance (X Y : Extension k M) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k ((X.base ⟶ Y.base) × ((M.obj Y.base).obj (op X.base))))

instance : Preadditive (Extension k M) where
  homGroup _ _ := inferInstance
  add_comp X Y Z f g h := Prod.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1) (by
    show (M.map h.1).app (op X.base) (f.2 + g.2) + (M.obj Z.base).map (f.1 + g.1).op h.2 =
      ((M.map h.1).app (op X.base) f.2 + (M.obj Z.base).map f.1.op h.2) +
        ((M.map h.1).app (op X.base) g.2 + (M.obj Z.base).map g.1.op h.2)
    rw [Linear.IsBimodule.map_op_add (k := k), map_add]
    simp only [ModuleCat.hom_add, LinearMap.add_apply]
    abel)
  comp_add X Y Z f g h := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1) (by
    show (M.map (g.1 + h.1)).app (op X.base) f.2 + (M.obj Z.base).map f.1.op (g.2 + h.2) =
      ((M.map g.1).app (op X.base) f.2 + (M.obj Z.base).map f.1.op g.2) +
        ((M.map h.1).app (op X.base) f.2 + (M.obj Z.base).map f.1.op h.2)
    rw [Linear.IsBimodule.map_add (k := k), map_add]
    simp only [ModuleCat.hom_add, LinearMap.add_apply]
    abel)

instance : Linear k (Extension k M) where
  homModule _ _ := inferInstance
  smul_comp X Y Z r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1) (by
    show (M.map g.1).app (op X.base) (r • f.2) + (M.obj Z.base).map (r • f.1).op g.2 =
      r • ((M.map g.1).app (op X.base) f.2 + (M.obj Z.base).map f.1.op g.2)
    rw [Linear.IsBimodule.map_op_smul, map_smul]
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, smul_add])
  comp_smul X Y Z f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1) (by
    show (M.map (r • g.1)).app (op X.base) f.2 + (M.obj Z.base).map f.1.op (r • g.2) =
      r • ((M.map g.1).app (op X.base) f.2 + (M.obj Z.base).map f.1.op g.2)
    rw [Linear.IsBimodule.map_smul, map_smul]
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, smul_add])

end Extension

/-- The chains of degree `m` with coefficients: over the cyclic tuples `(c₀, …, cₘ)`, the sum of
`M(c₁, c₀) ⊗ C(c₂, c₁) ⊗ ⋯ ⊗ C(c₀, cₘ)`. -/
abbrev CoeffChains (m : ℕ) : Type (max u v w w') :=
  ⨁ c : Fin (m + 1) → C,
    ((M.obj (c 0)).obj (op (c (0 + 1)))) ⊗[k] (⨂[k] i : Fin m, (c (i.succ + 1) ⟶ c i.succ))

variable {m}

/-- A chain with coefficients as a cyclic string of `C + M`. -/
def toExtension (m : ℕ) : CoeffChains k M m →ₗ[k] Chains k (Extension k M) m :=
  DirectSum.toModule k _ _ fun c => TensorProduct.lift
    ((PiTensorProduct.lift.toLinearMap ∘ₗ
        MultilinearMap.compLinearMapₗ (fun i : Fin m =>
          LinearMap.inl k (c (i.succ + 1) ⟶ c i.succ) _)) ∘ₗ
      (of k (fun i => (Extension.mk (c i) : Extension k M))).curryLeft ∘ₗ
        LinearMap.inr k (c (0 + 1) ⟶ c 0) _)

/-- The entries of a chain with coefficients among those of a cyclic string of `C + M`, the first
from `M` and the others from `C`. -/
def fromExtensionEntries {c : Fin (m + 1) → Extension k M} :
    MultilinearMap k (fun i => c (i + 1) ⟶ c i) (CoeffChains k M m) :=
  LinearMap.uncurryLeft
    { toFun := fun f => ((DirectSum.lof k _ _ fun i => (c i).base).comp
          (TensorProduct.mk k _ _ f.2)).compMultilinearMap
        ((PiTensorProduct.tprod k).compLinearMap fun i : Fin m =>
          LinearMap.fst k ((c (i.succ + 1)).base ⟶ (c i.succ).base) _)
      map_add' := fun f g => MultilinearMap.ext fun a => by
        simp [show (f + g).2 = f.2 + g.2 from rfl]
      map_smul' := fun r f => MultilinearMap.ext fun a => by
        simp only [show (r • f).2 = r • f.2 from rfl, LinearMap.compMultilinearMap_apply,
          MultilinearMap.smul_apply, MultilinearMap.compLinearMap_apply, LinearMap.comp_apply,
          TensorProduct.mk_apply]
        exact (congrArg _ (TensorProduct.smul_tmul' r _ _).symm).trans (map_smul _ r _) }

/-- The part of a cyclic string of `C + M` with first entry in `M` and the others in `C`. -/
def fromExtension (m : ℕ) : Chains k (Extension k M) m →ₗ[k] CoeffChains k M m :=
  DirectSum.toModule k _ _ fun _ => PiTensorProduct.lift (fromExtensionEntries k M)

/-- The chain `x ⊗ a₁ ⊗ ⋯ ⊗ aₘ`. -/
def coeff (c : Fin (m + 1) → C) (x : (M.obj (c 0)).obj (op (c (0 + 1))))
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) : CoeffChains k M m :=
  DirectSum.lof k _ _ c (x ⊗ₜ PiTensorProduct.tprod k a)

variable (m) in
/-- The Hochschild differential with coefficients, that of the cyclic strings of `C + M`:
`x ⊗ a₁ ⊗ ⋯ ⊗ aₘ₊₁ ↦ x a₁ ⊗ a₂ ⊗ ⋯ + Σ (-1)ⁱ x ⊗ ⋯ ⊗ aᵢ aᵢ₊₁ ⊗ ⋯ + (-1)ᵐ⁺¹ aₘ₊₁ x ⊗ a₁ ⊗ ⋯`. -/
def coeffDifferential : CoeffChains k M (m + 1) →ₗ[k] CoeffChains k M m :=
  fromExtension k M m ∘ₗ differential k (Extension k M) m ∘ₗ toExtension k M (m + 1)

theorem toExtension_coeff (c : Fin (m + 1) → C) (x : (M.obj (c 0)).obj (op (c (0 + 1))))
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    toExtension k M m (coeff k M c x a) = of k (fun i => (Extension.mk (c i) : Extension k M))
      (Fin.cons ((0, x) : (Extension.mk (c (0 + 1)) : Extension k M) ⟶ Extension.mk (c 0)) fun i => (a i, 0)) := by
  simp [toExtension, coeff, MultilinearMap.curryLeft_apply]
  rfl

theorem fromExtension_of (c : Fin (m + 1) → Extension k M) (a : ∀ i, c (i + 1) ⟶ c i) :
    fromExtension k M m (of k c a) =
      coeff k M (fun i => (c i).base) (a 0).2 fun i => (a i.succ).1 := by
  simp [fromExtension, fromExtensionEntries, of, coeff, Fin.tail]
  rfl

/-- A product of two entries lies in `M` when one does and the other in `C`, and in `C` when
both do. -/
theorem comp_entries {X Y X' Y' U V : Extension k M} {f : X ⟶ Y} {g : X' ⟶ Y'} {h : U ⟶ V}
    (e : ArrowWord.mk h = ArrowWord.mk f * ArrowWord.mk g) :
    (f.1 = 0 ∨ g.1 = 0 → h.1 = 0) ∧ (f.2 = 0 → g.2 = 0 → h.2 = 0) := by
  by_cases hY : Y = X'
  · subst hY
    rw [ArrowWord.mk_mul_mk] at e
    obtain ⟨rfl, rfl⟩ := ArrowWord.eq_of_mk_eq e
    rw [ArrowWord.mk_injective e]
    refine ⟨?_, fun hf hg => ?_⟩
    · rintro (hf | hg) <;> simp [Extension.comp_fst, *]
    · simp [Extension.comp_snd, hf, hg]
  · exact absurd e (by
      show ArrowWord.of _ ≠ ArrowWord.mul (.of _) (.of _)
      simp [ArrowWord.mul, hY])

/-- An entry with the word of another one has the same components zero. -/
theorem components_eq_zero {X Y U V : Extension k M} {f : X ⟶ Y} {h : U ⟶ V}
    (e : ArrowWord.mk h = ArrowWord.mk f) : (f.1 = 0 → h.1 = 0) ∧ (f.2 = 0 → h.2 = 0) := by
  obtain ⟨rfl, rfl⟩ := ArrowWord.eq_of_mk_eq e
  rw [ArrowWord.mk_injective e]
  exact ⟨id, id⟩

/-- A face of a string with first entry in `M` and the others in `C` is such a string. -/
theorem exists_face_of (j : Fin (m + 2)) (c : Fin (m + 2) → Extension k M)
    (a : ∀ i, c (i + 1) ⟶ c i) (h₀ : (a 0).1 = 0) (h : ∀ i : Fin (m + 1), (a i.succ).2 = 0) :
    ∃ (c' : Fin (m + 1) → Extension k M) (a' : ∀ i, c' (i + 1) ⟶ c' i),
      face k (Extension k M) j (of k c a) = of k c' a' ∧
        (∀ l : Fin (m + 1), ArrowWord.mk (a' l) = faceWord (m + 1) j (word c a) l) ∧
        (a' 0).1 = 0 ∧ ∀ i : Fin m, (a' i.succ).2 = 0 := by
  obtain ⟨c', a', e, hw⟩ := face_of k j c a
  have hword : ∀ p (hp : p < m + 2), word c a p = ArrowWord.mk (a ⟨p, hp⟩) := fun p hp => by
    rw [word, dif_pos hp]
  have hC : ∀ p (hp : p < m + 2), 0 < p → (a ⟨p, hp⟩).2 = 0 := fun p hp h0 => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    exact h ⟨q, by omega⟩
  refine ⟨c', a', e, hw, ?_, fun i => ?_⟩
  · have h0 := hw 0
    simp only [faceWord, Fin.val_zero] at h0
    split_ifs at h0 with h1
    · simp only [mergeWord] at h0
      split_ifs at h0 with h2 h3
      · rw [hword 0 (by omega)] at h0
        exact (components_eq_zero k M h0).1 h₀
      · rw [← h3, hword (0 + 1) (by omega), hword 0 (by omega)] at h0
        exact (comp_entries k M h0).1 (.inr h₀)
      · omega
    · simp only [closeWord, if_true] at h0
      rw [hword 0 (by omega), hword (m + 1) (by omega)] at h0
      exact (comp_entries k M h0).1 (.inl h₀)
  · have hi := hw i.succ
    have := i.isLt
    simp only [faceWord, Fin.val_succ] at hi
    split_ifs at hi with h1
    · simp only [mergeWord] at hi
      split_ifs at hi with h2 h3
      · rw [hword _ (by omega)] at hi
        exact (components_eq_zero k M hi).2 (hC _ _ (by omega))
      · rw [hword _ (by omega), hword _ (by omega)] at hi
        exact (comp_entries k M hi).2 (hC _ _ (by omega)) (hC _ _ (by omega))
      · rw [hword _ (by omega)] at hi
        exact (components_eq_zero k M hi).2 (hC _ _ (by omega))
    · rw [closeWord, if_neg (by omega), hword _ (by omega)] at hi
      exact (components_eq_zero k M hi).2 (hC _ _ (by omega))

/-- A string with first entry in `M` and the others in `C` comes from a chain with
coefficients. -/
theorem toExtension_fromExtension_of (c : Fin (m + 1) → Extension k M)
    (a : ∀ i, c (i + 1) ⟶ c i) (h₀ : (a 0).1 = 0) (h : ∀ i : Fin m, (a i.succ).2 = 0) :
    toExtension k M m (fromExtension k M m (of k c a)) = of k c a := by
  rw [fromExtension_of, toExtension_coeff]
  refine congrArg (of k c) (funext (Fin.cases ?_ fun i => ?_))
  · exact Prod.ext h₀.symm rfl
  · exact Prod.ext rfl (h i).symm

/-- The differential of `C + M` keeps the strings of chains with coefficients. -/
theorem toExtension_coeffDifferential (m : ℕ) :
    toExtension k M m ∘ₗ coeffDifferential k M m =
      differential k (Extension k M) m ∘ₗ toExtension k M (m + 1) := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    show toExtension k M m (fromExtension k M m (differential k (Extension k M) m
      (toExtension k M (m + 1) (coeff k M c x a)))) =
        differential k (Extension k M) m (toExtension k M (m + 1) (coeff k M c x a))
    rw [toExtension_coeff]
    simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨c', a', e, -, h₀, h⟩ := exists_face_of k M j (fun i => Extension.mk (c i))
      (Fin.cons ((0, x) : (Extension.mk (c (0 + 1)) : Extension k M) ⟶ Extension.mk (c 0)) fun i => (a i, 0))
      rfl (fun i => rfl)
    rw [e, toExtension_fromExtension_of k M c' a' h₀ h]
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

/-- The differential with coefficients squares to zero. -/
theorem coeffDifferential_comp (m : ℕ) :
    coeffDifferential k M m ∘ₗ coeffDifferential k M (m + 1) = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  conv_lhs => rw [coeffDifferential]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply (toExtension k M (m + 1)),
    toExtension_coeffDifferential, LinearMap.comp_apply,
    ← LinearMap.comp_apply (differential k (Extension k M) m), differential_comp,
    LinearMap.zero_apply, map_zero]

end Hochschild

namespace Linear

variable {C}

/-- The **Hochschild complex** `HC_*(M)` of a small `k`-linear category `C` with coefficients in
a `C`-`C`-bimodule `M`.  In degree `m` it is the sum over the tuples `(c₀, …, cₘ)` of objects of
`M(c₁, c₀) ⊗ C(c₂, c₁) ⊗ ⋯ ⊗ C(c₀, cₘ)`, and the differential sends `x ⊗ a₁ ⊗ ⋯ ⊗ aₘ` to
`x a₁ ⊗ a₂ ⊗ ⋯ ⊗ aₘ + Σ_{0 < i < m} (-1)ⁱ x ⊗ ⋯ ⊗ (aᵢ ∘ aᵢ₊₁) ⊗ ⋯ ⊗ aₘ` plus
`(-1)ᵐ aₘ x ⊗ a₁ ⊗ ⋯ ⊗ aₘ₋₁`.  For a category with one object it is the Hochschild complex of an
algebra with coefficients in a bimodule.

See more: morrison-walker-blob-complex p.27
See more: morrison-walker-blob-complex p.33
Convention: a bimodule is a functor `C ⥤ Cᵒᵖ ⥤ ModuleCat k` linear in both variables, hence unital; composition is written right to left in the formulas, Mathlib's `f ≫ g` being `g ∘ f`; `k` is any commutative ring, the source's case being a field. -/
def hochschildComplexWith (M : C ⥤ Cᵒᵖ ⥤ ModuleCat.{w'} k) [IsBimodule k M] :
    ChainComplex (ModuleCat.{max u v w w'} k) ℕ :=
  ChainComplex.of (fun m => ModuleCat.of k (Hochschild.CoeffChains k M m))
    (fun m => ModuleCat.ofHom (Hochschild.coeffDifferential k M m))
    fun m => by
      rw [← ModuleCat.ofHom_comp, Hochschild.coeffDifferential_comp k M m]
      exact ModuleCat.hom_ext rfl

variable (C) in
/-- The **Hochschild complex** `HC_*(C)` of a small `k`-linear category `C`: the complex
`HC_*(M)` of `hochschildComplexWith` for the bimodule `M = C`, which is `linearYoneda k C`.

See more: morrison-walker-blob-complex p.27
See more: morrison-walker-blob-complex p.4
Convention: as for `hochschildComplexWith`, the complex with coefficients in a bimodule, of which this is the case `M = C`; it is the unnormalised complex, and `C` is a linear category without differential or grading (the case `n = 1` of the cited pages), so dg categories are not covered. -/
def hochschildComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  hochschildComplexWith k (linearYoneda k C)

end Linear

end CategoryTheory
