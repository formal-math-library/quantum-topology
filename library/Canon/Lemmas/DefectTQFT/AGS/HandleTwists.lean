import Canon.Lemmas.DefectTQFT.AGS.StandardFraming
import Canon.Lemmas.List.ProdAdjacent

/-!
# Three kinds of Dehn twists on the free group of the standard graph

The twists about the two loops `a`, `b` of a handle and about the product `b a'` of the second
loop of a handle and the first of the next, as automorphisms of the free group that fix the word
around the cilium, and the framing exponents of the images of the generators.

## Main definitions

* `DefectTQFT.handleA`, `DefectTQFT.handleB`, `DefectTQFT.handleChain`: the three loops.
* `DefectTQFT.twistA`, `DefectTQFT.twistB`, `DefectTQFT.twistChain`: the automorphisms.

## Main results

* `DefectTQFT.twistA_boundaryWord`, `DefectTQFT.twistB_boundaryWord`,
  `DefectTQFT.twistChain_boundaryWord`: they fix the word around the cilium.
-/

open FreeGroup

namespace DefectTQFT

variable {g : ℕ}

/-- The index of the first loop of a handle. -/
abbrev indexA (i : Fin g) : Fin (2 * g) := ⟨2 * i, by omega⟩

/-- The index of the second loop of a handle. -/
abbrev indexB (i : Fin g) : Fin (2 * g) := ⟨2 * i + 1, by omega⟩

/-- Every loop is the first or the second of a handle. -/
theorem exists_indexA_or_indexB (m : Fin (2 * g)) :
    (∃ i, indexA i = m) ∨ ∃ i, indexB i = m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact .inl ⟨⟨(m : ℕ) / 2, by omega⟩, Fin.ext (by simp only; omega)⟩
  · exact .inr ⟨⟨(m : ℕ) / 2, by omega⟩, Fin.ext (by simp only; omega)⟩

/-- The first loop of a handle. -/
abbrev handleA (i : Fin g) : FreeGroup (Fin (2 * g)) := FreeGroup.of (indexA i)

/-- The second loop of a handle. -/
abbrev handleB (i : Fin g) : FreeGroup (Fin (2 * g)) := FreeGroup.of (indexB i)

/-- The loop that joins two handles. -/
abbrev handleChain (i j : Fin g) : FreeGroup (Fin (2 * g)) := handleB i * handleA j

/-- An automorphism with given images of the two loops of every handle. -/
def handleAut (f f' : Fin g → FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g)))
    (F F' : FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g)))
    (hF : ∀ i, F (handleA i) = (f i).1 ∧ F (handleB i) = (f i).2)
    (hF' : ∀ i, F' (handleA i) = (f' i).1 ∧ F' (handleB i) = (f' i).2)
    (h : ∀ i, F' (f i).1 = handleA i ∧ F' (f i).2 = handleB i)
    (h' : ∀ i, F (f' i).1 = handleA i ∧ F (f' i).2 = handleB i) :
    MulAut (FreeGroup (Fin (2 * g))) :=
  F.toMulEquiv F'
    (FreeGroup.ext_hom _ _ fun m => by
      rcases exists_indexA_or_indexB m with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp [(hF i).1, (h i).1]
      · simp [(hF i).2, (h i).2])
    (FreeGroup.ext_hom _ _ fun m => by
      rcases exists_indexA_or_indexB m with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp [(hF' i).1, (h' i).1]
      · simp [(hF' i).2, (h' i).2])

/-- The homomorphism with given images of the two loops of every handle. -/
def handleHom (f : Fin g → FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g))) :
    FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g)) :=
  FreeGroup.lift fun m => if (m : ℕ) % 2 = 0 then (f ⟨(m : ℕ) / 2, by omega⟩).1
    else (f ⟨(m : ℕ) / 2, by omega⟩).2

/-- It takes these images. -/
theorem handleHom_apply (f : Fin g → FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g)))
    (i : Fin g) :
    handleHom f (handleA i) = (f i).1 ∧ handleHom f (handleB i) = (f i).2 := by
  constructor
  · rw [handleHom, lift_apply_of]
    simp
  · rw [handleHom, lift_apply_of]
    simp [Nat.add_mod, show (2 * (i : ℕ) + 1) / 2 = i by omega]

/-- The images under the twist about the first loop of the handle `i`. -/
def twistAImage (i : Fin g) (e : ℤ) (j : Fin g) :
    FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g)) :=
  (handleA j, if j = i then handleA j ^ e * handleB j else handleB j)

/-- The twist about the first loop of the handle `i`. -/
def twistA (i : Fin g) : MulAut (FreeGroup (Fin (2 * g))) :=
  handleAut (twistAImage i 1) (twistAImage i (-1)) (handleHom (twistAImage i 1))
    (handleHom (twistAImage i (-1))) (handleHom_apply _) (handleHom_apply _)
    (fun j => by
      have h := handleHom_apply (twistAImage i (-1)) j
      by_cases hj : j = i <;> simp_all [twistAImage])
    (fun j => by
      have h := handleHom_apply (twistAImage i 1) j
      by_cases hj : j = i <;> simp_all [twistAImage])

/-- The values of the twist. -/
theorem twistA_apply (i j : Fin g) :
    twistA i (handleA j) = handleA j ∧
      twistA i (handleB j) = if j = i then handleA j * handleB j else handleB j := by
  have h := handleHom_apply (twistAImage i 1) j
  simpa [twistAImage, twistA, handleAut] using h

/-- The images under the twist about the second loop of the handle `i`. -/
def twistBImage (i : Fin g) (e : ℤ) (j : Fin g) :
    FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g)) :=
  (if j = i then handleA j * handleB j ^ e else handleA j, handleB j)

/-- The twist about the second loop of the handle `i`. -/
def twistB (i : Fin g) : MulAut (FreeGroup (Fin (2 * g))) :=
  handleAut (twistBImage i (-1)) (twistBImage i 1) (handleHom (twistBImage i (-1)))
    (handleHom (twistBImage i 1)) (handleHom_apply _) (handleHom_apply _)
    (fun j => by
      have h := handleHom_apply (twistBImage i 1) j
      by_cases hj : j = i <;> simp_all [twistBImage])
    (fun j => by
      have h := handleHom_apply (twistBImage i (-1)) j
      by_cases hj : j = i <;> simp_all [twistBImage])

/-- The values of the twist. -/
theorem twistB_apply (i j : Fin g) :
    twistB i (handleA j) = (if j = i then handleA j * (handleB j)⁻¹ else handleA j) ∧
      twistB i (handleB j) = handleB j := by
  have h := handleHom_apply (twistBImage i (-1)) j
  simpa [twistBImage, twistB, handleAut] using h

/-- The images under the twist about the loop that joins the handles `i` and `i'`. -/
def twistChainImage (i i' : Fin g) (e : ℤ) (j : Fin g) :
    FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g)) :=
  if j = i then (handleA j * handleChain i i' ^ (-e),
      handleChain i i' ^ e * handleB j * handleChain i i' ^ (-e))
  else if j = i' then (handleChain i i' ^ e * handleA j * handleChain i i' ^ (-e),
      handleChain i i' ^ e * handleB j)
  else (handleA j, handleB j)

/-- The loop is fixed by its twist. -/
theorem handleHom_twistChain_chain {i i' : Fin g} (h : i ≠ i') (e : ℤ) :
    handleHom (twistChainImage i i' e) (handleChain i i') = handleChain i i' := by
  have h₁ := handleHom_apply (twistChainImage i i' e) i
  have h₂ := handleHom_apply (twistChainImage i i' e) i'
  rw [_root_.map_mul, h₁.2, h₂.1]
  simp only [twistChainImage, if_pos, if_neg h.symm]
  have : handleChain i i' ^ e * handleChain i i' * handleChain i i' ^ (-e) = handleChain i i' := by
    rw [← zpow_add_one, ← zpow_add]
    simp
  simpa [mul_assoc] using this

/-- The twists of the two signs are inverse. -/
theorem handleHom_twistChain_inverse {i i' : Fin g} (h : i ≠ i') (e : ℤ) (j : Fin g) :
    handleHom (twistChainImage i i' (-e)) (twistChainImage i i' e j).1 = handleA j ∧
      handleHom (twistChainImage i i' (-e)) (twistChainImage i i' e j).2 = handleB j := by
  have hχ := handleHom_twistChain_chain h (-e)
  have hj := handleHom_apply (twistChainImage i i' (-e)) j
  by_cases h₁ : j = i
  · subst h₁
    simp only [twistChainImage, if_pos, _root_.map_mul, map_zpow, hχ] at hj ⊢
    simp only [hj, neg_neg]
    constructor <;> group
  by_cases h₂ : j = i'
  · subst h₂
    simp only [twistChainImage, if_neg h₁, if_pos, _root_.map_mul, map_zpow, hχ] at hj ⊢
    simp only [hj, neg_neg]
    constructor <;> group
  simp only [twistChainImage, if_neg h₁, if_neg h₂] at hj ⊢
  exact hj

/-- The twist about the loop that joins the handles `i` and `i'`. -/
def twistChain {i i' : Fin g} (h : i ≠ i') : MulAut (FreeGroup (Fin (2 * g))) :=
  handleAut (twistChainImage i i' 1) (twistChainImage i i' (-1))
    (handleHom (twistChainImage i i' 1)) (handleHom (twistChainImage i i' (-1)))
    (handleHom_apply _) (handleHom_apply _) (handleHom_twistChain_inverse h 1)
    (fun j => by simpa using handleHom_twistChain_inverse h (-1) j)

/-- The values of the twist. -/
theorem twistChain_apply {i i' : Fin g} (h : i ≠ i') :
    twistChain h (handleA i) = handleA i * (handleChain i i')⁻¹ ∧
      twistChain h (handleB i) = handleChain i i' * handleB i * (handleChain i i')⁻¹ ∧
      twistChain h (handleA i') = handleChain i i' * handleA i' * (handleChain i i')⁻¹ ∧
      twistChain h (handleB i') = handleChain i i' * handleB i' ∧
      ∀ j, j ≠ i → j ≠ i' → twistChain h (handleA j) = handleA j ∧
        twistChain h (handleB j) = handleB j := by
  have H := handleHom_apply (twistChainImage i i' 1)
  refine ⟨?_, ?_, ?_, ?_, fun j h₁ h₂ => ?_⟩
  · exact (H i).1.trans (by simp [twistChainImage])
  · exact (H i).2.trans (by simp [twistChainImage])
  · exact (H i').1.trans (by simp [twistChainImage, h.symm])
  · exact (H i').2.trans (by simp [twistChainImage, h.symm])
  · have := H j
    simp only [twistChainImage, if_neg h₁, if_neg h₂] at this
    exact this

/-- The word around the cilium is the product of the handles. -/
theorem boundaryWord_eq_prod (g : ℕ) :
    AGS.boundaryWord g = (List.ofFn fun i : Fin g =>
      handleA i * (handleB i)⁻¹ * (handleA i)⁻¹ * handleB i).prod := by
  rw [AGS.boundaryWord, ← List.ofFn_eq_map]

/-- The twist about a first loop fixes the word around the cilium. -/
theorem twistA_boundaryWord (i : Fin g) : twistA i (AGS.boundaryWord g) = AGS.boundaryWord g := by
  rw [boundaryWord_eq_prod, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun j => ?_))
  simp only [Function.comp_apply, _root_.map_mul, _root_.map_inv, twistA_apply]
  split_ifs <;> group

/-- The twist about a second loop fixes the word around the cilium. -/
theorem twistB_boundaryWord (i : Fin g) : twistB i (AGS.boundaryWord g) = AGS.boundaryWord g := by
  rw [boundaryWord_eq_prod, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun j => ?_))
  simp only [Function.comp_apply, _root_.map_mul, _root_.map_inv, twistB_apply]
  split_ifs <;> group

/-- The twist about the loop joining neighbouring handles fixes the word around the cilium. -/
theorem twistChain_boundaryWord {n : ℕ} (k : Fin n) (h : k.castSucc ≠ k.succ) :
    twistChain h (AGS.boundaryWord (n + 1)) = AGS.boundaryWord (n + 1) := by
  rw [boundaryWord_eq_prod, map_list_prod, List.map_ofFn]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := twistChain_apply h
  refine List.prod_ofFn_eq_of_adjacent _ _ k (fun j hj hj' => ?_) ?_
  · simp only [Function.comp_apply, _root_.map_mul, _root_.map_inv, h₅ j hj hj']
  · simp only [Function.comp_apply, _root_.map_mul, _root_.map_inv, h₁, h₂, h₃, h₄]
    simp only [handleChain]
    group

/-- A framing exponent from the reduced words of an element and of its square. -/
theorem framingExponent_eq_of_words {w : FreeGroup (Fin (2 * g))}
    {L L' : List (Fin (2 * g) × Bool)} (h : w = FreeGroup.mk L) (h' : w * w = FreeGroup.mk L')
    (hr : IsReduced L) (hr' : IsReduced L') :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w =
      (3 * turnSum (handlePosition g) L - turnSum (handlePosition g) L' - exponentSum w) / 2 := by
  rw [framingExponent_standard, turnFraming, rotation, rotation, h', h, toWord_mk, toWord_mk,
    hr.reduce_eq, hr'.reduce_eq]

/-- The positions of the four ends of a handle. -/
theorem handlePosition_values (i : Fin g) :
    handlePosition g (indexA i, true) = 4 * (i : ℤ) + 1 ∧
      handlePosition g (indexB i, true) = 4 * (i : ℤ) + 2 ∧
      handlePosition g (indexA i, false) = 4 * (i : ℤ) + 3 ∧
      handlePosition g (indexB i, false) = 4 * (i : ℤ) + 4 := by
  simp [handlePosition]
  omega

/-- The framing exponents of the images in one handle. -/
theorem framingExponent_twist_images (i : Fin g) :
    let N := AGS.framingExponent (GluingPattern.puncturedTorus.rep g)
    N (handleA i * handleB i) = -1 ∧ N (handleA i * (handleB i)⁻¹) = 1 := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := handlePosition_values i
  have hne : indexA i ≠ indexB i := fun e => by simp [indexA, indexB] at e
  constructor
  · rw [framingExponent_eq_of_words (w := handleA i * handleB i)
      (L := [(indexA i, true), (indexB i, true)])
      (L' := [(indexA i, true), (indexB i, true), (indexA i, true), (indexB i, true)]) rfl rfl
      (by simp [hne]) (by simp [hne, hne.symm])]
    simp [turnSum, turn, letterInv, exponentSum, p₁, p₂, p₃, p₄]
    rfl
  · rw [framingExponent_eq_of_words (w := handleA i * (handleB i)⁻¹)
      (L := [(indexA i, true), (indexB i, false)])
      (L' := [(indexA i, true), (indexB i, false), (indexA i, true), (indexB i, false)]) rfl rfl
      (by simp [hne]) (by simp [hne, hne.symm])]
    simp [turnSum, turn, letterInv, exponentSum, p₁, p₂, p₃, p₄]

/-- The framing exponents of the images under the twist joining neighbouring handles. -/
theorem framingExponent_twistChain_images {i i' : Fin g} (h : (i' : ℕ) = i + 1) :
    let N := AGS.framingExponent (GluingPattern.puncturedTorus.rep g)
    let χ := handleChain i i'
    N (handleA i * χ⁻¹) = 1 ∧ N (χ * handleB i * χ⁻¹) = 0 ∧ N (χ * handleA i' * χ⁻¹) = 0 ∧
      N (χ * handleB i') = -1 := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := handlePosition_values i
  obtain ⟨q₁, q₂, q₃, q₄⟩ := handlePosition_values i'
  rw [show ((i' : ℕ) : ℤ) = i + 1 by omega] at q₁ q₂ q₃ q₄
  have n₁ : indexA i ≠ indexB i := fun e => by simp [indexA, indexB] at e
  have n₂ : indexA i' ≠ indexB i' := fun e => by simp [indexA, indexB] at e
  have n₃ : indexB i ≠ indexA i' := fun e => by simp [indexA, indexB] at e; omega
  have n₄ : indexA i ≠ indexA i' := fun e => by simp [indexA] at e; omega
  have n₅ : indexB i ≠ indexB i' := fun e => by simp [indexB] at e; omega
  set A := indexA i
  set B := indexB i
  set A' := indexA i'
  set B' := indexB i'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [framingExponent_eq_of_words (w := handleA i * (handleChain i i')⁻¹)
      (L := [(A, true), (A', false), (B, false)])
      (L' := [(A, true), (A', false), (B, false), (A, true), (A', false), (B, false)]) rfl rfl
      (by simp [*, Ne.symm]) (by simp [*, Ne.symm])]
    simp [turnSum, turn, letterInv, exponentSum, *]
    ring_nf
    rfl
  · rw [framingExponent_eq_of_words (w := handleChain i i' * handleB i * (handleChain i i')⁻¹)
      (L := [(B, true), (A', true), (B, true), (A', false), (B, false)])
      (L' := [(B, true), (A', true), (B, true), (B, true), (A', false), (B, false)]) rfl
      (by show handleB i * handleA i' * handleB i * (handleB i * handleA i')⁻¹ *
            (handleB i * handleA i' * handleB i * (handleB i * handleA i')⁻¹) =
            handleB i * handleA i' * handleB i * handleB i * (handleA i')⁻¹ * (handleB i)⁻¹
          group)
      (by simp [*, Ne.symm]) (by simp [*, Ne.symm])]
    simp [turnSum, turn, letterInv, exponentSum, *]
    ring_nf
    rfl
  · rw [framingExponent_eq_of_words (w := handleChain i i' * handleA i' * (handleChain i i')⁻¹)
      (L := [(B, true), (A', true), (B, false)])
      (L' := [(B, true), (A', true), (A', true), (B, false)])
      (by show handleB i * handleA i' * handleA i' * (handleB i * handleA i')⁻¹ =
            handleB i * handleA i' * (handleB i)⁻¹
          group)
      (by show handleB i * handleA i' * handleA i' * (handleB i * handleA i')⁻¹ *
            (handleB i * handleA i' * handleA i' * (handleB i * handleA i')⁻¹) =
            handleB i * handleA i' * handleA i' * (handleB i)⁻¹
          group)
      (by simp [*, Ne.symm]) (by simp [*, Ne.symm])]
    simp [turnSum, turn, letterInv, exponentSum, *]
    ring_nf
    rfl
  · rw [framingExponent_eq_of_words (w := handleChain i i' * handleB i')
      (L := [(B, true), (A', true), (B', true)])
      (L' := [(B, true), (A', true), (B', true), (B, true), (A', true), (B', true)]) rfl rfl
      (by simp [*, Ne.symm]) (by simp [*, Ne.symm])]
    simp [turnSum, turn, letterInv, exponentSum, *]
    ring_nf
    rfl

end DefectTQFT
