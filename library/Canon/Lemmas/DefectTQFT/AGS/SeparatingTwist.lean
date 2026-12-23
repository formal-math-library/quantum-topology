import Canon.Lemmas.DefectTQFT.AGS.HandleTwists

/-!
# The twists about separating curves on the free group of the standard graph

The loop around the first `m` handles and the automorphism that conjugates these handles by it
and fixes the others.  The automorphism fixes the word around the cilium and keeps the framing
exponents of the generators.

## Main definitions

* `DefectTQFT.initialBoundary`: the loop around the first `m` handles.
* `DefectTQFT.twistSeparating`: the twist about it.

## Main results

* `DefectTQFT.twistSeparating_boundaryWord`: it fixes the word around the cilium.
* `DefectTQFT.framingExponent_twistSeparating`: it keeps the exponents of the generators.
-/

open FreeGroup

namespace DefectTQFT

/-- A renaming of the letters keeps reduced words reduced. -/
theorem isReduced_map {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {L : List (α × Bool)} (h : IsReduced L) : IsReduced (L.map (Prod.map f id)) :=
  List.isChain_map_of_isChain _ (fun _ _ hab e => hab (hf e)) h

/-- The reduced word of a renamed element. -/
theorem toWord_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (Prod.map f id) := by
  conv_lhs => rw [← mk_toWord (x := w), FreeGroup.map.mk, toWord_mk]
  exact (isReduced_map hf isReduced_toWord).reduce_eq

/-- The turns are those of the positions pulled back. -/
theorem turnSum_map {α β : Type*} (f : α → β) (pos : β × Bool → ℤ) :
    ∀ L : List (α × Bool),
      turnSum pos (L.map (Prod.map f id)) = turnSum (pos ∘ Prod.map f id) L
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
    have ih := turnSum_map f pos (b :: L)
    simp only [List.map_cons, turnSum] at ih ⊢
    rw [ih]
    simp [turn, letterInv]

variable {m g : ℕ}

/-- The inclusion of the first `m` handles. -/
def handleInclusion (h : m ≤ g) : FreeGroup (Fin (2 * m)) →* FreeGroup (Fin (2 * g)) :=
  FreeGroup.map (Fin.castLE (by omega))

/-- The inclusion keeps the framing exponents. -/
theorem framingExponent_handleInclusion (h : m ≤ g) (w : FreeGroup (Fin (2 * m))) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g) (handleInclusion h w) =
      AGS.framingExponent (GluingPattern.puncturedTorus.rep m) w := by
  have hf : Function.Injective (Fin.castLE (show 2 * m ≤ 2 * g by omega)) :=
    Fin.castLE_injective _
  have hpos : handlePosition g ∘ Prod.map (Fin.castLE (show 2 * m ≤ 2 * g by omega)) id =
      handlePosition m := funext fun x => by simp [handlePosition]
  have hrot : ∀ u : FreeGroup (Fin (2 * m)),
      rotation (handlePosition g) (handleInclusion h u) = rotation (handlePosition m) u :=
    fun u => by rw [rotation, rotation, handleInclusion, toWord_map_of_injective hf,
      turnSum_map, hpos]
  have hexp : exponentSum (handleInclusion h w) = exponentSum w := by
    rw [exponentSum, exponentSum, handleInclusion]
    congr 1
    exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift fun _ : Fin (2 * g) => Multiplicative.ofAdd (1 : ℤ)).comp
        (FreeGroup.map (Fin.castLE (by omega))))
      (FreeGroup.lift fun _ : Fin (2 * m) => Multiplicative.ofAdd (1 : ℤ))
      fun x => by simp) w
  simp only [framingExponent_standard, turnFraming, ← _root_.map_mul, hrot, hexp]

/-- The loop around the first `m` handles. -/
def initialBoundary (h : m ≤ g) : FreeGroup (Fin (2 * g)) :=
  handleInclusion h (AGS.boundaryWord m)

/-- The loops of an included handle. -/
theorem handleInclusion_handle (h : m ≤ g) (i : Fin m) :
    handleInclusion h (handleA i) = handleA (Fin.castLE h i) ∧
      handleInclusion h (handleB i) = handleB (Fin.castLE h i) := by
  constructor <;> exact FreeGroup.map.of

/-- The loop around no handle. -/
theorem initialBoundary_zero (h : 0 ≤ g) : initialBoundary h = 1 := by
  rw [initialBoundary, boundaryWord_eq_prod]
  simp

/-- One more handle. -/
theorem initialBoundary_succ (h : m + 1 ≤ g) :
    initialBoundary h = initialBoundary (Nat.le_of_succ_le h) *
      (handleA ⟨m, h⟩ * (handleB ⟨m, h⟩)⁻¹ * (handleA ⟨m, h⟩)⁻¹ * handleB ⟨m, h⟩) := by
  simp only [initialBoundary, boundaryWord_eq_prod, map_list_prod, List.map_ofFn,
    List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    Function.comp_def, _root_.map_mul, _root_.map_inv, handleInclusion_handle]
  rfl

/-- The loop around all handles. -/
theorem initialBoundary_self : initialBoundary (le_refl g) = AGS.boundaryWord g := by
  rw [initialBoundary, handleInclusion, show (Fin.castLE (le_refl (2 * g))) = id from rfl]
  exact FreeGroup.map.id _

/-- The images under the twist about the loop around the first `m` handles. -/
def twistSeparatingImage (h : m ≤ g) (e : ℤ) (j : Fin g) :
    FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g)) :=
  if (j : ℕ) < m then
    (MulAut.conj (initialBoundary h ^ e) (handleA j),
      MulAut.conj (initialBoundary h ^ e) (handleB j))
  else (handleA j, handleB j)

/-- On the first handles the twist is a conjugation. -/
theorem handleHom_twistSeparating_inclusion (h : m ≤ g) (e : ℤ) (w : FreeGroup (Fin (2 * m))) :
    handleHom (twistSeparatingImage h e) (handleInclusion h w) =
      MulAut.conj (initialBoundary h ^ e) (handleInclusion h w) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    ((handleHom (twistSeparatingImage h e)).comp (handleInclusion h))
    ((MulAut.conj (initialBoundary h ^ e)).toMonoidHom.comp (handleInclusion h)) fun x => ?_) w
  rcases exists_indexA_or_indexB x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show handleHom _ (handleInclusion h (handleA i)) = MulAut.conj _ _
    rw [(handleInclusion_handle h i).1, (handleHom_apply _ _).1, twistSeparatingImage,
      if_pos (by simp)]
  · show handleHom _ (handleInclusion h (handleB i)) = MulAut.conj _ _
    rw [(handleInclusion_handle h i).2, (handleHom_apply _ _).2, twistSeparatingImage,
      if_pos (by simp)]

/-- The loop around the first handles is fixed. -/
theorem handleHom_twistSeparating_initialBoundary (h : m ≤ g) (e : ℤ) :
    handleHom (twistSeparatingImage h e) (initialBoundary h) = initialBoundary h := by
  refine (handleHom_twistSeparating_inclusion h e (AGS.boundaryWord m)).trans ?_
  rw [MulAut.conj_apply]
  show initialBoundary h ^ e * initialBoundary h * _ = _
  rw [(Commute.zpow_self (initialBoundary h) e).eq, mul_inv_cancel_right]

/-- The twists of the two signs are inverse. -/
theorem handleHom_twistSeparating_inverse (h : m ≤ g) (e : ℤ) (j : Fin g) :
    handleHom (twistSeparatingImage h (-e)) (twistSeparatingImage h e j).1 = handleA j ∧
      handleHom (twistSeparatingImage h (-e)) (twistSeparatingImage h e j).2 = handleB j := by
  have hR := handleHom_twistSeparating_initialBoundary h (-e)
  have hj := handleHom_apply (twistSeparatingImage h (-e)) j
  by_cases h₁ : (j : ℕ) < m
  · have e₁ : twistSeparatingImage h (-e) j = (MulAut.conj (initialBoundary h ^ (-e)) (handleA j),
        MulAut.conj (initialBoundary h ^ (-e)) (handleB j)) := if_pos h₁
    rw [e₁] at hj
    rw [show twistSeparatingImage h e j = (MulAut.conj (initialBoundary h ^ e) (handleA j),
        MulAut.conj (initialBoundary h ^ e) (handleB j)) from if_pos h₁]
    simp only [MulAut.conj_apply] at hj ⊢
    simp only [_root_.map_mul, map_zpow, _root_.map_inv, hR, hj]
    constructor <;> group
  · rw [show twistSeparatingImage h (-e) j = (handleA j, handleB j) from if_neg h₁] at hj
    rw [show twistSeparatingImage h e j = (handleA j, handleB j) from if_neg h₁]
    exact hj

/-- The twist about the loop around the first `m` handles. -/
def twistSeparating (h : m ≤ g) : MulAut (FreeGroup (Fin (2 * g))) :=
  handleAut (twistSeparatingImage h 1) (twistSeparatingImage h (-1))
    (handleHom (twistSeparatingImage h 1)) (handleHom (twistSeparatingImage h (-1)))
    (handleHom_apply _) (handleHom_apply _) (handleHom_twistSeparating_inverse h 1)
    (fun j => by simpa using handleHom_twistSeparating_inverse h (-1) j)

/-- The values of the twist. -/
theorem twistSeparating_apply (h : m ≤ g) (j : Fin g) :
    twistSeparating h (handleA j) = (if (j : ℕ) < m then
        initialBoundary h * handleA j * (initialBoundary h)⁻¹ else handleA j) ∧
      twistSeparating h (handleB j) = (if (j : ℕ) < m then
        initialBoundary h * handleB j * (initialBoundary h)⁻¹ else handleB j) := by
  have H := handleHom_apply (twistSeparatingImage h 1) j
  constructor
  · exact H.1.trans (by by_cases hj : (j : ℕ) < m <;> simp [twistSeparatingImage, hj])
  · exact H.2.trans (by by_cases hj : (j : ℕ) < m <;> simp [twistSeparatingImage, hj])

/-- The loops around initial handles beyond the twisted ones are fixed. -/
theorem twistSeparating_initialBoundary (h : m ≤ g) :
    ∀ {i : ℕ} (hi : i ≤ g), m ≤ i →
      twistSeparating h (initialBoundary hi) = initialBoundary hi := by
  intro i hi hmi
  induction i, hmi using Nat.le_induction with
  | base => exact handleHom_twistSeparating_initialBoundary h 1
  | succ i hmi ih =>
    obtain ⟨h₁, h₂⟩ := twistSeparating_apply h (⟨i, hi⟩ : Fin g)
    rw [initialBoundary_succ, _root_.map_mul, ih, _root_.map_mul, _root_.map_mul, _root_.map_mul,
      _root_.map_inv, _root_.map_inv, h₁, h₂]
    simp [show ¬ i < m by omega]

/-- **The twist fixes the word around the cilium.** -/
theorem twistSeparating_boundaryWord (h : m ≤ g) :
    twistSeparating h (AGS.boundaryWord g) = AGS.boundaryWord g := by
  rw [← initialBoundary_self]
  exact twistSeparating_initialBoundary h le_rfl h

/-- Conjugation by the loop around the first handles keeps the exponents of their loops. -/
theorem framingExponent_conj_initialBoundary (h : m ≤ g) (hm : 1 ≤ m)
    (x : FreeGroup (Fin (2 * m))) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g)
        (initialBoundary h * handleInclusion h x * (initialBoundary h)⁻¹) =
      AGS.framingExponent (GluingPattern.puncturedTorus.rep m) x := by
  rw [initialBoundary, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul,
    framingExponent_handleInclusion, ← framingExponent_conj_boundaryWord hm]
  congr 1
  group

/-- **The twist keeps the exponents of the generators.** -/
theorem framingExponent_twistSeparating (h : m ≤ g) (x : Fin (2 * g)) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g) (twistSeparating h (.of x)) = 0 := by
  rcases exists_indexA_or_indexB x with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [(twistSeparating_apply h j).1]
    split_ifs with hj
    · rw [show handleA j = handleInclusion h (handleA ⟨j, hj⟩) from
        ((handleInclusion_handle h ⟨j, hj⟩).1).symm,
        framingExponent_conj_initialBoundary h (by omega), framingExponent_of]
    · exact framingExponent_of _
  · rw [(twistSeparating_apply h j).2]
    split_ifs with hj
    · rw [show handleB j = handleInclusion h (handleB ⟨j, hj⟩) from
        ((handleInclusion_handle h ⟨j, hj⟩).2).symm,
        framingExponent_conj_initialBoundary h (by omega), framingExponent_of]
    · exact framingExponent_of _

end DefectTQFT
