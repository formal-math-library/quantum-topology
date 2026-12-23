/-
Moving identities between stabilisers along blocks of handles.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Words
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BlockTwist

/-!
# Windows of handles

The stabiliser of the surface word of genus `k` acts on a block of `k` neighbouring handles of a
larger genus, the other handles fixed.  This carries identities found in genus two or three to
every place of every genus.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.window`: the homomorphism.
* `FiniteTypeFoundations.JohnsonKernel.window_alpha_beta`,
  `FiniteTypeFoundations.JohnsonKernel.window_gamma`,
  `FiniteTypeFoundations.JohnsonKernel.window_exchange`,
  `FiniteTypeFoundations.JohnsonKernel.window_blockTwist`: its values on the named elements.
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB autOfImages)
open MoritaCore (Aut blockWord handleWord blockImages blockTwist handle)

section Window

variable {k g p : ℕ} (h : p + k ≤ g)

/-- The handle at a place of the block. -/
abbrev placeHandle (i : Fin k) : Fin g := ⟨p + i, by omega⟩

/-- The generator at a place of the block. -/
def place : Fin k ⊕ Fin k → Fin g ⊕ Fin g := Sum.map (placeHandle h) (placeHandle h)

/-- Places are distinct. -/
theorem place_injective : Function.Injective (place h) := by
  have : Function.Injective (placeHandle h) := fun i j e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  exact this.sumMap this

/-- A generator is at a place of the block exactly if its handle is in the block. -/
theorem exists_place_iff (b : Fin g ⊕ Fin g) :
    (∃ a, place h a = b) ↔ p ≤ handle b ∧ handle b < p + k := by
  constructor
  · rintro ⟨a, rfl⟩
    rcases a with i | i <;> simp [place, handle]
  · rintro ⟨h₁, h₂⟩
    rcases b with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [handle, Sum.elim_inl, Sum.elim_inr] at h₁ h₂
    · exact ⟨.inl ⟨j - p, by omega⟩, by simp [place, placeHandle, Nat.add_sub_cancel' h₁]⟩
    · exact ⟨.inr ⟨j - p, by omega⟩, by simp [place, placeHandle, Nat.add_sub_cancel' h₁]⟩

/-- The images of the generators under an element acting on the block. -/
def windowImages (α : Aut k) : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) :=
  Function.extend (place h) (fun a => FreeGroup.map (place h) (α (FreeGroup.of a))) FreeGroup.of

/-- The image at a place. -/
theorem windowImages_place (α : Aut k) (a : Fin k ⊕ Fin k) :
    windowImages h α (place h a) = FreeGroup.map (place h) (α (FreeGroup.of a)) :=
  (place_injective h).extend_apply _ _ a

/-- The image outside the block. -/
theorem windowImages_of_ne (α : Aut k) {b : Fin g ⊕ Fin g} (hb : ∀ a, place h a ≠ b) :
    windowImages h α b = FreeGroup.of b :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha

/-- The endomorphism on the words of the block. -/
theorem lift_windowImages_map (α : Aut k) (x : FreeGroup (Fin k ⊕ Fin k)) :
    FreeGroup.lift (windowImages h α) (FreeGroup.map (place h) x) =
      FreeGroup.map (place h) (α x) :=
  DFunLike.congr_fun (f := (FreeGroup.lift (windowImages h α)).comp (FreeGroup.map (place h)))
    (g := (FreeGroup.map (place h)).comp α.toMonoidHom)
    (FreeGroup.ext_hom _ _ fun a => by simp [windowImages_place]) x

/-- Two endomorphisms of the block compose to the product. -/
theorem lift_windowImages_lift (α β : Aut k) (b : Fin g ⊕ Fin g) :
    FreeGroup.lift (windowImages h α) (windowImages h β b) = windowImages h (α * β) b := by
  by_cases hb : ∃ a, place h a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [windowImages_place, windowImages_place, lift_windowImages_map, MulAut.mul_apply]
  · rw [windowImages_of_ne h β (fun a e => hb ⟨a, e⟩), FreeGroup.lift_apply_of,
      windowImages_of_ne h α (fun a e => hb ⟨a, e⟩),
      windowImages_of_ne h (α * β) (fun a e => hb ⟨a, e⟩)]

/-- The unit on the block. -/
theorem windowImages_one (b : Fin g ⊕ Fin g) :
    windowImages h (1 : Aut k) b = FreeGroup.of b := by
  by_cases hb : ∃ a, place h a = b
  · obtain ⟨a, rfl⟩ := hb
    simp [windowImages_place]
  · exact windowImages_of_ne h 1 fun a e => hb ⟨a, e⟩

/-- The action on the block. -/
def windowAut : Aut k →* Aut g where
  toFun α := autOfImages (windowImages h α) (windowImages h α⁻¹)
    (fun a => by rw [lift_windowImages_lift, inv_mul_cancel, windowImages_one])
    (fun a => by rw [lift_windowImages_lift, mul_inv_cancel, windowImages_one])
  map_one' := MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (FreeGroup.lift (windowImages h (1 : Aut k))) (MonoidHom.id _)
      fun a => by simp [windowImages_one]) x
  map_mul' α β := MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (FreeGroup.lift (windowImages h (α * β)))
      ((FreeGroup.lift (windowImages h α)).comp (FreeGroup.lift (windowImages h β)))
      fun a => by simp [lift_windowImages_lift]) x

/-- The value on a generator. -/
theorem windowAut_of (α : Aut k) (b : Fin g ⊕ Fin g) :
    windowAut h α (FreeGroup.of b) = windowImages h α b := by
  simp [windowAut]

/-- The word of a part of the block. -/
theorem map_place_blockWord {q r : ℕ} (hr : q + r ≤ k) :
    FreeGroup.map (place h) (blockWord k q r) = blockWord g (p + q) r := by
  induction r with
  | zero => simp [blockWord]
  | succ r ih =>
    rw [MoritaCore.blockWord_add, map_mul, ih (by omega), MoritaCore.blockWord_add,
      MoritaCore.blockWord_one, MoritaCore.blockWord_one]
    simp [handleWord, show q + r < k by omega, show p + (q + r) < g by omega, map_commutatorElement,
      genA, genB, place, placeHandle, Nat.add_assoc]

/-- An element acting on the block fixes the surface word. -/
theorem windowAut_mem (α : wordStabilizer k) :
    windowAut h (α : Aut k) ∈ wordStabilizer g := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
  have hfix : ∀ q s, (q + s ≤ p ∨ p + k ≤ q) →
      windowAut h (α : Aut k) (blockWord g q s) = blockWord g q s := fun q s hd =>
    MoritaCore.map_blockWord_eq_self fun b h₁ h₂ => by
      rw [windowAut_of, windowImages_of_ne]
      intro a ha
      have := (exists_place_iff h b).1 ⟨a, ha⟩
      omega
  have hin : windowAut h (α : Aut k) (blockWord g p k) = blockWord g p k := by
    have e := map_place_blockWord h (q := 0) (r := k) (zero_add k).le
    rw [add_zero] at e
    rw [← e, MoritaCore.blockWord_self]
    exact (lift_windowImages_map h _ _).trans (congrArg _ α.2)
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, ← MoritaCore.blockWord_self,
    show blockWord g 0 g = blockWord g 0 (p + k + r) by rw [← hr], MoritaCore.blockWord_add,
    MoritaCore.blockWord_add, zero_add, zero_add, map_mul, map_mul,
    hfix 0 p (Or.inl (zero_add p).le), hin, hfix _ r (Or.inr le_rfl)]

/-- **The action of genus `k` on the handles `[p, p + k)`.** -/
def window : wordStabilizer k →* wordStabilizer g :=
  ((windowAut h).comp (wordStabilizer k).subtype).codRestrict _ fun α => windowAut_mem h α

/-- The value at a place of the block. -/
theorem window_gen_place (α : wordStabilizer k) (a : Fin k ⊕ Fin k) :
    (window h α : Aut g) (FreeGroup.of (place h a)) =
      FreeGroup.map (place h) ((α : Aut k) (FreeGroup.of a)) :=
  (windowAut_of h _ _).trans (windowImages_place h _ a)

/-- An element with the values of an element of the block is its image. -/
theorem window_eq {α : wordStabilizer k} {ψ : wordStabilizer g}
    (hin : ∀ a, (ψ : Aut g) (FreeGroup.of (place h a)) =
      FreeGroup.map (place h) ((α : Aut k) (FreeGroup.of a)))
    (hout : ∀ b, (∀ a, place h a ≠ b) → (ψ : Aut g) (FreeGroup.of b) = FreeGroup.of b) :
    window h α = ψ := by
  have key : ∀ b, (window h α : Aut g) (FreeGroup.of b) = (ψ : Aut g) (FreeGroup.of b) := by
    intro b
    by_cases hb : ∃ a, place h a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [window_gen_place, hin]
    · rw [hout b fun a e => hb ⟨a, e⟩]
      exact (windowAut_of h _ _).trans (windowImages_of_ne h _ fun a e => hb ⟨a, e⟩)
  exact ext_gen (fun j => key (.inl j)) fun j => key (.inr j)

/-- **The twists of a handle in a window.** -/
theorem window_alpha_beta (i : Fin k) :
    window h (alpha i) = alpha (placeHandle h i) ∧ window h (beta i) = beta (placeHandle h i) := by
  have hne : ∀ j, j ≠ i → placeHandle h j ≠ placeHandle h i := fun j hj e =>
    hj (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  constructor <;> refine window_eq h (fun a => ?_) fun b hb => ?_
  · rcases a with j | j <;> rcases eq_or_ne j i with rfl | hj <;> simp [place, alpha, *]
  · have hb' : b ≠ .inr (placeHandle h i) := fun e => hb (.inr i) (by simp [place, e])
    simp [alpha, hb']
  · rcases a with j | j <;> rcases eq_or_ne j i with rfl | hj <;> simp [place, beta, *]
  · have hb' : b ≠ .inl (placeHandle h i) := fun e => hb (.inl i) (by simp [place, e])
    simp [beta, hb']

/-- **The twist of a block in a window.** -/
theorem window_blockTwist {q r : ℕ} (hr : q + r ≤ k) :
    window h (blockTwist q r hr) = blockTwist (p + q) r (by omega) := by
  refine window_eq h (fun a => ?_) fun b hb => ?_
  · show MoritaCore.blockTwistAut g (p + q) r _ =
      FreeGroup.map (place h) (MoritaCore.blockTwistAut k q r _)
    rw [MoritaCore.blockTwistAut_of, MoritaCore.blockTwistAut_of, blockImages, blockImages]
    have hh : handle (place h a) = p + handle a := by rcases a with j | j <;> rfl
    by_cases hc : q ≤ handle a ∧ handle a < q + r
    · rw [if_pos hc, if_pos (by omega), map_mul, map_mul, map_inv, map_place_blockWord h hr,
        FreeGroup.map.of]
    · rw [if_neg hc, if_neg (by omega), FreeGroup.map.of]
  · show MoritaCore.blockTwistAut g (p + q) r _ = _
    rw [MoritaCore.blockTwistAut_of, blockImages, if_neg]
    intro hc
    obtain ⟨a, ha⟩ := (exists_place_iff h b).2 (by omega)
    exact hb a ha

end Window

section Pair

variable {m n : ℕ} {q : ℕ} (h' : q + (m + 1) ≤ n + 1) (i : Fin m)

/-- The neighbours at a place. -/
theorem placeHandle_pair :
    placeHandle h' i.castSucc = (⟨q + i, by omega⟩ : Fin n).castSucc ∧
      placeHandle h' i.succ = (⟨q + i, by omega⟩ : Fin n).succ :=
  ⟨Fin.ext rfl, Fin.ext (by simp [Nat.add_assoc])⟩

/-- **The twist along the join in a window.** -/
theorem window_gamma : window h' (gamma i) = gamma ⟨q + i, by omega⟩ := by
  obtain ⟨e1, e2⟩ := placeHandle_pair h' i
  have hinj : Function.Injective (placeHandle h') := fun i j e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  refine window_eq h' (fun a => ?_) fun b hb => ?_
  · rw [gamma_gen, gamma_gen]
    rcases a with j | j
    all_goals simp only [place, Sum.map_inl, Sum.map_inr, joinImages, Sum.elim_inl, Sum.elim_inr,
      if_true, ← e1, ← e2, hinj.eq_iff]
    all_goals split_ifs
    all_goals simp [joinWord, genA, genB, ← e1, ← e2]
  · rw [gamma_gen]
    rcases b with j | j
    · simp [joinImages, ← e2, genA,
        show j ≠ placeHandle h' i.succ from fun e => hb (.inl i.succ) (by simp [place, e])]
    · simp [joinImages, ← e1, ← e2, genB,
        show j ≠ placeHandle h' i.succ from fun e => hb (.inr i.succ) (by simp [place, e]),
        show j ≠ placeHandle h' i.castSucc from fun e => hb (.inr i.castSucc) (by simp [place, e])]

/-- **The exchange in a window.** -/
theorem window_exchange : window h' (exchange i) = exchange ⟨q + i, by omega⟩ := by
  obtain ⟨e1, e2⟩ := placeHandle_pair h' i
  have hinj : Function.Injective (placeHandle h') := fun i j e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  refine window_eq h' (fun a => ?_) fun b hb => ?_
  · rw [exchange_gen, exchange_gen]
    rcases a with j | j
    all_goals simp only [place, Sum.map_inl, Sum.map_inr, exchangeImages, Sum.elim_inl,
      Sum.elim_inr, if_true, ← e1, ← e2, hinj.eq_iff]
    all_goals split_ifs
    all_goals simp [genA, genB, map_commutatorElement]
  · rw [exchange_gen]
    rcases b with j | j
    · simp [exchangeImages, ← e1, ← e2, genA,
        show j ≠ placeHandle h' i.succ from fun e => hb (.inl i.succ) (by simp [place, e]),
        show j ≠ placeHandle h' i.castSucc from fun e => hb (.inl i.castSucc) (by simp [place, e])]
    · simp [exchangeImages, ← e1, ← e2, genB,
        show j ≠ placeHandle h' i.succ from fun e => hb (.inr i.succ) (by simp [place, e]),
        show j ≠ placeHandle h' i.castSucc from fun e => hb (.inr i.castSucc) (by simp [place, e])]

end Pair

/-- **The extension in front is the window of the last handles.** -/
theorem tail_eq_window {n : ℕ} (α : wordStabilizer n) :
    tail n α = window (p := 1) (by omega : 1 + n ≤ n + 1) α := by
  have e : ∀ i : Fin n, placeHandle (p := 1) (by omega : 1 + n ≤ n + 1) i = i.succ := fun i =>
    Fin.ext (by simp [Nat.add_comm])
  refine (window_eq _ (fun a => ?_) fun b hb => ?_).symm
  · rw [coe_tail, tailAut_of]
    rcases a with i | i <;> simp [tailImages, place, behind, genA, genB, funext e]
  · rw [coe_tail, tailAut_of]
    rcases b with j | j <;> induction j using Fin.cases with
    | zero => simp [tailImages, genA, genB]
    | succ i =>
      first
        | exact absurd (by simp [place, e] : place _ (Sum.inl i) = Sum.inl i.succ) (hb _)
        | exact absurd (by simp [place, e] : place _ (Sum.inr i) = Sum.inr i.succ) (hb _)

end FiniteTypeFoundations.JohnsonKernel

end
