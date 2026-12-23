/-
Frames of preimages and images of framed members under `z`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CapChart

/-!
# Frames of chains obtained by inserting or dropping a pair

The preimage under `z` of a framed submodule of the image of `z` is framed, as is the image of a
submodule framed by stacks which contains the kernel of `z`.  So over any ring the chain got from
one in a stack chart by dropping a pair is framed by some tuple, not necessarily of stacks, and the
chain got by inserting a pair is so once the inserted member is framed.

## Main results

* `Submodule.isFramed_of_restrict`: framing as bijectivity of restriction to the frame.
* `CautisKamnitzer.exists_isFramed_comap_shift`, `CautisKamnitzer.exists_isFramed_map_shift`
* `CautisKamnitzer.Chain.CapRel.exists_frame_left`, `CautisKamnitzer.Chain.CapRel.exists_frame_right`
-/

noncomputable section

namespace Submodule

open Matrix

variable {A ι κ : Type*} [CommRing A] [Fintype κ] [DecidableEq κ]

/-- A submodule is framed by `f` when restriction to `f` is bijective on it. -/
theorem isFramed_of_restrict {S : Submodule A (ι → A)} {f : κ → ι}
    (hinj : ∀ v ∈ S, v ∘ f = 0 → v = 0) (hsurj : ∀ a : κ → A, ∃ v ∈ S, v ∘ f = a) :
    S.IsFramed f := by
  choose v hv hvf using fun b : κ => hsurj (Pi.single b 1)
  let M : Matrix ι κ A := Matrix.of fun c b => v b c
  have hM (a : κ → A) : M *ᵥ a = ∑ b, a b • v b := by
    funext c
    simp [M, mulVec, dotProduct, mul_comm]
  have h1 : M.submatrix f id = 1 := by
    ext r b
    have := congrFun (hvf b) r
    simp only [Function.comp_apply] at this
    simp [M, this, Pi.single_apply, one_apply]
  have hmem (a : κ → A) : M *ᵥ a ∈ S := hM a ▸ sum_mem fun b _ => smul_mem _ _ (hv b)
  refine ⟨M, h1, le_antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨x ∘ f, ?_⟩
    refine sub_eq_zero.1 (hinj _ (sub_mem (hmem _) hx) ?_)
    funext r
    have h2 : (M *ᵥ (x ∘ f)) (f r) = x (f r) :=
      (congrFun (show (M *ᵥ (x ∘ f)) ∘ f = M.submatrix f id *ᵥ (x ∘ f) from rfl) r).trans
        (by rw [h1, one_mulVec]; rfl)
    simp [h2]
  · rintro _ ⟨a, rfl⟩
    exact hmem a

/-- Over the zero ring everything is framed. -/
theorem isFramed_of_subsingleton [Subsingleton A] (S : Submodule A (ι → A)) (f : κ → ι) :
    S.IsFramed f :=
  isFramed_of_restrict (fun _ _ _ => Subsingleton.elim _ _)
    fun _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩

end Submodule

namespace CautisKamnitzer

open Submodule

variable {A : Type} [CommRing A] {N n j k : ℕ}

/-- The heights of the stacks add up to the number of letters. -/
theorem height_zero_add_height_one (w : ℕ → Fin 2) (k : ℕ) :
    height w k 0 + height w k 1 = k := by
  induction k with
  | zero => simp [height]
  | succ k ih =>
    rw [height_succ, height_succ]
    split_ifs <;> omega

/-- There is a word with any given heights. -/
theorem exists_height_eq_pair (a : Fin 2 → ℕ) :
    ∃ w : ℕ → Fin 2, height w (a 0 + a 1) = a := by
  let w : ℕ → Fin 2 := fun l => if l < a 0 then 0 else 1
  have h (m : ℕ) : height w m 0 = min m (a 0) := by
    induction m with
    | zero => simp [height]
    | succ m ih =>
      rw [height_succ, ih]
      simp only [w]
      split_ifs <;> omega
  refine ⟨w, funext fun c => ?_⟩
  have h0 := h (a 0 + a 1)
  have h1 := height_zero_add_height_one w (a 0 + a 1)
  fin_cases c <;> simp <;> omega

/-- The coordinates of a stack are distinct. -/
theorem stack_injective (w : ℕ → Fin 2) (hk : k ≤ N) :
    Function.Injective (stack (N := N) w hk) := by
  refine Function.Injective.of_lt_imp_ne fun l l' hll' h => ?_
  have h1 : w l = w l' := congrArg Prod.fst h
  have h2 : height w l (w l) = height w l' (w l') := congrArg (fun p => (p.2 : ℕ)) h
  have h3 := height_mono w (show (l : ℕ) + 1 ≤ l' from hll') (w l)
  rw [height_succ, if_pos rfl] at h3
  rw [← h1] at h2
  omega

/-- **The preimage under `z` of a framed submodule of the image of `z` is framed.** -/
theorem exists_isFramed_comap_shift (hN : 0 < N) {S : Submodule A (Fin 2 × Fin N → A)}
    {f : Fin k → Fin 2 × Fin N} (hf : ∀ l, ((f l).2 : ℕ) + 1 < N) (hS : S.IsFramed f)
    (hle : S ≤ LinearMap.range (shift A N)) :
    ∃ g : Fin (k + 2) → Fin 2 × Fin N, (S.comap (shift A N)).IsFramed g := by
  obtain ⟨M, hM⟩ := hS
  let up : Fin k → Fin 2 × Fin N := fun l => ((f l).1, ⟨(f l).2 + 1, hf l⟩)
  let g : Fin (k + 2) → Fin 2 × Fin N := Fin.cons (0, ⟨0, hN⟩) (Fin.cons (1, ⟨0, hN⟩) up)
  refine ⟨g, isFramed_of_restrict (fun x hx h0 => ?_) fun a => ?_⟩
  · have hbot (c : Fin 2) : x (c, ⟨0, hN⟩) = 0 := by
      fin_cases c
      · exact congrFun h0 0
      · exact congrFun h0 1
    have hz : shift A N x = 0 := hM.eq_zero_of_comp hx <| funext fun l => by
      rw [Function.comp_apply, Pi.zero_apply]
      exact (shift_apply_of_lt x _ _ (hf l)).trans (congrFun h0 l.succ.succ)
    funext ⟨c, i⟩
    obtain ⟨_ | i, hi⟩ := i
    · exact hbot c
    · have := congrFun hz (c, ⟨i, by omega⟩)
      rwa [shift_apply_of_lt x c ⟨i, by omega⟩ hi] at this
  · let y := M.mulVecLin fun l => a l.succ.succ
    let bot : Fin 2 × Fin N → A := fun p =>
      if (p.2 : ℕ) = 0 then (if p.1 = 0 then a 0 else a 1) else 0
    have hbot : shift A N bot = 0 := funext fun ⟨c, i⟩ => by
      by_cases hi : (i : ℕ) + 1 < N
      · rw [shift_apply_of_lt _ _ _ hi]
        exact if_neg (Nat.succ_ne_zero _)
      · exact shift_apply_of_le _ _ _ (Nat.le_of_not_lt hi)
    have hy : y ∈ S := hM.mulVec_mem _
    have hup : shift A N (shiftUp A N y) = y := by
      have := shift_shiftUp_add hN y
      rwa [show (fun b => y (b, (⟨N - 1, by omega⟩ : Fin N))) = 0 from
        funext fun b => (mem_range_shift_iff hN).1 (hle hy) b, map_zero, add_zero] at this
    refine ⟨shiftUp A N y + bot, ?_, funext fun l => ?_⟩
    · rw [mem_comap, map_add, hup, hbot, add_zero]
      exact hy
    · refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l
      · simp [g, bot, shiftUp_apply]
      · simp [g, bot, shiftUp_apply]
      · have h := congrFun (hM.mulVec_comp fun l => a l.succ.succ) l
        simp only [Function.comp_apply] at h
        simp [g, up, bot, shiftUp_apply, y]
        exact h

/-- **The image under `z` of a submodule framed by stacks which contains the kernel of `z` is
framed.** -/
theorem exists_isFramed_map_shift {w : ℕ → Fin 2} (hk : k + 2 ≤ N)
    {S : Submodule A (Fin 2 × Fin N → A)} (hS : S.IsFramed (stack w hk))
    (hker : LinearMap.ker (shift A N) ≤ S) :
    ∃ g : Fin k → Fin 2 × Fin N, (S.map (shift A N)).IsFramed g := by
  obtain ⟨M, hM⟩ := hS
  by_cases hpos : ∀ c, 0 < height w (k + 2) c
  swap
  · obtain ⟨c, hc⟩ := not_forall.1 hpos
    let e : Fin 2 × Fin N → A := Pi.single (c, ⟨0, by omega⟩) 1
    have he : e ∈ S := hker <| LinearMap.mem_ker.2 <| funext fun ⟨b, i⟩ => by
      by_cases hi : (i : ℕ) + 1 < N
      · rw [shift_apply_of_lt _ _ _ hi]
        exact Pi.single_eq_of_ne (by simp) _
      · exact shift_apply_of_le _ _ _ (Nat.le_of_not_lt hi)
    have h0 : e = 0 := hM.eq_zero_of_comp he <| funext fun l => by
      refine Pi.single_eq_of_ne (fun h => hc ?_) _
      have hl := height_mono w (show (l : ℕ) + 1 ≤ k + 2 from l.2) c
      rw [height_succ, if_pos (show w l = c from congrArg Prod.fst h)] at hl
      omega
    have : Subsingleton A := subsingleton_of_zero_eq_one
      (by simpa [e] using (congrFun h0 (c, ⟨0, by omega⟩)).symm)
    exact ⟨stack (fun _ => 0) (show k ≤ N by omega), isFramed_of_subsingleton _ _⟩
  have hsum := height_zero_add_height_one w (k + 2)
  obtain ⟨u, hu⟩ := exists_height_eq_pair fun c => height w (k + 2) c - 1
  rw [show height w (k + 2) 0 - 1 + (height w (k + 2) 1 - 1) = k by
    have := hpos 0; have := hpos 1; omega] at hu
  have hkN : k < N := by omega
  have hsu := isStack_stack u hkN
  rw [hu] at hsu
  have hsw (c : Fin 2) (i : Fin N) (hi : (i : ℕ) < height w (k + 2) c) :
      ∃ l : Fin (k + 2), stack w hk l = (c, i) := by
    obtain ⟨l, hl, rfl, hli⟩ := exists_height_eq w hi
    exact ⟨⟨l, hl⟩, Prod.ext rfl (Fin.ext hli)⟩
  refine ⟨stack u hkN.le, isFramed_of_restrict ?_ fun a => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ h0
    let bot : Fin 2 × Fin N → A := fun p => if (p.2 : ℕ) = 0 then y p else 0
    have hbot : bot ∈ LinearMap.ker (shift A N) := LinearMap.mem_ker.2 <| funext fun ⟨c, i⟩ => by
      by_cases hi : (i : ℕ) + 1 < N
      · rw [shift_apply_of_lt _ _ _ hi]
        exact if_neg (Nat.succ_ne_zero _)
      · exact shift_apply_of_le _ _ _ (Nat.le_of_not_lt hi)
    have hy0 : y - bot = 0 := hM.eq_zero_of_comp (sub_mem hy (hker hbot)) <| funext fun l => by
      rw [Function.comp_apply, Pi.zero_apply, Pi.sub_apply]
      by_cases hl : ((stack w hk l).2 : ℕ) = 0
      · simp [bot, hl]
      have hlt : ((stack w hk l).2 : ℕ) < height w (k + 2) (stack w hk l).1 := by
        have h3 := height_mono w (show (l : ℕ) + 1 ≤ k + 2 from l.2) (w l)
        rw [height_succ, if_pos rfl] at h3
        exact h3
      obtain ⟨l', hl'⟩ := hsu.2.2 (stack w hk l).1
        ⟨((stack w hk l).2 : ℕ) - 1, by omega⟩ (by simp only; omega)
      have := congrFun h0 l'
      rw [Function.comp_apply, Pi.zero_apply, hl',
        shift_apply_of_lt _ _ _ (show ((stack w hk l).2 : ℕ) - 1 + 1 < N by omega)] at this
      simp only [bot, if_neg hl, sub_zero]
      rwa [show (⟨((stack w hk l).2 : ℕ) - 1 + 1, by omega⟩ : Fin N) = (stack w hk l).2 from
        Fin.ext (by simp only; omega)] at this
    rw [sub_eq_zero.1 hy0, LinearMap.mem_ker.1 hbot]
  · let F : Fin 2 × Fin N → A := Function.extend (stack u hkN.le) a 0
    let b : Fin (k + 2) → A := fun l =>
      F ((stack w hk l).1, ⟨((stack w hk l).2 : ℕ) - 1, by omega⟩)
    refine ⟨shift A N (M.mulVecLin b), ⟨_, hM.mulVec_mem b, rfl⟩, funext fun l' => ?_⟩
    have hlt : ((stack u hkN.le l').2 : ℕ) < height w (k + 2) (stack u hkN.le l').1 - 1 :=
      hsu.2.1 l'
    have : height w (k + 2) (stack u hkN.le l').1 - 1 < N := hsu.1 _
    obtain ⟨l, hl⟩ := hsw (stack u hkN.le l').1
      ⟨((stack u hkN.le l').2 : ℕ) + 1, by omega⟩ (by simp only; omega)
    have hb := congrFun (hM.mulVec_comp b) l
    simp only [Function.comp_apply, hl] at hb
    rw [Function.comp_apply, show stack u hkN.le l' =
      ((stack u hkN.le l').1, (stack u hkN.le l').2) from rfl,
      shift_apply_of_lt _ _ _ (show ((stack u hkN.le l').2 : ℕ) + 1 < N by omega)]
    refine hb.trans ?_
    simp only [b, hl]
    rw [show ((stack u hkN.le l').1, (⟨((stack u hkN.le l').2 : ℕ) + 1 - 1, by omega⟩ : Fin N)) =
      stack u hkN.le l' from Prod.ext rfl (Fin.ext (by simp))]
    exact (stack_injective u hkN.le).extend_apply _ _ _

namespace Chain.CapRel

variable {M : Chain A N n} {L : Chain A N (n + 2)}

/-- **The chain got by dropping a pair from one in a stack chart is framed.** -/
theorem exists_frame_left (h : CapRel j M L) (hN : n + 2 ≤ N) {w : ℕ → Fin 2}
    (hL : L.IsFramedBy (stackFrame w hN)) : ∃ s : Frame N n, M.IsFramedBy s := by
  have hk (k : Fin (n + 1)) : ∃ g : Fin (k : ℕ) → Fin 2 × Fin N, (M.space k).IsFramed g := by
    rw [← M.member_eq_space k.2]
    rcases le_or_gt (k : ℕ) j with hkj | hkj
    · rw [← h.1 k hkj]
      exact ⟨_, hL.isFramed_member (by omega)⟩
    · rw [← h.map_shift hN hkj.le (by omega)]
      refine exists_isFramed_map_shift (show (k : ℕ) + 2 ≤ N by omega)
        (hL.isFramed_member (by omega)) fun x hx => ?_
      rw [h.2 k hkj.le (by omega), mem_comap, LinearMap.mem_ker.1 hx]
      exact zero_mem _
  choose s hs using hk
  exact ⟨s, hs⟩

/-- **The chain got by inserting a pair into one in a stack chart is framed** once the inserted
member is. -/
theorem exists_frame_right (h : CapRel j M L) (hj : j ≤ n) (hN : n + 2 ≤ N) {w : ℕ → Fin 2}
    (hM : M.IsFramedBy (stackFrame w (show n ≤ N by omega)))
    (hP : ∃ f : Fin (j + 1) → Fin 2 × Fin N, (L.member (j + 1)).IsFramed f) :
    ∃ s : Frame N (n + 2), L.IsFramedBy s := by
  have hk (k : Fin (n + 2 + 1)) :
      ∃ g : Fin (k : ℕ) → Fin 2 × Fin N, (L.space k).IsFramed g := by
    rw [← L.member_eq_space k.2]
    obtain ⟨k, hk'⟩ := k
    show ∃ g : Fin k → Fin 2 × Fin N, (L.member k).IsFramed g
    rcases lt_trichotomy k (j + 1) with hkj | rfl | hkj
    · rw [h.1 k (by omega)]
      exact ⟨_, hM.isFramed_member (by omega)⟩
    · exact hP
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
      rw [h.2 l (by omega) (by omega)]
      exact exists_isFramed_comap_shift (show 0 < N by omega)
        (fun i => by
          have h1 := height_le w i (w i)
          have h2 := i.2
          show height w i (w i) + 1 < N
          omega) (hM.isFramed_member (by omega))
        (M.member_le_range_shift (by omega) (by omega))
  choose s hs using hk
  exact ⟨s, hs⟩

end Chain.CapRel

end CautisKamnitzer
