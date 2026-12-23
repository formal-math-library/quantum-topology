import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Strip
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareStack

/-!
# A stack of squares is a strip of a gadget

A code whose corners are the darts of a square map, the lower circles being the ones of alpha,
has the strip of a gadget where the map has a stack of squares between two parallel strands of
one circle with marked faces beyond both ends.

## Main definitions

* `FloerAnalysis.BDC.ReadsAs`: the corners of a code as the darts of a square map.

## Main results

* `FloerAnalysis.BDC.ReadsAs.exists_isStrip`.
-/

open Function HeegaardFloer
open Canon.Floer.Heegaard (SquareMap)

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap}

/-- On along the alpha edge and across to the next face on the same side of the alpha circle. -/
def walk (M : SquareMap) (x : M.Dart) : M.Dart := M.fB (M.sA x)

theorem walk_injective : Injective M.walk := fun x y h => by
  simpa [walk] using congrArg (fun w => M.sA (M.fB w)) h

theorem walk_fA (x : M.Dart) : M.walk (M.fA x) = M.fA (M.walk x) := by
  simp [walk, M.sA_fA, M.fA_fB]

theorem walk_iterate_fA (n : ℕ) (x : M.Dart) :
    M.walk^[n] (M.fA x) = M.fA (M.walk^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, walk_fA, ← iterate_succ_apply' M.walk]

/-- Walking along a circle does not turn round. -/
theorem walk_iterate_ne_opposite (n : ℕ) : ∀ x : M.Dart, M.walk^[n] x ≠ M.fA (M.fB x) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro x h
    exact M.fA_ne_fB x (by simpa using congrArg M.fA h)
  | one =>
    intro x h
    refine M.sA_ne_fA x ?_
    simpa [walk, M.fA_fB] using congrArg M.fB h
  | more n ih _ =>
    intro x h
    refine ih (M.walk x) (walk_injective ?_)
    rw [← iterate_succ_apply' M.walk n, ← iterate_succ_apply M.walk (n + 1), h]
    simp [walk, M.sA_fA, M.fA_fB]

/-- In a square the walks on the two sides go on beside one another. -/
theorem walk_sB {x : M.Dart} (h : M.half x = 2) : M.walk (M.sB x) = M.sB (M.walk x) := by
  rw [walk, walk, sA_sB_comm h, M.sB_fB]

/-- A stack is the walk from its first dart up to its last rung. -/
theorem IsStack.exists_walk {O : Set M.Dart} {x z : M.Dart} (h : M.IsStack O x z) :
    ∃ n, M.fB z = M.walk^[n + 1] x ∧
      (∀ i ≤ n, ¬ M.marked (M.walk^[i] x) ∧ M.half (M.walk^[i] x) = 2) ∧
      ∀ i < n, M.sA (M.walk^[i] x) ∉ O ∧ M.sB (M.sA (M.walk^[i] x)) ∉ O := by
  induction h with
  | @single x h₁ h₂ =>
    refine ⟨0, rfl, fun i hi => ?_, fun i hi => absurd hi i.not_lt_zero⟩
    obtain rfl := Nat.le_zero.1 hi
    exact ⟨h₁, h₂⟩
  | @cons x z h₁ h₂ h₃ h₄ _ ih =>
    obtain ⟨n, hz, hsq, hoff⟩ := ih
    refine ⟨n + 1, hz.trans (iterate_succ_apply M.walk (n + 1) x).symm, fun i hi => ?_,
      fun i hi => ?_⟩ <;> rcases i with - | i
    exacts [⟨h₁, h₂⟩, hsq i (by omega), ⟨h₃, h₄⟩, hoff i (by omega)]

/-- A stack seen from the other side. -/
theorem IsStack.other_side {O : Set M.Dart} {x z : M.Dart} (h : M.IsStack O x z) :
    M.IsStack O (M.sB x) (M.sB z) := by
  induction h with
  | @single x h₁ h₂ =>
    rw [← sA_sB_comm h₂]
    exact .single (by simpa using h₁) (by simpa using h₂)
  | @cons x z h₁ h₂ h₃ h₄ _ ih =>
    refine .cons (by simpa using h₁) (by simpa using h₂) ?_ ?_ ?_
    · rwa [sA_sB_comm h₂]
    · rwa [sA_sB_comm h₂, M.sB_sB]
    · rwa [sA_sB_comm h₂, ← M.sB_fB]

end Canon.Floer.Heegaard.SquareMap

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode endColour)
open Gadget (IsStrip pos pt corner square)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {M : SquareMap}

/-- The corners of the code are the darts of the map: the boundary runs along a lower arc as along
an alpha edge and along an upper arc as along a beta edge, the neighbours at a crossing agree, and
the corners of the basepoint are the marked darts. -/
structure ReadsAs (M : SquareMap) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) (σ : Fin m × ZMod 4 ≃ M.Dart) : Prop where
  /-- The next corner along a lower arc. -/
  lower : ∀ d, endColour d = false → σ (faceNext edge d) = M.sA (σ d)
  /-- The next corner along an upper arc. -/
  upper : ∀ d, endColour d = true → σ (faceNext edge d) = M.sB (σ d)
  /-- The corner across the lower circle. -/
  fA_eq : ∀ d, M.fA (σ d) = σ (d.1, bif endColour d then d.2 + 1 else d.2 + 3)
  /-- The corner across the upper circle. -/
  fB_eq : ∀ d, M.fB (σ d) = σ (d.1, bif endColour d then d.2 + 3 else d.2 + 1)
  /-- The corners of the basepoint. -/
  mem_iff : ∀ d, d ∈ P ↔ M.marked (σ d)

theorem endColour_add (p : Fin m) (j : ZMod 4) :
    endColour (p, j + 1) = !endColour (p, j) ∧ endColour (p, j + 3) = !endColour (p, j) := by
  have : ∀ j : ZMod 4, decide (j + 1 = 1 ∨ j + 1 = 3) = !decide (j = 1 ∨ j = 3) ∧
      decide (j + 3 = 1 ∨ j + 3 = 3) = !decide (j = 1 ∨ j = 3) := by decide
  exact this j

theorem endColour_faceNext (hc : IsDartCode edge circ) (d : Fin m × ZMod 4) :
    endColour (faceNext edge d) = !endColour d := by
  rw [show faceNext edge d = ((edge d).1, (edge d).2 + 3) from Prod.ext rfl (by
    have : ∀ l : ZMod 4, l - 1 = l + 3 := by decide
    exact this _), (endColour_add _ _).2, hc.colour_edge]

namespace ReadsAs

variable {σ : Fin m × ZMod 4 ≃ M.Dart} (h : ReadsAs M edge P σ) (hc : IsDartCode edge circ)

include h in
theorem fst_fA (y : M.Dart) : (σ.symm (M.fA y)).1 = (σ.symm y).1 := by
  obtain ⟨d, rfl⟩ := σ.surjective y
  rw [h.fA_eq, σ.symm_apply_apply, σ.symm_apply_apply]

include h in
theorem fst_fB (y : M.Dart) : (σ.symm (M.fB y)).1 = (σ.symm y).1 := by
  obtain ⟨d, rfl⟩ := σ.surjective y
  rw [h.fB_eq, σ.symm_apply_apply, σ.symm_apply_apply]

include h in
/-- The four corners at a crossing of a circle, from the forward one on the left. -/
theorem σ_corner {o : Fin m × ZMod 4} (ho : endColour o = false) (i : ℕ) :
    σ (corner hc o i 0) = M.walk^[i] (σ o) ∧ σ (corner hc o i 1) = M.fB (M.walk^[i] (σ o)) ∧
      σ (corner hc o i 2) = M.fB (M.fA (M.walk^[i] (σ o))) ∧
      σ (corner hc o i 3) = M.fA (M.walk^[i] (σ o)) := by
  have hpos : σ (pos hc o i) = M.walk^[i] (σ o) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hl : endColour (pos hc o i) = false := (Gadget.colour_pos hc o i).trans ho
      rw [iterate_succ_apply', SquareMap.walk, ← ih, ← h.lower _ hl, h.fB_eq,
        endColour_faceNext hc, hl, Gadget.pos_succ]
      refine congrArg σ (Prod.ext rfl ?_)
      have : ∀ l : ZMod 4, l + 2 = l - 1 + 3 := by decide
      exact this _
  have hl : endColour (pos hc o i) = false := (Gadget.colour_pos hc o i).trans ho
  have h3 : σ (corner hc o i 3) = M.fA (M.walk^[i] (σ o)) := by
    rw [← hpos, h.fA_eq, hl]
    rfl
  refine ⟨by rw [Gadget.corner_zero, hpos], ?_, ?_, h3⟩
  · rw [← hpos, h.fB_eq, hl]
    rfl
  · rw [← h3, h.fB_eq, show endColour (corner hc o i 3) = true by
      rw [corner, (endColour_add _ _).2]
      exact congrArg (! ·) hl]
    refine congrArg σ (Prod.ext rfl ?_)
    have : ∀ l : ZMod 4, l + 2 = l + 3 + 3 := by decide
    exact this _

variable {O : Set M.Dart} (hOA : ∀ y, M.fA y ∈ O ↔ y ∈ O) (hOB : ∀ y, M.fB y ∈ O ↔ y ∈ O)
  {x z : M.Dart} (hst : M.IsStack O x z) (hxm : M.marked (M.fB x)) (hzm : M.marked (M.fB z))
  (hxO : x ∈ O ∧ M.sB x ∈ O)

include h hOA hOB hst hxm hzm hxO in
/-- **A stack gives a strip**, here for the stack seen from its right strand. -/
theorem exists_isStrip_of_right (hright : endColour (σ.symm x) = true)
    (hdist : (σ.symm x).1 ≠ (σ.symm (M.sB x)).1 ∧ (σ.symm (M.sB x)).1 ≠ (σ.symm z).1 ∧
      (σ.symm x).1 ≠ (σ.symm (M.sB z)).1)
    (hpar : ∃ n, M.walk^[n] (M.fA x) = M.sB x) :
    ∃ (o : Fin m × ZMod 4) (L k N : ℕ), IsStrip hc o P L k N ∧ σ o = M.fA x ∧
      σ (pos hc o k) = M.sB x ∧ σ (pos hc o N) = M.fA (M.fB z) := by
  obtain ⟨N, hz, hsq, hoff⟩ := hst.exists_walk
  obtain ⟨n, hn⟩ := hpar
  set o := σ.symm (M.fA x)
  have ho : endColour o = false := by
    obtain ⟨p, j, hpj⟩ : ∃ p j, σ.symm x = (p, j) := ⟨_, _, rfl⟩
    rw [show o = (p, j + 1) by
      rw [σ.symm_apply_eq, ← σ.apply_symm_apply x, h.fA_eq, hright, hpj]
      rfl, (endColour_add p j).1, ← hpj, hright]
    rfl
  have hσo : σ o = M.fA x := σ.apply_symm_apply _
  set L := minimalPeriod M.walk (M.fA x)
  have hLpos : 0 < L :=
    minimalPeriod_pos_of_mem_periodicPts (SquareMap.walk_injective.mem_periodicPts _)
  set k := n % L
  have hk : M.walk^[k] (M.fA x) = M.sB x := by
    rw [iterate_mod_minimalPeriod_eq, hn]
  have hkL : k < L := Nat.mod_lt _ hLpos
  -- the right strand and the left one
  have hR : ∀ i, M.fA (M.walk^[i] (σ o)) = M.walk^[i] x := fun i => by
    rw [hσo, SquareMap.walk_iterate_fA, M.fA_fA]
  have hside : ∀ i ≤ N + 1, M.walk^[i] (M.sB x) = M.sB (M.walk^[i] x) := fun i hi => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), SquareMap.walk_sB (hsq i (by omega)).2,
        iterate_succ_apply']
  have hLft : ∀ i ≤ N + 1, M.walk^[k + i] (σ o) = M.sB (M.walk^[i] x) := fun i hi => by
    rw [Nat.add_comm, iterate_add_apply, hσo, hk, hside i hi]
  have hold : ∀ i ≤ N + 1, (M.walk^[i] x ∈ O → i = 0 ∨ i = N + 1) ∧
      (M.sB (M.walk^[i] x) ∈ O → i = 0 ∨ i = N + 1) := fun i hi => by
    rcases i with - | i
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    by_cases hiN : i < N
    · rw [iterate_succ_apply', SquareMap.walk, hOB, M.sB_fB, hOB]
      exact ⟨fun hm => absurd hm (hoff i hiN).1, fun hm => absurd hm (hoff i hiN).2⟩
    · exact ⟨fun _ => Or.inr (by omega), fun _ => Or.inr (by omega)⟩
  have hfst : ∀ i, (pos hc o i).1 = (σ.symm (M.walk^[i] (σ o))).1 := fun i => by
    rw [← (h.σ_corner hc ho i).1, σ.symm_apply_apply, Gadget.corner_zero]
  have hlt_left : N + 1 < k := by
    by_contra! hle
    have hmem : M.walk^[k] x = M.fA (M.sB x) := by
      rw [← hk, SquareMap.walk_iterate_fA, M.fA_fA]
    rcases (hold k hle).1 (by rw [hmem, hOA]; exact hxO.2) with e | e
    · rw [e] at hmem
      exact hdist.1 (((congrArg (fun y => (σ.symm y).1) hmem)).trans (h.fst_fA _))
    · rw [e, ← hz] at hmem
      exact hdist.2.1 (((h.fst_fA _).symm.trans
        (congrArg (fun y => (σ.symm y).1) hmem.symm)).trans (h.fst_fB z))
  have hlt_right : k + (N + 1) < L := by
    by_contra! hle
    obtain ⟨i, hi, hiL⟩ : ∃ i ≤ N + 1, k + i = L := ⟨L - k, by omega, by omega⟩
    have hmem := hLft i hi
    rw [hiL, hσo, iterate_minimalPeriod] at hmem
    rcases (hold i hi).2 (by rw [← hmem, hOA]; exact hxO.1) with e | e
    · omega
    · rw [e, ← hz, M.sB_fB] at hmem
      exact hdist.2.2 (((h.fst_fA x).symm.trans
        (congrArg (fun y => (σ.symm y).1) hmem)).trans (h.fst_fB _))
  refine ⟨o, L, k, N + 1,
    { colour := ho
      period := σ.injective ?_
      pt_inj := fun i j hi hj hij => ?_
      one_le := by omega
      lt_left := hlt_left
      lt_right := hlt_right
      rung := fun i hi => ?_
      top := (h.mem_iff _).2 ?_
      bottom := (h.mem_iff _).2 ?_
      off := fun i h1 h2 d hd hdP => ?_ }, hσo, ?_, ?_⟩
  · rw [← Gadget.corner_zero hc o L, (h.σ_corner hc ho L).1, hσo, iterate_minimalPeriod]
  · wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi hij.symm (by omega)).symm
    have hcol : ∀ i, endColour (pos hc o i) = false := fun i => (Gadget.colour_pos hc o i).trans ho
    have hs : (pos hc o j).2 = (pos hc o i).2 ∨ (pos hc o j).2 = (pos hc o i).2 + 2 := by
      have h1 := hcol i
      have h2 := hcol j
      simp only [endColour, decide_eq_false_iff_not] at h1 h2
      generalize (pos hc o i).2 = a, (pos hc o j).2 = b at h1 h2 ⊢
      revert h1 h2
      revert a b
      decide
    rcases hs with hs | hs
    · have e : pos hc o j = pos hc o i := Prod.ext hij.symm hs
      have e' := congrArg σ e
      rw [← Gadget.corner_zero hc o i, ← Gadget.corner_zero hc o j, (h.σ_corner hc ho i).1,
        (h.σ_corner hc ho j).1, hσo] at e'
      exact ((iterate_eq_iterate_iff_of_lt_minimalPeriod hj hi).1 e').symm
    · refine absurd ?_ (SquareMap.walk_iterate_ne_opposite (j - i) (M.walk^[i] (σ o)))
      rw [← iterate_add_apply, Nat.sub_add_cancel hle, ← (h.σ_corner hc ho j).1,
        M.fA_fB, ← (h.σ_corner hc ho i).2.2.1]
      exact congrArg σ (Prod.ext hij.symm (by
        show (pos hc o j).2 + 0 = (pos hc o i).2 + 2
        rw [add_zero, hs]))
  · set d := corner hc o (k + i) 1
    have hd : endColour d = true := by
      rw [show d = corner hc o (k + i) 1 from rfl, corner, (endColour_add _ _).1]
      exact congrArg (! ·) ((Gadget.colour_pos hc o _).trans ho)
    have e := h.upper d hd
    rw [show σ d = _ from (h.σ_corner hc ho (k + i)).2.1, hLft i hi, M.sB_fB, M.sB_sB] at e
    have e2 : σ (corner hc o i 2) = M.fB (M.walk^[i] x) := by
      rw [(h.σ_corner hc ho i).2.2.1, hR]
    have e' := σ.injective (e.trans e2.symm)
    simp only [faceNext, corner, Prod.mk.injEq] at e' ⊢
    refine Prod.ext e'.1 ?_
    have : ∀ a b : ZMod 4, a - 1 = b + 2 → a = b + 3 := by decide
    exact this _ _ e'.2
  · rw [(h.σ_corner hc ho 0).2.2.1, hR]
    exact hxm
  · rw [(h.σ_corner hc ho (N + 1)).2.2.2, hR, ← hz]
    exact hzm
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have hm := (h.mem_iff d).1 hdP
    have hsi := (hsq i (by omega)).1
    rcases Gadget.mem_square_iff.1 hd with rfl | rfl | rfl | rfl
    · rw [(h.σ_corner hc ho (i + 1)).2.2.1, hR, iterate_succ_apply', SquareMap.walk, M.fB_fB,
        M.marked_sA] at hm
      exact hsi hm
    · rw [Nat.add_sub_cancel, (h.σ_corner hc ho i).2.2.2, hR] at hm
      exact hsi hm
    · rw [Nat.add_sub_cancel, (h.σ_corner hc ho (k + i)).1, hLft i (by omega), M.marked_sB] at hm
      exact hsi hm
    · rw [(h.σ_corner hc ho (k + (i + 1))).2.1, hLft (i + 1) h2, ← M.sB_fB, M.marked_sB,
        iterate_succ_apply', SquareMap.walk, M.fB_fB, M.marked_sA] at hm
      exact hsi hm
  · rw [← Gadget.corner_zero hc o k, (h.σ_corner hc ho k).1, hσo, hk]
  · rw [← Gadget.corner_zero hc o, (h.σ_corner hc ho (N + 1)).1, hσo, SquareMap.walk_iterate_fA,
      ← hz]

include h hOA hOB hst hxm hzm hxO in
/-- **A stack between parallel strands of one lower circle gives a strip** whose right strand
starts at the one or the other end of the first rung. -/
theorem exists_isStrip
    (hdist : (σ.symm x).1 ≠ (σ.symm (M.sB x)).1 ∧ (σ.symm (M.sB x)).1 ≠ (σ.symm z).1 ∧
      (σ.symm x).1 ≠ (σ.symm (M.sB z)).1)
    (hpar : ∃ n, M.walk^[n] (M.fA x) = M.sB x) :
    ∃ (o : Fin m × ZMod 4) (L k N : ℕ), IsStrip hc o P L k N ∧
      ((σ o = M.fA x ∧ σ (pos hc o k) = M.sB x ∧ σ (pos hc o N) = M.fA (M.fB z)) ∨
        (σ o = M.fA (M.sB x) ∧ σ (pos hc o k) = x ∧
          σ (pos hc o N) = M.fA (M.fB (M.sB z)))) := by
  cases hright : endColour (σ.symm x)
  swap
  · obtain ⟨o, L, k, N, hs, hrest⟩ :=
      h.exists_isStrip_of_right hc hOA hOB hst hxm hzm hxO hright hdist hpar
    exact ⟨o, L, k, N, hs, Or.inl hrest⟩
  have hr : endColour (σ.symm (M.sB x)) = true := by
    obtain ⟨d, rfl⟩ := σ.surjective x
    have hd : endColour d = false := by simpa using hright
    have hnb : endColour (d.1, d.2 + 1) = true := by
      rw [(endColour_add d.1 d.2).1]
      exact congrArg (! ·) hd
    have hfB : σ (d.1, d.2 + 1) = M.fB (σ d) := by rw [h.fB_eq, hd]; rfl
    have e := h.upper _ hnb
    rw [hfB, M.sB_fB] at e
    have hcol := endColour_faceNext hc (d.1, d.2 + 1)
    rw [hnb, σ.eq_symm_apply.2 e] at hcol
    obtain ⟨d', hd'⟩ := σ.surjective (M.sB (σ d))
    rw [← hd', h.fB_eq, σ.symm_apply_apply] at hcol
    rw [← hd', σ.symm_apply_apply]
    cases hd'' : endColour d'
    · simp only [hd'', cond_false] at hcol
      rw [(endColour_add d'.1 d'.2).1] at hcol
      simp [hd''] at hcol
    · rfl
  obtain ⟨n, hn⟩ := hpar
  have hback : ∃ n', M.walk^[n'] (M.fA (M.sB x)) = x := by
    refine ⟨minimalPeriod M.walk (M.fA x) * (n + 1) - n, ?_⟩
    have hp : 0 < minimalPeriod M.walk (M.fA x) :=
      minimalPeriod_pos_of_mem_periodicPts (SquareMap.walk_injective.mem_periodicPts _)
    have hle : n ≤ minimalPeriod M.walk (M.fA x) * (n + 1) :=
      (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hp)
    rw [← hn, SquareMap.walk_iterate_fA, ← iterate_add_apply, Nat.sub_add_cancel hle,
      (isPeriodicPt_minimalPeriod M.walk (M.fA x)).mul_const (n + 1), M.fA_fA]
  obtain ⟨o, L, k, N, hs, h₁, h₂, h₃⟩ :=
    h.exists_isStrip_of_right hc hOA hOB hst.other_side
      (by rw [← M.sB_fB, M.marked_sB]; exact hxm) (by rw [← M.sB_fB, M.marked_sB]; exact hzm)
      ⟨hxO.2, by rw [M.sB_sB]; exact hxO.1⟩ hr
      (by rw [M.sB_sB, M.sB_sB]; exact ⟨hdist.1.symm, hdist.2.2, hdist.2.1⟩)
      (by rw [M.sB_sB]; exact hback)
  exact ⟨o, L, k, N, hs, Or.inr ⟨h₁, by rw [h₂, M.sB_sB], h₃⟩⟩

end ReadsAs

end FloerAnalysis.BDC
