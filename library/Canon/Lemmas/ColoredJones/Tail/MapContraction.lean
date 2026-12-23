/-
An open state sum on a plane map is a multiple of a single arc.
-/
import Canon.Lemmas.ColoredJones.Tail.ContractionRaising

/-!
# Open state sums on plane maps

Contracting arcs keeps the conditions of `ContractionState.Contractible`.  While there is an arc
between two different vertices it can be contracted; when there is one vertex, Euler's formula
gives a face with one side, whose arc can be contracted, unless the vertex has only the two darts
next to the cut.  There the raising identity determines the state sum at the value `x` of the cut
from that at `0`: it is multiplied by a power of `η` with exponent linear in `x`.

## Main results

* `ColoredJones.Tail.ContractionState.contractible_contract`.
* `ColoredJones.Tail.ContractionState.stateSum_eq`: the multiple of an arc.
-/

open Equiv Finset

namespace ColoredJones.Tail

namespace ContractionState

variable {G R : Type*} [Fintype G] [DecidableEq G] [CommRing R] {P : ContractionState G R}
variable {η A : Rˣ} {N : ℕ} {a b d : G} {S : ℤ}

omit [CommRing R] in
/-- The sums over the vertices of an arc that is contracted. -/
theorem sum_joined_erase (hc : P.Contracts a b d) (f : G → ℤ) :
    ∑ z ∈ ((P.joined d).erase d).erase (P.flip d), f z + f d + f (P.flip d) =
      if P.rot d = P.flip d then ∑ z ∈ P.rot.cycleFinset d, f z
      else ∑ z ∈ P.rot.cycleFinset d, f z + ∑ z ∈ P.rot.cycleFinset (P.flip d), f z := by
  have m₁ : d ∈ P.joined d := mem_joined.2 (Or.inl (Perm.SameCycle.refl _ _))
  have m₂ : P.flip d ∈ (P.joined d).erase d :=
    mem_erase.2 ⟨hc.ne.symm, mem_joined.2 (Or.inr (Perm.SameCycle.refl _ _))⟩
  rw [add_assoc, add_comm (f d), ← add_assoc, sum_erase_add _ _ m₂, sum_erase_add _ _ m₁]
  split_ifs with hs
  · rw [joined_eq_of_rot_eq hs]
  · rcases hc.cases with hs' | hs'
    · rw [joined, sum_union]
      rw [disjoint_left]
      intro z hz hz'
      simp only [Perm.mem_cycleFinset] at hz hz'
      exact hs' (hz.trans hz'.symm)
    · exact absurd hs' hs

omit [CommRing R] in
/-- The numbers of darts of the vertices of an arc that is contracted. -/
theorem card_joined_erase (hc : P.Contracts a b d) :
    ((((P.joined d).erase d).erase (P.flip d)).card : ℤ) + 2 =
      if P.rot d = P.flip d then ((P.rot.cycleFinset d).card : ℤ)
      else ((P.rot.cycleFinset d).card : ℤ) + (P.rot.cycleFinset (P.flip d)).card := by
  have := sum_joined_erase hc fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  rw [← this]
  ring

/-- An inner dart of the contracted map is at the new vertex or at an old one. -/
theorem mem_contract_cases (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) {y : G}
    (hy : y ∈ (P.contract η N d).inner a b) :
    ((P.contract η N d).rot.cycleFinset y = ((P.joined d).erase d).erase (P.flip d) ∧
        y ∈ P.joined d) ∨
      ((P.contract η N d).rot.cycleFinset y = P.rot.cycleFinset y ∧ y ∉ P.joined d ∧
        d ∉ P.rot.cycleFinset y ∧ P.flip d ∉ P.rot.cycleFinset y) := by
  obtain ⟨-, h₁, h₂⟩ := (mem_inner_contract h).1 hy
  by_cases hmem : y ∈ P.joined d
  · exact Or.inl ⟨cycleFinset_contract_of_mem hc ⟨h₁, h₂⟩ hmem, hmem⟩
  · refine Or.inr ⟨cycleFinset_contract_of_notMem hc hmem, hmem, fun e => hmem ?_,
      fun e => hmem ?_⟩
    · exact mem_joined.2 (Or.inl (Perm.mem_cycleFinset.1 e).symm)
    · exact mem_joined.2 (Or.inr (Perm.mem_cycleFinset.1 e).symm)

/-- The corners at the new vertex. -/
theorem sum_corner_contract (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) :
    ∑ z ∈ ((P.joined d).erase d).erase (P.flip d), (P.contract η N d).corner z =
      2 * ((((P.joined d).erase d).erase (P.flip d)).card : ℤ) - 4 := by
  set T := ((P.joined d).erase d).erase (P.flip d) with hT
  have hβ := sum_joined_erase hc P.corner
  have hcard := card_joined_erase hc
  have hsumif : ∀ (e : G) (u : ℤ), P.rot.SameCycle d e ∨ P.rot.SameCycle (P.flip d) e →
      ∑ z ∈ T, (if P.rot z = e then u else 0) =
        if P.rot.symm e ≠ d ∧ P.rot.symm e ≠ P.flip d then u else 0 := by
    intro e u he
    have hiff : ∀ z, P.rot z = e ↔ z = P.rot.symm e := fun z => (eq_symm_apply P.rot).symm
    simp only [hiff, sum_ite_eq', hT, mem_erase]
    have hm : P.rot.symm e ∈ P.joined d := mem_joined.2 <| he.imp
      (fun q => Perm.sameCycle_apply_right.1 (by rwa [apply_symm_apply]))
      (fun q => Perm.sameCycle_apply_right.1 (by rwa [apply_symm_apply]))
    simp [hm, and_comm]
  simp only [contract_corner, sum_add_distrib]
  rw [hsumif d _ (Or.inl (Perm.SameCycle.refl _ _)),
    hsumif (P.flip d) _ (Or.inr (Perm.SameCycle.refl _ _))]
  rw [← hT] at hβ hcard
  have hp : P.rot.symm d ≠ d ∧ P.rot.symm d ≠ P.flip d :=
    ⟨fun e => hc.rot_ne_self h ((symm_apply_eq P.rot).1 e).symm,
      fun e => hc.rot_flip_ne h ((symm_apply_eq P.rot).1 e).symm⟩
  rw [if_pos hp]
  have hC := h.sum_corner d hc.left
  have hC' := h.sum_corner (P.flip d) hc.right
  by_cases hs : P.rot d = P.flip d
  · have := hc.faceWeight_flip h hs
    rw [if_pos hs] at hβ hcard
    rw [if_neg fun q => q.1 (by rw [← hs, symm_apply_apply])]
    omega
  · rw [if_neg hs] at hβ hcard
    have hr : P.rot.symm (P.flip d) ≠ d ∧ P.rot.symm (P.flip d) ≠ P.flip d :=
      ⟨fun e => hs ((symm_apply_eq P.rot).1 e).symm,
        fun e => hc.rot_flip_ne_self h ((symm_apply_eq P.rot).1 e).symm⟩
    rw [if_pos hr]
    omega

/-- The support of the kernel of the contracted map. -/
theorem support_contract (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) {m : G → ℤ}
    (hm : (P.contract η N d).weight m ≠ 0) {y : G}
    (hy : y ∈ (P.contract η N d).inner a b) :
    0 ≤ m y ∧ m y ≤ N ∧ 2 * ∑ z ∈ (P.contract η N d).rot.cycleFinset y, m z =
      (N : ℤ) * ((P.contract η N d).rot.cycleFinset y).card := by
  rw [contract_weight] at hm
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hm
  have hw : P.weight (P.pinch N m d x) ≠ 0 := fun e => hx (by rw [e, mul_zero])
  obtain ⟨hin, h₁, h₂⟩ := (mem_inner_contract h).1 hy
  have hb := h.support _ hw y hin
  rw [pinch_of_ne h₁ h₂] at hb
  refine ⟨hb.1, hb.2.1, ?_⟩
  rcases mem_contract_cases h hc hy with ⟨e, -⟩ | ⟨e, -, e₁, e₂⟩
  · rw [e]
    have hs := sum_joined_erase hc (P.pinch N m d x)
    have hcard := card_joined_erase hc
    have hC := (h.support _ hw d hc.left).2.2
    have hC' := (h.support _ hw (P.flip d) hc.right).2.2
    rw [pinch_self (mem_inner.1 hc.left).1, pinch_flip,
      pinch_sum _ (fun e => (mem_erase.1 (mem_of_mem_erase e)).1 rfl) (notMem_erase _ _)] at hs
    split_ifs at hs hcard
    · rw [← hs] at hC
      rw [← hcard] at hC
      linarith
    · rw [eq_sub_of_add_eq hcard]
      linarith
  · rw [e, ← pinch_sum (P := P) (x := x) _ e₁ e₂]
    exact hb.2.2

/-- Contracting an arc keeps the conditions. -/
theorem contractible_contract (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) :
    (P.contract η N d).Contractible η A N a b S := by
  obtain ⟨hdl, hda, hdb⟩ := mem_inner.1 hc.left
  obtain ⟨hdl', hda', hdb'⟩ := mem_inner.1 hc.right
  have rot_ab : ∀ y e, P.rot y = e → y ≠ d → y ≠ P.flip d → e ≠ d → e ≠ P.flip d →
      (P.contract η N d).rot y = e := by
    intro y e he h₁ h₂ h₃ h₄
    rw [rot_contract_apply h hc h₁ h₂, he, if_neg h₃, if_neg h₄]
  refine
    { flip_flip := fun y => ?_
      rot_of_flip_eq := fun y hy => ?_
      ne := h.ne
      rot_left := rot_ab a b h.rot_left hda.symm hda'.symm hdb.symm hdb'.symm
      rot_right := rot_ab b a h.rot_right hdb.symm hdb'.symm hda.symm hda'.symm
      flip_left := (flip_contract_ne_iff h).2 ⟨h.flip_left, hda.symm, hda'.symm⟩
      flip_right := (flip_contract_ne_iff h).2 ⟨h.flip_right, hdb.symm, hdb'.symm⟩
      exists_inner := ?_
      even_card := fun y hy => ?_
      sum_corner := fun y hy => ?_
      turn_flip := fun y hy => ?_
      connected := fun s hs hlive hrot hflip => ?_
      euler := euler_contract h hc
      face_pos := fun g hg hga hgb => ?_
      face_left := by rw [faceSum_contract h hc ⟨hda.symm, hda'.symm⟩, h.face_left]
      support := fun m hm y hy => support_contract h hc hm hy
      raising := fun y hy => isRaising_contract hη h hc hy
      weight_congr := fun m m' hmm => ?_ }
  · by_cases h₁ : y = d
    · subst h₁
      rw [flip_contract_self, flip_contract_self]
    by_cases h₂ : y = P.flip d
    · subst h₂
      rw [flip_contract_flip h, flip_contract_flip h]
    rw [flip_contract_of_ne h h₁ h₂, flip_contract_of_ne h
      (fun e => h₂ (by rw [← e, h.flip_flip])) fun e => h₁ (P.flip.injective e), h.flip_flip]
  · by_cases h₁ : y = d
    · subst h₁
      exact rot_contract_self hc
    by_cases h₂ : y = P.flip d
    · subst h₂
      exact rot_contract_flip
    rw [flip_contract_of_ne h h₁ h₂] at hy
    exact rot_ab y y (h.rot_of_flip_eq y hy) h₁ h₂ h₁ h₂
  · refine ⟨P.rot (P.flip d), (mem_inner_contract h).2 ⟨?_, hc.rot_flip_ne h,
      hc.rot_flip_ne_self h⟩⟩
    exact h.mem_inner_of_sameCycle hc.right
      (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  · have hin := ((mem_inner_contract h).1 hy).1
    rcases mem_contract_cases h hc hy with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]
      have hcard := card_joined_erase hc
      have hC := h.even_card d hc.left
      have hC' := h.even_card (P.flip d) hc.right
      rw [even_iff_two_dvd] at hC hC' ⊢
      split_ifs at hcard <;> omega
    · rw [e]
      exact h.even_card y hin
  · have hin := ((mem_inner_contract h).1 hy).1
    rcases mem_contract_cases h hc hy with ⟨e, -⟩ | ⟨e, -, e₁, e₂⟩
    · rw [e]
      exact sum_corner_contract h hc
    · rw [e, ← h.sum_corner y hin]
      refine sum_congr rfl fun z hz => ?_
      have hrz : P.rot z ∈ P.rot.cycleFinset y :=
        Perm.mem_cycleFinset.2 (Perm.sameCycle_apply_right.2 (Perm.mem_cycleFinset.1 hz))
      rw [contract_corner, if_neg fun (q : P.rot z = d) => e₁ (q ▸ hrz),
        if_neg fun (q : P.rot z = P.flip d) => e₂ (q ▸ hrz), add_zero, add_zero]
  · obtain ⟨hy₀, h₁, h₂⟩ := (flip_contract_ne_iff h).1 hy
    rw [flip_contract_of_ne h h₁ h₂, contract_turn]
    exact h.turn_flip y hy₀
  · classical
    have hout : ∀ z ∈ s, z ≠ d ∧ z ≠ P.flip d := fun z hz =>
      ((flip_contract_ne_iff h).1 (mem_live.1 (hlive hz))).2
    have hclosed : ∀ z ∈ s, ∀ w, (P.contract η N d).rot.SameCycle z w → w ∈ s := by
      intro z hz w hw
      obtain ⟨n, rfl⟩ := hw.exists_nat_pow_eq
      clear hw
      induction n with
      | zero => exact hz
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact hrot _ ih
    by_cases hQ : ∃ z ∈ s, z ∈ P.joined d
    · obtain ⟨z₀, hz₀, hj⟩ := hQ
      have hnew : ∀ w ∈ P.joined d, w ≠ d → w ≠ P.flip d → w ∈ s := fun w hw h₁ h₂ =>
        hclosed z₀ hz₀ w (by
          rw [← Perm.mem_cycleFinset, cycleFinset_contract_of_mem hc (hout z₀ hz₀) hj]
          exact mem_erase.2 ⟨h₂, mem_erase.2 ⟨h₁, hw⟩⟩)
      have := h.connected (insert d (insert (P.flip d) s)) (insert_nonempty _ _)
        (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
      · simp only [mem_insert] at this
        exact this.resolve_left hda.symm |>.resolve_left hda'.symm
      · simp only [mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · exact mem_live.2 hdl
        · exact mem_live.2 hdl'
        · exact mem_live.2 ((flip_contract_ne_iff h).1 (mem_live.1 (hlive hz))).1
      · simp only [mem_insert] at hz ⊢
        by_cases e₁ : P.rot z = d
        · exact Or.inl e₁
        by_cases e₂ : P.rot z = P.flip d
        · exact Or.inr (Or.inl e₂)
        refine Or.inr (Or.inr ?_)
        rcases hz with rfl | rfl | hz
        · exact hnew _ (mem_joined.2 (Or.inl (Perm.sameCycle_apply_right.2
            (Perm.SameCycle.refl _ _)))) e₁ e₂
        · exact hnew _ (mem_joined.2 (Or.inr (Perm.sameCycle_apply_right.2
            (Perm.SameCycle.refl _ _)))) e₁ e₂
        · have := hrot z hz
          rwa [rot_contract_apply h hc (hout z hz).1 (hout z hz).2, if_neg e₁, if_neg e₂] at this
      · simp only [mem_insert] at hz ⊢
        rcases hz with rfl | rfl | hz
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (h.flip_flip d)
        · have := hflip z hz
          rw [flip_contract_of_ne h (hout z hz).1 (hout z hz).2] at this
          exact Or.inr (Or.inr this)
    · push Not at hQ
      refine h.connected s hs (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
      · exact mem_live.2 ((flip_contract_ne_iff h).1 (mem_live.1 (hlive hz))).1
      · have hnot : ∀ e, P.rot z = e → ¬ e ∈ P.joined d := by
          rintro e rfl he
          exact hQ z hz (mem_joined.2 ((mem_joined.1 he).imp Perm.sameCycle_apply_right.1
            Perm.sameCycle_apply_right.1))
        have := hrot z hz
        rwa [rot_contract_apply h hc (hout z hz).1 (hout z hz).2,
          if_neg fun e => hnot d e (mem_joined.2 (Or.inl (Perm.SameCycle.refl _ _))),
          if_neg fun e => hnot _ e (mem_joined.2 (Or.inr (Perm.SameCycle.refl _ _)))] at this
      · have := hflip z hz
        rwa [flip_contract_of_ne h (hout z hz).1 (hout z hz).2] at this
  · obtain ⟨hg₀, h₁, h₂⟩ := (flip_contract_ne_iff h).1 hg
    rw [faceSum_contract h hc ⟨h₁, h₂⟩]
    have hsame : ∀ e, e ≠ d → e ≠ P.flip d → P.facePerm.SameCycle g e →
        (P.contract η N d).facePerm.SameCycle g e := by
      intro e e₁ e₂ he
      rw [facePerm_contract h hc, Perm.sameCycle_deletePoint_iff _ h₂ e₂,
        Perm.sameCycle_deletePoint_iff _ h₁ e₁]
      exact he
    exact h.face_pos g hg₀ (fun e => hga (hsame a hda.symm hda'.symm e))
      fun e => hgb (hsame b hdb.symm hdb'.symm e)
  · simp only [contract_weight]
    refine sum_congr rfl fun x _ => ?_
    rw [h.weight_congr (P.pinch N m d x) (P.pinch N m' d x) fun y hy => ?_]
    by_cases h₂ : y = P.flip d
    · subst h₂
      rw [pinch_flip, pinch_flip]
    by_cases h₁ : y = d
    · subst h₁
      rw [pinch_self hdl, pinch_self hdl]
    · rw [pinch_of_ne h₁ h₂, pinch_of_ne h₁ h₂]
      exact hmm y ((mem_inner_contract h).2 ⟨hy, h₁, h₂⟩)

/-- Either an arc can be contracted or there is one vertex with two darts. -/
theorem exists_contracts_or (h : P.Contractible η A N a b S) :
    (∃ d, P.Contracts a b d) ∨
      (P.rot (P.flip a) = P.flip b ∧ P.rot (P.flip b) = P.flip a ∧
        P.inner a b = {P.flip a, P.flip b}) := by
  classical
  by_cases hA : ∃ d ∈ P.inner a b, P.flip d ∈ P.inner a b ∧ ¬ P.rot.SameCycle d (P.flip d)
  · obtain ⟨d, h₁, h₂, h₃⟩ := hA
    exact Or.inl ⟨d, h₁, h₂, Or.inl h₃⟩
  push Not at hA
  have hab : P.flip a ≠ b := by
    intro e
    have hba : P.flip b = a := by rw [← e, h.flip_flip]
    have := h.connected (P.inner a b) h.exists_inner
      (fun z hz => mem_live.2 (mem_inner.1 hz).1)
      (fun z hz => h.mem_inner_of_sameCycle hz
        (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)))
      fun z hz => by
        obtain ⟨z₀, za, zb⟩ := mem_inner.1 hz
        exact mem_inner.2 ⟨fun q => z₀ (P.flip.injective q),
          fun q => zb (P.flip.injective (q.trans hba.symm)),
          fun q => za (P.flip.injective (q.trans e.symm))⟩
    exact (mem_inner.1 this).2.1 rfl
  have hba : P.flip b ≠ a := fun e => hab (by rw [← e, h.flip_flip])
  have hfa : P.flip a ∈ P.inner a b :=
    mem_inner.2 ⟨fun q => h.flip_left (P.flip.injective q), h.flip_left, hab⟩
  have hfb : P.flip b ∈ P.inner a b :=
    mem_inner.2 ⟨fun q => h.flip_right (P.flip.injective q), hba, h.flip_right⟩
  set C := P.rot.cycleFinset (P.flip a) with hC
  have hCin : ∀ z ∈ C, z ∈ P.inner a b := fun z hz =>
    h.mem_inner_of_sameCycle hfa (Perm.mem_cycleFinset.1 hz)
  have hstep : ∀ z ∈ P.inner a b, z ≠ P.flip a → z ≠ P.flip b →
      P.flip z ∈ P.inner a b ∧ P.rot.SameCycle z (P.flip z) := by
    intro z hz h₁ h₂
    have : P.flip z ∈ P.inner a b := mem_inner.2 ⟨fun q => (mem_inner.1 hz).1
      (P.flip.injective q), fun q => h₁ (by rw [← q, h.flip_flip]),
      fun q => h₂ (by rw [← q, h.flip_flip])⟩
    exact ⟨this, hA z hz this⟩
  have hfaC : P.flip a ∈ C := Perm.mem_cycleFinset_self _ _
  have hfbC : P.flip b ∈ C := by
    by_contra hn
    have heven := Perm.even_card_of_involutive (f := P.flip) (s := C.erase (P.flip a))
      (fun z _ => h.flip_flip z)
      (fun z hz => (mem_inner.1 (hCin z (mem_of_mem_erase hz))).1) (fun z hz => ?_)
    · have hCeven : Even C.card := h.even_card _ hfa
      have e := card_erase_add_one hfaC
      rw [even_iff_two_dvd] at heven hCeven
      omega
    · obtain ⟨hza, hzC⟩ := mem_erase.1 hz
      obtain ⟨-, hsc⟩ := hstep z (hCin z hzC) hza fun q => hn (q ▸ hzC)
      refine mem_erase.2 ⟨fun q => (mem_inner.1 (hCin z hzC)).2.1 (P.flip.injective q),
        Perm.mem_cycleFinset.2 ((Perm.mem_cycleFinset.1 hzC).trans hsc)⟩
  have hinner : ∀ z ∈ P.inner a b, z ∈ C := by
    by_contra hn
    push Not at hn
    obtain ⟨z₀, hz₀, hz₀'⟩ := hn
    have := h.connected (P.inner a b \ C) ⟨z₀, mem_sdiff.2 ⟨hz₀, hz₀'⟩⟩
      (fun z hz => mem_live.2 (mem_inner.1 (mem_sdiff.1 hz).1).1)
      (fun z hz => by
        obtain ⟨hz₁, hz₂⟩ := mem_sdiff.1 hz
        refine mem_sdiff.2 ⟨h.mem_inner_of_sameCycle hz₁
          (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)), fun q => hz₂ ?_⟩
        exact Perm.mem_cycleFinset.2 (Perm.sameCycle_apply_right.1 (Perm.mem_cycleFinset.1 q)))
      fun z hz => by
        obtain ⟨hz₁, hz₂⟩ := mem_sdiff.1 hz
        obtain ⟨h₁, h₂⟩ := hstep z hz₁ (fun q => hz₂ (q ▸ hfaC)) fun q => hz₂ (q ▸ hfbC)
        exact mem_sdiff.2 ⟨h₁, fun q => hz₂ (Perm.mem_cycleFinset.2
          ((Perm.mem_cycleFinset.1 q).trans h₂.symm))⟩
    exact (mem_inner.1 (mem_sdiff.1 this).1).2.1 rfl
  by_cases hloop : ∃ y, P.flip y ≠ y ∧ P.facePerm y = y
  · obtain ⟨y, hy₀, hy⟩ := hloop
    rw [facePerm, Perm.mul_apply] at hy
    have hya : y ≠ a := fun e => hab (P.rot.injective (by rw [h.rot_right, ← e, hy]))
    have hyb : y ≠ b := fun e => hba (P.rot.injective (by rw [h.rot_left, ← e, hy]))
    have hfya : P.flip y ≠ a := fun e => hyb (by rw [← hy, e, h.rot_left])
    have hfyb : P.flip y ≠ b := fun e => hya (by rw [← hy, e, h.rot_right])
    exact Or.inl ⟨P.flip y, mem_inner.2 ⟨fun q => hy₀ (P.flip.injective q), hfya, hfyb⟩,
      by rw [h.flip_flip]; exact mem_inner.2 ⟨hy₀, hya, hyb⟩,
      Or.inr (by rw [h.flip_flip]; exact hy)⟩
  push Not at hloop
  -- the vertices are counted
  let T : Finset G := insert a (insert (P.flip a) (univ.filter fun y => P.flip y = y))
  let lab : G → G := fun y => if P.flip y = y then y else if y = a ∨ y = b then a else P.flip a
  have hlab : ∀ y z, P.rot.SameCycle y z ↔ lab y = lab z := by
    intro y z
    have hcls : ∀ y, P.rot.SameCycle y (lab y) := by
      intro y
      simp only [lab]
      split_ifs with h₁ h₂
      · exact Perm.SameCycle.refl _ _
      · exact (h.sameCycle_left.2 h₂).symm
      · rw [not_or] at h₂
        exact (Perm.mem_cycleFinset.1 (hinner y (mem_inner.2 ⟨h₁, h₂.1, h₂.2⟩))).symm
    refine ⟨fun hyz => ?_, fun e => (hcls y).trans (e ▸ (hcls z).symm)⟩
    have key : P.rot.SameCycle (lab y) (lab z) := (hcls y).symm.trans (hyz.trans (hcls z))
    have mem : ∀ y, lab y = a ∨ lab y = P.flip a ∨ P.flip (lab y) = lab y := by
      intro y
      simp only [lab]
      split_ifs with h₁ h₂ <;> simp_all
    have fix : ∀ u v, P.rot.SameCycle u v → P.flip u = u → u = v := fun u v huv hu =>
      huv.eq_of_left (h.rot_of_flip_eq u hu)
    have cross : ¬ P.rot.SameCycle a (P.flip a) := fun e => by
      rcases h.sameCycle_left.1 e with q | q
      · exact h.flip_left q
      · exact hab q
    rcases mem y with e₁ | e₁ | e₁
    · rcases mem z with e₂ | e₂ | e₂
      · rw [e₁, e₂]
      · exact absurd (by rwa [e₁, e₂] at key) cross
      · exact (fix _ _ key.symm e₂).symm
    · rcases mem z with e₂ | e₂ | e₂
      · rw [e₁, e₂] at key
        exact absurd key.symm cross
      · rw [e₁, e₂]
      · exact (fix _ _ key.symm e₂).symm
    · exact fix _ _ key e₁
  have hV : Nat.card (Quotient (Perm.SameCycle.setoid P.rot)) =
      2 + (univ.filter fun y => P.flip y = y).card := by
    have hbij : Nat.card (Quotient (Perm.SameCycle.setoid P.rot)) = Nat.card T := by
      have hmemT : ∀ y, lab y ∈ T := by
        intro y
        simp only [lab, T]
        split_ifs <;> simp_all
      refine Nat.card_eq_of_bijective (Quotient.lift (fun y => (⟨lab y, hmemT y⟩ : T))
        fun y z hyz => Subtype.ext ((hlab y z).1 hyz)) ⟨?_, ?_⟩
      · intro p q
        induction p using Quotient.inductionOn with
        | h y =>
          induction q using Quotient.inductionOn with
          | h z =>
            intro e
            exact Quotient.sound ((hlab y z).2 (congrArg Subtype.val e))
      · rintro ⟨t, ht⟩
        refine ⟨Quotient.mk _ t, Subtype.ext ?_⟩
        simp only [T, mem_insert, mem_filter] at ht
        simp only [Quotient.lift_mk, lab]
        rcases ht with rfl | rfl | ⟨-, ht⟩
        · rw [if_neg h.flip_left, if_pos (Or.inl rfl)]
        · rw [if_neg (mem_inner.1 hfa).1, if_neg (not_or.2 ⟨h.flip_left, hab⟩)]
        · rw [if_pos ht]
    rw [hbij, Nat.card_eq_fintype_card, Fintype.card_coe,
      card_insert_of_notMem (by simp [h.flip_left, h.flip_left.symm]),
      card_insert_of_notMem (by simp [(mem_inner.1 hfa).1])]
    omega
  have htwo : ∀ y, P.flip y ≠ y → P.facePerm (P.facePerm y) = y := by
    by_contra hn
    push Not at hn
    obtain ⟨y₀, hy₀, hy₀'⟩ := hn
    let _ : Fintype (Quotient (Perm.SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
    have hdead : (univ.filter fun y => P.flip y = y).card + P.live.card = Fintype.card G := by
      rw [← card_univ, live, card_filter_add_card_filter_not]
    set π : G → Quotient (Perm.SameCycle.setoid P.facePerm) := Quotient.mk _ with hπ
    have hfib := card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ)
      fun y _ => mem_univ _
    have hfib' := card_eq_sum_card_fiberwise (f := π) (s := univ.filter fun y => P.flip y = y)
      (t := univ) fun y _ => mem_univ _
    have hφ : ∀ y, π (P.facePerm y) = π y := fun y => Quotient.sound
      (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))
    have hge : ∀ y, 2 + (if π y = π y₀ then 1 else 0) ≤
        (univ.filter fun z => π z = π y).card +
          ((univ.filter fun z => P.flip z = z).filter fun z => π z = π y).card := by
      intro y
      by_cases hy : P.flip y = y
      · have hne : π y ≠ π y₀ := fun e => by
          have hsc : P.facePerm.SameCycle y y₀ := Quotient.exact e
          have hfix : P.facePerm y = y := by
            rw [facePerm, Perm.mul_apply, hy, h.rot_of_flip_eq y hy]
          exact hy₀ (hsc.eq_of_left hfix ▸ hy)
        rw [if_neg hne]
        have e₁ : 1 ≤ (univ.filter fun z => π z = π y).card := card_pos.2 ⟨y, by simp⟩
        have e₂ : 1 ≤ ((univ.filter fun z => P.flip z = z).filter fun z => π z = π y).card :=
          card_pos.2 ⟨y, by simp [hy]⟩
        omega
      · by_cases hc₀ : π y = π y₀
        · rw [if_pos hc₀]
          have hsub : ({y₀, P.facePerm y₀, P.facePerm (P.facePerm y₀)} : Finset G) ⊆
              univ.filter fun z => π z = π y := by
            simp [subset_iff, hφ, hc₀]
          have h3 : ({y₀, P.facePerm y₀, P.facePerm (P.facePerm y₀)} : Finset G).card = 3 := by
            have n₁ : P.facePerm y₀ ≠ y₀ := hloop y₀ hy₀
            rw [card_insert_of_notMem (by simp [n₁.symm, Ne.symm hy₀']),
              card_insert_of_notMem (by simp [n₁.symm]),
              card_singleton]
          have := card_le_card hsub
          omega
        · rw [if_neg hc₀]
          have hsub : ({y, P.facePerm y} : Finset G) ⊆ univ.filter fun z => π z = π y := by
            simp [subset_iff, hφ]
          have h2 : ({y, P.facePerm y} : Finset G).card = 2 :=
            card_pair (hloop y hy).symm
          have := card_le_card hsub
          omega
    have hsum : ∑ q, (2 + if q = π y₀ then 1 else 0) ≤
        Fintype.card G + (univ.filter fun y => P.flip y = y).card := by
      rw [← card_univ (α := G), hfib, hfib', ← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      exact hge y
    rw [sum_add_distrib, sum_ite_eq', sum_const, card_univ, smul_eq_mul,
      if_pos (mem_univ _)] at hsum
    have he := h.euler
    rw [hV, Nat.card_eq_fintype_card (α := Quotient (Perm.SameCycle.setoid P.facePerm))] at he
    omega
  have ea : P.rot (P.flip a) = P.flip b := by
    have := htwo a h.flip_left
    rw [facePerm, Perm.mul_apply, Perm.mul_apply] at this
    have e : P.flip (P.rot (P.flip a)) = b := P.rot.injective (this.trans h.rot_right.symm)
    rw [← e, h.flip_flip]
  have eb : P.rot (P.flip b) = P.flip a := by
    have := htwo b h.flip_right
    rw [facePerm, Perm.mul_apply, Perm.mul_apply] at this
    have e : P.flip (P.rot (P.flip b)) = a := P.rot.injective (this.trans h.rot_left.symm)
    rw [← e, h.flip_flip]
  refine Or.inr ⟨ea, eb, ?_⟩
  ext z
  simp only [mem_insert, mem_singleton]
  refine ⟨fun hz => ?_, fun hz => hz.elim (· ▸ hfa) (· ▸ hfb)⟩
  obtain ⟨n, rfl⟩ := (Perm.mem_cycleFinset.1 (hinner z hz)).exists_nat_pow_eq
  clear hz
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with q | q
    · exact Or.inr (by rw [q, ea])
    · exact Or.inl (by rw [q, eb])

/-- The state sum of a map with one vertex of two darts next to the cut. -/
theorem stateSum_eq_of_two (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hf : ∀ i : ℤ, 1 ≤ i → i ≤ N → IsUnit (raisingFactor A N i))
    (h : P.Contractible η A N a b S) (e₁ : P.rot (P.flip a) = P.flip b)
    (e₂ : P.rot (P.flip b) = P.flip a) (hin : P.inner a b = {P.flip a, P.flip b}) {x : ℕ}
    (hx : x ≤ N) :
    P.stateSum η N a x =
      ((η ^ (2 * (P.corner b - S) * x) : Rˣ) : R) * P.stateSum η N a 0 := by
  classical
  have hfa : P.flip a ∈ P.inner a b := by rw [hin]; simp
  have hfb : P.flip b ∈ P.inner a b := by rw [hin]; simp
  obtain ⟨ha₀, ha₁, ha₂⟩ := mem_inner.1 hfa
  obtain ⟨hb₀, hb₁, hb₂⟩ := mem_inner.1 hfb
  have hne : P.flip a ≠ P.flip b := fun e => h.ne (P.flip.injective e)
  have hC : P.rot.cycleFinset (P.flip a) = {P.flip a, P.flip b} := by
    refine Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
    · rw [← hin]
      exact h.mem_inner_of_sameCycle hfa (Perm.mem_cycleFinset.1 hz)
    · simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Perm.mem_cycleFinset_self _ _
      · rw [Perm.mem_cycleFinset, ← e₁]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hcard : (P.rot.cycleFinset (P.flip a)).card = 2 := by rw [hC, card_pair hne]
  set single : ℤ → G → ℤ := fun t y => if y = a then t else if y = b then (N : ℤ) - t
    else if y = P.flip a then (N : ℤ) - t else if y = P.flip b then t else 0 with hsingle
  have sa : ∀ t, single t a = t := fun t => by simp [hsingle]
  have sb : ∀ t, single t b = N - t := fun t => by simp [hsingle, h.ne.symm]
  have sfa : ∀ t, single t (P.flip a) = N - t := fun t => by simp [hsingle, ha₁, ha₂]
  have sfb : ∀ t, single t (P.flip b) = t := fun t => by simp [hsingle, hb₁, hb₂, hne.symm]
  have hlive : P.live = {a, b, P.flip a, P.flip b} := by
    ext y
    simp only [mem_live, mem_insert, mem_singleton]
    constructor
    · intro hy
      by_cases ya : y = a
      · exact Or.inl ya
      by_cases yb : y = b
      · exact Or.inr (Or.inl yb)
      have := mem_inner.2 (⟨hy, ya, yb⟩ : P.flip y ≠ y ∧ y ≠ a ∧ y ≠ b)
      rw [hin] at this
      simp only [mem_insert, mem_singleton] at this
      exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl | rfl)
      exacts [h.flip_left, h.flip_right, ha₀, hb₀]
  have hta : P.turn (P.flip a) = -P.turn a := h.turn_flip a h.flip_left
  have htb : P.turn (P.flip b) = -P.turn b := h.turn_flip b h.flip_right
  have hS : S = P.corner (P.flip a) - P.turn a + P.corner b + P.turn b := by
    have f₁ : P.facePerm a = P.flip b := e₁
    have f₂ : P.facePerm (P.flip b) = a := by
      rw [facePerm, Perm.mul_apply, h.flip_flip, h.rot_right]
    have hcyc : P.facePerm.cycleFinset a = {a, P.flip b} := by
      refine Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
      · obtain ⟨n, rfl⟩ := (Perm.mem_cycleFinset.1 hz).exists_nat_pow_eq
        clear hz
        induction n with
        | zero => exact mem_insert_self _ _
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply]
          simp only [mem_insert, mem_singleton] at ih ⊢
          rcases ih with q | q <;> rw [q]
          · exact Or.inr f₁
          · exact Or.inl f₂
      · simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Perm.mem_cycleFinset_self _ _
        · rw [Perm.mem_cycleFinset, ← f₁]
          exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    rw [← h.face_left, faceSum, hcyc, sum_pair hb₁.symm, faceWeight, faceWeight, h.flip_flip,
      htb]
    ring
  have hstate : ∀ t : ℤ, 0 ≤ t → t ≤ N → P.stateSum η N a t =
      ((η ^ (2 * (P.turn a - P.turn b) * t + (P.turn b - P.turn a) * N) : Rˣ) : R) *
        P.weight (single t) := by
    intro t ht₀ ht₁
    have huniq : ∀ m ∈ P.values N a t, P.weight m ≠ 0 → m = single t := by
      intro m hm hw
      simp only [values, mem_filter] at hm
      obtain ⟨-, h0, hcompl, hma⟩ := hm
      have hsupp := (h.support m hw _ hfa).2.2
      rw [hcard, hC, sum_pair hne, hcompl a h.flip_left, hma] at hsupp
      have hmfb : m (P.flip b) = t := by
        push_cast at hsupp
        linarith
      funext y
      by_cases ya : y = a
      · rw [ya, sa, hma]
      by_cases yb : y = b
      · rw [yb, sb]
        have := hcompl b h.flip_right
        linarith
      by_cases yfa : y = P.flip a
      · rw [yfa, sfa, hcompl a h.flip_left, hma]
      by_cases yfb : y = P.flip b
      · rw [yfb, sfb, hmfb]
      · have hy : P.flip y = y := by
          by_contra hy
          have : y ∈ P.live := mem_live.2 hy
          rw [hlive] at this
          simp [ya, yb, yfa, yfb] at this
        rw [h0 y hy]
        simp [hsingle, ya, yb, yfa, yfb]
    have hmem : single t ∈ P.values N a t := by
      simp only [values, mem_filter, Fintype.mem_piFinset, mem_Icc]
      refine ⟨fun y => ?_, fun y hy => ?_, fun y hy => ?_, sa t⟩
      · simp only [hsingle]
        split_ifs <;> omega
      · have : y ∉ P.live := fun q => mem_live.1 q hy
        rw [hlive] at this
        simp only [mem_insert, mem_singleton, not_or] at this
        simp [hsingle, this]
      · have hy' : y ∈ P.live := mem_live.2 hy
        rw [hlive] at hy'
        simp only [mem_insert, mem_singleton] at hy'
        rcases hy' with rfl | rfl | rfl | rfl <;>
          simp only [h.flip_flip, sa, sb, sfa, sfb] <;> ring
    rw [stateSum, sum_eq_single (single t) (fun m hm hne' => ?_) fun hn => absurd hmem hn]
    · congr 3
      rw [hlive, sum_insert (by simp [h.ne, ha₁.symm, hb₁.symm]),
        sum_insert (by simp [ha₂.symm, hb₂.symm]), sum_pair hne, sa, sb, sfa, sfb, hta, htb]
      ring
    · by_contra hz
      exact hne' (huniq m hm fun q => hz (by rw [q, mul_zero]))
  have hrec : ∀ t : ℤ, 1 ≤ t → t ≤ N → P.weight (single t) =
      ((η ^ (-2 * P.corner (P.flip a)) : Rˣ) : R) * P.weight (single (t - 1)) := by
    intro t ht₀ ht₁
    set m := Function.update (single t) (P.flip a) ((N : ℤ) - t + 1) with hm
    have mfa : m (P.flip a) = N - t + 1 := by simp [hm]
    have mfb : m (P.flip b) = t := by simp [hm, hne.symm, sfb]
    set ρ : R := (raisingRatio η A N (P.corner (P.flip a)) (m (P.flip a)) : R) with hρ
    set c : G → R := fun z => if z = P.flip a then 1 else ρ with hc
    have hsum : 2 * ∑ z ∈ P.rot.cycleFinset (P.flip a), m z =
        (N : ℤ) * (P.rot.cycleFinset (P.flip a)).card + 2 := by
      rw [hcard, hC, sum_pair hne, mfa, mfb]
      push_cast
      ring
    have hrel : ∀ z, P.rot.SameCycle (P.flip a) z →
        c (P.rot z) = (raisingRatio η A N (P.corner z) (m z) : R) * c z := by
      intro z hz
      have hzC : z ∈ P.rot.cycleFinset (P.flip a) := Perm.mem_cycleFinset.2 hz
      rw [hC] at hzC
      simp only [mem_insert, mem_singleton] at hzC
      have hfst : c (P.rot (P.flip a)) =
          (raisingRatio η A N (P.corner (P.flip a)) (m (P.flip a)) : R) * c (P.flip a) := by
        simp [e₁, hc, hne.symm, hρ]
      rcases hzC with rfl | rfl
      · exact hfst
      · have hcy : P.rot.cycleFinset (P.flip b) = P.rot.cycleFinset (P.flip a) :=
          Perm.cycleFinset_congr hz.symm
        refine step_of_others hη P.rot P.corner m c (P.flip b)
          (h.sum_corner _ hfb) (hcy ▸ hsum) fun w hw hwne => ?_
        have : w ∈ P.rot.cycleFinset (P.flip b) := Perm.mem_cycleFinset.2 hw
        rw [hcy, hC] at this
        simp only [mem_insert, mem_singleton] at this
        obtain rfl := this.resolve_right hwne
        exact hfst
    have E := h.raising _ hfa m c hsum hrel
    rw [hC, sum_pair hne, mfa, mfb] at E
    have w₁ : P.weight (lower m (P.flip a)) = P.weight (single t) :=
      h.weight_congr _ _ fun y hy => by
        rw [hin] at hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · simp [lower, mfa, sfa]
        · simp [lower, hne.symm, mfb, sfb]
    have w₂ : P.weight (lower m (P.flip b)) = P.weight (single (t - 1)) :=
      h.weight_congr _ _ fun y hy => by
        rw [hin] at hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · simp [lower, hne, mfa, sfa]
          ring
        · simp [lower, mfb, sfb]
    rw [w₁, w₂] at E
    simp only [hc, hne.symm, ↓reduceIte, one_mul, hρ, mfa] at E
    have key : ((raisingRatio η A N (P.corner (P.flip a)) ((N : ℤ) - t + 1) : Rˣ) : R) *
        raisingFactor A N t = -(((η ^ (-2 * P.corner (P.flip a)) : Rˣ) : R) *
          raisingFactor A N ((N : ℤ) - t + 1)) := by
      rw [raisingFactor_reflect A N t, ← mul_assoc, ← Units.val_mul, raisingRatio, mul_assoc,
        ← zpow_add, show (4 : ℤ) - 2 * P.corner (P.flip a) = 4 + -2 * P.corner (P.flip a) by ring,
        zpow_add, show 2 * ((N : ℤ) - 2 * (N - t + 1)) + 2 * ((N : ℤ) - 2 * t + 1) = -2 by ring]
      push_cast
      rw [zpow_four_eq hη]
      have : ((A ^ (2 : ℤ) : Rˣ) : R) * ((A ^ (-2 : ℤ) : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, ← zpow_add]
        simp
      linear_combination -((η ^ (-2 * P.corner (P.flip a)) : Rˣ) : R) *
        raisingFactor A N ((N : ℤ) - t + 1) * this
    have hu := hf ((N : ℤ) - t + 1) (by omega) (by omega)
    refine hu.mul_left_cancel ?_
    linear_combination E - P.weight (single (t - 1)) * key
  have hclosed : ∀ k : ℕ, k ≤ N → P.weight (single k) =
      ((η ^ (-2 * P.corner (P.flip a) * k) : Rˣ) : R) * P.weight (single 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hrec (k + 1 : ℕ) (by omega) (by omega),
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ih (by omega), ← mul_assoc,
        ← Units.val_mul, ← zpow_add]
      congr 3
      push_cast
      ring
  rw [hstate x (by omega) (by omega), hstate 0 le_rfl (by omega), hclosed x hx, ← mul_assoc,
    ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  congr 3
  rw [hS]
  ring

/-- **An open state sum on a plane map is a multiple of a single arc.** -/
theorem stateSum_eq (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hf : ∀ i : ℤ, 1 ≤ i → i ≤ N → IsUnit (raisingFactor A N i))
    (h : P.Contractible η A N a b S) {x : ℕ} (hx : x ≤ N) :
    P.stateSum η N a x =
      ((η ^ (2 * (P.corner b - S) * x) : Rˣ) : R) * P.stateSum η N a 0 := by
  induction hn : P.live.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    rcases exists_contracts_or h with ⟨d, hc⟩ | ⟨e₁, e₂, hin⟩
    · have hlt : (P.contract η N d).live.card < n := by
        rw [live_contract h, ← hn]
        exact lt_of_le_of_lt (card_erase_le)
          (card_erase_lt_of_mem (mem_live.2 (mem_inner.1 hc.left).1))
      have key := ih _ hlt (contractible_contract hη h hc) rfl
      have hb : (P.contract η N d).corner b = P.corner b := by
        rw [contract_corner, h.rot_right, if_neg (mem_inner.1 hc.left).2.1.symm,
          if_neg (mem_inner.1 hc.right).2.1.symm, add_zero, add_zero]
      rwa [stateSum_contract h hc.left hc.right, stateSum_contract h hc.left hc.right, hb] at key
    · exact stateSum_eq_of_two hη hf h e₁ e₂ hin hx

end ContractionState

end ColoredJones.Tail
