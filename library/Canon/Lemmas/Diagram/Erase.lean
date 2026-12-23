/-
Erasing crossings of a link diagram and the circles of its states.
-/
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.StateCircles.Basic
import Canon.Lemmas.LinkPoly.Contraction
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Erasing crossings and counting circles

`Diagram.PD.Erases` describes a diagram `D` obtained from a diagram `D'` by pulling the strands
straight through some crossings.  This file computes the circles of the states of `D` on the
diagram `D'`: they are the closed curves of `D'` in which the erased crossings are not smoothed
but passed straight through.

* `Diagram.detach_partner_right`: a value of a pairing with a pair cut out.
* `StateCircles.numCircles_detach`: cutting out a pair that the smoothing joins splits off one
  closed curve, unless the pair was an arc already.
* `Diagram.PD.passThrough`: a smoothing changed so as to pass straight through given crossings.
* `Diagram.PD.numCircles_straightened`: the closed curves after pulling strands straight.
* `Diagram.PD.ErasesVia.numCircles_eq`, `Diagram.PD.Erases.exists_numCircles_eq`: the circles of
  a state of the smaller diagram.
-/

namespace Diagram

section Detach

variable {H : Type*} [DecidableEq H] {e : H → H} {a b : H}

/-- After cutting out the pair `a`, `b`, the former partner of `b` is joined to the former
partner of `a`. -/
theorem detach_partner_right (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (hab : a ≠ b) :
    detach e a b (e b) = e a := by
  have h1 : e a ≠ e b := fun h => hab (by rw [← he a, h, he])
  unfold detach
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hne a) h1]

end Detach

end Diagram

namespace StateCircles

open Diagram

variable {H : Type*} [DecidableEq H]

/-- **Cutting out a pair.**  Let `e` be the arcs and `τ` the smoothing of a system of darts, and
let `τ` join `a` to `b`.  Cutting the pair `a`, `b` out of `e` splits off the closed curve that
consists of `a` and `b` alone, so there is one closed curve more, unless `a` and `b` were already
joined by an arc. -/
theorem numCircles_detach [Finite H] {e τ : H → H} (he : ∀ x, e (e x) = x)
    (hne : ∀ x, e x ≠ x) (hτ : ∀ x, τ (τ x) = x) {a b : H} (hab : a ≠ b) (hτa : τ a = b) :
    numCircles (detach e a b) τ = numCircles e τ + if e a = b then 0 else 1 := by
  by_cases h : e a = b
  · rw [detach_of_eq he h, if_pos h, Nat.add_zero]
  rw [if_neg h]
  have hτb : τ b = a := by rw [← hτa, hτ]
  have hpq : e a ≠ e b := fun h' => hab (by rw [← he a, h', he])
  have hqa : e b ≠ a := fun h' => h (by rw [← h', he])
  have hL : detach e a b a = b := detach_left he hne hab
  have hR : detach e a b b = a := detach_right hne hab
  have hP : detach e a b (e a) = e b := detach_partner he hne hab
  have hQ : detach e a b (e b) = e a := detach_partner_right he hne hab
  have hO : ∀ d, d ≠ a → d ≠ b → d ≠ e a → d ≠ e b → detach e a b d = e d :=
    fun d h1 h2 h3 h4 => detach_of_ne he h1 h2 h3 h4
  set e' := detach e a b with he'
  -- the old curves are the new ones with the split curve joined back
  have key : circleSetoid e τ = circleSetoid e' τ ⊔ Setoid.ofPair a (e a) := by
    have hle : circleSetoid e' τ ≤ circleSetoid e' τ ⊔ Setoid.ofPair a (e a) := le_sup_left
    have hpair : (circleSetoid e' τ ⊔ Setoid.ofPair a (e a)) a (e a) :=
      (le_sup_right : Setoid.ofPair a (e a) ≤ _) (Setoid.ofPair_rel _ _)
    apply le_antisymm
    · refine circleSetoid_le (fun x => ?_) (fun x => hle (circleSetoid_right e' τ x))
      by_cases h1 : x = a
      · rw [h1]; exact hpair
      by_cases h2 : x = b
      · rw [h2]
        have s1 : (circleSetoid e' τ ⊔ Setoid.ofPair a (e a)) b a := by
          have := hle (circleSetoid_left e' τ b)
          rwa [hR] at this
        have s2 : (circleSetoid e' τ ⊔ Setoid.ofPair a (e a)) (e a) (e b) := by
          have := hle (circleSetoid_left e' τ (e a))
          rwa [hP] at this
        exact Setoid.trans' _ s1 (Setoid.trans' _ hpair s2)
      by_cases h3 : x = e a
      · rw [h3, he]; exact Setoid.symm' _ hpair
      by_cases h4 : x = e b
      · rw [h4, he]
        have s1 : (circleSetoid e' τ ⊔ Setoid.ofPair a (e a)) b a := by
          have := hle (circleSetoid_left e' τ b)
          rwa [hR] at this
        have s2 : (circleSetoid e' τ ⊔ Setoid.ofPair a (e a)) (e a) (e b) := by
          have := hle (circleSetoid_left e' τ (e a))
          rwa [hP] at this
        exact Setoid.symm' _ (Setoid.trans' _ s1 (Setoid.trans' _ hpair s2))
      · have := hle (circleSetoid_left e' τ x)
        rwa [hO x h1 h2 h3 h4] at this
    · have sab : circleSetoid e τ a b := by
        have := circleSetoid_right e τ a
        rwa [hτa] at this
      have spq : circleSetoid e τ (e a) (e b) :=
        Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left e τ a))
          (Setoid.trans' _ sab (circleSetoid_left e τ b))
      refine sup_le (circleSetoid_le (fun x => ?_) (fun x => circleSetoid_right e τ x)) ?_
      · by_cases h1 : x = a
        · rw [h1, hL]; exact sab
        by_cases h2 : x = b
        · rw [h2, hR]; exact Setoid.symm' _ sab
        by_cases h3 : x = e a
        · rw [h3, hP]; exact spq
        by_cases h4 : x = e b
        · rw [h4, hQ]; exact Setoid.symm' _ spq
        · rw [hO x h1 h2 h3 h4]; exact circleSetoid_left e τ x
      · refine Setoid.eqvGen_le ?_
        rintro x y ⟨rfl, rfl⟩
        exact circleSetoid_left e τ x
  -- the split curve consists of `a` and `b` alone
  have hsep : ¬ circleSetoid e' τ a (e a) := by
    intro hrel
    have hinv : circleSetoid e' τ ≤ Setoid.ker fun x => decide (x = a ∨ x = b) := by
      refine circleSetoid_le (fun x => ?_) (fun x => ?_)
      · show decide (x = a ∨ x = b) = decide (e' x = a ∨ e' x = b)
        by_cases h1 : x = a
        · simp [h1, hL]
        by_cases h2 : x = b
        · simp [h2, hR]
        have h3 : e' x ≠ a := fun h' => h2 (by rw [← detach_involutive he a b x, ← he', h', hL])
        have h4 : e' x ≠ b := fun h' => h1 (by rw [← detach_involutive he a b x, ← he', h', hR])
        simp [h1, h2, h3, h4]
      · show decide (x = a ∨ x = b) = decide (τ x = a ∨ τ x = b)
        by_cases h1 : x = a
        · simp [h1, hτa]
        by_cases h2 : x = b
        · simp [h2, hτb]
        have h3 : τ x ≠ a := fun h' => h2 (by rw [← hτ x, h', hτa])
        have h4 : τ x ≠ b := fun h' => h1 (by rw [← hτ x, h', hτb])
        simp [h1, h2, h3, h4]
    have := hinv hrel
    simp only [Setoid.ker_def, true_or, decide_true] at this
    have := of_decide_eq_true this.symm
    rcases this with h1 | h1
    · exact hne a h1
    · exact h h1
  have hcard := Setoid.card_quotient_sup_ofPair_of_not_rel (circleSetoid e' τ) hsep
  unfold numCircles
  rw [key]
  exact hcard.symm

end StateCircles

namespace Diagram

namespace PD

open StateCircles

variable (D : PD)

/-- Two darts at one crossing with different labels are different. -/
theorem mk_ne_mk_of_ne {D : PD} (c : D.Crossing) {i j : ZMod 4} (h : i ≠ j) :
    ((c, i) : D.Dart) ≠ (c, j) := fun h' => h (congrArg Prod.snd h')

/-- Pulling strands straight keeps the arcs an involution. -/
theorem straightened_straightened (cs : List D.Crossing) (d : D.Dart) :
    D.straightened cs (D.straightened cs d) = d := by
  induction cs generalizing d with
  | nil => exact D.edge_edge d
  | cons c cs ih =>
    exact detach_involutive (detach_involutive ih _ _) _ _ d

/-- After pulling strands straight no dart is joined to itself. -/
theorem straightened_ne (cs : List D.Crossing) (d : D.Dart) : D.straightened cs d ≠ d := by
  induction cs generalizing d with
  | nil => exact D.edge_ne d
  | cons c cs ih =>
    exact detach_ne (fun x => detach_ne ih _ _ x) _ _ d

/-- After the strands through the crossings of a list are pulled straight, the two ends of each
strand at such a crossing are joined to each other. -/
theorem straightened_of_mem {cs : List D.Crossing} {c : D.Crossing} (hc : c ∈ cs) (i : ZMod 4) :
    D.straightened cs (c, i) = (c, i + 2) := by
  induction cs with
  | nil => exact absurd hc (by simp)
  | cons c₀ cs ih =>
    have he := D.straightened_straightened cs
    have hne := D.straightened_ne cs
    have h02 : ((c₀, 0) : D.Dart) ≠ (c₀, 2) := mk_ne_mk_of_ne c₀ (by decide)
    have h13 : ((c₀, 1) : D.Dart) ≠ (c₀, 3) := mk_ne_mk_of_ne c₀ (by decide)
    have he₁ : ∀ x, detach (D.straightened cs) (c₀, 0) (c₀, 2)
        (detach (D.straightened cs) (c₀, 0) (c₀, 2) x) = x := fun x => detach_involutive he _ _ x
    have hne₁ : ∀ x, detach (D.straightened cs) (c₀, 0) (c₀, 2) x ≠ x :=
      fun x => detach_ne hne _ _ x
    have hL₁ : detach (D.straightened cs) (c₀, 0) (c₀, 2) (c₀, 0) = (c₀, 2) :=
      detach_left he hne h02
    have hR₁ : detach (D.straightened cs) (c₀, 0) (c₀, 2) (c₀, 2) = (c₀, 0) :=
      detach_right hne h02
    show detach (detach (D.straightened cs) (c₀, 0) (c₀, 2)) (c₀, 1) (c₀, 3) (c, i) = (c, i + 2)
    by_cases hcc : c = c₀
    · subst hcc
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
        (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i
      rcases hi with rfl | rfl | rfl | rfl
      · exact detach_of_pair he₁ hL₁ (mk_ne_mk_of_ne c (by decide))
          (mk_ne_mk_of_ne c (by decide)) (mk_ne_mk_of_ne c (by decide))
          (mk_ne_mk_of_ne c (by decide))
      · exact detach_left he₁ hne₁ h13
      · exact detach_of_pair he₁ hR₁ (mk_ne_mk_of_ne c (by decide))
          (mk_ne_mk_of_ne c (by decide)) (mk_ne_mk_of_ne c (by decide))
          (mk_ne_mk_of_ne c (by decide))
      · exact detach_right hne₁ h13
    · have hc' : c ∈ cs := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h hcc
        · exact h
      have hx : ∀ (m k : ZMod 4), ((c, m) : D.Dart) ≠ (c₀, k) :=
        fun m k h => hcc (congrArg Prod.fst h)
      have h1 : detach (D.straightened cs) (c₀, 0) (c₀, 2) (c, i) = (c, i + 2) :=
        detach_of_pair he (ih hc') (hx _ _) (hx _ _) (hx _ _) (hx _ _)
      exact detach_of_pair he₁ h1 (hx _ _) (hx _ _) (hx _ _) (hx _ _)

/-- A smoothing changed so as to pass straight through the crossings of the list `cs`: at these
crossings each dart is joined to the opposite dart, at the other crossings nothing changes. -/
def passThrough (cs : List D.Crossing) (t : D.Dart → D.Dart) : D.Dart → D.Dart :=
  fun d => if d.1 ∈ cs then D.opp d else t d

theorem passThrough_of_mem {cs : List D.Crossing} (t : D.Dart → D.Dart) {d : D.Dart}
    (hd : d.1 ∈ cs) : D.passThrough cs t d = D.opp d := if_pos hd

theorem passThrough_of_notMem {cs : List D.Crossing} (t : D.Dart → D.Dart) {d : D.Dart}
    (hd : d.1 ∉ cs) : D.passThrough cs t d = t d := if_neg hd

/-- Passing straight through some crossings of a smoothing gives an involution again. -/
theorem passThrough_passThrough (cs : List D.Crossing) (s : D.State) (d : D.Dart) :
    D.passThrough cs (D.smooth s) (D.passThrough cs (D.smooth s) d) = d := by
  by_cases hd : d.1 ∈ cs
  · rw [D.passThrough_of_mem _ hd, D.passThrough_of_mem _ (show (D.opp d).1 ∈ cs from hd)]
    exact D.opp_opp d
  · have h1 : (D.smooth s d).1 ∉ cs := by rw [D.smooth_fst]; exact hd
    rw [D.passThrough_of_notMem _ hd, D.passThrough_of_notMem _ h1]
    exact D.smooth_involutive s d

/-- **Pulling strands straight.**  Let `t` be an involution of the darts that passes straight
through the crossings of the list `cs`.  Pulling the strands straight through these crossings
cuts off two closed curves at each of them, except for the strands that were closed already. -/
theorem numCircles_straightened (cs : List D.Crossing) (t : D.Dart → D.Dart)
    (ht : ∀ x, t (t x) = x) (htc : ∀ c ∈ cs, ∀ i, t (c, i) = (c, i + 2)) :
    StateCircles.numCircles (D.straightened cs) t + D.closedStrands cs =
      StateCircles.numCircles D.edge t + 2 * cs.length := by
  induction cs with
  | nil => simp [straightened, closedStrands]
  | cons c cs ih =>
    have ih' := ih fun c' hc' i => htc c' (List.mem_cons_of_mem _ hc') i
    have he := D.straightened_straightened cs
    have hne := D.straightened_ne cs
    have h02 : ((c, 0) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    have h13 : ((c, 1) : D.Dart) ≠ (c, 3) := mk_ne_mk_of_ne c (by decide)
    have t0 : t (c, 0) = (c, 2) := htc c List.mem_cons_self 0
    have t1 : t (c, 1) = (c, 3) := htc c List.mem_cons_self 1
    have s1 := numCircles_detach he hne ht h02 t0
    have s2 := numCircles_detach (detach_involutive he (c, 0) (c, 2))
      (fun x => detach_ne hne (c, 0) (c, 2) x) ht h13 t1
    show StateCircles.numCircles
          (detach (detach (D.straightened cs) (c, 0) (c, 2)) (c, 1) (c, 3)) t +
        (D.closedStrands cs + (if D.straightened cs (c, 0) = (c, 2) then 1 else 0) +
          (if detach (D.straightened cs) (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0)) =
      StateCircles.numCircles D.edge t + 2 * (cs.length + 1)
    rw [s2, s1]
    split_ifs <;> omega

/-- **Relabelling the remaining crossings.**  Let the crossings of `D` be matched by `f`, with
rotations `r` of the labels, with the crossings of `D'` outside the list `cs`, so that arcs of
`D` correspond to the arcs of `D'` pulled straight and over strands to over strands.  Then the
closed curves of a state of `D` are those of `D'` pulled straight, the smoothing passing straight
through the crossings of the list, without the two closed curves cut off at each of them. -/
theorem numCircles_straightened_eq {D' D : PD} {cs : List D'.Crossing} (hcs : cs.Nodup)
    (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) (hf : Function.Injective f)
    (hrange : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hedge : ∀ x i, D'.straightened cs (f x, i + r x) =
      (f (D.edge (x, i)).1, (D.edge (x, i)).2 + r (D.edge (x, i)).1))
    (hover : ∀ x i, D'.isOver (f x, i + r x) = D.isOver (x, i)) (s : D'.State) :
    StateCircles.numCircles (D'.straightened cs) (D'.passThrough cs (D'.smooth s)) =
      StateCircles.numCircles D.edge (D.smooth fun x => s (f x)) + cs.length * 2 := by
  classical
  have hnotmem : ∀ x, f x ∉ cs := fun x hx => (hrange (f x)).mp hx x rfl
  have hmem : ∀ b, (¬ ∃ x, f x = b) → b ∈ cs := fun b hb =>
    (hrange b).mpr fun x hx => hb ⟨x, hx⟩
  let j : D.Dart → D'.Dart := fun d => (f d.1, d.2 + r d.1)
  let lab : D'.Dart → Option D.Dart := fun d =>
    if h : ∃ x, f x = d.1 then some (h.choose, d.2 - r h.choose) else none
  let g : Fin (cs.length * 2) → D'.Dart := fun i =>
    (cs.get (finProdFinEquiv.symm i).1, (((finProdFinEquiv.symm i).2 : ℕ) : ZMod 4))
  have hlab_some : ∀ (d : D'.Dart) (x : D.Crossing), f x = d.1 →
      lab d = some (x, d.2 - r x) := by
    intro d x hx
    have hex : ∃ x, f x = d.1 := ⟨x, hx⟩
    have hch : hex.choose = x := hf (hex.choose_spec.trans hx.symm)
    simp only [lab, dif_pos hex, hch]
  have hlab_none : ∀ d : D'.Dart, d.1 ∈ cs → lab d = none := by
    intro d hd
    have hex : ¬ ∃ x, f x = d.1 := fun ⟨x, hx⟩ => hnotmem x (hx ▸ hd)
    simp only [lab, dif_neg hex]
  have hlabj : ∀ u, lab (j u) = some u := by
    intro u
    rw [hlab_some (j u) u.1 rfl]
    exact congrArg some (Prod.ext rfl (add_sub_cancel_right u.2 (r u.1)))
  have hjlab : ∀ (d : D'.Dart) (u : D.Dart), lab d = some u → j u = d := by
    intro d u hu
    by_cases hex : ∃ x, f x = d.1
    · obtain ⟨x, hx⟩ := hex
      rw [hlab_some d x hx] at hu
      obtain rfl := Option.some.inj hu
      exact Prod.ext hx (sub_add_cancel d.2 (r x))
    · rw [hlab_none d (hmem d.1 hex)] at hu
      exact absurd hu (by simp)
  have hjedge : ∀ u, D'.straightened cs (j u) = j (D.edge u) := fun u => hedge u.1 u.2
  have hjsmooth : ∀ u, D'.passThrough cs (D'.smooth s) (j u) =
      j (D.smooth (fun x => s (f x)) u) := by
    rintro ⟨x, i⟩
    rw [D'.passThrough_of_notMem _ (hnotmem x)]
    show D'.smooth s (f x, i + r x) = j (D.smooth (fun x => s (f x)) (x, i))
    unfold smooth
    rw [hover x i]
    split
    · exact Prod.ext rfl (add_right_comm i (r x) 1)
    · exact Prod.ext rfl (by show i + r x - 1 = i - 1 + r x; ring)
  -- the two maps on the darts of the erased crossings
  have hα_cs : ∀ d : D'.Dart, d.1 ∈ cs → D'.straightened cs d = (d.1, d.2 + 2) :=
    fun d hd => D'.straightened_of_mem hd d.2
  have hτ_cs : ∀ d : D'.Dart, d.1 ∈ cs →
      D'.passThrough cs (D'.smooth s) d = (d.1, d.2 + 2) :=
    fun d hd => D'.passThrough_of_mem _ hd
  have hα_out : ∀ d : D'.Dart, d.1 ∉ cs → (D'.straightened cs d).1 ∉ cs := by
    intro d hd hd'
    have h1 := hα_cs _ hd'
    rw [D'.straightened_straightened cs d] at h1
    exact hd (by rw [h1]; exact hd')
  have hτ_out : ∀ d : D'.Dart, d.1 ∉ cs → (D'.passThrough cs (D'.smooth s) d).1 ∉ cs := by
    intro d hd
    rw [D'.passThrough_of_notMem _ hd, D'.smooth_fst]
    exact hd
  -- an invariant of the closed curves at the erased crossings
  let κ : D'.Dart → Option (D'.Crossing × Bool) := fun d =>
    if d.1 ∈ cs then some (d.1, decide (d.2 = 1 ∨ d.2 = 3)) else none
  have hpar : ∀ i : ZMod 4, decide (i + 2 = 1 ∨ i + 2 = 3) = decide (i = 1 ∨ i = 3) := by decide
  have hκ : StateCircles.circleSetoid (D'.straightened cs) (D'.passThrough cs (D'.smooth s)) ≤
      Setoid.ker κ := by
    refine StateCircles.circleSetoid_le (fun d => ?_) (fun d => ?_)
    · show κ d = κ (D'.straightened cs d)
      by_cases hd : d.1 ∈ cs
      · rw [hα_cs d hd]
        simp only [κ, if_pos hd, hpar]
      · simp only [κ, if_neg hd, if_neg (hα_out d hd)]
    · show κ d = κ (D'.passThrough cs (D'.smooth s) d)
      by_cases hd : d.1 ∈ cs
      · rw [hτ_cs d hd]
        simp only [κ, if_pos hd, hpar]
      · simp only [κ, if_neg hd, if_neg (hτ_out d hd)]
  refine StateCircles.Contraction.numCircles_eq_add _ _ _ _ j lab g hlabj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u
    rw [← hjedge u]
    exact StateCircles.Contraction.rel_fst _ _ _
  · intro u
    rw [← hjsmooth u]
    exact StateCircles.Contraction.rel_snd _ _ _
  · intro d
    cases hd : lab d with
    | none =>
      have hd' : d.1 ∈ cs := by
        by_contra hcon
        by_cases hex : ∃ x, f x = d.1
        · obtain ⟨x, hx⟩ := hex
          rw [hlab_some d x hx] at hd
          exact absurd hd (by simp)
        · exact hcon (hmem d.1 hex)
      refine Or.inl ?_
      rw [hα_cs d hd']
      exact (hlab_none (d.1, d.2 + 2) hd').symm
    | some u =>
      have hu := hjlab d u hd
      refine Or.inr ⟨u, rfl, Or.inl ?_⟩
      rw [← hu, hjedge u, hlabj]
  · intro d
    cases hd : lab d with
    | none =>
      have hd' : d.1 ∈ cs := by
        by_contra hcon
        by_cases hex : ∃ x, f x = d.1
        · obtain ⟨x, hx⟩ := hex
          rw [hlab_some d x hx] at hd
          exact absurd hd (by simp)
        · exact hcon (hmem d.1 hex)
      refine Or.inl ?_
      rw [hτ_cs d hd']
      exact (hlab_none (d.1, d.2 + 2) hd').symm
    | some u =>
      have hu := hjlab d u hd
      refine Or.inr ⟨u, rfl, Or.inr ?_⟩
      rw [← hu, hjsmooth u, hlabj]
  · intro d u hu
    rw [hjlab d u hu]
  · intro i
    exact hlab_none _ (List.get_mem cs _)
  · intro d hd
    have hd' : d.1 ∈ cs := by
      by_contra hcon
      by_cases hex : ∃ x, f x = d.1
      · obtain ⟨x, hx⟩ := hex
        rw [hlab_some d x hx] at hd
        exact absurd hd (by simp)
      · exact hcon (hmem d.1 hex)
    obtain ⟨n, hn⟩ := List.get_of_mem hd'
    have hcases : d.2 = 0 ∨ d.2 = 1 ∨ d.2 = 2 ∨ d.2 = 3 :=
      (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) d.2
    have hg0 : g (finProdFinEquiv (n, 0)) = (d.1, 0) := by
      simp only [g, Equiv.symm_apply_apply, hn]
      rfl
    have hg1 : g (finProdFinEquiv (n, 1)) = (d.1, 1) := by
      simp only [g, Equiv.symm_apply_apply, hn]
      rfl
    rcases hcases with h0 | h0 | h0 | h0
    · refine ⟨finProdFinEquiv (n, 0), ?_⟩
      rw [hg0, ← h0]
    · refine ⟨finProdFinEquiv (n, 1), ?_⟩
      rw [hg1, ← h0]
    · refine ⟨finProdFinEquiv (n, 0), ?_⟩
      rw [hg0]
      have h2 : D'.straightened cs (d.1, 0) = d := by
        rw [D'.straightened_of_mem hd' 0]
        exact Prod.ext rfl (h0.trans (by decide : (2 : ZMod 4) = 0 + 2)).symm
      have := StateCircles.Contraction.rel_fst (D'.straightened cs)
        (D'.passThrough cs (D'.smooth s)) (d.1, 0)
      rw [h2] at this
      exact StateCircles.Contraction.rel_symm this
    · refine ⟨finProdFinEquiv (n, 1), ?_⟩
      rw [hg1]
      have h2 : D'.straightened cs (d.1, 1) = d := by
        rw [D'.straightened_of_mem hd' 1]
        exact Prod.ext rfl (h0.trans (by decide : (3 : ZMod 4) = 1 + 2)).symm
      have := StateCircles.Contraction.rel_fst (D'.straightened cs)
        (D'.passThrough cs (D'.smooth s)) (d.1, 1)
      rw [h2] at this
      exact StateCircles.Contraction.rel_symm this
  · intro i i' hii'
    have h1 : κ (g i) = κ (g i') := hκ hii'
    have hm : ∀ i, (g i).1 ∈ cs := fun i => List.get_mem cs _
    simp only [κ, if_pos (hm i), if_pos (hm i')] at h1
    have h2 := Option.some.inj h1
    have h3 : cs.get (finProdFinEquiv.symm i).1 = cs.get (finProdFinEquiv.symm i').1 :=
      congrArg Prod.fst h2
    have h4 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i').1 :=
      (List.Nodup.get_inj_iff hcs).mp h3
    have h5 : ∀ p q : Fin 2, decide (((p : ℕ) : ZMod 4) = 1 ∨ ((p : ℕ) : ZMod 4) = 3) =
        decide (((q : ℕ) : ZMod 4) = 1 ∨ ((q : ℕ) : ZMod 4) = 3) → p = q := by decide
    have h6 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm i').2 :=
      h5 _ _ (congrArg Prod.snd h2)
    exact finProdFinEquiv.symm.injective (Prod.ext h4 h6)

/-- **Erasing crossings.**  Let `D` be the diagram `D'` with the crossings of a list without
repetitions erased, the crossings of `D` being matched by `f` with the crossings of `D'` outside
the list.  Then, for every state of `D'`, the circles of the corresponding state of `D` are the
closed curves of `D'` obtained by smoothing the crossings outside the list and passing straight
through the crossings of the list, together with the components without crossings of `D'`. -/
theorem ErasesVia.numCircles_eq {D' D : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup) (s : D'.State) :
    D.numCircles (fun x => s (f x)) =
      StateCircles.numCircles D'.edge (D'.passThrough cs (D'.smooth s)) + D'.loops := by
  obtain ⟨hloops, hf, hrange, hedge, hover⟩ := h
  have h1 := numCircles_straightened_eq hcs f r hf hrange hedge hover s
  have h2 := D'.numCircles_straightened cs (D'.passThrough cs (D'.smooth s))
    (D'.passThrough_passThrough cs s) (fun c hc i => D'.passThrough_of_mem _ hc)
  rw [D.numCircles_eq, hloops]
  omega

/-- The form of `Diagram.PD.ErasesVia.numCircles_eq` in which the matching of the crossings is
not named. -/
theorem Erases.exists_numCircles_eq {D' D : PD} {cs : List D'.Crossing} (h : D'.Erases cs D)
    (hcs : cs.Nodup) :
    ∃ f : D.Crossing → D'.Crossing, Function.Injective f ∧ (∀ b, b ∈ cs ↔ ∀ x, f x ≠ b) ∧
      ∀ s : D'.State, D.numCircles (fun x => s (f x)) =
        StateCircles.numCircles D'.edge (D'.passThrough cs (D'.smooth s)) + D'.loops := by
  obtain ⟨f, r, h⟩ := h
  exact ⟨f, h.2.1, h.2.2.1, fun s => h.numCircles_eq hcs s⟩

end PD

end Diagram
