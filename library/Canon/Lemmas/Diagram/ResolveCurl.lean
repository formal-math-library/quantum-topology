/-
Surgery on combinatorial link diagrams: the two smoothings of the crossing of a curl.
-/
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# Smoothing the crossing of a curl

A curl of a diagram is a crossing at which an arc joins a dart to the next dart counterclockwise.
One smoothing of this crossing pulls the strand straight, which erases the curl; the other splits
a circle off and leaves the same diagram beside it.  This file proves both facts for codes, and
that the code with a crossing erased is unique up to a relabelling.

## Main results

* `Diagram.PD.resolveEdge_eq_straightened_of_curl`: away from the crossing of a curl, both
  smoothings join the darts as pulling the strand straight does.
* `Diagram.PD.resolve_curl_eq_addLoop`: the smoothing that joins the two darts of the curl is the
  other smoothing with a circle without crossings added.
* `Diagram.PD.erasesVia_resolve_curl`: the other smoothing is the diagram with the crossing
  erased.
* `Diagram.PD.Erases.iso`: two codes obtained by erasing the same crossings of a code are
  relabellings of each other.
* `Diagram.PD.AddsCurl.exists_iso_resolve`: the two smoothings of an added curl.
-/

namespace Diagram

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- Four points `q₀`, `q₁`, `q₂`, `q₃`, two consecutive ones being partners in a pairing.  Away
from the four points, cutting out the pairs `q₀ q₁` and `q₂ q₃`, cutting out the pairs `q₀ q₃`
and `q₂ q₁`, and cutting out the pairs `q₀ q₂` and `q₁ q₃` give the same partners. -/
theorem detach_detach_of_consecutive (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    {q₀ q₁ q₂ q₃ : α} (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h03 : q₀ ≠ q₃) (h12 : q₁ ≠ q₂)
    (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (h : e q₀ = q₁ ∨ e q₁ = q₂ ∨ e q₂ = q₃ ∨ e q₃ = q₀) {x : α} (hx0 : x ≠ q₀) (hx1 : x ≠ q₁)
    (hx2 : x ≠ q₂) (hx3 : x ≠ q₃) :
    detach (detach e q₀ q₁) q₂ q₃ x = detach (detach e q₀ q₂) q₁ q₃ x ∧
      detach (detach e q₀ q₃) q₂ q₁ x = detach (detach e q₀ q₂) q₁ q₃ x := by
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  rw [detach_apply_eq_ite (detach_involutive he _ _) (detach_ne hne _ _) h23,
    detach_apply_eq_ite (detach_involutive he _ _) (detach_ne hne _ _) h13,
    detach_apply_eq_ite (detach_involutive he _ _) (detach_ne hne _ _) h12.symm]
  simp only [detach_apply_eq_ite he hne h01, detach_apply_eq_ite he hne h02,
    detach_apply_eq_ite he hne h03]
  grind

/-- Four points `q₀`, `q₁`, `q₂`, `q₃`, two consecutive ones being partners in a pairing.  The
number of pairs among `q₀ q₁`, `q₂ q₃` that close up when they are cut out one after the other,
the same number for the pairs `q₀ q₃`, `q₂ q₁`, and the same number for `q₀ q₂`, `q₁ q₃`: the
pairing that contains the two partners closes up once more than the third, the other as often as
the third. -/
theorem detach_count_of_consecutive (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    {q₀ q₁ q₂ q₃ : α} (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h03 : q₀ ≠ q₃) (h12 : q₁ ≠ q₂)
    (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ((e q₀ = q₁ ∨ e q₂ = q₃) →
      ((if e q₀ = q₁ then 1 else 0) + (if detach e q₀ q₁ q₂ = q₃ then 1 else 0) : ℕ) =
          (if e q₀ = q₂ then 1 else 0) + (if detach e q₀ q₂ q₁ = q₃ then 1 else 0) + 1 ∧
        ((if e q₀ = q₃ then 1 else 0) + (if detach e q₀ q₃ q₂ = q₁ then 1 else 0) : ℕ) =
          (if e q₀ = q₂ then 1 else 0) + (if detach e q₀ q₂ q₁ = q₃ then 1 else 0)) ∧
    ((e q₁ = q₂ ∨ e q₃ = q₀) →
      ((if e q₀ = q₃ then 1 else 0) + (if detach e q₀ q₃ q₂ = q₁ then 1 else 0) : ℕ) =
          (if e q₀ = q₂ then 1 else 0) + (if detach e q₀ q₂ q₁ = q₃ then 1 else 0) + 1 ∧
        ((if e q₀ = q₁ then 1 else 0) + (if detach e q₀ q₁ q₂ = q₃ then 1 else 0) : ℕ) =
          (if e q₀ = q₂ then 1 else 0) + (if detach e q₀ q₂ q₁ = q₃ then 1 else 0)) := by
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  simp only [detach_apply_eq_ite he hne h01, detach_apply_eq_ite he hne h02,
    detach_apply_eq_ite he hne h03]
  grind

end Detach

namespace PD

variable (E : PD)

/-- An arc from a dart to the next dart counterclockwise at the same crossing joins two
consecutive darts among the four darts of the crossing. -/
theorem curl_cases {d : E.Dart} (hd : E.edge d = E.rot d) :
    E.edge (d.1, 0) = (d.1, 1) ∨ E.edge (d.1, 1) = (d.1, 2) ∨ E.edge (d.1, 2) = (d.1, 3) ∨
      E.edge (d.1, 3) = (d.1, 0) := by
  obtain ⟨c, i⟩ := d
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · exact Or.inl hd
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inr (Or.inr (Or.inr hd))

/-- **Smoothing a curl, away from its crossing.**  If an arc joins a dart `d` to the next dart
counterclockwise at the same crossing, then both smoothings of this crossing join the darts away
from it as pulling the strand straight through the crossing does. -/
theorem resolveEdge_eq_straightened_of_curl {d : E.Dart} (hd : E.edge d = E.rot d) (b : Bool)
    {x : E.Dart} (hx : x.1 ≠ d.1) : E.resolveEdge d.1 b x = E.straightened [d.1] x := by
  have hc := E.curl_cases hd
  have key := detach_detach_of_consecutive E.edge_edge E.edge_ne
    (dart_ne_of_snd_ne (c := d.1) (c' := d.1) (i := 0) (j := 1) (by decide))
    (dart_ne_of_snd_ne (c := d.1) (c' := d.1) (i := 0) (j := 2) (by decide))
    (dart_ne_of_snd_ne (c := d.1) (c' := d.1) (i := 0) (j := 3) (by decide))
    (dart_ne_of_snd_ne (c := d.1) (c' := d.1) (i := 1) (j := 2) (by decide))
    (dart_ne_of_snd_ne (c := d.1) (c' := d.1) (i := 1) (j := 3) (by decide))
    (dart_ne_of_snd_ne (c := d.1) (c' := d.1) (i := 2) (j := 3) (by decide))
    hc (dart_ne_of_fst_ne hx 0) (dart_ne_of_fst_ne hx 1) (dart_ne_of_fst_ne hx 2)
    (dart_ne_of_fst_ne hx 3)
  rw [E.resolveEdge_eq_detach d.1 b]
  rcases E.smooth_zero_two (fun _ => b) d.1 with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · rw [h0, h2]
    exact key.1
  · rw [h0, h2]
    exact key.2

/-- The two arcs of the smoothing of a crossing `c` prescribed by the label of the dart `0`: the
darts `0` and `2` are joined to the next darts counterclockwise. -/
theorem smooth_const_of_isOver_eq (c : E.Crossing) {b : Bool} (h : E.isOver (c, 0) = b) :
    E.smooth (fun _ => b) (c, 0) = (c, 1) ∧ E.smooth (fun _ => b) (c, 2) = (c, 3) := by
  have h2 : E.isOver (c, 2) = b := by
    rw [E.isOver_eq c 2, ← h, E.isOver_eq c 0]
    rfl
  exact ⟨if_pos h, if_pos h2⟩

/-- The two arcs of the smoothing of a crossing `c` other than the one prescribed by the label of
the dart `0`: the darts `0` and `2` are joined to the next darts clockwise. -/
theorem smooth_const_of_isOver_ne (c : E.Crossing) {b : Bool} (h : E.isOver (c, 0) ≠ b) :
    E.smooth (fun _ => b) (c, 0) = (c, 3) ∧ E.smooth (fun _ => b) (c, 2) = (c, 1) := by
  have h2 : E.isOver (c, 2) ≠ b := by
    rw [E.isOver_eq c 2]
    rw [E.isOver_eq c 0] at h
    exact h
  exact ⟨if_neg h, if_neg h2⟩

/-- **Circles closed up by the smoothings of a curl.**  If an arc joins a dart `d` to the next
dart counterclockwise at the same crossing, then the smoothing of this crossing that joins `d` to
that dart closes up one circle more than pulling the strand straight through the crossing, and the
other smoothing closes up as many. -/
theorem resolveLoops_of_curl {d : E.Dart} (hd : E.edge d = E.rot d) :
    E.resolveLoops d.1 (E.isOver d) = E.closedStrands [d.1] + 1 ∧
      E.resolveLoops d.1 (!E.isOver d) = E.closedStrands [d.1] := by
  obtain ⟨c, i⟩ := d
  have hK : E.closedStrands [c] = (if E.edge (c, 0) = (c, 2) then 1 else 0) +
      (if detach E.edge (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0) :=
    E.closedStrands_singleton c Iff.rfl Iff.rfl
  have key := detach_count_of_consecutive E.edge_edge E.edge_ne
    (dart_ne_of_snd_ne (c := c) (c' := c) (i := 0) (j := 1) (by decide))
    (dart_ne_of_snd_ne (c := c) (c' := c) (i := 0) (j := 2) (by decide))
    (dart_ne_of_snd_ne (c := c) (c' := c) (i := 0) (j := 3) (by decide))
    (dart_ne_of_snd_ne (c := c) (c' := c) (i := 1) (j := 2) (by decide))
    (dart_ne_of_snd_ne (c := c) (c' := c) (i := 1) (j := 3) (by decide))
    (dart_ne_of_snd_ne (c := c) (c' := c) (i := 2) (j := 3) (by decide))
  rw [← hK] at key
  have hL1 : ∀ b : Bool, E.isOver (c, 0) = b → E.resolveLoops c b =
      (if E.edge (c, 0) = (c, 1) then 1 else 0) +
        (if detach E.edge (c, 0) (c, 1) (c, 2) = (c, 3) then 1 else 0) := by
    intro b hb
    rw [E.resolveLoops_eq_detach c b, (E.smooth_const_of_isOver_eq c hb).1,
      (E.smooth_const_of_isOver_eq c hb).2]
  have hL3 : ∀ b : Bool, E.isOver (c, 0) ≠ b → E.resolveLoops c b =
      (if E.edge (c, 0) = (c, 3) then 1 else 0) +
        (if detach E.edge (c, 0) (c, 3) (c, 2) = (c, 1) then 1 else 0) := by
    intro b hb
    rw [E.resolveLoops_eq_detach c b, (E.smooth_const_of_isOver_ne c hb).1,
      (E.smooth_const_of_isOver_ne c hb).2]
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hne : ∀ b : Bool, b ≠ !b := by decide
  have h1 : E.isOver (c, 1) = !E.isOver (c, 0) := E.isOver_rot c 0
  have h2 : E.isOver (c, 2) = E.isOver (c, 0) := by
    rw [E.isOver_eq c 2, E.isOver_eq c 0]
    rfl
  have h3 : E.isOver (c, 3) = !E.isOver (c, 0) := (E.isOver_rot c 2).trans (congrArg not h2)
  rcases hi i with rfl | rfl | rfl | rfl
  · have k := key.1 (Or.inl hd)
    exact ⟨(hL1 _ rfl).trans k.1, (hL3 _ (hne _)).trans k.2⟩
  · have k := key.2 (Or.inl hd)
    refine ⟨(hL3 _ ?_).trans k.1, (hL1 _ ?_).trans k.2⟩
    · rw [h1]
      exact hne _
    · rw [h1, Bool.not_not]
  · have k := key.1 (Or.inr hd)
    refine ⟨(hL1 _ h2.symm).trans k.1, (hL3 _ ?_).trans k.2⟩
    rw [h2]
    exact hne _
  · have k := key.2 (Or.inr hd)
    refine ⟨(hL3 _ ?_).trans k.1, (hL1 _ ?_).trans k.2⟩
    · rw [h3]
      exact hne _
    · rw [h3, Bool.not_not]

/-- **The smoothing of a curl that splits a circle off.**  If an arc joins a dart `d` to the next
dart counterclockwise at the same crossing, then the smoothing of this crossing that joins `d` to
that dart is the other smoothing together with one more circle without crossings. -/
theorem resolve_curl_eq_addLoop {d : E.Dart} (hd : E.edge d = E.rot d) :
    E.resolve d.1 (E.isOver d) = (E.resolve d.1 (!E.isOver d)).addLoop := by
  refine mk_eq_mk ?_ rfl ?_ _ _ _ _ _ _
  · funext (x : Fin (E.numCrossings - 1) × ZMod 4)
    have hx : E.resolveEdge d.1 (E.isOver d) (skip d.1 x.1, x.2) =
        E.resolveEdge d.1 (!E.isOver d) (skip d.1 x.1, x.2) :=
      (E.resolveEdge_eq_straightened_of_curl hd _ (skip_ne d.1 x.1)).trans
        (E.resolveEdge_eq_straightened_of_curl hd _ (skip_ne d.1 x.1)).symm
    have h1 : (E.resolveEdge d.1 (E.isOver d) (skip d.1 x.1, x.2)).1 =
        (E.resolveEdge d.1 (!E.isOver d) (skip d.1 x.1, x.2)).1 := congrArg Prod.fst hx
    have h2 : (E.resolveEdge d.1 (E.isOver d) (skip d.1 x.1, x.2)).2 =
        (E.resolveEdge d.1 (!E.isOver d) (skip d.1 x.1, x.2)).2 := congrArg Prod.snd hx
    exact Prod.ext (unskip_congr d.1 (E.resolveEdge_fst_ne d.1 _ _ (skip_ne d.1 x.1))
      (E.resolveEdge_fst_ne d.1 _ _ (skip_ne d.1 x.1)) h1) h2
  · show E.loops + E.resolveLoops d.1 (E.isOver d) =
      E.loops + E.resolveLoops d.1 (!E.isOver d) + 1
    rw [(E.resolveLoops_of_curl hd).1, (E.resolveLoops_of_curl hd).2]
    rfl

/-- **The smoothing of a curl that erases it.**  If an arc joins a dart `d` to the next dart
counterclockwise at the same crossing, then the smoothing of this crossing that does not join `d`
to that dart is the diagram with the crossing erased, the strand being pulled straight. -/
theorem erasesVia_resolve_curl {d : E.Dart} (hd : E.edge d = E.rot d) :
    E.ErasesVia [d.1] (E.resolve d.1 (!E.isOver d)) (skip d.1) fun _ => 0 := by
  refine ⟨?_, skip_injective d.1, fun b => ⟨fun hb x hx => ?_, fun hb => ?_⟩, fun x i => ?_,
    fun x i => ?_⟩
  · show E.loops + E.resolveLoops d.1 (!E.isOver d) = E.loops + E.closedStrands [d.1]
    rw [(E.resolveLoops_of_curl hd).2]
  · exact skip_ne d.1 x (hx.trans (List.mem_singleton.1 hb))
  · by_contra hne
    exact hb (unskip d.1 b fun h => hne (List.mem_singleton.2 h))
      (skip_unskip d.1 b fun h => hne (List.mem_singleton.2 h))
  · rw [add_zero, add_zero, ← E.resolveEdge_eq_straightened_of_curl hd (!E.isOver d)
      (skip_ne d.1 x)]
    exact (E.resolveDart_edge d.1 _ (x, i)).symm
  · rw [add_zero]
    rfl

/-- **Erased codes are unique.**  Two codes obtained from a code by erasing the same crossings
are relabellings of each other. -/
theorem ErasesVia.iso {D' D D₁ : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} {f₁ : D₁.Crossing → D'.Crossing} {r₁ : D₁.Crossing → ZMod 4}
    (h : D'.ErasesVia cs D f r) (h₁ : D'.ErasesVia cs D₁ f₁ r₁) : D.Iso D₁ := by
  obtain ⟨hl, hf, hcs, hedge, hover⟩ := h
  obtain ⟨hl₁, hf₁, hcs₁, hedge₁, hover₁⟩ := h₁
  have hex : ∀ x : D.Crossing, ∃ y : D₁.Crossing, f₁ y = f x := by
    intro x
    by_contra hcon
    exact (hcs (f x)).1 ((hcs₁ (f x)).2 fun y hy => hcon ⟨y, hy⟩) x rfl
  have hex' : ∀ y : D₁.Crossing, ∃ x : D.Crossing, f x = f₁ y := by
    intro y
    by_contra hcon
    exact (hcs₁ (f₁ y)).1 ((hcs (f₁ y)).2 fun x hx => hcon ⟨x, hx⟩) y rfl
  choose g hg using hex
  choose g' hg' using hex'
  refine (iso_iff D D₁).2 ⟨⟨g, g', fun x => hf ((hg' _).trans (hg x)),
    fun y => hf₁ ((hg _).trans (hg' y))⟩, fun x => r x - r₁ (g x), hl.trans hl₁.symm,
    fun x i => ?_, fun x i => ?_⟩
  · have e1 : ((f₁ (g x), i + (r x - r₁ (g x)) + r₁ (g x)) : D'.Dart) = (f x, i + r x) :=
      Prod.ext (hg x) (by rw [add_assoc, sub_add_cancel])
    have h2 := hedge₁ (g x) (i + (r x - r₁ (g x)))
    rw [e1, hedge x i] at h2
    have h5 : (D₁.edge (g x, i + (r x - r₁ (g x)))).1 = g (D.edge (x, i)).1 :=
      hf₁ ((Prod.mk.inj h2).1.symm.trans (hg _).symm)
    have h4 : (D.edge (x, i)).2 + r (D.edge (x, i)).1 =
        (D₁.edge (g x, i + (r x - r₁ (g x)))).2 + r₁ (g (D.edge (x, i)).1) := by
      rw [← h5]
      exact (Prod.mk.inj h2).2
    refine Prod.ext h5 ?_
    show (D₁.edge (g x, i + (r x - r₁ (g x)))).2 =
      (D.edge (x, i)).2 + (r (D.edge (x, i)).1 - r₁ (g (D.edge (x, i)).1))
    exact (eq_sub_of_add_eq h4.symm).trans (add_sub_assoc _ _ _)
  · have e1 : ((f₁ (g x), i + (r x - r₁ (g x)) + r₁ (g x)) : D'.Dart) = (f x, i + r x) :=
      Prod.ext (hg x) (by rw [add_assoc, sub_add_cancel])
    have h2 := hover₁ (g x) (i + (r x - r₁ (g x)))
    rw [e1, hover x i] at h2
    exact h2.symm

/-- Two codes obtained from a code by erasing the same crossings are relabellings of each
other. -/
theorem Erases.iso {D' D D₁ : PD} {cs : List D'.Crossing} (h : D'.Erases cs D)
    (h₁ : D'.Erases cs D₁) : D.Iso D₁ := by
  obtain ⟨f, r, h⟩ := h
  obtain ⟨f₁, r₁, h₁⟩ := h₁
  exact h.iso h₁

/-- If an arc joins a dart `d` to the next dart counterclockwise at the same crossing, then the
smoothing of this crossing that does not join `d` to that dart is, up to a relabelling, every code
obtained by erasing the crossing. -/
theorem iso_resolve_of_curl {d : E.Dart} (hd : E.edge d = E.rot d) {D₀ : PD}
    (h : E.Erases [d.1] D₀) : (E.resolve d.1 (!E.isOver d)).Iso D₀ :=
  Erases.iso ⟨_, _, E.erasesVia_resolve_curl hd⟩ h

/-- If an arc joins a dart `d` to the next dart counterclockwise at the same crossing, then the
smoothing of this crossing that joins `d` to that dart is, up to a relabelling, every code
obtained by erasing the crossing, together with one more circle without crossings. -/
theorem iso_resolve_addLoop_of_curl {d : E.Dart} (hd : E.edge d = E.rot d) {D₀ : PD}
    (h : E.Erases [d.1] D₀) : (E.resolve d.1 (E.isOver d)).Iso D₀.addLoop := by
  rw [E.resolve_curl_eq_addLoop hd]
  obtain ⟨e, r, h'⟩ := (iso_iff _ _).1 (E.iso_resolve_of_curl hd h)
  exact (iso_iff _ _).2 ⟨e, r, h'.addLoop⟩

/-- **The two smoothings of a curl.**  If `D'` is `D` with a curl added, then one smoothing of
the crossing of the curl is `D` and the other is `D` with one more circle without crossings, up
to relabellings: for a positive curl the `B`-smoothing gives `D` and the `A`-smoothing splits the
circle off, for a negative curl it is the other way round. -/
theorem AddsCurl.exists_iso_resolve {positive : Bool} {D D' : PD} (h : AddsCurl positive D D') :
    ∃ c : D'.Crossing, (D'.resolve c positive).Iso D ∧
      (D'.resolve c (!positive)).Iso D.addLoop := by
  obtain ⟨d, hd, hover, hE⟩ := h
  have hp : positive = !D'.isOver d := by rw [hover, Bool.not_not]
  refine ⟨d.1, ?_, ?_⟩
  · rw [hp]
    exact D'.iso_resolve_of_curl hd hE
  · rw [← hover]
    exact D'.iso_resolve_addLoop_of_curl hd hE

end PD

end Diagram
