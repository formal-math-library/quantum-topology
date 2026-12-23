import Canon.Bridge.Proofs.Knot.BridgePlat.Moves
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SixPlatWord

/-!
# Moves of plats of six strands

A braid of four strands that two minima side by side absorb is absorbed on either side of a third
minimum beside them.  A crossing of the two strands of the last maximum may be taken away, and a
plat of six strands whose braid has one crossing on the third position and no other letter beyond
the first three is a plat of four strands.

## Main definitions

* `Canon.SlicedTangle.IsCupWord`: a word of four strands absorbed by two minima side by side.
* `Canon.SlicedTangle.sixStabiliser`: the braids that do nothing below three minima.

## Main results

* `Canon.SlicedTangle.ofWord_mem_sixStabiliser`
* `Canon.SlicedTangle.IsSixPlatOf.of_top_kink`
* `Canon.SlicedTangle.IsSixPlatOf.isPlatOf_destabilise`
-/

namespace Canon

namespace SlicedTangle

open Generator BraidGroup

variable {K : Knot}

/-- The word of four strands leaves two minima side by side as two minima side by side. -/
def IsCupWord (v : BraidWord 4) : Prop :=
  ∀ a b, ∃ a₁ b₁, braidEnds (platEnds false a b) v = platEnds false a₁ b₁ ∧
    PlainIsotopic [] (platEnds false a₁ b₁)
      (platCups false a b ++ braidSlices (platEnds false a b) v) (platCups false a₁ b₁)

/-- A crossing of the ends of the first minimum is absorbed. -/
theorem isCupWord_kink (o : Bool) : IsCupWord [(0, o)] := fun a b => by
  obtain ⟨a₁, b₁, he, hi⟩ := platCups_kink false o a b
  exact ⟨a₁, b₁, he, by simpa [kinkLetter, braidEnds, braidSlices] using hi.cast rfl he⟩

/-- A crossing of the ends of the second minimum is absorbed. -/
theorem isCupWord_kink_second (o : Bool) : IsCupWord [(2, o)] := fun a b => by
  obtain ⟨a₁, b₁, he, hi⟩ := Canon.BridgePlat.platCups_kink_second o a b
  exact ⟨a₁, b₁, he, by simpa [braidEnds, braidSlices] using hi.cast rfl he⟩

/-- One minimum carried over the other is absorbed. -/
theorem isCupWord_exchange (o : Bool) : IsCupWord [(1, o), (0, o), (2, o), (1, o)] := fun a b => by
  refine ⟨b, a, by simp [platEnds, braidEnds, swapAt], ?_⟩
  have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pb : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup b, []⟩] [b, b.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := ((wordIsotopic_braidWord_natural_right o [a, a.flip] pb).appendLeft (v :=
    [⟨[], cup a, []⟩]) (u := []) (by simpa using pa)).plain
  have h₂ := (wordIsotopic_comm pb pa []).symm.plain
  simp [braidWord, passRight, Slice.whisker] at h₁ h₂
  simpa [platEnds, platCups, braidEnds, braidSlices, swapAt, crossingAt, Slice.whisker]
    using h₁.trans h₂

/-- The second minimum carried round the strand beside it is absorbed. -/
theorem isCupWord_loop (o : Bool) : IsCupWord [(1, o), (2, o), (2, o), (1, o)] := fun a b => by
  refine ⟨a, b, by simp [platEnds, braidEnds, swapAt], ?_⟩
  have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pb : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup b, []⟩] [b, b.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pback : IsPath (Coupon := NoCoupon Unit) ([b, b.flip] ++ [a.flip])
      (braidWord o [b, b.flip] [a.flip]) ([a.flip] ++ [b, b.flip]) :=
    isPath_braidWord o [b, b.flip] [a.flip]
  have h₁ := ((wordIsotopic_braidWord_natural_right o [a.flip] pb).appendRight pback).trans
    ((wordIsotopic_braidWord_natural_left o [a.flip] pb).cast (s' := [a.flip] ++ []) (by simp) rfl)
  have h₂ := (PlainIsotopic.refl pa).append ((h₁.plain.whisker [a] []).cast
    (s' := [a, a.flip]) (t' := [a, a.flip, b, b.flip]) (by simp) (by simp))
  simp [braidWord, passRight, Slice.whisker] at h₂
  simpa [platEnds, platCups, braidEnds, braidSlices, swapAt, crossingAt, Slice.whisker] using h₂

/-- A change of the lowest part of the plats of six strands is a change of the plats. -/
theorem IsSixPlatOf.of_bottom {v v' : BraidWord 6} {γ : BraidGroup 6}
    (hvv : ∀ a b c, ∃ a₁ b₁ c₁,
      braidEnds (sixEnds a b c) v = braidEnds (sixEnds a₁ b₁ c₁) v' ∧
      PlainIsotopic [] (braidEnds (sixEnds a b c) v)
        (sixCups a b c ++ braidSlices (sixEnds a b c) v)
        (sixCups a₁ b₁ c₁ ++ braidSlices (sixEnds a₁ b₁ c₁) v'))
    (hK : IsSixPlatOf K (γ * ofWord v)) : IsSixPlatOf K (γ * ofWord v') := by
  obtain ⟨u, rfl⟩ := ofWord_surjective γ
  obtain ⟨a, b, c, a', b', c', he, hword⟩ := hK.exists_word (w := u ++ v) (by simp)
  obtain ⟨a₁, b₁, c₁, he₁, hiso⟩ := hvv a b c
  rw [braidEnds_append] at he
  refine ⟨u ++ v', a₁, b₁, c₁, a', b', c', by simp, by rw [braidEnds_append, ← he₁, he],
    hword.congr ?_⟩
  have hu := isPath_braidSlices (Coupon := NoCoupon Unit) (braidEnds (sixEnds a b c) v) u
  rw [he] at hu
  simpa [sixWord, he₁] using
    hiso.append (PlainIsotopic.refl (hu.append (isPath_sixCaps a' b' c')))

/-- The braids that do nothing below three minima side by side. -/
def sixStabiliser : Subgroup (BraidGroup 6) where
  carrier := {β | ∀ (K : Knot) (γ : BraidGroup 6), IsSixPlatOf K (γ * β) ↔ IsSixPlatOf K γ}
  one_mem' K γ := by simp
  mul_mem' {x y} hx hy K γ := by rw [← mul_assoc, hy K (γ * x), hx K γ]
  inv_mem' {x} hx K γ := by
    have := hx K (γ * x⁻¹)
    rw [inv_mul_cancel_right] at this
    exact this.symm

/-- A word of six strands that carries three minima to three minima does nothing below them. -/
theorem ofWord_mem_sixStabiliser {v : BraidWord 6} (hv : ∀ a b c, ∃ a₁ b₁ c₁,
      braidEnds (sixEnds a b c) v = sixEnds a₁ b₁ c₁ ∧
      PlainIsotopic [] (sixEnds a₁ b₁ c₁) (sixCups a b c ++ braidSlices (sixEnds a b c) v)
        (sixCups a₁ b₁ c₁))
    (hv' : ∀ a₁ b₁ c₁, ∃ a b c, braidEnds (sixEnds a b c) v = sixEnds a₁ b₁ c₁ ∧
      PlainIsotopic [] (sixEnds a₁ b₁ c₁) (sixCups a b c ++ braidSlices (sixEnds a b c) v)
        (sixCups a₁ b₁ c₁)) :
    ofWord v ∈ sixStabiliser := by
  intro K γ
  have h1 : γ * ofWord ([] : BraidWord 6) = γ := by rw [ofWord_nil, mul_one]
  constructor
  · intro hK
    refine h1 ▸ IsSixPlatOf.of_bottom (v' := []) (γ := γ) (fun a b c => by
      obtain ⟨a₁, b₁, c₁, he, hi⟩ := hv a b c
      exact ⟨a₁, b₁, c₁, he, by simpa [braidEnds, braidSlices, he] using hi⟩) hK
  · intro hK
    exact IsSixPlatOf.of_bottom (v := []) (γ := γ) (fun a₁ b₁ c₁ => by
      obtain ⟨a, b, c, he, hi⟩ := hv' a₁ b₁ c₁
      exact ⟨a, b, c, he.symm, by simpa [braidEnds, braidSlices, he] using hi.symm⟩)
      (h1.symm ▸ hK)

/-- A word absorbed by two minima side by side, and of which each pair of minima comes out, is
absorbed beside a third minimum on the right. -/
theorem IsCupWord.shift_zero_mem {v : BraidWord 4} (h : IsCupWord v)
    (hsurj : ∀ a₁ b₁, ∃ a b, braidEnds (platEnds false a b) v = platEnds false a₁ b₁) :
    shift 0 (by norm_num : 0 + 4 ≤ 6) (ofWord v) ∈ sixStabiliser := by
  rw [← ofWord_shiftWord]
  have key : ∀ a b c, ∃ a₁ b₁, braidEnds (platEnds false a b) v = platEnds false a₁ b₁ ∧
      braidEnds (sixEnds a b c) (shiftWord 0 (by norm_num : 0 + 4 ≤ 6) v) = sixEnds a₁ b₁ c ∧
      PlainIsotopic [] (sixEnds a₁ b₁ c)
        (sixCups a b c ++ braidSlices (sixEnds a b c) (shiftWord 0 (by norm_num : 0 + 4 ≤ 6) v))
        (sixCups a₁ b₁ c) := fun a b c => by
    obtain ⟨a₁, b₁, he, hi⟩ := h a b
    have e₁ := braidEnds_shiftWord (n := 6) (l := []) (r := [c, c.flip])
      (length_platEnds false a b) (by norm_num) v
    have e₂ := braidSlices_shiftWord (n := 6) (Coupon := NoCoupon Unit) (l := [])
      (r := [c, c.flip]) (length_platEnds false a b) (by norm_num) v
    have pv := isPath_braidSlices (Coupon := NoCoupon Unit) (platEnds false a b) v
    rw [he] at pv
    have pc : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup c, []⟩] [c, c.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h₁ := (PlainIsotopic.refl (isPath_platCups false a b)).append
      (((wordIsotopic_comm pv pc []).symm.plain).cast (by simp) rfl)
    have h₂ := hi.append (PlainIsotopic.refl (pc.whisker (platEnds false a₁ b₁) []))
    simp [Slice.whisker] at h₁ h₂
    rw [he] at e₁
    simp [platEnds] at e₁ e₂ h₁ h₂
    refine ⟨a₁, b₁, he, by simpa [sixEnds] using e₁, ?_⟩
    simpa [sixCups, sixEnds, platCups, e₂, Slice.whisker] using h₁.trans h₂
  refine ofWord_mem_sixStabiliser (fun a b c => ?_) fun a₁ b₁ c => ?_
  · obtain ⟨a₁, b₁, -, he, hi⟩ := key a b c
    exact ⟨a₁, b₁, c, he, hi⟩
  · obtain ⟨a, b, he⟩ := hsurj a₁ b₁
    obtain ⟨a₂, b₂, he', he₆, hi⟩ := key a b c
    have e := he.symm.trans he'
    simp [platEnds] at e
    obtain ⟨rfl, -, rfl, -⟩ := e
    exact ⟨a, b, c, he₆, hi⟩

/-- A word absorbed by two minima side by side, and of which each pair of minima comes out, is
absorbed beside a third minimum on the left. -/
theorem IsCupWord.shift_two_mem {v : BraidWord 4} (h : IsCupWord v)
    (hsurj : ∀ a₁ b₁, ∃ a b, braidEnds (platEnds false a b) v = platEnds false a₁ b₁) :
    shift 2 (by norm_num : 2 + 4 ≤ 6) (ofWord v) ∈ sixStabiliser := by
  rw [← ofWord_shiftWord]
  have key : ∀ a b c, ∃ b₁ c₁, braidEnds (platEnds false b c) v = platEnds false b₁ c₁ ∧
      braidEnds (sixEnds a b c) (shiftWord 2 (by norm_num : 2 + 4 ≤ 6) v) = sixEnds a b₁ c₁ ∧
      PlainIsotopic [] (sixEnds a b₁ c₁)
        (sixCups a b c ++ braidSlices (sixEnds a b c) (shiftWord 2 (by norm_num : 2 + 4 ≤ 6) v))
        (sixCups a b₁ c₁) := fun a b c => by
    obtain ⟨b₁, c₁, he, hi⟩ := h b c
    have e₁ := braidEnds_shiftWord (n := 6) (l := [a, a.flip]) (r := [])
      (length_platEnds false b c) (by norm_num) v
    have e₂ := braidSlices_shiftWord (n := 6) (Coupon := NoCoupon Unit) (l := [a, a.flip])
      (r := []) (length_platEnds false b c) (by norm_num) v
    have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h₁ := (PlainIsotopic.refl pa).append ((hi.whisker [a, a.flip] []).cast
      (s' := [a, a.flip]) (by simp) rfl)
    rw [he] at e₁
    simp [platEnds, platCups, Slice.whisker] at e₁ e₂ h₁
    refine ⟨b₁, c₁, he, by simpa [sixEnds] using e₁, ?_⟩
    simpa [sixCups, sixEnds, platEnds, platCups, e₂, Slice.whisker] using h₁
  refine ofWord_mem_sixStabiliser (fun a b c => ?_) fun a b₁ c₁ => ?_
  · obtain ⟨b₁, c₁, -, he, hi⟩ := key a b c
    exact ⟨a, b₁, c₁, he, hi⟩
  · obtain ⟨b, c, he⟩ := hsurj b₁ c₁
    obtain ⟨b₂, c₂, he', he₆, hi⟩ := key a b c
    have e := he.symm.trans he'
    simp [platEnds] at e
    obtain ⟨rfl, -, rfl, -⟩ := e
    exact ⟨a, b, c, he₆, hi⟩

/-- A crossing of the strands of the last maximum may be taken away. -/
theorem IsSixPlatOf.of_top_kink (o : Bool) {β : BraidGroup 6}
    (hK : IsSixPlatOf K (cond o (σ 4) (σ 4)⁻¹ * β)) : IsSixPlatOf K β := by
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  obtain ⟨a, b, c, a', b', c', he, hword⟩ :=
    hK.exists_word (w := (4, o) :: u) (ofWord_cons (4, o) u)
  have he' : braidEnds (sixEnds a b c) u = sixEnds a' b' c'.flip := by
    have := congrArg (swapAt · 4) he
    simpa [braidEnds, sixEnds, swapAt] using this
  refine ⟨u, a, b, c, a', b', c'.flip, rfl, he', hword.congr ?_⟩
  have hu := isPath_braidSlices (Coupon := NoCoupon Unit) (sixEnds a b c) u
  rw [he'] at hu
  have ht : PlainIsotopic (sixEnds a' b' c'.flip) []
      (crossingAt (sixEnds a' b' c'.flip) 4 o ++ sixCaps a' b' c')
      (sixCaps a' b' c'.flip) := by
    have h₁ := ((plainIsotopic_cap_turn c'.flip o).whisker
      [a', a'.flip, b', b'.flip] []).append
      (PlainIsotopic.refl (t := ([] : List (TangleEnd Unit)))
        (w := [⟨[a', a'.flip], cap b', []⟩, ⟨[], cap a', []⟩])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
    simpa [sixEnds, sixCaps, crossingAt, Slice.whisker] using h₁
  simpa [sixWord, braidSlices, he'] using
    (PlainIsotopic.refl (isPath_sixCups a b c)).append ((PlainIsotopic.refl hu).append ht)

/-- Two maxima side by side are two nested maxima above two crossings. -/
theorem plainIsotopic_sideCaps (o : Bool) (a b : TangleEnd Unit) :
    braidEnds (platEnds false a b) ([(0, o), (1, o)] : BraidWord 4) = platEnds true b a ∧
      PlainIsotopic (platEnds false a b) [] [⟨[a, a.flip], cap b, []⟩, ⟨[], cap a, []⟩]
        (braidSlices (platEnds false a b) ([(0, o), (1, o)] : BraidWord 4) ++ platCaps b a) := by
  refine ⟨by simp [platEnds, braidEnds, swapAt], ?_⟩
  have pA : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pB : IsPath (Coupon := NoCoupon Unit) [b, b.flip] [⟨[], cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pX : IsPath (Coupon := NoCoupon Unit) [a, a.flip, b, b.flip]
      [⟨[a], crossing a.flip b o, [b.flip]⟩] [a, b, a.flip, b.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have comm := (wordIsotopic_comm pA pB []).symm
  simp [Slice.whisker] at comm
  have back := (((WordIsotopic.of_move (s := [a.flip, b]) (t := [a.flip, b])
    (Or.inl (Move.crossingPair (Coupon := NoCoupon Unit) a.flip b o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker [a]
    [b.flip]).cast (s' := [a, a.flip, b, b.flip]) (t' := [a, a.flip, b, b.flip]) rfl rfl).symm
    |>.appendRight comm.isPath_right
  have turn := (((wordIsotopic_crossing_cap (Coupon := NoCoupon Unit) a b o).symm.whisker []
    [b.flip]).cast (s' := [a, b, a.flip, b.flip]) (t' := [b, b.flip]) rfl rfl).appendRight pB
    |>.appendLeft pX
  simp [Slice.whisker] at back turn
  have := comm.trans (back.trans turn)
  simpa [platEnds, platCaps, braidEnds, braidSlices, swapAt, crossingAt, Slice.whisker]
    using this.plain

/-- **Destabilisation.** A plat of six strands whose braid is one crossing of the strands `3`, `4`
between two braids of the first four strands is a plat of four strands. -/
theorem IsSixPlatOf.isPlatOf_destabilise (o : Bool) {α β : BraidGroup 4}
    (hK : IsSixPlatOf K (shift 0 (by norm_num : 0 + 4 ≤ 6) α * cond o (σ 3) (σ 3)⁻¹ *
      shift 0 (by norm_num : 0 + 4 ≤ 6) β)) :
    IsPlatOf K (σ 0 * σ 1 * (α * β)) false := by
  obtain ⟨u, rfl⟩ := ofWord_surjective α
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨a, b, c, a', b', c', he, hword⟩ := hK.exists_word
    (w := shiftWord 0 (by norm_num : 0 + 4 ≤ 6) u ++
      ((3, o) :: shiftWord 0 (by norm_num : 0 + 4 ≤ 6) v))
    (by rw [ofWord_append, ofWord_cons, ofWord_shiftWord, ofWord_shiftWord]
        cases o <;> simp [mul_assoc])
  have hL : (braidEnds (platEnds false a b) v).length = 4 := by simp
  obtain ⟨p, q, r, x, hpq⟩ := List.length_eq_four.1 hL
  have ev := braidEnds_shiftWord (n := 6) (l := []) (r := [c, c.flip])
    (length_platEnds false a b) (by norm_num) v
  have sv := braidSlices_shiftWord (n := 6) (Coupon := NoCoupon Unit) (l := [])
    (r := [c, c.flip]) (length_platEnds false a b) (by norm_num) v
  simp [platEnds] at hpq ev sv
  rw [hpq] at ev
  have eu := braidEnds_shiftWord (n := 6) (l := []) (t := [p, q, r, c]) (r := [x, c.flip])
    (m := 4) rfl (by norm_num) u
  have su := braidSlices_shiftWord (n := 6) (Coupon := NoCoupon Unit) (l := [])
    (t := [p, q, r, c]) (r := [x, c.flip]) (m := 4) rfl (by norm_num) u
  simp at eu su
  rw [braidEnds_append] at he
  simp [braidEnds, ev, swapAt, eu, sixEnds] at he
  have hlen : (braidEnds [p, q, r, c] u).length = 4 := by simp
  obtain ⟨p', q', r', x', hpq'⟩ := List.length_eq_four.1 hlen
  rw [hpq'] at he eu
  simp at he
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := he
  subst e₁ e₂ e₃ e₄
  have ec : c = c' := by simpa [TangleEnd.flip, Prod.ext_iff] using e₆
  subst ec
  have ex : c = x := e₅.symm
  subst ex
  have pu := isPath_braidSlices (Coupon := NoCoupon Unit) [p, q, r, c] u
  rw [hpq'] at pu
  have pv := isPath_braidSlices (Coupon := NoCoupon Unit) (platEnds false a b) v
  simp only [platEnds, hpq] at pv
  have pc : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup c, []⟩] [c, c.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pC : IsPath (Coupon := NoCoupon Unit) [c, c.flip] [⟨[], cap c, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have side : IsPath (Coupon := NoCoupon Unit) [p', p'.flip, r', r'.flip]
      [⟨[p', p'.flip], cap r', []⟩, ⟨[], cap p', []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pab := isPath_platCups false a b
  have mid : IsPath (Coupon := NoCoupon Unit) [p, q, r, c, c, c.flip]
      [⟨[p, q, r], crossing c c o, [c.flip]⟩] [p, q, r, c, c, c.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have low := (wordIsotopic_comm pv pc []).symm.plain
  have high := (wordIsotopic_comm pu pC []).plain
  have curl := ((PlainIsotopic.uncurl c o).whisker [p, q, r] []).cast
    (s' := [p, q, r, c]) (t' := [p, q, r, c]) (by simp) (by simp)
  simp [Slice.whisker] at low high curl
  have h₁ := (PlainIsotopic.refl pab).append
    (low.append ((PlainIsotopic.refl mid).append (high.append (PlainIsotopic.refl side))))
  have h₂ := (PlainIsotopic.refl pab).append ((PlainIsotopic.refl pv).append
    (curl.append ((PlainIsotopic.refl pu).append (PlainIsotopic.refl side))))
  simp [platCups] at h₁ h₂
  obtain ⟨et, st⟩ := plainIsotopic_sideCaps true p' r'
  have h₃ := (PlainIsotopic.refl pab).append ((PlainIsotopic.refl pv).append
    ((PlainIsotopic.refl pu).append st))
  refine ⟨[(0, true), (1, true)] ++ (u ++ v), a, b, r', p', by
    rw [ofWord_append, ofWord_append, ofWord_cons, ofWord_cons, ofWord_nil]; simp [mul_assoc], ?_,
    hword.congr ?_⟩
  · rw [braidEnds_append, braidEnds_append]
    simp only [platEnds, hpq]
    rw [hpq']
    exact et
  · have h := (h₁.trans h₂).trans h₃
    rw [sixWord, braidSlices_append, platWord, braidSlices_append, braidSlices_append]
    simpa [sixCups, sixCaps, sixEnds, platEnds, platCups, braidEnds, braidSlices, ev, sv,
      eu, su, hpq, hpq', swapAt, crossingAt, Slice.whisker, List.append_assoc] using h

end SlicedTangle

end Canon
