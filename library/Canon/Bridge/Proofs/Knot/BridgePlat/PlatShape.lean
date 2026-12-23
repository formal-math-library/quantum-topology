import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatWordMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding

/-!
# Words with two minima and two maxima are plats

Crossings of two strands above a single minimum, or below a single maximum, are turned away with
it. The second minimum is then nested in the first or lies beside it, and a first maximum beside
the last one becomes nested in it above two more crossings, so the word is that of a plat.

## Main results

* `Canon.BridgePlat.exists_isPlatOf`
-/

namespace Canon.BridgePlat

open SlicedTangle Generator

variable {K : Knot}

/-- Crossings of two strands above a minimum leave a minimum. -/
theorem exists_cup_braid (a : TangleEnd Unit) : ∀ w : BraidWord 2,
    ∃ a₁, braidEnds [a, a.flip] w = [a₁, a₁.flip] ∧
      PlainIsotopic [] [a₁, a₁.flip] ([⟨[], cup a, []⟩] ++ braidSlices [a, a.flip] w)
        [⟨[], cup a₁, []⟩]
  | [] => ⟨a, rfl, by
      simpa [braidSlices] using PlainIsotopic.refl (κ := Unit) (s := []) (t := [a, a.flip])
        (w := [⟨[], cup a, []⟩])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])⟩
  | (i, o) :: w => by
    obtain ⟨a₁, he, hiso⟩ := exists_cup_braid a w
    obtain rfl : i = 0 := Fin.ext (by omega)
    refine ⟨a₁.flip, by simp only [braidEnds, he]; simp [swapAt, TangleEnd.flip], ?_⟩
    have px : IsPath (Coupon := NoCoupon Unit) [a₁, a₁.flip]
        [⟨[], crossing a₁ a₁.flip o, []⟩] [a₁.flip, a₁] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h₁ := hiso.append (PlainIsotopic.refl px)
    have h₂ := Marked.plainIsotopic_cup_turn a₁ o
    have := (h₁.trans (by simpa using h₂)).cast (s' := []) (t' := [a₁.flip, a₁.flip.flip]) rfl
      (by simp [TangleEnd.flip])
    simpa [braidSlices, he, crossingAt] using this

/-- Crossings of two strands below a maximum leave a maximum. -/
theorem exists_braid_cap (b : TangleEnd Unit) : ∀ (w : BraidWord 2) (x y : TangleEnd Unit),
    braidEnds [x, y] w = [b, b.flip] →
      y = x.flip ∧ PlainIsotopic [x, x.flip] []
        (braidSlices [x, x.flip] w ++ [⟨[], cap b, []⟩]) [⟨[], cap x, []⟩]
  | [], x, y, he => by
    obtain ⟨rfl, rfl⟩ : x = b ∧ y = b.flip := by simpa [braidEnds] using he
    exact ⟨rfl, by
      simpa [braidSlices] using PlainIsotopic.refl (κ := Unit) (s := [x, x.flip]) (t := [])
        (w := [⟨[], cap x, []⟩])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])⟩
  | (i, o) :: w, x, y, he => by
    obtain rfl : i = 0 := Fin.ext (by omega)
    have hlen : (braidEnds [x, y] w).length = 2 := by simp
    obtain ⟨p, q, hpq⟩ := List.length_eq_two.1 hlen
    simp only [braidEnds, hpq] at he
    obtain ⟨rfl, rfl⟩ : q = b ∧ p = b.flip := by simpa [swapAt] using he
    obtain ⟨rfl, hiso⟩ := exists_braid_cap q.flip w x y (by simpa [TangleEnd.flip] using hpq)
    refine ⟨rfl, ?_⟩
    have hw := isPath_braidSlices (Coupon := NoCoupon Unit) [x, x.flip] w
    rw [hpq] at hw
    have ht := plainIsotopic_cap_turn q.flip o
    simp only [show q.flip.flip = q from by simp [TangleEnd.flip]] at ht
    have := ((PlainIsotopic.refl hw).append ht).trans hiso
    simpa [braidSlices, hpq, crossingAt] using this

/-- A minimum, and a second one among its two ends, are the minima of a plat. -/
theorem exists_platCups (a b : TangleEnd Unit) {l m : List (TangleEnd Unit)}
    (he : l ++ m = [a, a.flip]) :
    ∃ h a' b', l ++ b :: b.flip :: m = platEnds h a' b' ∧
      PlainIsotopic [] (platEnds h a' b') ([⟨[], cup a, []⟩] ++ [⟨l, cup b, m⟩])
        (platCups h a' b') := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · obtain rfl : m = [a, a.flip] := by simpa using he
    refine ⟨false, b, a, rfl, ?_⟩
    have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have pb : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup b, []⟩] [b, b.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h := (wordIsotopic_comm pb pa []).symm.plain
    simp [Slice.whisker] at h
    simpa [platEnds, platCups] using h
  · obtain ⟨rfl, rfl⟩ : x = a ∧ m = [a.flip] := by simpa using he
    exact ⟨true, x, b, rfl, .refl (isPath_platCups true x b)⟩
  · obtain ⟨rfl, rfl, hlm⟩ : x = a ∧ y = a.flip ∧ l ++ m = [] := by simpa using he
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hlm
    exact ⟨false, x, b, rfl, .refl (isPath_platCups false x b)⟩

/-- A maximum, and one below it among its two ends, are the maxima of a plat above at most two
crossings. -/
theorem exists_platCaps (a c : TangleEnd Unit) {l m : List (TangleEnd Unit)}
    (he : l ++ m = [c, c.flip]) :
    ∃ (v : BraidWord 4) (a' b' : TangleEnd Unit),
      braidEnds (l ++ a :: a.flip :: m) v = platEnds true a' b' ∧
      PlainIsotopic (l ++ a :: a.flip :: m) [] ([⟨l, cap a, m⟩] ++ [⟨[], cap c, []⟩])
        (braidSlices (l ++ a :: a.flip :: m) v ++ platCaps a' b') := by
  have pc : IsPath (Coupon := NoCoupon Unit) [c, c.flip] [⟨[], cap c, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pa : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · obtain rfl : m = [c, c.flip] := by simpa using he
    refine ⟨[(0, true), (1, true)], c, a, by simp [braidEnds, swapAt, platEnds], ?_⟩
    have h := ((wordIsotopic_braidWord_natural_left true [c] pa).whisker [] [c.flip]).plain
    simp [braidWord, passRight, Slice.whisker] at h
    simpa [braidSlices, braidEnds, swapAt, crossingAt, Slice.whisker, platCaps] using
      h.append (PlainIsotopic.refl pc)
  · obtain ⟨rfl, rfl⟩ : x = c ∧ m = [c.flip] := by simpa using he
    exact ⟨[], x, a, rfl, .refl (isPath_platCaps x a)⟩
  · obtain ⟨rfl, rfl, hlm⟩ : x = c ∧ y = c.flip ∧ l ++ m = [] := by simpa using he
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hlm
    refine ⟨[(2, true), (1, true)], x, a, by simp [braidEnds, swapAt, platEnds], ?_⟩
    have h := ((wordIsotopic_braidWord_natural_right true [x.flip] pa).whisker [x] []).plain
    simp [braidWord, passRight, Slice.whisker] at h
    simpa [braidSlices, braidEnds, swapAt, crossingAt, Slice.whisker, platCaps] using
      h.append (PlainIsotopic.refl pc)

/-- A knot with the word of a minimum, two strands, a second minimum, four strands, a maximum, two
strands and a maximum is a plat. -/
theorem exists_isPlatOf {a b a₁ b₁ : TangleEnd Unit} {l m l₁ m₁ : List (TangleEnd Unit)}
    {w₁ w₃ : BraidWord 2} {w₂ : BraidWord 4} (h₁ : braidEnds [a, a.flip] w₁ = l ++ m)
    (h₂ : braidEnds (l ++ b :: b.flip :: m) w₂ = l₁ ++ a₁ :: a₁.flip :: m₁)
    (h₃ : braidEnds (l₁ ++ m₁) w₃ = [b₁, b₁.flip])
    (hK : K.HasWord ([⟨[], cup a, []⟩] ++ (braidSlices [a, a.flip] w₁ ++
      ([⟨l, cup b, m⟩] ++ (braidSlices (l ++ b :: b.flip :: m) w₂ ++
        ([⟨l₁, cap a₁, m₁⟩] ++ (braidSlices (l₁ ++ m₁) w₃ ++ [⟨[], cap b₁, []⟩]))))))) :
    ∃ β h, IsPlatOf K β h := by
  obtain ⟨a', hea, hbot⟩ := exists_cup_braid a w₁
  obtain ⟨x, y, hxy⟩ : ∃ x y, l₁ ++ m₁ = [x, y] := List.length_eq_two.1 (by
    have := congrArg List.length h₃
    simpa using this)
  obtain ⟨rfl, htop⟩ := exists_braid_cap b₁ w₃ x y (hxy ▸ h₃)
  have hlm : l ++ m = [a', a'.flip] := h₁.symm.trans hea
  obtain ⟨h, p, q, hpq, hcups⟩ := exists_platCups a' b hlm
  obtain ⟨v, p₁, q₁, hv, hcaps⟩ := exists_platCaps a₁ x hxy
  have pb : IsPath (Coupon := NoCoupon Unit) [a', a'.flip] [⟨l, cup b, m⟩]
      (platEnds h p q) := by
    rw [← hlm, ← hpq]
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pa : IsPath (Coupon := NoCoupon Unit) (l₁ ++ a₁ :: a₁.flip :: m₁)
      [⟨l₁, cap a₁, m₁⟩] [x, x.flip] := by
    rw [← hxy]
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pw : IsPath (Coupon := NoCoupon Unit) (platEnds h p q)
      (braidSlices (platEnds h p q) w₂) (l₁ ++ a₁ :: a₁.flip :: m₁) := by
    rw [← hpq, ← h₂]
    exact isPath_braidSlices _ _
  refine ⟨_, h, v ++ w₂, p, q, p₁, q₁, rfl, by rw [braidEnds_append, ← hpq, h₂, hv],
    hK.congr ?_⟩
  rw [hxy, hpq]
  have e₁ := (hbot.append (PlainIsotopic.refl pb)).trans hcups
  have e₂ := (((PlainIsotopic.refl pa).append htop).trans hcaps)
  have e := e₁.append ((PlainIsotopic.refl pw).append e₂)
  simpa [platWord, braidSlices_append, ← hpq, h₂, List.append_assoc] using e

end Canon.BridgePlat
