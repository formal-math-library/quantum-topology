/-
A strand that comes from a disc and runs along its rim.
-/
import Canon.JonesUnknot.Proofs.Halves.Pass

/-!
# The strand of one end of a disc

The strand of one end of a disc crosses some of the next arcs on the rim, always above them or
always below them, and leaves.  If these are more than the remaining arcs on the rim, then the
diagram has more crossings than necessary.

## Main definitions and results

* `RefinedNotions.JonesUnknot.Disc.hanging`: the disc with the strand.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.shrinks_hanging`: the strand has a shorter way.
* `RefinedNotions.JonesUnknot.isRelation_hanging`, `RefinedNotions.JonesUnknot.isRelation_hanging_three`:
  discs with four and with six ends, in letters.
-/

open Canon Diagram RefinedNotions.PassMove

namespace RefinedNotions.JonesUnknot

variable {X : Disc} {b : Bool} {m p : ℕ} {P : PD} {φ : ℕ → P.Dart}

namespace Disc

/-- The disc together with the strand of its first end, which crosses the next `p + 1` arcs on the
rim, above them if `b` holds and below them otherwise. -/
def hanging (X : Disc) (b : Bool) : ℕ → Disc
  | 0 => X.attach 2 b
  | p + 1 => ((X.hanging b p).rotate 1).attach 2 b

theorem size_hanging (X : Disc) (b : Bool) : ∀ p, (X.hanging b p).size = X.size + (p + 1)
  | 0 => rfl
  | p + 1 => congrArg (· + 1) (size_hanging X b p)

theorem IsWellFormed.hanging (hX : X.IsWellFormed) (b : Bool) : ∀ p, (X.hanging b p).IsWellFormed
  | 0 => hX.attach (by norm_num) b
  | p + 1 => ((IsWellFormed.hanging hX b p).rotate 1).attach (by norm_num) b

/-- The rim begins with the last arc under the strand and the end of the strand. -/
theorem rim_hanging (hp : p + 1 < X.rim.length) : (X.hanging b p).rim =
    (4 * (X.size + p) + 2) :: (4 * (X.size + p) + 3) :: (X.rim.drop (p + 2) ++
      (List.range p).map fun i => 4 * (X.size + i) + 2) := by
  induction p with
  | zero => simp [hanging, attach, List.range']
  | succ p ih =>
    have h := ih (by omega)
    obtain ⟨y, hy⟩ : ∃ y, X.rim.drop (p + 2) = y :: X.rim.drop (p + 3) :=
      ⟨_, List.drop_eq_getElem_cons hp⟩
    rw [hanging, attach, rotate, h, size_hanging, hy, List.range_succ]
    simp [List.range', add_assoc]

/-- The strand comes from the first end and crosses the next arcs. -/
theorem IsPlaced.of_hanging (hX : X.IsWellFormed) (hp : p + 1 < X.rim.length)
    (h : (X.hanging b p).IsPlaced P φ) : X.IsPlaced P φ ∧
      (∀ i ≤ p, (X.rotate 1).IsCrossedAt b P φ i) ∧
        ∀ x, X.rim.head? = some x → P.edge (φ x) = φ (4 * X.size + 1) := by
  induction p with
  | zero =>
    obtain ⟨x, y, l, hr⟩ : ∃ x y l, X.rim = x :: y :: l := by
      match X.rim, hp with
      | x :: y :: l, _ => exact ⟨x, y, l, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := (isPlaced_attach_iff hX (by norm_num) hp).1 h
    simp only [hr, List.range', List.take, List.map, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.cons.injEq, and_true] at h5
    refine ⟨h1, fun i hi => ?_, fun z hz => ?_⟩
    · obtain rfl := Nat.le_zero.1 hi
      refine ⟨h2, h3, h4, fun d hd => ?_, fun j hj => by lia⟩
      obtain rfl : y = d := by simpa [Disc.rotate, hr] using hd
      exact h5.1.symm
    · obtain rfl : x = z := by simpa [hr] using hz
      exact h5.2.symm
  | succ p ih =>
    obtain ⟨y, hy⟩ : ∃ y, X.rim.drop (p + 2) = y :: X.rim.drop (p + 3) :=
      ⟨_, List.drop_eq_getElem_cons hp⟩
    have hr := rim_hanging (X := X) (b := b) (p := p) (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := (isPlaced_attach_iff ((hX.hanging b p).rotate 1)
      (by norm_num) (by simp [length_rim_rotate, hr])).1 h
    obtain ⟨h6, h7, h8⟩ := ih (by omega) (isPlaced_rotate_iff.1 h1)
    refine ⟨h6, fun i hi => ?_, h8⟩
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact h7 i (by lia)
    rw [Disc.rotate, size_hanging] at h2 h3 h4 h5
    rw [hr, hy] at h5
    simp [List.range'] at h5
    refine ⟨h2, h3, h4, fun d hd => ?_, fun j hj => ?_⟩
    · have h9 : X.rim[p + 2]? = some d := by
        rwa [Disc.rotate, List.getElem?_rotate (by omega), Nat.mod_eq_of_lt (by omega)] at hd
      rw [← List.head?_drop, hy] at h9
      obtain rfl : y = d := Option.some.inj h9
      exact h5.1.symm
    · obtain rfl : p = j := by lia
      exact h5.2.symm

theorem mirror_hanging (X : Disc) (b : Bool) :
    ∀ p, (X.hanging b p).mirror = X.mirror.hanging (!b) p
  | 0 => X.mirror_attach 2 b
  | p + 1 => by
    rw [hanging, mirror_attach, mirror_rotate, mirror_hanging X b p]
    rfl

end Disc

/-- **The strand of one end** that crosses more than half of the other arcs on the rim of a disc has
a shorter way on the other side. -/
theorem Disc.IsGrown.shrinks_hanging (hX : X.IsGrown m) (hp : p + 1 < X.rim.length)
    (hlt : X.rim.length ≤ 2 * (p + 1)) (b : Bool) : (X.hanging b p).Shrinks := by
  have key : ∀ {X : Disc}, X.IsGrown m → p + 1 < X.rim.length → X.rim.length ≤ 2 * (p + 1) →
      (X.hanging true p).Shrinks := fun {X} hX hp hlt K B hK => by
    obtain ⟨x, l, hr⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt hp)
    obtain ⟨K', -, D, hD, φ, ψ, ho, hKD, hh, hmin⟩ := hK.exists_linkDiagram (4 * X.size + 3)
    obtain ⟨hφ, hc, hx⟩ := hh.left.of_hanging hX.isWellFormed hp
    obtain ⟨rest, hrun⟩ := exists_isRun_of_isCrossedAt hc ho (numCircles_gaussDiagram_eq_one hKD)
    obtain ⟨hn, hs⟩ := isSwept_of_isCrossedAt hc ho (hX.rotate 1)
      (by rw [Disc.length_rim_rotate]; lia) (hφ.rotate 1) hrun
    -- the strand need not pass the arc from which it comes
    have hF : (((X.rotate 1).rim.drop (p + 1)).map φ).reverse =
        φ x :: ((l.drop (p + 1)).map φ).reverse := by
      rw [hr, List.length_cons] at hp
      rw [Disc.rotate, hr, List.rotate_cons_succ, List.rotate_zero,
        List.drop_append_of_le_length (by lia)]
      simp
    rw [hF] at hn hs
    replace hs := hs.first hrun (c := (φ (4 * X.size)).1)
      (by simp [List.range_succ_eq_map, Disc.rotate])
      (Eq.trans (hx x (by rw [hr]; rfl)) (slots_of_isCrossedAt hc ho (Nat.zero_le p)).2.1) hn
    obtain ⟨G, e, hG, hcard⟩ := exists_isOfWord_swept hrun (List.nodup_cons.1 hn).2 hs.1
    have := numCrossings_le_of_isVirtuallyEquivalent hKD hmin (hs.2 G e hG)
    rw [hr, List.length_cons] at hlt hp
    simp only [List.length_map, List.length_range, List.length_reverse, List.length_drop] at hcard
    omega
  cases b
  · have := (key hX.mirror hp hlt).mirror
    rwa [Disc.mirror_hanging, X.mirror_mirror] at this
  · exact key hX hp hlt

/-- The strand over the first arc, in letters. -/
theorem Disc.act_eq_hanging (A : Disc) {h : ℕ} (hh : h % 6 / 2 = 1) :
    A.act h = (A.rotate (h / 6)).hanging (h % 2 == 1) 0 := by
  rw [act, hh]
  rfl

/-- The strand over one more arc, in letters. -/
theorem Disc.hanging_act (X : Disc) (p : ℕ) {b : ℕ} (hb : b < 2) :
    (X.hanging (b == 1) p).act (8 + b) = X.hanging (b == 1) (p + 1) := by
  rw [act, show (8 + b) / 6 = 1 by omega, show (8 + b) % 6 / 2 = 1 by omega,
    show (8 + b) % 2 = b by omega]
  rfl

/-- **The strand of one end of a disc with four ends** does not pass above the next two arcs on the
rim, nor below both of them. -/
theorem isRelation_hanging {h : ℕ} (hh : h % 6 / 2 = 1) : IsRelation 4 [h] (8 + h % 2) [] 32 := by
  intro A k hA hm
  refine ⟨by rw [hm]; exact ⟨by norm_num, by lia, trivial⟩, trivial, fun h => absurd h (by simp),
    fun _ => ?_⟩
  change ((A.act h).act _).Shrinks
  rw [A.act_eq_hanging hh, Disc.hanging_act _ 0 (Nat.mod_lt _ two_pos)]
  exact (hA.rotate _).shrinks_hanging (by rw [Disc.length_rim_rotate, hm]; norm_num)
    (by rw [Disc.length_rim_rotate, hm]) _

/-- **The strand of one end of a disc with six ends** does not pass above the next three arcs on the
rim, nor below all of them. -/
theorem isRelation_hanging_three {h : ℕ} (hh : h % 6 / 2 = 1) :
    IsRelation 6 [h, 8 + h % 2] (8 + h % 2) [] 32 := by
  intro A k hA hm
  refine ⟨by rw [hm]; exact ⟨by norm_num, by lia, by lia, trivial⟩, trivial,
    fun h => absurd h (by simp), fun _ => ?_⟩
  change (((A.act h).act _).act _).Shrinks
  rw [A.act_eq_hanging hh, Disc.hanging_act _ 0 (Nat.mod_lt _ two_pos),
    Disc.hanging_act _ 1 (Nat.mod_lt _ two_pos)]
  exact (hA.rotate _).shrinks_hanging (by rw [Disc.length_rim_rotate, hm]; norm_num)
    (by rw [Disc.length_rim_rotate, hm]) _

end RefinedNotions.JonesUnknot
