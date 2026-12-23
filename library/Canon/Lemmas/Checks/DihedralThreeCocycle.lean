/-
Shadow colourings of link diagrams, and the values of their state sum on the torus links `T(2, n)`.
-/
import Canon.Algebra.Quandle.DihedralCocycle
import Canon.Braid.ClosureDiagram
import Canon.Diagram.QuandleCocycle
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Shadow colourings and the `3`-cocycle of the dihedral quandle of order three

A shadow colouring of a diagram gives elements of a quandle to its arcs and to the regions of the
plane, and a quandle `3`-cocycle weighs every crossing by the colours of a region and of two arcs
there.  Rourke and Sanderson showed in this way, with the `3`-cocycle of the dihedral quandle of
order three, that the trefoil is not its own mirror image, and Carter and his coauthors computed
the state sum of all torus links `T(2, n)`.

## Main definitions

* `ShadowColouring`: shadow colourings of an oriented diagram.
* `shadowStateSum`: the state sum of a function of three colours.
* `torusLink n b`: the closure of the `n`-th power of the generator of the braid group on two
  strands, or of its inverse.

## Main results

* `exists_ne_iff_three_dvd`: the torus link `T(2, n)` is `3`-colourable exactly when `3 ∣ n`.
* `shadowStateSum_torusLink`: the state sum of `T(2, 3 k)` is `9 + 18 t ^ k`, and that of its
  mirror image `9 + 18 t ^ (-k)`.
* `shadowStateSum_trefoil_ne_mirror`: it tells the trefoil from its mirror image.
-/

open Quandles Diagram Diagram.PD Braid

namespace Checks.DihedralThreeCocycle

/-! ### Shadow colourings -/

section Shadow

variable {D : PD} {o : D.Orientation} {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-- A shadow colouring of the oriented diagram `(D, o)` by the quandle `X`: a colouring of its arcs
together with an element of `X` for every region.  When the normal of an arc of colour `y`, on its
left, points from a region of colour `x` to another one, that one has the colour `x * y`, which is
`y ◃ x`.

The colour of a region is recorded at each of its corners, and the corner between a dart and the
next dart counterclockwise carries the name of the first.  The diagram is meant to be connected
and to have crossings: then its regions are the cycles of corners. -/
@[ext]
structure ShadowColouring (D : PD) (o : D.Orientation) (X : Type*) [Quandle X] extends
    D.QuandleColouring o X where
  /-- The colour of the region at the corner that follows a dart counterclockwise. -/
  region (d : D.Dart) : X
  /-- The two corners on one side of an edge belong to the same region. -/
  region_edge : ∀ d, region (D.rotPerm.symm (D.edge d)) = region d
  /-- The rule for the two regions beside an arc. -/
  region_act : ∀ d, o.out d = true → region d = dart d ◃ region (D.rotPerm.symm d)

/-- The rule for the two regions beside an arc, at its end. -/
theorem ShadowColouring.region_act_end (C : ShadowColouring D o X) {d : D.Dart}
    (h : o.out d = false) : C.region (D.rotPerm.symm d) = C.dart d ◃ C.region d := by
  have h1 := C.region_act (D.edge d) (by rw [o.out_edge, h]; rfl)
  have h2 := C.region_edge (D.edge d)
  rw [C.region_edge, C.dart_edge] at h1
  rwa [D.edge_edge, h1] at h2

instance [Finite X] : Finite (ShadowColouring D o X) :=
  Finite.of_injective
    (fun C : ShadowColouring D o X => (C.toQuandleColouring, C.region)) fun C C' h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      cases C
      cases C'
      simp only at h1 h2
      subst h1 h2
      rfl

/-- At the crossing `c`, the corner from which the normals of both strands point away: it lies on
the right of the over strand and of the under strand. -/
def sourceCorner (D : PD) (o : D.Orientation) (c : D.Crossing) : D.Dart :=
  if o.out (D.rightUnderDart o c) then D.rotPerm.symm (D.rightUnderDart o c)
  else D.rightUnderDart o c

/-- The weight of the crossing `c` in a shadow colouring: `θ` at the colours of the region from
which both normals point away, of the under arc on the right of the over strand and of the over
strand, raised to the sign of the crossing. -/
def ShadowColouring.weight (θ : X → X → X → G) (C : ShadowColouring D o X) (c : D.Crossing) : G :=
  θ (C.region (sourceCorner D o c)) (C.dart (D.rightUnderDart o c))
    (C.dart (D.rot (D.rightUnderDart o c))) ^ D.sign o c

/-- The state sum of `θ` over the shadow colourings of an oriented diagram. -/
noncomputable def shadowStateSum [Finite X] (θ : X → X → X → G) (D : PD) (o : D.Orientation) :
    MonoidAlgebra ℤ G :=
  haveI := Fintype.ofFinite (ShadowColouring D o X)
  ∑ C : ShadowColouring D o X, MonoidAlgebra.single (∏ c, C.weight θ c) 1

end Shadow

/-! ### The torus links `T(2, n)` -/

/-- The word of the `n`-th power of the generator of the braid group on two strands, or of its
inverse if `b` is false. -/
def torusWord (n : ℕ) (b : Bool) : List (Fin (2 - 1) × Bool) := List.replicate n (0, b)

/-- The word of the torus link has `n` letters. -/
theorem length_torusWord (n : ℕ) (b : Bool) : (torusWord n b).length = n := List.length_replicate

/-- All letters of the word of the torus link are equal. -/
theorem get_torusWord (n : ℕ) (b : Bool) (c : Fin (torusWord n b).length) :
    (torusWord n b).get c = (0, b) :=
  List.eq_of_mem_replicate (List.get_mem _ c)

/-- The diagram of the torus link `T(2, n)`, or of its mirror image if `b` is false. -/
abbrev torusLink (n : ℕ) (b : Bool) : PD := closureDiagram (torusWord n b)

variable {n : ℕ} {b : Bool}

/-- Every letter crosses at both positions. -/
theorem lettersAt_torusWord {p : ℕ} (hp : p < 2) :
    lettersAt (torusWord n b) p = List.finRange (torusWord n b).length := by
  refine List.filter_eq_self.2 fun c _ => ?_
  rw [get_torusWord]
  simp
  omega

/-- The crossing after `c`. -/
def next (c : Fin (torusWord n b).length) : Fin (torusWord n b).length :=
  ⟨(c.val + 1) % (torusWord n b).length, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩

/-- At both positions the letter after `c` is the next one in cyclic order. -/
theorem nextLetterAt_torusWord {p : ℕ} (hp : p < 2) (c : Fin (torusWord n b).length) :
    nextLetterAt (torusWord n b) p c = next c := by
  have h := List.formPerm_apply_getElem (List.finRange (torusWord n b).length)
    (List.nodup_finRange _) c.val (by simp)
  rw [nextLetterAt, lettersAt_torusWord hp]
  refine Eq.trans ?_ (h.trans ?_)
  · simp
  · exact Fin.ext (by simp [next])

/-- Above a crossing the dart at the position `0`, on the left, is `2`, and the dart on the right is
`1`. -/
theorem dartAt_torusWord (c : Fin (torusWord n b).length) (p : ℕ) :
    dartAt (torusWord n b) c p false = if p = 0 then 2 else 1 := by
  unfold dartAt
  rw [get_torusWord]
  rfl

/-- The right arc below a crossing leads to the next crossing. -/
theorem edge_zero (c : Fin (torusWord n b).length) :
    closureEdge (torusWord n b) (c, 0) = (next c, 1) := by
  have h : dartPosition (torusWord n b) (c, 0) = 1 := by
    rw [dartPosition, if_pos (Or.inl rfl), get_torusWord]
    rfl
  rw [closureEdge, if_pos (Or.inl rfl), h, nextLetterAt_torusWord one_lt_two, dartAt_torusWord]
  rfl

/-- The left arc below a crossing leads to the next crossing. -/
theorem edge_three (c : Fin (torusWord n b).length) :
    closureEdge (torusWord n b) (c, 3) = (next c, 2) := by
  have h : dartPosition (torusWord n b) (c, 3) = 0 := by
    rw [dartPosition, if_neg (by simp; decide), get_torusWord]
    rfl
  rw [closureEdge, if_pos (Or.inr rfl), h, nextLetterAt_torusWord two_pos, dartAt_torusWord]
  rfl

/-- A symmetric property of the ends of an edge holds for all edges when it holds for those that
begin below a crossing. -/
theorem forall_edge {P : Fin (torusWord n b).length × ZMod 4 →
      Fin (torusWord n b).length × ZMod 4 → Prop}
    (hP : ∀ d e, P d e → P e d) (h0 : ∀ c, P (c, 0) (next c, 1)) (h3 : ∀ c, P (c, 3) (next c, 2))
    (d : Fin (torusWord n b).length × ZMod 4) : P d (closureEdge (torusWord n b) d) := by
  have key : ∀ d : Fin (torusWord n b).length × ZMod 4, d.2 = 0 ∨ d.2 = 3 →
      P d (closureEdge (torusWord n b) d) := by
    rintro ⟨c, j⟩ (h | h) <;> change j = _ at h <;> subst h
    · rw [edge_zero]
      exact h0 c
    · rw [edge_three]
      exact h3 c
  by_cases hd : d.2 = 0 ∨ d.2 = 3
  · exact key d hd
  · have h := hP _ _ (key _ (by rw [closureEdge_below_iff]; exact hd))
    rwa [closureEdge_closureEdge] at h

/-- The torus link has no components without crossings, when `n` is positive. -/
theorem loops_torusLink (hn : 0 < n) : (torusLink n b).loops = 0 := by
  change Finset.card (Finset.univ.filter fun p : Fin 2 => ∀ a ∈ torusWord n b,
    p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1) = 0
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p h => ?_)
  have := (Finset.mem_filter.1 h).2 (0, b) (List.mem_replicate.2 ⟨hn.ne', rfl⟩)
  have hp := p.isLt
  simp at this
  omega

/-- The orientation of the torus link along the braid. -/
abbrev torusOrientation (n : ℕ) (b : Bool) : (torusLink n b).Orientation :=
  closureOrientation (torusWord n b)

/-- The strand through the darts `1` and `3` of a crossing is the over strand exactly when `b` is
true. -/
theorem isOver_torusLink (c : Fin (torusWord n b).length) (j : ZMod 4) :
    (torusLink n b).isOver (c, j) = (decide (j = 1 ∨ j = 3) == b) := by
  change (decide (j = 1 ∨ j = 3) == ((torusWord n b).get c).2) = _
  rw [get_torusWord]

/-- The strand through the odd darts is the over strand exactly when `b` is true. -/
theorem oddOver_torusLink (c : Fin (torusWord n b).length) : (torusLink n b).oddOver c = b :=
  (isOver_torusLink c 1).trans (by cases b <;> rfl)

/-- The end of the under strand on the right of the over strand. -/
theorem rightUnderDart_torusLink (c : Fin (torusWord n b).length) :
    (torusLink n b).rightUnderDart (torusOrientation n b) c = (c, cond b 2 3) := by
  unfold rightUnderDart
  rw [oddOver_torusLink]
  cases b <;> rfl

/-- The corner from which both normals point away lies on the left of the braid. -/
theorem sourceCorner_torusLink (c : Fin (torusWord n b).length) :
    sourceCorner (torusLink n b) (torusOrientation n b) c = (c, 2) := by
  unfold sourceCorner
  rw [rightUnderDart_torusLink]
  cases b <;> rfl

/-- Every crossing has the sign `1`, and the sign `-1` in the mirror image. -/
theorem sign_torusLink (c : Fin (torusWord n b).length) :
    (torusLink n b).sign (torusOrientation n b) c = cond b 1 (-1) := by
  unfold sign
  rw [oddOver_torusLink]
  cases b <;> rfl

/-! ### Colourings by the dihedral quandle of order three -/

/-- The strands on the left of the braid have the colours `x`, `x + δ`, `x + 2 δ` and so on, and
those on the right the colour of the next, or of the previous, strand on the left: the colours of
the four darts of the crossing `c`. -/
def dartColour (x δ : ZMod 3) (d : Fin (torusWord n b).length × ZMod 4) : ZMod 3 :=
  (![x + (d.1.val + 1 + cond b 1 (-1)) * δ, x + (d.1.val + cond b 1 (-1)) * δ, x + d.1.val * δ,
    x + (d.1.val + 1) * δ] : Fin 4 → ZMod 3) d.2

/-- The colours of the regions at the four corners of the crossing `c`, when the region on the left
of the braid has the colour `r`. -/
def cornerColour (r x δ : ZMod 3) (d : Fin (torusWord n b).length × ZMod 4) : ZMod 3 :=
  (![r + 2 * cond b 1 (-1) * δ, 2 * (x + d.1.val * δ) - r, r, 2 * (x + (d.1.val + 1) * δ) - r] :
    Fin 4 → ZMod 3) d.2

/-- The four residues modulo four. -/
theorem eq_or_eq (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j
  decide

/-- For `n` a multiple of three the number of the next crossing is one more modulo three. -/
theorem natCast_next (h3 : 3 ∣ n) (c : Fin (torusWord n b).length) :
    ((next c).val : ZMod 3) = c.val + 1 := by
  have h : ∀ m, m = n → ((c.val + 1) % m : ℕ) = ((c.val + 1 : ℕ) : ZMod 3) := by
    rintro m rfl
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ h3]
  rw [next, h _ (length_torusWord n b)]
  push_cast
  rfl

/-- The colouring of a torus link `T(2, n)`, for `n` a multiple of `3`, by an arithmetic
progression. -/
def progression (h3 : 3 ∣ n) (hn : 0 < n) (r x δ : ZMod 3) :
    ShadowColouring (torusLink n b) (torusOrientation n b) (Quandle.Dihedral 3) where
  dart := dartColour x δ
  loop i := (finCongr (loops_torusLink hn) i).elim0
  region := cornerColour r x δ
  dart_edge := forall_edge (P := fun d e => dartColour x δ e = dartColour x δ d)
    (fun _ _ h => h.symm)
    (fun c => by
      change x + ((next c).val + cond b 1 (-1)) * δ = x + (c.val + 1 + cond b 1 (-1)) * δ
      rw [natCast_next h3])
    (fun c => by
      change x + (next c).val * δ = x + (c.val + 1) * δ
      rw [natCast_next h3])
  dart_opp := by
    rintro ⟨c, j⟩ hj
    have hb : (decide (j = 1 ∨ j = 3) == b) = true := (isOver_torusLink c j).symm.trans hj
    obtain rfl | rfl | rfl | rfl := eq_or_eq j <;> cases b <;> try exact absurd hb (by decide)
    · change x + c.val * δ = x + (c.val + 1 + -1) * δ
      ring
    · rfl
    · change x + (c.val + 1 + -1) * δ = x + c.val * δ
      ring
    · rfl
  dart_act c := by
    generalize hd : (torusLink n b).rightUnderDart (torusOrientation n b) c = d
    obtain rfl : d = (c, cond b 2 3) := hd.symm.trans (rightUnderDart_torusLink c)
    cases b
    · change x + (c.val + (-1)) * δ = 2 * (x + (c.val + 1 + (-1)) * δ) - (x + (c.val + 1) * δ)
      ring
    · change x + (c.val + 1 + 1) * δ = 2 * (x + (c.val + 1) * δ) - (x + c.val * δ)
      ring
  region_edge := fun d => (forall_edge (P := fun d e =>
      cornerColour r x δ (e.1, e.2 - 1) = cornerColour r x δ d ∧
        cornerColour r x δ (d.1, d.2 - 1) = cornerColour r x δ e) (fun _ _ h => h.symm)
    (fun c => by
      change r + 2 * cond b 1 (-1) * δ = r + 2 * cond b 1 (-1) * δ ∧
        2 * (x + (c.val + 1) * δ) - r = 2 * (x + (next c).val * δ) - r
      rw [natCast_next h3]
      exact ⟨rfl, rfl⟩)
    (fun c => by
      change 2 * (x + (next c).val * δ) - r = 2 * (x + (c.val + 1) * δ) - r ∧ r = r
      rw [natCast_next h3]
      exact ⟨rfl, rfl⟩) d).1
  region_act := by
    rintro ⟨c, j⟩ hj
    have hj' : decide (j = 0 ∨ j = 3) = true := hj
    obtain rfl | rfl | rfl | rfl := eq_or_eq j <;> try exact absurd hj' (by decide)
    · change r + 2 * cond b 1 (-1) * δ =
        2 * (x + (c.val + 1 + cond b 1 (-1)) * δ) - (2 * (x + (c.val + 1) * δ) - r)
      ring
    · rfl

/-- The rule at a crossing of a coloured torus link, in terms of the colours on the left. -/
theorem crossing_rule (C : QuandleColouring (torusLink n b) (torusOrientation n b)
      (Quandle.Dihedral 3)) (f : Fin (torusWord n b).length × ZMod 4 → ZMod 3) (hf : f = C.dart)
    (c : Fin (torusWord n b).length) :
    f (c, 1) = cond b (f (c, 3)) (2 * f (c, 2) - f (c, 3)) ∧
      f (c, 0) = cond b (2 * f (c, 3) - f (c, 2)) (f (c, 2)) := by
  have hover : ∀ j : ZMod 4, (decide (j = 1 ∨ j = 3) == b) = true → f (c, j + 2) = f (c, j) := by
    intro j hj
    rw [hf]
    exact C.dart_opp (c, j) ((isOver_torusLink c j).trans hj)
  have hact := C.dart_act c
  rw [← hf] at hact
  generalize hd : (torusLink n b).rightUnderDart (torusOrientation n b) c = d at hact
  obtain rfl : d = (c, cond b 2 3) := hd.symm.trans (rightUnderDart_torusLink c)
  cases b
  · have h0 : f (c, 2) = f (c, 0) := hover 0 rfl
    have h1 : f (c, 1) = 2 * f (c, 0) - f (c, 3) := hact
    exact ⟨by rw [h1, h0]; rfl, h0.symm⟩
  · have h0 : f (c, 3) = f (c, 1) := hover 1 rfl
    exact ⟨h0.symm, hact⟩

/-- The colours on the left of the braid form an arithmetic progression. -/
theorem colour_left (C : QuandleColouring (torusLink n b) (torusOrientation n b)
      (Quandle.Dihedral 3)) (f : Fin (torusWord n b).length × ZMod 4 → ZMod 3) (hf : f = C.dart)
    {a : Fin (torusWord n b).length} (ha : a.val = 0) (m : ℕ) (hm : m < (torusWord n b).length) :
    f (⟨m, hm⟩, 2) = f (a, 2) + m * (f (a, 3) - f (a, 2)) ∧
      f (⟨m, hm⟩, 3) = f (a, 2) + (m + 1) * (f (a, 3) - f (a, 2)) := by
  induction m with
  | zero =>
    obtain rfl : a = ⟨0, hm⟩ := Fin.ext ha
    exact ⟨by push_cast; ring, by push_cast; ring⟩
  | succ m ih =>
    have hm' : m < (torusWord n b).length := by omega
    obtain ⟨h2, h3⟩ := ih hm'
    have hnext : next ⟨m, hm'⟩ = (⟨m + 1, hm⟩ : Fin (torusWord n b).length) :=
      Fin.ext (Nat.mod_eq_of_lt hm)
    have e0 : f (⟨m + 1, hm⟩, 1) = f (⟨m, hm'⟩, 0) := by
      rw [← hnext, ← edge_zero, hf]
      exact C.dart_edge (⟨m, hm'⟩, 0)
    have e3 : f (⟨m + 1, hm⟩, 2) = f (⟨m, hm'⟩, 3) := by
      rw [← hnext, ← edge_three, hf]
      exact C.dart_edge (⟨m, hm'⟩, 3)
    have r1 := (crossing_rule C f hf ⟨m + 1, hm⟩).1
    have r0 := (crossing_rule C f hf ⟨m, hm'⟩).2
    rw [e0, r0, e3] at r1
    rw [e3]
    refine ⟨by rw [h3]; push_cast; ring, ?_⟩
    cases b
    · change f (⟨m, hm'⟩, 2) = 2 * f (⟨m, hm'⟩, 3) - f (⟨m + 1, hm⟩, 3) at r1
      push_cast
      linear_combination 2 * h3 - h2 + r1
    · change 2 * f (⟨m, hm'⟩, 3) - f (⟨m, hm'⟩, 2) = f (⟨m + 1, hm⟩, 3) at r1
      push_cast
      linear_combination 2 * h3 - h2 - r1

/-- The first crossing. -/
def firstCrossing (hn : 0 < n) : Fin (torusWord n b).length :=
  ⟨0, (length_torusWord n b).symm ▸ hn⟩

/-- A colouring of a torus link is given by an arithmetic progression. -/
theorem dart_eq (hn : 0 < n) (C : QuandleColouring (torusLink n b) (torusOrientation n b)
      (Quandle.Dihedral 3)) (f : Fin (torusWord n b).length × ZMod 4 → ZMod 3) (hf : f = C.dart) :
    f = dartColour (f (firstCrossing hn, 2))
      (f (firstCrossing hn, 3) - f (firstCrossing hn, 2)) := by
  funext ⟨c, j⟩
  obtain ⟨h2, h3⟩ := colour_left C f hf (a := firstCrossing hn) rfl c.val c.isLt
  obtain ⟨h1, h0⟩ := crossing_rule C f hf c
  generalize f (firstCrossing hn, 2) = x at h2 h3 ⊢
  generalize f (firstCrossing hn, 3) - x = δ at h2 h3 ⊢
  obtain rfl | rfl | rfl | rfl := eq_or_eq j
  · change f (c, 0) = x + (c.val + 1 + cond b 1 (-1)) * δ
    cases b
    · change f (c, 0) = f (c, 2) at h0
      change f (c, 0) = x + (c.val + 1 + -1) * δ
      linear_combination h0 + h2
    · change f (c, 0) = 2 * f (c, 3) - f (c, 2) at h0
      change f (c, 0) = x + (c.val + 1 + 1) * δ
      linear_combination h0 + 2 * h3 - h2
  · change f (c, 1) = x + (c.val + cond b 1 (-1)) * δ
    cases b
    · change f (c, 1) = 2 * f (c, 2) - f (c, 3) at h1
      change f (c, 1) = x + (c.val + -1) * δ
      linear_combination h1 + 2 * h2 - h3
    · exact h1.trans h3
  · exact h2
  · exact h3

/-- The torus link `T(2, n)` is `3`-colourable exactly when `n` is a multiple of `3`. -/
theorem exists_ne_iff_three_dvd (hn : 0 < n) :
    (∃ C : QuandleColouring (torusLink n b) (torusOrientation n b) (Quandle.Dihedral 3),
      ∃ d e, C.dart d ≠ C.dart e) ↔ 3 ∣ n := by
  constructor
  · rintro ⟨C, d, e, hde⟩
    by_contra h3
    obtain ⟨f, hf⟩ : ∃ f : Fin (torusWord n b).length × ZMod 4 → ZMod 3, f = C.dart := ⟨_, rfl⟩
    have hlen := length_torusWord n b
    have hlast : n - 1 < (torusWord n b).length := by omega
    have hnext : next ⟨n - 1, hlast⟩ = firstCrossing hn :=
      Fin.ext (show (n - 1 + 1) % (torusWord n b).length = 0 by
        rw [hlen, Nat.sub_add_cancel hn, Nat.mod_self])
    have h1 := (colour_left C f hf (a := firstCrossing hn) rfl (n - 1) hlast).2
    have h2 : f (firstCrossing hn, 2) = f (⟨n - 1, hlast⟩, 3) := by
      rw [← hnext, ← edge_three, hf]
      exact C.dart_edge (⟨n - 1, hlast⟩, 3)
    have hn' : ((n - 1 : ℕ) : ZMod 3) + 1 = n := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    have h0 : (n : ZMod 3) ≠ 0 := fun h => h3 ((ZMod.natCast_eq_zero_iff n 3).1 h)
    have hδ : f (firstCrossing hn, 3) - f (firstCrossing hn, 2) = 0 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine (mul_eq_zero.1 (?_ : (n : ZMod 3) * _ = 0)).resolve_left h0
      rw [← h2, hn'] at h1
      linear_combination -h1
    have hconst : ∀ d, f d = f (firstCrossing hn, 2) := by
      rintro ⟨c, j⟩
      rw [dart_eq hn C f hf, hδ]
      obtain rfl | rfl | rfl | rfl := eq_or_eq j <;> simp [dartColour]
    exact hde (hf ▸ (hconst d).trans (hconst e).symm)
  · intro h3
    refine ⟨(progression h3 hn 0 0 1).toQuandleColouring, (firstCrossing hn, 2),
      (firstCrossing hn, 3), ?_⟩
    change (0 : ZMod 3) + (0 : ℕ) * 1 ≠ 0 + ((0 : ℕ) + 1) * 1
    decide

/-- The shadow colourings of a torus link with a multiple of three crossings are those by
arithmetic progressions. -/
theorem bijective_progression (h3 : 3 ∣ n) (hn : 0 < n) :
    Function.Bijective fun p : ZMod 3 × ZMod 3 × ZMod 3 =>
      progression (b := b) h3 hn p.1 p.2.1 p.2.2 := by
  constructor
  · rintro ⟨r, x, δ⟩ ⟨r', x', δ'⟩ h
    have hr : r = r' := congrFun (congrArg ShadowColouring.region h) (firstCrossing hn, 2)
    have hd := congrArg (fun C => C.toQuandleColouring.dart) h
    have h2 : x + (0 : ℕ) * δ = x' + (0 : ℕ) * δ' := congrFun hd (firstCrossing hn, 2)
    have h3 : x + ((0 : ℕ) + 1) * δ = x' + ((0 : ℕ) + 1) * δ' := congrFun hd (firstCrossing hn, 3)
    obtain rfl : x = x' := by simpa using h2
    obtain rfl : δ = δ' := by simpa using h3
    rw [hr]
  · intro C
    obtain ⟨f, hf⟩ : ∃ f : Fin (torusWord n b).length × ZMod 4 → ZMod 3, f = C.dart := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : Fin (torusWord n b).length × ZMod 4 → ZMod 3, g = C.region := ⟨_, rfl⟩
    refine ⟨(g (firstCrossing hn, 2), f (firstCrossing hn, 2),
      f (firstCrossing hn, 3) - f (firstCrossing hn, 2)), ?_⟩
    have hdart := dart_eq hn C.toQuandleColouring f hf
    have hleft : ∀ (m : ℕ) (hm : m < (torusWord n b).length),
        g (⟨m, hm⟩, 2) = g (firstCrossing hn, 2) := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro hm
        have hm' : m < (torusWord n b).length := by omega
        have hnext : next ⟨m, hm'⟩ = (⟨m + 1, hm⟩ : Fin (torusWord n b).length) :=
          Fin.ext (Nat.mod_eq_of_lt hm)
        have h : g ((closureEdge _ (closureEdge (torusWord n b) (⟨m, hm'⟩, 3))).1,
            (closureEdge _ (closureEdge (torusWord n b) (⟨m, hm'⟩, 3))).2 - 1) =
            g (closureEdge (torusWord n b) (⟨m, hm'⟩, 3)) := by
          rw [hg]
          exact C.region_edge (closureEdge (torusWord n b) (⟨m, hm'⟩, 3))
        rw [closureEdge_closureEdge, edge_three, hnext] at h
        exact h.symm.trans (ih hm')
    have hregion : g = cornerColour (g (firstCrossing hn, 2)) (f (firstCrossing hn, 2))
        (f (firstCrossing hn, 3) - f (firstCrossing hn, 2)) := by
      funext ⟨c, j⟩
      have h2 := hleft c.val c.isLt
      have h1 : g (c, 1) = 2 * f (c, 2) - g (c, 2) := by
        rw [hf, hg]
        exact C.region_act_end (d := (c, 2)) rfl
      have h3 : g (c, 3) = 2 * f (c, 3) - g (c, 2) := by
        rw [hf, hg]
        exact C.region_act (c, 3) rfl
      have h0 : g (c, 0) = 2 * f (c, 0) - g (c, 3) := by
        rw [hf, hg]
        exact C.region_act (c, 0) rfl
      have hc := fun j => congrFun hdart (c, j)
      rw [hc] at h0 h1 h3
      rw [h3] at h0
      rw [h2] at h0 h1 h3
      obtain rfl | rfl | rfl | rfl := eq_or_eq j
      · refine h0.trans ?_
        generalize f (firstCrossing hn, 2) = x
        generalize f (firstCrossing hn, 3) - x = δ
        generalize g (firstCrossing hn, 2) = r
        change 2 * (x + (c.val + 1 + cond b 1 (-1)) * δ) - (2 * (x + (c.val + 1) * δ) - r) =
          r + 2 * cond b 1 (-1) * δ
        ring
      · exact h1
      · exact h2
      · exact h3
    have hC : (progression (b := b) h3 hn (g (firstCrossing hn, 2)) (f (firstCrossing hn, 2))
        (f (firstCrossing hn, 3) - f (firstCrossing hn, 2))) = C := by
      refine ShadowColouring.ext (hdart.symm.trans hf) ?_ (hregion.symm.trans hg)
      exact funext fun i => (finCongr (loops_torusLink hn) i).elim0
    exact hC

/-! ### The state sum -/

/-- A product over `3 k` places of a function of the place modulo three. -/
theorem prod_eq_pow {M : Type*} [CommMonoid M] (g : ZMod 3 → M) (k : ℕ) :
    ∏ i ∈ Finset.range (3 * k), g i = (g 0 * g 1 * g 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : ((3 * k : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).2 ⟨k, rfl⟩
    rw [mul_add, mul_one, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, pow_succ, Nat.cast_add (3 * k) 2, Nat.cast_add (3 * k) 1, h0, zero_add, zero_add]
    simp only [mul_assoc]
    rfl

/-- The cocycle on residues modulo three. -/
def theta (x y z : ZMod 3) : Multiplicative (ZMod 3) := Quandle.dihedralThreeCocycle x y z

/-- The weights of the crossings in the colouring by an arithmetic progression. -/
def stepWeight (b : Bool) (r x δ c : ZMod 3) : Multiplicative (ZMod 3) :=
  cond b (theta r (x + c * δ) (x + (c + 1) * δ)) (theta r (x + (c + 1) * δ) (x + c * δ))⁻¹

/-- The weights of the crossings in the colouring by an arithmetic progression. -/
theorem weight_progression (h3 : 3 ∣ n) (hn : 0 < n) (r x δ : ZMod 3)
    (c : Fin (torusWord n b).length) :
    (progression (b := b) h3 hn r x δ).weight Quandle.dihedralThreeCocycle c =
      stepWeight b r x δ c.val := by
  unfold ShadowColouring.weight
  rw [sourceCorner_torusLink, rightUnderDart_torusLink, sign_torusLink]
  cases b
  · change theta r (x + (c.val + 1) * δ) (x + (c.val + 1 + -1) * δ) ^ (-1 : ℤ) = _
    rw [zpow_neg_one, add_neg_cancel_right]
    rfl
  · change theta r (x + c.val * δ) (x + (c.val + 1) * δ) ^ (1 : ℤ) = _
    rw [zpow_one]
    rfl

/-- Three successive crossings have the weight `1` together in a constant colouring, and `t` or its
inverse in any other. -/
theorem prod_stepWeight : ∀ (b : Bool) (r x δ : ZMod 3),
    stepWeight b r x δ 0 * stepWeight b r x δ 1 * stepWeight b r x δ 2 =
      if δ = 0 then 1 else Multiplicative.ofAdd (cond b 1 (-1)) := by
  decide

instance : Finite (Quandle.Dihedral 3) := inferInstanceAs (Finite (ZMod 3))

/-- The torus link `T(2, 3 k)` has the state sum `9 + 18 t ^ k` and its mirror image the state sum
`9 + 18 t ^ (-k)`. -/
theorem shadowStateSum_torusLink {k : ℕ} (hk : 0 < k) (b : Bool) :
    shadowStateSum Quandle.dihedralThreeCocycle (torusLink (3 * k) b)
        (torusOrientation (3 * k) b) =
      MonoidAlgebra.single 1 9 +
        MonoidAlgebra.single (Multiplicative.ofAdd (cond b 1 (-1) : ZMod 3) ^ k) 18 := by
  have h3 : 3 ∣ 3 * k := ⟨k, rfl⟩
  have hn : 0 < 3 * k := by omega
  have hw : ∀ p : ZMod 3 × ZMod 3 × ZMod 3,
      ∏ c, (progression (b := b) h3 hn p.1 p.2.1 p.2.2).weight Quandle.dihedralThreeCocycle c =
        (if p.2.2 = 0 then 1 else Multiplicative.ofAdd (cond b 1 (-1))) ^ k := by
    rintro ⟨r, x, δ⟩
    have hlen := congrArg (fun m => ∏ i ∈ Finset.range m, stepWeight b r x δ i)
      (length_torusWord (3 * k) b)
    refine (Finset.prod_congr rfl fun c _ => weight_progression h3 hn r x δ c).trans
      ((Fin.prod_univ_eq_prod_range (fun i => stepWeight b r x δ i) _).trans (hlen.trans ?_))
    rw [prod_eq_pow, prod_stepWeight]
  let _ := Fintype.ofFinite (ShadowColouring (torusLink (3 * k) b) (torusOrientation (3 * k) b)
    (Quandle.Dihedral 3))
  refine ((bijective_progression (b := b) h3 hn).sum_comp fun C => MonoidAlgebra.single
    (∏ c, C.weight Quandle.dihedralThreeCocycle c) (1 : ℤ)).symm.trans ?_
  simp only [hw]
  generalize (Multiplicative.ofAdd (cond b 1 (-1) : ZMod 3)) = t
  have hsum : ∑ δ : ZMod 3, MonoidAlgebra.single ((if δ = 0 then 1 else t) ^ k) (1 : ℤ) =
      MonoidAlgebra.single 1 1 + MonoidAlgebra.single (t ^ k) 2 := by
    change ∑ δ : Fin 3, _ = _
    rw [Fin.sum_univ_three]
    change MonoidAlgebra.single (1 ^ k) 1 + MonoidAlgebra.single (t ^ k) 1 +
      MonoidAlgebra.single (t ^ k) 1 = _
    rw [one_pow, add_assoc, ← MonoidAlgebra.single_add]
    rfl
  simp only [Fintype.sum_prod_type, hsum, Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [smul_smul, smul_add, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single]
  rfl

/-- The shadow state sum tells the trefoil `T(2, 3)` from its mirror image. -/
theorem shadowStateSum_trefoil_ne_mirror :
    shadowStateSum Quandle.dihedralThreeCocycle (torusLink 3 true) (torusOrientation 3 true) ≠
      shadowStateSum Quandle.dihedralThreeCocycle (torusLink 3 false)
        (torusOrientation 3 false) := by
  have h1 := shadowStateSum_torusLink one_pos true
  have h2 := shadowStateSum_torusLink one_pos false
  rw [mul_one, pow_one] at h1 h2
  rw [h1, h2]
  intro h
  exact absurd ((MonoidAlgebra.single_left_inj (by norm_num)).1 (add_left_cancel h)) (by decide)

end Checks.DihedralThreeCocycle
