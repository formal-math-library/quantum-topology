/-
Smoothing a crossing of a combinatorial link diagram commutes with erasing crossings elsewhere.
-/
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.MoveErase
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# Smoothing or changing a crossing away from erased crossings

A skein relation applied at a crossing of a diagram that lies away from a curl or from a face
with two sides leaves the curl or the face in place.  This file proves the statements on codes
behind this: the diagram in which strands have been pulled straight through some crossings is
smoothed, or changed, at another crossing by smoothing, or changing, the original diagram there.

## Main results

* `Diagram.PD.ErasesVia.crossingChange`: erasing crossings commutes with changing another
  crossing.
* `Diagram.PD.ErasesVia.resolve`: erasing crossings commutes with smoothing another crossing.
* `Diagram.PD.ErasesVia.resolve_carrying`: the same for diagrams whose darts carry directions.
* `Diagram.PD.addsCurl_resolve_of_erasesVia`, `Diagram.PD.addsBigon_resolve_of_erasesVia`: a
  curl and a face with two sides survive the two smoothings elsewhere.

## Implementation notes

The arcs of a smoothing and the arcs after strands are pulled straight are both obtained by
cutting pairs of darts out of a pairing (`Diagram.detach`).  Cuts at different crossings commute
(`Diagram.PD.detach_four_comm`), and so do the counts of the circles that they close up
(`Diagram.PD.detach_four_closed_comm`).  The statements about the arcs of a smoothing are needed
for other pairings of the darts of a code, such as its arcs with strands pulled straight, which
are not the arcs of a code; so the two arcs of a smoothing are cut out of an arbitrary pairing
(`Diagram.PD.smoothedArcs`, `Diagram.PD.smoothedClosed`).
-/

namespace Diagram

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- The number of pairs that are pairs already when two disjoint pairs are cut out of a pairing
one after the other does not depend on the order. -/
theorem detach_closed_comm (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {a b a' b' : α}
    (hab : a ≠ b) (ha'b' : a' ≠ b') (haa' : a ≠ a') (hab' : a ≠ b') (hba' : b ≠ a')
    (hbb' : b ≠ b') :
    (if e a = b then 1 else 0) + (if detach e a b a' = b' then 1 else 0) =
      (if e a' = b' then 1 else 0) + (if detach e a' b' a = b then 1 else 0) := by
  rw [detach_apply_eq_ite he hne hab, detach_apply_eq_ite he hne ha'b']
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  grind

end Detach

namespace PD

variable (D : PD)

/-- Two pairs of darts at a crossing `c` and two pairs of darts at another crossing `c'` can be
cut out of a pairing of the darts in either order. -/
theorem detach_four_comm {E : D.Dart → D.Dart} (hE : Function.Involutive E)
    (hne : ∀ d, E d ≠ d) {c c' : D.Crossing} (h : c ≠ c')
    {a b a₂ b₂ p q p₂ q₂ : D.Dart}
    (ha : a.1 = c) (hb : b.1 = c) (ha₂ : a₂.1 = c) (hb₂ : b₂.1 = c)
    (hp : p.1 = c') (hq : q.1 = c') (hp₂ : p₂.1 = c') (hq₂ : q₂.1 = c')
    (hab : a ≠ b) (ha₂b₂ : a₂ ≠ b₂) (hpq : p ≠ q) (hp₂q₂ : p₂ ≠ q₂) :
    detach (detach (detach (detach E a b) a₂ b₂) p q) p₂ q₂ =
      detach (detach (detach (detach E p q) p₂ q₂) a b) a₂ b₂ := by
  have hx : ∀ x y : D.Dart, x.1 = c → y.1 = c' → x ≠ y := fun x y hx hy hxy =>
    h (hx.symm.trans ((congrArg Prod.fst hxy).trans hy))
  have i1 := detach_involutive hE a b
  have m1 := detach_ne hne a b
  have i1' := detach_involutive hE p q
  have m1' := detach_ne hne p q
  have i2 := detach_involutive i1' a b
  have m2 := detach_ne m1' a b
  rw [detach_detach_comm i1 m1 ha₂b₂ hpq (hx _ _ ha₂ hp) (hx _ _ ha₂ hq) (hx _ _ hb₂ hp)
      (hx _ _ hb₂ hq),
    detach_detach_comm hE hne hab hpq (hx _ _ ha hp) (hx _ _ ha hq) (hx _ _ hb hp) (hx _ _ hb hq),
    detach_detach_comm i2 m2 ha₂b₂ hp₂q₂ (hx _ _ ha₂ hp₂) (hx _ _ ha₂ hq₂)
      (hx _ _ hb₂ hp₂) (hx _ _ hb₂ hq₂),
    detach_detach_comm i1' m1' hab hp₂q₂ (hx _ _ ha hp₂) (hx _ _ ha hq₂) (hx _ _ hb hp₂)
      (hx _ _ hb hq₂)]

/-- The number of pairs that are pairs already when two pairs of darts at a crossing `c` and two
pairs of darts at another crossing `c'` are cut out of a pairing one after the other does not
depend on the order of the two crossings. -/
theorem detach_four_closed_comm {E : D.Dart → D.Dart} (hE : Function.Involutive E)
    (hne : ∀ d, E d ≠ d) {c c' : D.Crossing} (h : c ≠ c')
    {a b a₂ b₂ p q p₂ q₂ : D.Dart}
    (ha : a.1 = c) (hb : b.1 = c) (ha₂ : a₂.1 = c) (hb₂ : b₂.1 = c)
    (hp : p.1 = c') (hq : q.1 = c') (hp₂ : p₂.1 = c') (hq₂ : q₂.1 = c')
    (hab : a ≠ b) (ha₂b₂ : a₂ ≠ b₂) (hpq : p ≠ q) (hp₂q₂ : p₂ ≠ q₂) :
    (if E a = b then 1 else 0) + (if detach E a b a₂ = b₂ then 1 else 0) +
        (if detach (detach E a b) a₂ b₂ p = q then 1 else 0) +
        (if detach (detach (detach E a b) a₂ b₂) p q p₂ = q₂ then 1 else 0) =
      (if E p = q then 1 else 0) + (if detach E p q p₂ = q₂ then 1 else 0) +
        (if detach (detach E p q) p₂ q₂ a = b then 1 else 0) +
        (if detach (detach (detach E p q) p₂ q₂) a b a₂ = b₂ then 1 else 0) := by
  have hx : ∀ x y : D.Dart, x.1 = c → y.1 = c' → x ≠ y := fun x y hx hy hxy =>
    h (hx.symm.trans ((congrArg Prod.fst hxy).trans hy))
  have i1 := detach_involutive hE a b
  have m1 := detach_ne hne a b
  have i1' := detach_involutive hE p q
  have m1' := detach_ne hne p q
  have i2 := detach_involutive i1' a b
  have m2 := detach_ne m1' a b
  -- the four exchanges of neighbouring pairs
  have s1 := detach_closed_comm i1 m1 ha₂b₂ hpq (hx _ _ ha₂ hp) (hx _ _ ha₂ hq)
    (hx _ _ hb₂ hp) (hx _ _ hb₂ hq)
  have e1 := detach_detach_comm i1 m1 ha₂b₂ hpq (hx _ _ ha₂ hp) (hx _ _ ha₂ hq)
    (hx _ _ hb₂ hp) (hx _ _ hb₂ hq)
  have s2 := detach_closed_comm hE hne hab hpq (hx _ _ ha hp) (hx _ _ ha hq) (hx _ _ hb hp)
    (hx _ _ hb hq)
  have e2 := detach_detach_comm hE hne hab hpq (hx _ _ ha hp) (hx _ _ ha hq) (hx _ _ hb hp)
    (hx _ _ hb hq)
  have s3 := detach_closed_comm i2 m2 ha₂b₂ hp₂q₂ (hx _ _ ha₂ hp₂) (hx _ _ ha₂ hq₂)
    (hx _ _ hb₂ hp₂) (hx _ _ hb₂ hq₂)
  have s4 := detach_closed_comm i1' m1' hab hp₂q₂ (hx _ _ ha hp₂) (hx _ _ ha hq₂)
    (hx _ _ hb hp₂) (hx _ _ hb hq₂)
  have e4 := detach_detach_comm i1' m1' hab hp₂q₂ (hx _ _ ha hp₂) (hx _ _ ha hq₂)
    (hx _ _ hb hp₂) (hx _ _ hb hq₂)
  rw [e1, e2]
  rw [e2] at s1
  rw [e4] at s3
  omega

variable (c : D.Crossing) (b : Bool)

/-- A pairing `E` of the darts of `D` with the two arcs of a smoothing of the crossing `c` cut
out: the darts at `c` are joined in pairs as the smoothing joins them, and the partners that they
had under `E` are joined to each other.  For the arcs of `D` this is `D.resolveEdge c b`. -/
def smoothedArcs (E : D.Dart → D.Dart) : D.Dart → D.Dart :=
  detach (detach E (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2) (D.smooth (fun _ => b) (c, 2))

/-- The number of circles that close up when the two arcs of a smoothing of the crossing `c` are
cut out of a pairing `E` of the darts of `D`, one after the other.  For the arcs of `D` this is
`D.resolveLoops c b`. -/
def smoothedClosed (E : D.Dart → D.Dart) : ℕ :=
  (if E (c, 0) = D.smooth (fun _ => b) (c, 0) then 1 else 0) +
    (if detach E (c, 0) (D.smooth (fun _ => b) (c, 0)) (c, 2) = D.smooth (fun _ => b) (c, 2)
      then 1 else 0)

/-- Cutting the two arcs of a smoothing out of the arcs of the code gives the arcs of the
smoothing. -/
theorem smoothedArcs_edge : D.smoothedArcs c b D.edge = D.resolveEdge c b :=
  (D.resolveEdge_eq_detach c b).symm

/-- The circles that close up when the two arcs of a smoothing are cut out of the arcs of the code
are those that the smoothing closes up. -/
theorem smoothedClosed_edge : D.smoothedClosed c b D.edge = D.resolveLoops c b :=
  (D.resolveLoops_eq_detach c b).symm

variable {c b}

/-- The two arcs of a smoothing of the crossing `c` can be cut out of a pairing starting from any
two darts `x`, `y` at `c` that the smoothing does not join. -/
theorem smoothedArcs_eq_detach {E : D.Dart → D.Dart} (hE : Function.Involutive E)
    (hne : ∀ d, E d ≠ d) {x y : D.Dart} (hx : x.1 = c) (hy : y.1 = c) (hyx : y ≠ x)
    (hyx' : y ≠ D.smooth (fun _ => b) x) :
    D.smoothedArcs c b E =
      detach (detach E x (D.smooth (fun _ => b) x)) y (D.smooth (fun _ => b) y) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
  have hS := D.smooth_involutive (fun _ => b)
  -- an arc of the smoothing can be named by either of its ends
  have congr : ∀ {g : D.Dart → D.Dart}, Function.Involutive g → (∀ d, g d ≠ d) →
      ∀ {z w : D.Dart}, z ≠ D.smooth (fun _ => b) z → (w = z ∨ w = D.smooth (fun _ => b) z) →
      detach g w (D.smooth (fun _ => b) w) = detach g z (D.smooth (fun _ => b) z) := by
    intro g hg hg' z w hz h
    rcases h with rfl | rfl
    · rfl
    · rw [hS z]
      exact (detach_comm hg hg' hz).symm
  have i1 := detach_involutive hE (c, 0) (D.smooth (fun _ => b) (c, 0))
  have m1 := detach_ne hne (c, 0) (D.smooth (fun _ => b) (c, 0))
  have i2 := detach_involutive hE (c, 2) (D.smooth (fun _ => b) (c, 2))
  have m2 := detach_ne hne (c, 2) (D.smooth (fun _ => b) (c, 2))
  have hsame : ∀ z : D.Dart, (x = z ∨ x = D.smooth (fun _ => b) z) →
      (y = z ∨ y = D.smooth (fun _ => b) z) → False := by
    intro z hxz hyz
    rcases hxz with rfl | rfl <;> rcases hyz with rfl | rfl
    · exact hyx rfl
    · exact hyx' rfl
    · exact hyx' (hS _).symm
    · exact hyx rfl
  have hx2 : (x = (c, 0) ∨ x = D.smooth (fun _ => b) (c, 0)) ∨
      (x = (c, 2) ∨ x = D.smooth (fun _ => b) (c, 2)) := by
    rcases D.eq_of_fst_eq c (fun _ => b) hx with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hy2 : (y = (c, 0) ∨ y = D.smooth (fun _ => b) (c, 0)) ∨
      (y = (c, 2) ∨ y = D.smooth (fun _ => b) (c, 2)) := by
    rcases D.eq_of_fst_eq c (fun _ => b) hy with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  unfold smoothedArcs
  rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2
  · exact absurd (hsame _ hx2 hy2) id
  · rw [congr hE hne n1 hx2, congr i1 m1 n6 hy2]
  · rw [congr hE hne n6 hx2, congr i2 m2 n1 hy2]
    exact detach_detach_comm hE hne n1 n6 n2 n3 n4 n5
  · exact absurd (hsame _ hx2 hy2) id

/-- The circles that close up when the two arcs of a smoothing of the crossing `c` are cut out of
a pairing, counted from any two darts `x`, `y` at `c` that the smoothing does not join: one for
each of the two arcs whose ends the pairing joins, and one if the pairing joins the ends of the
two arcs crosswise. -/
theorem smoothedClosed_eq {E : D.Dart → D.Dart} (hE : Function.Involutive E)
    (hne : ∀ d, E d ≠ d) {x y : D.Dart} (hx : x.1 = c) (hy : y.1 = c) (hyx : y ≠ x)
    (hyx' : y ≠ D.smooth (fun _ => b) x) :
    D.smoothedClosed c b E = closedCount E (D.smooth fun _ => b) x y := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
  have hS := D.smooth_involutive (fun _ => b)
  have main : D.smoothedClosed c b E = closedCount E (D.smooth fun _ => b) (c, 0) (c, 2) :=
    detach_closedCount hE hne hS n1 n2 n3 n4 n5 n6
  rw [main]
  rcases D.eq_of_fst_eq c (fun _ => b) hx with rfl | rfl | rfl | rfl <;>
    rcases D.eq_of_fst_eq c (fun _ => b) hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hyx
  · exact absurd rfl hyx'
  · rfl
  · rw [closedCount_apply_right hE hS]
  · exact absurd (hS _).symm hyx'
  · exact absurd rfl hyx
  · rw [closedCount_apply_left hE hS]
  · rw [closedCount_apply_left hE hS, closedCount_apply_right hE hS]
  · rw [closedCount_comm hE]
  · rw [closedCount_apply_right hE hS, closedCount_comm hE]
  · exact absurd rfl hyx
  · exact absurd rfl hyx'
  · rw [closedCount_apply_left hE hS, closedCount_comm hE]
  · rw [closedCount_apply_left hE hS, closedCount_apply_right hE hS, closedCount_comm hE]
  · exact absurd (hS _).symm hyx'
  · exact absurd rfl hyx

variable (c b)

/-- **Pulling strands straight commutes with smoothing another crossing**, on the arcs: the arcs
of the smoothing `D.resolve c b` with the strands through the crossings of a list pulled
straight are the arcs of `D` with the strands through these crossings pulled straight and the two
arcs of the smoothing of `c` cut out. -/
theorem resolveDart_straightened (cs : List (D.resolve c b).Crossing)
    (z : (D.resolve c b).Dart) :
    D.resolveDart c b ((D.resolve c b).straightened cs z) =
      D.smoothedArcs c b (D.straightened (cs.map (skip c))) (D.resolveDart c b z) := by
  induction cs generalizing z with
  | nil =>
    exact (D.resolveDart_edge c b z).trans (congrFun (D.smoothedArcs_edge c b).symm _)
  | cons c₁ cs ih =>
    have hc₁ : c ≠ skip c c₁ := (skip_ne c c₁).symm
    obtain ⟨n1, -, -, -, -, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
    have h1 := detach_map (D.resolveDart_injective c b)
      (fun l => detach_map (D.resolveDart_injective c b) (fun l' => (ih l').symm) (c₁, 0) (c₁, 2) l)
      (c₁, 1) (c₁, 3) z
    refine h1.symm.trans (congrFun ?_ _)
    exact (D.detach_four_comm (D.straightened_involutive _) (D.straightened_ne _) hc₁ rfl
      (D.smooth_fst _ _) rfl (D.smooth_fst _ _) rfl rfl rfl rfl n1 n6
      (mk_ne_mk_of_ne (skip c c₁) (i := 0) (j := 2) (by decide))
      (mk_ne_mk_of_ne (skip c c₁) (i := 1) (j := 3) (by decide)))

/-- The strands that close up when strands are pulled straight and the circles that close up when
another crossing is smoothed, counted in either order. -/
theorem closedStrands_add_smoothedClosed (cs : List (D.resolve c b).Crossing) :
    D.closedStrands (cs.map (skip c)) +
        D.smoothedClosed c b (D.straightened (cs.map (skip c))) =
      D.resolveLoops c b + (D.resolve c b).closedStrands cs := by
  induction cs with
  | nil => exact (Nat.zero_add _).trans (D.smoothedClosed_edge c b)
  | cons c₁ cs ih =>
    have hc₁ : c ≠ skip c c₁ := (skip_ne c c₁).symm
    have hφ := D.resolveDart_injective c b
    obtain ⟨n1, -, -, -, -, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
    have key := D.detach_four_closed_comm (D.straightened_involutive (cs.map (skip c)))
      (D.straightened_ne (cs.map (skip c))) hc₁ rfl (D.smooth_fst (fun _ => b) (c, 0)) rfl
      (D.smooth_fst (fun _ => b) (c, 2)) (p := (skip c c₁, 0)) (q := (skip c c₁, 2))
      (p₂ := (skip c c₁, 1)) (q₂ := (skip c c₁, 3)) rfl rfl rfl rfl n1 n6
      (mk_ne_mk_of_ne (skip c c₁) (by decide)) (mk_ne_mk_of_ne (skip c c₁) (by decide))
    have e1 : (D.resolve c b).straightened cs (c₁, 0) = (c₁, 2) ↔
        D.smoothedArcs c b (D.straightened (cs.map (skip c))) (skip c c₁, 0) =
          (skip c c₁, 2) := by
      rw [← hφ.eq_iff, D.resolveDart_straightened c b cs (c₁, 0)]
      exact Iff.rfl
    have e2 : detach ((D.resolve c b).straightened cs) (c₁, 0) (c₁, 2) (c₁, 1) = (c₁, 3) ↔
        detach (D.smoothedArcs c b (D.straightened (cs.map (skip c)))) (skip c c₁, 0)
          (skip c c₁, 2) (skip c c₁, 1) = (skip c c₁, 3) := by
      rw [← hφ.eq_iff, ← detach_map hφ (fun l => (D.resolveDart_straightened c b cs l).symm)
        (c₁, 0) (c₁, 2) (c₁, 1)]
      exact Iff.rfl
    show D.closedStrands (cs.map (skip c)) +
          (if D.straightened (cs.map (skip c)) (skip c c₁, 0) = (skip c c₁, 2) then 1 else 0) +
          (if detach (D.straightened (cs.map (skip c))) (skip c c₁, 0) (skip c c₁, 2)
            (skip c c₁, 1) = (skip c c₁, 3) then 1 else 0) +
        D.smoothedClosed c b (D.straightened (skip c c₁ :: cs.map (skip c))) =
      D.resolveLoops c b + ((D.resolve c b).closedStrands cs +
        (if (D.resolve c b).straightened cs (c₁, 0) = (c₁, 2) then 1 else 0) +
        (if detach ((D.resolve c b).straightened cs) (c₁, 0) (c₁, 2) (c₁, 1) = (c₁, 3)
          then 1 else 0))
    rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
    unfold smoothedClosed smoothedArcs at *
    have e4 : D.straightened (skip c c₁ :: cs.map (skip c)) =
        detach (detach (D.straightened (cs.map (skip c))) (skip c c₁, 0) (skip c c₁, 2))
          (skip c c₁, 1) (skip c c₁, 3) := rfl
    rw [e4]
    omega

/-! ### Embeddings of codes -/

section Embedding

variable {A B : PD} {f : A.Crossing → B.Crossing} {r : A.Crossing → ZMod 4}

/-- A relabelling that carries over strands to over strands carries smoothings to smoothings. -/
theorem smooth_relabelDart (hover : ∀ d, B.isOver (relabelDart f r d) = A.isOver d)
    (s : B.State) (d : A.Dart) :
    B.smooth s (relabelDart f r d) = relabelDart f r (A.smooth (fun x => s (f x)) d) := by
  by_cases h : A.isOver d = s (f d.1)
  · have h' : B.isOver (relabelDart f r d) = s (relabelDart f r d).1 := (hover d).trans h
    rw [show A.smooth (fun x => s (f x)) d = (d.1, d.2 + 1) from if_pos h,
      show B.smooth s (relabelDart f r d) = _ from if_pos h']
    exact Prod.ext rfl (add_right_comm _ _ _)
  · have h' : ¬ B.isOver (relabelDart f r d) = s (relabelDart f r d).1 := fun h' =>
      h ((hover d).symm.trans h')
    rw [show A.smooth (fun x => s (f x)) d = (d.1, d.2 - 1) from if_neg h,
      show B.smooth s (relabelDart f r d) = _ from if_neg h']
    exact Prod.ext rfl (sub_add_eq_add_sub _ _ _).symm

/-- Let `E` be a pairing of the darts of `B` that an embedding of the code `A` carries the arcs
of `A` to.  The embedding carries the arcs of a smoothing of `A` to the pairing `E` with the two
arcs of the smoothing of the image crossing cut out. -/
theorem smoothedArcs_relabelDart (hf : Function.Injective f) {E : B.Dart → B.Dart}
    (hE : Function.Involutive E) (hne : ∀ d, E d ≠ d)
    (hedge : ∀ d, E (relabelDart f r d) = relabelDart f r (A.edge d))
    (hover : ∀ d, B.isOver (relabelDart f r d) = A.isOver d) (x : A.Crossing) (b : Bool)
    (d : A.Dart) :
    B.smoothedArcs (f x) b E (relabelDart f r d) = relabelDart f r (A.resolveEdge x b d) := by
  have hφ := relabelDart_injective hf r
  have hsm : ∀ u : A.Dart, B.smooth (fun _ => b) (relabelDart f r u) =
      relabelDart f r (A.smooth (fun _ => b) u) := fun u => smooth_relabelDart hover _ u
  obtain ⟨-, n2, -, n4, -, -⟩ := A.smooth_zero_two_ne (fun _ => b) x
  rw [B.smoothedArcs_eq_detach (c := f x) hE hne (x := relabelDart f r (x, 0))
      (y := relabelDart f r (x, 2))
      rfl rfl (fun h => n2 (hφ h).symm) (fun h => n4 (hφ (h.trans (hsm _))).symm),
    hsm, hsm, A.resolveEdge_eq_detach x b]
  exact detach_map hφ (fun l => detach_map hφ hedge (x, 0) (A.smooth (fun _ => b) (x, 0)) l)
    (x, 2) (A.smooth (fun _ => b) (x, 2)) d

/-- Let `E` be a pairing of the darts of `B` that an embedding of the code `A` carries the arcs
of `A` to.  Cutting the two arcs of the smoothing of the image of a crossing out of `E` closes up
as many circles as the smoothing of the crossing in `A`. -/
theorem smoothedClosed_relabelDart (hf : Function.Injective f) {E : B.Dart → B.Dart}
    (hE : Function.Involutive E) (hne : ∀ d, E d ≠ d)
    (hedge : ∀ d, E (relabelDart f r d) = relabelDart f r (A.edge d))
    (hover : ∀ d, B.isOver (relabelDart f r d) = A.isOver d) (x : A.Crossing) (b : Bool) :
    B.smoothedClosed (f x) b E = A.resolveLoops x b := by
  have hφ := relabelDart_injective hf r
  have hsm : ∀ u : A.Dart, B.smooth (fun _ => b) (relabelDart f r u) =
      relabelDart f r (A.smooth (fun _ => b) u) := fun u => smooth_relabelDart hover _ u
  obtain ⟨-, n2, -, n4, -, -⟩ := A.smooth_zero_two_ne (fun _ => b) x
  rw [B.smoothedClosed_eq (c := f x) hE hne (x := relabelDart f r (x, 0))
      (y := relabelDart f r (x, 2))
      rfl rfl (fun h => n2 (hφ h).symm) (fun h => n4 (hφ (h.trans (hsm _))).symm),
    A.resolveLoops_eq x b (x, 0) (x, 2) rfl rfl n2.symm n4.symm]
  unfold closedCount
  simp only [hedge, hsm, hφ.eq_iff]

end Embedding

/-- **Smoothing a crossing commutes with erasing other crossings.**  Let `D` be the code `D'` with
the crossings of the list `cs` erased, by the relabelling `f`, `r`.  Then the smoothing of `D` at
a crossing `x` is the smoothing of `D'` at the crossing `f x` with the same crossings erased: the
list `cs₁` names them by their positions among the crossings other than `f x`, and the
relabelling is the one induced by `f` and `r`. -/
theorem ErasesVia.resolve {D' D : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) (x : D.Crossing) (b : Bool)
    {cs₁ : List (D'.resolve (f x) b).Crossing} (hcs₁ : cs₁.map (skip (f x)) = cs) :
    (D'.resolve (f x) b).ErasesVia cs₁ (D.resolve x b)
      (fun y => unskip (f x) (f (skip x y)) fun h' => skip_ne x y (h.2.1 h'))
      (fun y => r (skip x y)) := by
  subst hcs₁
  obtain ⟨hloops, hf, hrange, hedge, hover⟩ := h
  have hsk : ∀ y, skip (f x) (unskip (f x) (f (skip x y)) fun h' => skip_ne x y (hf h')) =
      f (skip x y) := fun y => skip_unskip _ _ _
  have comm : ∀ z : (D.resolve x b).Dart,
      D'.resolveDart (f x) b (relabelDart
        (fun y => unskip (f x) (f (skip x y)) fun h' => skip_ne x y (hf h'))
        (fun y => r (skip x y)) z) = relabelDart f r (D.resolveDart x b z) := fun z =>
    Prod.ext (hsk z.1) rfl
  have hS := D'.straightened_involutive (cs₁.map (skip (f x)))
  have hSne := D'.straightened_ne (cs₁.map (skip (f x)))
  have hedge' : ∀ d : D.Dart, D'.straightened (cs₁.map (skip (f x))) (relabelDart f r d) =
      relabelDart f r (D.edge d) := fun d => hedge d.1 d.2
  have hover' : ∀ d : D.Dart, D'.isOver (relabelDart f r d) = D.isOver d := fun d =>
    hover d.1 d.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h2 := D'.closedStrands_add_smoothedClosed (f x) b cs₁
    have h3 : D'.smoothedClosed (f x) b (D'.straightened (cs₁.map (skip (f x)))) =
        D.resolveLoops x b := smoothedClosed_relabelDart hf hS hSne hedge' hover' x b
    have h4 : D'.closedStrands (cs₁.map (skip (f x))) + D.resolveLoops x b =
        D'.resolveLoops (f x) b + (D'.resolve (f x) b).closedStrands cs₁ :=
      (congrArg (D'.closedStrands (cs₁.map (skip (f x))) + ·) h3).symm.trans h2
    exact (congrArg (· + D.resolveLoops x b) hloops).trans ((Nat.add_assoc _ _ _).trans
      ((congrArg (D'.loops + ·) h4).trans (Nat.add_assoc _ _ _).symm))
  · intro y y' hyy'
    exact skip_injective x (hf ((hsk y).symm.trans ((congrArg (skip (f x)) hyy').trans (hsk y'))))
  · intro b'
    refine (List.mem_map_of_injective (skip_injective (f x))).symm.trans
      ((hrange _).trans ⟨fun h1 y hy => ?_, fun h1 x' hx' => ?_⟩)
    · exact h1 (skip x y) ((hsk y).symm.trans (congrArg (skip (f x)) hy))
    · by_cases hxx : x' = x
      · exact skip_ne (f x) b' (hx'.symm.trans (congrArg f hxx))
      · refine h1 (unskip x x' hxx) (skip_injective (f x) ((hsk _).trans ?_))
        rw [skip_unskip, hx']
  · intro y i
    apply D'.resolveDart_injective (f x) b
    have h1 := D'.resolveDart_straightened (f x) b cs₁
      (relabelDart (fun y => unskip (f x) (f (skip x y)) fun h' => skip_ne x y (hf h'))
        (fun y => r (skip x y)) (y, i))
    have h3 := smoothedArcs_relabelDart hf hS hSne hedge' hover' x b (skip x y, i)
    have h4 := D.resolveDart_edge x b (y, i)
    have h5 := comm ((D.resolve x b).edge (y, i))
    exact h1.trans ((congrArg _ (comm (y, i))).trans (h3.trans
      ((congrArg (relabelDart f r) h4.symm).trans h5.symm)))
  · intro y i
    exact (congrArg D'.isOver (comm (y, i))).trans (hover (skip x y) i)

/-- **Smoothing a crossing commutes with erasing other crossings, with directions.**  If the
relabelling that matches the crossings of `D` with the remaining crossings of `D'` carries
directions to directions, then so does the induced relabelling of the smoothings, for the
directions that the darts of the smoothings inherit. -/
theorem ErasesVia.resolve_carrying {D' D : PD} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r)
    {dir' : D'.Dart → Bool} {dir : D.Dart → Bool}
    (hdir : ∀ x i, dir' (f x, i + r x) = dir (x, i))
    (x : D.Crossing) (b : Bool) {cs₁ : List (D'.resolve (f x) b).Crossing}
    (hcs₁ : cs₁.map (skip (f x)) = cs) :
    (D'.resolve (f x) b).ErasesCarrying cs₁ (D.resolve x b)
      (fun z => dir' (D'.resolveDart (f x) b z)) (fun z => dir (D.resolveDart x b z)) :=
  ⟨_, _, h.resolve x b hcs₁, fun z i => by
    have e1 : skip (f x) (unskip (f x) (f (skip x z)) fun h' => skip_ne x z (h.2.1 h')) =
        f (skip x z) := skip_unskip _ _ _
    have e : D'.resolveDart (f x) b (unskip (f x) (f (skip x z)) fun h' =>
        skip_ne x z (h.2.1 h'), i + r (skip x z)) = (f (skip x z), i + r (skip x z)) :=
      Prod.ext e1 rfl
    exact (congrArg dir' e).trans (hdir (skip x z) i)⟩

/-- An arc of a diagram that does not end at the crossing `c` is an arc of the smoothing at
`c`. -/
theorem resolveDart_edge_of_ne (D : PD) (c : D.Crossing) (b : Bool) (z : (D.resolve c b).Dart)
    (h : (D.edge (D.resolveDart c b z)).1 ≠ c) :
    D.resolveDart c b ((D.resolve c b).edge z) = D.edge (D.resolveDart c b z) :=
  (D.resolveDart_edge c b z).trans (D.resolveEdge_of_ne c b _ (D.resolveDart_fst_ne c b z) h)

/-! ### Changing a crossing -/

/-- Changing a crossing does not change the arcs after strands are pulled straight. -/
theorem straightened_crossingChange (D : PD) (c : D.Crossing) (cs : List D.Crossing) :
    (D.crossingChange c).straightened cs = D.straightened cs := by
  induction cs with
  | nil => rfl
  | cons c₁ cs ih =>
    exact congrArg (fun e => detach (detach e (c₁, 0) (c₁, 2)) (c₁, 1) (c₁, 3)) ih

/-- Changing a crossing does not change the number of strands that close up when strands are
pulled straight. -/
theorem closedStrands_crossingChange (D : PD) (c : D.Crossing) (cs : List D.Crossing) :
    (D.crossingChange c).closedStrands cs = D.closedStrands cs := by
  induction cs with
  | nil => rfl
  | cons c₁ cs ih =>
    exact congrArg₂ (fun (n : ℕ) (E : D.Dart → D.Dart) =>
      n + (if E (c₁, 0) = (c₁, 2) then 1 else 0) +
        (if detach E (c₁, 0) (c₁, 2) (c₁, 1) = (c₁, 3) then 1 else 0)) ih
      (D.straightened_crossingChange c cs)

/-- **Changing a crossing commutes with erasing other crossings.**  If `D` is the code `D'` with
the crossings of the list `cs` erased, by the relabelling `f`, `r`, then `D` with the crossing `x`
changed is `D'` with the crossing `f x` changed and the same crossings erased, by the same
relabelling. -/
theorem ErasesVia.crossingChange {D' D : PD} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r)
    (x : D.Crossing) : (D'.crossingChange (f x)).ErasesVia cs (D.crossingChange x) f r := by
  obtain ⟨hloops, hf, hrange, hedge, hover⟩ := h
  have hov : ∀ (x' : D.Crossing) (i : ZMod 4),
      (D'.crossingChange (f x)).isOver (f x', i + r x') = (D.crossingChange x).isOver (x', i) := by
    intro x' i
    show (if f x' = f x then !D'.isOver (f x', i + r x') else D'.isOver (f x', i + r x')) =
      if x' = x then !D.isOver (x', i) else D.isOver (x', i)
    rw [hover, if_congr hf.eq_iff rfl rfl]
  refine ⟨?_, hf, hrange, fun x' i => ?_, hov⟩
  · exact hloops.trans (congrArg (D'.loops + ·) (D'.closedStrands_crossingChange (f x) cs).symm)
  · exact (congrFun (D'.straightened_crossingChange (f x) cs) _).trans (hedge x' i)

/-! ### A curl and a face with two sides away from the crossing -/

/-- The crossing of `D` from which a crossing of `D'` outside the list of the erased crossings
comes. -/
theorem ErasesVia.exists_eq_of_notMem {D' D : PD} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r)
    {y : D'.Crossing} (hy : y ∉ cs) : ∃ x, f x = y := by
  by_contra hcon
  exact hy ((h.2.2.1 y).2 fun x hx => hcon ⟨x, hx⟩)

/-- **A curl survives the two smoothings elsewhere.**  If `D₀` is the code `D` with the curl at
the dart `d` erased, by the relabelling `f`, `r`, then each smoothing of `D` at the crossing `f x`
is the corresponding smoothing of `D₀` at `x` with a curl of the same sign added. -/
theorem addsCurl_resolve_of_erasesVia {D₀ D : PD} {d : D.Dart} (hd : D.edge d = D.rot d)
    {f : D₀.Crossing → D.Crossing} {r : D₀.Crossing → ZMod 4}
    (hvia : D.ErasesVia [d.1] D₀ f r) (x : D₀.Crossing) (b : Bool) :
    AddsCurl (!D.isOver d) (D₀.resolve x b) (D.resolve (f x) b) := by
  have hy : d.1 ≠ f x := fun h => (hvia.2.2.1 d.1).1 List.mem_cons_self x h.symm
  have hd1 : skip (f x) (unskip (f x) d.1 hy) = d.1 := skip_unskip _ _ _
  have hd' : D.resolveDart (f x) b (unskip (f x) d.1 hy, d.2) = d := Prod.ext hd1 rfl
  refine ⟨(unskip (f x) d.1 hy, d.2), ?_,
    (congrArg D.isOver hd').trans (Bool.not_not _).symm, _, _,
    hvia.resolve x b (cs₁ := [unskip (f x) d.1 hy]) (congrArg (fun c => [c]) hd1)⟩
  apply D.resolveDart_injective (f x) b
  have h1 := D.resolveDart_edge_of_ne (f x) b (unskip (f x) d.1 hy, d.2)
    (by rw [hd', hd]; exact hy)
  rw [hd', hd] at h1
  exact h1.trans (congrArg D.rot hd'.symm)

/-- **A face with two sides survives the two smoothings elsewhere.**  If `D₀` is the code `D`
with the two crossings of a face with two sides, one strand passing over the other, erased, by
the relabelling `f`, `r`, then each smoothing of `D` at the crossing `f x` is the corresponding
smoothing of `D₀` at `x` with such a face added. -/
theorem addsBigon_resolve_of_erasesVia {D₀ D : PD} {a b : D.Dart} (hab : a.1 ≠ b.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = a) (hov : D.isOver a ≠ D.isOver b)
    {f : D₀.Crossing → D.Crossing} {r : D₀.Crossing → ZMod 4}
    (hvia : D.ErasesVia [a.1, b.1] D₀ f r) (x : D₀.Crossing) (s : Bool) :
    AddsBigon (D₀.resolve x s) (D.resolve (f x) s) := by
  have hya : a.1 ≠ f x := fun h => (hvia.2.2.1 a.1).1 List.mem_cons_self x h.symm
  have hyb : b.1 ≠ f x := fun h =>
    (hvia.2.2.1 b.1).1 (List.mem_cons_of_mem _ List.mem_cons_self) x h.symm
  have ha1 : skip (f x) (unskip (f x) a.1 hya) = a.1 := skip_unskip _ _ _
  have hb1 : skip (f x) (unskip (f x) b.1 hyb) = b.1 := skip_unskip _ _ _
  have ha' : D.resolveDart (f x) s (unskip (f x) a.1 hya, a.2) = a := Prod.ext ha1 rfl
  have hb' : D.resolveDart (f x) s (unskip (f x) b.1 hyb, b.2) = b := Prod.ext hb1 rfl
  -- an arc of the face is an arc of the smoothing
  have side : ∀ (u v : D.Dart) (u' v' : (D.resolve (f x) s).Dart),
      D.resolveDart (f x) s u' = u → D.resolveDart (f x) s v' = v → D.edge (D.rot u) = v →
      v.1 ≠ f x → (D.resolve (f x) s).edge ((D.resolve (f x) s).rot u') = v' := by
    intro u v u' v' hu hv huv hyv
    apply D.resolveDart_injective (f x) s
    have e : D.resolveDart (f x) s ((D.resolve (f x) s).rot u') = D.rot u := congrArg D.rot hu
    have h := D.resolveDart_edge_of_ne (f x) s ((D.resolve (f x) s).rot u')
      (by rw [e, huv]; exact hyv)
    rw [e, huv] at h
    exact h.trans hv.symm
  refine ⟨(unskip (f x) a.1 hya, a.2), (unskip (f x) b.1 hyb, b.2), ?_,
    side a b _ _ ha' hb' h₁ hyb, side b a _ _ hb' ha' h₂ hya, ?_, _, _,
    hvia.resolve x s (cs₁ := [unskip (f x) a.1 hya, unskip (f x) b.1 hyb])
      (congrArg₂ (fun c c' => [c, c']) ha1 hb1)⟩
  · exact fun h => hab (ha1.symm.trans ((congrArg (skip (f x)) h).trans hb1))
  · rw [show (D.resolve (f x) s).isOver (unskip (f x) a.1 hya, a.2) = D.isOver a from
      congrArg D.isOver ha', show (D.resolve (f x) s).isOver (unskip (f x) b.1 hyb, b.2) =
      D.isOver b from congrArg D.isOver hb']
    exact hov

end PD

end Diagram
