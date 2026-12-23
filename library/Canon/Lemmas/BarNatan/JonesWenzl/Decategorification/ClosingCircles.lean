/-
The circles of the closure of one crossingless pairing by another.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.Closure
import Canon.Lemmas.BarNatan.ThroughClass

/-!
# The circles of a closure

When a smoothing `O` is closed by a smoothing `Q` with the same `k` boundary points, the closed
curves made of arcs of the two number at most `k / 2`, and they number exactly `k / 2` when, and
only when, the two pairings are equal.

## Main results

* `BarNatan.Smoothing.card_closing_loop`: the loops of the closure.
* `BarNatan.Smoothing.two_mul_closingCircles_le`,
  `BarNatan.Smoothing.two_mul_closingCircles_of_pair_eq`,
  `BarNatan.Smoothing.two_mul_closingCircles_lt`: their count.
-/

namespace BarNatan

namespace Smoothing

variable {k : ℕ} (Q O : Smoothing k)

/-- The number of closed curves made of arcs of `Q` and of `O` in the closure of `O` by `Q`. -/
def closingCircles : ℕ :=
  Fintype.card (Q.closing.SubstLoop fun _ => O.toArcDiagram)

/-- The loops of the closure are those of the two smoothings and the circles made of their
arcs. -/
theorem card_closing_loop :
    Fintype.card (Q.closing.smoothing fun _ => O).Loop =
      Fintype.card Q.Loop + (Fintype.card O.Loop + Q.closingCircles O) := by
  refine (Fintype.card_congr (Equiv.refl
    (Q.closing.SmoothingLoop fun _ => O))).trans ?_
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
  simp [closingCircles, closing]
  all_goals exact Fintype.card_fin _

/-- The circle of the closure through a boundary point. -/
def circleAt (q : Fin k) : Q.closing.SubstLoop fun _ => O.toArcDiagram :=
  ⟨Quotient.mk _ (Sum.inl (Sum.inr ⟨0, q⟩)), by
    rintro ((x | ⟨i, p⟩) | ⟨i, (p | y)⟩) _ h
    · exact x.elim0
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact y.1.elim0⟩

/-- Every circle of the closure passes through a boundary point. -/
theorem circleAt_surjective : Function.Surjective (Q.circleAt O) := by
  rintro ⟨c, hc⟩
  induction c using Quotient.inductionOn with
  | _ z =>
    rcases z with (x | ⟨i, p⟩) | ⟨i, (p | y)⟩
    · exact x.elim0
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨p, rfl⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨p, Subtype.ext (Quotient.sound ?_)⟩
      exact curveSetoid_seam (ArcDiagram.substArc_involutive Q.closing fun _ => O.toArcDiagram)
        ArcDiagram.substSeam_involutive (Sum.inr ⟨0, Sum.inl p⟩)
    · exact y.1.elim0

/-- The two ends of an arc of the closing pairing lie on one circle. -/
theorem circleAt_pair (q : Fin k) : Q.circleAt O (Q.pair q) = Q.circleAt O q :=
  Subtype.ext (Quotient.sound
    (curveSetoid_arc (ArcDiagram.substArc_involutive Q.closing fun _ => O.toArcDiagram)
      ArcDiagram.substSeam_involutive (Sum.inl (Sum.inr ⟨0, q⟩))))

/-- The two ends of an arc of the closed smoothing lie on one circle. -/
theorem circleAt_pair' (q : Fin k) : Q.circleAt O (O.pair q) = Q.circleAt O q := by
  refine Subtype.ext (Quotient.sound ?_)
  have ha := ArcDiagram.substArc_involutive Q.closing fun _ : Fin 1 => O.toArcDiagram
  have hb := ArcDiagram.substSeam_involutive (ι := Fin 1) (ks := fun _ => k) (k := 0)
    (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)
  exact (curveSetoid ha hb).trans (curveSetoid_seam ha hb (Sum.inr ⟨0, Sum.inl (O.pair q)⟩))
    ((curveSetoid ha hb).trans (curveSetoid_arc ha hb (Sum.inr ⟨0, Sum.inl q⟩))
      (curveSetoid_seam ha hb (Sum.inl (Sum.inr ⟨0, q⟩))))

/-- Twice the number of circles is at most the number of boundary points. -/
theorem two_mul_closingCircles_le : 2 * Q.closingCircles O ≤ k := by
  classical
  have h := Finset.mul_card_image_le_card_of_maps_to (f := Q.circleAt O)
    (s := (Finset.univ : Finset (Fin k))) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) 2 fun c _ => by
      obtain ⟨q, rfl⟩ := Q.circleAt_surjective O c
      calc 2 = ({q, Q.pair q} : Finset (Fin k)).card :=
            (Finset.card_pair (Q.pair_ne q).symm).symm
        _ ≤ _ := Finset.card_le_card fun r hr => by
            rcases Finset.mem_insert.1 hr with rfl | hr
            · simp
            · simp [Finset.mem_singleton.1 hr, circleAt_pair]
  simpa [closingCircles] using h

/-- The closure of a pairing by itself has a circle for each arc. -/
theorem two_mul_closingCircles_of_pair_eq (h : O.pair = Q.pair) :
    2 * Q.closingCircles O = k := by
  classical
  have key : ∀ q r, Q.circleAt O q = Q.circleAt O r → r = q ∨ r = Q.pair q := by
    intro q r hqr
    let φ : ArcDiagram.SubstEnd (Fin 1) (fun _ => k) 0 (fun _ => Fin 0) (fun _ i => i.elim0) →
        Finset (Fin k) :=
      Sum.elim (Sum.elim (fun x => x.elim0) fun y => {y.2, Q.pair y.2})
        fun y => Sum.elim (fun p => {p, Q.pair p}) (fun z => z.1.elim0) y.2
    have h1 : φ (Sum.inl (Sum.inr ⟨0, q⟩)) = φ (Sum.inl (Sum.inr ⟨0, r⟩)) :=
      apply_eq_of_curveSetoid
        (ArcDiagram.substArc_involutive Q.closing fun _ : Fin 1 => O.toArcDiagram)
        ArcDiagram.substSeam_involutive φ
        (by
          rintro ((x | ⟨i, p⟩) | ⟨i, (p | y)⟩)
          · exact x.elim0
          · show ({Q.pair p, Q.pair (Q.pair p)} : Finset (Fin k)) = {p, Q.pair p}
            rw [Q.pair_pair, Finset.pair_comm]
          · show ({O.pair p, Q.pair (O.pair p)} : Finset (Fin k)) = {p, Q.pair p}
            rw [congrFun h p, Q.pair_pair, Finset.pair_comm]
          · exact y.1.elim0)
        (by
          rintro ((x | ⟨i, p⟩) | ⟨i, (p | y)⟩)
          · exact x.elim0
          · rfl
          · rfl
          · exact y.1.elim0)
        (Quotient.exact (congrArg Subtype.val hqr))
    have h3 : ({q, Q.pair q} : Finset (Fin k)) = {r, Q.pair r} := h1
    have h2 : r ∈ ({q, Q.pair q} : Finset (Fin k)) := by rw [h3]; exact Finset.mem_insert_self r _
    simpa using h2
  have hfib : ∀ c : Q.closing.SubstLoop fun _ => O.toArcDiagram,
      (Finset.univ.filter fun r => Q.circleAt O r = c).card = 2 := by
    intro c
    obtain ⟨q, rfl⟩ := Q.circleAt_surjective O c
    rw [show (Finset.univ.filter fun r => Q.circleAt O r = Q.circleAt O q) = {q, Q.pair q} from ?_]
    · exact Finset.card_pair (Q.pair_ne q).symm
    · ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hr => key q r hr.symm, by rintro (rfl | rfl) <;> simp [circleAt_pair]⟩
  have h1 := Finset.card_eq_sum_card_fiberwise (f := Q.circleAt O)
    (s := (Finset.univ : Finset (Fin k))) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  simp only [hfib, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at h1
  rw [closingCircles]
  omega

/-- The closure of a pairing by another has fewer circles than arcs. -/
theorem two_mul_closingCircles_lt (h : O.pair ≠ Q.pair) : 2 * Q.closingCircles O < k := by
  classical
  obtain ⟨q, hq⟩ := Function.ne_iff.1 h
  have h1 := Finset.card_eq_sum_card_fiberwise (f := Q.circleAt O)
    (s := (Finset.univ : Finset (Fin k))) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have h2 : ∀ c, 2 ≤ (Finset.univ.filter fun r => Q.circleAt O r = c).card := by
    intro c
    obtain ⟨r, rfl⟩ := Q.circleAt_surjective O c
    calc 2 = ({r, Q.pair r} : Finset (Fin k)).card := (Finset.card_pair (Q.pair_ne r).symm).symm
      _ ≤ _ := Finset.card_le_card fun s hs => by
          rcases Finset.mem_insert.1 hs with rfl | hs
          · simp
          · simp [Finset.mem_singleton.1 hs, circleAt_pair]
  have h3 : 2 < (Finset.univ.filter fun r => Q.circleAt O r = Q.circleAt O q).card := by
    calc 2 < ({q, Q.pair q, O.pair q} : Finset (Fin k)).card := by
          rw [Finset.card_insert_of_notMem (by simp [(Q.pair_ne q).symm, (O.pair_ne q).symm]),
            Finset.card_pair (Ne.symm hq)]
          omega
      _ ≤ _ := Finset.card_le_card fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> simp [circleAt_pair, circleAt_pair']
  have h4 := Finset.sum_lt_sum (s := (Finset.univ : Finset (Q.closing.SubstLoop fun _ =>
    O.toArcDiagram))) (fun c _ => h2 c) ⟨Q.circleAt O q, Finset.mem_univ _, h3⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [closingCircles]
  omega

end Smoothing

end BarNatan
