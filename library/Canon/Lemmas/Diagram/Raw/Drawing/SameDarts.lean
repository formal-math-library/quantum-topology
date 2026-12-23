/-
Drawings with the same darts at the same points of the plane.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Basic

/-!
# Darts at the same points

A dart of a drawing is determined by its point and the ray of its direction.  So if every dart of
one drawing has a dart of another at its point with its direction, and conversely, the crossings
correspond and the darts at corresponding crossings differ by a turn.

## Main results

* `Diagram.RawPD.ComplexDrawing.eq_of_point_eq`: the dart at a point in a direction is unique.
* `Diagram.RawPD.ComplexDrawing.exists_crossing_turn`: the correspondence of crossings.
-/

open Set ComplexCurve

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  (A : P.ComplexDrawing o k)

theorem eq_of_sameParam_of_out {d d' : P.Dart}
    (h : SameParam (A.comp d) (A.comp d') (A.par d) (A.par d')) (ho : o.out d = o.out d') :
    d = d' := by
  by_cases hd : o.out d = true
  · exact A.eq_of_sameParam d d' hd (ho ▸ hd) h
  · have h₁ : o.out (P.opp d) = true := by simp [o.out_opp, hd]
    have h₂ : o.out (P.opp d') = true := by simp [o.out_opp, ← ho, hd]
    have := A.eq_of_sameParam _ _ h₁ h₂ (by rwa [A.comp_opp, A.comp_opp, A.par_opp, A.par_opp])
    have hoo : ∀ e : P.Dart, P.opp (P.opp e) = e := fun e =>
      Prod.ext rfl ((add_assoc e.2 2 2).trans
        (by rw [show (2 : ZMod 4) + 2 = 0 from rfl, add_zero]))
    rw [← hoo d, ← hoo d', this]

theorem dir_ne_zero (d : P.Dart) : A.dir d ≠ 0 := fun h => by
  have := A.cross_dir_pos d
  rw [h, cross_zero_left] at this
  exact this.false

theorem dir_opp (d : P.Dart) : A.dir (P.opp d) = -A.dir d := by
  simp [dir, A.comp_opp, A.par_opp, o.sgn_opp]

/-- The darts at the point of a dart are those of its crossing. -/
theorem eq_or_of_point_eq {d d' : P.Dart} (h : A.point d' = A.point d) :
    d' = d ∨ d' = P.opp d ∨ d' = P.rot d ∨ d' = P.opp (P.rot d) := by
  have key : ∀ e : P.Dart, SameParam (A.comp d') (A.comp e) (A.par d') (A.par e) →
      d' = e ∨ d' = P.opp e := fun e he => by
    by_cases hout : o.out d' = o.out e
    · exact .inl (A.eq_of_sameParam_of_out he hout)
    · refine .inr (A.eq_of_sameParam_of_out (by rwa [A.comp_opp, A.par_opp]) ?_)
      rw [o.out_opp]
      cases h₁ : o.out d' <;> cases h₂ : o.out e <;> simp [h₁, h₂] at hout ⊢
  rcases A.sameParam_of_curve_eq d _ _ h with hs | hs
  · exact (key d hs).imp id .inl
  · exact .inr (.inr (key _ hs))

/-- A dart is determined by its point and the ray of its direction. -/
theorem eq_of_point_eq {d d' : P.Dart} (h : A.point d' = A.point d) {r : ℝ} (hr : 0 < r)
    (hdir : A.dir d' = r * A.dir d) : d' = d := by
  have hne : (r : ℂ) * A.dir d + A.dir d ≠ 0 := by
    rw [show (r : ℂ) * A.dir d + A.dir d = ((r + 1 : ℝ) : ℂ) * A.dir d by push_cast; ring]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 ((add_pos hr zero_lt_one).ne')) (A.dir_ne_zero d)
  rcases A.eq_or_of_point_eq h with e | rfl | rfl | rfl
  · exact e
  · exact absurd (by rw [← hdir, A.dir_opp, neg_add_cancel]) hne
  · have := A.cross_dir_pos d
    rw [hdir, cross_real_mul_right, cross_self, mul_zero] at this
    exact absurd this (lt_irrefl 0)
  · have := A.cross_dir_pos d
    rw [show A.dir (P.rot d) = -(r * A.dir d) by rw [← hdir, A.dir_opp, neg_neg], cross_neg_right,
      cross_real_mul_right, cross_self, mul_zero, neg_zero] at this
    exact absurd this (lt_irrefl 0)

variable {A} {B : P'.ComplexDrawing o' k'}

/-- Two drawings with darts at the same points in the same directions have the same crossings,
with the darts turned. -/
theorem exists_crossing_turn
    (hAB : ∀ d, ∃ d', o'.out d' = o.out d ∧ B.point d' = A.point d ∧
      ∃ r : ℝ, 0 < r ∧ B.dir d' = r * A.dir d)
    (hBA : ∀ d', ∃ d, o'.out d' = o.out d ∧ B.point d' = A.point d ∧
      ∃ r : ℝ, 0 < r ∧ B.dir d' = r * A.dir d) :
    ∃ (e : P.Crossing ≃ P'.Crossing) (turn : P.Crossing → ZMod 4),
      ∀ c i, o'.out (e c, i + turn c) = o.out (c, i) ∧
        B.point (e c, i + turn c) = A.point (c, i) ∧
        ∃ r : ℝ, 0 < r ∧ B.dir (e c, i + turn c) = r * A.dir (c, i) := by
  choose f hfo hfp r hr hfd using hAB
  choose g _ hgp s hs hgd using hBA
  have hfg : ∀ d', f (g d') = d' := fun d' => by
    refine B.eq_of_point_eq ((hfp (g d')).trans (hgp d').symm) (div_pos (hr (g d')) (hs d')) ?_
    rw [hfd, hgd d', Complex.ofReal_div]
    have : (s d' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs d').ne'
    field_simp
  have hfinj : Function.Injective f := fun a b hab => by
    refine A.eq_of_point_eq (by rw [← hfp a, ← hfp b, hab]) (div_pos (hr b) (hr a)) ?_
    have h := (hfd a).symm.trans (hab ▸ hfd b)
    have : (r a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr a).ne'
    rw [Complex.ofReal_div]
    field_simp
    linear_combination h
  have hrot : ∀ d, f (P.rot d) = P'.rot (f d) := fun d => by
    have hpos : 0 < cross (B.dir (f d)) (B.dir (f (P.rot d))) := by
      rw [hfd, hfd, cross_real_mul_left, cross_real_mul_right]
      exact mul_pos (hr d) (mul_pos (hr _) (A.cross_dir_pos d))
    rcases B.eq_or_of_point_eq (d := f d) (d' := f (P.rot d))
      (by rw [hfp, hfp, A.point_rot]) with e | e | e | e <;> rw [e] at hpos
    · simp [cross_self] at hpos
    · simp [B.dir_opp, cross_neg_right, cross_self] at hpos
    · exact e
    · rw [B.dir_opp, cross_neg_right] at hpos
      linarith [B.cross_dir_pos (f d)]
  have hsucc : ∀ c i, f (c, i) = ((f (c, 0)).1, (f (c, 0)).2 + i) := fun c i => by
    have h1 : ∀ j : ZMod 4, f (c, j + 1) = ((f (c, j)).1, (f (c, j)).2 + 1) := fun j =>
      hrot (c, j)
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective (n := 4) i
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h1, ih, add_assoc]
  refine ⟨Equiv.ofBijective (fun c => (f (c, 0)).1) ⟨fun c c' h => ?_, fun c' => ?_⟩,
    fun c => (f (c, 0)).2, fun c i => ?_⟩
  · have : f (c, 0) = f (c', (f (c, 0)).2 - (f (c', 0)).2) := by
      rw [hsucc c' _]
      exact Prod.ext h (by simp)
    exact congrArg Prod.fst (hfinj this)
  · refine ⟨(g (c', 0)).1, ?_⟩
    have := hfg (c', 0)
    rw [show g (c', 0) = ((g (c', 0)).1, (g (c', 0)).2) from rfl, hsucc] at this
    exact congrArg Prod.fst this
  · have key : o'.out (f (c, i)) = o.out (c, i) ∧ B.point (f (c, i)) = A.point (c, i) ∧
        ∃ r : ℝ, 0 < r ∧ B.dir (f (c, i)) = r * A.dir (c, i) :=
      ⟨hfo _, hfp _, r _, hr _, hfd _⟩
    rw [hsucc c i, add_comm] at key
    exact key

end Diagram.RawPD.ComplexDrawing

end
