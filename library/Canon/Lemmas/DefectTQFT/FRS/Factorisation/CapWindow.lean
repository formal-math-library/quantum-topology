/-
The windows in the caps of a cut and the figure in them.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapNetFaces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingWindow

/-!
# The windows in the caps

The windows lie in the open caps, so off the carried rest, their verticals on the meridians of the
exits, and the figure in the caps is what the set with the figures has there.  Outside the narrow
band that set is the old one, carried.

## Main results

* `DefectTQFT.FRS.CircleCut.capFrame_eq_meridian`: the meridians in the windows.
* `DefectTQFT.FRS.CircleCut.capFrame_mem_capNet_iff`: the figure in a window.
* `DefectTQFT.FRS.CircleCut.rest_mem_capNet_iff`: the set outside the narrow band.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Metric Real
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

theorem side_not (b : Bool) : side (!b) = -side b := by cases b <;> simp [side]

/-- The meridian of the cap glued on the side `b` of the band is at the angle of the arc there. -/
theorem capAngle_not (b : Bool) : capAngle (!b) = sideAngle b := by
  cases b <;> rfl

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r l : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ')

/-- The window misses the rest. -/
theorem capFrame_ne_rest (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1 / 32) {b : Bool} {z : Plane}
    (hz : z ∈ CapPiece.box) {x : X.carrier} (hx : x ∉ f '' equator) :
    Y.capFrame l b z ≠ Y.rest x := fun e => by
  have hw := capFrame_mem_ball (b := b) hl hl' hz
  obtain ⟨h, -⟩ := (Y.overlap x hx b _ (capPoint_mem_sphereCap hε hw)).1 e.symm
  exact h.not_ge (capPoint_mem (b := b) hw).1.2

/-- A point of the rest on a meridian is on the band. -/
theorem rest_eq_meridian_iff {b : Bool} {s : ℝ} (hs : |s| < 1) (hb : -ε < side b * s)
    {x : X.carrier} (hx : x ∉ f '' equator) :
    Y.rest x = Y.meridian b s ↔ side b * s < 0 ∧ x = f (annulusPoint (capAngle b) s) :=
  Y.overlap x hx b _ (annulusPoint_mem_sphereCap hs hb)

/-- **The meridians in the windows** are their verticals. -/
theorem capFrame_eq_meridian (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1 / 32) {b c : Bool} {z : Plane}
    (hz : z ∈ CapPiece.box) {s : ℝ} (hs : |s| < 1) (hc : -ε < side c * s)
    (e : Y.capFrame l b z = Y.meridian c s) :
    b = c ∧ z 0 = 0 ∧ 0 ≤ z 1 ∧ side c * s = √(1 - (l * z 1) ^ 2) := by
  have hw := capFrame_mem_ball (b := b) hl hl' hz
  obtain ⟨rfl, e'⟩ := Y.cap_injective b c _ _ (capPoint_mem_sphereCap hε hw)
    (annulusPoint_mem_sphereCap hs hc) e
  have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) e'
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e'
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e'
  have hsin : sin (capAngle b) = 0 := by cases b <;> simp [capAngle]
  have hcos : cos (capAngle b) = -side b := by cases b <;> simp [capAngle, side]
  simp [annulusPoint, capPoint, hsin, hcos, hl.ne'] at e1 e2 e3
  have hb : side b ≠ 0 := left_ne_zero_of_mul_eq_one (side_mul_self b)
  have h1 : l * z 1 = √(1 - s ^ 2) := mul_left_cancel₀ hb (by linarith)
  refine ⟨rfl, e2, ?_, ?_⟩
  · exact nonneg_of_mul_nonneg_right (h1 ▸ sqrt_nonneg _) hl
  · rw [e2] at e3
    rw [← e3, ← _root_.mul_assoc, side_mul_self, _root_.one_mul]
    congr 1
    cases b <;> simp [side]

/-- **The figure in a window.** -/
theorem capFrame_mem_capNet_iff (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hl : 0 < l) (hl' : l ≤ 1 / 32) (G : Set X.carrier) {b : Bool} {z : Plane}
    (hz : z ∈ CapPiece.box) : Y.capFrame l b z ∈ Y.capNet r l G ↔ z ∈ CapPiece.net := by
  obtain ⟨hε, -⟩ := hf.width
  obtain ⟨hH0, -⟩ := exitHeight_mem hl hl'
  constructor
  · rintro (⟨x, ⟨-, hx⟩, e⟩ | h)
    · refine absurd e.symm (Y.capFrame_ne_rest hε hl hl' hz ?_)
      rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
      obtain ⟨θ, hθ⟩ := exists_annulusPoint_eq hp (by rw [hp0, abs_zero]; exact one_pos)
      refine hx ⟨(θ, 0), by simp, congrArg f ?_⟩
      simpa [hp0] using hθ
    · obtain ⟨c, h | ⟨_, ⟨t, rfl⟩, e⟩⟩ := mem_iUnion.1 h
      · obtain ⟨h0, h5 | h5⟩ := Y.capFrame_mem_meridian hf hr3 hl hl' hr hz h
        · exact Or.inr ⟨h0, h5⟩
        · exact absurd hz.2.1 (by linarith)
      · obtain ⟨-, rfl⟩ :=
          (Y.capFrame_eq_iff hε hl hl' (CapPiece.loop_mem_box t) hz).1 e
        exact CapPiece.loop_mem_net t
  · intro h
    refine Or.inr (mem_iUnion.2 ⟨b, ?_⟩)
    rcases CapPiece.mem_net_iff.1 h with ⟨t, rfl⟩ | ⟨h0, h5⟩
    · exact Or.inr (mem_image_of_mem _ (mem_range_self t))
    · have hy : l * z 1 ≤ 1 := by nlinarith [hz.2.2]
      have e : z = !₂[0, z 1] := by ext i; fin_cases i <;> simp [h0]
      refine Or.inl ⟨_, ?_, ((congrArg (Y.capFrame l b) e).trans
        (Y.capFrame_exit hl.le (by linarith) hy)).symm⟩
      rw [mem_meridianDomain_iff b (by linarith), ← _root_.mul_assoc, side_mul_self, _root_.one_mul]
      refine ⟨by linarith [sqrt_nonneg (1 - (l * z 1) ^ 2)], sqrt_le_sqrt ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h5 hl.le]

/-- **Outside the narrow band the set with the figures is the old one.** -/
theorem rest_mem_capNet_iff (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hl : 0 < l) (hl' : l ≤ 1 / 32) {G : Set X.carrier}
    (hband : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (bandMap f r q ∈ G ↔ |q.2| = 1 ∨ bandMap f r q ∈ bandArc f r))
    {x : X.carrier} (hx : x ∉ bandSet f r (1 / 4)) : Y.rest x ∈ Y.capNet r l G ↔ x ∈ G := by
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨hH0, hH1⟩ := exitHeight_mem hl hl'
  have he : ∀ {x}, x ∈ f '' equator → x ∈ bandSet f r (1 / 4) := fun h =>
    IsCircleCollar.equator_subset_bandSet (f := f) (r := r) (by norm_num) h
  constructor
  · rintro (⟨x', ⟨hx', hx''⟩, e⟩ | h)
    · have hne : x' ∉ f '' equator := by
        rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
        obtain ⟨θ, hθ⟩ := exists_annulusPoint_eq hp (by rw [hp0, abs_zero]; exact one_pos)
        refine hx'' ⟨(θ, 0), by simp, congrArg f ?_⟩
        simpa [hp0] using hθ
      exact Y.rest_injOn hne (fun h => hx (he h)) e ▸ hx'
    · obtain ⟨c, ⟨s, hs, e⟩ | ⟨_, ⟨t, rfl⟩, e⟩⟩ := mem_iUnion.1 h
      · rw [mem_meridianDomain_iff c (by linarith)] at hs
        have hd := meridianPoint_mem (r := r) hr3 hε hε1 hH1.le hs
        obtain ⟨hneg, rfl⟩ := (Y.overlap x (fun h => hx (he h)) c _ hd).1 e.symm
        replace hneg : side c * s < 0 := hneg
        have hsa : |s| ≤ r / 2 := by
          rw [← abs_side_mul c, abs_of_neg hneg]
          linarith [hs.1]
        set a := s / (r / 2) with ha
        have hsr : r / 2 * a = s := mul_div_cancel₀ _ (half_pos hr).ne'
        have ha1 : |a| ≤ 1 := by
          rw [ha, abs_div, abs_of_pos (half_pos hr), div_le_one (half_pos hr)]
          exact hsa
        have heq : f (annulusPoint (capAngle c) s) = bandMap f r (capAngle c, a) := by
          rw [bandMap, hsr]
        have hca : 1 / 16 ≤ side (!c) * a := by
          have h4 : 1 / 4 < |a| := not_le.1 fun h => hx (heq ▸
            bandMap_mem_bandSet f r (q := (capAngle c, a)) h)
          have hneg' : side c * a < 0 := by
            rw [ha, mul_div_assoc']
            exact div_neg_of_neg_of_pos hneg (half_pos hr)
          rw [side_not, neg_mul, ← abs_of_neg hneg', abs_side_mul]
          linarith
        rw [heq]
        refine (hband (capAngle c, a) ha1).2 (Or.inr ⟨a, abs_le.1 ha1, ?_⟩)
        show bandMap f r (crossingAngle a, a) = _
        rw [crossingAngle_eq_sideAngle hca, ← capAngle_not, Bool.not_not]
      · exact absurd e (Y.capFrame_ne_rest hε hl hl' (CapPiece.loop_mem_box t)
          fun h => hx (he h))
  · intro hG
    by_cases h : x ∈ bandMap f r '' {q | |q.2| < 1}
    · obtain ⟨q, hq, rfl⟩ := h
      obtain ⟨a, ha, e⟩ := ((hband q hq.le).1 hG).resolve_left (ne_of_lt hq)
      have h4 : 1 / 4 < |a| := not_le.1 fun h => hx (e ▸
        bandMap_mem_bandSet f r (q := (crossingAngle a, a)) h)
      obtain ⟨b, hb⟩ : ∃ b, 1 / 4 < side b * a := by
        rcases lt_abs.1 h4 with h | h
        · exact ⟨true, by simpa [side] using h⟩
        · exact ⟨false, by simpa [side] using h⟩
      have hs : side (!b) * (r / 2 * a) = -(r / 2 * (side b * a)) := by rw [side_not]; ring
      have hba : side b * a ≤ 1 := (le_abs_self _).trans
        ((abs_side_mul b a).le.trans (abs_le.2 ha))
      refine Or.inr (mem_iUnion.2 ⟨!b, Or.inl ⟨r / 2 * a, ?_, ?_⟩⟩)
      · rw [mem_meridianDomain_iff _ (by linarith), hs]
        constructor <;> nlinarith
      · rw [← e, Y.meridian_eq_rest hf (by rw [hs]; nlinarith) (by
          rw [abs_mul, abs_of_pos (half_pos hr)]
          nlinarith [abs_le.2 ha, abs_nonneg a])]
        show Y.rest (bandMap f r (capAngle (!b), a)) = Y.rest (bandMap f r (crossingAngle a, a))
        rw [capAngle_not, crossingAngle_eq_sideAngle (b := b) (by linarith)]
    · exact Or.inl (mem_image_of_mem _ ⟨hG, h⟩)

end CircleCut

end DefectTQFT.FRS

end
