import Canon.Lemmas.Braid.MarkedWord.BoxStrand
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Vassiliev.SignedUnfolding

/-!
# A marked word inside a knot: a singular knot and its resolutions

Let a knot `K` meet the box of the braids on `n` strands exactly in the geometric braid of a word
`w₀`; nothing is assumed on `K` outside the box. A marked word `w` with the permutation of `w₀`
is put in the place of this braid, its marks having real values: these curves form a positive
unfolding, whose double points are the passages through the letters of the marks with the value
zero. Hence the alternating sum of every Vassiliev invariant of order less than the number of
marks over the knots with the braid words of `w` in the box vanishes.

## Main results

* `Braid.MarkedWord.isPosUnfOn_boxCurve`: the positive unfolding.
* `Braid.MarkedWord.altSum_curveVal_wordCurve_eq_zero`: the alternating sum of a Vassiliev
  invariant of order at most `d` over the knots with the `2 ^ k` braid words of a marked word
  with `k > d` marks in the box vanishes.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Braid

namespace MarkedWord

open Vassiliev BoxFamily Traversal BoxTraversal

variable {n k : ℕ} {w₀ : List (Fin (n - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {w : MarkedWord n k}

/-- The depth of the middle of the letter with the mark `j`, as a fraction of the height of the
box. -/
def markDepth (w : MarkedWord n k) (j : Fin k) : ℝ :=
  ((w.markIdx j : ℝ) + 1 / 2) / w.length

theorem IsMarked.markDepth_pos (hw : w.IsMarked) (j : Fin k) : 0 < w.markDepth j := by
  have hlen := hw.length_pos j
  unfold markDepth
  positivity

theorem IsMarked.markDepth_lt_one (hw : w.IsMarked) (j : Fin k) : w.markDepth j < 1 :=
  (hw.frac_mem j).2

theorem IsMarked.length_mul_markDepth (hw : w.IsMarked) (j : Fin k) :
    (w.length : ℝ) * w.markDepth j = ((hw.idx j : Fin w.length) : ℕ) + 1 / 2 := by
  have hlen := (hw.length_pos j).ne'
  show (w.length : ℝ) * (((w.markIdx j : ℝ) + 1 / 2) / w.length) = (w.markIdx j : ℝ) + 1 / 2
  field_simp

/-- The middles of the letters of two different marks are at different depths. -/
theorem IsMarked.markDepth_injective (hw : w.IsMarked) {j j' : Fin k}
    (h : w.markDepth j = w.markDepth j') : j = j' := by
  have h1 := hw.length_mul_markDepth j
  have h2 := hw.length_mul_markDepth j'
  rw [h] at h1
  have h3 : (((hw.idx j : Fin w.length) : ℕ) : ℝ) = ((hw.idx j' : Fin w.length) : ℕ) := by
    linarith
  have h4 : hw.idx j = hw.idx j' := Fin.ext (by exact_mod_cast h3)
  have h5 := hw.get_idx j
  rw [h4, hw.get_idx j'] at h5
  exact (Sum.inr.inj h5).symm

/-- The knot passes through every point of the braid that it contains. -/
theorem exists_param (hbox : K.carrier ∩ braidBox n = geometricBraid w₀) (κ : Fin n) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∃ t, K 0 t = point w₀ κ s := by
  have hmem : point w₀ κ s ∈ K.carrier ∩ braidBox n := by
    rw [hbox]
    exact point_mem_geometricBraid w₀ κ h0 h1
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hmem.1
  exact ⟨t, by rw [← ht, Subsingleton.elim i 0]⟩

/-- A parameter at which the knot passes, half way through the letter with the mark `j`, through
the strand that enters this letter in its left slot (`b` true) or in its right slot (`b`
false). -/
def branchPt (hbox : K.carrier ∩ braidBox n = geometricBraid w₀) (hw : w.IsMarked) (j : Fin k)
    (b : Bool) : ℝ :=
  (exists_param hbox (w.slotAt (hw.idx j) b) (hw.markDepth_pos j).le
    (hw.markDepth_lt_one j).le).choose

section Unfolding

variable (hbox : K.carrier ∩ braidBox n = geometricBraid w₀) (hw : w.IsMarked)

theorem apply_branchPt (j : Fin k) (b : Bool) :
    K 0 (branchPt hbox hw j b) = point w₀ (w.slotAt (hw.idx j) b) (w.markDepth j) :=
  (exists_param hbox (w.slotAt (hw.idx j) b) (hw.markDepth_pos j).le
    (hw.markDepth_lt_one j).le).choose_spec

/-- The depth of the knot at a passage through the letter of a mark. -/
theorem depth_branchPt (j : Fin k) (b : Bool) :
    1 - K 0 (branchPt hbox hw j b) 2 = w.markDepth j := by
  rw [apply_branchPt hbox hw j b, point_apply_two]
  ring

theorem apply_branchPt' (j : Fin k) (b : Bool) :
    K 0 (branchPt hbox hw j b) =
      point w₀ (w.slotAt (hw.idx j) b) (1 - K 0 (branchPt hbox hw j b) 2) := by
  rw [depth_branchPt hbox hw j b]
  exact apply_branchPt hbox hw j b

/-- The passages through the letters of the marks are pairwise different points of the circle. -/
theorem branchPt_injective {j j' : Fin k} {b b' : Bool}
    (h : SamePt (branchPt hbox hw j b) (branchPt hbox hw j' b')) : j = j' ∧ b = b' := by
  have he := h.apply_eq (K.periodic 0)
  rw [apply_branchPt hbox hw j b, apply_branchPt hbox hw j' b'] at he
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) he
  simp only [point_apply_two] at h2
  have hj : j = j' := hw.markDepth_injective (by linarith)
  subst hj
  refine ⟨rfl, ?_⟩
  have hs := point_injective w₀ he
  cases b <;> cases b'
  · rfl
  · exact absurd hs.symm (slotAt_true_ne_false w (hw.idx j))
  · exact absurd hs (slotAt_true_ne_false w (hw.idx j))
  · rfl

/-- The parameters of the passages are the ends of `k` chords. -/
theorem isChordParams_branchPt :
    IsChordParams (fun j => branchPt hbox hw j true) (fun j => branchPt hbox hw j false) :=
  ⟨fun _ _ h => (branchPt_injective hbox hw h).1, fun _ _ h => (branchPt_injective hbox hw h).1,
    fun _ _ h => by simpa using (branchPt_injective hbox hw h).2⟩

/-- The point of the curve at a passage through the letter of a mark, when the marks have the
values `m`. -/
theorem curve_branchPt (m : Fin k → ℝ) (j : Fin k) (b : Bool) :
    BoxFamily.curve K w₀ (boxStrand w) m (branchPt hbox hw j b) =
      !₂[((w.get (hw.idx j)).1.val : ℝ) + 1 / 2, m j * (if b then 1 / 2 else -(1 / 2)),
        1 - w.markDepth j] := by
  rw [curve_of_eq_point (boxStrand w) m (apply_branchPt' hbox hw j b),
    depth_branchPt hbox hw j b, boxStrand_slotAt w m (hw.idx j) b (hw.length_mul_markDepth j),
    hw.get_idx j]
  have e : K 0 (branchPt hbox hw j b) 2 = 1 - w.markDepth j := by
    rw [← depth_branchPt hbox hw j b]
    ring
  rw [e]
  rfl

variable (hperm : w.perm = strandPerm w₀)

include hperm

/-- **The double points.** When the marks have the values `m`, of absolute value less than `2`,
two parameters have the same image exactly when they are the same point of the circle or the
two passages through the letter of a mark with the value zero. -/
theorem curve_boxStrand_eq_iff {m : Fin k → ℝ} (hm : ∀ j, |m j| < 2) (s t : ℝ) :
    BoxFamily.curve K w₀ (boxStrand w) m s = BoxFamily.curve K w₀ (boxStrand w) m t ↔
      SamePt s t ∨ ∃ j, m j = 0 ∧
        IsChordPair (fun j => branchPt hbox hw j true) (fun j => branchPt hbox hw j false)
          j s t := by
  have hΓ := isBraidFamily_boxStrand w hperm
  constructor
  · intro h
    rcases curve_eq_imp hbox hΓ hm h with h' | ⟨κ, κ', σ, hκ, -, -, hs, ht, he⟩
    · exact Or.inl (K.injective h').2
    · right
      obtain ⟨l, b, hσ, e1, e2, e3⟩ := boxStrand_eq_imp w m hκ he
      obtain ⟨j, hj, hmj⟩ := markSign_eq_zero e3
      have hl : l = hw.idx j := hw.idx_eq hj
      subst hl
      have hσ' : σ = w.markDepth j := by
        have h1 := hw.length_mul_markDepth j
        have hlen := (hw.length_pos j).ne'
        exact mul_left_cancel₀ hlen (hσ.trans h1.symm)
      subst hσ'
      rw [e1, ← apply_branchPt hbox hw j b] at hs
      rw [e2, ← apply_branchPt hbox hw j (!b)] at ht
      refine ⟨j, hmj, ?_⟩
      cases b
      · exact Or.inr ⟨(K.injective hs).2, (K.injective ht).2⟩
      · exact Or.inl ⟨(K.injective hs).2, (K.injective ht).2⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact h.apply_eq (BoxFamily.periodic_curve K w₀ (boxStrand w) m)
    · have key : BoxFamily.curve K w₀ (boxStrand w) m (branchPt hbox hw j true) =
          BoxFamily.curve K w₀ (boxStrand w) m (branchPt hbox hw j false) := by
        rw [curve_branchPt hbox hw m j true, curve_branchPt hbox hw m j false, hj]
        simp
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1.apply_eq (BoxFamily.periodic_curve K w₀ (boxStrand w) m),
          h2.apply_eq (BoxFamily.periodic_curve K w₀ (boxStrand w) m)]
        exact key
      · rw [h1.apply_eq (BoxFamily.periodic_curve K w₀ (boxStrand w) m),
          h2.apply_eq (BoxFamily.periodic_curve K w₀ (boxStrand w) m)]
        exact key.symm

omit hperm in
/-- **The velocity at a passage.** At a passage through the letter of a mark the velocity of the
curve is the speed at which the knot climbs times a vector `(-x, -y, 1)`, where `x` is `π` times
the length of the word for the strand from the left slot and the opposite number for the strand
from the right slot. -/
theorem exists_deriv_curve_branchPt (m : Fin k → ℝ) (j : Fin k) (b : Bool) :
    ∃ y : ℝ, deriv (BoxFamily.curve K w₀ (boxStrand w) m) (branchPt hbox hw j b) =
      deriv (fun t => K 0 t 2) (branchPt hbox hw j b) •
        (!₂[-((if b then Real.pi else -Real.pi) * w.length), y, 1] :
          EuclideanSpace ℝ (Fin 3)) := by
  have hsm : ContDiff ℝ ∞ (boxStrand w m (w.slotAt (hw.idx j) b)) :=
    (contDiff_boxStrand w _).comp (contDiff_const.prodMk contDiff_id)
  have hd : HasDerivAt (boxStrand w m (w.slotAt (hw.idx j) b))
      (deriv (boxStrand w m (w.slotAt (hw.idx j) b)) (w.markDepth j)) (w.markDepth j) :=
    (hsm.differentiable (by simp) _).hasDerivAt
  have hre : HasDerivAt (fun s => Complex.reCLM (boxStrand w m (w.slotAt (hw.idx j) b) s))
      (Complex.reCLM (deriv (boxStrand w m (w.slotAt (hw.idx j) b)) (w.markDepth j)))
      (w.markDepth j) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hd
  have hre' := hasDerivAt_boxStrand_re w m (hw.idx j) b (hw.length_mul_markDepth j)
  have e : (deriv (boxStrand w m (w.slotAt (hw.idx j) b)) (w.markDepth j)).re =
      (if b then Real.pi else -Real.pi) * w.length := hre.unique hre'
  have hdep := depth_branchPt hbox hw j b
  have hd' : HasDerivAt (boxStrand w m (w.slotAt (hw.idx j) b))
      (deriv (boxStrand w m (w.slotAt (hw.idx j) b)) (w.markDepth j))
      (1 - K 0 (branchPt hbox hw j b) 2) := by
    rw [hdep]
    exact hd
  have h := hasDerivAt_curve hbox (boxStrand w) m (apply_branchPt' hbox hw j b)
    (by rw [hdep]; exact hw.markDepth_pos j) (by rw [hdep]; exact hw.markDepth_lt_one j) hd'
  refine ⟨-(deriv (boxStrand w m (w.slotAt (hw.idx j) b)) (w.markDepth j)).im, ?_⟩
  rw [h.deriv, e]

/-- The sign by which the value of the mark `j` is read: the mark is read backwards when the knot
runs through the two strands of its letter in opposite vertical directions. -/
def passSign (hbox : K.carrier ∩ braidBox n = geometricBraid w₀) (hw : w.IsMarked) (j : Fin k) :
    Bool :=
  decide (deriv (fun t => K 0 t 2) (branchPt hbox hw j true) *
    deriv (fun t => K 0 t 2) (branchPt hbox hw j false) < 0)

/-- The curves with the marked word in the box, the value of the mark `j` being `u j` or
`-u j` according to `passSign`. -/
def boxCurve (hbox : K.carrier ∩ braidBox n = geometricBraid w₀) (hw : w.IsMarked)
    (u : Fin k → ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  BoxFamily.curve K w₀ (boxStrand w) (negCoords (passSign hbox hw) u)

omit hperm in
/-- As the coordinate `u j` grows, the passage through the left slot of the letter with the mark
`j` leaves the passage through the right slot at unit speed, away from the viewer or towards the
viewer according to `passSign`. -/
theorem sepVel_boxCurve (u : Fin k → ℝ) (j : Fin k) :
    sepVel (boxCurve hbox hw) (fun j => branchPt hbox hw j true)
      (fun j => branchPt hbox hw j false) u j =
      !₂[0, if passSign hbox hw j then -1 else 1, 0] := by
  have h : ∀ b : Bool, HasDerivAt
      (fun s => boxCurve hbox hw (Function.update u j s) (branchPt hbox hw j b))
      (!₂[0, (if passSign hbox hw j then -1 else 1) * (if b then 1 / 2 else -(1 / 2)), 0] :
        EuclideanSpace ℝ (Fin 3)) 0 := by
    intro b
    have e : (fun s => boxCurve hbox hw (Function.update u j s) (branchPt hbox hw j b)) =
        fun s : ℝ => (!₂[((w.get (hw.idx j)).1.val : ℝ) + 1 / 2,
          (if passSign hbox hw j then -s else s) * (if b then 1 / 2 else -(1 / 2)),
          1 - w.markDepth j] : EuclideanSpace ℝ (Fin 3)) := by
      funext s
      rw [boxCurve, curve_branchPt hbox hw _ j b, negCoords_update, Function.update_self]
    rw [e, Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const (0 : ℝ) (((w.get (hw.idx j)).1.val : ℝ) + 1 / 2)
    · by_cases hσ : passSign hbox hw j = true
      · simp only [hσ, if_true]
        simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (if b then (1 : ℝ) / 2 else -(1 / 2))
      · simp only [hσ]
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (if b then (1 : ℝ) / 2 else -(1 / 2))
    · simpa using hasDerivAt_const (0 : ℝ) (1 - w.markDepth j)
  unfold sepVel
  rw [(h true).deriv, (h false).deriv]
  ext i
  fin_cases i <;> simp
  split_ifs <;> norm_num

/-- **A marked word inside a knot gives a positive unfolding.** The curves that follow the knot
outside the box and run through the braid of the marked word in the box, its marks having real
values of absolute value less than `2`, form a positive unfolding. -/
theorem isPosUnfOn_boxCurve :
    IsPosUnfOn 2 (boxCurve hbox hw) (fun j => branchPt hbox hw j true)
      (fun j => branchPt hbox hw j false) := by
  have hΓ := isBraidFamily_boxStrand w hperm
  have hmem : ∀ u : Fin k → ℝ, (∀ j, |u j| < 2) →
      ∀ j, |negCoords (passSign hbox hw) u j| < 2 := by
    intro u hu j
    unfold negCoords
    split_ifs
    · rw [abs_neg]
      exact hu j
    · exact hu j
  refine ⟨?_, fun u t => BoxFamily.periodic_curve K w₀ (boxStrand w) _ t, fun u hu => ⟨?_, ?_, ?_⟩⟩
  · have e : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => (negCoords (passSign hbox hw) p.1, p.2) :=
      ((contDiff_negCoords _).comp contDiff_fst).prodMk contDiff_snd
    exact (BoxFamily.contDiff_curve hbox hΓ).comp e
  · exact BoxFamily.deriv_curve_ne_zero hbox hΓ _
  · intro s t
    show BoxFamily.curve K w₀ (boxStrand w) _ s = BoxFamily.curve K w₀ (boxStrand w) _ t ↔ _
    rw [curve_boxStrand_eq_iff hbox hw hperm (hmem u hu)]
    simp only [negCoords_apply_eq_zero_iff]
  · intro j hj
    obtain ⟨ya, ha⟩ := exists_deriv_curve_branchPt hbox hw (negCoords (passSign hbox hw) u) j true
    obtain ⟨yb, hb⟩ := exists_deriv_curve_branchPt hbox hw (negCoords (passSign hbox hw) u) j
      false
    have hda : deriv (boxCurve hbox hw u) (branchPt hbox hw j true) = _ := ha
    have hdb : deriv (boxCurve hbox hw u) (branchPt hbox hw j false) = _ := hb
    rw [hda, hdb, sepVel_boxCurve hbox hw u j, tripleProduct_eq]
    have hlen := hw.length_pos j
    have hpi := Real.pi_pos
    have hna := deriv_height_ne_zero hbox (t₀ := branchPt hbox hw j true) (by
      rw [apply_branchPt hbox hw j true]
      exact point_mem_braidBox w₀ _ (hw.markDepth_pos j).le (hw.markDepth_lt_one j).le)
    have hnb := deriv_height_ne_zero hbox (t₀ := branchPt hbox hw j false) (by
      rw [apply_branchPt hbox hw j false]
      exact point_mem_braidBox w₀ _ (hw.markDepth_pos j).le (hw.markDepth_lt_one j).le)
    set da := deriv (fun t => K 0 t 2) (branchPt hbox hw j true) with hda'
    set db := deriv (fun t => K 0 t 2) (branchPt hbox hw j false) with hdb'
    have hval : ∀ e : ℝ, (da • (!₂[-(Real.pi * w.length), ya, 1] : EuclideanSpace ℝ (Fin 3))) 0 *
          (db • (!₂[-(-Real.pi * w.length), yb, 1] : EuclideanSpace ℝ (Fin 3))) 1 *
          (!₂[(0 : ℝ), e, 0] : EuclideanSpace ℝ (Fin 3)) 2 -
        (da • (!₂[-(Real.pi * w.length), ya, 1] : EuclideanSpace ℝ (Fin 3))) 0 *
          (db • (!₂[-(-Real.pi * w.length), yb, 1] : EuclideanSpace ℝ (Fin 3))) 2 *
          (!₂[(0 : ℝ), e, 0] : EuclideanSpace ℝ (Fin 3)) 1 -
        (da • (!₂[-(Real.pi * w.length), ya, 1] : EuclideanSpace ℝ (Fin 3))) 1 *
          (db • (!₂[-(-Real.pi * w.length), yb, 1] : EuclideanSpace ℝ (Fin 3))) 0 *
          (!₂[(0 : ℝ), e, 0] : EuclideanSpace ℝ (Fin 3)) 2 +
        (da • (!₂[-(Real.pi * w.length), ya, 1] : EuclideanSpace ℝ (Fin 3))) 1 *
          (db • (!₂[-(-Real.pi * w.length), yb, 1] : EuclideanSpace ℝ (Fin 3))) 2 *
          (!₂[(0 : ℝ), e, 0] : EuclideanSpace ℝ (Fin 3)) 0 +
        (da • (!₂[-(Real.pi * w.length), ya, 1] : EuclideanSpace ℝ (Fin 3))) 2 *
          (db • (!₂[-(-Real.pi * w.length), yb, 1] : EuclideanSpace ℝ (Fin 3))) 0 *
          (!₂[(0 : ℝ), e, 0] : EuclideanSpace ℝ (Fin 3)) 1 -
        (da • (!₂[-(Real.pi * w.length), ya, 1] : EuclideanSpace ℝ (Fin 3))) 2 *
          (db • (!₂[-(-Real.pi * w.length), yb, 1] : EuclideanSpace ℝ (Fin 3))) 1 *
          (!₂[(0 : ℝ), e, 0] : EuclideanSpace ℝ (Fin 3)) 0 =
        e * (da * db) * (2 * (Real.pi * w.length)) := by
      intro e
      simp
      ring
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [hval]
    by_cases hσ : passSign hbox hw j = true
    · have hneg : da * db < 0 := by
        have := hσ
        unfold passSign at this
        exact of_decide_eq_true this
      simp only [hσ, if_true]
      nlinarith [mul_pos hpi hlen]
    · have hnn : ¬ da * db < 0 := by
        intro hlt
        apply hσ
        unfold passSign
        exact decide_eq_true hlt
      have hpos : 0 < da * db :=
        lt_of_le_of_ne (not_lt.1 hnn) (Ne.symm (mul_ne_zero hna hnb))
      have hσ' : passSign hbox hw j = false := by simpa using hσ
      simp only [hσ', Bool.false_eq_true, if_false]
      nlinarith [mul_pos hpi hlen, mul_pos hpos (mul_pos hpi hlen)]

omit hperm in
/-- At the corner of the cube that belongs to the signs `ε` the curve has, in the box, the
braid word of the marked word in which the signs of the marks that are read backwards are
exchanged. -/
theorem boxCurve_cubeCorner (ε : Fin k → Bool) :
    boxCurve hbox hw (cubeCorner 1 ε) =
      wordCurve K w₀ (w.resolve fun l => xor (passSign hbox hw l) (ε l)) := by
  have e : negCoords (passSign hbox hw) (cubeCorner 1 ε) =
      cubeCorner 1 fun l => xor (passSign hbox hw l) (ε l) := negCoords_corner _ ε
  refine curve_congr fun κ s => ?_
  rw [e, boxStrand_cubeCorner, length_resolve]

end Unfolding

/-- **The cube relation for a braid inside a knot.** Let the knot `K` meet the box of the braids
on `n` strands exactly in the geometric braid of the word `w₀`, and let `w` be a marked word with
the permutation of `w₀` and more than `d` marks. Then the alternating sum of every Vassiliev
invariant of order at most `d` over the `2 ^ k` knots that follow `K` outside the box and have
the braid words of `w` in the box vanishes. -/
theorem altSum_curveVal_wordCurve_eq_zero {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Knot.Link.IsVassilievOfOrderLE d v)
    (hbox : K.carrier ∩ braidBox n = geometricBraid w₀) (hw : w.IsMarked)
    (hperm : w.perm = strandPerm w₀) (hdk : d < k) :
    w.altSum (fun u => curveVal v (wordCurve K w₀ u)) = 0 := by
  have h0 := hasOrderLE_curveVal hv k _ _ (boxCurve hbox hw) 2 1 hdk
    (isChordParams_branchPt hbox hw) (isPosUnfOn_boxCurve hbox hw hperm) one_pos one_lt_two
  unfold cornerSum at h0
  simp only [boxCurve_cubeCorner hbox hw] at h0
  rw [Cube.sum_xor (fun ε => curveVal v (wordCurve K w₀ (w.resolve ε))) (passSign hbox hw)]
    at h0
  rcases neg_one_pow_eq_or ℤ
    (Finset.univ.filter fun i => passSign hbox hw i = true).card with h | h
  · rw [h, one_smul] at h0
    exact h0
  · rw [h, neg_one_smul, neg_eq_zero] at h0
    exact h0

end MarkedWord

end Braid
