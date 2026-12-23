/-
The signs of two tetrahedra across a common side.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.VertexOrders
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Topology.SimplexVertices
import Canon.Topology.Triangulation.NormalPath

/-!
# Signs across a common side

Across a pair of glued sides two lifted tetrahedra form, after a translation, a map of a small
ball that is continuous and injective, so that it has one degree on both halves. Hence the signs
`ε (-1)ⁱ` of the two sides are opposite.

## Main results

* `Hyperbolic.AdmissibleData.simplexSign_lift`: the degree of a lifted tetrahedron.
* `Hyperbolic.AdmissibleData.isOrientation_sign`: the signs orient the gluing.
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree Filter
open scoped MatrixGroups

namespace Hyperbolic

namespace AdmissibleData

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The sign of a lifted tetrahedron of admissible data. -/
def sign (D : AdmissibleData Γ) (t : Fin D.gluing.numTet) : ℤ :=
  simplexSign fun x => (D.idealization.lift t x).coordinates

/-- The lift of a tetrahedron in coordinates. -/
def coordLift (D : AdmissibleData Γ) (t : Fin D.gluing.numTet) (u : E3) : E3 :=
  (D.idealization.lift t (simplexRetract u)).coordinates

/-- The lift is continuous in coordinates away from the vertices. -/
theorem continuousAt_coordLift (D : AdmissibleData Γ) (t : Fin D.gluing.numTet) {u : E3}
    {a b : Fin 4} (hab : a ≠ b) (ha : simplexRetract u a ≠ 0) (hb : simplexRetract u b ≠ 0) :
    ContinuousAt (D.coordLift t) u :=
  continuous_coordinates.continuousAt.comp (ContinuousAt.comp (g := D.idealization.lift t)
    ((D.idealization.continuousOn_lift t).continuousAt (stdSimplex.isOpen_ne_vertex.mem_nhds
      (stdSimplex.ne_vertex_of_ne_zero hab ha hb))) simplexRetract.continuous.continuousAt)

/-- The coordinates of a point of the open tetrahedron are positive. -/
theorem _root_.Hyperbolic.simplexRetract_pos {u : E3} (hu : u ∈ openSimplex) (k : Fin 4) :
    0 < simplexRetract u k := by
  rw [simplexRetract_apply fun k => ((mem_openSimplex_iff.1 hu) k).le]
  exact (mem_openSimplex_iff.1 hu) k

/-- A point of the open tetrahedron is not a vertex. -/
theorem _root_.Hyperbolic.simplexRetract_ne_vertex {u : E3} (hu : u ∈ openSimplex) (i : Fin 4) :
    simplexRetract u ≠ stdSimplex.vertex i :=
  stdSimplex.ne_vertex_of_ne_zero (show (0 : Fin 4) ≠ 1 by decide) (simplexRetract_pos hu 0).ne'
    (simplexRetract_pos hu 1).ne' i

/-- **The sign of a lifted tetrahedron is its degree.** -/
theorem simplexSign_lift (D : AdmissibleData Γ) (t : Fin D.gluing.numTet) :
    (D.sign t = 1 ∨ D.sign t = -1) ∧
      ∀ u ∈ openSimplex, Carries stdClass (D.sign t • stdClass) (D.coordLift t) u := by
  have heq : ∀ u ∈ openSimplex,
      simplexMap (fun x => (D.idealization.lift t x).coordinates) u = D.coordLift t u :=
    fun u hu => by rw [simplexMap, dif_pos hu, coordLift, simplexRetract_of_mem hu]
  have hc : ContinuousOn (simplexMap fun x => (D.idealization.lift t x).coordinates)
      openSimplex :=
    ContinuousOn.congr (fun u hu => (D.continuousAt_coordLift t (show (0 : Fin 4) ≠ 1 by decide)
      (simplexRetract_pos hu 0).ne' (simplexRetract_pos hu 1).ne').continuousWithinAt) heq
  have hi : InjOn (simplexMap fun x => (D.idealization.lift t x).coordinates) openSimplex := by
    intro u hu v hv h
    rw [heq u hu, heq v hv] at h
    have e : D.gluing.toSpace t (simplexRetract u) = D.gluing.toSpace t (simplexRetract v) := by
      apply D.homeo.injective
      rw [← D.idealization.lift_spec _ _ (simplexRetract_ne_vertex hu),
        ← D.idealization.lift_spec _ _ (simplexRetract_ne_vertex hv), coordinates_injective h]
    have e' := (OrderedGluing.eq_of_toSpace_eq_of_pos (simplexRetract_pos hu) e).2
    ext k
    have := congrArg (fun z : stdSimplex ℝ (Fin 4) => z k.succ) e'
    simp only [simplexRetract_apply (fun k => ((mem_openSimplex_iff.1 hu) k).le),
      simplexRetract_apply (fun k => ((mem_openSimplex_iff.1 hv) k).le), bary,
      Fin.cons_succ] at this
    exact this.symm
  obtain ⟨hs, h⟩ := carries_simplexSign hc hi
  exact ⟨hs, fun u hu => (h u hu).congr
    (Filter.eventually_of_mem (isOpen_openSimplex.mem_nhds hu) heq)⟩

/-- **The signs across a pair of glued sides are opposite.** -/
theorem sign_partner (D : AdmissibleData Γ) (f : Fin D.gluing.numTet × Fin 4) :
    D.sign (D.gluing.partner f).1 * (-1) ^ ((D.gluing.partner f).2 : ℕ) =
      -(D.sign f.1 * (-1) ^ (f.2 : ℕ)) := by
  obtain ⟨t, i⟩ := f
  set t' := (D.gluing.partner (t, i)).1
  set i' := (D.gluing.partner (t, i)).2
  have hne : t = t' → i ≠ i' := fun ht hi =>
    D.gluing.partner_ne (t, i) (Prod.ext ht.symm hi.symm)
  obtain ⟨A, hAΓ, hA, -⟩ := D.idealization.exists_glue (t, i)
  let c : E3 := !₂[1 / 3, 1 / 3, 0]
  let W : Set E3 := Metric.ball c (1 / 16)
  have hnear : ∀ v ∈ W, |v 0 - 1 / 3| < 1 / 16 ∧ |v 1 - 1 / 3| < 1 / 16 ∧ |v 2| < 1 / 16 :=
    fun v hv => by
    have key : ∀ j, |v j - c j| < 1 / 16 := fun j =>
      lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (p := 2) (v - c) j)
        (by rwa [Metric.mem_ball, dist_eq_norm] at hv)
    exact ⟨by simpa [c] using key 0, by simpa [c] using key 1, by simpa [c] using key 2⟩
  -- the weights on the nonnegative side
  have hside : ∀ (n : Fin 4), ∀ v ∈ W, 0 ≤ v 2 →
      simplexRetract (sideMap n v) n = v 2 ∧
      (∀ j, simplexRetract (sideMap n v) (n.succAbove j) =
        (![1 - v 0 - v 1 - v 2, v 0, v 1] : Fin 3 → ℝ) j) ∧
      (∀ e, e ≠ n → 1 / 16 < simplexRetract (sideMap n v) e) := by
    intro n v hv h2
    obtain ⟨h0, h1, h3⟩ := hnear v hv
    rw [abs_lt] at h0 h1 h3
    have hc : ∀ j, (1 : ℝ) / 16 < (![1 - v 0 - v 1 - v 2, v 0, v 1] : Fin 3 → ℝ) j := fun j => by
      fin_cases j <;> simp <;> linarith
    have hw : ∀ e, simplexRetract (sideMap n v) e = sideWeights n v e := fun e => by
      rw [simplexRetract_apply, bary_sideMap]
      intro d
      rw [bary_sideMap]
      rcases Fin.eq_self_or_eq_succAbove n d with rfl | ⟨j, rfl⟩
      · simp [sideWeights, h2]
      · simpa [sideWeights] using (lt_trans (by norm_num) (hc j)).le
    refine ⟨by simp [hw, sideWeights], fun j => by simp [hw, sideWeights], fun e he => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq he
    simpa [hw, sideWeights] using hc j
  have hflip : ∀ v ∈ W, flipSide v ∈ W := fun v hv => by
    have e : flipSide v - c = flipSide (v - c) := by ext j; fin_cases j <;> simp [flipSide, c]
    have hn : ∀ w : E3, ‖flipSide w‖ = ‖w‖ := fun w => by
      simp [flipSide, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
    rwa [e, hn]
  have hflip2 : ∀ v : E3, flipSide v 2 = -v 2 := fun v => by simp [flipSide]
  -- the points of the two halves are not corners
  have hcor : ∀ (n : Fin 4), ∀ v ∈ W, 0 ≤ v 2 → ∀ e,
      simplexRetract (sideMap n v) ≠ stdSimplex.vertex e := fun n v hv h2 =>
    stdSimplex.ne_vertex_of_ne_zero
      (Fin.succAbove_right_injective.ne (show (0 : Fin 3) ≠ 1 by decide))
      ((lt_trans (by norm_num) ((hside n v hv h2).2.2 _ (Fin.succAbove_ne n 0))).ne')
      ((lt_trans (by norm_num) ((hside n v hv h2).2.2 _ (Fin.succAbove_ne n 1))).ne')
  -- the map of the ball
  let G₁ : E3 → E3 := coordMap (moebius A) ∘ D.coordLift t ∘ sideMap i
  let G₂ : E3 → E3 := D.coordLift t' ∘ sideMap i' ∘ flipSide
  let Φ : E3 → E3 := fun v => if 0 ≤ v 2 then G₁ v else G₂ v
  have hzero : ∀ v ∈ W, v 2 = 0 → G₁ v = G₂ v := by
    intro v hv h2
    have hpos (j : Fin 3) : 0 < (![1 - v 0 - v 1 - v 2, v 0, v 1] : Fin 3 → ℝ) j := by
      rw [← (hside i v hv h2.ge).2.1 j]
      exact lt_trans (by norm_num) ((hside i v hv h2.ge).2.2 _ (Fin.succAbove_ne i j))
    let u : stdSimplex ℝ (Fin 3) := ⟨![1 - v 0 - v 1 - v 2, v 0, v 1], fun j => (hpos j).le, by
      simp [Fin.sum_univ_three, h2]; ring⟩
    have hu : ∀ n : Fin 4, simplexRetract (sideMap n v) = stdSimplex.map n.succAbove u :=
      fun n => by
      obtain ⟨h1, h3, -⟩ := hside n v hv h2.ge
      refine Subtype.ext (funext fun e => ?_)
      rcases Fin.eq_self_or_eq_succAbove n e with rfl | ⟨j, rfl⟩
      · refine h1.trans (h2.trans ?_)
        by_contra h0
        obtain ⟨j, -, hj⟩ := (stdSimplex.support_map e.succAbove u).le (Ne.symm h0)
        exact Fin.succAbove_ne e j hj
      · exact (h3 j).trans (stdSimplex.map_apply_of_injOn (s := univ) (z := u) (a := j)
          Fin.succAbove_right_injective.injOn (subset_univ _) (mem_univ j)).symm
    have hfl : flipSide v = v := by
      ext j
      fin_cases j <;> simp [flipSide, h2]
    rw [show G₁ v = _ from coordMap_apply _ _, hu i,
      show G₂ v = D.coordLift t' (sideMap i' (flipSide v)) from rfl, hfl, coordLift, hu i',
      hA u (stdSimplex.ne_vertex_of_ne_zero (show (0 : Fin 3) ≠ 1 by decide) (hpos 0).ne'
        (hpos 1).ne')]
  have hc₁ : ∀ v ∈ W, 0 ≤ v 2 → ContinuousAt G₁ v := fun v hv h2 => by
    obtain ⟨-, -, hpos⟩ := hside i v hv h2
    refine ContinuousAt.comp ?_ ((D.continuousAt_coordLift t
      (Fin.succAbove_right_injective.ne (show (0 : Fin 3) ≠ 1 by decide))
      ((lt_trans (by norm_num) (hpos _ (Fin.succAbove_ne i 0))).ne')
      ((lt_trans (by norm_num) (hpos _ (Fin.succAbove_ne i 1))).ne')).comp
        (continuous_sideMap i).continuousAt)
    exact (continuousOn_injOn_coordMap (moebius A).continuous (moebius A).injective).1.continuousAt
      (isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨_, rfl⟩)
  have hflipc : Continuous flipSide := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
    fin_cases j <;> simp <;> fun_prop)
  have hc₂ : ∀ v ∈ W, v 2 ≤ 0 → ContinuousAt G₂ v := fun v hv h2 => by
    obtain ⟨-, -, hpos⟩ := hside i' (flipSide v) (hflip v hv) (by rw [hflip2]; linarith)
    exact ContinuousAt.comp (g := D.coordLift t') (f := sideMap i' ∘ flipSide) (x := v)
      (D.continuousAt_coordLift t'
      (Fin.succAbove_right_injective.ne (show (0 : Fin 3) ≠ 1 by decide))
      ((lt_trans (by norm_num) (hpos _ (Fin.succAbove_ne i' 0))).ne')
      ((lt_trans (by norm_num) (hpos _ (Fin.succAbove_ne i' 1))).ne'))
      ((continuous_sideMap i').comp hflipc).continuousAt
  have hsubset : frontier {v : E3 | 0 ≤ v 2} ⊆ {v | v 2 = 0} := fun v hv =>
    (frontier_le_subset_eq continuous_const (PiLp.continuous_apply 2 _ 2) hv).symm
  have hcont : ContinuousOn Φ W := by
    refine ContinuousOn.if (fun v ⟨hv, hv'⟩ => hzero v hv (hsubset hv')) ?_ ?_
    · rintro v ⟨hv, hv'⟩
      rw [(isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).closure_eq] at hv'
      exact (hc₁ v hv hv').continuousWithinAt
    · rintro v ⟨hv, hv'⟩
      have : v 2 ≤ 0 := closure_minimal (t := {v : E3 | v 2 ≤ 0})
        (fun w hw => (not_le.1 hw).le) (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const)
        hv'
      exact (hc₂ v hv this).continuousWithinAt
  -- the point of the glued space of a point of the ball
  have hspace : ∀ v ∈ W, ∃ p : UpperHalfSpace, Φ v = p.coordinates ∧
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := Γ) p) =
        D.homeo (if 0 ≤ v 2 then D.gluing.toSpace t (simplexRetract (sideMap i v))
          else D.gluing.toSpace t' (simplexRetract (sideMap i' (flipSide v)))) := by
    intro v hv
    by_cases h2 : 0 ≤ v 2
    · refine ⟨moebius A (D.idealization.lift t (simplexRetract (sideMap i v))),
        (if_pos h2).trans (coordMap_apply _ _), ?_⟩
      rw [if_pos h2, ← D.idealization.lift_spec _ _ (hcor i v hv h2),
        ← CuspidalHalfSpace.translate_ofPoint A hAΓ, CuspidalHalfSpace.mk_translate]
    · refine ⟨D.idealization.lift t' (simplexRetract (sideMap i' (flipSide v))), if_neg h2, ?_⟩
      rw [if_neg h2, ← D.idealization.lift_spec _ _
        (hcor i' (flipSide v) (hflip v hv) (by rw [hflip2]; linarith))]
  have hinj : InjOn Φ W := by
    intro v hv w hw he
    obtain ⟨p, hp, hp2⟩ := hspace v hv
    obtain ⟨q, hq, hq2⟩ := hspace w hw
    rw [hp, hq] at he
    rw [coordinates_injective he, hq2] at hp2
    have e := D.homeo.injective hp2
    clear hp hq hp2 hq2
    have hinjside : ∀ (n : Fin 4) (v w : E3), v ∈ W → w ∈ W → 0 ≤ v 2 → 0 ≤ w 2 →
        simplexRetract (sideMap n v) = simplexRetract (sideMap n w) → v = w := by
      intro n v w hv hw h2 h2' he
      obtain ⟨a1, a2, -⟩ := hside n v hv h2
      obtain ⟨b1, b2, -⟩ := hside n w hw h2'
      ext j
      fin_cases j
      · simpa [a2, b2] using congrArg (fun z : stdSimplex ℝ (Fin 4) => z (n.succAbove 1)) he
      · simpa [a2, b2] using congrArg (fun z : stdSimplex ℝ (Fin 4) => z (n.succAbove 2)) he
      · simpa [a1, b1] using congrArg (fun z : stdSimplex ℝ (Fin 4) => z n) he
    have hflinj : ∀ v w : E3, flipSide v = flipSide w → v = w := fun v w he => by
      ext j
      have := congrArg (fun z : E3 => z j) he
      fin_cases j <;> simpa [flipSide] using this
    -- a point on one half is never one of the other
    have cross : ∀ x y : E3, x ∈ W → y ∈ W → 0 ≤ x 2 → 0 < y 2 →
        D.gluing.toSpace t (simplexRetract (sideMap i x)) ≠
          D.gluing.toSpace t' (simplexRetract (sideMap i' y)) := by
      intro x y hx hy hx2 hy2 he
      obtain ⟨a1, -, a3⟩ := hside i' y hy hy2.le
      obtain ⟨b1, -, b3⟩ := hside i x hx hx2
      have hpos : ∀ e, 0 < simplexRetract (sideMap i' y) e := fun e => by
        by_cases hei : e = i'
        · rw [hei, a1]; exact hy2
        · exact lt_trans (by norm_num) (a3 e hei)
      obtain ⟨ht, hxy⟩ := OrderedGluing.eq_of_toSpace_eq_of_pos hpos he.symm
      have hii := hne ht
      have := b3 i' hii.symm
      rw [hxy, a1] at this
      linarith [le_abs_self (y 2), (hnear y hy).2.2]
    by_cases h2 : 0 ≤ v 2 <;> by_cases h2' : 0 ≤ w 2
    · rw [if_pos h2, if_pos h2'] at e
      refine hinjside i v w hv hw h2 h2' ?_
      obtain ⟨a1, -, a3⟩ := hside i v hv h2
      rcases h2.eq_or_lt with hv0 | hv0
      · rcases OrderedGluing.eq_or_side_of_toSpace_eq (i := i) (a1.trans hv0.symm)
          (fun e he => lt_trans (by norm_num) (a3 e he)) e.symm with ⟨-, hx⟩ | ⟨ht, hz, -⟩
        · exact hx.symm
        · obtain ⟨-, -, b3⟩ := hside i w hw h2'
          have := b3 i' (hne ht).symm
          rw [hz] at this
          norm_num at this
      · refine (OrderedGluing.eq_of_toSpace_eq_of_pos (fun e => ?_) e.symm).2.symm
        by_cases hei : e = i
        · rw [hei, a1]; exact hv0
        · exact lt_trans (by norm_num) (a3 e hei)
    · rw [if_pos h2, if_neg h2'] at e
      exact absurd e.symm (cross v (flipSide w) hv (hflip w hw) h2 (by rw [hflip2]; linarith))
    · rw [if_neg h2, if_pos h2'] at e
      exact absurd e (cross w (flipSide v) hw (hflip v hv) h2' (by rw [hflip2]; linarith))
    · rw [if_neg h2, if_neg h2'] at e
      refine hflinj v w (hinjside i' _ _ (hflip v hv) (hflip w hw) (by rw [hflip2]; linarith)
        (by rw [hflip2]; linarith) ?_)
      obtain ⟨a1, -, a3⟩ := hside i' (flipSide v) (hflip v hv) (by rw [hflip2]; linarith)
      refine (OrderedGluing.eq_of_toSpace_eq_of_pos (fun e => ?_) e.symm).2.symm
      by_cases hei : e = i'
      · rw [hei, a1, hflip2]; linarith
      · exact lt_trans (by norm_num) (a3 e hei)
  -- the degree on the two halves
  obtain ⟨d, hd, hΦ⟩ := exists_mapDegree Metric.isOpen_ball (convex_ball c _).isPreconnected
    hcont hinj
  obtain ⟨d₀, hd₀, hS⟩ := exists_degree_sideMap
  obtain ⟨hst, hε⟩ := D.simplexSign_lift t
  obtain ⟨hst', hε'⟩ := D.simplexSign_lift t'
  have hsimp : ∀ (n : Fin 4), ∀ v ∈ W, 0 < v 2 → sideMap n v ∈ openSimplex := by
    intro n v hv h2
    obtain ⟨h0, h1, h3⟩ := hnear v hv
    rw [abs_lt] at h0 h1 h3
    rw [mem_openSimplex_iff, bary_sideMap]
    intro e
    rcases Fin.eq_self_or_eq_succAbove n e with rfl | ⟨j, rfl⟩
    · simpa [sideWeights] using h2
    · simp only [sideWeights, Fin.insertNth_apply_succAbove]
      fin_cases j <;> simp <;> linarith
  have hsign : ∀ (n : Fin 4) (m : ℕ), n = m → (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 :=
    fun _ m _ => neg_one_pow_eq_or ℤ m
  let vp : E3 := !₂[1 / 3, 1 / 3, 1 / 32]
  let vm : E3 := !₂[1 / 3, 1 / 3, -(1 / 32)]
  have hvp : vp ∈ W := by
    simp [W, c, vp, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
  have hvm : vm ∈ W := by
    simp [W, c, vm, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
  have h1 : Carries stdClass ((d₀ * (-1) ^ (i : ℕ) * D.sign t) • stdClass) Φ vp := by
    have hm : Carries stdClass ((1 : ℤ) • stdClass) (coordMap (moebius A))
        ((D.coordLift t ∘ sideMap i) vp) := by
      rw [one_smul]
      exact carries_moebius A _
    have := carries_comp_degree
      (carries_comp_degree (hS i vp) (hε _ (hsimp i vp hvp (by simp [vp])))) hm
    rw [mul_one] at this
    refine this.congr ?_
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).mem_nhds
      (show (0 : ℝ) < vp 2 by simp [vp])] with v hv
    exact (if_pos hv.le).symm
  have h2 : Carries stdClass ((-1 * (d₀ * (-1) ^ (i' : ℕ)) * D.sign t') • stdClass) Φ vm := by
    have := carries_comp_degree (carries_comp_degree (carries_flipSide vm) (hS i' (flipSide vm)))
      (hε' _ (hsimp i' (flipSide vm) (hflip vm hvm) (by simp [hflip2, vm])))
    refine this.congr ?_
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const).mem_nhds
      (show vm 2 < (0 : ℝ) by simp [vm])] with v hv
    exact (if_neg (not_le.2 hv)).symm
  have e1 := degree_unique ?_ hd h1 (hΦ vp hvp)
  have e2 := degree_unique ?_ hd h2 (hΦ vm hvm)
  · rcases hd₀ with rfl | rfl <;> linarith
  · rcases hd₀ with rfl | rfl <;> rcases hst' with e | e <;>
      rcases hsign i' i' rfl with e'' | e'' <;> simp [e, e'']
  · rcases hd₀ with rfl | rfl <;> rcases hst with e | e <;>
      rcases hsign i i rfl with e'' | e'' <;> simp [e, e'']

/-- **The signs of the lifts of admissible data orient the gluing.** -/
theorem isOrientation_sign (D : AdmissibleData Γ) : D.gluing.IsOrientation D.sign :=
  ⟨fun t => (D.simplexSign_lift t).1, D.sign_partner⟩

end AdmissibleData

end Hyperbolic
