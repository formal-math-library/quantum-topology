/-
The double covering of a space branched along the zero set of a complex function.
-/
import Canon.Lemmas.BranchedCover.TubeLift

/-!
# The square root of a function as a double branched covering

Let `F` be a continuous complex function on a space `X`.  The space of the pairs `(x, w)` with
`w² = F x`, the fibre product of `F` and the squaring map of `ℂ`, is projected to `X` by
`(x, w) ↦ x`.  Over a point where `F` is not zero the projection is a covering with two sheets,
the two square roots of `F`.  Suppose that near every zero `b` of `F` there are coordinates
`(z, t)` in `ℂ × ℝ` in which `F` is the complex coordinate `z` times a continuous function
without zeros.  Then the projection is a double covering of `X` branched along the zero set of
`F`.

## Main results

* `BranchedCover.isEvenlyCovered_sq`: the squaring map of `ℂ` evenly covers, with two sheets,
  every point other than the origin.
* `BranchedCover.exists_continuousOn_sq_eq`: a continuous complex function has a continuous
  square root near a point where it is not zero.
* `BranchedCover.exists_chart_sq_of_eq_mul_sq`: the chart of the space of square roots over a
  chart of `X` in which `F` is the complex coordinate times a square.
* `BranchedCover.isDoubleBranchedCover_sqrt`: the double branched covering.
-/

open Set Topology Manifold3

noncomputable section

namespace BranchedCover

variable {X : Type*} [TopologicalSpace X]

/-- Every complex number other than zero is evenly covered, with two sheets, by the squaring
map. -/
theorem isEvenlyCovered_sq {u : ℂ} (hu : u ≠ 0) :
    IsEvenlyCovered (fun z : ℂ => z ^ 2) u (Fin 2) := by
  obtain ⟨w, rfl⟩ := sq_surjective u
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hu
  refine isEvenlyCovered_fin_two_of_involution (τ := fun z : ℂ => -z) isQuotientMap_sq
    continuous_neg (fun z => neg_neg z) sq_eq_sq_iff (x := w) ?_
  intro h
  have h1 : -w = w := h
  exact hw (by linear_combination (-1 / 2 : ℂ) * h1)

/-- A complex function that is continuous on an open set has, near every point of the set where
it is not zero, a continuous square root without zeros. -/
theorem exists_continuousOn_sq_eq {G : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hG : ContinuousOn G U) {b : X} (hb : b ∈ U) (hGb : G b ≠ 0) :
    ∃ (V : Set X) (g : X → ℂ), IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧ ContinuousOn g V ∧
      ∀ x ∈ V, g x ≠ 0 ∧ g x ^ 2 = G x := by
  obtain ⟨s, hs⟩ := sq_surjective (G b)
  have hs' : s ^ 2 = G b := hs
  have hVo : IsOpen (U ∩ G ⁻¹' Metric.ball (G b) ‖G b‖) :=
    hG.isOpen_inter_preimage hU Metric.isOpen_ball
  have hslit : ∀ x ∈ U ∩ G ⁻¹' Metric.ball (G b) ‖G b‖, G x / G b ∈ Complex.slitPlane := by
    rintro x ⟨-, hx⟩
    apply Complex.ball_one_subset_slitPlane
    have hx' : ‖G x - G b‖ < ‖G b‖ := by
      have h := Metric.mem_ball.1 hx
      rwa [dist_eq_norm] at h
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : G x / G b - 1 = (G x - G b) / G b := by field_simp
    rw [h1, norm_div, div_lt_one (norm_pos_iff.2 hGb)]
    exact hx'
  refine ⟨U ∩ G ⁻¹' Metric.ball (G b) ‖G b‖,
    fun x => s * Complex.exp (Complex.log (G x / G b) / 2), hVo,
    ⟨hb, by simpa using hGb⟩, inter_subset_left, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · refine continuousOn_const.mul (ContinuousOn.cexp (ContinuousOn.div_const ?_ _))
    exact ContinuousOn.clog ((hG.mono inter_subset_left).div_const _) hslit
  · refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    rintro rfl
    exact hGb (by rw [← hs']; simp)
  · have h0 : G x / G b ≠ 0 := Complex.slitPlane_ne_zero (hslit x hx)
    rw [mul_pow, ← Complex.exp_nat_mul, hs']
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log (G x / G b) / 2) = Complex.log (G x / G b) := by
      push_cast
      ring
    rw [h2, Complex.exp_log h0]
    field_simp

/-- Let `e'` be a chart of `X` with values in `ℂ × ℝ` on whose domain `F` is the complex
coordinate times the square of a continuous function `g` without zeros.  Then the space of the
pairs `(x, w)` with `w² = F x` has a chart over the domain of `e'`, namely
`(x, w) ↦ (w / g x, t)` with `t` the real coordinate of `x`, in which the projection `(x, w) ↦ x`
is the map `(z, t) ↦ (z², t)`. -/
theorem exists_chart_sq_of_eq_mul_sq {F : X → ℂ} (e' : OpenPartialHomeomorph X (ℂ × ℝ))
    {g : X → ℂ} (hg : ContinuousOn g e'.source) (hg0 : ∀ x ∈ e'.source, g x ≠ 0)
    (hFg : ∀ x ∈ e'.source, F x = (e' x).1 * g x ^ 2) :
    ∃ e : OpenPartialHomeomorph {q : X × ℂ // F q.1 = q.2 ^ 2} (ℂ × ℝ),
      e.source = (fun y : {q : X × ℂ // F q.1 = q.2 ^ 2} => y.1.1) ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      ∀ y ∈ e.source, e' y.1.1 = ((e y).1 ^ 2, (e y).2) := by
  have hp : Continuous (fun y : {q : X × ℂ // F q.1 = q.2 ^ 2} => y.1.1) :=
    continuous_fst.comp continuous_subtype_val
  -- the point of `X` with the coordinates `(z², t)`
  let ξ : ℂ × ℝ → X := fun q => e'.symm (q.1 ^ 2, q.2)
  have hξs : ∀ q : ℂ × ℝ, (q.1 ^ 2, q.2) ∈ e'.target → ξ q ∈ e'.source := fun q hq =>
    e'.map_target hq
  have hξe : ∀ q : ℂ × ℝ, (q.1 ^ 2, q.2) ∈ e'.target → e' (ξ q) = (q.1 ^ 2, q.2) := fun q hq =>
    e'.right_inv hq
  have hmem : ∀ q : ℂ × ℝ, (q.1 ^ 2, q.2) ∈ e'.target → F (ξ q) = (q.1 * g (ξ q)) ^ 2 :=
    fun q hq => by rw [hFg _ (hξs q hq), hξe q hq, mul_pow]
  -- the square of the complex coordinate of the chart upstairs
  have hsq : ∀ y : {q : X × ℂ // F q.1 = q.2 ^ 2}, y.1.1 ∈ e'.source →
      (y.1.2 / g y.1.1) ^ 2 = (e' y.1.1).1 := fun y hy => by
    rw [div_pow, ← y.2, hFg _ hy, mul_div_assoc, div_self (pow_ne_zero 2 (hg0 _ hy)), mul_one]
  have hξcont : ContinuousOn ξ ((fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target) :=
    e'.continuousOn_symm.comp continuous_sqModel.continuousOn fun q hq => hq
  classical
  let inv : ℂ × ℝ → {q : X × ℂ // F q.1 = q.2 ^ 2} := fun q =>
    if hq : (q.1 ^ 2, q.2) ∈ e'.target then ⟨(ξ q, q.1 * g (ξ q)), hmem q hq⟩
    else ⟨(ξ q, (sq_surjective (F (ξ q))).choose), (sq_surjective (F (ξ q))).choose_spec.symm⟩
  have hinv : ∀ (q : ℂ × ℝ) (hq : (q.1 ^ 2, q.2) ∈ e'.target),
      inv q = ⟨(ξ q, q.1 * g (ξ q)), hmem q hq⟩ := fun q hq => dif_pos hq
  let e : OpenPartialHomeomorph {q : X × ℂ // F q.1 = q.2 ^ 2} (ℂ × ℝ) :=
    { toFun := fun y => (y.1.2 / g y.1.1, (e' y.1.1).2)
      invFun := inv
      source := (fun y : {q : X × ℂ // F q.1 = q.2 ^ 2} => y.1.1) ⁻¹' e'.source
      target := (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target
      map_source' := fun y hy => by
        show ((y.1.2 / g y.1.1) ^ 2, (e' y.1.1).2) ∈ e'.target
        rw [hsq y hy]
        exact e'.map_source hy
      map_target' := fun q hq => by
        show (inv q).1.1 ∈ e'.source
        rw [hinv q hq]
        exact hξs q hq
      left_inv' := fun y hy => by
        have hy' : y.1.1 ∈ e'.source := hy
        have h1 : ((y.1.2 / g y.1.1) ^ 2, (e' y.1.1).2) = e' y.1.1 := by rw [hsq y hy']
        have h2 : ((y.1.2 / g y.1.1) ^ 2, (e' y.1.1).2) ∈ e'.target := by
          rw [h1]
          exact e'.map_source hy'
        have h3 : ξ (y.1.2 / g y.1.1, (e' y.1.1).2) = y.1.1 := by
          show e'.symm ((y.1.2 / g y.1.1) ^ 2, (e' y.1.1).2) = y.1.1
          rw [h1]
          exact e'.left_inv hy'
        show inv (y.1.2 / g y.1.1, (e' y.1.1).2) = y
        rw [hinv _ h2]
        refine Subtype.ext (Prod.ext h3 ?_)
        show y.1.2 / g y.1.1 * g (ξ (y.1.2 / g y.1.1, (e' y.1.1).2)) = y.1.2
        rw [h3, div_mul_cancel₀ _ (hg0 _ hy')]
      right_inv' := fun q hq => by
        have hq' : (q.1 ^ 2, q.2) ∈ e'.target := hq
        show ((inv q).1.2 / g (inv q).1.1, (e' (inv q).1.1).2) = q
        rw [hinv q hq']
        show (q.1 * g (ξ q) / g (ξ q), (e' (ξ q)).2) = q
        rw [hξe q hq', mul_div_assoc, div_self (hg0 _ (hξs q hq')), mul_one]
      open_source := e'.open_source.preimage hp
      open_target := e'.open_target.preimage continuous_sqModel
      continuousOn_toFun := by
        refine ContinuousOn.prodMk (ContinuousOn.div ?_ ?_ fun y hy => hg0 _ hy) ?_
        · exact (continuous_snd.comp continuous_subtype_val).continuousOn
        · exact hg.comp hp.continuousOn fun y hy => hy
        · exact continuous_snd.comp_continuousOn
            (e'.continuousOn.comp hp.continuousOn fun y hy => hy)
      continuousOn_invFun := by
        refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
        have hcong : ContinuousOn (fun q : ℂ × ℝ => (ξ q, q.1 * g (ξ q)))
            ((fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target) :=
          hξcont.prodMk (continuous_fst.continuousOn.mul
            (hg.comp hξcont fun q hq => hξs q hq))
        refine hcong.congr fun q hq => ?_
        show (inv q).1 = _
        rw [hinv q hq] }
  refine ⟨e, rfl, rfl, fun y hy => ?_⟩
  have hy' : y.1.1 ∈ e'.source := hy
  show e' y.1.1 = ((y.1.2 / g y.1.1) ^ 2, (e' y.1.1).2)
  rw [hsq y hy']

/-- **The square root of a function as a double branched covering.**  Let `F` be a continuous
complex function on `X` such that every zero `b` of `F` lies in the domain of a chart `e'` of `X`
with values in `ℂ × ℝ` on which `F` is the complex coordinate of the chart times a continuous
function `G` without zeros.  Then the projection `(x, w) ↦ x` of the space of the pairs `(x, w)`
with `w² = F x` is a double covering of `X` branched along the zero set of `F`. -/
theorem isDoubleBranchedCover_sqrt {F : X → ℂ} (hF : Continuous F)
    (h : ∀ b, F b = 0 → ∃ (e' : OpenPartialHomeomorph X (ℂ × ℝ)) (G : X → ℂ),
      b ∈ e'.source ∧ ContinuousOn G e'.source ∧
        ∀ x ∈ e'.source, G x ≠ 0 ∧ F x = (e' x).1 * G x) :
    IsDoubleBranchedCover (fun y : {q : X × ℂ // F q.1 = q.2 ^ 2} => y.1.1) (F ⁻¹' {0}) := by
  refine ⟨fun x hx => isEvenlyCovered_pullback_fst hF (isEvenlyCovered_sq hx), fun b hb => ?_⟩
  obtain ⟨e₀, G, hb₀, hG, hFG⟩ := h b hb
  obtain ⟨V, g, hV, hbV, -, hg, hgV⟩ :=
    exists_continuousOn_sq_eq e₀.open_source hG hb₀ (hFG b hb₀).1
  have hs : (e₀.restrOpen V hV).source = e₀.source ∩ V := e₀.restrOpen_source V hV
  obtain ⟨e, hes, het, hcomm⟩ := exists_chart_sq_of_eq_mul_sq (F := F) (e₀.restrOpen V hV)
    (g := g) (hg.mono (by rw [hs]; exact inter_subset_right))
    (fun x hx => (hgV x (by rw [hs] at hx; exact hx.2)).1)
    (fun x hx => by
      rw [hs] at hx
      rw [(hgV x hx.2).2]
      exact (hFG x hx.1).2)
  refine (exists_charts_sq_iff_polarDouble _ _ b).1
    ⟨e, e₀.restrOpen V hV, by rw [hs]; exact ⟨hb₀, hbV⟩, hes, het, hcomm, fun x hx => ?_⟩
  rw [hs] at hx
  obtain ⟨hGx, hFx⟩ := hFG x hx.1
  show F x = 0 ↔ (e₀ x).1 = 0
  rw [hFx, mul_eq_zero]
  exact ⟨fun h => h.resolve_right hGx, fun h => Or.inl h⟩

end BranchedCover
