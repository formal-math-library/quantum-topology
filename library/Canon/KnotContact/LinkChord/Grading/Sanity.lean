/-
Tests of the grading of the chords of a conormal torus and a fibre sphere by a connecting path.
-/
import Canon.KnotContact.LinkChord.Grading
import Canon.KnotContact.LinkChord.Sanity
import Canon.Lemmas.KnotContact.LinkGrading

/-!
# Tests of the grading by a connecting path

The tangent planes of both components are Legendrian planes.  The planes along a path do not turn if
each of them projects onto the tangent plane of the sphere of covectors.  Such paths exist for every
knot and point, and for those that begin on an upper sheet of the torus the degrees are
`KnotContact.LinkChord.degree`.  Other paths shift the degrees to and from the knot oppositely.  An
ellipse and a point above its centre have mixed chords of four kinds.
-/

noncomputable section

namespace KnotContact.LinkGradingSanity

open scoped RealInnerProductSpace
open Real ConormalSanity LinkChordSanity

variable {K : SpaceKnot} {p : Space}

/-! ### Legendrian planes -/

/-- The tangent planes of the torus are Legendrian. -/
theorem exists_isLegendrianFrame_torus {x : Phase} (hx : x ∈ unitConormal K) :
    ∃ v, IsLegendrianFrame x v ∧ ∀ i, v i ∈ tangentConeAt ℝ (unitConormal K) x := by
  obtain ⟨hT, hu, huT⟩ := isUnitPair_liftTangent hx
  set T := liftTangent K x
  set κ := liftCurvature K x
  obtain ⟨hTB, hB⟩ := inner_self_cross T x.2
  have hl := linearIndependent_cross hT hu huT
  refine ⟨![(T, -κ • T), (0, cross T x.2)], ⟨hu, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Fin.forall_fin_two.2 ⟨by simp [real_inner_smul_right, huT], hB⟩
  · exact Fin.forall_fin_two.2 ⟨huT, inner_zero_right _⟩
  · simp [hTB]
  · refine .of_comp (LinearMap.snd ℝ Space Space + (κ + 1) • LinearMap.fst ℝ Space Space) ?_
    convert hl using 1
    ext1 i
    fin_cases i
    · simp
      module
    · simp
  · exact Fin.forall_fin_two.2 ⟨(mem_tangentConeAt_iff hx).2 ⟨1, 0, by simp [T, κ]⟩,
      (mem_tangentConeAt_iff hx).2 ⟨0, 1, by simp [T]⟩⟩

/-- So are those of the fibre sphere. -/
theorem exists_isLegendrianFrame_fibre {x : Phase} (hx : x ∈ unitFibre p) :
    ∃ v, IsLegendrianFrame x v ∧ ∀ i, v i ∈ tangentConeAt ℝ (unitFibre p) x := by
  obtain ⟨q, u⟩ := x
  obtain ⟨rfl, hu⟩ : q = p ∧ ‖u‖ = 1 := hx
  obtain ⟨T, hT, huT⟩ := exists_unit_tangent u
  obtain ⟨-, hB⟩ := inner_self_cross T u
  refine ⟨![(0, T), (0, cross T u)], ⟨hu, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Fin.forall_fin_two.2 ⟨huT, hB⟩
  · exact Fin.forall_fin_two.2 ⟨inner_zero_right _, inner_zero_right _⟩
  · simp
  · refine .of_comp (LinearMap.snd ℝ Space Space) ?_
    convert linearIndependent_cross hT hu huT using 1
    ext1 i
    fin_cases i <;> rfl
  · simp only [Checks.LagrangianProjection.mem_tangentConeAt_unitFibre hu]
    exact Fin.forall_fin_two.2 ⟨⟨rfl, huT⟩, rfl, hB⟩

/-- A plane that contains the direction of the Reeb flow is not, nor is one that contains a change
of length of the covector. -/
theorem not_isLegendrianFrame {x : Phase} {v : Fin 2 → Phase}
    (h : v 0 = (x.2, 0) ∨ v 0 = (0, x.2)) : ¬ IsLegendrianFrame x v := fun h1 => by
  have h2 := real_inner_self_eq_norm_sq x.2
  rw [h1.norm_eq] at h2
  rcases h with h | h
  · have h3 := h1.contact 0
    rw [h, h2] at h3
    norm_num at h3
  · have h3 := h1.tangent 0
    rw [h, h2] at h3
    norm_num at h3

/-! ### Connecting paths -/

/-- A connecting path stays in the unit cotangent bundle. -/
theorem norm_snd (δ : ConnectingPath K p) (t : unitInterval) : ‖(δ.point t).2‖ = 1 :=
  (δ.isLegendrianFrame t).norm_eq

/-- For every knot and point there is a connecting path whose planes do not turn and that begins on
an upper sheet of the torus, where the knot is curved against the covector. -/
theorem exists_path (K : SpaceKnot) (p : Space) : ∃ (δ : ConnectingPath K p) (s : ℝ),
    (∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) ∧ K 0 s = (δ.point 0).1 ∧
      ⟪(δ.point 0).2, deriv (deriv (K 0)) s⟫ < 0 := by
  obtain ⟨x, hx, hκ⟩ := exists_liftCurvature_neg K
  obtain ⟨δ, hδ, rfl⟩ := ConnectingPath.exists_linearIndependent hx hκ.ne p
  obtain ⟨s, hs, -⟩ := id hx
  refine ⟨δ, s, hδ, hs, ?_⟩
  rw [liftCurvature, ← hs, (deriv_parameter K s).2] at hκ
  exact neg_of_div_neg_left hκ (by positivity)

/-- For the unit circle the upper sheets are those with a positive last coordinate. -/
theorem upper_sheet_circle (s : ℝ) (v : Space) :
    ⟪v, deriv (deriv (Knot.unknot 0)) s⟫ = -⟪Knot.unknot 0 s, v⟫ := by
  have h : deriv (fun t => !₂[-sin t, cos t, 0]) s = (!₂[-cos s, -sin s, 0] : Space) :=
    (hasDerivAt_vec (hasDerivAt_sin s).neg (hasDerivAt_cos s) (hasDerivAt_const s 0)).deriv
  rw [funext deriv_unknot, h, unknot_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-! ### Gradings -/

/-- Every connecting path has a grading, and only one up to an integer. -/
theorem exists_isGrading_iff (hp : ∀ s, K 0 s ≠ p) (δ : ConnectingPath K p) :
    ∃ θ, δ.IsGrading θ ∧ ∀ θ', δ.IsGrading θ' →
      ∃ m : ℤ, ∀ x ∈ unitConormal K ∪ unitFibre p, θ' x = θ x + m := by
  obtain ⟨θ, hθ⟩ := ConnectingPath.exists_isGrading hp δ
  obtain ⟨d, hd⟩ := δ.exists_hasShift hp
  refine ⟨θ, hθ, fun θ' hθ' => ?_⟩
  obtain ⟨m, h1, h2⟩ := hθ.exists_int hp hd
  obtain ⟨n, h3, h4⟩ := hθ'.exists_int hp hd
  refine ⟨n - m, ?_⟩
  rintro x (hx | hx)
  · rw [h1 x hx, h3 x hx]
    push_cast
    ring
  · rw [h2 x hx, h4 x hx]
    push_cast
    ring

/-! ### The degrees -/

/-- **The degrees of the chords are Morse indices**: for a path whose planes do not turn and that
begins on an upper sheet of the torus, a chord has the degree `KnotContact.LinkChord.degree` and no
other. -/
theorem exists_path_forall_hasGrading_iff (h : HasMorseLinkChords K p) :
    ∃ δ : ConnectingPath K p, (∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) ∧
      ∀ (c : LinkChord K p) (k : ℤ), c.HasGrading δ k ↔ k = c.degree := by
  obtain ⟨δ, s, hδ, hs, hκ⟩ := exists_path K p
  exact ⟨δ, hδ, LinkChord.hasGrading_iff h hδ hs hκ⟩

/-- Other paths shift the degrees of the chords to the knot and of those from it oppositely, and do
not change those of the others. -/
theorem exists_shift (h : HasMorseLinkChords K p) (δ : ConnectingPath K p) :
    ∃ d : ℤ, ∀ (c : LinkChord K p) (k : ℤ), (c.IsToKnot → (c.HasGrading δ k ↔ k = c.degree + d)) ∧
      (c.IsFromKnot → (c.HasGrading δ k ↔ k = c.degree - d)) ∧
        (c.IsPure → (c.HasGrading δ k ↔ k = c.degree)) :=
  (δ.exists_hasShift h.notMem).imp fun _ hd => LinkChord.hasGrading_iff_of_hasShift h hd

/-- The shift is one for a path whose planes do not turn and that begins on a lower sheet. -/
theorem lower_sheet (h : HasMorseLinkChords K p) {δ : ConnectingPath K p}
    (hδ : ∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) {s : ℝ} (hs : K 0 s = (δ.point 0).1)
    (hκ : 0 < ⟪(δ.point 0).2, deriv (deriv (K 0)) s⟫) (c : LinkChord K p) (k : ℤ) :
    (c.IsToKnot → (c.HasGrading δ k ↔ k = c.degree + 1)) ∧
      (c.IsFromKnot → (c.HasGrading δ k ↔ k = c.degree - 1)) := by
  have hd := ConnectingPath.hasShift_of_linearIndependent hδ
  rw [liftCurvature, ← hs, (deriv_parameter K s).1, (deriv_parameter K s).2,
    if_neg (div_nonneg hκ.le (by positivity)).not_gt] at hd
  exact (LinkChord.hasGrading_iff_of_hasShift h hd c k).imp_right And.left

/-! ### An ellipse and a point above its centre -/

/-- The distance from the point to a point of the ellipse. -/
theorem norm_ellipse_sub (s : ℝ) : ‖ellipse 0 s - !₂[0, 0, 1]‖ = √(2 + 3 * cos s ^ 2) := by
  rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _),
    ← real_inner_self_eq_norm_mul_norm, ellipse_apply, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_vec, inner_vec, inner_vec, inner_vec]
  linarith [sin_sq_add_cos_sq s]

/-- The second derivative at a point of the ellipse. -/
private theorem footHessian_beyond (s : ℝ) : footHessian ellipse !₂[3, 0, 0] (ellipse 0 s) =
    3 * (sin s ^ 2 - cos s ^ 2) + 6 * cos s := by
  rw [footHessian, (deriv_parameter ellipse s).1, (deriv_parameter ellipse s).2,
    deriv_deriv_ellipse, deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, inner_vec,
    inner_vec]
  ring

/-- The critical points of the distance are the ends of the axis. -/
theorem foot_beyond_iff (s : ℝ) :
    ⟪ellipse 0 s - !₂[3, 0, 0], deriv (ellipse 0) s⟫ = 0 ↔ sin s = 0 := by
  have h : ⟪ellipse 0 s - !₂[3, 0, 0], deriv (ellipse 0) s⟫ = (6 - 3 * cos s) * sin s := by
    rw [deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, inner_vec]
    ring
  rw [h, mul_eq_zero, or_iff_right (by linarith [cos_le_one s])]

/-- The chords are nondegenerate. -/
theorem nondegenerate_beyond : HasMorseLinkChords ellipse !₂[3, 0, 0] where
  notMem s h := by
    have := congrArg (fun v : Space => v 0) h
    simp [ellipse_apply] at this
    linarith [cos_le_one s]
  pure := nondegenerate_ellipse.hasMorseChords
  mixed s hs := by
    rw [foot_beyond_iff] at hs
    rw [footHessian_beyond, hs]
    rcases sin_eq_zero_iff_cos_eq.1 hs with h | h <;> norm_num [h]

/-- The mixed chords have the lengths one and five: for a path whose planes do not turn and that
begins on an upper sheet, those to the knot have the degrees zero and one, and those from it the
degrees one and two. -/
theorem hasGrading_above {δ : ConnectingPath ellipse !₂[0, 0, 1]}
    (hδ : ∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) {s : ℝ}
    (hs : ellipse 0 s = (δ.point 0).1) (hκ : ⟪(δ.point 0).2, deriv (deriv (ellipse 0)) s⟫ < 0)
    (c : LinkChord ellipse !₂[0, 0, 1]) :
    (c.IsToKnot → c.length = √2 ∧ c.HasGrading δ 0 ∨ c.length = √5 ∧ c.HasGrading δ 1) ∧
      (c.IsFromKnot → c.length = √2 ∧ c.HasGrading δ 1 ∨ c.length = √5 ∧ c.HasGrading δ 2) := by
  obtain ⟨-, h1, h2, h3⟩ := kinds ellipse_off c
  simp only [LinkChord.hasGrading_iff nondegenerate_ellipse_point.hasMorseLinkChords hδ hs hκ]
  constructor
  · intro hc
    obtain ⟨t, ht, ho, hn⟩ := foot_of_toKnot c hc
    rw [LinkChord.degree, dif_neg fun g => h1 ⟨g, hc⟩, if_neg fun g => h3 ⟨hc, g⟩, ← ht,
      ellipse_footHessian, ← hn, norm_ellipse_sub]
    rcases mul_eq_zero.1 ((ellipse_foot_iff t).1 ho) with h | h <;> norm_num [h, cos_sq', sin_sq]
  · intro hc
    obtain ⟨t, ht, ho, hn⟩ := foot_of_fromKnot c hc
    rw [LinkChord.degree, dif_neg fun g => h2 ⟨g, hc⟩, if_pos hc, ← ht, ellipse_footHessian, ← hn,
      norm_ellipse_sub]
    rcases mul_eq_zero.1 ((ellipse_foot_iff t).1 ho) with h | h <;> norm_num [h, cos_sq', sin_sq]

/-- A degenerate chord has no degree for any path: the one from a centre of curvature of the ellipse
to its vertex. -/
theorem not_hasGrading_centre (δ : ConnectingPath ellipse !₂[3 / 2, 0, 0])
    (c : LinkChord ellipse !₂[3 / 2, 0, 0]) (hc : c.IsToKnot) (h : c.finish.1 = !₂[2, 0, 0])
    (k : ℤ) : ¬ c.HasGrading δ k := fun hk => by
  have hp (s : ℝ) : ellipse 0 s ≠ !₂[3 / 2, 0, 0] := fun h => by
    have h0 := congrArg (fun v : Space => v 0) h
    have h1 := congrArg (fun v : Space => v 1) h
    simp [ellipse_apply] at h0 h1
    nlinarith [sin_sq_add_cos_sq s]
  obtain ⟨d, hd⟩ := δ.exists_hasShift hp
  refine ((LinkChord.hasGrading_toKnot_iff hp hd hc).1 hk).1 ?_
  rw [h, show (!₂[2, 0, 0] : Space) = ellipse 0 0 by simp [ellipse_apply], footHessian,
    (deriv_parameter ellipse 0).1, (deriv_parameter ellipse 0).2, deriv_deriv_ellipse,
    deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, inner_vec, inner_vec]
  norm_num

end KnotContact.LinkGradingSanity

end
