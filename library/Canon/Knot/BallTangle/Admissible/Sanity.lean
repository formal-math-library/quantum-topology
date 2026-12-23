/-
Tests for admissible local moves on framed oriented tangles in a ball.
-/
import Canon.Knot.BallTangle.Admissible
import Canon.Knot.BallTangle.Framed.Sanity
import Canon.Knot.BallTangle.Trivial.Sanity
import Canon.Lemmas.Knot.Uncrossing

/-!
# Tests for admissible local moves

The framing vectors of an arc form an open half-plane at every point, bounded by the tangent
line; at an end it meets the tangent plane of the sphere in an open ray, the direction in which
the parallel leaves the end.  Compatibility is an equivalence relation that sees the framing only
at the ends, and only its direction there.  The crossing change and the smoothing of a crossing
are admissible local moves, and so is a full twist of the framing; a change of the framing at an
end, the reversal of the framing and the insertion of a closed component are not.
-/

namespace Knot.AdmissibleSanity

open Set Metric Knot.BallCurve Knot.BallTangleSanity Knot.BallTangleTrivialSanity
  Knot.FramedBallTangleSanity

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {PI PO : Set (EuclideanSpace ℝ (Fin 3))}

/-! ### The vectors that point towards the parallel -/

/-- The vector of the framing points towards the parallel. -/
theorem mem_arcFramings (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (T.arc i t, T.arcFrame i t) ∈ T.arcFramings :=
  ⟨i, t, ht, 1, 0, one_pos, by simp⟩

/-- The vectors that point towards the parallel at a point of an arc form a half-plane that is
open: the velocity of the arc, on the line that bounds it, is not among them. -/
theorem deriv_notMem_arcFramings (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (T.arc i t, deriv (T.arc i) t) ∉ T.arcFramings := by
  rintro ⟨i', t', ht', a, b, ha, e⟩
  obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' (congrArg Prod.fst e)
  have e2 : deriv (T.arc i) t = a • T.arcFrame i t + b • deriv (T.arc i) t := congrArg Prod.snd e
  refine T.arcFrame_ne_smul i t ht ((1 - b) / a) ?_
  have h : a • T.arcFrame i t = (1 - b) • deriv (T.arc i) t := by
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq e2.symm
  rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

/-- The opposite of the vector of the framing does not point towards the parallel: a framing and
its opposite are different. -/
theorem neg_arcFrame_notMem_arcFramings (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (T.arc i t, -T.arcFrame i t) ∉ T.arcFramings := by
  rintro ⟨i', t', ht', a, b, ha, e⟩
  obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' (congrArg Prod.fst e)
  have e2 : -T.arcFrame i t = a • T.arcFrame i t + b • deriv (T.arc i) t := congrArg Prod.snd e
  refine T.arcFrame_ne_smul i t ht (-b / (1 + a)) ?_
  have h1 : (0 : ℝ) < 1 + a := by linarith
  have h : (1 + a) • T.arcFrame i t = (-b) • deriv (T.arc i) t := by
    rw [add_smul, one_smul, neg_smul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_assoc, ← e2, add_neg_cancel])
  rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]

/-- The points at which a tangle has framing vectors are points of the ball. -/
theorem mem_closedBall_of_mem_arcFramings (T : FramedBallTangle c r PI PO)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ T.arcFramings) :
    q.1 ∈ closedBall c r := by
  obtain ⟨i, t, ht, a, b, -, rfl⟩ := hq
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact sphere_subset_closedBall (T.arc_zero_mem_sphere i)
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact sphere_subset_closedBall (T.arc_one_mem_sphere i)
  · exact ball_subset_closedBall (T.arc_mem_ball i t ⟨h0, h1⟩)

/-- On the sphere a tangle has framing vectors only at the ends of its arcs. -/
theorem mem_arcFramings_sphere_iff (T : FramedBallTangle c r PI PO)
    {p w : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ sphere c r) :
    (p, w) ∈ T.arcFramings ↔ ∃ i, ∃ a b : ℝ, 0 < a ∧
      ((p = T.arc i 0 ∧ w = a • T.arcFrame i 0 + b • deriv (T.arc i) 0) ∨
        (p = T.arc i 1 ∧ w = a • T.arcFrame i 1 + b • deriv (T.arc i) 1)) := by
  constructor
  · rintro ⟨i, t, ht, a, b, ha, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨i, a, b, ha, ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inl ⟨rfl, rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact Or.inr ⟨rfl, rfl⟩
    · have hb := T.arc_mem_ball i t ⟨h0, h1⟩
      rw [mem_ball] at hb
      rw [mem_sphere] at hp
      exact absurd hp hb.ne
  · rintro ⟨i, a, b, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, 0, left_mem_Icc.2 zero_le_one, a, b, ha, rfl⟩
    · exact ⟨i, 1, right_mem_Icc.2 zero_le_one, a, b, ha, rfl⟩

/-- When the framing of every arc is the same vector `F` at all ends and `F` is tangent to the
sphere there, the vectors tangent to the sphere that point towards the parallel are, at every
end, the positive multiples of `F`: the parallels leave the ends in the direction of `F`. -/
theorem mem_arcFramings_iff_of_arcFrame_eq (T : FramedBallTangle c r PI PO)
    {F : EuclideanSpace ℝ (Fin 3)} (h0 : ∀ i, T.arcFrame i 0 = F) (h1 : ∀ i, T.arcFrame i 1 = F)
    (hF : ∀ p ∈ PI ∪ PO, inner ℝ F (p - c) = 0) {p w : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ sphere c r) (hw : inner ℝ w (p - c) = 0) :
    (p, w) ∈ T.arcFramings ↔ p ∈ PI ∪ PO ∧ ∃ a : ℝ, 0 < a ∧ w = a • F := by
  rw [mem_arcFramings_sphere_iff T hp]
  constructor
  · rintro ⟨i, a, b, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hm : T.arc i 0 ∈ PI ∪ PO := Or.inl (arc_zero_mem T i)
      refine ⟨hm, a, ha, ?_⟩
      rw [h0, inner_add_left, inner_smul_left, inner_smul_left, hF _ hm, mul_zero, zero_add]
        at hw
      have hb : b = 0 := by
        rcases mul_eq_zero.1 hw with hb | hb
        · simpa using hb
        · exact absurd hb (T.arc_zero_transverse i)
      rw [h0, hb, zero_smul, add_zero]
    · have hm : T.arc i 1 ∈ PI ∪ PO := Or.inr (arc_one_mem T i)
      refine ⟨hm, a, ha, ?_⟩
      rw [h1, inner_add_left, inner_smul_left, inner_smul_left, hF _ hm, mul_zero, zero_add]
        at hw
      have hb : b = 0 := by
        rcases mul_eq_zero.1 hw with hb | hb
        · simpa using hb
        · exact absurd hb (T.arc_one_transverse i)
      rw [h1, hb, zero_smul, add_zero]
  · rintro ⟨hm | hm, a, ha, rfl⟩
    · rw [← T.range_arc_zero] at hm
      obtain ⟨i, rfl⟩ := hm
      exact ⟨i, a, 0, ha, Or.inl ⟨rfl, by rw [h0, zero_smul, add_zero]⟩⟩
    · rw [← T.range_arc_one] at hm
      obtain ⟨i, rfl⟩ := hm
      exact ⟨i, a, 0, ha, Or.inr ⟨rfl, by rw [h1, zero_smul, add_zero]⟩⟩

/-! ### Compatible tangles -/

/-- Every framed tangle is compatible with itself. -/
theorem isCompatible_refl (t : FramedBallTangle c r PI PO) : t.IsCompatible t :=
  fun _ _ _ _ => Iff.rfl

/-- Compatibility is symmetric. -/
theorem isCompatible_symm {t t' : FramedBallTangle c r PI PO} (h : t.IsCompatible t') :
    t'.IsCompatible t :=
  fun p hp w hw => (h p hp w hw).symm

/-- Compatibility is transitive. -/
theorem isCompatible_trans {t t' t'' : FramedBallTangle c r PI PO} (h : t.IsCompatible t')
    (h' : t'.IsCompatible t'') : t.IsCompatible t'' :=
  fun p hp w hw => (h p hp w hw).trans (h' p hp w hw)

/-- Two framed tangles whose framings are, at all ends, one vector tangent to the sphere are
compatible, whatever they are inside the ball. -/
theorem isCompatible_of_arcFrame_eq (t t' : FramedBallTangle c r PI PO)
    {F : EuclideanSpace ℝ (Fin 3)} (h0 : ∀ i, t.arcFrame i 0 = F) (h1 : ∀ i, t.arcFrame i 1 = F)
    (h0' : ∀ i, t'.arcFrame i 0 = F) (h1' : ∀ i, t'.arcFrame i 1 = F)
    (hF : ∀ p ∈ PI ∪ PO, inner ℝ F (p - c) = 0) : t.IsCompatible t' := fun p hp w hw => by
  rw [mem_arcFramings_iff_of_arcFrame_eq t h0 h1 hF hp hw,
    mem_arcFramings_iff_of_arcFrame_eq t' h0' h1' hF hp hw]

/-- The framings of compatible tangles agree at every input up to the velocities and a positive
factor: an arc of `t` and the arc of `t'` that starts at the same input have framing vectors
there that are positive multiples of each other after vectors along the arcs are added to make
them tangent to the sphere. -/
theorem exists_arcFrame_zero_of_isCompatible {t t' : FramedBallTangle c r PI PO}
    (h : t.IsCompatible t') (i : Fin t.arcs) :
    ∃ i' : Fin t'.arcs, t'.arc i' 0 = t.arc i 0 ∧ ∃ a b b' : ℝ, 0 < a ∧
      inner ℝ (t.arcFrame i 0 + b • deriv (t.arc i) 0) (t.arc i 0 - c) = 0 ∧
      t'.arcFrame i' 0 + b' • deriv (t'.arc i') 0 =
        a • (t.arcFrame i 0 + b • deriv (t.arc i) 0) := by
  have hn := t.arc_zero_transverse i
  set n := t.arc i 0 - c with hn_def
  set b := -(inner ℝ (t.arcFrame i 0) n / inner ℝ (deriv (t.arc i) 0) n) with hb
  have hw : inner ℝ (t.arcFrame i 0 + b • deriv (t.arc i) 0) n = 0 := by
    rw [inner_add_left, inner_smul_left, hb]
    simp only [conj_trivial]
    field_simp
    ring
  have hp := t.arc_zero_mem_sphere i
  have hm : (t.arc i 0, t.arcFrame i 0 + b • deriv (t.arc i) 0) ∈ t.arcFramings :=
    ⟨i, 0, left_mem_Icc.2 zero_le_one, 1, b, one_pos, by rw [one_smul]⟩
  obtain ⟨i', a', b'', ha', ⟨e1, e2⟩ | ⟨e1, -⟩⟩ :=
    (mem_arcFramings_sphere_iff t' hp).1 ((h _ hp _ hw).1 hm)
  · refine ⟨i', e1.symm, a'⁻¹, b, a'⁻¹ * b'', inv_pos.2 ha', hw, ?_⟩
    rw [e2, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]
  · exact absurd (mem_inter (arc_zero_mem t i) (e1 ▸ arc_one_mem t' i'))
      (disjoint_iff_inter_eq_empty.1 (disjoint_inputs_outputs t) ▸ notMem_empty _)

/-- The framings of compatible tangles agree in the same way at every output. -/
theorem exists_arcFrame_one_of_isCompatible {t t' : FramedBallTangle c r PI PO}
    (h : t.IsCompatible t') (i : Fin t.arcs) :
    ∃ i' : Fin t'.arcs, t'.arc i' 1 = t.arc i 1 ∧ ∃ a b b' : ℝ, 0 < a ∧
      inner ℝ (t.arcFrame i 1 + b • deriv (t.arc i) 1) (t.arc i 1 - c) = 0 ∧
      t'.arcFrame i' 1 + b' • deriv (t'.arc i') 1 =
        a • (t.arcFrame i 1 + b • deriv (t.arc i) 1) := by
  have hn := t.arc_one_transverse i
  set n := t.arc i 1 - c with hn_def
  set b := -(inner ℝ (t.arcFrame i 1) n / inner ℝ (deriv (t.arc i) 1) n) with hb
  have hw : inner ℝ (t.arcFrame i 1 + b • deriv (t.arc i) 1) n = 0 := by
    rw [inner_add_left, inner_smul_left, hb]
    simp only [conj_trivial]
    field_simp
    ring
  have hp := t.arc_one_mem_sphere i
  have hm : (t.arc i 1, t.arcFrame i 1 + b • deriv (t.arc i) 1) ∈ t.arcFramings :=
    ⟨i, 1, right_mem_Icc.2 zero_le_one, 1, b, one_pos, by rw [one_smul]⟩
  obtain ⟨i', a', b'', ha', ⟨e1, -⟩ | ⟨e1, e2⟩⟩ :=
    (mem_arcFramings_sphere_iff t' hp).1 ((h _ hp _ hw).1 hm)
  · exact absurd (mem_inter (e1 ▸ arc_zero_mem t' i') (arc_one_mem t i))
      (disjoint_iff_inter_eq_empty.1 (disjoint_inputs_outputs t) ▸ notMem_empty _)
  · refine ⟨i', e1.symm, a'⁻¹, b, a'⁻¹ * b'', inv_pos.2 ha', hw, ?_⟩
    rw [e2, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]

/-! ### Admissible pairs -/

/-- The pair of a tangle with itself is admissible exactly when the tangle is admissible, that
is, trivial. -/
theorem isAdmissiblePair_self_iff (t : FramedBallTangle c r PI PO) :
    t.IsAdmissiblePair t ↔ t.toBallTangle.IsTrivial :=
  ⟨fun h => h.2.1, fun h => ⟨isCompatible_refl t, h, h⟩⟩

/-- The inverse of an admissible local move is admissible. -/
theorem isAdmissiblePair_symm {t t' : FramedBallTangle c r PI PO} (h : t.IsAdmissiblePair t') :
    t'.IsAdmissiblePair t :=
  ⟨isCompatible_symm h.1, h.2.2, h.2.1⟩

/-- Admissible pairs with a common member give an admissible pair. -/
theorem isAdmissiblePair_trans {t t' t'' : FramedBallTangle c r PI PO}
    (h : t.IsAdmissiblePair t') (h' : t'.IsAdmissiblePair t'') : t.IsAdmissiblePair t'' :=
  ⟨isCompatible_trans h.1 h'.1, h.2.1, h'.2.2⟩

/-- The tangles of an admissible pair have no closed components. -/
theorem circles_eq_zero_of_isAdmissiblePair {t t' : FramedBallTangle c r PI PO}
    (h : t.IsAdmissiblePair t') : t.circles = 0 ∧ t'.circles = 0 :=
  ⟨h.2.1.1, h.2.2.1⟩

/-- In an admissible pair the framings agree at every input up to the velocities and a positive
factor: an arc of `t` and the arc of `t'` that starts at the same input have framing vectors
there that are positive multiples of each other after vectors along the arcs are added to make
them tangent to the sphere. -/
theorem exists_arcFrame_zero_of_isAdmissiblePair {t t' : FramedBallTangle c r PI PO}
    (h : t.IsAdmissiblePair t') (i : Fin t.arcs) :
    ∃ i' : Fin t'.arcs, t'.arc i' 0 = t.arc i 0 ∧ ∃ a b b' : ℝ, 0 < a ∧
      inner ℝ (t.arcFrame i 0 + b • deriv (t.arc i) 0) (t.arc i 0 - c) = 0 ∧
      t'.arcFrame i' 0 + b' • deriv (t'.arc i') 0 =
        a • (t.arcFrame i 0 + b • deriv (t.arc i) 0) :=
  exists_arcFrame_zero_of_isCompatible h.1 i

/-- In an admissible pair the framings agree in the same way at every output. -/
theorem exists_arcFrame_one_of_isAdmissiblePair {t t' : FramedBallTangle c r PI PO}
    (h : t.IsAdmissiblePair t') (i : Fin t.arcs) :
    ∃ i' : Fin t'.arcs, t'.arc i' 1 = t.arc i 1 ∧ ∃ a b b' : ℝ, 0 < a ∧
      inner ℝ (t.arcFrame i 1 + b • deriv (t.arc i) 1) (t.arc i 1 - c) = 0 ∧
      t'.arcFrame i' 1 + b' • deriv (t'.arc i') 1 =
        a • (t.arcFrame i 1 + b • deriv (t.arc i) 1) :=
  exists_arcFrame_one_of_isCompatible h.1 i

/-- In an admissible pair the parallels leave every input on the same side: the framing vector of
an arc of `t` at its starting point, made tangent to the sphere by a multiple of the velocity,
points from `t'` towards its parallel, and not away from it. -/
theorem mem_arcFramings_of_isAdmissiblePair {t t' : FramedBallTangle c r PI PO}
    (h : t.IsAdmissiblePair t') (i : Fin t.arcs) {b : ℝ}
    (hb : inner ℝ (t.arcFrame i 0 + b • deriv (t.arc i) 0) (t.arc i 0 - c) = 0) :
    (t.arc i 0, t.arcFrame i 0 + b • deriv (t.arc i) 0) ∈ t'.arcFramings := by
  have h1 : (t.arc i 0, t.arcFrame i 0 + b • deriv (t.arc i) 0) ∈ t.arcFramings :=
    ⟨i, 0, left_mem_Icc.2 zero_le_one, 1, b, one_pos, by rw [one_smul]⟩
  exact (h.1 _ (t.arc_zero_mem_sphere i) _ hb).1 h1

/-! ### The crossing change and the smoothing of a crossing -/

/-- A crossing is an admissible tangle: the whirl that turns, over every point of the first
coordinate axis, the line through the two bridges into the horizontal plane flattens it. -/
theorem isTrivial_crossTangle (h : ℝ) (hh : h ^ 2 = 1) : (crossTangle h hh).IsTrivial := by
  have hh' : (-h) ^ 2 = 1 := by rw [neg_sq, hh]
  have hm : ∀ k : ℝ, k ^ 2 = 1 → MapsTo (uncross k)
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 5) (closedBall 0 5) := fun k hk x hx => by
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rwa [norm_uncross hk]
  refine ⟨rfl, uncross h, ⟨(contDiff_uncross h).contDiffOn, hm h hh, uncross (-h),
    (contDiff_uncross (-h)).contDiffOn, hm (-h) hh', fun x _ => uncross_neg_uncross hh x,
    fun x _ => ?_⟩, ?_⟩
  · have := uncross_neg_uncross hh' x
    rwa [neg_neg] at this
  · rintro p (hp | hp)
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
      fin_cases i
      · exact uncross_bridge h t
      · exact uncross_bridge_neg h t
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0

/-- The third coordinate vector is tangent to the sphere at the four marked points of the
crossing. -/
theorem inner_vec_marked {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ({vec (-4) 3 0, vec (-4) (-3) 0} : Set (EuclideanSpace ℝ (Fin 3))) ∪
      {vec 4 3 0, vec 4 (-3) 0}) : inner ℝ (vec 0 0 1) (p - 0) = 0 := by
  rcases hp with (rfl | rfl) | (rfl | rfl) <;> rw [sub_zero, inner_vec] <;> norm_num

/-- The crossing change is an admissible local move: a crossing and its mirror image form an
admissible pair. -/
theorem isAdmissiblePair_crossing :
    (crossing 1 (one_pow 2)).IsAdmissiblePair (crossing (-1) (by norm_num)) :=
  ⟨isCompatible_of_arcFrame_eq (F := vec 0 0 1) _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ hp => inner_vec_marked hp, isTrivial_crossTangle 1 (one_pow 2),
    isTrivial_crossTangle (-1) (by norm_num)⟩

/-- The smoothing of a crossing is an admissible local move: a crossing and the two parallel
chords with the same marked points form an admissible pair. -/
theorem isAdmissiblePair_crossing_smoothing (h : ℝ) (hh : h ^ 2 = 1) :
    (crossing h hh).IsAdmissiblePair smoothing :=
  ⟨isCompatible_of_arcFrame_eq (F := vec 0 0 1) _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ hp => inner_vec_marked hp, isTrivial_crossTangle h hh,
    isTrivial_parallelTangle⟩

/-- The tangles of an admissible pair need not be tangent to each other at their ends: some
admissible pair has arcs that start at the same input with velocities that are not parallel. -/
theorem exists_isAdmissiblePair_deriv_ne :
    ∃ (t t' : FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 5
        {vec (-4) 3 0, vec (-4) (-3) 0} {vec 4 3 0, vec 4 (-3) 0})
      (i : Fin t.arcs) (i' : Fin t'.arcs), t.IsAdmissiblePair t' ∧ t.arc i 0 = t'.arc i' 0 ∧
        ∀ a : ℝ, deriv (t'.arc i') 0 ≠ a • deriv (t.arc i) 0 := by
  refine ⟨crossing 1 (one_pow 2), crossing (-1) (by norm_num), (0 : Fin 2), (0 : Fin 2),
    isAdmissiblePair_crossing, ?_, fun a => ?_⟩
  · show bridge 1 (-3) 0 = bridge (-1) (-3) 0
    rw [bridge_zero, bridge_zero]
  · show deriv (bridge (-1) (-3)) 0 ≠ a • deriv (bridge 1 (-3)) 0
    rw [deriv_bridge, deriv_bridge, smul_vec, Ne, vec_eq_iff]
    rintro ⟨h1, -, h3⟩
    have ha : a = 1 := by linarith
    rw [ha] at h3
    norm_num at h3

/-! ### The framing at the ends -/

/-- A vector perpendicular to a diameter is tangent to the sphere at its two ends. -/
theorem inner_chord_end {v w p : EuclideanSpace ℝ (Fin 3)} (hwv : inner ℝ w v = 0)
    (hp : p ∈ ({chord c r v 0} : Set (EuclideanSpace ℝ (Fin 3))) ∪ {chord c r v 1}) :
    inner ℝ w (p - c) = 0 := by
  rcases hp with rfl | rfl <;> simp [chord, inner_smul_right, hwv]

/-- Two framings of a diameter by constant vectors perpendicular to it are compatible exactly
when the vectors point in the same direction. -/
theorem isCompatible_framedChord_iff (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v w w' : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hw : ∀ a : ℝ, w ≠ a • v)
    (hw' : ∀ a : ℝ, w' ≠ a • v) (hwv : inner ℝ w v = 0) (hwv' : inner ℝ w' v = 0) :
    (framedChord c hr hv hw).IsCompatible (framedChord c hr hv hw') ↔
      ∃ a : ℝ, 0 < a ∧ w' = a • w := by
  have key : ∀ {u : EuclideanSpace ℝ (Fin 3)} (hu : ∀ a : ℝ, u ≠ a • v) (_ : inner ℝ u v = 0)
      {p w₀ : EuclideanSpace ℝ (Fin 3)} (_ : p ∈ sphere c r) (_ : inner ℝ w₀ (p - c) = 0),
      (p, w₀) ∈ (framedChord c hr hv hu).arcFramings ↔
        p ∈ ({chord c r v 0} : Set (EuclideanSpace ℝ (Fin 3))) ∪ {chord c r v 1} ∧
          ∃ a : ℝ, 0 < a ∧ w₀ = a • u :=
    @fun u hu huv p w₀ hp hw₀ => mem_arcFramings_iff_of_arcFrame_eq (F := u) _ (fun _ => rfl)
      (fun _ => rfl) (fun _ hq => inner_chord_end huv hq) hp hw₀
  constructor
  · intro h
    have hp : chord c r v 0 ∈ sphere c r := chord_zero_mem_sphere hr hv
    have hw0 : inner ℝ w (chord c r v 0 - c) = 0 := inner_chord_end hwv (Or.inl rfl)
    obtain ⟨-, a, ha, e⟩ := (key hw' hwv' hp hw0).1 ((h _ hp _ hw0).1
      ((key hw hwv hp hw0).2 ⟨Or.inl rfl, 1, one_pos, (one_smul _ _).symm⟩))
    exact ⟨a⁻¹, inv_pos.2 ha, by rw [e, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]⟩
  · rintro ⟨a, ha, rfl⟩ p hp w₀ hw₀
    rw [key hw hwv hp hw₀, key hw' hwv' hp hw₀]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b / a, div_pos hb ha, by rw [smul_smul, div_mul_cancel₀ _ ha.ne']⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b * a, mul_pos hb ha, by rw [smul_smul]⟩

/-- Two framings of a horizontal diameter by constant vectors perpendicular to it form an
admissible pair exactly when the vectors point in the same direction: a local move cannot change
the direction of the framing at an end. -/
theorem isAdmissiblePair_framedChord_iff (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v w w' : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hv2 : v 2 = 0) (hw : ∀ a : ℝ, w ≠ a • v)
    (hw' : ∀ a : ℝ, w' ≠ a • v) (hwv : inner ℝ w v = 0) (hwv' : inner ℝ w' v = 0) :
    (framedChord c hr hv hw).IsAdmissiblePair (framedChord c hr hv hw') ↔
      ∃ a : ℝ, 0 < a ∧ w' = a • w :=
  ⟨fun h => (isCompatible_framedChord_iff c hr hv hw hw' hwv hwv').1 h.1, fun h =>
    ⟨(isCompatible_framedChord_iff c hr hv hw hw' hwv hwv').2 h,
      isTrivial_chordTangle c hr hv hv2, isTrivial_chordTangle c hr hv hv2⟩⟩

/-- A vector of the plane of the last two coordinates that is not zero is not a multiple of the
first coordinate vector. -/
theorem vec_ne_smul_axis {y z : ℝ} (h : y ≠ 0 ∨ z ≠ 0) (a : ℝ) : vec 0 y z ≠ a • vec 1 0 0 := by
  rw [smul_vec, Ne, vec_eq_iff]
  rintro ⟨-, h2, h3⟩
  rcases h with h | h
  · exact h (by linarith)
  · exact h (by linarith)

/-- A quarter turn of the framing at the ends is not an admissible local move, although the
diameter with either framing is an admissible tangle. -/
theorem not_isAdmissiblePair_framedChord_turn :
    ¬ (framedChord 0 one_pos norm_vec_one_zero_zero
        (vec_ne_smul_axis (y := 1) (z := 0) (Or.inl one_ne_zero))).IsAdmissiblePair
      (framedChord 0 one_pos norm_vec_one_zero_zero
        (vec_ne_smul_axis (y := 0) (z := 1) (Or.inr one_ne_zero))) := by
  rw [isAdmissiblePair_framedChord_iff 0 one_pos norm_vec_one_zero_zero (vec_apply_two 1 0 0) _ _
    (by rw [inner_vec]; norm_num) (by rw [inner_vec]; norm_num)]
  rintro ⟨a, -, e⟩
  rw [smul_vec, vec_eq_iff] at e
  norm_num at e

/-- The reversal of the framing is not an admissible local move. -/
theorem not_isAdmissiblePair_framedChord_neg :
    ¬ (framedChord 0 one_pos norm_vec_one_zero_zero
        (vec_ne_smul_axis (y := 0) (z := 1) (Or.inr one_ne_zero))).IsAdmissiblePair
      (framedChord 0 one_pos norm_vec_one_zero_zero
        (vec_ne_smul_axis (y := 0) (z := -1) (Or.inr (by norm_num)))) := by
  rw [isAdmissiblePair_framedChord_iff 0 one_pos norm_vec_one_zero_zero (vec_apply_two 1 0 0) _ _
    (by rw [inner_vec]; norm_num) (by rw [inner_vec]; norm_num)]
  rintro ⟨a, ha, e⟩
  rw [smul_vec, vec_eq_iff] at e
  linarith [e.2.2]

/-- A full twist of the framing is an admissible local move: the diameter with a constant framing
and the diameter with the framing that makes a full turn, which is the same vector at the ends,
form an admissible pair. The framing inside the ball does not enter. -/
theorem isAdmissiblePair_framedChord_twistedChord :
    (framedChord 0 one_pos norm_vec_one_zero_zero
      (vec_ne_smul_axis (y := 1) (z := 0) (Or.inl one_ne_zero))).IsAdmissiblePair twistedChord := by
  have h0 : ring 1 0 = vec 0 1 0 := by simp [ring]
  have h1 : ring 1 1 = vec 0 1 0 := by
    have := ring_periodic 1 0
    rw [zero_add] at this
    rw [this, h0]
  exact ⟨isCompatible_of_arcFrame_eq (F := vec 0 1 0) _ _ (fun _ => rfl) (fun _ => rfl)
      (fun _ => h0) (fun _ => h1) fun _ hp => inner_chord_end (by rw [inner_vec]; norm_num) hp,
    isTrivial_chordTangle 0 one_pos norm_vec_one_zero_zero (vec_apply_two 1 0 0),
    isTrivial_chordTangle 0 one_pos norm_vec_one_zero_zero (vec_apply_two 1 0 0)⟩

/-- The insertion of a closed component is not an admissible local move: a framed diameter and
the same diameter with a circle around it are compatible, but the second is not an admissible
tangle. -/
theorem not_isAdmissiblePair_framedAxisRing :
    (framedChord 0 one_pos norm_vec_one_zero_zero
        (vec_ne_smul_axis (y := 0) (z := 1) (Or.inr one_ne_zero))).IsCompatible framedAxisRing ∧
      ¬ (framedChord 0 one_pos norm_vec_one_zero_zero
        (vec_ne_smul_axis (y := 0) (z := 1) (Or.inr one_ne_zero))).IsAdmissiblePair
          framedAxisRing :=
  ⟨isCompatible_of_arcFrame_eq (F := vec 0 0 1) _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ hp => inner_chord_end (by rw [inner_vec]; norm_num) hp,
    fun h => absurd h.2.2.1 one_ne_zero⟩

/-! ### No components -/

/-- The empty tangle, with no framing to choose. -/
noncomputable def voidTangle (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    FramedBallTangle c r ∅ ∅ where
  toBallTangle := emptyTangle c r
  range_arc_zero := eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  range_arc_one := eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  arcFrame := fun i => i.elim0
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun i => i.elim0
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun i => i.elim0
  circleFrame_ne_smul := fun j => j.elim0

/-- The pair of empty tangles is admissible: the case of no components. -/
theorem isAdmissiblePair_voidTangle (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (voidTangle c r).IsAdmissiblePair (voidTangle c r) :=
  (isAdmissiblePair_self_iff _).2 (isTrivial_emptyTangle c r)

/-- In a ball of radius at most zero, which has no interior, the only pair of framed tangles is
the pair of empty tangles, and it is admissible. -/
theorem isAdmissiblePair_of_nonpos (hr : r ≤ 0) (t t' : FramedBallTangle c r PI PO) :
    t.arcs = 0 ∧ t.circles = 0 ∧ t'.arcs = 0 ∧ t'.circles = 0 ∧ t.IsAdmissiblePair t' := by
  have key : ∀ s : FramedBallTangle c r PI PO,
      s.arcs = 0 ∧ s.circles = 0 ∧ s.arcFramings = ∅ ∧ s.toBallTangle.IsTrivial := by
    intro s
    obtain ⟨ha, hc, -, -⟩ := eq_empty_of_nonpos hr s
    refine ⟨ha, hc, eq_empty_of_forall_notMem fun q ⟨i, _⟩ => (Fin.cast ha i).elim0, hc,
      fun x => x, isBallDiffeomorphism_id c r, fun p hp => ?_⟩
    rcases hp with hp | hp
    · obtain ⟨i, -⟩ := mem_iUnion.1 hp
      exact (Fin.cast ha i).elim0
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact (Fin.cast hc j).elim0
  obtain ⟨ha, hc, hf, hT⟩ := key t
  obtain ⟨ha', hc', hf', hT'⟩ := key t'
  exact ⟨ha, hc, ha', hc', fun p _ w _ => by rw [hf, hf'], hT, hT'⟩

end Knot.AdmissibleSanity
