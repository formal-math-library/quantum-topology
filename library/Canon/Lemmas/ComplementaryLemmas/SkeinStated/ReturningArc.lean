import Canon.Lemmas.Skein.Stated.SquareEdgeChart
import Canon.Skein.Diagram.Blackboard
import Canon.Skein.Stated.Diagram
import Canon.Skein.Stated.Splitting

/-!
# An arc that returns to its own edge

In the thickened square with the middle half of its bottom side as its only edge, an arc leaves the
edge, turns back and ends on the edge again, inside one edge chart. Run from left to right it
starts at its lower end, and run from right to left at its higher end. The skein relation for such
an arc computes its class for all states of its two ends.

## Main results

* `ComplementaryLemmas.ReturningArc.isArc_tangle`: the arc runs from the edge to itself.
* `ComplementaryLemmas.ReturningArc.edgeLT_ends`, `height_tangle_end`: the order and the heights of its
  ends.
* `ComplementaryLemmas.ReturningArc.of_tangle`: its class is an entry of `Kauffman.cMatrix`.
-/

noncomputable section

open Set unitInterval SquareEdgeChart SkeinCube ThickenedOrientation
open scoped Manifold Matrix

namespace ComplementaryLemmas.ReturningArc

attribute [local instance] fact_finrank fact_finrank_thick

/-- The progress of the arc from left to right, from `-1` to `1` in the middle third of the
time. -/
def across (t : ℝ) : ℝ := max (-1) (min 1 (6 * t - 3))

/-- The distance of the arc from the edge: up in the first third of the time, down in the last. -/
def rise (t : ℝ) : ℝ := min 1 (min (3 * t) (3 * (1 - t)))

/-- The three parts of the arc. -/
theorem across_rise (t : ℝ) :
    (t ≤ 1 / 3 ∧ across t = -1 ∧ rise t = 3 * t) ∨
      (1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧ across t = 6 * t - 3 ∧ rise t = 1) ∨
      (2 / 3 ≤ t ∧ across t = 1 ∧ rise t = 3 * (1 - t)) := by
  unfold across rise
  rcases le_total t (1 / 3) with h | h
  · refine Or.inl ⟨h, ?_, ?_⟩
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_left (a := 3 * t) (by linarith), min_eq_right (by linarith)]
  · rcases le_total t (2 / 3) with h' | h'
    · refine Or.inr (Or.inl ⟨h, h', ?_, ?_⟩)
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      · exact min_eq_left (le_min (by linarith) (by linarith))
    · refine Or.inr (Or.inr ⟨h', ?_, ?_⟩)
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_right (a := 3 * t) (by linarith), min_eq_right (by linarith)]

/-- The time is determined by the two functions. -/
theorem time_eq (t : ℝ) : t = (across t + 3) / 6 + across t * (1 - rise t) / 3 := by
  rcases across_rise t with ⟨-, hx, hm⟩ | ⟨-, -, hx, hm⟩ | ⟨-, hx, hm⟩ <;> rw [hx, hm] <;> ring

/-- The bounds of the two functions, one of which is always reached. -/
theorem across_rise_le (t : ℝ) :
    |across t| ≤ 1 ∧ rise t ≤ 1 ∧ (|across t| = 1 ∨ rise t = 1) := by
  rcases across_rise t with ⟨h, hx, hm⟩ | ⟨h, h', hx, hm⟩ | ⟨h, hx, hm⟩ <;> rw [hx, hm]
  · exact ⟨by norm_num, by linarith, Or.inl (by norm_num)⟩
  · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, le_rfl, Or.inr rfl⟩
  · exact ⟨by norm_num, by linarith, Or.inl (by norm_num)⟩

/-- The arc is above the edge between its ends, and touches it at its ends. -/
theorem rise_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ rise t :=
  le_min zero_le_one (le_min (by linarith) (by linarith))

/-- The thickened arc in the coordinates of the edge chart: the height `s`, the time `t` and the
distance `u` from the inner side. -/
def coord (s t u : ℝ) : ℝ × ℝ × ℝ :=
  ((1 / 4 + u / 2) * across t, -1 + (3 / 4 + u / 2) * rise t,
    (1 / 4 + u / 2) * across t / 2 + (s - 1 / 2) / 2)

/-- The bounds of the thickened arc. -/
theorem coord_bounds (p : I × I × I) :
    |(coord p.1 p.2.1 p.2.2).1| ≤ 3 / 4 ∧ -1 ≤ (coord p.1 p.2.1 p.2.2).2.1 ∧
      (coord p.1 p.2.1 p.2.2).2.1 ≤ 1 / 4 ∧ |(coord p.1 p.2.1 p.2.2).2.2| ≤ 5 / 8 := by
  obtain ⟨⟨s, hs0, hs1⟩, ⟨t, ht0, ht1⟩, ⟨u, hu0, hu1⟩⟩ := p
  obtain ⟨hX, hm1, -⟩ := across_rise_le t
  have hm0 := rise_nonneg ht0 ht1
  obtain ⟨hX0, hX1⟩ := abs_le.1 hX
  simp only [coord]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

/-- The thickened arc in the cube of the edge chart. -/
def cubeArc : C(I × I × I, SkeinCube) where
  toFun p := ⟨coord p.1 p.2.1 p.2.2, by
    obtain ⟨h1, h2, h3, h4⟩ := coord_bounds p
    obtain ⟨h1, h1'⟩ := abs_le.1 h1
    obtain ⟨h4, h4'⟩ := abs_le.1 h4
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold coord across rise
    fun_prop

/-- The thickened arc is injective. -/
theorem cubeArc_injective : Function.Injective cubeArc := by
  rintro ⟨s, t, u⟩ ⟨s', t', u'⟩ h
  have h := congrArg Subtype.val h
  simp only [cubeArc, ContinuousMap.coe_mk, coord, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  have hs : (s : ℝ) = s' := by rw [hx] at hz; linarith
  have hu0 := u.2.1
  have hu0' := u'.2.1
  have hu : (u : ℝ) = u' := by
    obtain ⟨hX, hm, h⟩ := across_rise_le t
    obtain ⟨hX', hm', h'⟩ := across_rise_le t'
    have hxa := congrArg abs hx
    rw [abs_mul, abs_mul, abs_of_pos (a := 1 / 4 + (u : ℝ) / 2) (by linarith),
      abs_of_pos (a := 1 / 4 + (u' : ℝ) / 2) (by linarith)] at hxa
    rcases h with h | h <;> rcases h' with h' | h'
    · rw [h, h'] at hxa
      linarith
    · rw [h] at hxa
      rw [h'] at hy
      nlinarith
    · rw [h'] at hxa
      rw [h] at hy
      nlinarith
    · rw [h, h'] at hy
      linarith
  rw [hu] at hx hy
  have hX := mul_left_cancel₀ (by linarith) hx
  have hm := mul_left_cancel₀ (by linarith) (add_left_cancel hy)
  have ht : (t : ℝ) = t' := by rw [time_eq t, time_eq t', hX, hm]
  rw [Subtype.ext hs, Subtype.ext ht, Subtype.ext hu]

/-- The band of the arc in coordinates. -/
theorem cubeArc_band (s t : I) : (cubeArc (FramedLink.band s, t, middle)).1 =
    (across t / 2, rise t - 1, across t / 4 + (2 * (s : ℝ) - 1) / 8) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [cubeArc, ContinuousMap.coe_mk, coord, FramedLink.band] <;> ring

/-- Every point of the path of the skein relation is passed at some time. -/
theorem exists_time {x y : ℝ} (h : (x, y) ∈ capPath) (hy : -1 ≤ y) :
    ∃ t : I, across t = 2 * x ∧ rise t = y + 1 := by
  have key (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
      (ht : (t = (y + 1) / 3 ∧ x = -(1 / 2) ∧ y ≤ 0) ∨ (t = 1 - (y + 1) / 3 ∧ x = 1 / 2 ∧ y ≤ 0) ∨
        (t = (2 * x + 3) / 6 ∧ y = 0 ∧ -(1 / 2) ≤ x ∧ x ≤ 1 / 2)) :
      ∃ t : I, across t = 2 * x ∧ rise t = y + 1 := by
    refine ⟨⟨t, h0, h1⟩, ?_⟩
    rcases across_rise t with ⟨h, hx, hm⟩ | ⟨h, h', hx, hm⟩ | ⟨h, hx, hm⟩ <;>
      rcases ht with ⟨e, e', e''⟩ | ⟨e, e', e''⟩ | ⟨e, e', e'', k⟩ <;>
      simp only [hx, hm] <;> constructor <;> linarith
  rcases h with ⟨hx, hy'⟩ | ⟨hy', hx⟩
  · simp only at hx hy'
    rcases eq_or_eq_neg_of_abs_eq hx with hx | hx
    · exact key (1 - (y + 1) / 3) (by linarith) (by linarith) (Or.inr (Or.inl ⟨rfl, hx, hy'⟩))
    · exact key ((y + 1) / 3) (by linarith) (by linarith) (Or.inl ⟨rfl, hx, hy'⟩)
  · simp only at hx hy'
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    exact key ((2 * x + 3) / 6) (by linarith) (by linarith) (Or.inr (Or.inr ⟨rfl, hy', h1, h2⟩))

/-- The band runs over the path of the skein relation, at the heights of that relation. -/
theorem exists_cubeArc_band_iff (p : SkeinCube) :
    (∃ s t, cubeArc (FramedLink.band s, t, middle) = p) ↔
      p ∈ edgeRibbon (fun q => q.1 / 2) capPath := by
  constructor
  · rintro ⟨s, t, rfl⟩
    have hs0 := s.2.1
    have hs1 := s.2.2
    simp only [edgeRibbon, capPath, mem_ofPred_eq, cubeArc_band]
    refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
    rcases across_rise t with ⟨h, hx, hm⟩ | ⟨h, h', hx, hm⟩ | ⟨h, hx, hm⟩ <;> rw [hx, hm]
    · exact Or.inl ⟨by norm_num, by linarith⟩
    · exact Or.inr ⟨by norm_num, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact Or.inl ⟨by norm_num, by linarith⟩
  · obtain ⟨⟨x, y, z⟩, ⟨hx0, hy0, hz0⟩, ⟨hx1, hy1, hz1⟩⟩ := p
    rintro ⟨hxy, hz⟩
    simp only [Prod.fst_neg, Prod.snd_neg] at hxy hz hy0
    obtain ⟨t, hX, hm⟩ := exists_time hxy hy0
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    refine ⟨⟨(8 * (z - x / 2) + 1) / 2, by linarith, by linarith⟩, t, Subtype.ext ?_⟩
    rw [cubeArc_band, hX, hm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- The two ends of the thickened arc. -/
theorem cubeArc_end (e : Bool) (s : I) : (cubeArc (s, cond e 1 0, middle)).1 =
    (cond e (1 / 2) (-1 / 2), -1, cond e (1 / 4) (-1 / 4) + ((s : ℝ) - 1 / 2) / 2) := by
  cases e <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [cubeArc, coord, across, rise] <;> norm_num

/-- The thickened arc in the thickened square, from left to right (`false`) or from right to left
(`true`). -/
def arc (b : Bool) : C(I × I × I, ThickenedSquare) where
  toFun p := chart (cubeArc (p.1, cond b (σ p.2.1) p.2.1, p.2.2))
  continuous_toFun := by cases b <;> simp only [cond_true, cond_false] <;> fun_prop

/-- The ends of the arc, by the direction in which it is run. -/
theorem arc_end (b e : Bool) (s : I) : arc b (s, cond e 1 0, middle) =
    chart (cubeArc (s, cond (xor b e) 1 0, middle)) := by
  cases b <;> cases e <;> simp [arc]

/-- Membership in the interior of the thickened square. -/
theorem mem_interior (w : ThickenedSquare) :
    w ∈ (model.prod (𝓡∂ 1)).interior ThickenedSquare ↔
      w.1 ∉ model.boundary Square ∧ w.2 ∉ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) := by
  rw [ModelWithCorners.interior_prod, mem_prod, ← ModelWithCorners.compl_boundary,
    ← ModelWithCorners.compl_boundary]
  rfl

/-- Between its ends the arc stays in the interior. -/
theorem arc_mem_interior (b : Bool) (y : I × I × I) (h0 : 0 < y.2.1) (h1 : y.2.1 < 1) :
    arc b y ∈ (model.prod (𝓡∂ 1)).interior ThickenedSquare := by
  obtain ⟨s, t, u⟩ := y
  have ht : 0 < ((cond b (σ t) t : I) : ℝ) ∧ ((cond b (σ t) t : I) : ℝ) < 1 := by
    have h0 : (0 : ℝ) < t := h0
    have h1 : (t : ℝ) < 1 := h1
    cases b
    · exact ⟨h0, h1⟩
    · exact ⟨by simpa using h1, by simpa using h0⟩
  obtain ⟨hx, -, hy, hz⟩ := coord_bounds (s, cond b (σ t) t, u)
  obtain ⟨hx, hx'⟩ := abs_le.1 hx
  obtain ⟨hz, hz'⟩ := abs_le.1 hz
  have hy' : -1 < (coord s (cond b (σ t) t : I) u).2.1 := by
    have hm : 0 < rise (cond b (σ t) t : I) :=
      lt_min one_pos (lt_min (by linarith) (by linarith))
    have := u.2.1
    simp only [coord]
    nlinarith
  obtain ⟨e1, e2, e3⟩ := chart_coord (cubeArc (s, cond b (σ t) t, u))
  rw [mem_interior, mem_boundary, mem_boundary_interval,
    show arc b (s, t, u) = chart (cubeArc (s, cond b (σ t) t, u)) from rfl, e1, e2, e3]
  simp only [cubeArc, ContinuousMap.coe_mk]
  refine ⟨?_, ?_⟩
  · rintro ((h | h) | (h | h)) <;> linarith
  · rintro (h | h) <;> linarith

/-- The tangle whose only component is the arc, from left to right (`false`) or from right to left
(`true`). -/
def tangle (b : Bool) : surface.Tangle where
  link := FramedLink.empty _
  κ := Unit
  arc _ := arc b
  injective := by
    rintro ⟨⟨⟩, s, t, u⟩ ⟨⟨⟩, s', t', u'⟩ h
    have h1 := cubeArc_injective (isEmbedding_chart.injective h)
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, h1, rfl⟩ := h1
    cases b
    · exact congrArg (fun t => ((), s, t, u)) h1
    · exact congrArg (fun t => ((), s, t, u)) (symm_bijective.injective h1)
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem _ y h0 h1 := arc_mem_interior b y h0 h1
  end_mem _ e s := by
    rw [arc_end]
    refine ⟨⟨(), (isEdgeChart.2.2 _ (cubeArc (s, 0, middle))).2.2.2 ?_⟩, ?_⟩
    · rw [cubeArc_end]
    · rw [(chart_coord _).2.2, cubeArc_end]
      have := s.2.1
      have := s.2.2
      cases xor b e <;> exact abs_lt.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  end_vertical _ e s := by
    rw [arc_end, arc_end]
    exact (isEdgeChart.2.2 _ _).2.1 (by rw [cubeArc_end, cubeArc_end])
      (by rw [cubeArc_end, cubeArc_end])
  end_up _ e := by
    intro s s' h
    have h : (s : ℝ) < s' := h
    simp only [arc_end, (chart_coord _).2.2, cubeArc_end]
    linarith
  heights_ne _ e _ e' _ hne _ _ s s' := by
    have he : e ≠ e' := fun h => hne (Prod.ext rfl h)
    intro h
    have h := congrArg Subtype.val h
    rw [arc_end, arc_end, (chart_coord _).2.2, (chart_coord _).2.2, cubeArc_end, cubeArc_end] at h
    simp only [FramedLink.band] at h
    have := s.2.1
    have := s.2.2
    have := s'.2.1
    have := s'.2.2
    cases b <;> cases e <;> cases e' <;> simp at h he <;> linarith

/-- The band of the tangle. -/
theorem ribbon_tangle (b : Bool) :
    (tangle b).ribbon = chart '' edgeRibbon (fun q => q.1 / 2) capPath := by
  have h0 : (FramedLink.empty ThickenedSquare).ribbon = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => Empty.elim k
  have h1 : (tangle b).ribbon = {x | ∃ s t, arc b (FramedLink.band s, t, middle) = x} := by
    refine (congrArg (· ∪ _) h0).trans ((empty_union _).trans ?_)
    exact Set.ext fun x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  rw [h1]
  ext x
  constructor
  · rintro ⟨s, t, rfl⟩
    exact ⟨_, (exists_cubeArc_band_iff _).1 ⟨s, _, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨s, t, rfl⟩ := (exists_cubeArc_band_iff p).2 hp
    refine ⟨s, cond b (σ t) t, ?_⟩
    cases b <;> simp [arc]

/-- The tangle is an arc from the edge to itself. -/
theorem isArc_tangle (b : Bool) : (tangle b).IsArc () () :=
  ⟨inferInstanceAs (IsEmpty Empty), Nat.card_unique (α := Unit), fun _ =>
    ⟨((tangle b).end_mem () false middle).1.elim fun _ h => h,
      ((tangle b).end_mem () true middle).1.elim fun _ h => h⟩⟩

/-- The left end of the arc comes first on the edge. -/
theorem edgeLT_ends : surface.EdgeLT squareOrientation ()
    (chart (cubeArc (middle, 0, middle))).1 (chart (cubeArc (middle, 1, middle))).1 := by
  refine ⟨chart, isEdgeChart, _, _, ?_, ?_, ?_, rfl, rfl⟩
  · exact congrArg (fun v => v.2.1) (cubeArc_end false middle)
  · exact congrArg (fun v => v.2.1) (cubeArc_end true middle)
  · have h0 := congrArg (fun v => v.1) (cubeArc_end false middle)
    have h1 := congrArg (fun v => v.1) (cubeArc_end true middle)
    simp only [cond_true, cond_false] at h0 h1
    rw [h0, h1]
    norm_num

/-- The ends of the tangle. -/
theorem tangle_end (b e : Bool) (k : (tangle b).κ) : (tangle b).arc k (middle, cond e 1 0, middle) =
    chart (cubeArc (middle, cond (xor b e) 1 0, middle)) :=
  arc_end b e middle

/-- The heights of the ends of the tangle. -/
theorem height_tangle_end (b e : Bool) (k : (tangle b).κ) :
    (((tangle b).arc k (middle, cond e 1 0, middle)).2 : ℝ) = cond (xor b e) (1 / 4) (-1 / 4) := by
  rw [tangle_end, (chart_coord _).2.2, cubeArc_end]
  simp

/-- The stated tangle without components. -/
def emptyTangle : surface.StatedTangle where
  link := FramedLink.empty _
  κ := Empty
  arc := Empty.elim
  injective p _ _ := p.1.elim
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem a := a.elim
  end_mem a := a.elim
  end_vertical a := a.elim
  end_up a := a.elim
  heights_ne a := a.elim
  state a := a.elim

/-- The stated tangle without components has no band. -/
theorem ribbon_emptyTangle : emptyTangle.ribbon = ∅ := by
  refine eq_empty_of_forall_notMem fun x h => ?_
  rcases h with ⟨k, -⟩ | ⟨a, -⟩
  · exact Empty.elim k
  · exact Empty.elim a

/-- The band of the arc lies in the chart. -/
theorem ribbon_tangle_subset (b : Bool) : (tangle b).ribbon ⊆ range chart := by
  rw [ribbon_tangle]
  exact image_subset_range _ _

variable (R : Type*) [CommRing R] (ω : Rˣ)

/-- **The value of the returning arc**: the entry of the constant matrix at the state of its higher
end and the state of its lower end. -/
theorem of_tangle (b : Bool) (v : (tangle b).κ → Bool → ℤˣ) :
    Kauffman.StatedSkeinAlgebra.of surface squareOrientation R ω ⟨tangle b, v⟩ =
      algebraMap R _ (Kauffman.cMatrix R ω (v () !b) (v () b)) := by
  let L : surface.StatedTangle := ⟨tangle b, v⟩
  have hstate (e : Bool) : L.HasState (chart (edgeEnd e)) (v () (xor b e)) := by
    refine ⟨(), xor b e, middle, ?_, rfl⟩
    refine (arc_end b (xor b e) _).trans (congrArg chart (Subtype.ext ?_))
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, cubeArc_end]
    cases e <;> simp [edgeEnd, FramedLink.band] <;> norm_num
  have hoff (x : ThickenedSquare) (hx : x ∉ range chart) (w : ℤˣ) : ¬L.HasState x w := by
    rintro ⟨a, e, s, rfl, -⟩
    exact hx ⟨_, (arc_end b e _).symm⟩
  have hrel : Finsupp.single (Quot.mk _ L) (1 : R) - Finsupp.single (Quot.mk _ emptyTangle)
      (Kauffman.cMatrix R ω (v () !b) (v () b)) ∈
        Kauffman.statedSkeinRelations surface squareOrientation R ω := by
    refine Or.inl (Or.inr ⟨(), chart, isEdgeChart, L, emptyTangle, v () !b, v () b, ⟨?_, ?_⟩, ?_,
      ?_, ?_, ?_, ?_, rfl⟩)
    · rw [ribbon_emptyTangle, empty_sdiff, sdiff_eq_empty.2 (ribbon_tangle_subset b)]
    · exact fun x hx w => ⟨fun ⟨a, _⟩ => a.elim, fun h => (hoff x hx w h).elim⟩
    · rintro _ ⟨a, e, rfl⟩ hy
      exact (hy ⟨_, (arc_end b e _).symm⟩).elim
    · exact (congrArg (chart ⁻¹' ·) (ribbon_tangle b)).trans
        (preimage_image_eq _ isEmbedding_chart.injective)
    · rw [ribbon_emptyTangle, preimage_empty]
    · simpa using hstate true
    · simpa using hstate false
  have h := RingQuot.mkAlgHom_rel R (s := Kauffman.statedStackRel surface squareOrientation R ω)
    (Or.inr (Or.inr ⟨_, Submodule.subset_span hrel, rfl, rfl⟩))
  have h1 := RingQuot.mkAlgHom_rel R (s := Kauffman.statedStackRel surface squareOrientation R ω)
    (Or.inr (Or.inl ⟨emptyTangle, ribbon_emptyTangle, rfl, rfl⟩))
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_sub,
    map_smul, map_smul, one_smul, map_zero, sub_eq_zero, h1, map_one,
    ← Algebra.algebraMap_eq_smul_one] at h
  exact h

end ComplementaryLemmas.ReturningArc
