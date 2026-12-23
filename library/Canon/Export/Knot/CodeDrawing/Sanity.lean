import Canon.Export.Knot.CodeDrawing
import Canon.Lemmas.Export.Knot.DiagonalCrossing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Separation.Connected

/-!
# Tests for drawings of tangle diagram codes

* The standard crossing is drawn on the two diagonals of a square, with the rising diagonal in
  front, and the code with the other strand in front is not drawn so.
* Crossing data that hold every pair, and the picture turned upside down, give no drawing.
* Directions at a crossing turn counterclockwise, a drawing is compact, and its crossing points
  are as many as the crossings of the code.
* A bent arc between two top end points is drawn in a strip that reaches below its bend, and
  not in one whose bottom line touches the bend.
* Two circles round the standard crossing are free circles beside its drawing; a point, a segment,
  a repeated circle and a circle through the drawing or through a crossing are none.
* Loops are compact, connected and infinite, and homeomorphisms of the plane carry them to loops.
-/

namespace Export.CodeDrawingTest

open Set TangleB

/-- The straight paths draw a crossing code with any crossing data that hold exactly its front
pairs. -/
theorem isPlaneDrawing_straight (ov : Bool) {C : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (hC : ∀ x, ((0 : ℝ × ℝ), diag x.2, diag (x.2 + 1)) ∈ C ↔
      (PD.Example.crossing ov).isOver x = true) :
    IsPlaneDrawing (PD.Example.crossing ov) (-1) 1 cross {0} C (crossPos ov) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := straight_crossing ov
  exact ⟨fun x => diag x.2, crossPath ov, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    fun x => ⟨(a11 x).1, (a11 x).2, hC x⟩, iUnion_crossPath ov, cross_mem_Ioo_or_corner ov⟩

/-- The standard crossing is drawn on the diagonals with the rising one in front. -/
theorem isPlaneDrawing_crossing :
    IsPlaneDrawing (PD.Example.crossing true) (-1) 1 cross {0} risingFront (crossPos true) :=
  isPlaneDrawing_straight true fun x => by
    obtain ⟨c, i⟩ := x
    obtain rfl | rfl | rfl | rfl := dart_cases i <;> simp only [(diag_add _).1] <;>
      norm_num +decide [diag_zero, diag_one, diag_two, diag_three, risingFront, PD.isOver]

/-- The code with the falling strand in front is not drawn with the rising one in front. -/
theorem not_isPlaneDrawing_crossing_false :
    ¬ IsPlaneDrawing (PD.Example.crossing false) (-1) 1 cross {0} risingFront (crossPos false) := by
  rintro ⟨dir, path, -, -, -, -, hc, h0, hrev, hint, -, hder, hat, hA, -⟩
  have hend : path (Sum.inl (0, 0)) 1 = ((1 : ℝ), (-1 : ℝ)) := by
    have h := hrev (Sum.inr (Sum.inl 1)) 1 (by simp)
    simp [PD.Example.crossing, ExampleData.crossingEdge, h0, crossPos, corner] at h
    exact h
  have hmem : ∀ s ∈ Ioc (0 : ℝ) 1, path (Sum.inl (0, 0)) s ∈ cross ∧
      (path (Sum.inl (0, 0)) s).1 ≠ 0 := by
    intro s hs
    have hin : path (Sum.inl (0, 0)) s ∈ cross :=
      hA ▸ mem_iUnion.2 ⟨_, s, ⟨hs.1.le, hs.2⟩, rfl⟩
    refine ⟨hin, fun h => ?_⟩
    obtain hs1 | hs1 := hs.2.lt_or_eq
    · refine (hint _ s ⟨hs.1, hs1⟩).1 (mem_singleton_iff.2 (Prod.ext h ?_))
      rcases hin.2 with e | e <;> simp [e, h]
    · rw [hs1, hend] at h
      norm_num at h
  have hneg : ∀ s ∈ Ioc (0 : ℝ) 1,
      (path (Sum.inl (0, 0)) s).2 = -(path (Sum.inl (0, 0)) s).1 := by
    intro s hs
    have hcs : ContinuousOn (path (Sum.inl (0, 0))) (Icc s 1) :=
      (hc _).mono (Icc_subset_Icc_left hs.1.le)
    by_contra hne
    have he := (hmem s hs).1.2.resolve_right hne
    obtain hpos | hpos := (hmem s hs).2.lt_or_gt
    · obtain ⟨u, hu, h⟩ := intermediate_value_Icc hs.2 hcs.fst
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hpos.le, by rw [hend]; norm_num⟩)
      exact (hmem u ⟨hs.1.trans_le hu.1, hu.2⟩).2 h
    · obtain ⟨u, hu, h⟩ := intermediate_value_Icc' hs.2 hcs.snd
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [hend]; norm_num, by rw [he]; exact hpos.le⟩)
      refine (hmem u ⟨hs.1.trans_le hu.1, hu.2⟩).2 ?_
      rcases (hmem u ⟨hs.1.trans_le hu.1, hu.2⟩).1.2 with e | e <;> simp only [] at h <;> linarith
  obtain ⟨r, hr, hd⟩ := hder (0, 0)
  have hsum : HasDerivWithinAt (fun s => (path (Sum.inl (0, 0)) s).1 + (path (Sum.inl (0, 0)) s).2)
      ((r • dir (0, 0)).1 + (r • dir (0, 0)).2) (Icc 0 1) 0 := by
    have h := hd.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)
    exact h.hasFDerivWithinAt.fst.hasDerivWithinAt.congr_deriv (by simp) |>.add
      (h.hasFDerivWithinAt.snd.hasDerivWithinAt.congr_deriv (by simp))
  have hzero : HasDerivWithinAt (fun s => (path (Sum.inl (0, 0)) s).1 + (path (Sum.inl (0, 0)) s).2)
      0 (Icc 0 1) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (0 : ℝ)).congr (fun s hs => ?_) ?_
    · obtain rfl | hs0 := hs.1.eq_or_lt
      · simp [h0, crossPos]
      · rw [hneg s ⟨hs0, hs.2⟩, add_neg_cancel]
    · simp [h0, crossPos]
  have he := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 (by simp))|>.eq_deriv _ hsum hzero
  obtain ⟨hdet, -, hfront⟩ := hat (0, 0)
  obtain ⟨-, ha, hb⟩ := hfront.2 (by decide)
  simp only [det2] at hdet
  simp at he
  have : r * ((dir (0, 0)).1 + (dir (0, 0)).2) = 0 := by linarith
  have h00 := (mul_eq_zero.1 this).resolve_left hr.ne'
  simp only [] at ha
  have : (dir (0, 0)).1 = 0 := by linarith
  rw [ha, this] at hdet
  simp at hdet

/-- The standard crossing is drawn with the rising strand in front and the front tangents turning
left onto the back ones. -/
theorem isPlaneDrawing_crossing_det :
    IsPlaneDrawing (PD.Example.crossing true) (-1) 1 cross {0}
      {d | d ∈ risingFront ∧ 0 < d.2.1.1 * d.2.2.2 - d.2.1.2 * d.2.2.1} (crossPos true) :=
  isPlaneDrawing_straight true fun x => by
    obtain ⟨c, i⟩ := x
    obtain rfl | rfl | rfl | rfl := dart_cases i <;> simp only [(diag_add _).1] <;>
      norm_num +decide [diag_zero, diag_one, diag_two, diag_three, risingFront, PD.isOver]

/-- Crossing data that hold every pair of tangents do not say which strand is in front. -/
theorem not_isPlaneDrawing_all_data :
    ¬ IsPlaneDrawing (PD.Example.crossing true) (-1) 1 cross {0} univ (crossPos true) := by
  rintro ⟨dir, path, -, -, -, -, -, -, -, -, -, -, hat, -⟩
  exact absurd ((hat (0, 0)).2.2.1 trivial) (by decide)

/-- The picture turned upside down, with the bottom ends of the code on top, is no drawing. -/
theorem not_isPlaneDrawing_turned :
    ¬ IsPlaneDrawing (PD.Example.crossing true) (-1) 1 cross {0} risingFront
      (fun d => -crossPos true d) := by
  rintro ⟨dir, path, -, -, ⟨-, hbot, -⟩, -⟩
  have h := hbot 0
  norm_num [crossPos, corner] at h

/-- In a drawing two end points are at different places. -/
theorem injective_pos_inr {a b : ℕ} {P : TangleB.PD a b} {lo hi : ℝ} {A X : Set (ℝ × ℝ)}
    {C : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))} {pos : P.Dart → ℝ × ℝ}
    (h : IsPlaneDrawing P lo hi A X C pos) : Function.Injective fun p => pos (Sum.inr p) := by
  obtain ⟨dir, path, -, -, ⟨hlt, hb, ht, hmb, hmt⟩, -⟩ := h
  rintro (i | i) (j | j) e
  · exact congrArg _ (hmb.injective (congrArg Prod.fst e))
  · exact absurd ((hb i).symm.trans ((congrArg Prod.snd e).trans (ht j))) hlt.ne
  · exact absurd ((hb j).symm.trans ((congrArg Prod.snd e).symm.trans (ht i))) hlt.ne
  · exact congrArg _ (hmt.injective (congrArg Prod.fst e))

/-- The whole plane carries no drawing of the crossing code. -/
theorem not_isPlaneDrawing_univ (pos : (PD.Example.crossing true).Dart → ℝ × ℝ) :
    ¬ IsPlaneDrawing (PD.Example.crossing true) (-1) 1 univ {0} risingFront pos := by
  rintro ⟨dir, path, -, -, -, -, hc, -, -, -, -, -, -, hA, -⟩
  exact noncompact_univ (ℝ × ℝ)
    (hA ▸ isCompact_iUnion fun d => isCompact_Icc.image_of_continuousOn (hc d))

/-- A drawing is compact and contains the point of every dart. -/
theorem isCompact_and_pos_mem {a b : ℕ} {P : TangleB.PD a b} {lo hi : ℝ} {A X : Set (ℝ × ℝ)}
    {C : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))} {pos : P.Dart → ℝ × ℝ}
    (h : IsPlaneDrawing P lo hi A X C pos) : IsCompact A ∧ ∀ d, pos d ∈ A := by
  obtain ⟨dir, path, -, -, -, -, hc, h0, -, -, -, -, -, rfl, -⟩ := h
  exact ⟨isCompact_iUnion fun d => isCompact_Icc.image_of_continuousOn (hc d),
    fun d => mem_iUnion.2 ⟨d, 0, left_mem_Icc.2 zero_le_one, h0 d⟩⟩

/-- The crossing points of a drawing are as many as the crossings of the code. -/
theorem ncard_eq_numCrossings {a b : ℕ} {P : TangleB.PD a b} {lo hi : ℝ} {A X : Set (ℝ × ℝ)}
    {C : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))} {pos : P.Dart → ℝ × ℝ}
    (h : IsPlaneDrawing P lo hi A X C pos) : X.ncard = P.numCrossings := by
  obtain ⟨dir, path, -, hb, -⟩ := h
  rw [← hb.image_eq, hb.injOn.ncard_image, ncard_univ, Nat.card_fin]

/-- One crossing is not drawn with two crossing points. -/
theorem not_isPlaneDrawing_two_points :
    ¬ IsPlaneDrawing (PD.Example.crossing true) (-1) 1 cross {0, (5, 5)} risingFront
      (crossPos true) :=
  fun h => by
    have h2 := ncard_eq_numCrossings h
    rw [ncard_pair (by simp [Prod.ext_iff])] at h2
    simp at h2

/-- A bent arc from `(0, 1)` to `(1, 1)` through `(1 / 2, 0)` is a drawing of the cup in the strip
between the heights `-1` and `1`. -/
theorem isPlaneDrawing_cup :
    IsPlaneDrawing PD.Example.cup (-1) 1 vee ∅ ∅ cupPos := by
  obtain ⟨a1, a2, a5, a6, a7, a8, a9, hA⟩ := straight_cup
  refine ⟨fun x => x.1.elim0, cupPath, a1, a2,
    ⟨by norm_num, fun i => i.elim0, fun j => rfl, fun i => i.elim0, ?_⟩, fun p => notMem_empty _,
    a5, a6, a7, a8, a9, fun x => x.1.elim0, fun x => x.1.elim0, hA, ?_⟩
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i ; norm_num [cupPos]
  · rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, hv⟩
    simp only [] at hu0 hu1 hv
    by_cases h0 : u = 0
    · exact Or.inr ⟨Sum.inr 0, by subst h0; simp [hv, cupPos]⟩
    by_cases h1 : u = 1
    · exact Or.inr ⟨Sum.inr 1, by subst h1; norm_num [hv, cupPos]⟩
    refine Or.inl ⟨by show (-1 : ℝ) < v; rw [hv]; linarith [abs_nonneg (2 * u - 1)], ?_⟩
    show v < 1
    rw [hv, abs_lt]
    constructor
    · linarith [lt_of_le_of_ne hu0 (Ne.symm h0)]
    · linarith [lt_of_le_of_ne hu1 h1]

/-- The bent arc is no drawing of the cup in the strip between `0` and `1`, as it would touch the
bottom line away from its end points. -/
theorem not_isPlaneDrawing_cup_touching :
    ¬ IsPlaneDrawing PD.Example.cup 0 1 vee ∅ ∅ cupPos := by
  rintro ⟨dir, path, -, -, -, -, -, -, -, -, -, -, -, -, hin⟩
  obtain ⟨h, -⟩ | ⟨p | p, hp⟩ := hin ((1 : ℝ) / 2, 0) ⟨by norm_num, by norm_num⟩
  · exact lt_irrefl _ h
  · exact p.elim0
  · exact one_ne_zero (congrArg Prod.snd hp)

/-- The unit circle is a family of one loop. -/
theorem isLoopFamily_circle : IsLoopFamily (k := 1) ∅ ∅ (fun _ => range circleMap') :=
  ⟨fun _ => ⟨circleMap', fun _ _ h => Subtype.ext (Complex.ext (congrArg Prod.fst h)
    (congrArg Prod.snd h)), rfl⟩, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => ⟨disjoint_empty _, disjoint_empty _⟩⟩

/-- No loops at all form a family. -/
theorem isLoopFamily_empty (A X : Set (ℝ × ℝ)) : IsLoopFamily A X (Fin.elim0 : Fin 0 → _) :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- A point is no loop. -/
theorem not_isLoopFamily_point : ¬ IsLoopFamily (k := 1) ∅ ∅ (fun _ => {(0, 0)}) := by
  rintro ⟨h, -⟩
  obtain ⟨γ, hγ, e⟩ := h 0
  have h1 : γ 1 = γ (Circle.exp Real.pi) := by
    have e' : ({(0, 0)} : Set (ℝ × ℝ)) = range γ := e
    have a1 : γ 1 ∈ ({(0, 0)} : Set (ℝ × ℝ)) := e'.symm ▸ mem_range_self _
    have a2 : γ (Circle.exp Real.pi) ∈ ({(0, 0)} : Set (ℝ × ℝ)) := e'.symm ▸ mem_range_self _
    exact a1.trans a2.symm
  have h2 := congrArg (fun z : Circle => (z : ℂ)) (hγ h1)
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- One circle twice is no family of loops. -/
theorem not_isLoopFamily_twice :
    ¬ IsLoopFamily (k := 2) ∅ ∅ (fun _ => range circleMap') := by
  rintro ⟨-, h, -⟩
  exact (range_nonempty circleMap').ne_empty (disjoint_self.1 (h (show (0 : Fin 2) ≠ 1 by decide)))

/-- A loop through a point of the drawing is not allowed. -/
theorem not_isLoopFamily_meets :
    ¬ IsLoopFamily (k := 1) {(1, 0)} ∅ (fun _ => range circleMap') := by
  rintro ⟨-, -, h⟩
  exact disjoint_singleton_right.1 (h 0).1 ⟨1, by simp [circleMap']⟩

/-- The circle of radius `r` about the origin. -/
def ring (r : ℝ) : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 = r ^ 2}

/-- A circle of positive radius is a simple closed curve. -/
theorem ring_eq_range {r : ℝ} (hr : 0 < r) :
    ∃ γ : C(Circle, ℝ × ℝ), Function.Injective γ ∧ ring r = range γ := by
  refine ⟨⟨fun z => (r * (z : ℂ).re, r * (z : ℂ).im), by fun_prop⟩, fun z w h => ?_, ?_⟩
  · exact Subtype.ext (Complex.ext (mul_left_cancel₀ hr.ne' (congrArg Prod.fst h))
      (mul_left_cancel₀ hr.ne' (congrArg Prod.snd h)))
  · ext ⟨x, y⟩
    constructor
    · intro h
      have h' : x ^ 2 + y ^ 2 = r ^ 2 := h
      refine ⟨⟨⟨x / r, y / r⟩, mem_sphere_zero_iff_norm.2 ?_⟩, Prod.ext ?_ ?_⟩
      · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_mk]
        field_simp
        linarith
      · exact mul_div_cancel₀ _ hr.ne'
      · exact mul_div_cancel₀ _ hr.ne'
    · rintro ⟨z, h⟩
      have hz := z.normSq_coe
      rw [Complex.normSq_apply] at hz
      rw [← h]
      show (r * (z : ℂ).re) ^ 2 + (r * (z : ℂ).im) ^ 2 = r ^ 2
      linear_combination r ^ 2 * hz

/-- Two circles round the standard crossing are free circles beside its drawing. -/
theorem isLoopFamily_rings : IsLoopFamily (k := 2) cross {0} fun i => ring (i + 2) := by
  refine ⟨fun i => ring_eq_range (by positivity), fun i j h => ?_, fun i => ⟨?_, ?_⟩⟩
  · refine disjoint_left.2 fun q hi hj => h (Fin.ext ?_)
    have h2 : ((i : ℕ) + 2 : ℝ) ^ 2 = ((j : ℕ) + 2) ^ 2 := hi.symm.trans hj
    rw [sq_eq_sq₀ (by positivity) (by positivity)] at h2
    exact_mod_cast add_right_cancel h2
  · refine disjoint_left.2 fun q hi hq => ?_
    have h2 : q.1 ^ 2 + q.2 ^ 2 = ((i : ℕ) + 2 : ℝ) ^ 2 := hi
    obtain ⟨h, h3⟩ := hq
    have h1 : q.1 ^ 2 ≤ 1 := by nlinarith [abs_le.1 h]
    have h4 : q.2 ^ 2 = q.1 ^ 2 := by rcases h3 with h3 | h3 <;> simp [h3]
    have : (0 : ℝ) ≤ (i : ℕ) := by positivity
    nlinarith
  · refine disjoint_singleton_right.2 fun h => ?_
    have h2 : (0 : ℝ) ^ 2 + 0 ^ 2 = ((i : ℕ) + 2 : ℝ) ^ 2 := h
    have : (0 : ℝ) ≤ (i : ℕ) := by positivity
    nlinarith

/-- A loop through a crossing is not allowed. -/
theorem not_isLoopFamily_crossing :
    ¬ IsLoopFamily (k := 1) ∅ {(1, 0)} (fun _ => range circleMap') := by
  rintro ⟨-, -, h⟩
  exact disjoint_singleton_right.1 (h 0).2 ⟨1, by simp [circleMap']⟩

/-- The loops of a family are compact, connected and infinite. -/
theorem isCompact_loop {k : ℕ} {A X : Set (ℝ × ℝ)} {f : Fin k → Set (ℝ × ℝ)}
    (h : IsLoopFamily A X f) (i : Fin k) :
    IsCompact (f i) ∧ IsConnected (f i) ∧ (f i).Infinite := by
  obtain ⟨γ, hγ, e⟩ := h.1 i
  rw [e]
  have hc : IsConnected (range γ) := isConnected_range γ.continuous
  exact ⟨isCompact_range γ.continuous, hc, hc.isPreconnected.infinite_of_nontrivial
    ⟨γ 1, mem_range_self 1, γ (-1), mem_range_self _, hγ.ne (Circle.neg_ne_self 1).symm⟩⟩

/-- A segment is no loop: without its middle it falls apart, and a circle does not. -/
theorem not_isLoopFamily_segment :
    ¬ IsLoopFamily (k := 1) ∅ ∅ (fun _ => Icc (-1) 1 ×ˢ {0}) := by
  rintro ⟨h, -⟩
  obtain ⟨γ, hγ, e⟩ := h 0
  replace e : (Icc (-1) 1 ×ˢ {0} : Set (ℝ × ℝ)) = range γ := e
  obtain ⟨x, hx⟩ : ((-1 : ℝ), (0 : ℝ)) ∈ range γ := e ▸ ⟨by simp, rfl⟩
  obtain ⟨y, hy⟩ : ((1 : ℝ), (0 : ℝ)) ∈ range γ := e ▸ ⟨by simp, rfl⟩
  have hxy : x ≠ y := fun h => by
    have := congrArg Prod.fst (hx.symm.trans ((congrArg γ h).trans hy))
    norm_num at this
  have mid : ∀ {u v : Circle} (p : Path u v), (γ u).1 * (γ v).1 < 0 →
      ∃ z ∈ range p, γ z = 0 := by
    intro u v p hp
    have hc : Continuous fun t => (γ (p t)).1 := by fun_prop
    have h0 : (0 : ℝ) ∈ range fun t => (γ (p t)).1 := by
      refine (isPreconnected_range hc).ordConnected.uIcc_subset ⟨0, rfl⟩ ⟨1, rfl⟩ ?_
      simp only [Path.source, Path.target, mem_uIcc]
      rcases mul_neg_iff.1 hp with h | h
      · exact .inr ⟨h.2.le, h.1.le⟩
      · exact .inl ⟨h.1.le, h.2.le⟩
    obtain ⟨t, ht⟩ := h0
    refine ⟨_, ⟨t, rfl⟩, Prod.ext ht ?_⟩
    have : γ (p t) ∈ (Icc (-1) 1 ×ˢ {0} : Set (ℝ × ℝ)) := e ▸ mem_range_self _
    exact this.2
  obtain ⟨z, hz, hz0⟩ := mid (Circle.path x y) (by rw [hx, hy]; norm_num)
  obtain ⟨w, hw, hw0⟩ := mid (Circle.path y x) (by rw [hx, hy]; norm_num)
  obtain rfl := hγ (hz0.trans hw0.symm)
  have hmem : z ∈ range (Circle.path x y) ∩ range (Circle.path y x) := ⟨hz, hw⟩
  rw [Circle.range_path_inter_range_path hxy] at hmem
  rcases hmem with rfl | rfl
  · have := congrArg Prod.fst (hx.symm.trans hz0)
    norm_num at this
  · have := congrArg Prod.fst (hy.symm.trans hz0)
    norm_num at this

/-- A homeomorphism of the plane carries families of loops to families of loops. -/
theorem isLoopFamily_image {k : ℕ} {A X : Set (ℝ × ℝ)} {f : Fin k → Set (ℝ × ℝ)}
    (h : IsLoopFamily A X f) (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    IsLoopFamily (e '' A) (e '' X) fun i => e '' f i := by
  refine ⟨fun i => ?_, fun i j hij => (disjoint_image_iff e.injective).2 (h.2.1 hij), fun i =>
    ⟨(disjoint_image_iff e.injective).2 (h.2.2 i).1,
      (disjoint_image_iff e.injective).2 (h.2.2 i).2⟩⟩
  obtain ⟨γ, hγ, hf⟩ := h.1 i
  exact ⟨(⟨e, e.continuous⟩ : C(_, _)).comp γ, e.injective.comp hγ, by
    simp only [hf, ← range_comp]
    rfl⟩

end Export.CodeDrawingTest
