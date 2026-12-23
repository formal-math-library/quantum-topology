import Canon.Lemmas.Skein.Stated.DiscFusion
import Canon.Lemmas.Skein.Stated.EdgeChartDirection
import Canon.Lemmas.Skein.Stated.GluedStrands

/-!
# Diagrams of the square bigon, turned and folded

The square with its lower and its upper side as edges is a bigon, with the lower side as left edge
and the upper side as right edge. A half-turn exchanges the edges. Folding the square onto the lower
side of another one puts the bigon into a monogon. The diagrams are pairs of vertical strands.

## Main definitions

* `ComplementaryLemmas.StatedDiagram.halfTurn`: the half-turn as an embedding of the square bigon.
* `ComplementaryLemmas.StatedDiagram.fold`: the embedding of the square bigon into the square monogon.
* `ComplementaryLemmas.StatedDiagram.pair`: two vertical strands in the bigon with given heights.
* `ComplementaryLemmas.StatedDiagram.caps`: two arcs in the monogon, one inside the other.
* `ComplementaryLemmas.StatedDiagram.strands`, `turned`, `folded`: two stated strands, and their images
  under the half-turn and under folding. -/

noncomputable section

open Set Topology Function unitInterval ThickenedOrientation ArcMarkedSurface
open scoped Manifold ContDiff

namespace ComplementaryLemmas.StatedDiagram

open ArcMarkedSurface.TwoStrands (mid centre strandX strandX_mem strandY strandY_mem endParam
  mem_interior_Icc_iff)
open GluedBigons (bigon sgn side_fst side_snd)
open SquareEdgeChart (Square surface chart chart_coord isEdgeChart)
open SquareOrientedChart (coord)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-! ### The half-turn of the square -/

/-- The half-turn of the square. -/
def turn : C(Square, Square) :=
  ⟨fun w => (⟨-(w.1 : ℝ), by linarith [w.1.2.2], by linarith [w.1.2.1]⟩,
    ⟨-(w.2 : ℝ), by linarith [w.2.2.2], by linarith [w.2.2.1]⟩), by fun_prop⟩

theorem turn_turn (w : Square) : turn (turn w) = w :=
  Prod.ext (Subtype.ext (neg_neg _)) (Subtype.ext (neg_neg _))

theorem isEmbedding_turn : IsEmbedding turn :=
  (turn.continuous.isClosedEmbedding (LeftInverse.injective turn_turn)).isEmbedding

/-- The half-turn exchanges the two edges of the bigon. -/
theorem turn_side (b : Bool) (t : I) : turn (GluedBigons.side b t) = GluedBigons.side (!b) t := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change -((GluedBigons.side b t).1 : ℝ) = _
    rw [side_fst, side_fst]
    cases b <;> simp [sgn]
  · change -((GluedBigons.side b t).2 : ℝ) = _
    rw [side_snd, side_snd]
    cases b <;> simp [sgn]

/-- The half-turn keeps the orientation. -/
theorem turn_comp_mem {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    (turn.prodMap (.id _)).comp β ∈ SkeinCube.orientedCharts squareOrientation := by
  refine SquareOrientedChart.prodMap_comp_mem turn (fun v => (-v.1, -v.2.1, v.2.2)) (fun w => rfl)
    (LeftInverse.injective turn_turn).injOn (fun v _ _ => ?_) hβ
  let p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  exact DiscFusion.smooth_of_planar (by fun_prop) (by fun_prop) (p.hasFDerivAt.neg)
    (q.hasFDerivAt.neg) (by simp [p]) (by simp [q]) (by simp [p, q])

/-- The half-turn as an embedding of the square bigon in itself. -/
def halfTurn : bigon.Embedding bigon squareOrientation squareOrientation where
  toFun := turn
  isEmbedding := isEmbedding_turn
  orientation _ hβ := ⟨_, turn_comp_mem hβ, SkeinCube.mem_isotopicBalls_self
    (SkeinCube.isTameBall_of_mem_orientedCharts _ (turn_comp_mem hβ))⟩
  target := not
  edge_map b := ⟨id, strictMono_id, turn_side b⟩
  lt _ _ := False
  lt_irrefl _ h := h
  lt_trans _ _ _ h := h.elim
  lt_total _ _ h := Or.inl (Bool.not_inj h)
  target_eq_of_lt _ _ h := h.elim

/-! ### Folding the bigon into the monogon -/

/-- The square with the middle half of its lower side as edge is a disc with one edge. -/
theorem isPuncturedMonogon_surface : surface.IsPuncturedMonogon 0 := by
  obtain ⟨-, h, hh⟩ := GluedBigons.isBigon_bigon
  refine ⟨Nat.card_unique (α := Unit), h, fun _ t => ?_⟩
  have h0 := t.2.1
  have h1 := t.2.2
  refine Eq.trans (congrArg (fun w => ‖(h w : ℝ × ℝ)‖) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    (hh false ⟨(2 * t + 1) / 4, by linarith, by linarith⟩)
  · refine (SquareEdgeChart.coe_clamp ⟨by linarith, by linarith⟩).trans ?_
    change _ = sgn false * (2 * ((2 * (t : ℝ) + 1) / 4) - 1)
    simp only [sgn, cond_false]
    ring
  · refine (SquareEdgeChart.coe_clamp (by norm_num)).trans ?_
    change _ = -sgn false
    norm_num [sgn]

/-- The radius of the half circle over the vertical line through `x`. -/
def radius (x : ℝ) : ℝ := (x + 2) / 8

theorem radius_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : radius x ∈ Icc (1 / 8 : ℝ) (3 / 8) :=
  ⟨by unfold radius; linarith [hx.1], by unfold radius; linarith [hx.2]⟩

theorem fold_mem {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    -(radius x * y) ∈ Icc (-1 : ℝ) 1 ∧ -1 + radius x * (1 - y ^ 2) ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := radius_mem hx
  obtain ⟨h3, h4⟩ := hy
  have h5 : 0 ≤ 1 - y ^ 2 := by nlinarith
  refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith [sq_nonneg y]⟩

/-- The vertical lines of the square are bent to arcs that stand on the lower side. -/
def foldMap : C(Square, Square) :=
  ⟨fun w => (⟨-(radius w.1 * w.2), (fold_mem w.1.2 w.2.2).1⟩,
    ⟨-1 + radius w.1 * (1 - (w.2 : ℝ) ^ 2), (fold_mem w.1.2 w.2.2).2⟩), by
    unfold radius
    fun_prop⟩

theorem foldMap_injective : Injective foldMap := fun v w h => by
  have h1 : -(radius v.1 * v.2) = -(radius w.1 * w.2) := congrArg (fun p : Square => (p.1 : ℝ)) h
  have h2 : -1 + radius v.1 * (1 - (v.2 : ℝ) ^ 2) = -1 + radius w.1 * (1 - (w.2 : ℝ) ^ 2) :=
    congrArg (fun p : Square => (p.2 : ℝ)) h
  have hv := (radius_mem v.1.2).1
  have hw := (radius_mem w.1.2).1
  have hr : radius v.1 = radius w.1 := by
    have e1 : radius v.1 * v.2 = radius w.1 * w.2 := by linarith
    have e2 : radius v.1 - radius w.1 =
        radius v.1 * (v.2 : ℝ) ^ 2 - radius w.1 * (w.2 : ℝ) ^ 2 := by
      linarith
    have e3 : (radius v.1 - radius w.1) *
        (radius v.1 * radius w.1 + (radius v.1 * v.2) ^ 2) = 0 := by
      have e4 : radius v.1 * radius w.1 *
          (radius v.1 * (v.2 : ℝ) ^ 2 - radius w.1 * (w.2 : ℝ) ^ 2) =
          radius w.1 * (radius v.1 * v.2) ^ 2 - radius v.1 * (radius w.1 * w.2) ^ 2 := by ring
      rw [← e2, ← e1] at e4
      linarith
    rcases mul_eq_zero.1 e3 with h | h
    · exact sub_eq_zero.1 h
    · nlinarith [sq_nonneg (radius v.1 * v.2)]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · unfold radius at hr
    linarith
  · rw [hr] at h1
    exact mul_left_cancel₀ (by linarith : radius w.1 ≠ 0) (neg_injective h1)

/-- Folding keeps the orientation. -/
theorem foldMap_comp_mem {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    (foldMap.prodMap (.id _)).comp β ∈ SkeinCube.orientedCharts squareOrientation := by
  refine SquareOrientedChart.prodMap_comp_mem foldMap
    (fun v => (-(radius v.1 * v.2.1), -1 + radius v.1 * (1 - v.2.1 ^ 2), v.2.2)) (fun w => rfl)
    foldMap_injective.injOn (fun v hx hy => ?_) hβ
  let p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hr : HasFDerivAt (fun v : ℝ × ℝ × ℝ => radius v.1) ((1 / 8 : ℝ) • p) v := by
    have h := ((p.hasFDerivAt (x := v)).add_const 2).mul_const (1 / 8 : ℝ)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [radius, p]; ring)
  have hq : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1) q v := q.hasFDerivAt
  refine DiscFusion.smooth_of_planar (by unfold radius; fun_prop) (by unfold radius; fun_prop)
    (hr.mul hq).neg ((hr.mul ((hq.pow 2).const_sub 1)).const_add (-1)) (by simp [p, q])
    (by simp [p, q]) ?_
  have h1 := (radius_mem ⟨hx.1.le, hx.2.le⟩).1
  simp [p, q]
  nlinarith [sq_nonneg v.2.1]

/-- The bigon folded onto the lower side of the monogon. Both edges go to the edge of the monogon,
the upper one to the left of the lower one. -/
def fold : bigon.Embedding surface squareOrientation squareOrientation where
  toFun := foldMap
  isEmbedding := (foldMap.continuous.isClosedEmbedding foldMap_injective).isEmbedding
  orientation _ hβ := ⟨_, foldMap_comp_mem hβ, SkeinCube.mem_isotopicBalls_self
    (SkeinCube.isTameBall_of_mem_orientedCharts _ (foldMap_comp_mem hβ))⟩
  target _ := ()
  edge_map := fun b : Bool => by
    refine ⟨fun t => ⟨cond b ((1 + 2 * t) / 8) ((5 + 2 * t) / 8), ?_⟩, fun s t h => ?_, fun t => ?_⟩
    · have := t.2.1
      have := t.2.2
      cases b <;> constructor <;> simp only [cond_false, cond_true] <;> linarith
    · have h' : (s : ℝ) < t := h
      cases b <;> exact Subtype.mk_lt_mk.2 (by simp only [cond_false, cond_true]; linarith)
    · have h0 := t.2.1
      have h1 := t.2.2
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · refine Eq.trans ?_ (SquareEdgeChart.coe_clamp ?_).symm
        · change -(radius (GluedBigons.side b t).1 * (GluedBigons.side b t).2) =
            (2 * cond b ((1 + 2 * (t : ℝ)) / 8) ((5 + 2 * t) / 8) - 1) / 2
          rw [side_fst, side_snd]
          cases b <;> simp only [sgn, radius, cond_false, cond_true] <;> ring
        · cases b <;> constructor <;> simp only [cond_false, cond_true] <;> linarith
      · refine Eq.trans ?_ (SquareEdgeChart.coe_clamp (by norm_num)).symm
        change -1 + radius (GluedBigons.side b t).1 * (1 - ((GluedBigons.side b t).2 : ℝ) ^ 2) =
          (-1 - 1) / 2
        rw [side_snd]
        cases b <;> norm_num [sgn]
  lt := fun b c : Bool => c < b
  lt_irrefl := fun b : Bool => lt_irrefl b
  lt_trans := fun _ _ _ h h' => lt_trans (α := Bool) h' h
  lt_total := fun b c _ => by
    rcases lt_trichotomy (α := Bool) b c with h | h | h
    exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
  target_eq_of_lt _ _ _ := rfl

/-! ### Arcs carried by a map -/

section Arcs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝₀ : ModelWithCorners ℝ E H} {F F' : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [TopologicalSpace F'] [ChartedSpace H F'] {S : ArcMarkedSurface 𝓝₀ F}
  {S' : ArcMarkedSurface 𝓝₀ F'}

/-- Let `L` and `L'` have no closed component. If the arcs of `L'` are those of `L` carried by `g`,
all run backwards if `flip` is true, and the ends keep their states, then `g` carries the ribbons,
the cores and the stated ends of `L` to those of `L'`. -/
theorem image_of_arcs (g : F × Icc (-1 : ℝ) 1 → F' × Icc (-1 : ℝ) 1) (L : S.StatedTangle)
    (L' : S'.StatedTangle) [IsEmpty L.link.ι] [IsEmpty L'.link.ι] (e : L.κ ≃ L'.κ) (flip : Bool)
    (harc : ∀ a s t, L'.arc (e a) (s, cond flip (σ t) t, mid) = g (L.arc a (s, t, mid)))
    (hstate : ∀ a b, L'.state (e a) (xor flip b) = L.state a b) :
    L'.ribbon = g '' L.ribbon ∧ range L'.core = g '' range L.core ∧
      ∀ y v, L'.HasState y v ↔ ∃ x, L.HasState x v ∧ g x = y := by
  have harc' : ∀ a s t, L'.arc (e a) (s, t, mid) = g (L.arc a (s, cond flip (σ t) t, mid)) := by
    intro a s t
    rw [← harc]
    cases flip <;> simp
  have hend : ∀ b : Bool, cond flip (σ (cond b 1 0 : I)) (cond b 1 0) = cond (xor flip b) 1 0 := by
    intro b
    cases flip <;> cases b <;> simp
  refine ⟨?_, ?_, fun y v => ⟨?_, ?_⟩⟩
  · ext y
    constructor
    · rintro (⟨k, -⟩ | ⟨a, s, t, rfl⟩)
      · exact isEmptyElim k
      · obtain ⟨a, rfl⟩ := e.surjective a
        exact ⟨_, Or.inr ⟨a, s, _, rfl⟩, (harc' a _ t).symm⟩
    · rintro ⟨_, ⟨k, -⟩ | ⟨a, s, t, rfl⟩, rfl⟩
      · exact isEmptyElim k
      · exact Or.inr ⟨e a, s, _, harc a _ t⟩
  · ext y
    constructor
    · rintro ⟨⟨a, t⟩ | ⟨k, -⟩, rfl⟩
      · obtain ⟨a, rfl⟩ := e.surjective a
        exact ⟨_, ⟨Sum.inl (a, _), rfl⟩, (harc' a _ t).symm⟩
      · exact isEmptyElim k
    · rintro ⟨_, ⟨⟨a, t⟩ | ⟨k, -⟩, rfl⟩, rfl⟩
      · exact ⟨Sum.inl (e a, _), harc a _ t⟩
      · exact isEmptyElim k
  · rintro ⟨a, b, s, rfl, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective a
    refine ⟨_, ⟨a, xor flip b, s, rfl, ?_⟩, ?_⟩
    · rw [← hstate, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · rw [← hend]
      exact (harc' a _ _).symm
  · rintro ⟨_, ⟨a, b, s, rfl, rfl⟩, rfl⟩
    exact ⟨e a, xor flip b, s, by rw [← hend]; exact harc a _ _, hstate a b⟩

/-- A height order that goes up along the edge for `d = 1` and down for `d = -1`, in terms of the
order of the points of the edge. -/
theorem exists_edgeChart_iff [FiniteDimensional ℝ E] [IsManifold 𝓝₀ ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝₀.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {b : S.Edge} (d : ℤˣ)
    {x y : F} :
    (∃ T, S.IsEdgeChart o b T ∧ ∃ p q : SkeinCube, p.1.2.1 = -1 ∧ q.1.2.1 = -1 ∧
      ((d : ℤ) : ℝ) * p.1.1 < ((d : ℤ) : ℝ) * q.1.1 ∧ x = (T p).1 ∧ y = (T q).1) ↔
    (d = 1 ∧ S.EdgeLT o b x y) ∨ (d = -1 ∧ S.EdgeLT o b y x) := by
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  rcases Int.units_eq_one_or d with rfl | rfl
  · simp [h1, EdgeLT]
  · simp only [h1.symm, false_and, true_and, false_or, EdgeLT]
    refine exists_congr fun T => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨p, q, hp, hq, h, hx, hy⟩
      exact ⟨q, p, hq, hp, by simpa using h, hy, hx⟩
    · rintro ⟨q, p, hq, hp, h, hy, hx⟩
      exact ⟨p, q, hp, hq, by simpa using h, hx, hy⟩

end Arcs

/-! ### Changing heights -/

/-- The increasing map `z ↦ (z + k) / (1 + k z)` of `[-1, 1]` onto itself, for `|k| < 1`. -/
def slide (k z : ℝ) : ℝ := (z + k) / (1 + k * z)

theorem slide_pos {k z : ℝ} (hk : |k| < 1) (hz : z ∈ Icc (-1 : ℝ) 1) : 0 < 1 + k * z := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  nlinarith [hz.1, hz.2, mul_nonneg (by linarith [hz.1] : 0 ≤ 1 + z) (by linarith : 0 ≤ 1 + k),
    mul_nonneg (by linarith [hz.2] : 0 ≤ 1 - z) (by linarith : 0 ≤ 1 - k)]

theorem slide_slide {k z : ℝ} (hk : |k| < 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    slide (-k) (slide k z) = z := by
  have h := slide_pos hk hz
  have h2 : 0 < 1 - k ^ 2 := by
    have := abs_lt.1 hk
    nlinarith
  have h3 : (1 : ℝ) + -k * ((z + k) / (1 + k * z)) = (1 - k ^ 2) / (1 + k * z) := by
    field_simp
    ring
  have h4 : (z + k) / (1 + k * z) + -k = z * (1 - k ^ 2) / (1 + k * z) := by
    rw [div_add' _ _ _ h.ne']
    congr 1
    ring
  unfold slide
  rw [h3, h4, div_div_div_cancel_right₀ h.ne', mul_div_assoc, div_self h2.ne', mul_one]

theorem slide_lt_slide {k z z' : ℝ} (hk : |k| < 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hz' : z' ∈ Icc (-1 : ℝ) 1)
    (h : z < z') : slide k z < slide k z' := by
  have h2 : 0 < 1 - k ^ 2 := by
    have := abs_lt.1 hk
    nlinarith
  rw [slide, slide, div_lt_div_iff₀ (slide_pos hk hz) (slide_pos hk hz')]
  nlinarith [mul_pos (sub_pos.2 h) h2]

theorem slide_one {k : ℝ} (hk : |k| < 1) : slide k 1 = 1 ∧ slide k (-1) = -1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  constructor
  · rw [slide, mul_one, div_self (by linarith)]
  · rw [slide, div_eq_iff (by linarith)]
    ring

theorem slide_mem {k z : ℝ} (hk : |k| < 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    slide k z ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := slide_one hk
  constructor
  · rcases hz.1.eq_or_lt with h | h
    · rw [← h, h2]
    · exact h2 ▸ (slide_lt_slide hk ⟨le_rfl, by norm_num⟩ hz h).le
  · rcases hz.2.eq_or_lt with h | h
    · rw [h, h1]
    · exact h1 ▸ (slide_lt_slide hk hz ⟨by norm_num, le_rfl⟩ h).le

theorem abs_slide_lt {k z : ℝ} (hk : |k| < 1) (hz : |z| < 1) : |slide k z| < 1 := by
  obtain ⟨h1, h2⟩ := slide_one hk
  obtain ⟨h3, h4⟩ := abs_lt.1 hz
  refine abs_lt.2 ⟨?_, ?_⟩
  · exact h2 ▸ slide_lt_slide hk ⟨le_rfl, by norm_num⟩ ⟨h3.le, h4.le⟩ h3
  · exact h1 ▸ slide_lt_slide hk ⟨h3.le, h4.le⟩ ⟨by norm_num, le_rfl⟩ h4

/-- The change of heights over a surface that slides the heights over the point `w` by `k w`. -/
def slideHomeo {F : Type*} [TopologicalSpace F] (k : C(F, ℝ)) (hk : ∀ w, |k w| < 1) :
    F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1 where
  toFun x := (x.1, ⟨slide (k x.1) x.2, slide_mem (hk x.1) x.2.2⟩)
  invFun x := (x.1, ⟨slide (-k x.1) x.2, slide_mem (by rw [abs_neg]; exact hk x.1) x.2.2⟩)
  left_inv x := Prod.ext rfl (Subtype.ext (slide_slide (hk x.1) x.2.2))
  right_inv x := Prod.ext rfl (Subtype.ext (by
    have h := slide_slide (k := -k x.1) (by rw [abs_neg]; exact hk x.1) x.2.2
    rwa [neg_neg] at h))
  continuous_toFun := continuous_fst.prodMk (Continuous.subtype_mk (Continuous.div
    (f := fun x : F × Icc (-1 : ℝ) 1 => (x.2 : ℝ) + k x.1)
    (g := fun x : F × Icc (-1 : ℝ) 1 => 1 + k x.1 * x.2) (by fun_prop) (by fun_prop)
    fun x => (slide_pos (hk x.1) x.2.2).ne') _)
  continuous_invFun := continuous_fst.prodMk (Continuous.subtype_mk (Continuous.div
    (f := fun x : F × Icc (-1 : ℝ) 1 => (x.2 : ℝ) + -k x.1)
    (g := fun x : F × Icc (-1 : ℝ) 1 => 1 + -k x.1 * x.2) (by fun_prop) (by fun_prop)
    fun x => (slide_pos (k := -k x.1) (by rw [abs_neg]; exact hk x.1) x.2.2).ne') _)

/-! ### Pairs of strands -/

/-- The heights of two strands: that of the strand `a` at the time `t` and the framing parameter `s`
is `toFun a (t, s)`. -/
structure Heights where
  /-- The heights. -/
  toFun : Bool → I × I → ℝ
  continuous : ∀ a, Continuous (toFun a)
  strictMono : ∀ a t, StrictMono fun s => toFun a (t, s)
  abs_lt : ∀ a p, |toFun a p| < 1

/-- The thickened strand `a`, over `x = -1/2` or `x = 1/2`. -/
def pairArc (h : Heights) (a : Bool) : C(I × I × I, Square × Icc (-1 : ℝ) 1) where
  toFun p := ((⟨strandX a p, (strandX_mem a p).1.le, (strandX_mem a p).2.le⟩,
    ⟨strandY p, strandY_mem p⟩), ⟨h.toFun a (p.2.1, p.1), abs_le.1 (h.abs_lt a (p.2.1, p.1)).le⟩)
  continuous_toFun := by
    refine ((Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)).prodMk
      (Continuous.subtype_mk ((h.continuous a).comp (by fun_prop)) _)
    · unfold strandX; fun_prop
    · unfold strandY; fun_prop

theorem pairArc_injective (h : Heights) :
    Injective fun p : Bool × (I × I × I) => pairArc h p.1 p.2 := by
  rintro ⟨a, s, t, u⟩ ⟨a', s', t', u'⟩ he
  have hx : strandX a (s, t, u) = strandX a' (s', t', u') :=
    congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.1.1 : ℝ)) he
  have hy : strandY (s, t, u) = strandY (s', t', u') :=
    congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.1.2 : ℝ)) he
  have hz : h.toFun a (t, s) = h.toFun a' (t', s') :=
    congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) he
  have := unitInterval.nonneg u; have := unitInterval.le_one u
  have := unitInterval.nonneg u'; have := unitInterval.le_one u'
  obtain rfl : a = a' := by
    cases a <;> cases a' <;> simp only [strandX, centre, cond_false, cond_true] at hx <;>
      first | rfl | (exfalso; linarith)
  simp only [strandX, strandY] at hx hy
  obtain rfl : u = u' := Subtype.ext (by linarith)
  obtain rfl : t = t' := Subtype.ext (by linarith)
  obtain rfl : s = s' := (h.strictMono a t).injective hz
  rfl

/-- The end `e` of the strand `a` lies on the edge `e`. -/
theorem pairArc_end (h : Heights) (a e : Bool) (s : I) :
    (pairArc h a (s, cond e 1 0, mid)).1 = GluedBigons.side e (endParam (xor a e)) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change strandX a _ = sgn e * (2 * (endParam (xor a e) : ℝ) - 1)
    cases a <;> cases e <;> norm_num [strandX, centre, mid, sgn, endParam]
  · change strandY _ = -sgn e
    cases e <;> norm_num [strandY, sgn]

theorem pairArc_mem (h : Heights) (a : Bool) (y : I × I × I) (h0 : 0 < y.2.1) (h1 : y.2.1 < 1) :
    (-1 < strandX a y ∧ strandX a y < 1) ∧ (-1 < strandY y ∧ strandY y < 1) ∧
      (-1 < h.toFun a (y.2.1, y.1) ∧ h.toFun a (y.2.1, y.1) < 1) := by
  have h0' : (0 : ℝ) < y.2.1 := h0
  have h1' : (y.2.1 : ℝ) < 1 := h1
  refine ⟨strandX_mem a y, ?_, abs_lt.1 (h.abs_lt a _)⟩
  unfold strandY
  constructor <;> linarith

/-- Two vertical strands in the square bigon, from the left edge to the right edge, at the given
heights. -/
def pair (h : Heights) (hh : ∀ e s s', h.toFun false (cond e 1 0, FramedLink.band s) ≠
    h.toFun true (cond e 1 0, FramedLink.band s')) : bigon.Tangle where
  link := FramedLink.empty _
  κ := Bool
  arc := pairArc h
  injective := pairArc_injective h
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem a y h0 h1 := by
    rw [ModelWithCorners.interior_prod, mem_prod, ModelWithCorners.interior_prod, mem_prod,
      mem_interior_Icc_iff, mem_interior_Icc_iff, mem_interior_Icc_iff]
    obtain ⟨hx, hy, hz⟩ := pairArc_mem h a y h0 h1
    exact ⟨⟨hx, hy⟩, hz⟩
  end_mem a e s := ⟨⟨e, _, (pairArc_end h a e s).symm⟩, h.abs_lt a _⟩
  end_vertical _ _ _ := rfl
  end_up a _ := h.strictMono a _
  heights_ne a e a' e' b hne hb hb' := by
    obtain ⟨t, ht⟩ := hb
    obtain ⟨t', ht'⟩ := hb'
    have he : e = e' := (congrArg Prod.fst (bigon.injective (a₁ := (b, t)) (a₂ := (e, _))
      (ht.trans (pairArc_end h a e mid)))).symm.trans (congrArg Prod.fst
        (bigon.injective (a₁ := (b, t')) (a₂ := (e', _)) (ht'.trans (pairArc_end h a' e' mid))))
    subst he
    intro s s' hz
    have hz : h.toFun a (cond e 1 0, FramedLink.band s) =
        h.toFun a' (cond e 1 0, FramedLink.band s') :=
      congrArg (fun q : Icc (-1 : ℝ) 1 => (q : ℝ)) hz
    cases a <;> cases a'
    · exact hne rfl
    · exact hh e s s' hz
    · exact hh e s' s hz.symm
    · exact hne rfl

/-- The place on the edge of the monogon of the end `e` of the strand `a`. -/
def capParam (a e : Bool) : I :=
  ⟨1 / 2 - radius (centre a) * cond e 1 (-1), by
    cases a <;> cases e <;> norm_num [radius, centre]⟩

theorem foldMap_pairArc_end (h : Heights) (a e : Bool) (s : I) :
    foldMap (pairArc h a (s, cond e 1 0, mid)).1 = surface.edge () (capParam a e) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change -(radius (strandX a _) * strandY _) = ((clamp ((2 * (capParam a e : ℝ) - 1) / 2) :
      Icc (-1 : ℝ) 1) : ℝ)
    rw [SquareEdgeChart.coe_clamp]
    · cases a <;> cases e <;> norm_num [strandX, strandY, centre, mid, capParam, radius]
    · cases a <;> cases e <;> norm_num [centre, capParam, radius]
  · change -1 + radius (strandX a _) * (1 - strandY _ ^ 2) = ((clamp ((-1 - 1) / 2) :
      Icc (-1 : ℝ) 1) : ℝ)
    rw [SquareEdgeChart.coe_clamp (by norm_num)]
    cases e <;> norm_num [strandY]

/-- Two arcs of the square monogon with both ends on its edge, one inside the other, at the given
heights: the two strands of the bigon, folded. -/
def caps (h : Heights) (hh : ∀ a e a' e', (a, e) ≠ (a', e') → ∀ s s',
    h.toFun a (cond e 1 0, FramedLink.band s) ≠ h.toFun a' (cond e' 1 0, FramedLink.band s')) :
    surface.Tangle where
  link := FramedLink.empty _
  κ := Bool
  arc a := (foldMap.prodMap (.id _)).comp (pairArc h a)
  injective := (foldMap_injective.prodMap injective_id).comp (pairArc_injective h)
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem a y h0 h1 := by
    rw [ModelWithCorners.interior_prod, mem_prod, ModelWithCorners.interior_prod, mem_prod,
      mem_interior_Icc_iff, mem_interior_Icc_iff, mem_interior_Icc_iff]
    obtain ⟨hx, hy, hz⟩ := pairArc_mem h a y h0 h1
    obtain ⟨hr, hr'⟩ := radius_mem ⟨hx.1.le, hx.2.le⟩
    refine ⟨⟨?_, ?_⟩, hz⟩
    · change -1 < -(radius (strandX a y) * strandY y) ∧ -(radius (strandX a y) * strandY y) < 1
      constructor <;> nlinarith
    · change -1 < -1 + radius (strandX a y) * (1 - strandY y ^ 2) ∧
        -1 + radius (strandX a y) * (1 - strandY y ^ 2) < 1
      have h2 : 0 < 1 - strandY y ^ 2 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (strandY y)]
  end_mem a e s := ⟨⟨(), _, (foldMap_pairArc_end h a e s).symm⟩, h.abs_lt a _⟩
  end_vertical _ _ _ := rfl
  end_up a _ := h.strictMono a _
  heights_ne a e a' e' b hne _ _ s s' hz := hh a e a' e' hne s s'
    (congrArg (fun q : Icc (-1 : ℝ) 1 => (q : ℝ)) hz)


/-! ### Levels -/

/-- The strand over `x = -1/2` is higher than the other one if `left` is true, and lower if it is
false. -/
def level (left : Bool) : Heights where
  toFun a p := cond (xor a left) (1 / 32) (-1 / 32) + ((p.2 : ℝ) - 1 / 2) / 32
  continuous a := by fun_prop
  strictMono a t s s' h := by
    have h' : (s : ℝ) < s' := h
    change _ + ((s : ℝ) - 1 / 2) / 32 < _ + ((s' : ℝ) - 1 / 2) / 32
    linarith
  abs_lt a p := by
    have := p.2.2.1
    have := p.2.2.2
    cases a <;> cases left <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true,
      cond_false, cond_true] <;> exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The point of the core of the strand `a` at the time `t`. -/
def place (a : Bool) (t : I) : Square :=
  (⟨centre a, by cases a <;> norm_num [centre]⟩,
    ⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩)

theorem continuous_place (a : Bool) : Continuous (place a) := by
  unfold place
  fun_prop

theorem pairArc_fst (h : Heights) (a : Bool) (s t : I) : (pairArc h a (s, t, mid)).1 = place a t :=
  Prod.ext (Subtype.ext (by
    change centre a + ((mid : ℝ) - 1 / 2) / 4 = centre a
    norm_num [mid])) rfl

/-- The half-turn exchanges the two strands. -/
theorem turn_pairArc (left a : Bool) (s t : I) :
    (turn (pairArc (level left) a (s, t, mid)).1, (pairArc (level left) a (s, t, mid)).2) =
      pairArc (level !left) (!a) (s, σ t, mid) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change turn _ = _
    rw [pairArc_fst, pairArc_fst]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change -centre a = centre (!a)
      cases a <;> norm_num [centre]
    · change -(2 * (t : ℝ) - 1) = 2 * (1 - (t : ℝ)) - 1
      ring
  · cases a <;> cases left <;> rfl

/-- The heights `h`, slid by `k` at each point of the surface under the strands. -/
def Heights.slid (h : Heights) (k : C(Square, ℝ)) (hk : ∀ w, |k w| < 1) : Heights where
  toFun a p := slide (k (place a p.1)) (h.toFun a p)
  continuous a := by
    have h1 : Continuous fun p : I × I => k (place a p.1) :=
      k.continuous.comp ((continuous_place a).comp continuous_fst)
    exact (h.continuous a |>.add h1).div (continuous_const.add (h1.mul (h.continuous a))) fun p =>
      (slide_pos (hk _) (abs_le.1 (h.abs_lt a p).le)).ne'
  strictMono a t s s' hs := slide_lt_slide (hk _) (abs_le.1 (h.abs_lt a _).le)
    (abs_le.1 (h.abs_lt a _).le) (h.strictMono a t hs)
  abs_lt a p := abs_slide_lt (hk _) (h.abs_lt a p)

/-- The change of heights carries strands to strands. -/
theorem slideHomeo_pairArc (h : Heights) (k : C(Square, ℝ)) (hk : ∀ w, |k w| < 1) (a : Bool)
    (s t : I) :
    slideHomeo k hk (pairArc h a (s, t, mid)) = pairArc (h.slid k hk) a (s, t, mid) :=
  Prod.ext rfl (Subtype.ext (by
    change slide (k (pairArc h a (s, t, mid)).1) _ = slide (k (place a t)) _
    rw [pairArc_fst]
    rfl))

/-- The change of heights that lifts the left half of the square and lowers the right half. -/
def tilt : C(Square, ℝ) := ⟨fun w => -(4 / 5 * w.1), by fun_prop⟩

theorem abs_tilt_lt (w : Square) : |tilt w| < 1 := by
  have h1 := w.1.2.1
  have h2 := w.1.2.2
  exact abs_lt.2 ⟨by change -1 < -(4 / 5 * (w.1 : ℝ)); linarith,
    by change -(4 / 5 * (w.1 : ℝ)) < 1; linarith⟩

/-! ### The order on the edges -/

/-- The edge charts of the bigon: that of the lower side, and the same chart turned. -/
def edgeChart (b : Bool) : C(SkeinCube, ThickenedSquare) :=
  cond b ((turn.prodMap (.id _)).comp chart) chart

theorem chart_mem_side (p : SkeinCube) (hp : p.1.2.1 = -1) :
    ∃ t : I, GluedBigons.side false t = (chart p).1 ∧ (t : ℝ) = (p.1.1 / 2 + 1) / 2 := by
  have h4 := p.2.1.1
  have h5 := p.2.2.1
  simp only [Prod.fst_neg, Prod.fst_one] at h4 h5
  refine ⟨⟨(p.1.1 / 2 + 1) / 2, by linarith, by linarith⟩,
    Prod.ext (Subtype.ext ?_) (Subtype.ext ?_), rfl⟩
  · rw [(chart_coord p).1, side_fst]
    simp only [sgn, cond_false]
    ring
  · rw [(chart_coord p).2.1, hp, side_snd]
    norm_num [sgn]

theorem isEdgeChart_edgeChart (b : Bool) : bigon.IsEdgeChart squareOrientation b (edgeChart b) := by
  obtain ⟨h1, h2, h3⟩ := isEdgeChart
  cases b
  · exact ⟨h1, h2, fun p q => ⟨(h3 p q).1, (h3 p q).2.1, (h3 p q).2.2.1, fun h =>
      (chart_mem_side p h).imp fun _ h => h.1⟩⟩
  · refine ⟨(isEmbedding_turn.prodMap IsEmbedding.id).comp h1, turn_comp_mem h2, fun p q =>
      ⟨(h3 p q).1, fun h h' => congrArg turn ((h3 p q).2.1 h h'), ?_, fun h => ?_⟩⟩
    · refine Iff.trans ?_ (h3 p q).2.2.1
      change turn (chart p).1 ∈ _ ↔ _
      rw [SquareEdgeChart.mem_boundary, SquareEdgeChart.mem_boundary]
      change ((-((chart p).1.2 : ℝ) = -1 ∨ -((chart p).1.2 : ℝ) = 1) ∨
        -((chart p).1.1 : ℝ) = -1 ∨ -((chart p).1.1 : ℝ) = 1) ↔ _
      rw [neg_inj, neg_inj, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, or_comm (a := _ = (1 : ℝ)),
        or_comm (a := _ = (1 : ℝ))]
    · obtain ⟨t, ht, -⟩ := chart_mem_side p h
      exact ⟨t, (turn_side false t).symm.trans (congrArg turn ht)⟩

/-- The corners of the lower front edge of the cube. -/
def corner (c : Bool) : SkeinCube :=
  ⟨(cond c 1 (-1), -1, 0), by cases c <;> norm_num [Prod.le_def]⟩

theorem edgeChart_corner (b c : Bool) :
    (edgeChart b (corner c)).1 = GluedBigons.side b (endParam c) := by
  obtain ⟨t, ht, ht'⟩ := chart_mem_side (corner c) rfl
  obtain rfl : t = endParam c :=
    Subtype.ext (ht'.trans (by cases c <;> norm_num [corner, endParam]))
  cases b
  · exact ht.symm
  · exact (congrArg turn ht.symm).trans (turn_side false _)

/-- Over each edge of the bigon the boundary orientation runs from one strand to the other. -/
theorem edgeLT_side (b : Bool) : bigon.EdgeLT squareOrientation b
    (GluedBigons.side b (endParam false)) (GluedBigons.side b (endParam true)) :=
  ⟨edgeChart b, isEdgeChart_edgeChart b, corner false, corner true, rfl, rfl,
    by norm_num [corner], (edgeChart_corner b false).symm, (edgeChart_corner b true).symm⟩

theorem edgeLT_side_iff (b c c' : Bool) : bigon.EdgeLT squareOrientation b
    (GluedBigons.side b (endParam c)) (GluedBigons.side b (endParam c')) ↔
      c = false ∧ c' = true := by
  have h := SkeinFrame.not_edgeLT_and_edgeLT squareOrientation bigon b
  have h1 := edgeLT_side b
  cases c <;> cases c'
  · exact iff_of_false (fun h' => h _ _ ⟨h', h'⟩) (by simp)
  · exact iff_of_true h1 ⟨rfl, rfl⟩
  · exact iff_of_false (fun h' => h _ _ ⟨h', h1⟩) (by simp)
  · exact iff_of_false (fun h' => h _ _ ⟨h', h'⟩) (by simp)

/-! ### Ordered pairs of strands -/

/-- The strand `a` is above the middle of the thickened surface and the other one is below it. -/
def Heights.Upper (h : Heights) (a : Bool) : Prop :=
  (∀ p, 0 < h.toFun a p) ∧ ∀ p, h.toFun (!a) p < 0

theorem Heights.Upper.ne {h : Heights} {a : Bool} (ha : h.Upper a) (e : Bool) (s s' : I) :
    h.toFun false (cond e 1 0, FramedLink.band s) ≠
      h.toFun true (cond e 1 0, FramedLink.band s') := by
  cases a
  · exact ((ha.2 _).trans (ha.1 _)).ne'
  · exact ((ha.2 _).trans (ha.1 _)).ne

theorem ordered_pair_iff_forall (h : Heights) (hh : ∀ e s s', h.toFun false
    (cond e 1 0, FramedLink.band s) ≠ h.toFun true (cond e 1 0, FramedLink.band s')) (e : Bool)
    (d : ℤˣ) :
    (∀ x ∈ (pair h hh).ends, ∀ y ∈ (pair h hh).ends, x.1 ∈ range (bigon.edge e) →
      y.1 ∈ range (bigon.edge e) → (x.2 : ℝ) < y.2 →
        ∃ T, bigon.IsEdgeChart squareOrientation e T ∧ ∃ p q : SkeinCube, p.1.2.1 = -1 ∧
          q.1.2.1 = -1 ∧ ((d : ℤ) : ℝ) * p.1.1 < ((d : ℤ) : ℝ) * q.1.1 ∧ x.1 = (T p).1 ∧
            y.1 = (T q).1) ↔ ∀ c c' : Bool,
      h.toFun c (cond e 1 0, mid) < h.toFun c' (cond e 1 0, mid) →
        (d = 1 ∧ xor c e = false ∧ xor c' e = true) ∨
        (d = -1 ∧ xor c' e = false ∧ xor c e = true) := by
  have key : ∀ c c' : Bool, bigon.EdgeLT squareOrientation e (pairArc h c (mid, cond e 1 0, mid)).1
      (pairArc h c' (mid, cond e 1 0, mid)).1 ↔ xor c e = false ∧ xor c' e = true := by
    intro c c'
    rw [pairArc_end, pairArc_end]
    exact edgeLT_side_iff e _ _
  refine Iff.trans (forall₂_congr fun _ _ => forall₂_congr fun _ _ => forall₃_congr fun _ _ _ =>
    exists_edgeChart_iff d) ?_
  constructor
  · intro H c c' hlt
    exact (H _ ⟨c, e, rfl⟩ _ ⟨c', e, rfl⟩ ⟨_, (pairArc_end h c e mid).symm⟩
      ⟨_, (pairArc_end h c' e mid).symm⟩ hlt).imp (fun h => ⟨h.1, (key _ _).1 h.2⟩)
        fun h => ⟨h.1, (key _ _).1 h.2⟩
  · rintro H x ⟨c, b, rfl⟩ y ⟨c', b', rfl⟩ ⟨t, ht⟩ ⟨t', ht'⟩ hxy
    obtain rfl : e = b := congrArg Prod.fst (bigon.injective (a₁ := (e, t)) (a₂ := (b, _))
      (ht.trans (pairArc_end h c b mid)))
    obtain rfl : e = b' := congrArg Prod.fst (bigon.injective (a₁ := (e, t')) (a₂ := (b', _))
      (ht'.trans (pairArc_end h c' b' mid)))
    exact (H c c' hxy).imp (fun h => ⟨h.1, (key _ _).2 h.2⟩) fun h => ⟨h.1, (key _ _).2 h.2⟩

/-- Over the edge `e` the heights of a pair of strands go up along the boundary orientation if the
higher strand comes last there, and against it if it comes first. -/
theorem ordered_pair_iff {h : Heights} {a : Bool} (ha : h.Upper a) (e : Bool) (d : ℤˣ) :
    (∀ x ∈ (pair h ha.ne).ends, ∀ y ∈ (pair h ha.ne).ends, x.1 ∈ range (bigon.edge e) →
      y.1 ∈ range (bigon.edge e) → (x.2 : ℝ) < y.2 →
        ∃ T, bigon.IsEdgeChart squareOrientation e T ∧ ∃ p q : SkeinCube, p.1.2.1 = -1 ∧
          q.1.2.1 = -1 ∧ ((d : ℤ) : ℝ) * p.1.1 < ((d : ℤ) : ℝ) * q.1.1 ∧ x.1 = (T p).1 ∧
            y.1 = (T q).1) ↔ d = cond (xor a e) 1 (-1) := by
  have hlt : h.toFun (!a) (cond e 1 0, mid) < h.toFun a (cond e 1 0, mid) := (ha.2 _).trans (ha.1 _)
  rw [ordered_pair_iff_forall]
  constructor
  · intro H
    have := H _ _ hlt
    revert this
    cases a <;> cases e <;> simp
  · rintro rfl c c' hcc
    have hc : c = !a ∧ c' = a := by
      cases a <;> cases c <;> cases c' <;>
        first | exact ⟨rfl, rfl⟩ | exact absurd hcc (lt_irrefl _) | exact absurd hcc hlt.not_gt
    obtain ⟨rfl, rfl⟩ := hc
    cases c' <;> cases e <;> simp

theorem upper_level (left : Bool) : (level left).Upper (!left) := by
  constructor <;> intro p
  · have := p.2.2.1
    have := p.2.2.2
    change 0 < cond (xor (!left) left) (1 / 32) (-1 / 32) + ((p.2 : ℝ) - 1 / 2) / 32
    rw [Bool.not_xor_self, cond_true]
    linarith
  · have := p.2.2.1
    have := p.2.2.2
    change cond (xor (!!left) left) (1 / 32) (-1 / 32) + ((p.2 : ℝ) - 1 / 2) / 32 < 0
    rw [Bool.not_not, Bool.xor_self, cond_false]
    linarith

/-- Sliding by `tilt` puts the strand over `x = -1/2` above the other one. -/
theorem upper_slid (left : Bool) : ((level left).slid tilt abs_tilt_lt).Upper false := by
  have hlev : ∀ a p, |(level left).toFun a p| ≤ 3 / 64 := by
    intro a p
    have := p.2.2.1
    have := p.2.2.2
    change |cond (xor a left) (1 / 32) (-1 / 32) + ((p.2 : ℝ) - 1 / 2) / 32| ≤ _
    cases xor a left <;> rw [abs_le] <;> constructor <;>
      simp only [cond_false, cond_true] <;> linarith
  constructor <;> intro p
  · obtain ⟨h1, h2⟩ := abs_le.1 (hlev false p)
    have h3 : tilt (place false p.1) = 2 / 5 := by
      change -(4 / 5 * (-1 / 2 : ℝ)) = 2 / 5
      norm_num
    change 0 < slide (tilt (place false p.1)) ((level left).toFun false p)
    rw [h3]
    exact div_pos (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := abs_le.1 (hlev true p)
    have h3 : tilt (place true p.1) = -(2 / 5) := by
      change -(4 / 5 * (1 / 2 : ℝ)) = -(2 / 5)
      norm_num
    change slide (tilt (place true p.1)) ((level left).toFun true p) < 0
    rw [h3]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- The bigon with two vertical strands, with the state `ν a e` at the end `e` of the strand `a`.
The strand over `x = -1/2` is the higher one if `left` is true. -/
def strands (left : Bool) (ν : Bool → Bool → ℤˣ) : bigon.StatedTangle :=
  ⟨pair (level left) (upper_level left).ne, ν⟩

/-- The two strands after a half-turn, with the strand over `x = -1/2` lifted above the other one.
-/
def turned (left : Bool) (ν : Bool → Bool → ℤˣ) : bigon.StatedTangle :=
  ⟨pair ((level !left).slid tilt abs_tilt_lt) (upper_slid _).ne, fun a e => ν (!a) (!e)⟩

/-- The change of heights by `tilt`. -/
def tiltHomeo : ThickenedSquare ≃ₜ ThickenedSquare := slideHomeo tilt abs_tilt_lt

theorem tiltHomeo_lt (x y : ThickenedSquare) (hxy : x.1 = y.1) (h : (x.2 : ℝ) < y.2) :
    ((tiltHomeo x).2 : ℝ) < (tiltHomeo y).2 := by
  change slide (tilt x.1) x.2 < slide (tilt y.1) y.2
  rw [hxy]
  exact slide_lt_slide (abs_tilt_lt _) x.2.2 y.2.2 h

/-- The half-turn carries the two strands to the turned ones, up to a change of heights. -/
theorem image_turned (left : Bool) (ν : Bool → Bool → ℤˣ) :
    (turned left ν).ribbon = (fun x => tiltHomeo (turn x.1, x.2)) '' (strands left ν).ribbon ∧
    range (turned left ν).core =
        (fun x => tiltHomeo (turn x.1, x.2)) '' range (strands left ν).core ∧
    ∀ y v, (turned left ν).HasState y v ↔
      ∃ x, (strands left ν).HasState x v ∧ tiltHomeo (turn x.1, x.2) = y := by
  have h1 : IsEmpty (strands left ν).link.ι := inferInstanceAs (IsEmpty Empty)
  have h2 : IsEmpty (turned left ν).link.ι := inferInstanceAs (IsEmpty Empty)
  refine image_of_arcs (fun x => tiltHomeo (turn x.1, x.2)) _ _ Equiv.boolNot true
    (fun (a : Bool) s t => ?_) fun (a : Bool) b => ?_
  · change pairArc ((level !left).slid tilt abs_tilt_lt) (!a) (s, σ t, mid) =
      slideHomeo tilt abs_tilt_lt (turn (pairArc (level left) a (s, t, mid)).1,
        (pairArc (level left) a (s, t, mid)).2)
    rw [turn_pairArc, slideHomeo_pairArc]
  · change ν (!!a) (!(xor true b)) = ν a b
    simp

/-! ### The caps in the monogon -/

/-- The heights of the strands after folding, slid by `tilt`. -/
def capHeights (left : Bool) : Heights :=
  (level left).slid (tilt.comp foldMap) fun w => abs_tilt_lt (foldMap w)

/-- The place of the end `e` of the strand `a` in the order of the heights of `capHeights`. It is
also its place on the edge of the monogon, counted from right to left. -/
def capRank (a e : Bool) : ℕ := cond e (cond a 3 2) (cond a 0 1)

theorem capHeights_mem (left a e : Bool) (s : I) :
    ((capRank a e : ℝ) - 2) / 5 < (capHeights left).toFun a (cond e 1 0, s) ∧
      (capHeights left).toFun a (cond e 1 0, s) < ((capRank a e : ℝ) - 1) / 5 := by
  have h0 := s.2.1
  have h1 := s.2.2
  have hk : tilt (foldMap (place a (cond e 1 0))) = cond e 1 (-1) * cond a (1 / 4) (3 / 20) := by
    change -(4 / 5 * -(radius (centre a) * (2 * ((cond e 1 0 : I) : ℝ) - 1))) = _
    cases a <;> cases e <;> norm_num [radius, centre]
  have hz : (level left).toFun a (cond e 1 0, s) =
      cond (xor a left) (1 / 32) (-1 / 32) + ((s : ℝ) - 1 / 2) / 32 := rfl
  change _ < slide (tilt (foldMap (place a (cond e 1 0)))) ((level left).toFun a (cond e 1 0, s)) ∧
    slide (tilt (foldMap (place a (cond e 1 0)))) ((level left).toFun a (cond e 1 0, s)) < _
  rw [hk, hz, slide]
  cases a <;> cases e <;> cases left <;> simp only [cond_false, cond_true, capRank, Bool.xor_false,
    Bool.xor_true, Bool.not_false, Bool.not_true] <;>
    (rw [lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]; push_cast; constructor <;> linarith)

theorem capHeights_lt (left : Bool) {a e a' e' : Bool} (h : capRank a e < capRank a' e')
    (s s' : I) :
    (capHeights left).toFun a (cond e 1 0, s) < (capHeights left).toFun a' (cond e' 1 0, s') := by
  have h' : (capRank a e : ℝ) + 1 ≤ capRank a' e' := by exact_mod_cast h
  linarith [(capHeights_mem left a e s).2, (capHeights_mem left a' e' s').1]

theorem capRank_injective {a e a' e' : Bool} (h : capRank a e = capRank a' e') :
    (a, e) = (a', e') := by
  cases a <;> cases e <;> cases a' <;> cases e' <;> simp_all [capRank]

theorem capHeights_ne (left a e a' e' : Bool) (hne : (a, e) ≠ (a', e')) (s s' : I) :
    (capHeights left).toFun a (cond e 1 0, FramedLink.band s) ≠
      (capHeights left).toFun a' (cond e' 1 0, FramedLink.band s') := by
  rcases lt_trichotomy (capRank a e) (capRank a' e') with h | h | h
  · exact (capHeights_lt left h _ _).ne
  · exact absurd (capRank_injective h) hne
  · exact (capHeights_lt left h _ _).ne'

/-- The two strands folded into the monogon, with the heights changed by `tilt`. -/
def folded (left : Bool) (ν : Bool → Bool → ℤˣ) : surface.StatedTangle :=
  ⟨caps (capHeights left) (capHeights_ne left), ν⟩

/-- The heights of the four ends go up against the boundary orientation of the monogon. -/
theorem edgeLT_folded {left : Bool} {ν : Bool → Bool → ℤˣ} {x y : ThickenedSquare}
    (hx : x ∈ (folded left ν).ends) (hy : y ∈ (folded left ν).ends) (h : (x.2 : ℝ) < y.2) :
    surface.EdgeLT squareOrientation () y.1 x.1 := by
  obtain ⟨(a : Bool), e, rfl⟩ := hx
  obtain ⟨(a' : Bool), e', rfl⟩ := hy
  have hr : capRank a e < capRank a' e' := by
    rcases lt_trichotomy (capRank a e) (capRank a' e') with hr | hr | hr
    · exact hr
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (capRank_injective hr)
      exact absurd h (lt_irrefl _)
    · exact absurd h (capHeights_lt left hr _ _).not_gt
  change surface.EdgeLT squareOrientation ()
    (foldMap (pairArc (capHeights left) a' (mid, cond e' 1 0, mid)).1)
    (foldMap (pairArc (capHeights left) a (mid, cond e 1 0, mid)).1)
  rw [foldMap_pairArc_end, foldMap_pairArc_end,
    SkeinFrame.edgeLT_iff_lt _ _ _ isEdgeChart SquareEdgeChart.chart_bottomEdge]
  change (capParam a' e' : ℝ) < capParam a e
  revert hr
  cases a <;> cases e <;> cases a' <;> cases e' <;> norm_num [capRank, capParam, radius, centre]

/-- Folding carries the two strands to the folded ones, up to a change of heights. -/
theorem image_folded (left : Bool) (ν : Bool → Bool → ℤˣ) :
    (folded left ν).ribbon = (fun x => tiltHomeo (foldMap x.1, x.2)) '' (strands left ν).ribbon ∧
    range (folded left ν).core =
      (fun x => tiltHomeo (foldMap x.1, x.2)) '' range (strands left ν).core ∧
    ∀ y v, (folded left ν).HasState y v ↔
      ∃ x, (strands left ν).HasState x v ∧ tiltHomeo (foldMap x.1, x.2) = y := by
  have h1 : IsEmpty (strands left ν).link.ι := inferInstanceAs (IsEmpty Empty)
  have h2 : IsEmpty (folded left ν).link.ι := inferInstanceAs (IsEmpty Empty)
  refine image_of_arcs (fun x => tiltHomeo (foldMap x.1, x.2)) _ _ (Equiv.refl Bool) false
    (fun (a : Bool) s t => ?_) fun (a : Bool) b => ?_
  · change foldMap.prodMap (.id _) (pairArc (capHeights left) a (s, t, mid)) =
      foldMap.prodMap (.id _)
      (slideHomeo (tilt.comp foldMap) (fun w => abs_tilt_lt (foldMap w))
        (pairArc (level left) a (s, t, mid)))
    rw [slideHomeo_pairArc]
    rfl
  · cases b <;> rfl

end ComplementaryLemmas.StatedDiagram
