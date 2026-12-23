/-
A single edge with half twists, as a clasper diagram.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.SquareFlip
import Canon.Topology.Knot.Clasper.Category

/-!
# The twisted edge

An edge which runs from the top to the bottom side of the cube and turns by `k` half turns on its
way is a clasper diagram without constituents.  Two such diagrams are not equivalent if the numbers
of their half turns differ by an odd number.

## Main definitions

* `ComplementaryLemmas.TwistedEdge.diagram k`: the edge with `k` half twists.

## Main results

* `ComplementaryLemmas.TwistedEdge.not_equivalent`: the parity of the number of half twists is an
  invariant.
-/

noncomputable section

open Set unitInterval ClasperDiagram
open scoped Manifold ContDiff

namespace ComplementaryLemmas.TwistedEdge

/-- How far the edge has turned at the parameter `s`. -/
def angle (k : ℤ) (s : ℝ) : ℝ := k * Real.pi * heightStep s

/-- The map of the plane which turns a segment by `k` half turns while it sinks. -/
def turned (k : ℤ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (q.2 - 1 / 2) / 2 * Real.cos (angle k q.1),
    1 / 2 + (q.2 - 1 / 2) / 2 * Real.sin (angle k q.1), 1 - q.1)

/-- The turning segment is smooth. -/
theorem contDiff_turned (k : ℤ) : ContDiff ℝ ∞ (turned k) := by
  have h := contDiff_heightStep
  unfold turned angle
  fun_prop

/-- The turning segment is immersed. -/
theorem fderiv_turned_injective (k : ℤ) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (turned k) q) := by
  have hd : DifferentiableAt ℝ (turned k) q := (contDiff_turned k).differentiable (by simp) q
  set c := Real.cos (angle k q.1)
  set s := Real.sin (angle k q.1)
  let P : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Q : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (c • P + s • Q).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf : (fun t : ℝ => ((L ∘ turned k) (q.1, t)).1) =
      fun t => c * (1 / 2 + (t - 1 / 2) / 2 * c) + s * (1 / 2 + (t - 1 / 2) / 2 * s) := rfl
  have h := SmoothBandKit.fderiv_injective_of_height (L ∘ turned k) q
    (L.differentiableAt.comp q hd) (-1) 1 (by norm_num)
    (fun q => by
      show 1 - q.1 = -1 * q.1 + 1
      ring) (1 / 2) (by norm_num) (by
      rw [hf]
      have h1 := SmoothBandKit.hasDerivAt_of_affine (fun t : ℝ =>
        c * (1 / 2 + (t - 1 / 2) / 2 * c) + s * (1 / 2 + (t - 1 / 2) / 2 * s))
        (fun t => by ring) q.2
      have h2 : c * (1 / 2 + (1 - 1 / 2) / 2 * c) + s * (1 / 2 + (1 - 1 / 2) / 2 * s) -
          (c * (1 / 2 + (0 - 1 / 2) / 2 * c) + s * (1 / 2 + (0 - 1 / 2) / 2 * s)) = 1 / 2 := by
        linear_combination 1 / 2 * Real.sin_sq_add_cos_sq (angle k q.1)
      rwa [h2] at h1)
  rw [fderiv_comp q L.differentiableAt hd, ContinuousLinearMap.fderiv] at h
  exact fun v w hvw => h (congrArg L hvw)

/-- The turning segment does not meet itself. -/
theorem turned_injective (k : ℤ) : Function.Injective (turned k) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  have h3 : 1 - s = 1 - s' := h3
  obtain rfl : s = s' := by linarith
  have h1 : 1 / 2 + (t - 1 / 2) / 2 * Real.cos (angle k s) =
    1 / 2 + (t' - 1 / 2) / 2 * Real.cos (angle k s) := h1
  have h2 : 1 / 2 + (t - 1 / 2) / 2 * Real.sin (angle k s) =
    1 / 2 + (t' - 1 / 2) / 2 * Real.sin (angle k s) := h2
  have h4 : t - t' = 0 := by
    linear_combination 2 * Real.cos (angle k s) * h1 + 2 * Real.sin (angle k s) * h2 -
      (t - t') * Real.sin_sq_add_cos_sq (angle k s)
  rw [sub_eq_zero.1 h4]

/-- The edge with `k` half twists, as a band. -/
def band (k : ℤ) : EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  SmoothBandKit.ofPlaneMap (turned k) (fun _ => (contDiff_turned k).contDiffAt)
    (fun _ => fderiv_turned_injective k _) ((turned_injective k).comp fun _ _ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

/-- The points of the edge. -/
theorem band_apply (k : ℤ) (p : I × I) : (band k).toFun p = turned k (p.1, p.2) := rfl

/-- The edge begins in the arc on the top side. -/
theorem band_zero (k : ℤ) (t : I) : (band k).toFun (0, t) = endArc 1 1 0 t := by
  have h : angle k 0 = 0 := by rw [angle, heightStep_zero, mul_zero]
  show (1 / 2 + ((t : ℝ) - 1 / 2) / 2 * Real.cos (angle k 0),
    1 / 2 + ((t : ℝ) - 1 / 2) / 2 * Real.sin (angle k 0), (1 : ℝ) - 0) = _
  rw [h, Real.cos_zero, Real.sin_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [endArc]
  ring

/-- The edge ends in the arc on the bottom side, in the opposite direction if `k` is odd. -/
theorem band_one (k : ℤ) (t : I) :
    (band k).toFun (1, t) = endArc 1 0 0 (if decide (Odd k) then σ t else t) := by
  have h : angle k 1 = k * Real.pi := by rw [angle, heightStep_one, mul_one]
  show (1 / 2 + ((t : ℝ) - 1 / 2) / 2 * Real.cos (angle k 1),
    1 / 2 + ((t : ℝ) - 1 / 2) / 2 * Real.sin (angle k 1), (1 : ℝ) - 1) = _
  rw [h, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
  rcases Int.even_or_odd k with hk | hk
  · have hk' : ¬ Odd k := Int.not_odd_iff_even.2 hk
    simp only [hk', decide_false, hk.neg_one_zpow]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [endArc]
    ring
  · simp only [hk, decide_true, hk.neg_one_zpow]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [endArc]
    ring

/-- The edge lies in the cube, and its inner points inside. -/
theorem band_mem (k : ℤ) (p : I × I) : (band k).toFun p ∈ cube ∧
    ((p.1 : ℝ) ∈ Ioo 0 1 → (band k).toFun p ∈ interior cube) := by
  have key : ∀ r : ℝ, |r| ≤ 1 → 1 / 2 + ((p.2 : ℝ) - 1 / 2) / 2 * r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr
    have h1 := abs_le.1 hr
    have h2 := p.2.2.1
    have h3 := p.2.2.2
    constructor <;> nlinarith
  have hx := key _ (Real.abs_cos_le_one (angle k p.1))
  have hy := key _ (Real.abs_sin_le_one (angle k p.1))
  rw [band_apply]
  exact ⟨mem_cube_of_mem_Icc (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
    ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩,
    fun h => mem_interior_cube_of_mem_Ioo hx hy ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The edge with `k` half twists, as a clasper diagram. -/
def diagram (k : ℤ) : ClasperDiagram [.edge] [.edge] where
  Constituent := Empty
  kind := Empty.elim
  Edge := Unit
  sort _ := .edge
  target x := .inr (if x.2 then .inr 0 else .inl 0)
  piece c := c.elim
  piece_tame c := c.elim
  piece_smooth c := c.elim
  band _ := band k
  piece_injective x := x.1.elim
  band_injective := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact Prod.ext rfl ((band k).isEmbedding.injective h)
  piece_mem c := c.elim
  band_mem _ := band_mem k
  end_mem _ _ _ c := c.elim
  free_end e s i h := by
    obtain rfl := Sum.inr.inj h
    cases s
    · exact ⟨rfl, false, fun h => absurd h (by decide), band_zero k⟩
    · exact ⟨rfl, decide (Odd k), fun h => absurd h (by decide), band_one k⟩
  ends_unique := by
    rintro (i | i)
    · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      refine ⟨((), false), rfl, ?_⟩
      rintro ⟨⟨⟩, _ | _⟩ h
      · rfl
      · exact absurd (Sum.inr.inj h) (by simp)
    · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      refine ⟨((), true), rfl, ?_⟩
      rintro ⟨⟨⟩, _ | _⟩ h
      · exact absurd (Sum.inr.inj h) (by simp)
      · rfl
  strand_ends _ h := absurd h (by decide)
  band_meets _ _ c := c.elim
  card_ends c := c.elim
  output c := c.1.elim
  target_output c := c.1.elim
  vertical := by
    refine ⟨1 / 4, by norm_num, fun _ p h => ⟨0, ?_⟩, fun _ p h => ⟨1, ?_⟩, fun c => c.elim,
      fun l => by cases l⟩
    · have h : 1 - 1 / 4 < 1 - (p.1 : ℝ) := h
      rw [band_apply, band_apply]
      unfold turned angle
      simp only [Icc.coe_zero, heightStep_zero, heightStep_of_le (by linarith : (p.1 : ℝ) ≤ 1 / 4),
        sub_zero]
    · have h : 1 - (p.1 : ℝ) < 1 / 4 := h
      rw [band_apply, band_apply]
      unfold turned angle
      simp only [Icc.coe_one, heightStep_one, heightStep_of_ge (by linarith : 3 / 4 ≤ (p.1 : ℝ)),
        sub_self]

/-- The edge is the whole diagram. -/
theorem part_edge (k : ℤ) : (diagram k).part (.band .edge) = range (band k).toFun := by
  refine Subset.antisymm (union_subset (iUnion₂_subset fun _ _ => Subset.rfl)
    (iUnion_subset fun l => by cases l)) fun x hx => .inl ?_
  exact mem_iUnion₂.2 ⟨(), rfl, hx⟩

/-- The points of the top and of the bottom side do not lie inside the cube. -/
theorem notMem_interior {p : ℝ × ℝ × ℝ} (h : p.2.2 = 0 ∨ p.2.2 = 1) : p ∉ interior cube := by
  intro hp
  have hz : IsOpenMap fun p : ℝ × ℝ × ℝ => p.2.2 := isOpenMap_snd.comp isOpenMap_snd
  have h1 : p.2.2 ∈ interior (Icc (0 : ℝ) 1) := by
    refine interior_maximal ?_ (hz _ isOpen_interior) (mem_image_of_mem _ hp)
    rintro _ ⟨q, hq, rfl⟩
    have hq := interior_subset hq
    exact ⟨hq.1.2.2, hq.2.2.2⟩
  rw [interior_Icc] at h1
  rcases h with h | h <;> rw [h] at h1
  · exact lt_irrefl _ h1.1
  · exact lt_irrefl _ h1.2

/-- **The parity of the number of half twists is an invariant.**  An edge with an odd number of half
twists is not equivalent to one with an even number. -/
theorem not_equivalent {k k' : ℤ} (h : Odd (k - k')) : ¬ Equivalent (diagram k) (diagram k') := by
  rintro ⟨φ, hφ, -, hfix, hpart⟩
  obtain ⟨e, he⟩ := hφ 1
  have hr := hpart (.band .edge)
  rw [part_edge, part_edge, ← range_comp] at hr
  refine SquareFlip.false_of_range_subset (b := (fun p => φ (1, p)) ∘ (band k).toFun)
    (by fun_prop) ?_ (band k').isEmbedding hr.le (fun t => ?_) fun t => ?_
  · have h1 : (fun p => φ (1, p)) = e := funext fun p => (he p).symm
    rw [h1]
    exact e.injective.comp (band k).isEmbedding.injective
  · show φ (1, (band k).toFun (0, t)) = _
    rw [band_zero, band_zero]
    exact hfix 1 _ (notMem_interior (.inr rfl))
  · show φ (1, (band k).toFun (1, t)) = _
    rw [band_one, band_one, hfix 1 _ (notMem_interior (.inl rfl))]
    rcases Int.even_or_odd k' with hk' | hk'
    · have hk : Odd k := by simpa using h.add_even hk'
      rw [if_pos (by simpa using hk), if_neg (by simpa using hk')]
    · have hk : Even k := by simpa using h.add_odd hk'
      rw [if_neg (by simpa using hk), if_pos (by simpa using hk'), symm_symm]

end ComplementaryLemmas.TwistedEdge
