/-
The points of the graph of a pants in space.
-/
import Canon.Lemmas.CGP.AxisDisc
import Canon.Lemmas.CGP.Pants.Region

/-!
# The points of the graph of a pants

For a decorated cobordism between decorated spheres with a map to space as in the definition of
the pants, with radial collars and the figure of the pants, the points of the graph are the
points which are mapped to the axis, the legs and the coupon, and the base points are mapped to
negative height.

## Main results

* `CGP.DecoratedCobordism.mem_support_iff_of_pants`: the points of the graph.
* `CGP.DecoratedCobordism.ι_basePoint_of_pants`,
  `CGP.DecoratedCobordism.exists_path_below_of_pants`: the base points have negative height, and
  two of them are joined by a path of negative height.
* `CGP.DecoratedCobordism.sqDist_spaceMap_of_pants`: the drawing is mapped inside the region.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter CategoryTheory

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {k l j : ℤ} {h : j = k + l}

namespace Pants

/-- The open parts of the first axis in the region of the pants. -/
def axisParts : Set ℝ :=
  Ioo (-4) (-3) ∪ Ioo (-1) 1 ∪ Ioo 3 4

/-- A point of the figure of the pants is either a point of a ribbon on the first axis, coloured
by `V_0` and directed towards negative first coordinate, or a point of the graph of height at
least `1`. -/
theorem figure_point_cases {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r}
    (hz : z ∈ (pantsFigure k l j h).1) :
    (z.1.2 = 0 ∧ z.1.1 ∈ axisParts ∧ z.2.2.2 = typicalModule r 0 ∧
        ∃ a > (0 : ℝ), z.2.1 = (-a, 0, 0)) ∨
      (1 ≤ z.1.2.2 ∧ z.1 ∈ graphSet k l j) := by
  have hd : ∀ a b s : ℝ, deriv (fun s : ℝ => ((a - b * s, 0, 0) : ℝ × ℝ × ℝ)) s = (-b, 0, 0) :=
    fun a b s => by
      refine HasDerivAt.deriv <| HasDerivAt.prodMk ?_ (hasDerivAt_const s _)
      simpa using ((hasDerivAt_id s).const_mul b).const_sub a
  have hd1 : ∀ a s : ℝ, deriv (fun s : ℝ => ((a - s, 0, 0) : ℝ × ℝ × ℝ)) s = (-1, 0, 0) :=
    fun a s => by simpa only [one_mul] using hd a 1 s
  rcases hz with ((((hz | hz) | hz) | hz) | hz) | hz
  · obtain ⟨s, hs, a, ha, b, -, c, rfl⟩ := hz
    refine Or.inl ⟨rfl, Or.inl (Or.inl ⟨?_, ?_⟩), rfl, a, ha, ?_⟩
    · show -4 < -3 - s
      linarith [hs.2]
    · show -3 - s < -3
      linarith [hs.1]
    · show a • deriv (fun s : ℝ => ((-3 - s, 0, 0) : ℝ × ℝ × ℝ)) s = _
      rw [hd1]
      simp
  · obtain ⟨s, hs, a, ha, b, -, c, rfl⟩ := hz
    refine Or.inl ⟨rfl, Or.inl (Or.inr ⟨?_, ?_⟩), rfl, 2 * a, by linarith, ?_⟩
    · show -1 < 1 - 2 * s
      linarith [hs.2]
    · show 1 - 2 * s < 1
      linarith [hs.1]
    · show a • deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s = _
      rw [hd]
      simp [mul_comm]
  · obtain ⟨s, hs, a, ha, b, -, c, rfl⟩ := hz
    refine Or.inl ⟨rfl, Or.inr ⟨?_, ?_⟩, rfl, a, ha, ?_⟩
    · show 3 < 4 - s
      linarith [hs.2]
    · show 4 - s < 4
      linarith [hs.1]
    · show a • deriv (fun s : ℝ => ((4 - s, 0, 0) : ℝ × ℝ × ℝ)) s = _
      rw [hd1]
      simp
  · obtain ⟨hk, s, hs, a, -, b, -, c, rfl⟩ := hz
    refine Or.inr ⟨?_, rfl, Or.inr (Or.inl ⟨hk, ⟨?_, ?_⟩, ?_⟩)⟩ <;> simp only [legX] <;>
      first | linarith [hs.1, hs.2] | rw [add_sub_cancel_left]
  · obtain ⟨hl, s, hs, a, -, b, -, c, rfl⟩ := hz
    refine Or.inr ⟨?_, rfl, Or.inr (Or.inr (Or.inl ⟨hl, ⟨?_, ?_⟩, ?_⟩))⟩ <;> simp only [legX] <;>
      first | linarith [hs.1, hs.2] | (rw [add_sub_cancel_left]; ring)
  · obtain ⟨hj, s, hs, a, -, b, -, c, rfl⟩ := hz
    refine Or.inr ⟨?_, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, rfl, ?_, ?_⟩)))⟩ <;>
      simp only <;> linarith [hs.1, hs.2]

/-- The points of the first axis in the region are the closures of its open parts. -/
theorem axis_cases {X : ℝ} (h : ((X, 0, 0) : ℝ × ℝ × ℝ) ∈ pantsRegion) :
    X ∈ axisParts ∨ X = -4 ∨ X = -3 ∨ X = -1 ∨ X = 1 ∨ X = 3 ∨ X = 4 := by
  obtain ⟨hb, hl, hr⟩ := h
  norm_num at hb hl hr
  have h4 : -4 ≤ X ∧ X ≤ 4 := abs_le_of_sq_le_sq' (by linarith) (by norm_num)
  rcases eq_or_lt_of_le h4.1 with e | e
  · exact Or.inr (Or.inl e.symm)
  rcases lt_trichotomy X (-3) with e' | e' | e'
  · exact Or.inl (Or.inl (Or.inl ⟨e, e'⟩))
  · exact Or.inr (Or.inr (Or.inl e'))
  have h1 : -1 ≤ X := by rcases le_abs.1 hl with hl | hl <;> linarith
  rcases eq_or_lt_of_le h1 with e1 | e1
  · exact Or.inr (Or.inr (Or.inr (Or.inl e1.symm)))
  rcases lt_trichotomy X 1 with e2 | e2 | e2
  · exact Or.inl (Or.inl (Or.inr ⟨e1, e2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2))))
  have h3 : 3 ≤ X := by rcases le_abs.1 hr with hr | hr <;> linarith
  rcases eq_or_lt_of_le h3 with e3 | e3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3.symm)))))
  rcases eq_or_lt_of_le h4.2 with e5 | e5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e5)))))
  · exact Or.inl (Or.inr ⟨e3, e5⟩)

omit [NeZero r] in
/-- A curve which draws a ribbon gives a point of the ribbon at each of its parameters. -/
theorem curve_mem_planarRibbon {J : Set ℝ} {s : ℝ} (hs : s ∈ J) (γ : ℝ → ℝ × ℝ × ℝ)
    (V : WeightModuleB r) :
    ∃ z ∈ planarRibbon J γ V, z.1 = γ s :=
  ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- Every open part of the first axis is drawn in the figure of the pants. -/
theorem exists_figure_point_axis {X : ℝ} (hX : X ∈ axisParts) :
    ∃ z ∈ (pantsFigure (r := r) k l j h).1, z.1 = (X, 0, 0) := by
  rcases hX with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · obtain ⟨z, hz, hz1⟩ := curve_mem_planarRibbon (r := r)
      (J := Ioo (0 : ℝ) 1) (s := -3 - X) ⟨by linarith, by linarith⟩
      (fun s => ((-3 - s, 0, 0) : ℝ × ℝ × ℝ)) (typicalModule r 0)
    exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz)))), hz1.trans (by simp)⟩
  · obtain ⟨z, hz, hz1⟩ := curve_mem_planarRibbon (r := r)
      (J := Ioo (0 : ℝ) 1) (s := (1 - X) / 2) ⟨by linarith, by linarith⟩
      (fun s => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) (typicalModule r 0)
    exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))), hz1.trans (by simp; ring)⟩
  · obtain ⟨z, hz, hz1⟩ := curve_mem_planarRibbon (r := r)
      (J := Ioo (0 : ℝ) 1) (s := 4 - X) ⟨by linarith, by linarith⟩
      (fun s => ((4 - s, 0, 0) : ℝ × ℝ × ℝ)) (typicalModule r 0)
    exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inr hz))), hz1.trans (by simp)⟩

end Pants

namespace DecoratedCobordism

open Pants

variable {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
  {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ}

/-- A map to space with radial collars parametrises the three boundary spheres of the pants. -/
theorem ι_ends_of_pants {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    ι (M.toBordismB.inEnd (Sum.inl x)) = spherePoint (-2) 1 x ∧
      ι (M.toBordismB.inEnd (Sum.inr x)) = spherePoint 2 1 x ∧
      ι (M.toBordismB.outEnd x) = spherePoint 0 4 x := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  have h := hcol (Manifold.halfLineMk 0) (by rw [h0]; exact hε) x
  rwa [h0, sub_zero, add_zero] at h

/-- The drawing is mapped into the interior of the region: strictly inside the ball and strictly
outside the two holes. -/
theorem sqDist_spaceMap_of_pants (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hn : M.graph.nhd.Nonempty) {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) :
    sqDist 0 (M.spaceMap ι hn x) < 16 ∧ 1 < sqDist (-2) (M.spaceMap ι hn x) ∧
      1 < sqDist 2 (M.spaceMap ι hn x) := by
  obtain ⟨hs, -, hrange, ho⟩ := hι
  have hc : ContDiffAt ℝ ∞ (M.spaceMap ι hn) x :=
    contMDiffAt_iff_contDiffAt.1 ((hs _).comp x
      ((M.graph.contMDiffOn_chart hn x hx).contMDiffAt (M.graph.isOpen_nhd.mem_nhds hx)))
  have hd := hc.hasStrictFDerivAt (by simp)
  have hnhds := hd.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 (surjective_fderiv_spaceMap hn hs ho hx))
  have hmem : pantsRegion ∈ 𝓝 (M.spaceMap ι hn x) := by
    rw [← hnhds]
    exact mem_map.2 (Filter.univ_mem' fun y => hrange ▸ mem_range_self (M.graph.chart hn y))
  obtain ⟨q, hq⟩ : ∃ q, q = M.spaceMap ι hn x := ⟨_, rfl⟩
  rw [← hq] at hmem ⊢
  -- points further from or nearer to a centre are still in the region
  have key : ∀ c : ℝ, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ((c + (1 + t) * (q.1 - c), (1 + t) * q.2.1, (1 + t) * q.2.2) : ℝ × ℝ × ℝ) ∈ pantsRegion ∧
      ((c + (1 - t) * (q.1 - c), (1 - t) * q.2.1, (1 - t) * q.2.2) : ℝ × ℝ × ℝ) ∈ pantsRegion := by
    intro c
    let f : ℝ → ℝ × ℝ × ℝ := fun t =>
      (c + (1 + t) * (q.1 - c), (1 + t) * q.2.1, (1 + t) * q.2.2)
    have hf : Continuous f := by fun_prop
    have hf0 : f 0 = q := by simp [f]
    have h1 : f ⁻¹' pantsRegion ∈ 𝓝 (0 : ℝ) := hf.continuousAt.preimage_mem_nhds (by rwa [hf0])
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
    have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hlt : min (δ / 2) (1 / 2) < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨min (δ / 2) (1 / 2), hpos, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_, ?_⟩
    · exact hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos])
    · have h2 : f (-min (δ / 2) (1 / 2)) ∈ pantsRegion :=
        hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hpos])
      simpa [f, sub_eq_add_neg] using h2
  have hscale : ∀ c t : ℝ, sqDist c (c + t * (q.1 - c), t * q.2.1, t * q.2.2) =
      t ^ 2 * sqDist c q := fun c t => by simp only [sqDist]; ring
  have hq' := (mem_pantsRegion_iff_sqDist q).1 (mem_of_mem_nhds hmem)
  refine ⟨hq'.1.lt_of_ne fun e => ?_, hq'.2.1.lt_of_ne fun e => ?_,
    hq'.2.2.lt_of_ne fun e => ?_⟩
  · obtain ⟨t, ht, -, hm, -⟩ := key 0
    have h1 := ((mem_pantsRegion_iff_sqDist _).1 hm).1
    rw [hscale 0, e] at h1
    nlinarith
  · obtain ⟨t, ht, ht1, -, hm⟩ := key (-2)
    have h1 := ((mem_pantsRegion_iff_sqDist _).1 hm).2.1
    rw [hscale (-2), ← e] at h1
    nlinarith
  · obtain ⟨t, ht, ht1, -, hm⟩ := key 2
    have h1 := ((mem_pantsRegion_iff_sqDist _).1 hm).2.2
    rw [hscale 2, ← e] at h1
    nlinarith

/-- A cobordism with the figure of the pants has its graph drawn. -/
theorem nhd_nonempty_of_pantsFigure (hfig : M.graph.figure.image ι = pantsFigure k l j h) :
    M.graph.nhd.Nonempty := by
  by_contra hne
  have h1 : M.graph.figure = ⊥ := iSup_neg hne
  have h2 : (M.graph.figure.image ι).1 = ∅ := by
    rw [h1]
    exact image_empty _
  rw [hfig] at h2
  obtain ⟨z, hz, -⟩ := exists_figure_point_axis (r := r) (k := k) (l := l) (j := j) (h := h)
    (X := 0) (Or.inl (Or.inr ⟨by norm_num, by norm_num⟩))
  rwa [h2] at hz

/-- A point of the figure of the pants comes from a point of the drawing in the open cube. -/
theorem exists_strand_of_figure_point (hfig : M.graph.figure.image ι = pantsFigure k l j h)
    (hn : M.graph.nhd.Nonempty)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r}
    (hz : z ∈ (pantsFigure k l j h).1) :
    ∃ (ρ : Fin M.graph.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
      M.graph.diagram.strand ρ s ∈ openCube ∧
      M.spaceMap ι hn (M.graph.diagram.strand ρ s) = z.1 := by
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hn)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hn
  rw [← hfig, h2] at hz
  obtain ⟨_, ⟨_, ⟨⟨ρ, s, hs, a, -, b, -, c, rfl⟩, hq⟩, rfl⟩, rfl⟩ := hz
  exact ⟨ρ, s, hs, hq, rfl⟩

/-- **The points of the graph of a pants** are the points mapped to the first axis, to the legs
and to the coupon. -/
theorem mem_support_iff_of_pants (hι : IsSpaceModel M.toBordismB ι pantsRegion) {ε : ℝ}
    (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    (hfig : M.graph.figure.image ι = pantsFigure k l j h) (w : M.toBordismB.carrier) :
    w ∈ M.graph.support ↔ ι w ∈ graphSet k l j := by
  have hn := nhd_nonempty_of_pantsFigure hfig
  have hends := ι_ends_of_pants hε hcol
  have hinj := hι.2.1
  have hreg : ∀ w, ι w ∈ pantsRegion := fun w => hι.2.2.1 ▸ mem_range_self w
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hn)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hn
  have haxis : ∀ {q : M.toBordismB.carrier} {X : ℝ}, ι q = (X, 0, 0) → ι q ∈ graphSet k l j :=
    fun {q} {X} hq => by
      have := hreg q
      rw [hq] at this ⊢
      exact ⟨rfl, Or.inl ⟨rfl, this⟩⟩
  constructor
  · rintro ((hw | ⟨x, ⟨m, hm, rfl⟩, rfl⟩) | ⟨x, ⟨m, hm, rfl⟩, rfl⟩)
    · obtain ⟨hn', q, ⟨hq, hqc⟩, rfl⟩ := mem_iUnion.1 hw
      rcases hq with hq | hq
      · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hq
        have hmem : (ι (M.graph.chart hn (M.graph.diagram.strand ρ s)),
            mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι _
              (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart hn)
                (M.graph.diagram.strand ρ s)
                ((1 * outward (M.graph.diagram.graph.dir ρ)) •
                  deriv (M.graph.diagram.strand ρ) s)),
            mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι _
              (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart hn)
                (M.graph.diagram.strand ρ s)
                ((1 : ℝ) • M.graph.diagram.framing ρ s +
                  (0 : ℝ) • deriv (M.graph.diagram.strand ρ) s)),
            M.graph.diagram.colouring.ribbon ρ) ∈ (M.graph.figure.image ι).1 := by
          rw [h2]
          exact ⟨_, ⟨_, ⟨⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hqc⟩, rfl⟩, rfl⟩
        rw [hfig] at hmem
        rcases figure_point_cases hmem with ⟨h0, -⟩ | ⟨-, hg⟩
        · exact haxis (X := (ι (M.graph.chart hn (M.graph.diagram.strand ρ s))).1)
            (Prod.ext rfl h0)
        · exact hg
      · obtain ⟨c, q', hq', rfl⟩ := mem_iUnion.1 hq
        have hmem : (ι ∘ (M.graph.chart hn ∘ unitSquare.domRestrict (M.graph.diagram.plaque c)),
            Arrow.mk (M.graph.diagram.colouring.coupon c)) ∈ (M.graph.figure.image ι).2 := by
          rw [h2]
          exact ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
        rw [hfig] at hmem
        have he := congrFun (congrArg Prod.fst (mem_singleton_iff.1 hmem)) ⟨q', hq'⟩
        simp only [Function.comp_apply, Set.domRestrict_apply] at he
        rw [he]
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hq'
        change (0 : ℝ) ≤ _ at a1
        refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨?_, ?_⟩, ?_, ?_⟩)))⟩ <;> simp only <;>
          linarith
    · rcases hm with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · rcases hm with (rfl | rfl) | ⟨hk, rfl⟩
        · exact haxis ((hends leftPole).1.trans (by simp [spherePoint, leftPole]; norm_num; rfl))
        · exact haxis ((hends rightPole).1.trans (by simp [spherePoint, rightPole]; norm_num; rfl))
        · change ι (M.toBordismB.inEnd (Sum.inl topPole)) ∈ _
          rw [(hends topPole).1]
          refine ⟨by simp [spherePoint, topPole], Or.inr (Or.inl ⟨hk, ?_, ?_⟩)⟩
          · simp [spherePoint, topPole]
          · simp [spherePoint, topPole, legX_of_le]
      · rcases hm with (rfl | rfl) | ⟨hk, rfl⟩
        · exact haxis ((hends leftPole).2.1.trans (by simp [spherePoint, leftPole]; norm_num; rfl))
        · exact haxis
            ((hends rightPole).2.1.trans (by simp [spherePoint, rightPole]; norm_num; rfl))
        · change ι (M.toBordismB.inEnd (Sum.inr topPole)) ∈ _
          rw [(hends topPole).2.1]
          refine ⟨by simp [spherePoint, topPole], Or.inr (Or.inr (Or.inl ⟨hk, ?_, ?_⟩))⟩
          · simp [spherePoint, topPole]
          · simp [spherePoint, topPole, legX_of_le]
    · rcases hm with (rfl | rfl) | ⟨hj, rfl⟩
      · exact haxis ((hends leftPole).2.2.trans (by simp [spherePoint, leftPole]; rfl))
      · exact haxis ((hends rightPole).2.2.trans (by simp [spherePoint, rightPole]; rfl))
      · change ι (M.toBordismB.outEnd topPole) ∈ _
        rw [(hends topPole).2.2]
        refine ⟨by simp [spherePoint, topPole], Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, ?_, ?_⟩)))⟩
        · simp [spherePoint, topPole]
        · constructor <;> simp [spherePoint, topPole]; norm_num
  · rintro ⟨hY, hcases⟩
    have hfigure : ∀ z ∈ (pantsFigure (r := r) k l j h).1, z.1 = ι w → w ∈ M.graph.support := by
      intro z hz hz1
      obtain ⟨ρ, s, hs, hq, he⟩ := exists_strand_of_figure_point hfig hn hz
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨hn, _, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hq⟩,
        hinj (he.trans hz1)⟩))
    have hin : ∀ p : M.toBordismB.carrier, ι p = ι w → p ∈ M.graph.support → w ∈ M.graph.support :=
      fun p e hp => hinj e ▸ hp
    have hL : ∀ i : ℤ, sphereLeftMark r ∈ sphereMarks r i := fun i => Or.inl (Or.inl rfl)
    have hR : ∀ i : ℤ, sphereRightMark r ∈ sphereMarks r i := fun i => Or.inl (Or.inr rfl)
    have inl_mem : ∀ m ∈ sphereMarks r k,
        M.toBordismB.inEnd (Sum.inl m.pt) ∈ M.graph.support := fun m hm =>
      Or.inl (Or.inr ⟨_, ⟨_, Or.inl ⟨m, hm, rfl⟩, rfl⟩, rfl⟩)
    have inr_mem : ∀ m ∈ sphereMarks r l,
        M.toBordismB.inEnd (Sum.inr m.pt) ∈ M.graph.support := fun m hm =>
      Or.inl (Or.inr ⟨_, ⟨_, Or.inr ⟨m, hm, rfl⟩, rfl⟩, rfl⟩)
    have out_mem : ∀ m ∈ sphereMarks r j,
        M.toBordismB.outEnd m.pt ∈ M.graph.support := fun m hm =>
      Or.inr ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨X, Y, Z, hw⟩ : ∃ X Y Z, ι w = (X, Y, Z) := ⟨_, _, _, rfl⟩
    rw [hw] at hY hcases
    change Y = 0 at hY
    subst hY
    rcases hcases with ⟨hz, hX⟩ | ⟨hk, hz, hX⟩ | ⟨hl, hz, hX⟩ | ⟨hj, hX, hz⟩ | ⟨hX, hz⟩
    · change Z = 0 at hz
      subst hz
      rcases axis_cases hX with hX | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz, hz1⟩ := exists_figure_point_axis (r := r) (k := k) (l := l) (j := j)
          (h := h) hX
        exact hfigure z hz (hz1.trans hw.symm)
      · exact hin _ (((hends leftPole).2.2).trans
          (by rw [hw]; simp [spherePoint, leftPole])) (out_mem _ (hL j))
      · exact hin _ (((hends leftPole).1).trans
          (by rw [hw]; simp [spherePoint, leftPole]; norm_num)) (inl_mem _ (hL k))
      · exact hin _ (((hends rightPole).1).trans
          (by rw [hw]; simp [spherePoint, rightPole]; norm_num)) (inl_mem _ (hR k))
      · exact hin _ (((hends leftPole).2.1).trans
          (by rw [hw]; simp [spherePoint, leftPole]; norm_num)) (inr_mem _ (hL l))
      · exact hin _ (((hends rightPole).2.1).trans
          (by rw [hw]; simp [spherePoint, rightPole]; norm_num)) (inr_mem _ (hR l))
      · exact hin _ (((hends rightPole).2.2).trans
          (by rw [hw]; simp [spherePoint, rightPole])) (out_mem _ (hR j))
    · change X = legX Z at hX
      change Z ∈ Icc 1 2 at hz
      rcases eq_or_lt_of_le hz.1 with e | e
      · refine hin _ ((hends topPole).1.trans ?_) (inl_mem _ (Or.inr ⟨hk, rfl⟩))
        rw [hw, hX, ← e, legX_of_le le_rfl]
        simp [spherePoint, topPole]
      · obtain ⟨z, hz', hz1⟩ := curve_mem_planarRibbon (r := r) (J := Ioc (0 : ℝ) 1) (s := Z - 1)
          ⟨by linarith, by linarith [hz.2]⟩
          (fun s => ((-2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) s, 0, 1 + s) : ℝ × ℝ × ℝ))
          (sigmaModule r k)
        refine hfigure z (Or.inl (Or.inl (Or.inr ⟨hk, hz'⟩))) (hz1.trans ?_)
        rw [hw, hX, legX]
        simp
    · change X = -legX Z at hX
      change Z ∈ Icc 1 2 at hz
      rcases eq_or_lt_of_le hz.1 with e | e
      · refine hin _ ((hends topPole).2.1.trans ?_) (inr_mem _ (Or.inr ⟨hl, rfl⟩))
        rw [hw, hX, ← e, legX_of_le le_rfl]
        simp [spherePoint, topPole]
      · obtain ⟨z, hz', hz1⟩ := curve_mem_planarRibbon (r := r) (J := Ioc (0 : ℝ) 1) (s := Z - 1)
          ⟨by linarith, by linarith [hz.2]⟩
          (fun s => ((2 - 3 / 2 * smoothStep (1 / 3) (2 / 3) s, 0, 1 + s) : ℝ × ℝ × ℝ))
          (sigmaModule r l)
        refine hfigure z (Or.inl (Or.inr ⟨hl, hz'⟩)) (hz1.trans ?_)
        rw [hw, hX, legX]
        simp
        ring
    · change X = 0 at hX
      change Z ∈ Icc 3 4 at hz
      rcases eq_or_lt_of_le hz.2 with e | e
      · refine hin _ ((hends topPole).2.2.trans ?_) (out_mem _ (Or.inr ⟨hj, rfl⟩))
        rw [hw, hX, e]
        simp [spherePoint, topPole]
      · obtain ⟨z, hz', hz1⟩ := curve_mem_planarRibbon (r := r) (J := Ico (0 : ℝ) 1) (s := Z - 3)
          ⟨by linarith [hz.1], by linarith⟩
          (fun s => ((0, 0, 3 + s) : ℝ × ℝ × ℝ)) (sigmaModule r j)
        refine hfigure z (Or.inr ⟨hj, hz'⟩) (hz1.trans ?_)
        rw [hw, hX]
        simp
    · change X ∈ Icc (-1 : ℝ) 1 at hX
      change Z ∈ Icc (2 : ℝ) 3 at hz
      have hmem : (unitSquare.domRestrict fun q => ((-1 + 2 * q.1, 0, 2 + q.2) : ℝ × ℝ × ℝ),
          pantsCoupon (r := r) k l j h) ∈ (M.graph.figure.image ι).2 := by
        rw [hfig]
        exact rfl
      rw [h2] at hmem
      obtain ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, he⟩ := hmem
      have hq : (((X + 1) / 2, Z - 2) : ℝ × ℝ) ∈ unitSquare :=
        ⟨⟨by change (0 : ℝ) ≤ (X + 1) / 2; linarith [hX.1],
          by change (X + 1) / 2 ≤ (1 : ℝ); linarith [hX.2]⟩,
          ⟨by change (0 : ℝ) ≤ Z - 2; linarith [hz.1],
            by change Z - 2 ≤ (1 : ℝ); linarith [hz.2]⟩⟩
      have e1 := congrFun (congrArg Prod.fst he) ⟨_, hq⟩
      simp only [Function.comp_apply, Set.domRestrict_apply] at e1
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨hn, _, ⟨Or.inr (mem_iUnion.2 ⟨c, _, hq, rfl⟩),
        M.graph.diagram.plaque_mem_openCube c _ hq⟩, hinj (e1.trans ?_)⟩))
      rw [hw]
      simp
      ring

/-- The base points of a pants are mapped to points of negative height of the plane of second
coordinate `0`. -/
theorem ι_basePoint_of_pants {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    {y : ↥(M.graph.support)ᶜ} (hy : y ∈ M.graph.basePoints) :
    (ι y.1).2.1 = 0 ∧ (ι y.1).2.2 < 0 := by
  have hends := ι_ends_of_pants hε hcol
  rcases hy with ⟨x, hx, hxy⟩ | ⟨x, ⟨i, rfl⟩, hxy⟩
  · rcases x with x | x
    · obtain ⟨i, rfl⟩ := ((sphere r k).inl_mem_range_sumBase (sphere r l) x).1 hx
      rw [← hxy]
      change (ι (M.toBordismB.inEnd (Sum.inl bottomPole))).2.1 = 0 ∧
        (ι (M.toBordismB.inEnd (Sum.inl bottomPole))).2.2 < 0
      rw [(hends _).1]
      simp [spherePoint, bottomPole]
    · obtain ⟨i, rfl⟩ := ((sphere r k).inr_mem_range_sumBase (sphere r l) x).1 hx
      rw [← hxy]
      change (ι (M.toBordismB.inEnd (Sum.inr bottomPole))).2.1 = 0 ∧
        (ι (M.toBordismB.inEnd (Sum.inr bottomPole))).2.2 < 0
      rw [(hends _).2.1]
      simp [spherePoint, bottomPole]
  · rw [← hxy]
    change (ι (M.toBordismB.outEnd bottomPole)).2.1 = 0 ∧
      (ι (M.toBordismB.outEnd bottomPole)).2.2 < 0
    rw [(hends _).2.2]
    simp [spherePoint, bottomPole]

/-- Two base points of a pants are joined by a path of negative height off the graph. -/
theorem exists_path_below_of_pants (hι : IsSpaceModel M.toBordismB ι pantsRegion) {ε : ℝ}
    (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    (hfig : M.graph.figure.image ι = pantsFigure k l j h) {y₀ y₁ : ↥(M.graph.support)ᶜ}
    (h₀ : y₀ ∈ M.graph.basePoints) (h₁ : y₁ ∈ M.graph.basePoints) :
    ∃ γ : Path y₀ y₁, ∀ t, (ι (γ t).1).2.2 < 0 := by
  have hsupp := mem_support_iff_of_pants hι hε hcol hfig
  obtain ⟨hs, hinj, hrange, -⟩ := hι
  have hmem : ∀ y : ↥(M.graph.support)ᶜ, y ∈ M.graph.basePoints →
      ι y.1 ∈ planeCompl k l j ∧ (ι y.1).2.2 < 0 := fun y hy =>
    ⟨⟨⟨hrange ▸ mem_range_self _, fun hg => y.2 ((hsupp _).2 hg)⟩,
      (ι_basePoint_of_pants hε hcol hy).1⟩, (ι_basePoint_of_pants hε hcol hy).2⟩
  have hj := (joinedIn_bottom (hmem _ h₀).1 (hmem _ h₀).2).trans
    (joinedIn_bottom (hmem _ h₁).1 (hmem _ h₁).2).symm
  let e : M.toBordismB.carrier ≃ₜ ↥(range ι) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hinj)
      (hs.continuous.subtype_mk _)
  have he : ∀ p, ι (e.symm p) = p := fun p => congrArg Subtype.val (e.apply_symm_apply p)
  have hr : ∀ t, hj.somePath t ∈ range ι := fun t => hrange ▸ (hj.somePath_mem t).1.1.1
  refine ⟨{ toFun := fun t => ⟨e.symm ⟨hj.somePath t, hr t⟩, fun hg => ?_⟩
            continuous_toFun :=
              (e.symm.continuous.comp (hj.somePath.continuous.subtype_mk hr)).subtype_mk _
            source' := Subtype.ext (hinj ((he _).trans hj.somePath.source))
            target' := Subtype.ext (hinj ((he _).trans hj.somePath.target)) }, fun t => ?_⟩
  · have h2 := (hsupp _).1 hg
    rw [he] at h2
    exact (hj.somePath_mem t).1.1.2 h2
  · show (ι (e.symm ⟨hj.somePath t, hr t⟩)).2.2 < 0
    rw [he]
    exact (hj.somePath_mem t).2

end DecoratedCobordism

end CGP
