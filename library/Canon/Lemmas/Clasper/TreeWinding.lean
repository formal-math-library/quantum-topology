/-
Surgery on a strict tree clasper and equivalences of links do not change how often a closed
component of a link winds with respect to a map from the manifold to the circle.
-/
import Canon.Lemmas.Clasper.Winding
import Canon.Lemmas.Clasper.SurgeryClopen
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.NodeSweep

/-!
# Surgery on a tree clasper and the winding of the components of a link

Let `w` be a continuous map from a Hausdorff manifold `M` to the circle.  A closed component of
a link winds a certain number of times with respect to `w`; for the complement of a line in
space and the angle about the line, this is the number of times the component goes around the
line.  This file proves that the number is the same for two links related by a `C_k`-move, and
so for two `C_k`-equivalent links, in the form `Clasper.SameWinding`.

* The neighbourhood of a tree clasper without leaves which an atlas of star charts covers
  carries a continuous real function `θ` with `exp ∘ θ = w`
  (`Clasper.GraphClasper.IsSurgeryTube.exists_lift_of_isTree`).  The domain of each star chart
  is star-shaped, so `w` has a lift in each chart; the lifts are normalised on the bands by the
  lifts of `w` along the paths of the union of the nodes and the edges, which is simply
  connected, and then they agree where two charts overlap.
* A map that realises surgery on the clasper moves the points of the link inside this
  neighbourhood only, so the difference of `θ` at a point of a closed component and at its image
  is a continuous function of period `2π` (`Clasper.GraphClasper.IsSurgeryMap.sameWinding`).
* An ambient isotopy gives a continuous family of closed curves, and a change of parameter
  does not change the winding (`Clasper.Link.Equivalent.sameWinding`).

## Main results

* `Clasper.Link.IsSurgery.sameWinding`, `Clasper.Link.Equivalent.sameWinding`,
  `Clasper.Link.IsCMove.sameWinding`, `Clasper.Link.CEquivalent.sameWinding`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The standard model -/

/-- The open box on which the charts at the two ends of an edge overlap is convex. -/
theorem convex_stdOverlap : Convex ℝ stdOverlap := by
  have h : stdOverlap = Metric.ball (0 : ℝ) 1 ×ˢ
      ({z : ℂ | 17 / 10 < z.re} ∩ {z : ℂ | z.re < 7 / 2} ∩ {z : ℂ | -(11 / 5) < z.im} ∩
        {z : ℂ | z.im < 11 / 5}) := by
    ext p
    simp [stdOverlap, Real.norm_eq_abs, abs_lt, and_assoc]
  rw [h]
  exact (convex_ball 0 1).prod ((((convex_halfSpace_re_gt _).inter
    (convex_halfSpace_re_lt _)).inter (convex_halfSpace_im_gt _)).inter
    (convex_halfSpace_im_lt _))

/-- The box on which charts overlap lies in the box around the band. -/
theorem stdOverlap_subset_stdStrip : stdOverlap ⊆ stdStrip := fun p hp =>
  ⟨hp.1, lt_trans (by norm_num) hp.2.1, hp.2.2.1, hp.2.2.2⟩

/-- The cylinder `|h| < 1`, `‖ζ‖ < 3` contains the segments from its points to the origin. -/
theorem smul_mem_stdCylinder {p : ℝ × ℂ} (hp : p ∈ {p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3}) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : a • p ∈ {p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3} := by
  refine ⟨?_, ?_⟩
  · show |a * p.1| < 1
    rw [abs_mul, abs_of_nonneg ha0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ha1) hp.1
  · show ‖a • p.2‖ < 3
    rw [norm_smul, Real.norm_of_nonneg ha0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha1) hp.2

/-- The open box around the standard band contains the half-open segments from its points
towards the origin. -/
theorem smul_mem_stdStrip {q : ℝ × ℂ} (hq : q ∈ stdStrip) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a • q ∈ stdStrip := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |a * q.1| < 1
    rw [abs_mul, abs_of_pos ha0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ha1) h1
  · show 0 < (a • q.2).re
    rw [Complex.smul_re, smul_eq_mul]
    exact mul_pos ha0 h2
  · show (a • q.2).re < 7 / 2
    rw [Complex.smul_re, smul_eq_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left h2.le ha1) h3
  · show |(a • q.2).im| < 11 / 5
    rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos ha0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ha1) h4

/-- The rotation to a slot commutes with the multiplication by a real number. -/
theorem slotRot_smul (k : Fin 3) (a : ℝ) (q : ℝ × ℂ) : slotRot k (a • q) = a • slotRot k q := by
  refine Prod.ext rfl ?_
  show slotDir k * (a • q.2) = a • (slotDir k * q.2)
  rw [mul_smul_comm]

/-- The origin lies in the cylinder `|h| < 1`, `‖ζ‖ < 3`. -/
theorem zero_mem_stdCylinder : (0 : ℝ × ℂ) ∈ {p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3} := by
  refine ⟨?_, ?_⟩
  · show |(0 : ℝ)| < 1
    rw [abs_zero]
    exact one_pos
  · show ‖(0 : ℂ)‖ < 3
    rw [norm_zero]
    norm_num

/-- The domain of the star chart of a disk-leaf is star-shaped about the origin. -/
theorem starConvex_diskLeafDomain : StarConvex ℝ (0 : ℝ × ℂ) diskLeafDomain := by
  rw [starConvex_zero_iff]
  rintro p (hp | hp) a ha0 ha1
  · exact Or.inl (smul_mem_stdCylinder hp ha0 ha1)
  · rcases ha0.eq_or_lt with rfl | ha
    · rw [zero_smul]
      exact Or.inl zero_mem_stdCylinder
    · exact Or.inr (smul_mem_stdStrip hp ha ha1)

/-- The domain of the star chart of a node is star-shaped about the origin. -/
theorem starConvex_nodeDomain : StarConvex ℝ (0 : ℝ × ℂ) nodeDomain := by
  rw [starConvex_zero_iff]
  rintro p (hp | hp) a ha0 ha1
  · exact Or.inl (smul_mem_stdCylinder hp ha0 ha1)
  · rcases ha0.eq_or_lt with rfl | ha
    · rw [zero_smul]
      exact Or.inl zero_mem_stdCylinder
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
      refine Or.inr (mem_iUnion.2 ⟨k, a • q, smul_mem_stdStrip hq ha ha1, slotRot_smul k a q⟩)

/-- A continuous map to the circle on an open subset of `ℝ × ℂ` that is star-shaped about the
origin has a continuous lift with a given value at a given point. -/
theorem exists_lift_of_starConvex {D : Set (ℝ × ℂ)} (hD : IsOpen D)
    (hstar : StarConvex ℝ (0 : ℝ × ℂ) D) {u : ℝ × ℂ → Circle} (hu : ContinuousOn u D)
    {p₀ : ℝ × ℂ} (hp₀ : p₀ ∈ D) {e₀ : ℝ} (he : Circle.exp e₀ = u p₀) :
    ∃ ϑ : ℝ × ℂ → ℝ, ContinuousOn ϑ D ∧ (∀ p ∈ D, Circle.exp (ϑ p) = u p) ∧ ϑ p₀ = e₀ := by
  classical
  have : ContractibleSpace D := hstar.contractibleSpace ⟨p₀, hp₀⟩
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨D.domRestrict u, hu.domRestrict⟩ : C(D, Circle)) ⟨p₀, hp₀⟩ e₀ he
  have hval : ∀ (p : ℝ × ℂ) (hp : p ∈ D), (if h : p ∈ D then Φ ⟨p, h⟩ else 0) = Φ ⟨p, hp⟩ :=
    fun p hp => dif_pos hp
  refine ⟨fun p => if h : p ∈ D then Φ ⟨p, h⟩ else 0, ?_, fun p hp => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : D.domRestrict (fun p => if h : p ∈ D then Φ ⟨p, h⟩ else 0) = Φ := by
      funext p
      exact hval p.1 p.2
    rw [e]
    exact Φ.continuous
  · show Circle.exp (if h : p ∈ D then Φ ⟨p, h⟩ else 0) = u p
    rw [hval p hp]
    exact congrFun hΦ ⟨p, hp⟩
  · show (if h : p₀ ∈ D then Φ ⟨p₀, h⟩ else 0) = e₀
    rw [hval p₀ hp₀]
    exact hΦ0

/-- The point at the distance `s` from the origin on the axis of the slot `0`. -/
def axisPoint (s : ℝ) : ℝ × ℂ := (0, (s : ℂ))

/-- The midpoint of the standard band lies in the standard band. -/
theorem axisPoint_mem_stdBand {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 16 / 5) : axisPoint s ∈ stdBand := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show (2 : ℝ) ≤ ((s : ℂ)).re
    rw [Complex.ofReal_re]
    exact h2
  · show ((s : ℂ)).re ≤ 16 / 5
    rw [Complex.ofReal_re]
    exact h3
  · show |((s : ℂ)).im| ≤ 21 / 10
    rw [Complex.ofReal_im, abs_zero]
    norm_num

/-- Both symmetries of the standard band fix its midpoint. -/
theorem stdFlip_axisPoint (b : Bool) : stdFlip b (axisPoint (13 / 5)) = axisPoint (13 / 5) := by
  cases b
  · refine Prod.ext rfl ?_
    show (26 / 5 : ℂ) - ((13 / 5 : ℝ) : ℂ) = ((13 / 5 : ℝ) : ℂ)
    push_cast
    ring
  · refine Prod.ext ?_ ?_
    · show -(0 : ℝ) = 0
      exact neg_zero
    · show (26 / 5 : ℂ) - (starRingEnd ℂ) ((13 / 5 : ℝ) : ℂ) = ((13 / 5 : ℝ) : ℂ)
      rw [Complex.conj_ofReal]
      push_cast
      ring

/-- The points of the axis of a slot at a distance of at most `2` from the origin lie in the
standard disc. -/
theorem slotRot_axisPoint_mem_stdDisc (k : Fin 3) {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    slotRot k (axisPoint s) ∈ stdDisc := by
  have hn : ‖slotDir k * (s : ℂ)‖ = s := by
    rw [norm_mul, norm_slotDir, one_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  refine ⟨rfl, ?_, fun k' => ?_⟩
  · show ‖slotDir k * (s : ℂ)‖ ≤ 29 / 10
    rw [hn]
    linarith
  · show ((starRingEnd ℂ) (slotDir k') * (slotDir k * (s : ℂ))).re ≤ 2
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul, hn]
    exact h2

/-- The points of the axis of a slot at a distance of less than `3` from the origin lie in the
domain of the star chart of a node. -/
theorem slotRot_axisPoint_mem_nodeDomain (k : Fin 3) {s : ℝ} (h0 : 0 ≤ s) (h3 : s < 3) :
    slotRot k (axisPoint s) ∈ nodeDomain := by
  refine Or.inl ⟨?_, ?_⟩
  · show |(0 : ℝ)| < 1
    rw [abs_zero]
    exact one_pos
  · show ‖slotDir k * (s : ℂ)‖ < 3
    rw [norm_mul, norm_slotDir, one_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

namespace GraphClasper

variable {γ : Set M}

/-- The rotation to the slot of a place carries the box around the standard band into the domain
of the star chart of the constituent at the place, for a disk-leaf or a node. -/
theorem slotRot_mem_chartDomain_of_mem_stdStrip {nl nd nn : ℕ} (hl : nl = 0)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdStrip) :
    slotRot (endSlot x) q ∈ chartDomain (endConstituent x) := by
  rcases x with l | d | ⟨v, k⟩
  · exact absurd l.pos (by omega)
  · show slotRot 0 q ∈ diskLeafDomain
    rw [slotRot_zero]
    exact Or.inr hq
  · show slotRot k q ∈ nodeDomain
    exact Or.inr (mem_iUnion.2 ⟨k, q, hq, rfl⟩)

/-- **A lift on the neighbourhood of a tree clasper.**  On the neighbourhood of a tree clasper
without leaves which an atlas of star charts covers, a continuous map to the circle is the
exponential of a continuous real function. -/
theorem IsSurgeryTube.exists_lift_of_isTree {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) (hT : G.IsTree)
    (hl : G.numLeaves = 0) {w : M → Circle} (hw : Continuous w) :
    ∃ θ : M → ℝ, ContinuousOn θ N ∧ ∀ q ∈ N, Circle.exp (θ q) = w q := by
  classical
  obtain ⟨ends, twist, χ, hχ, hN, -⟩ := h
  obtain ⟨hsmooth, -, -, -, hn, hedge, hinj, -⟩ := id hχ
  have : SimplyConnectedSpace ↥((⋃ v, G.node v) ∪ ⋃ e, G.edge e) := hT.2
  obtain ⟨Θ, hΘ, hΘP⟩ :=
    exists_monodromy_on (S := (⋃ v, G.node v) ∪ ⋃ e, G.edge e) hw.continuousOn
  -- the midpoint of the band of an edge, seen from a place
  have hb₀ : axisPoint (13 / 5) ∈ stdBand := axisPoint_mem_stdBand (by norm_num) (by norm_num)
  have hb₀O : axisPoint (13 / 5) ∈ stdOverlap := mem_stdOverlap_of_mem_stdBand hb₀
  have hD : ∀ (x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3),
      ∀ q ∈ stdOverlap, slotRot (endSlot x) q ∈ chartDomain (endConstituent x) := fun x q hq =>
    slotRot_mem_chartDomain_of_mem_stdStrip hl x (stdOverlap_subset_stdStrip hq)
  have hmidS : ∀ x, χ (endConstituent x) (slotRot (endSlot x) (axisPoint (13 / 5))) ∈
      (⋃ v, G.node v) ∪ ⋃ e, G.edge e := fun x =>
    Or.inr (mem_iUnion.2 ⟨(ends x).1, by
      rw [hedge x]
      exact ⟨_, ⟨_, hb₀, rfl⟩, rfl⟩⟩)
  -- a lift in each chart, normalised at the midpoints of the bands
  have hlift : ∀ c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes,
      ∃ ϑ : ℝ × ℂ → ℝ, ContinuousOn ϑ (chartDomain c) ∧
        (∀ p ∈ chartDomain c, Circle.exp (ϑ p) = w (χ c p)) ∧
        ∀ x, endConstituent x = c →
          ϑ (slotRot (endSlot x) (axisPoint (13 / 5))) =
            Θ (χ c (slotRot (endSlot x) (axisPoint (13 / 5)))) := by
    intro c
    have hu : ContinuousOn (fun p => w (χ c p)) (chartDomain c) :=
      hw.comp_continuousOn (hsmooth c).continuousOn
    rcases c with l | d | v
    · exact absurd l.pos (by omega)
    · obtain ⟨ϑ, hc, he, h0⟩ := exists_lift_of_starConvex
        (D := chartDomain
          (Sum.inr (Sum.inl d) : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes))
        (isOpen_chartDomain _) starConvex_diskLeafDomain hu (hD (Sum.inr (Sum.inl d)) _ hb₀O)
        (hΘ _ (hmidS (Sum.inr (Sum.inl d))))
      refine ⟨ϑ, hc, he, fun x hx => ?_⟩
      rcases x with l | d' | ⟨v, k⟩
      · exact absurd l.pos (by omega)
      · obtain rfl : d' = d := by
          simpa [endConstituent] using hx
        exact h0
      · simp [endConstituent] at hx
    · have h0D : (0 : ℝ × ℂ) ∈ chartDomain
          (Sum.inr (Sum.inr v) : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :=
        Or.inl zero_mem_stdCylinder
      have h0S : χ (Sum.inr (Sum.inr v)) 0 ∈ (⋃ v, G.node v) ∪ ⋃ e, G.edge e := by
        refine Or.inl (mem_iUnion.2 ⟨v, ?_⟩)
        rw [hn v]
        refine ⟨0, ?_, rfl⟩
        have h := slotRot_axisPoint_mem_stdDisc 0 (le_refl (0 : ℝ)) (by norm_num)
        have e : slotRot 0 (axisPoint 0) = (0 : ℝ × ℂ) := by
          rw [slotRot_zero]
          refine Prod.ext rfl ?_
          show ((0 : ℝ) : ℂ) = 0
          exact Complex.ofReal_zero
        rwa [e] at h
      obtain ⟨ϑ, hc, he, h0⟩ := exists_lift_of_starConvex
        (D := chartDomain
          (Sum.inr (Sum.inr v) : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes))
        (isOpen_chartDomain _) starConvex_nodeDomain hu h0D (hΘ _ h0S)
      refine ⟨ϑ, hc, he, fun x hx => ?_⟩
      rcases x with l | d' | ⟨v', k⟩
      · exact absurd l.pos (by omega)
      · simp [endConstituent] at hx
      · obtain rfl : v' = v := by
          simpa [endConstituent] using hx
        -- the segment from the centre of the node to the midpoint of the band at the slot `k`
        let σ : unitInterval → ℝ × ℂ := fun t => slotRot k (axisPoint (13 / 5 * (t : ℝ)))
        have hσc : Continuous σ := by
          have h1 : Continuous fun t : unitInterval => axisPoint (13 / 5 * (t : ℝ)) :=
            continuous_const.prodMk (Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_subtype_val))
          exact (contDiff_slotRot k).continuous.comp h1
        have hσD : ∀ t, σ t ∈ chartDomain
            (Sum.inr (Sum.inr v') : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :=
          fun t => slotRot_axisPoint_mem_nodeDomain k (mul_nonneg (by norm_num) t.2.1)
            (by have := t.2.2; linarith)
        have hσS : ∀ t, χ (Sum.inr (Sum.inr v')) (σ t) ∈ (⋃ v, G.node v) ∪ ⋃ e, G.edge e := by
          intro t
          by_cases ht : 13 / 5 * (t : ℝ) ≤ 2
          · refine Or.inl (mem_iUnion.2 ⟨v', ?_⟩)
            rw [hn v']
            exact ⟨_, slotRot_axisPoint_mem_stdDisc k (mul_nonneg (by norm_num) t.2.1) ht, rfl⟩
          · refine Or.inr (mem_iUnion.2 ⟨(ends (Sum.inr (Sum.inr (v', k)))).1, ?_⟩)
            rw [hedge (Sum.inr (Sum.inr (v', k)))]
            exact ⟨_, ⟨_, axisPoint_mem_stdBand (not_le.1 ht).le
              (by have := t.2.2; linarith), rfl⟩, rfl⟩
        have hσ0 : σ 0 = 0 := by
          refine Prod.ext rfl ?_
          show slotDir k * (((13 / 5 * ((0 : unitInterval) : ℝ) : ℝ)) : ℂ) = 0
          simp
        have hσ1 : σ 1 = slotRot k (axisPoint (13 / 5)) := by
          show slotRot k (axisPoint (13 / 5 * ((1 : unitInterval) : ℝ))) = _
          simp
        have key := hΘP (fun t => χ (Sum.inr (Sum.inr v')) (σ t)) (fun t => ϑ (σ t))
          ((hsmooth _).continuousOn.comp_continuous hσc hσD) (hc.comp_continuous hσc hσD) hσS
          (fun t => (he _ (hσD t)).symm) (by rw [hσ0]; exact h0)
        rw [hσ1] at key
        exact key
  choose ϑ hϑc hϑe hϑm using hlift
  -- the lifts agree where two charts overlap
  have hwell : ∀ c c' p p', p ∈ chartDomain c → p' ∈ chartDomain c' → χ c p = χ c' p' →
      ϑ c p = ϑ c' p' := by
    intro c c' p p' hp hp' heq
    rcases (hinj c c' p p' hp hp').1 heq with ⟨rfl, rfl⟩ |
      ⟨x, y, hxy, hxe, rfl, rfl, q, hq, rfl, rfl⟩
    · rfl
    · have : PreconnectedSpace stdOverlap :=
        isPreconnected_iff_preconnectedSpace.1 convex_stdOverlap.isPreconnected
      have hflipO : ∀ q' ∈ stdOverlap, slotRot (endSlot y) (stdFlip (twist (ends x).1) q') ∈
          chartDomain (endConstituent y) := fun q' hq' =>
        hD y _ (stdOverlap_stdFlip_mem _ hq')
      have hsame : ∀ q' ∈ stdOverlap, χ (endConstituent x) (slotRot (endSlot x) q') =
          χ (endConstituent y) (slotRot (endSlot y) (stdFlip (twist (ends x).1) q')) :=
        fun q' hq' => (hinj _ _ _ _ (hD x q' hq') (hflipO q' hq')).2
          (Or.inr ⟨x, y, hxy, hxe, rfl, rfl, q', hq', rfl, rfl⟩)
      have hF : Continuous fun q' : stdOverlap =>
          ϑ (endConstituent x) (slotRot (endSlot x) q') :=
        (hϑc _).comp_continuous
          ((contDiff_slotRot _).continuous.comp continuous_subtype_val) fun q' => hD x q' q'.2
      have hG : Continuous fun q' : stdOverlap =>
          ϑ (endConstituent y) (slotRot (endSlot y) (stdFlip (twist (ends x).1) q')) :=
        (hϑc _).comp_continuous
          ((contDiff_slotRot _).continuous.comp
            ((continuous_stdFlip _).comp continuous_subtype_val)) fun q' => hflipO q' q'.2
      have hexp : ∀ q' : stdOverlap,
          Circle.exp (ϑ (endConstituent x) (slotRot (endSlot x) q')) =
            Circle.exp (ϑ (endConstituent y)
              (slotRot (endSlot y) (stdFlip (twist (ends x).1) q'))) := by
        intro q'
        rw [hϑe _ _ (hD x q' q'.2), hϑe _ _ (hflipO q' q'.2), hsame q' q'.2]
      have hmid : ϑ (endConstituent x) (slotRot (endSlot x) (axisPoint (13 / 5))) =
          ϑ (endConstituent y)
            (slotRot (endSlot y) (stdFlip (twist (ends x).1) (axisPoint (13 / 5)))) := by
        rw [stdFlip_axisPoint, hϑm _ x rfl, hϑm _ y rfl]
        have h1 := hsame _ hb₀O
        rw [stdFlip_axisPoint] at h1
        rw [h1]
      have hfun := Circle.isCoveringMap_exp.eq_of_comp_eq hF hG (funext hexp)
        ⟨axisPoint (13 / 5), hb₀O⟩ hmid
      exact congrFun hfun ⟨q, hq⟩
  -- the function on the neighbourhood
  have hex : ∀ m ∈ N, ∃ c p, p ∈ chartDomain c ∧ χ c p = m := by
    intro m hm
    rw [hN] at hm
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hm
    exact ⟨c, p, hp, rfl⟩
  have hmem : ∀ c p, p ∈ chartDomain c → χ c p ∈ N := fun c p hp => by
    rw [hN]
    exact mem_iUnion.2 ⟨c, p, hp, rfl⟩
  let θ : M → ℝ := fun m =>
    if hm : m ∈ N then ϑ (hex m hm).choose (hex m hm).choose_spec.choose else 0
  have hθ : ∀ c p, p ∈ chartDomain c → θ (χ c p) = ϑ c p := by
    intro c p hp
    have hm := hmem c p hp
    have hspec := (hex _ hm).choose_spec.choose_spec
    show (if hm : χ c p ∈ N then ϑ (hex _ hm).choose (hex _ hm).choose_spec.choose else 0) = _
    rw [dif_pos hm]
    exact hwell _ _ _ _ hspec.1 hp hspec.2
  refine ⟨θ, fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨c, p, hp, rfl⟩ := hex m hm
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hθ c p hp]
    intro W hW
    show θ ⁻¹' W ∈ 𝓝 (χ c p)
    have hVn : chartDomain c ∩ ϑ c ⁻¹' W ∈ 𝓝 p := by
      have hcont : ContinuousAt (ϑ c) p :=
        (hϑc c).continuousAt ((isOpen_chartDomain c).mem_nhds hp)
      exact Filter.inter_mem ((isOpen_chartDomain c).mem_nhds hp) (hcont hW)
    obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 hVn
    have hopen : IsOpen (χ c '' V) := hχ.isOpen_image c hVo fun p' hp' => (hVsub hp').1
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨p, hpV, rfl⟩) ?_
    rintro _ ⟨p', hp', rfl⟩
    show θ (χ c p') ∈ W
    rw [hθ c p' (hVsub hp').1]
    exact (hVsub hp').2
  · obtain ⟨c, p, hp, rfl⟩ := hex m hm
    rw [hθ c p hp, hϑe c p hp]

/-- **Surgery on a tree clasper does not change the winding.**  In a Hausdorff manifold, a map
that realises surgery on a tree clasper without leaves for `γ` carries a closed curve in `γ` to
a closed curve that winds equally often with respect to every continuous map to the circle. -/
theorem IsSurgeryMap.sameWinding [T2Space M] {G : GraphClasper o γ} (hT : G.IsTree)
    (hl : G.numLeaves = 0) {f : M → M} (hf : G.IsSurgeryMap f) {w : M → Circle}
    (hw : Continuous w) {α : ℝ → M} (hα : Continuous α)
    (hper : Function.Periodic α (2 * Real.pi)) (hαγ : ∀ t, α t ∈ γ)
    (hfα : Continuous fun t => f (α t)) : SameWinding w α fun t => f (α t) := by
  obtain ⟨N, κ, ν, htube, ⟨K, hK, hKN, hfK⟩, -, -, hinj, -⟩ := hf
  obtain ⟨θ, hθc, hθe⟩ := htube.exists_lift_of_isTree hT hl hw
  have hNo : IsOpen N := by
    obtain ⟨ends, twist, χ, hχ, rfl, -⟩ := htube
    exact hχ.isOpen_iUnion_image
  -- the map keeps the points of the curve inside the neighbourhood
  have hfN : ∀ t, α t ∈ N → f (α t) ∈ N := by
    intro t ht
    by_cases hpK : α t ∈ K
    · by_contra hfp
      have h1 : f (f (α t)) = f (α t) := hfK _ fun h => hfp (hKN h)
      have h2 : f (α t) ∈ (tubeCores κ)ᶜ := fun h => hfp (htube.tubeCores_subset h)
      have h3 : f (α t) = α t := hinj h2 (htube.subset_compl_tubeCores (hαγ t)) h1
      rw [h3] at hfp
      exact hfp ht
    · rw [hfK _ hpK]
      exact ht
  refine ⟨fun t => θ (f (α t)) - θ (α t), continuous_iff_continuousAt.2 fun t => ?_, fun t => ?_,
    fun t => ?_⟩
  · by_cases ht : α t ∈ N
    · have c1 : ContinuousAt (fun s => θ (f (α s))) t :=
        ContinuousAt.comp (g := θ) (f := fun s => f (α s))
          (hθc.continuousAt (hNo.mem_nhds (hfN t ht))) hfα.continuousAt
      have c2 : ContinuousAt (fun s => θ (α s)) t :=
        ContinuousAt.comp (g := θ) (f := α) (hθc.continuousAt (hNo.mem_nhds ht))
          hα.continuousAt
      exact c1.sub c2
    · have hK' : α t ∈ Kᶜ := fun h => ht (hKN h)
      have hev : ∀ᶠ s in 𝓝 t, (fun s => θ (f (α s)) - θ (α s)) s = (fun _ => (0 : ℝ)) s := by
        filter_upwards [hα.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hK')] with s hs
        show θ (f (α s)) - θ (α s) = 0
        rw [hfK _ hs, sub_self]
      exact (continuousAt_const.congr (Filter.EventuallyEq.symm hev))
  · show θ (f (α (t + 2 * Real.pi))) - θ (α (t + 2 * Real.pi)) = θ (f (α t)) - θ (α t)
    rw [hper t]
  · show w (f (α t)) = w (α t) * Circle.exp (θ (f (α t)) - θ (α t))
    by_cases ht : α t ∈ N
    · rw [← hθe _ (hfN t ht), ← hθe _ ht, ← Circle.exp_add]
      congr 1
      ring
    · rw [hfK _ fun h => ht (hKN h), sub_self, Circle.exp_zero, mul_one]

end GraphClasper

namespace Link

variable {a c : ℕ} {P : Fin a × Bool → M}

/-- A closed component of a link and of a result of surgery on a tree clasper without leaves
for it wind equally often with respect to every continuous map to the circle. -/
theorem IsSurgery.sameWinding [T2Space M] {γ γ' : Link I M P c} {G : GraphClasper o γ.carrier}
    (h : γ.IsSurgery G γ') (hT : G.IsTree) (hl : G.numLeaves = 0) {w : M → Circle}
    (hw : Continuous w) (j : Fin c) : SameWinding w (γ.toFun j) (γ'.toFun j) := by
  obtain ⟨f, hf, -, hcirc⟩ := h
  have e : γ'.toFun j = fun t => f (γ.toFun j t) := funext fun t => hcirc j t
  rw [e]
  refine hf.sameWinding hT hl hw (γ.toLink.contMDiff j).continuous (γ.toLink.periodic j)
    (fun t => mem_carrier.2 (Or.inr ⟨j, t, rfl⟩)) ?_
  rw [← e]
  exact (γ'.toLink.contMDiff j).continuous

omit [IsManifold I 1 M] in
/-- A closed component of two equivalent links winds equally often with respect to every
continuous map to the circle. -/
theorem Equivalent.sameWinding {γ γ' : Link I M P c} (h : γ.Equivalent γ') {w : M → Circle}
    (hw : Continuous w) (j : Fin c) : SameWinding w (γ.toFun j) (γ'.toFun j) := by
  obtain ⟨ψ, hψ, h0, -, -, hcirc⟩ := h
  obtain ⟨φ, hφ2, hφ⟩ := hcirc j
  have hγc : Continuous (γ.toFun j) := (γ.toLink.contMDiff j).continuous
  have h1 : SameWinding w (γ.toFun j) (γ.toFun j ∘ φ) :=
    sameWinding_comp hw hγc (γ.toLink.periodic j) φ.continuous hφ2
  have hF : Continuous fun p : ℝ × ℝ => ψ p.1 (γ.toFun j (φ p.2)) :=
    hψ.continuous.comp (continuous_fst.prodMk (hγc.comp (φ.continuous.comp continuous_snd)))
  have h2 := sameWinding_of_family hw hF fun s t => by
    show ψ s (γ.toFun j (φ (t + 2 * Real.pi))) = ψ s (γ.toFun j (φ t))
    rw [hφ2 t, γ.toLink.periodic j (φ t)]
  have e0 : (fun t => ψ (0, t).1 (γ.toFun j (φ (0, t).2))) = γ.toFun j ∘ φ := by
    funext t
    show ψ 0 (γ.toFun j (φ t)) = γ.toFun j (φ t)
    rw [h0]
    rfl
  have e1 : (fun t => ψ (1, t).1 (γ.toFun j (φ (1, t).2))) = γ'.toFun j :=
    funext fun t => (hφ t).symm
  rw [e0, e1] at h2
  exact h1.trans h2

/-- A closed component of two links related by a `C_k`-move winds equally often with respect to
every continuous map to the circle. -/
theorem IsCMove.sameWinding [T2Space M] {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsCMove o k γ')
    {w : M → Circle} (hw : Continuous w) (j : Fin c) :
    SameWinding w (γ.toFun j) (γ'.toFun j) := by
  obtain ⟨T, γ₁, hT, hS, -, hs, he⟩ := h
  exact (hs.sameWinding hT hS.2 hw j).trans (he.sameWinding hw j)

/-- A closed component of two `C_k`-equivalent links winds equally often with respect to every
continuous map to the circle. -/
theorem CEquivalent.sameWinding [T2Space M] {k : ℕ} {γ γ' : Link I M P c}
    (h : CEquivalent o k γ γ') {w : M → Circle} (hw : Continuous w) (j : Fin c) :
    SameWinding w (γ.toFun j) (γ'.toFun j) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h1 | h1
    · exact h1.sameWinding hw j
    · exact h1.sameWinding hw j
  | refl x => exact SameWinding.refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end Link

end Clasper
