import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Code
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Circles
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Diagonal
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.StabilisedDiagram
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Turned
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.TwoTori
import Canon.BorderedFloer.DecoratedCurve
import Canon.BorderedFloer.Invariants.Witnesses.DiagonalModules
import Canon.BorderedFloer.TypeD.Sanity
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.BorderedFloer.DoubledBoundaryTorus
import Canon.Lemmas.BorderedFloer.GeneratorCount.Parity
import Canon.Lemmas.BorderedFloer.MoebiusCircle
import Canon.Lemmas.BorderedFloer.TorusPart.TypeD
import Canon.Lemmas.FurtherTheory.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.FurtherTheory.BorderedFloer.CodeUniqueness
import Canon.Lemmas.FurtherTheory.BorderedFloer.NiceAdmissible
import Canon.Lemmas.FloerTheory.BorderedExamples.LongChord
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.CodeTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.LoopPair
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Handles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.ReadOff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Tests for bordered Heegaard diagrams

The main example is a diagram of the solid torus whose meridian has slope one, drawn on a torus
inside it: the loops lie over the lines of integral abscissa and of integral ordinate of the plane,
the β-circle over a line of slope one.  It has three crossings and is an example of every notion of
the file.  Other circles on this torus form no diagram, a diagram of another manifold, or one
that is not nice, and neither is the diagram with the base point in another region; other codes are
not read off it, and none is read off two tori.  Drilled through the inner solid torus, a tunnel
gives a second diagram of the same manifold, with an α-circle; a part of its curves is no diagram.
On the main example the polygons are the holomorphic curves with Reeb chords.

A second, combinatorial diagram, of the solid torus whose meridian is `β`, the horizontal axis, has
a β-circle that cuts off three corners of the square and has one finger.
-/

namespace BorderedFloer.BorderedDiagramTest

noncomputable section

open BorderedFloer HeegaardFloer SolidTorus
open Set Topology

/-! ### Bordered three-manifolds -/

/-- The solid torus with its parametrised boundary is a bordered manifold: an example. -/
theorem solid_isBorderedStructure : IsBorderedStructure edge solidParam :=
  ⟨isTopologicalManifold_space, inferInstance, connectedSpace_space, nonempty_orientation_space,
    boundary_space, solidParam_spec.1, solidParam_spec.2.1, solidParam_spec.2.2⟩

/-- The torus alone is no bordered manifold: it is a surface. -/
theorem torus_not_isBorderedStructure (bd : Set (Circle × Circle))
    (φ : ℝ × ℝ → Circle × Circle) : ¬ IsBorderedStructure bd φ := fun h =>
  absurd (h.isTopologicalManifold.dim_unique TopManifold.isTopologicalManifold_torus) (by norm_num)

/-- The torus of radius one inside the solid torus is no boundary. -/
theorem inner_not_isBorderedStructure (φ : ℝ × ℝ → Space) :
    ¬ IsBorderedStructure (collar ∩ core) φ := fun h => by
  have hx : polar ⟨1, zero_le_one, one_le_two⟩ 1 1 ∈ edge := by
    rw [← boundary_space, h.boundary_eq]
    simp [collar, core, norm_polar]
  simp [edge, norm_polar] at hx

/-- The solid torus without its core circle is no bordered manifold: it is not compact. -/
theorem punctured_not_isBorderedStructure (bd : Set Punctured) (φ : ℝ × ℝ → Punctured) :
    ¬ IsBorderedStructure bd φ := fun h => not_compactSpace_punctured h.compactSpace

/-- The solid torus with a three-sphere beside it is no bordered manifold: it is not connected. -/
theorem disconnected_not_isBorderedStructure
    (bd : Set (Space ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (φ : ℝ × ℝ → Space ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsBorderedStructure bd φ := fun h => by
  have := h.connectedSpace
  have := connectedSpace_space.toNonempty
  have hr := IsClopen.eq_univ (isClopen_range_inl
    (X := Space) (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (range_nonempty _)
  obtain ⟨x, hx⟩ :=
    hr.ge (mem_univ (Sum.inr ⟨EuclideanSpace.single 0 1, by simp⟩))
  cases hx

/-- The three-sphere with a torus attached as boundary is no bordered manifold: it is not
Hausdorff. -/
theorem doubled_not_isBorderedStructure (bd : Set Doubled) (φ : ℝ × ℝ → Doubled) :
    ¬ IsBorderedStructure bd φ := fun h => not_t2Space_doubled h.isTopologicalManifold.2.1

/-- The Möbius band times the circle, whose boundary is one torus, is no bordered manifold: it is
not orientable. -/
theorem moebius_not_isBorderedStructure (bd : Set MoebiusCircle.Space)
    (φ : ℝ × ℝ → MoebiusCircle.Space) : ¬ IsBorderedStructure bd φ := fun h =>
  MoebiusCircle.not_nonempty_orientation h.orientable

/-- A manifold without boundary, such as the three-sphere, is no bordered manifold, whatever torus
is drawn in it. -/
theorem closed_not_isBorderedStructure {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (bd : Set M) (φ : ℝ × ℝ → M) :
    ¬ IsBorderedStructure bd φ := fun h =>
  (range_nonempty φ).ne_empty (h.range_eq.trans
    (h.boundary_eq.symm.trans TopManifold.boundary_eq_empty_of_chartedSpace))

/-- A constant map is no parametrisation, and an empty boundary has none. -/
theorem constant_not_isBorderedStructure {M : Type} [TopologicalSpace M] (bd : Set M) (c : M) :
    ¬ IsBorderedStructure bd (fun _ => c) ∧
      ∀ φ : ℝ × ℝ → M, ¬ IsBorderedStructure (∅ : Set M) φ := by
  refine ⟨fun h => ?_, fun φ h => (Set.range_nonempty φ).ne_empty h.range_eq⟩
  obtain ⟨i, j, hij⟩ := (h.apply_eq_iff (1 / 2, 0) (0, 0)).1 rfl
  simp [Prod.ext_iff] at hij
  have : (2 * i : ℤ) = 1 := by exact_mod_cast (by linarith [hij.1] : (2 : ℝ) * i = 1)
  omega

/-- The parametrisation makes the boundary a torus: it induces a homeomorphism. -/
theorem nonempty_homeomorph_torus {M : Type} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M}
    (h : IsBorderedStructure bd φ) : Nonempty (bd ≃ₜ Circle × Circle) := by
  have := h.isTopologicalManifold.2.1
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let q : ℝ × ℝ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    Prod.map QuotientAddGroup.mk QuotientAddGroup.mk
  have hq : IsOpenQuotientMap q :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have key : ∀ x y, q x = q y ↔ φ x = φ y := fun x y => by
    rw [h.apply_eq_iff]
    simp [q, Prod.ext_iff, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff,
      sub_eq_iff_eq_add', eq_comm]
  let F : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → bd := fun p =>
    ⟨φ (Function.surjInv hq.surjective p), h.range_eq ▸ mem_range_self _⟩
  have hF : ∀ x, F (q x) = ⟨φ x, h.range_eq ▸ mem_range_self x⟩ := fun x =>
    Subtype.ext ((key _ _).1 (Function.surjInv_eq hq.surjective _))
  have hc : Continuous F := hq.isQuotientMap.continuous_iff.2
    ((h.continuous.subtype_mk _).congr fun x => (hF x).symm)
  have hb : Function.Bijective F := by
    refine ⟨fun p p' e => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ := hq.surjective p
      obtain ⟨x', rfl⟩ := hq.surjective p'
      rw [hF, hF] at e
      exact (key _ _).2 (congrArg Subtype.val e)
    · obtain ⟨x, rfl⟩ : y ∈ range φ := h.range_eq ▸ hy
      exact ⟨q x, hF x⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb) hc).symm.trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
      (AddCircle.homeomorphCircle one_ne_zero))⟩

/-- Exchanging the two axes gives the bordered manifold of the other orientation. -/
theorem swap_isBorderedStructure {M : Type} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M}
    (h : IsBorderedStructure bd φ) : IsBorderedStructure bd (φ ∘ Prod.swap) :=
  { h with
    continuous := h.continuous.comp continuous_swap
    range_eq := by rw [Prod.swap_surjective.range_comp, h.range_eq]
    apply_eq_iff := fun x y => by
      rw [Function.comp_apply, Function.comp_apply, h.apply_eq_iff]
      constructor
      · rintro ⟨i, j, e⟩
        exact ⟨j, i, Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)⟩
      · rintro ⟨i, j, rfl⟩
        exact ⟨j, i, rfl⟩ }

/-! ### Bordered diagrams -/

/-- The curves on the torus are a bordered diagram: an example. -/
theorem solid_isBorderedDiagram :
    IsBorderedDiagram surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop (chart 0)
      solidPoint where
  nonempty_homeomorph := nonempty_homeomorph_surface
  upper := ⟨solidBeta_spec, fun j j' h => (h (Fin.ext (by omega))).elim⟩
  lower := ⟨fun i => i.elim0, fun i => i.elim0⟩
  loops := ⟨fun s => ⟨(solidLoop_spec.1 s).1, (solidLoop_spec.1 s).2, fun i => i.elim0⟩,
    solidLoop_spec.2⟩
  isCrossingChart := isCrossingChart_zero
  ends := solid_ends areCharts_chart
  basepoint := ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, rfl⟩
  transverse := solid_transverse
  connected := ⟨isConnected_upper, isConnected_lower⟩

/-- A parallel of the core as β-circle gives another bordered diagram on the same torus. -/
theorem longitude_isBorderedDiagram :
    IsBorderedDiagram surface (fun i : Fin 0 => i.elim0) longitude solidLoop (chart 0)
      solidPoint :=
  { solid_isBorderedDiagram with
    upper := ⟨longitude_spec.1, fun j j' h => (h (Fin.ext (by omega))).elim⟩
    transverse := longitude_transverse
    connected := ⟨longitude_spec.2, isConnected_lower⟩ }

/-- A small β-circle, which bounds a disc of the surface, is allowed in no diagram. -/
theorem smallCircle_not_isBorderedDiagram (e : OpenPartialHomeomorph surface ℂ) (z : Space) :
    ¬ IsBorderedDiagram surface (fun i : Fin 0 => i.elim0) smallCircle solidLoop e z := fun h => by
  have hl : solidLoop 0 1 ∈ surface \ ⋃ j, range (smallCircle j) := by
    refine ⟨(solidLoop_spec.1 0).2 ⟨1, rfl⟩, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (smallCircle_spec j).2 (Or.inr (mem_iUnion.2 ⟨0, 1, rfl⟩)) hj
  obtain ⟨w, hw, hwl⟩ := subset_of_middle_mem h.isConnected_upper.isPreconnected Subset.rfl
    ⟨middle_mem.1, fun h => middle_mem.2 (Or.inr h)⟩ hl
  obtain ⟨h1, -⟩ := small_coord (Metric.ball_subset_closedBall hw)
  exact not_int_of_between 0 (by rw [Int.cast_zero]; linarith) (by rw [Int.cast_zero]; linarith)
    ((mem_loop_zero w).1 ⟨1, hwl.symm⟩)

/-- A β-circle that touches a loop without crossing it is allowed in no diagram. -/
theorem tangentCircle_not_isBorderedDiagram (e : OpenPartialHomeomorph surface ℂ) (z : Space) :
    ¬ IsBorderedDiagram surface (fun i : Fin 0 => i.elim0) tangentCircle solidLoop e z := fun h =>
  tangentCircle_touches.2 (h.transverse _ tangentCircle_touches.1)

/-- A β-circle through the common point of the loops is allowed in no diagram. -/
theorem beta_through_point_not_isBorderedDiagram (e : OpenPartialHomeomorph surface ℂ) (z : Space) :
    ¬ IsBorderedDiagram surface (fun i : Fin 0 => i.elim0)
      (fun _ u => polar ⟨1, zero_le_one, one_le_two⟩ u 1) solidLoop e z := fun h => by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  refine h.notMem_upper h0 (mem_iUnion.2 ⟨0, 1, ?_⟩)
  have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
  rw [h.isCrossingChart.2.1]
  simp [solidLoop, annulus, h1]

section General

variable {M : Type} [TopologicalSpace M] {S : Set M}

/-- A simple closed curve that comes back to its base point along a ray of a chart leaves it along
the opposite ray. -/
theorem exists_start {c : OpenPartialHomeomorph S ℂ} (hc : c.target = Metric.ball 0 1)
    {γ : Circle → M} (hγ : IsEmbedding γ) (hS : range γ ⊆ S) (h1 : ((c.symm 0 : S) : M) = γ 1)
    {u : ℂ} (hu1 : ‖u‖ = 1)
    (hu : ∀ x ∈ Metric.ball (0 : ℂ) 1, ((c.symm x : S) : M) ∈ range γ → ∃ r : ℝ, x = r * u)
    (hend : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      γ (Circle.exp (2 * Real.pi * -t)) = ((c.symm (r * u) : S) : M)) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      γ (Circle.exp (2 * Real.pi * t)) = ((c.symm (-(r * u)) : S) : M) := by
  have hinv : IsEmbedding fun u : Circle => γ u⁻¹ := hγ.comp (Homeomorph.inv Circle).isEmbedding
  have hr : range (fun u : Circle => γ u⁻¹) = range γ := (Equiv.inv Circle).surjective.range_comp γ
  obtain ⟨σ, hσ, ε', hε', h'⟩ := exists_sign hc hinv (hr ▸ hS) (by simpa using h1) (hr ▸ hu) one_pos
  simp only [mul_neg, Circle.exp_neg, inv_inv] at h'
  have hmem : ∀ r : ℝ, (σ * r * u : ℂ) ∈ Metric.ball (0 : ℂ) 1 → 0 < r → r < 1 := fun r h hr0 => by
    have h2 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rwa [mem_ball_zero_iff, norm_mul, norm_mul, hu1, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, h2, one_mul, Real.norm_of_nonneg hr0.le] at h
  rcases hσ with rfl | rfl
  · exfalso
    obtain ⟨ε, hε, h⟩ := hend
    let δ := min (min ε ε') (1 / 2) / 2
    have hδ : 0 < δ ∧ δ < ε ∧ δ < ε' ∧ δ < 1 / 2 := by
      have := lt_min (lt_min hε hε') (show (0 : ℝ) < 1 / 2 by norm_num)
      have h1 := min_le_left (min ε ε') (1 / 2)
      have h2 := min_le_right (min ε ε') (1 / 2)
      have h3 := min_le_left ε ε'
      have h4 := min_le_right ε ε'
      refine ⟨by positivity, ?_, ?_, ?_⟩ <;> simp only [δ] <;> linarith
    -- the curve near its base point lies on the ray
    have hray : ∀ t ∈ Icc (-δ) δ, ∃ r : ℝ, 0 ≤ r ∧ (r = 0 → t = 0) ∧ (r * u : ℂ) ∈ c.target ∧
        γ (Circle.exp (2 * Real.pi * t)) = ((c.symm (r * u) : S) : M) := fun t ht => by
      rcases lt_trichotomy t 0 with h0 | rfl | h0
      · obtain ⟨r, hr, e⟩ := h (-t) ⟨by linarith, by linarith [ht.1]⟩
        refine ⟨r, hr.1.le, fun h => (hr.1.ne' h).elim, ?_, by simpa using e⟩
        rw [hc, mem_ball_zero_iff, norm_mul, hu1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le]
        exact hr.2
      · exact ⟨0, le_rfl, fun _ => rfl, by simp [hc], by simpa using h1.symm⟩
      · obtain ⟨r, hr, hb, e⟩ := h' t ⟨h0, by linarith [ht.2]⟩
        exact ⟨r, hr.le, fun h => (hr.ne' h).elim, by simpa [hc] using hb, by simpa using e⟩
    let k : ℝ → S := fun t => ⟨γ (Circle.exp (2 * Real.pi * t)), hS ⟨_, rfl⟩⟩
    let f : ℝ → ℝ := fun t => (c (k t) * starRingEnd ℂ u).re
    have hf : ∀ t ∈ Icc (-δ) δ, k t ∈ c.source ∧ c (k t) = f t * u ∧ 0 ≤ f t ∧ (f t = 0 → t = 0) :=
      fun t ht => by
        obtain ⟨r, hr, hr0, hm, e⟩ := hray t ht
        have hk : k t = c.symm (r * u) := Subtype.ext e
        have hck : c (k t) = r * u := by rw [hk, c.right_inv hm]
        have hfr : f t = r := by
          simp only [f]
          rw [hck, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]
          simp
        exact ⟨hk ▸ c.map_target hm, hfr ▸ hck, hfr ▸ hr, hfr ▸ hr0⟩
    have hk : Continuous k := (hγ.continuous.comp (by fun_prop)).subtype_mk _
    have hfc : ContinuousOn f (Icc (-δ) δ) :=
      Complex.continuous_re.comp_continuousOn ((c.continuousOn.comp hk.continuousOn
        fun t ht => (hf t ht).1).mul continuousOn_const)
    have hinj : InjOn f (Icc (-δ) δ) := fun t ht t' ht' e => by
      have e1 := c.injOn (hf t ht).1 (hf t' ht').1 (by rw [(hf t ht).2.1, (hf t' ht').2.1, e])
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hγ.injective (congrArg Subtype.val e1))
      have e2 : t = t' + n := by nlinarith [Real.pi_pos]
      have h5 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
        constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
      norm_cast at h5
      rw [e2, show n = 0 by omega, Int.cast_zero, add_zero]
    have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.1.le⟩
    have hl : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
    have hr : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
    have hf0 : f 0 = 0 := by
      have : k 0 = c.symm 0 := Subtype.ext (by simp [k, h1])
      simp [f, this, c.right_inv (hc ▸ Metric.mem_ball_self one_pos)]
    rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hinj with h | h
    · linarith [h hl h0 (by linarith), (hf _ hl).2.2.1]
    · linarith [h h0 hr hδ.1, (hf _ hr).2.2.1]
  · refine ⟨ε', hε', fun t ht => ?_⟩
    obtain ⟨r, hr0, hb, hr⟩ := h' t ht
    exact ⟨r, ⟨hr0, hmem r hb hr0⟩, by rw [hr]; push_cast; ring_nf⟩

variable {g : ℕ} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {e : OpenPartialHomeomorph S ℂ} {z : M}

/-- The loops leave their common point along the negative axes.  So along the boundary circle, with
the surface on the left, come after the base point the end of `l 0`, the start of `l 1`, the start
of `l 0` and the end of `l 1`. -/
theorem starts (h : IsBorderedDiagram S a b l e z) : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∃ r ∈ Ioo (0 : ℝ) 1,
      l 0 (Circle.exp (2 * Real.pi * t)) = ((e.symm (-r : ℂ) : S) : M)) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1,
      l 1 (Circle.exp (2 * Real.pi * t)) = ((e.symm (-(r * Complex.I)) : S) : M) := by
  obtain ⟨ε, hε, hend⟩ := h.ends
  obtain ⟨ht, h0, hax⟩ := h.isCrossingChart
  obtain ⟨ε₀, hε₀, h1⟩ := exists_start (u := 1) ht (h.loops.1 0).1 (h.loops.1 0).2.1 h0 (by simp)
    (fun x hx hxl => ⟨x.re, Complex.ext (by simp) (by simpa using (hax x hx).1.1 hxl)⟩)
    ⟨ε, hε, fun t ht => by simpa using (hend t ht).1⟩
  obtain ⟨ε₁, hε₁, h2⟩ := exists_start (u := Complex.I) ht (h.loops.1 1).1 (h.loops.1 1).2.1
    (h0.trans h.loops.2.2.symm) (by simp)
    (fun x hx hxl => ⟨x.im, Complex.ext (by simpa using (hax x hx).2.1 hxl) (by simp)⟩)
    ⟨ε, hε, fun t ht => (hend t ht).2⟩
  exact ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun t ht =>
    ⟨by simpa using h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
      h2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩⟩

/-- The order and the directions of the loops are part of the diagram: in the same chart no diagram
is left when the loops are exchanged or reversed. -/
theorem loops_ordered (h : IsBorderedDiagram S a b l e z) (z' : M) :
    ¬ IsBorderedDiagram S a b ![l 1, l 0] e z' ∧
      ¬ IsBorderedDiagram S a b (fun s u => l s u⁻¹) e z' := by
  have ht := h.isCrossingChart.1
  have hinj : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      ((e.symm x : S) : M) = ((e.symm y : S) : M) → x = y := fun x hx y hy hxy =>
    e.symm.injOn (by rwa [e.symm_source, ht]) (by rwa [e.symm_source, ht]) (Subtype.ext hxy)
  constructor <;> intro h'
  · have hx : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have h1 := (h.isCrossingChart.2.2 _ hx).1.2 (by norm_num)
    have h2 := (h'.isCrossingChart.2.2 _ hx).2.1 h1
    norm_num at h2
  · obtain ⟨ε, hε, h1⟩ := starts h
    obtain ⟨ε', hε', h2⟩ := h'.ends
    have ht := lt_min hε hε'
    obtain ⟨r, hr, e1⟩ := (h1 (min ε ε' / 2) ⟨by linarith, by linarith [min_le_left ε ε']⟩).1
    obtain ⟨r', hr', e2⟩ := (h2 (min ε ε' / 2) ⟨by linarith, by linarith [min_le_right ε ε']⟩).1
    rw [mul_neg, Circle.exp_neg, inv_inv, e1] at e2
    have hb : ∀ r ∈ Ioo (0 : ℝ) 1, ((r : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := fun r hr => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have e3 := congrArg Complex.re (hinj (-r) (by simpa using hb r hr) r' (hb r' hr') e2)
    simp at e3
    linarith [hr.1, hr'.1]

/-- The base point is on the boundary circle of the surface, next to the disc that is taken out, and
off all curves. -/
theorem basepoint_spec (h : IsBorderedDiagram S a b l e z) :
    z ∈ closure (S \ borderedSurface S e) ∧
      z ∈ borderedSurface S e \ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) := by
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h.basepoint
  have hn : ‖Complex.exp (θ * Complex.I) / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hb : Complex.exp (θ * Complex.I) / 2 ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (by rw [hn]; norm_num)
  refine ⟨?_, ⟨Subtype.coe_prop _, ?_⟩, ?_⟩
  · have hc : ContinuousAt (fun x => ((e.symm x : S) : M)) (Complex.exp (θ * Complex.I) / 2) :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt_symm (h.isCrossingChart.1 ▸ hb))
    refine closure_mono (image_subset_iff.2 fun x hx => ?_) (mem_closure_image hc
      (s := Metric.ball (0 : ℂ) (1 / 2)) (by rw [closure_ball _ (by norm_num)]; simp))
    exact ⟨Subtype.coe_prop _, fun h' => h'.2 ⟨x, hx, rfl⟩⟩
  · rintro ⟨x, hx, hxe⟩
    have hx1 : x ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hx
    have := e.symm.injOn (x₁ := x) (by rw [e.symm_source, h.isCrossingChart.1]; exact hx1)
      (by rw [e.symm_source, h.isCrossingChart.1]; exact hb) (Subtype.ext hxe)
    rw [this, mem_ball_zero_iff, hn] at hx
    exact lt_irrefl _ hx
  · rintro (hA | hB)
    · have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
      rcases (h.mem_lower_iff hb).1 hA with h' | h'
      · simp [Complex.exp_ofReal_mul_I_im] at h'
        exact hs.ne' h'
      · simp [Complex.exp_ofReal_mul_I_re] at h'
        exact hc.ne' h'
    · exact h.notMem_upper hb hB

/-- On the surface with boundary the α-circles and the two arcs are pairwise disjoint, and so are
the β-circles. -/
theorem curves_disjoint (h : IsBorderedDiagram S a b l e z) :
    (Pairwise fun c c' : Fin g ⊕ Fin 2 =>
      Disjoint (borderedSurface S e ∩ range (Sum.elim a l c))
        (borderedSurface S e ∩ range (Sum.elim a l c'))) ∧
      Pairwise fun j j' => Disjoint (range (b j)) (range (b j')) := by
  have hp : ∀ x ∈ borderedSurface S e, x ∉ range (l 0) ∩ range (l 1) := fun x hx hl =>
    hx.2 ⟨0, Metric.mem_ball_self (by norm_num),
      h.isCrossingChart.2.1.trans (h.loops.2.1 ▸ hl : x ∈ ({l 0 1} : Set M)).symm⟩
  refine ⟨?_, h.upper.2⟩
  rintro (i | s) (i' | s') hne
  · exact (h.lower.2 (Sum.inl_injective.ne_iff.1 hne)).mono inter_subset_right inter_subset_right
  · exact ((h.loops.1 s').2.2 i).mono inter_subset_right inter_subset_right
  · exact ((h.loops.1 s).2.2 i').symm.mono inter_subset_right inter_subset_right
  · refine disjoint_left.2 fun x hx hx' => hp x hx.1 ?_
    have hs : s ≠ s' := Sum.inr_injective.ne_iff.1 hne
    fin_cases s <;> fin_cases s'
    exacts [(hs rfl).elim, ⟨hx.2, hx'.2⟩, ⟨hx'.2, hx.2⟩, (hs rfl).elim]

/-- A β-circle meets an α-circle in isolated points only; so it is none of the α-circles. -/
theorem range_upper_ne_range_lower (h : IsBorderedDiagram S a b l e z) (i : Fin g)
    (j : Fin (g + 1)) : range (b j) ≠ range (a i) := by
  intro hr
  obtain ⟨c, hc, h0, hax⟩ := h.transverse (a i 1)
    ⟨Or.inl (mem_iUnion.2 ⟨i, 1, rfl⟩), mem_iUnion.2 ⟨j, hr ▸ mem_range_self 1⟩⟩
  obtain ⟨ha, haS⟩ := h.lower.1 i
  let x : Circle → S := fun u => ⟨a i u, (haS ⟨u, rfl⟩).1⟩
  have hx : Continuous x := ha.continuous.subtype_mk _
  have h1 : x 1 ∈ c.source := by
    rw [← show c.symm 0 = x 1 from Subtype.ext h0]
    exact c.map_target (hc ▸ Metric.mem_ball_self one_pos)
  have h2 : ∀ᶠ u in 𝓝[≠] (1 : Circle), False := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (hx.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds h1))] with u hu hus
    have hz := hax (c (x u)) (hc ▸ c.map_source hus)
    rw [c.left_inv hus] at hz
    have h3 : c (x u) = 0 := Complex.ext
      (hz.2.1 (mem_iUnion.2 ⟨j, hr.ge ⟨u, rfl⟩⟩)) (hz.1.1 (Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩)))
    refine hu (ha.injective ?_)
    rw [← h0, ← h3, c.left_inv hus]
  have : Nontrivial Circle := ⟨⟨_, _, Circle.exp_pi_ne_one⟩⟩
  exact h2.exists.elim fun _ h => h

end General

/-- The bordered diagrams of the holomorphic theory, drawn on a closed Riemann surface with a
puncture, are bordered diagrams once the arcs are closed up to loops through the puncture. -/
theorem analytic_isBorderedDiagram
    (H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle) :
    ∃ l e z, (∀ s, range (l s) = range (H.arc s)) ∧ IsBorderedDiagram (univ : Set H.Surface) H.alpha
      (FloerTheory.BorderedUniqueness.upperCircles H) l e z := by
  obtain ⟨l, hl⟩ := FloerTheory.BorderedUniqueness.exists_isLoopPair H
  obtain ⟨e, z, h⟩ := FurtherTheory.BorderedCode.exists_isBorderedDiagram H hl
  exact ⟨l, e, z, fun s => (hl s).2.1, h⟩

/-- There are bordered diagrams with any number of α-circles. -/
theorem exists_isBorderedDiagram_alpha (g : ℕ) : ∃ (M : Type) (_ : TopologicalSpace M)
    (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M)
    (e : OpenPartialHomeomorph (univ : Set M) ℂ) (z : M), IsBorderedDiagram univ a b l e z := by
  obtain ⟨H, rfl⟩ := FloerTheory.BorderedUniqueness.exists_alphaCount_eq g
  obtain ⟨l, e, z, -, h⟩ := analytic_isBorderedDiagram H
  exact ⟨_, _, _, _, _, _, _, h⟩

/-- A tunnel through the inner solid torus gives a surface of genus two, with an α-circle round the
wall of the tunnel and a second β-circle across it: an example with an α-circle. -/
theorem stabilised_isBorderedDiagram :
    IsBorderedDiagram stabilisedSurface stabilisedAlpha stabilisedBeta solidLoop stabilisedChart
      ((stabilisedChart.symm (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) / 2) :
        stabilisedSurface) : Space) where
  nonempty_homeomorph := nonempty_homeomorph_inter exists_homeomorph_drilled
  upper := stabilisedBeta_spec
  lower := ⟨stabilisedAlpha_spec, fun i i' h => (h (Subsingleton.elim i i')).elim⟩
  loops := ⟨stabilisedLoop_spec, solidLoop_spec.2⟩
  isCrossingChart := isCrossingChart_stabilisedChart
  ends := stabilised_ends
  basepoint := ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, rfl⟩
  transverse := stabilised_transverse
  connected := stabilised_connected

/-- The genus of the surface is one more than the number of α-circles: on the surface of genus two
the loops with a single β-circle are no diagram, although neither separates the surface. -/
theorem fewCurves_not_isBorderedDiagram (e : OpenPartialHomeomorph stabilisedSurface ℂ)
    (z : Space) :
    ¬ IsBorderedDiagram stabilisedSurface (fun i : Fin 0 => i.elim0)
      (fun _ : Fin (0 + 1) => stabilisedBeta 1) solidLoop e z := fun h => by
  obtain ⟨f⟩ := h.nonempty_homeomorph
  obtain ⟨f'⟩ := stabilised_isBorderedDiagram.nonempty_homeomorph
  obtain ⟨k⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (0 + 1)
  obtain ⟨k'⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (1 + 1)
  exact absurd (Surface.eq_of_homeomorph_standard (k.symm.trans ((f.symm.trans f').trans k')))
    (by decide)

/-! ### Diagrams of a parametrised manifold -/

/-- The diagram of the solid torus: an example. -/
theorem solid_isBorderedDiagramOf :
    IsBorderedDiagramOf edge solidParam 0 collar core (fun i => i.elim0) solidBeta solidLoop where
  isBorderedStructure := solid_isBorderedStructure
  exists_isBorderedDiagram := ⟨_, _, solid_isBorderedDiagram⟩
  union_eq_univ := pieces_spec.2.1
  isClosed := pieces_spec.1
  exists_homeomorph := exists_homeomorph_inner
  disjoint_boundary := pieces_spec.2.2
  upper_bounds := fun _ => ⟨disc, disc_spec⟩
  exists_cut := by
    obtain ⟨G, h1, h2, h3⟩ := exists_cut_inner
    refine ⟨fun i => i.elim0, G, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, h1, h2, ?_⟩
    rwa [iUnion_of_empty (fun i : Fin 0 => range _), union_empty]

/-- The solid torus has a diagram with an α-circle, which bounds a disc across the tunnel. -/
theorem stabilised_isBorderedDiagramOf :
    IsBorderedDiagramOf edge solidParam 1 joinedCollar drilledCore stabilisedAlpha stabilisedBeta
      solidLoop where
  isBorderedStructure := solid_isBorderedStructure
  exists_isBorderedDiagram := ⟨_, _, stabilised_isBorderedDiagram⟩
  union_eq_univ := stabilisedPieces_spec.2.1
  isClosed := stabilisedPieces_spec.1
  exists_homeomorph := exists_homeomorph_drilled
  disjoint_boundary := stabilisedPieces_spec.2.2
  upper_bounds := stabilised_upper_bounds
  exists_cut := stabilised_exists_cut

/-- A parallel of the core is a bordered diagram on the same torus, but not one of this manifold: it
bounds no disc in the inner solid torus. -/
theorem longitude_not_isBorderedDiagramOf :
    ¬ IsBorderedDiagramOf edge solidParam 0 collar core (fun i => i.elim0) longitude solidLoop :=
  fun h => by
    obtain ⟨F, hF, -, -, hb⟩ := h.upper_bounds 0
    exact no_retraction (fun z => (F z).2) (continuous_snd.comp hF.continuous)
      fun z u e => congrArg Prod.snd (hb z u e)

/-- The loops follow the axes of the parametrisation: the curves are no diagram of the solid torus
with the two axes exchanged. -/
theorem swap_not_isBorderedDiagramOf :
    ¬ IsBorderedDiagramOf edge (solidParam ∘ Prod.swap) 0 collar core (fun i => i.elim0) solidBeta
      solidLoop := fun h => by
  obtain ⟨-, G, -, -, -, hG, -⟩ := h.exists_cut
  obtain ⟨hemb, -, -, -, h0, h1⟩ := hG 0
  refine not_homotopic_inv (fun q => (G 0 q).2) (continuous_snd.comp hemb.continuous)
    (fun u => ?_) fun u => ?_
  · simp [h0, solidLoop, annulus, polar]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    have e : t = 2 * Real.pi * (t / (2 * Real.pi)) := by field_simp
    rw [e, h1]
    simp [axisPoint, solidParam, polar, Circle.exp_neg]

/-! ### Codes -/

theorem middle_mem_face : (torusMap middle : Space) ∈ face 0 :=
  ⟨middle, by norm_num [middle, piece], rfl⟩

/-- The crossings and charts of the solid torus show its code. -/
theorem solid_isBorderedCodeAt :
    IsBorderedCodeAt surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0 solidEdge solidLow
      solidUp solidBase crossing chart (torusMap middle) := by
  have h := (solid_corners subset_rfl areCharts_chart middle_mem_face
    ((face_subset 0).trans sdiff_subset)).2
  exact ⟨solid_points, fun p => solid_curves, solid_charts areCharts_chart,
    solid_ends areCharts_chart, solid_coherent isAlmostAll_surface areCharts_chart,
    solid_arcs isAlmostAll_surface areCharts_chart, (h (0, 0)).2 rfl,
    fun d => (by decide : ∀ d, d ∈ solidBase ↔ pieceOf d = 0) d |>.trans (h d).symm⟩

/-- The code of the diagram of the solid torus, read off it: an example. -/
theorem solid_isBorderedCode :
    IsBorderedCode surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0 solidEdge solidLow
      solidUp solidBase :=
  ⟨_, _, _, solid_isBorderedCodeAt⟩

section General

variable {M : Type} [TopologicalSpace M] {m m' g : ℕ} {S : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {e : OpenPartialHomeomorph S ℂ} {z : M}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4} {low' : Fin m' → Fin g ⊕ Fin 2}
  {up' : Fin m' → Fin (g + 1)} {P' : Finset (Fin m' × ZMod 4)}

/-- The two rays that bound a quarter are in its closure. -/
theorem ray_mem_closure_sector (j : ZMod 4) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (r * Complex.I ^ j.val : ℂ) ∈ closure (sector j) ∩ closure (sector (j - 1)) := by
  have key : ∀ k : ZMod 4, ∀ x : ℂ, ‖x‖ < 1 → 0 ≤ (x * (-Complex.I) ^ k.val).re →
      0 ≤ (x * (-Complex.I) ^ k.val).im → x ∈ closure (sector k) := fun k x h0 h1 h2 => by
    let y : ℂ := (⟨1 / 4, 1 / 4⟩ : ℂ) * Complex.I ^ k.val
    have hI : Complex.I ^ k.val * (-Complex.I) ^ k.val = 1 := by
      rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
    have hy : y * (-Complex.I) ^ k.val = ⟨1 / 4, 1 / 4⟩ := by rw [mul_assoc, hI, mul_one]
    have hyn : ‖y‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      norm_num
    refine closure_mono ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 h0)
      (mem_ball_zero_iff.2 hyn) hs.le ht.le hst), ?_, ?_⟩ <;>
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, hy] <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      positivity
  have hn : ‖(r * Complex.I ^ j.val : ℂ)‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hI : ∀ k : ZMod 4, Complex.I ^ k.val * (-Complex.I) ^ k.val = 1 := fun k => by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  refine ⟨key j _ hn ?_ ?_, key (j - 1) _ hn ?_ ?_⟩
  · simp [mul_assoc, hI, hr.1.le]
  · simp [mul_assoc, hI]
  all_goals
    have hs : Complex.I ^ j.val = Complex.I * Complex.I ^ (j - 1).val := by
      rw [← pow_succ', Complex.I_pow_eq_pow_mod ((j - 1).val + 1)]
      congr 1
      exact (by decide : ∀ j : ZMod 4, j.val = ((j - 1).val + 1) % 4) j
    simp [hs, mul_assoc, hI, hr.1.le]

/-- Round the common point of the loops come, counterclockwise, the corner `0` of the base point,
the end of the loop `l 1`, the corner `1`, the start of `l 0`, the corner `2`, the start of `l 1`,
the corner `3` and the end of `l 0`.  So the loop `l 0` separates the corners `0, 1` from
`2, 3`. -/
theorem corners_between_loops (hd : IsBorderedDiagram S a b l e z) {pt : Fin m → M}
    {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      l 1 (Circle.exp (2 * Real.pi * -t)) ∈
        closure (cornerSet (c p₀) 0) ∩ closure (cornerSet (c p₀) 1) ∧
      l 0 (Circle.exp (2 * Real.pi * t)) ∈
        closure (cornerSet (c p₀) 1) ∩ closure (cornerSet (c p₀) 2) ∧
      l 1 (Circle.exp (2 * Real.pi * t)) ∈
        closure (cornerSet (c p₀) 2) ∩ closure (cornerSet (c p₀) 3) ∧
      l 0 (Circle.exp (2 * Real.pi * -t)) ∈
        closure (cornerSet (c p₀) 3) ∩ closure (cornerSet (c p₀) 0) := by
  obtain ⟨⟨-, hp, -⟩, -, hch, ⟨ε, hε, hend⟩, -⟩ := h
  obtain ⟨ht, h0, hax⟩ := hch p₀
  simp only [if_true] at hax
  rw [hp] at h0
  obtain ⟨ε₀, hε₀, h1⟩ := exists_start (u := 1) ht (hd.loops.1 0).1 (hd.loops.1 0).2.1 h0 (by simp)
    (fun x hx hxl => ⟨x.re, Complex.ext (by simp) (by simpa using (hax x hx).1.1 hxl)⟩)
    ⟨ε, hε, fun t ht => by simpa using (hend t ht).1⟩
  obtain ⟨ε₁, hε₁, h2⟩ := exists_start (u := Complex.I) ht (hd.loops.1 1).1 (hd.loops.1 1).2.1
    (h0.trans hd.loops.2.2.symm) (by simp)
    (fun x hx hxl => ⟨x.im, Complex.ext (by simpa using (hax x hx).2.1.1 hxl) (by simp)⟩)
    ⟨ε, hε, fun t ht => (hend t ht).2⟩
  have key : ∀ (j : ZMod 4) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      (((c p₀).symm (r * Complex.I ^ j.val) : S) : M) ∈
        closure (cornerSet (c p₀) (j - 1)) ∩ closure (cornerSet (c p₀) j) := fun j r hr => by
    have hx : (r * Complex.I ^ j.val : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hc : ContinuousAt (fun x => (((c p₀).symm x : S) : M)) (r * Complex.I ^ j.val) :=
      continuous_subtype_val.continuousAt.comp ((c p₀).continuousAt_symm (ht ▸ hx))
    exact ⟨mem_closure_image hc (ray_mem_closure_sector j hr).2,
      mem_closure_image hc (ray_mem_closure_sector j hr).1⟩
  refine ⟨min ε (min ε₀ ε₁), lt_min hε (lt_min hε₀ hε₁), fun t ht => ?_⟩
  have h3 : t ∈ Ioo 0 ε := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have h4 := ht.2.trans_le (min_le_right ε (min ε₀ ε₁))
  obtain ⟨⟨r₀, hr₀, e₀⟩, r₁, hr₁, e₁⟩ := hend t h3
  obtain ⟨r₂, hr₂, e₂⟩ := h1 t ⟨ht.1, h4.trans_le (min_le_left _ _)⟩
  obtain ⟨r₃, hr₃, e₃⟩ := h2 t ⟨ht.1, h4.trans_le (min_le_right _ _)⟩
  have k₀ := key 0 r₀ hr₀
  have k₁ := key 1 r₁ hr₁
  have k₂ := key 2 r₂ hr₂
  have k₃ := key 3 r₃ hr₃
  rw [show (0 : ZMod 4).val = 0 from rfl, pow_zero, mul_one] at k₀
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one] at k₁
  rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq, mul_neg_one] at k₂
  rw [show (3 : ZMod 4).val = 3 from rfl, Complex.I_pow_three, mul_neg] at k₃
  rw [e₀, e₁, e₂, e₃, mul_one]
  exact ⟨k₁, k₂, k₃, k₀⟩

/-- The code of a bordered diagram is unique up to the numbering of the crossings and half turns at
the crossings other than the extra one, where the labels are fixed. -/
theorem code_unique (hd : IsBorderedDiagram S a b l e z)
    (h : IsBorderedCode S a b l p₀ edge low up P)
    (h' : IsBorderedCode S a b l p₀' edge' low' up' P') :
    ∃ (σ : Fin m ≃ Fin m') (r : Fin m → ZMod 4), σ p₀ = p₀' ∧ r p₀ = 0 ∧
      (∀ p, r p = 0 ∨ r p = 2) ∧ (∀ p, p ≠ p₀ → low' (σ p) = low p ∧ up' (σ p) = up p) ∧
      (∀ d, edge' (σ d.1, d.2 + r d.1) = (σ (edge d).1, (edge d).2 + r (edge d).1)) ∧
      ∀ d, (σ d.1, d.2 + r d.1) ∈ P' ↔ d ∈ P := by
  obtain ⟨pt, c, w, h⟩ := h
  obtain ⟨pt', c', w', h'⟩ := h'
  obtain ⟨σ, r, e, -⟩ := FurtherTheory.BorderedCode.exists_equiv_cornerSet hd.nonempty_homeomorph
    { alpha := fun i => (hd.lower.1 i).1
      beta := fun j => (hd.upper.1 j).1
      loop := fun s => (hd.loops.1 s).1
      alpha_disjoint := hd.lower.2
      beta_disjoint := hd.upper.2
      alpha_loop := fun i s => (hd.loops.1 s).2.2 i
      loop_inter := hd.loops.2.1.subset } hd.loops.2.2
    (union_subset (union_subset (iUnion_subset fun i => (hd.lower.1 i).2.trans sdiff_subset)
      (iUnion_subset fun s => (hd.loops.1 s).2.1))
      (iUnion_subset fun j => (hd.upper.1 j).2.trans sdiff_subset)) h h'
  exact ⟨σ, r, e.extra, e.turn_extra, e.turn, fun p hp =>
    ⟨(e.low_eq p hp).trans (by rw [Sum.map_id_id, id]), e.up_eq p hp⟩, e.edge_eq, e.mem_iff⟩

/-- Conversely to `analytic_isBorderedDiagram`, a bordered diagram with a code is, up to a
homeomorphism of the surfaces, one of the holomorphic theory.  There any pointed matched circle is
allowed, with `2k` arcs; this is the case of the torus. -/
theorem exists_analyticBorderedDiagram (hd : IsBorderedDiagram S a b l e z)
    (h : IsBorderedCode S a b l p₀ edge low up P) :
    ∃ (H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle) (hg : H.alphaCount = g)
      (Φ : H.Surface ≃ₜ S), (Φ H.puncture : M) = l 0 1 ∧
        (∀ i x, x ∈ range (H.alpha (i.cast hg.symm)) ↔ (Φ x : M) ∈ range (a i)) ∧
        (∀ (j : Fin (g + 1)) x,
          x ∈ range (H.beta (j.cast (by omega))) ↔ (Φ x : M) ∈ range (b j)) ∧
        ∀ s x, x ∈ range (H.arc s) ↔ (Φ x : M) ∈ range (l s) := by
  obtain ⟨pt, c, w, h⟩ := h
  obtain ⟨H, hg, Φ, ρ, hM⟩ := FloerTheory.BorderedUniqueness.exists_analyticDiagram
    hd.nonempty_homeomorph hd.lower_isEmbedding.1 hd.upper_isEmbedding hd.lower_isEmbedding.2
    hd.upper.2 hd.lower_disjoint.1 hd.lower_disjoint.2.1 hd.lower_disjoint.2.2 hd.isConnected_lower
    hd.isConnected_upper h
  exact ⟨H, hg, Φ, hM.puncture_eq, hM.mem_alpha, hM.mem_beta, hM.mem_arc⟩

end General

/-- Another code with three crossings is read off the diagram of the solid torus only if it is the
same up to half turns and the numbering: a finite check. -/
theorem solid_code_check {edge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4} {low : Fin 3 → Fin 0 ⊕ Fin 2}
    {up : Fin 3 → Fin (0 + 1)} {P : Finset (Fin 3 × ZMod 4)}
    (h : IsBorderedCode surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0 edge low up P) :
    ∃ (σ : Equiv.Perm (Fin 3)) (r : Fin 3 → ZMod 4), σ 0 = 0 ∧ r 0 = 0 ∧
      (∀ p, p ≠ 0 → low (σ p) = solidLow p) ∧
      (∀ d, edge (σ d.1, d.2 + r d.1) = (σ (solidEdge d).1, (solidEdge d).2 + r (solidEdge d).1)) ∧
      ∀ d, (σ d.1, d.2 + r d.1) ∈ P ↔ d ∈ solidBase := by
  obtain ⟨σ, r, h1, h2, -, h3, h4, h5⟩ :=
    code_unique solid_isBorderedDiagram solid_isBorderedCode h
  exact ⟨σ, r, h1, h2, fun p hp => (h3 p hp).1, h4, h5⟩

/-- The labels run counterclockwise: the code with all ends in the opposite order is not read off
the diagram. -/
theorem solid_not_mirrored (P : Finset (Fin 3 × ZMod 4)) :
    ¬ IsBorderedCode surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0
      (fun d => ((solidEdge (d.1, -d.2)).1, -(solidEdge (d.1, -d.2)).2)) solidLow solidUp P :=
  fun h => by
    obtain ⟨σ, r, h1, h2, h3, h4, -⟩ := solid_code_check h
    revert σ r
    decide +kernel

/-- The labels at the common point of the loops start at the region of the base point: the code with
these labels turned by one or three steps is not read off the diagram. -/
theorem solid_not_turned (k : ZMod 4) (hk : k = 1 ∨ k = 3) (P : Finset (Fin 3 × ZMod 4)) :
    ¬ IsBorderedCode surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0
      (fun d => let d' := solidEdge (d.1, if d.1 = 0 then d.2 + k else d.2)
        (d'.1, if d'.1 = 0 then d'.2 - k else d'.2)) solidLow solidUp P :=
  fun h => by
    obtain ⟨σ, r, h1, h2, h3, h4, -⟩ := solid_code_check h
    clear h
    revert σ r k
    decide +kernel

/-- The arcs are those of the curves: with the ends of the first loop at the crossing `2` exchanged
the code is not read off the diagram. -/
theorem solid_not_other_arcs (P : Finset (Fin 3 × ZMod 4)) :
    ¬ IsBorderedCode surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0
      (fun d => solidEdge (Equiv.swap (2, 0) (2, 2) d) |> Equiv.swap (2, 0) (2, 2)) solidLow solidUp
      P :=
  fun h => by
    obtain ⟨σ, r, h1, h2, h3, h4, -⟩ := solid_code_check h
    revert σ r
    decide +kernel

/-- The curves through the crossings are named: with the loops exchanged there the code is not read
off the diagram. -/
theorem solid_not_other_curves (P : Finset (Fin 3 × ZMod 4)) :
    ¬ IsBorderedCode surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0 solidEdge
      ![Sum.inr 0, Sum.inr 0, Sum.inr 1] solidUp P :=
  fun h => by
    obtain ⟨σ, r, h1, h2, h3, h4, -⟩ := solid_code_check h
    revert σ r
    decide +kernel

/-- The marked corners are those of the region of the base point and no others. -/
theorem solid_base_eq {P : Finset (Fin 3 × ZMod 4)}
    (h : IsBorderedCode surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0 solidEdge solidLow
      solidUp P) : P = solidBase := by
  obtain ⟨σ, r, h1, h2, h3, h4, h5⟩ := solid_code_check h
  have h6 : ∀ p, σ p = p ∧ r p = 0 := by
    clear h5 h
    revert σ r
    decide +kernel
  ext d
  simpa [h6] using h5 d

/-- Beside the diagram of the solid torus a second torus is drawn with a meridian and a longitude.
No code is read off the two together: the charts of a code induce one orientation, and no family of
embedded discs joins a chart on one torus to a chart on the other. -/
theorem twoTori_not_isBorderedCode {m : ℕ} (p₀ : Fin m)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin 1 ⊕ Fin 2)
    (up : Fin m → Fin (1 + 1)) (P : Finset (Fin m × ZMod 4)) :
    ¬ IsBorderedCode twoTori twoLower twoUpper twoLoop p₀ edge low up P := by
  rintro ⟨pt, c, w, ⟨-, h0, -, hpt⟩, -, hc, -, hcoh, -⟩
  obtain ⟨q, hq⟩ := (hpt (twoCrossing 3)).2 ((two_points.2.2.2 _).1 ⟨3, rfl⟩)
  obtain ⟨k, hk, -, hends⟩ := hcoh p₀ q
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hline : ContinuousOn (fun t : ℝ => (k t 0).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn
      (hk.comp (f := fun t : ℝ => (t, (0 : ℂ))) (by fun_prop) fun t ht => ⟨ht, h00⟩)
  have h := isPreconnected_Icc.constant hline (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  rw [(hends 0 h00).1, (hends 0 h00).2, (hc p₀).2.1, (hc q).2.1, h0, hq] at h
  exact absurd h (by decide)

/-! ### Nice diagrams -/

/-- In every code the corner of the base point is one of the marked corners, so a code without
marked corners is read off no diagram. -/
theorem basePoint_mem {M : Type} [TopologicalSpace M] {m g : ℕ} {S : Set M}
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    (h : IsBorderedCode S a b l p₀ edge low up P) :
    (p₀, 0) ∈ P ∧ ¬ IsBorderedCode S a b l p₀ edge low up ∅ := by
  refine ⟨?_, fun h' => ?_⟩
  · obtain ⟨_, _, w, -, -, -, -, -, -, hw, hP⟩ := h
    exact (hP (p₀, 0)).2 hw
  · obtain ⟨_, _, w, -, -, -, -, -, -, hw, hP⟩ := h'
    simpa using (hP (p₀, 0)).2 hw

/-- The diagram of the solid torus is nice. -/
theorem solid_isNice :
    IsNiceBorderedDiagram surface (fun i : Fin 0 => i.elim0) solidBeta solidLoop :=
  ⟨3, 0, solidEdge, solidLow, solidUp, solidBase, _, _, _, solid_isBorderedCodeAt, fun y hy _ => by
      obtain ⟨i, hi⟩ := exists_face hy
      obtain ⟨d, rfl⟩ := (by decide : ∀ i, ∃ d, pieceOf d = i) i
      exact ⟨by rw [region_eq_face hi]; exact nonempty_homeomorph_face _,
        d, by rw [region_eq_face hi]; exact cornerSet_subset_face areCharts_chart d⟩,
    by unfold HasSmallFaces; decide +kernel⟩

/-- The centre of a chart is in the closure of every corner. -/
theorem centre_mem_closure_cornerSet {M : Type} [TopologicalSpace M] {S : Set M}
    {c : OpenPartialHomeomorph S ℂ} (hc : c.target = Metric.ball 0 1) (j : ZMod 4) :
    ((c.symm 0 : S) : M) ∈ closure (cornerSet c j) := by
  have h0 : (0 : ℂ) ∈ closure (sector j) := by
    have hlim : Filter.Tendsto (fun s : ℝ => (s / 4) • diag j) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => (s / 4) • diag j := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos)
      fun s hs => diag_mem_sector j hs.1 hs.2.le)
  exact mem_closure_image (f := fun x => ((c.symm x : S) : M))
    (continuous_subtype_val.continuousAt.comp
      (c.continuousAt_symm (hc ▸ Metric.mem_ball_self one_pos))) h0

/-- With a small circle as β-circle the diagram is not nice: the inside of the circle is a region
other than that of the base point, without a corner. -/
theorem smallCircle_not_isNice :
    ¬ IsNiceBorderedDiagram surface (fun i : Fin 0 => i.elim0) smallCircle solidLoop := by
  rintro ⟨m, p₀, edge', low, up, P, pt, c, w, ⟨⟨-, hp0, -, hpts⟩, -, hch, -, -, -, hw, -⟩, hdisc, -⟩
  have hreg : region surface (solidA ∪ ⋃ j, range (smallCircle j)) (torusMap middle) ⊆
      (fun z => (torusMap z : Space)) '' Metric.ball middle (1 / 4) :=
    subset_of_middle_mem isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right subset_union_right))
      (mem_connectedComponentIn middle_mem)
  -- all crossings are the common point of the loops, which is outside
  have hpt : ∀ p, pt p = solidLoop 0 1 := fun p => ((hpts _).1 (mem_range_self p)).resolve_right
    fun ⟨hA, hB⟩ => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hB
      exact disjoint_left.1 (smallCircle_spec j).2 hA hj
  have hcorner : ∀ p j, ¬ cornerSet (c p) j ⊆
      region surface (solidA ∪ ⋃ j, range (smallCircle j)) (torusMap middle) := fun p j h => by
    have h1 := closure_mono ((h.trans hreg).trans (image_mono Metric.ball_subset_closedBall))
      (centre_mem_closure_cornerSet (hch p).1 j)
    rw [((isCompact_closedBall middle _).image continuous_torusMap).isClosed.closure_eq,
      (hch p).2.1, hpt] at h1
    obtain ⟨z, hz, e⟩ := h1
    obtain ⟨n, hn⟩ := (mem_loop_zero z).1 ⟨1, e.symm⟩
    have hz' := (small_coord hz).1
    exact not_int_of_between 0 (by rw [Int.cast_zero]; linarith) (by rw [Int.cast_zero]; linarith)
      ⟨n, hn⟩
  obtain ⟨-, d, hd⟩ := hdisc _ middle_mem fun hwm => hcorner p₀ 0 (hw.trans (by
    rw [region, region, connectedComponentIn_eq hwm]))
  exact hcorner d.1 d.2 hd

/-- The regions have to be discs: on the torus without the centres of the two triangles the diagram
is not nice. -/
theorem punctured_not_isNice :
    ¬ IsNiceBorderedDiagram (surface \ holes) (fun i : Fin 0 => i.elim0) solidBeta solidLoop := by
  rintro ⟨m, p₀, edge', low, up, P, pt, c, w, -, hdisc, -⟩
  have hw : ∀ i : Fin 3, i ≠ 0 → w ∈ face i := fun i hi => by
    have h0 := face_subset i ⟨_, round_mem_piece hi 1, rfl⟩
    have h1 : (torusMap (round i 1) : Space) ∈ (surface \ holes) \ (solidA ∪ solidB) :=
      ⟨⟨h0.1, fun h => by simpa [round] using mem_holes (round_mem_piece hi 1) h⟩, h0.2⟩
    have h2 : w ∈ region (surface \ holes) (solidA ∪ solidB) (torusMap (round i 1)) := by
      by_contra h
      exact not_disc hi (hdisc _ h1 h).1
    rw [← region_eq_face ⟨_, round_mem_piece hi 1, rfl⟩]
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left sdiff_subset) h2
  exact absurd (eq_of_mem_face (hw 1 (by decide)) (hw 2 (by decide))) (by decide)

/-- With the loops exchanged, and one of them reversed, the curves are a bordered diagram with the
base point in a triangle. -/
theorem turned_isBorderedDiagram :
    IsBorderedDiagram surface (fun i : Fin 0 => i.elim0) solidBeta turnedLoop (turnedChart 0)
      ((turnedChart 0).symm (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) / 2) : surface) where
  nonempty_homeomorph := nonempty_homeomorph_surface
  upper := ⟨solidBeta_spec, fun j j' h => (h (Fin.ext (by omega))).elim⟩
  lower := ⟨fun i => i.elim0, fun i => i.elim0⟩
  loops := ⟨fun s => ⟨(turnedLoop_spec.1 s).1, (turnedLoop_spec.1 s).2, fun i => i.elim0⟩,
    turnedLoop_spec.2⟩
  isCrossingChart := ⟨turnedChart_target 0, (turned_charts 0).2.1.trans turned_points.2.1,
    fun z hz => ⟨((turned_charts 0).2.2 z hz).1, ((turned_charts 0).2.2 z hz).2.1⟩⟩
  ends := turned_ends
  basepoint := ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, rfl⟩
  transverse := by rw [turnedA_eq]; exact solid_transverse
  connected := by
    rw [turnedA_eq, borderedSurface, turned_halfDisc]
    exact ⟨isConnected_upper, isConnected_lower⟩

/-- The code of the turned diagram, read off it. -/
theorem turned_isBorderedCode :
    IsBorderedCode surface (fun i : Fin 0 => i.elim0) solidBeta turnedLoop 0 turnedEdge turnedLow
      solidUp turnedBase := by
  refine ⟨crossing, turnedChart, turnedMiddle, ?_⟩
  unfold IsBorderedCodeAt
  simp only [turnedA_eq]
  exact ⟨turned_points, fun p => turned_curves, turned_charts, turned_ends, turned_coherent,
    turned_arcs, turned_base⟩

/-- Niceness does not depend on the code: when the faces of one code of a diagram are not small, no
other code makes the diagram nice. -/
theorem not_isNice_of_code {M : Type} [TopologicalSpace M] {m g : ℕ} {S : Set M}
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
    {e : OpenPartialHomeomorph S ℂ} {z : M} {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} (hd : IsBorderedDiagram S a b l e z)
    (h : IsBorderedCode S a b l p₀ edge low up P) (hs : ¬ HasSmallFaces p₀ edge P) :
    ¬ IsNiceBorderedDiagram S a b l := by
  rintro ⟨m', p₀', edge', low', up', P', pt', c', w', h', -, hs'⟩
  obtain ⟨σ, r, k⟩ := FurtherTheory.BorderedCode.exists_isCodeEmbedding hd ⟨pt', c', w', h'⟩ h
  obtain ⟨pt, c, w, h⟩ := h
  exact hs (k.hasSmallFaces (fun d => (h'.2.2.2.2.2.1 d).1) (fun d => (h.2.2.2.2.2.1 d).1) hs')

/-- Away from the base point the turned diagram has a hexagon, so it is not nice. -/
theorem turned_not_isNice :
    ¬ IsNiceBorderedDiagram surface (fun i : Fin 0 => i.elim0) solidBeta turnedLoop :=
  not_isNice_of_code turned_isBorderedDiagram turned_isBorderedCode
    (by unfold HasSmallFaces; decide +kernel)

/-- A nice diagram is admissible: a periodic domain that avoids the region of the base point and has
no negative multiplicity is zero. -/
theorem isNice_admissible {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {S : Set M}
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
    {e : OpenPartialHomeomorph S ℂ} {z : M} (hd : IsBorderedDiagram S a b l e z)
    (hn : IsNiceBorderedDiagram S a b l) {n : M → ℤ}
    (hper : Manifold3.IsPeriodicDomain S ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
      (⋃ j, range (b j)) {z} n)
    (hpos : ∀ y ∈ S \ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)), 0 ≤ n y) :
    ∀ y ∈ S \ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)), n y = 0 :=
  FurtherTheory.BorderedCode.eq_zero_of_isNiceBorderedDiagram hd hn hper hpos

/-- Niceness is a property of regions of a surface: no diagram on the empty surface is nice. -/
theorem emptySurface_not_isNice :
    ∀ (a : Fin 0 → Circle → ℂ) (b : Fin (0 + 1) → Circle → ℂ) (l : Fin 2 → Circle → ℂ),
      ¬ IsNiceBorderedDiagram (∅ : Set ℂ) a b l := by
  rintro a b l ⟨m, p₀, edge, low, up, P, pt, c, w, -⟩
  exact ((c p₀).symm 0).2.elim

/-- A nice diagram has a code with small faces, whose corners are read off the surface. -/
theorem isNice_exists_code {M : Type*} [TopologicalSpace M] {g : ℕ} {S : Set M}
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
    (h : IsNiceBorderedDiagram S a b l) :
    ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin g ⊕ Fin 2)
      (up : Fin m → Fin (g + 1)) (P : Finset (Fin m × ZMod 4)),
      IsBorderedCode S a b l p₀ edge low up P ∧ HasSmallFaces p₀ edge P := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, hc, -, hs⟩ := h
  exact ⟨m, p₀, edge, low, up, P, ⟨pt, c, w, hc⟩, hs⟩

/-- In a nice diagram all regions but one, that of the base point, are discs. -/
theorem isNice_region_disc {M : Type*} [TopologicalSpace M] {g : ℕ} {S : Set M}
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
    (h : IsNiceBorderedDiagram S a b l) :
    ∃ w, ∀ y ∈ S \ ((⋃ i, Set.range (a i)) ∪ (⋃ s, Set.range (l s)) ∪ ⋃ j, Set.range (b j)),
      w ∉ region S ((⋃ i, Set.range (a i)) ∪ (⋃ s, Set.range (l s)) ∪
        ⋃ j, Set.range (b j)) y →
      Nonempty (region S ((⋃ i, Set.range (a i)) ∪ (⋃ s, Set.range (l s)) ∪
        ⋃ j, Set.range (b j)) y ≃ₜ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, w, -, hdisc, -⟩ := h
  exact ⟨w, fun y hy hw => (hdisc y hy hw).1⟩

open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Realise in
/-- There are nice diagrams with any number of α-circles, each crossed by a β-circle; so such
diagrams have codes too. -/
theorem exists_isNice_alpha (g : ℕ) : ∃ (M : Type) (_ : TopologicalSpace M)
    (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M)
    (e : OpenPartialHomeomorph (univ : Set M) ℂ) (z : M), IsBorderedDiagram univ a b l e z ∧
      IsNiceBorderedDiagram univ a b l ∧ ∀ i, ∃ j, (range (a i) ∩ range (b j)).Nonempty := by
  obtain ⟨m, p₀, edge, low, up, P, h⟩ := exists_isRealisableCode g
  obtain ⟨ρ, hρ⟩ := exists_slit h
  let L := diagram h ρ hρ
  have hc := isBorderedCodeAt_diagram h hρ
  have hA := iUnion_alpha_union_arc h hρ
  have hB := iUnion_beta_cast h hρ
  obtain ⟨f⟩ := L.genus_spec
  obtain ⟨e, z, hd⟩ := BorderedFloer.exists_isBorderedDiagram (S := univ)
    (a := fun i => L.alpha i) (b := fun j => L.beta (Fin.cast (add_comm g 1) j))
    (l := fun s : Fin 2 => L.arc s.rev)
    ⟨(Homeomorph.Set.univ _).trans (f.trans (Homeomorph.setCongr (by rw [add_comm])))⟩
    (fun j => ⟨(L.circle_spec.1 _).1.isEmbedding, subset_univ _⟩)
    (fun _ _ hne => L.circle_spec.2.2.1 fun e => hne (Fin.cast_injective _ e))
    (by
      rw [hB, ← compl_eq_univ_sdiff]
      exact ⟨L.connected.2.nonempty.mono (compl_subset_compl.2 subset_union_right),
        Strips.isPreconnected_compl_betaSet L⟩)
    ⟨fun i => ⟨(L.circle_spec.2.1 i).1.isEmbedding, subset_univ _⟩,
      fun s => ⟨(L.arc_spec.1 _).1, subset_univ _⟩⟩
    ⟨L.circle_spec.2.2.2, fun i s => ((L.arc_spec.1 _).2.2.2 i).symm,
      by
        rw [(L.arc_spec.1 _).2.1]
        exact L.arc_spec.2 _ _ (by decide), ((L.arc_spec.1 _).2.1).trans (L.arc_spec.1 _).2.1.symm⟩
    (by rw [hA, ← compl_eq_univ_sdiff]; exact L.connected.1) (transverse_of_isBorderedCodeAt hc)
  refine ⟨_, _, _, _, _, e, z, hd, ⟨m, p₀, edge, low, up, P, _, _, _, hc, fun y hy hw => ?_,
    h.hasSmallFaces⟩, fun i => ?_⟩
  · rw [hA, hB] at hy hw ⊢
    obtain ⟨d, -, hreg⟩ := exists_region_eq h hρ hy.2
    rw [hreg] at hw ⊢
    have hd : d ∉ P := fun hd => hw ((mem_regionSet_iff h hρ (by simp [bigSquare])).2
      ⟨by simp [faceKey, hd, h.base_mem], by simp, by simp⟩)
    exact ⟨nonempty_regionSet_homeomorph h hρ hd, d,
      (cornerSet_subset_regionSet_iff h hρ d d).2 rfl⟩
  · obtain ⟨p, hp, hi⟩ := h.exists_low i
    obtain ⟨⟨u, hu⟩, v, hv⟩ := hc.2.1 p hp
    rw [hi] at hu
    exact ⟨up p, _, ⟨u, hu⟩, v, hv⟩

/-! ### Structure matrices -/

/-- The arcs of the diagram: the other end of each of the twenty-four ends. -/
def fingerEdge (d : Fin 6 × ZMod 4) : Fin 6 × ZMod 4 :=
  (![![(3, 2), (5, 0), (1, 0), (4, 2)], ![(0, 2), (5, 3), (2, 0), (4, 3)],
    ![(1, 2), (3, 1), (3, 0), (5, 1)], ![(2, 2), (2, 1), (0, 0), (4, 1)],
    ![(5, 2), (3, 3), (0, 3), (1, 3)], ![(0, 1), (2, 3), (4, 0), (1, 1)]] :
    Fin 6 → Fin 4 → Fin 6 × ZMod 4) d.1 d.2

/-- The α-curve through a crossing. -/
def fingerLow : Fin 6 → Fin 0 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 1]

/-- The β-circle through a crossing. -/
def fingerUp (_ : Fin 6) : Fin (0 + 1) := 0

/-- The corners in the region of the base point. -/
def fingerBase : Finset (Fin 6 × ZMod 4) :=
  {(0, 0), (3, 1), (2, 0), (1, 1), (5, 2), (4, 3), (1, 2), (2, 3), (5, 0)}

/-- A generator of the diagram: a point of the β-circle on one of the loops. -/
def gen (p : Fin 6) (hp : IsBorderedGenerator 0 fingerLow fingerUp {p}) :
    {x : Finset (Fin 6) // IsBorderedGenerator 0 fingerLow fingerUp x} :=
  ⟨{p}, hp⟩

/-- The arcs are an involution without fixed points, and the corners at the base point make up
one face. -/
theorem finger_edge :
    (∀ p j, fingerEdge (fingerEdge (p, j)) = (p, j) ∧ fingerEdge (p, j) ≠ (p, j)) ∧
      faceOf fingerEdge (0, 0) = fingerBase := by decide +kernel

/-- The faces of the diagram are small; without its base point they are not. -/
theorem finger_isNice :
    HasSmallFaces 0 fingerEdge fingerBase ∧ ¬ HasSmallFaces 0 fingerEdge ∅ := by
  unfold HasSmallFaces
  decide +kernel

/-- The arcs of a grid on three β-circles, two α-circles and the vertical loop: the crossing
`1 + i + 3 * j` is where the β-circle `i` crosses the α-curve `j`, the loop being the last. -/
def gridEdge (d : Fin 10 × ZMod 4) : Fin 10 × ZMod 4 :=
  (![![(0, 2), (0, 3), (0, 0), (0, 1)],
    ![(2, 2), (4, 3), (3, 0), (7, 1)],
    ![(3, 2), (5, 3), (1, 0), (8, 1)],
    ![(1, 2), (6, 3), (2, 0), (9, 1)],
    ![(5, 2), (7, 3), (6, 0), (1, 1)],
    ![(6, 2), (8, 3), (4, 0), (2, 1)],
    ![(4, 2), (9, 3), (5, 0), (3, 1)],
    ![(8, 2), (1, 3), (9, 0), (4, 1)],
    ![(9, 2), (2, 3), (7, 0), (5, 1)],
    ![(7, 2), (3, 3), (8, 0), (6, 1)]] :
    Fin 10 → Fin 4 → Fin 10 × ZMod 4) d.1 d.2

/-- The α-curve through a crossing of the grid. -/
def gridLow : Fin 10 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inr 0,
    Sum.inr 0, Sum.inr 0]

/-- The β-circle through a crossing of the grid. -/
def gridUp : Fin 10 → Fin (2 + 1) := ![0, 0, 1, 2, 0, 1, 2, 0, 1, 2]

/-- All corners but those of four squares round the middle crossing are at the base point. -/
def gridBase : Finset (Fin 10 × ZMod 4) :=
  {(1, 0), (2, 0), (2, 1), (3, 1), (4, 0), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (6, 1), (6, 2),
    (7, 3), (8, 2), (8, 3), (9, 2)}ᶜ

/-- A generator takes one point on each circle and one on the loops: a transversal of the grid. -/
theorem grid_generators :
    (Finset.univ.filter fun x : Finset (Fin 10) => IsBorderedGenerator 0 gridLow gridUp x) =
      {{1, 5, 9}, {1, 6, 8}, {2, 4, 9}, {2, 6, 7}, {3, 4, 8}, {3, 5, 7}} := by decide +kernel

/-- A square counts from its lower left and upper right corners to the other two, not back, and
not when a point of the generators is inside it. -/
theorem grid_arrows (h159 : IsBorderedGenerator 0 gridLow gridUp {1, 5, 9})
    (h249 : IsBorderedGenerator 0 gridLow gridUp {2, 4, 9})
    (h357 : IsBorderedGenerator 0 gridLow gridUp {3, 5, 7}) :
    typeDMatrix 0 gridEdge gridLow gridUp gridBase ⟨{1, 5, 9}, h159⟩ ⟨{2, 4, 9}, h249⟩ =
        TorusAlgebra.ι 0 ∧
      typeDMatrix 0 gridEdge gridLow gridUp gridBase ⟨{2, 4, 9}, h249⟩ ⟨{1, 5, 9}, h159⟩ = 0 ∧
      typeDMatrix 0 gridEdge gridLow gridUp gridBase ⟨{1, 5, 9}, h159⟩ ⟨{3, 5, 7}, h357⟩ = 0 := by
  decide +kernel +revert

/-- The arcs of a code with two β-circles, one α-circle and one loop.  Five of its faces, two bigons
and three squares, make up a disc with the corners `1`, `3`, `5` and `7`, concave at `3` and `7`. -/
def concaveEdge (d : Fin 9 × ZMod 4) : Fin 9 × ZMod 4 :=
  (![![(0, 2), (0, 3), (0, 0), (0, 1)],
    ![(2, 2), (2, 1), (8, 0), (4, 3)],
    ![(7, 2), (1, 1), (1, 0), (3, 3)],
    ![(4, 2), (4, 1), (6, 0), (2, 3)],
    ![(5, 2), (3, 1), (3, 0), (1, 3)],
    ![(6, 2), (6, 1), (4, 0), (8, 3)],
    ![(3, 2), (5, 1), (5, 0), (7, 3)],
    ![(8, 2), (8, 1), (2, 0), (6, 3)],
    ![(1, 2), (7, 1), (7, 0), (5, 3)]] :
    Fin 9 → Fin 4 → Fin 9 × ZMod 4) d.1 d.2

/-- The α-curve through a crossing of this code. -/
def concaveLow : Fin 9 → Fin 1 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inl 0, Sum.inl 0, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inl 0,
    Sum.inl 0]

/-- The β-circle through a crossing of this code. -/
def concaveUp : Fin 9 → Fin (1 + 1) := ![0, 0, 0, 0, 0, 1, 1, 1, 1]

/-- All corners but those of the five faces are at the base point. -/
def concaveBase : Finset (Fin 9 × ZMod 4) :=
  {(3, 0), (4, 1), (7, 0), (8, 1), (3, 1), (4, 0), (5, 1), (6, 0), (7, 1), (8, 0), (1, 1), (2, 0),
    (3, 2), (6, 3), (7, 2), (2, 3)}ᶜ

/-- A bigon counts, but not the disc with two concave corners, although it turns at just two further
crossings. -/
theorem concave_arrows (h37 : IsBorderedGenerator 0 concaveLow concaveUp {3, 7})
    (h47 : IsBorderedGenerator 0 concaveLow concaveUp {4, 7})
    (h15 : IsBorderedGenerator 0 concaveLow concaveUp {1, 5}) :
    typeDMatrix 0 concaveEdge concaveLow concaveUp concaveBase ⟨{3, 7}, h37⟩ ⟨{4, 7}, h47⟩ =
        TorusAlgebra.ι 0 ∧
      typeDMatrix 0 concaveEdge concaveLow concaveUp concaveBase ⟨{3, 7}, h37⟩ ⟨{1, 5}, h15⟩ =
        0 := by
  decide +kernel +revert

/-- The arcs of a code in which each of two β-circles crosses one α-curve twice. -/
def bigonEdge (d : Fin 5 × ZMod 4) : Fin 5 × ZMod 4 :=
  if d.1 = 0 then (0, d.2 + 2) else ((![0, 2, 1, 4, 3] : Fin 5 → Fin 5) d.1, 2 - d.2)

/-- Two bigons far from each other do not make a square: only one of them at a time counts. -/
theorem bigon_arrows
    (h13 : IsBorderedGenerator 0 ![Sum.inr 0, Sum.inl 0, Sum.inl 0, Sum.inr 0, Sum.inr 0]
      (![0, 0, 0, 1, 1] : Fin 5 → Fin (1 + 1)) {1, 3})
    (h23 : IsBorderedGenerator 0 ![Sum.inr 0, Sum.inl 0, Sum.inl 0, Sum.inr 0, Sum.inr 0]
      (![0, 0, 0, 1, 1] : Fin 5 → Fin (1 + 1)) {2, 3})
    (h24 : IsBorderedGenerator 0 ![Sum.inr 0, Sum.inl 0, Sum.inl 0, Sum.inr 0, Sum.inr 0]
      (![0, 0, 0, 1, 1] : Fin 5 → Fin (1 + 1)) {2, 4}) :
    typeDMatrix 0 bigonEdge _ _ {(1, 0), (2, 1), (3, 0), (4, 1)}ᶜ ⟨{1, 3}, h13⟩ ⟨{2, 3}, h23⟩ =
        TorusAlgebra.ι 0 ∧
      typeDMatrix 0 bigonEdge _ _ {(1, 0), (2, 1), (3, 0), (4, 1)}ᶜ ⟨{1, 3}, h13⟩ ⟨{2, 4}, h24⟩ =
        0 := by
  decide +kernel +revert

/-- The arcs of a code with a hexagon, whose sides lie by turns on three α-curves and on three
β-circles. -/
def hexagonEdge (d : Fin 7 × ZMod 4) : Fin 7 × ZMod 4 :=
  if d.1 = 0 then (0, d.2 + 2) else
    ((![![0, 2, 1, 4, 3, 6, 5], ![0, 6, 3, 2, 5, 4, 1]] : Fin 2 → Fin 7 → Fin 7)
      (if d.2 = 0 ∨ d.2 = 2 then 0 else 1) d.1, 2 - d.2)

/-- A hexagon does not count. -/
theorem hexagon_arrows
    (h135 : IsBorderedGenerator 0
      ![Sum.inr 0, Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inl 1, Sum.inr 0, Sum.inr 0]
      (![0, 0, 1, 1, 2, 2, 0] : Fin 7 → Fin (2 + 1)) {1, 3, 5})
    (h246 : IsBorderedGenerator 0
      ![Sum.inr 0, Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inl 1, Sum.inr 0, Sum.inr 0]
      (![0, 0, 1, 1, 2, 2, 0] : Fin 7 → Fin (2 + 1)) {2, 4, 6}) :
    faceOf hexagonEdge (1, 0) = {(1, 0), (2, 1), (3, 0), (4, 1), (5, 0), (6, 1)} ∧
      typeDMatrix 0 hexagonEdge _ _ {(1, 0), (2, 1), (3, 0), (4, 1), (5, 0), (6, 1)}ᶜ
        ⟨{1, 3, 5}, h135⟩ ⟨{2, 4, 6}, h246⟩ = 0 := by
  decide +kernel +revert

/-- A single chord across two regions has both ends on one arc and is killed on the type D side by
the idempotents; one across three regions is not. -/
theorem chord_ends_distinct :
    TorusAlgebra.ι 1 * TorusAlgebra.ρ {1, 2} * TorusAlgebra.ι 1 = 0 ∧
      TorusAlgebra.ι 0 * TorusAlgebra.ρ {2, 3} * TorusAlgebra.ι 0 = 0 ∧
      TorusAlgebra.ι 0 * TorusAlgebra.ρ {1, 2, 3} * TorusAlgebra.ι 1 =
        TorusAlgebra.ρ {1, 2, 3} := by
  decide +kernel

/-- The generators are the five crossings on the loops other than the extra point. -/
theorem finger_generators :
    (Finset.univ.filter fun x : Finset (Fin 6) => IsBorderedGenerator 0 fingerLow fingerUp x) =
      {{1}, {2}, {3}, {4}, {5}} := by decide +kernel

/-- The idempotents: `ι₀` on the vertical axis, `ι₁` on the horizontal one. -/
theorem finger_idem :
    generatorIdem fingerLow {1} = 0 ∧ generatorIdem fingerLow {3} = 0 ∧
      generatorIdem fingerLow {4} = 1 ∧ generatorIdem fingerLow {5} = 1 := by decide +kernel

/-- The seven arrows of the diagram: two with coefficient one, `ρ₃` twice, `ρ₂`, `ρ₁`, and
`ρ₁₂₃` from the union of the three triangles. -/
theorem finger_arrows (h1 : IsBorderedGenerator 0 fingerLow fingerUp {1})
    (h2 : IsBorderedGenerator 0 fingerLow fingerUp {2})
    (h3 : IsBorderedGenerator 0 fingerLow fingerUp {3})
    (h4 : IsBorderedGenerator 0 fingerLow fingerUp {4})
    (h5 : IsBorderedGenerator 0 fingerLow fingerUp {5}) :
    typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 3 h3) (gen 2 h2) =
        TorusAlgebra.ι 0 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 4 h4) (gen 5 h5) =
        TorusAlgebra.ι 1 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 3 h3) (gen 4 h4) =
        TorusAlgebra.ρ {3} ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 2 h2) (gen 5 h5) =
        TorusAlgebra.ρ {3} ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 4 h4) (gen 1 h1) =
        TorusAlgebra.ρ {2} ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 1 h1) (gen 5 h5) =
        TorusAlgebra.ρ {1} ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 3 h3) (gen 5 h5) =
        TorusAlgebra.ρ {1, 2, 3} := by decide +kernel +revert

/-- There are no other arrows: none against the seven, and none between two others. -/
theorem finger_no_arrows (h1 : IsBorderedGenerator 0 fingerLow fingerUp {1})
    (h2 : IsBorderedGenerator 0 fingerLow fingerUp {2})
    (h3 : IsBorderedGenerator 0 fingerLow fingerUp {3})
    (h4 : IsBorderedGenerator 0 fingerLow fingerUp {4})
    (h5 : IsBorderedGenerator 0 fingerLow fingerUp {5}) :
    typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 2 h2) (gen 3 h3) = 0 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 5 h5) (gen 4 h4) = 0 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 5 h5) (gen 1 h1) = 0 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 2 h2) (gen 4 h4) = 0 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 1 h1) (gen 1 h1) = 0 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 3 h3) (gen 1 h1) = 0 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 1 h1) (gen 4 h4) = 0 ∧
      typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase (gen 4 h4) (gen 4 h4) = 0 := by
  decide +kernel +revert

/-- Two functions on finite types agree when they agree by computation. -/
theorem forall₂_eq_of_decide {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f g : α → β → γ) (h : decide (∀ p : α × β, f p.1 p.2 = g p.1 p.2) = true) (x : α) (y : β) :
    f x y = g x y :=
  of_decide_eq_true h (x, y)

/-- A matrix respects idempotents when it does so by computation. -/
theorem isCompatible_of_decide {G G' : Type} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] (N : TypeD G) (N' : TypeD G') (A : Matrix G G' TorusAlgebra)
    (h : decide (∀ p : G × G', TorusAlgebra.ι (N.idem p.1) * A p.1 p.2 *
      TorusAlgebra.ι (N'.idem p.2) = A p.1 p.2) = true) : N.IsCompatible N' A :=
  fun x y => of_decide_eq_true h (x, y)

/-- The generators of the finger diagram. -/
abbrev FingerGen : Type :=
  {x : Finset (Fin 6) // IsBorderedGenerator 0 fingerLow fingerUp x}

/-- The structure matrix of the finger diagram, as a function. -/
def fingerArrow : FingerGen → FingerGen → TorusAlgebra :=
  fun x y => typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase x y

theorem fingerArrow_eq : ∀ x y : FingerGen,
    TorusAlgebra.ι (generatorIdem fingerLow x.1) * fingerArrow x y *
        TorusAlgebra.ι (generatorIdem fingerLow y.1) = fingerArrow x y ∧
      (∑ z, fingerArrow x z * fingerArrow z y) = 0 := by
  decide +kernel

/-- The type D structure of the finger diagram. -/
def fingerCFD : TypeD FingerGen where
  idem x := generatorIdem fingerLow x.1
  δ := typeDMatrix 0 fingerEdge fingerLow fingerUp fingerBase
  idem_mul_δ_mul_idem x y := (fingerArrow_eq x y).1
  δ_mul_δ := Matrix.ext fun x y => (fingerArrow_eq x y).2

/-- The finger diagram has the invariant of the solid torus with meridian `β`: one generator in
`ι₀` with `δ x = ρ₁₂ ⊗ x`.  The two arrows without Reeb chord cancel and leave the zigzag of
`ρ₁` and `ρ₂`, which is the self-arrow. -/
theorem finger_isHomotopyEquivalent_solid : fingerCFD.IsHomotopyEquivalent TypeDTest.solid := by
  refine ⟨Matrix.of fun x _ => if x.1 = {1} then TorusAlgebra.ι 0 else
      if x.1 = {5} then TorusAlgebra.ρ {2} else 0,
    Matrix.of fun _ x => if x.1 = {1} then TorusAlgebra.ι 0 else
      if x.1 = {4} then TorusAlgebra.ρ {1} else 0,
    Matrix.of fun x y => if x.1 = {2} ∧ y.1 = {3} then TorusAlgebra.ι 0 else
      if x.1 = {5} ∧ y.1 = {4} then TorusAlgebra.ι 1 else
      if x.1 = {2} ∧ y.1 = {4} then TorusAlgebra.ρ {1, 2, 3} else 0,
    0, ?_, ?_, ?_, fun x y => by simp, ?_, ?_, ?_, ?_⟩
  · exact isCompatible_of_decide _ _ _ (by decide +kernel)
  · exact isCompatible_of_decide _ _ _ (by decide +kernel)
  · exact isCompatible_of_decide _ _ _ (by decide +kernel)
  all_goals exact Matrix.ext (forall₂_eq_of_decide _ _ (by decide +kernel))

/-! ### The invariant -/

/-- A space without boundary has no type D invariant. -/
theorem no_boundary_not_isCFD {M : Type} [TopologicalSpace M] [T2Space M] (φ : ℝ × ℝ → M) (n : ℕ)
    (N : TypeD (Fin n)) : ¬ IsCFD (∅ : Set M) φ N := fun h =>
  (Set.range_nonempty φ).ne_empty h.1.range_eq

/-- The boundary of a parametrised manifold is the range of the parametrisation, in particular
compact. -/
theorem isCompact_bd {M : Type} [TopologicalSpace M] [T2Space M] (bd : Set M) (φ : ℝ × ℝ → M)
    (n : ℕ) (N : TypeD (Fin n)) (h : IsCFD bd φ N) : IsCompact bd := by
  have hc := h.1.continuous
  have hr := h.1.range_eq
  have hp := h.1.apply_eq_iff
  rw [← hr]
  have : Set.range φ = φ '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨x, rfl⟩
    refine ⟨(Int.fract x.1, Int.fract x.2),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩, ?_⟩
    refine (hp _ _).2 ⟨-⌊x.1⌋, -⌊x.2⌋, ?_⟩
    simp [Prod.ext_iff, Int.fract, sub_eq_add_neg]
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image hc

/-- The generators of the diagram: one on each loop. -/
theorem solid_generators :
    (Finset.univ.filter fun x : Finset (Fin 3) => IsBorderedGenerator 0 solidLow solidUp x) =
      {{1}, {2}} := by decide +kernel

/-- The generator on a loop. -/
abbrev SolidGen : Type := {x : Finset (Fin 3) // IsBorderedGenerator 0 solidLow solidUp x}

/-- The structure matrix of the diagram as a function. -/
def solidArrow : SolidGen → SolidGen → TorusAlgebra :=
  fun x y => typeDMatrix 0 solidEdge solidLow solidUp solidBase x y

theorem solidArrow_eq : ∀ x y : SolidGen,
    TorusAlgebra.ι (generatorIdem solidLow x.1) * solidArrow x y *
        TorusAlgebra.ι (generatorIdem solidLow y.1) = solidArrow x y ∧
      (∑ z, solidArrow x z * solidArrow z y) = 0 ∧
      solidArrow x y =
        (if x.1 = {2} ∧ y.1 = {1} then TorusAlgebra.ρ {1} + TorusAlgebra.ρ {3} else 0) := by
  decide +kernel

/-- The type D structure of the diagram. -/
def solidCFD : TypeD {x : Finset (Fin 3) // IsBorderedGenerator 0 solidLow solidUp x} where
  idem x := generatorIdem solidLow x.1
  δ := typeDMatrix 0 solidEdge solidLow solidUp solidBase
  idem_mul_δ_mul_idem x y := (solidArrow_eq x y).1
  δ_mul_δ := Matrix.ext fun x y => (solidArrow_eq x y).2.1

/-- The differential of the solid torus with meridian of slope one: from the generator in `ι₀` to
the one in `ι₁` by `ρ₁ + ρ₃`, as for the curve of that slope. -/
theorem solidCFD_δ :
    (∀ x y, solidCFD.δ x y =
        if x.1 = {2} ∧ y.1 = {1} then TorusAlgebra.ρ {1} + TorusAlgebra.ρ {3} else 0) ∧
      (∀ x : SolidGen, solidCFD.idem x = if x.1 = {2} then 0 else 1) ∧
      wordArrows (n := 1) ![3, 2] 1 (0, 0) (1, 0) = TorusAlgebra.ρ {1} + TorusAlgebra.ρ {3} :=
  ⟨fun x y => (solidArrow_eq x y).2.2,
    (by decide +kernel : ∀ x : SolidGen, generatorIdem solidLow x.1 = if x.1 = {2} then 0 else 1),
    by decide +kernel⟩

/-- Every type D structure is homotopy equivalent to itself. -/
theorem isHomotopyEquivalent_self {G : Type} [Fintype G] [DecidableEq G] (N : TypeD G) :
    N.IsHomotopyEquivalent N := by
  have hidem : ∀ i, TorusAlgebra.ι i * TorusAlgebra.ι i = TorusAlgebra.ι i := by decide
  have hc : N.IsCompatible N N.idMatrix := fun x y => by
    by_cases h : x = y
    · subst h; simp [TypeD.idMatrix, hidem]
    · simp [TypeD.idMatrix, h]
  have hcomm : N.δ * N.idMatrix + N.idMatrix * N.δ = 0 := by
    ext1 x y
    have e1 : TorusAlgebra.ι (N.idem x) * N.δ x y = N.δ x y := by
      rw [← N.idem_mul_δ_mul_idem x y, ← mul_assoc, ← mul_assoc, hidem]
    have e2 : N.δ x y * TorusAlgebra.ι (N.idem y) = N.δ x y := by
      rw [← N.idem_mul_δ_mul_idem x y, mul_assoc, hidem]
    have e3 : ∀ a : TorusAlgebra, a + a = 0 := fun a => by
      ext <;> simp [TorusAlgebra.add_def, TorusAlgebra.zero_def, CharTwo.add_self_eq_zero]
    simp [TypeD.idMatrix, e1, e2, e3]
  refine ⟨N.idMatrix, N.idMatrix, 0, 0, hc, hc, fun x y => by simp, fun x y => by simp, hcomm,
    hcomm, ?_, ?_⟩ <;> simp [TypeD.idMatrix, hidem]

/-- The solid torus has this type D invariant: an example. -/
theorem solid_isCFD : IsCFD edge solidParam solidCFD := by
  refine ⟨solid_isBorderedStructure, 0, collar, core, fun i => i.elim0, solidBeta, solidLoop, 3, 0,
    solidEdge, solidLow, solidUp, solidBase, solidCFD, solid_isBorderedDiagramOf,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact solid_isNice
  · exact solid_isBorderedCode
  · exact fun _ => rfl
  · rfl
  · exact isHomotopyEquivalent_self solidCFD

/-- The invariant is one up to homotopy equivalence. -/
theorem isCFD_of_isHomotopyEquivalent {M : Type} [TopologicalSpace M] [T2Space M] {bd : Set M}
    {φ : ℝ × ℝ → M} {G G' : Type} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
    {N : TypeD G} {N' : TypeD G'} (h : IsCFD bd φ N) (e : N'.IsHomotopyEquivalent N) :
    IsCFD bd φ N' := by
  obtain ⟨hb, g, C, U, a, b, l, m, p₀, edge, low, up, P, N₀, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hb, g, C, U, a, b, l, m, p₀, edge, low, up, P, N₀, h1, h2, h3, h4, h5,
    TypeDTest.isHomotopyEquivalent_trans e h6⟩

/-- The type D structure of the line of slope minus one: `ρ₁₂₃` out of `ι₀` and `ρ₂` back. -/
def slopeMinusOne : TypeD (Fin 2) where
  idem := ![0, 1]
  δ := !![0, TorusAlgebra.ρ {1, 2, 3}; TorusAlgebra.ρ {2}, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- The orientation counts: the invariant of the solid torus with meridian of slope one is that of
the line of slope one and is not that of its mirror image, the line of slope minus one. -/
theorem solid_isCFD_orientation :
    IsCFD edge solidParam solidCFD ∧ ¬ solidCFD.IsHomotopyEquivalent slopeMinusOne ∧
      (∀ x y : Fin 2, slopeMinusOne.δ x y =
        wordArrows (n := 1) (k := 1) ![3, 0] 1 (x, 0) (y, 0)) := by
  refine ⟨solid_isCFD, ?_, fun x y => by fin_cases x <;> fin_cases y <;> decide +kernel⟩
  rintro ⟨f, g, h, k, hf, -, -, -, hdf, -, hfg, -⟩
  let v : SolidGen := ⟨{2}, by decide +kernel⟩
  let u : SolidGen := ⟨{1}, by decide +kernel⟩
  have hu : (Finset.univ : Finset SolidGen) = {u, v} := by decide +kernel
  have huv : u ≠ v := by decide +kernel
  have hδ : ∀ x y, TorusAlgebra.e₁ (solidCFD.δ x y) = 0 := by
    simp only [solidCFD_δ.1]
    decide +kernel
  have hvu : TorusAlgebra.r₁ (solidCFD.δ v u) = 1 ∧ TorusAlgebra.r₁ (solidCFD.δ v v) = 0 ∧
      TorusAlgebra.e₀ (solidCFD.δ v u) = 0 := by
    simp only [solidCFD_δ.1]
    decide +kernel
  have h123 : ({1, 2, 3} : Finset (ZMod 4)) ≠ {1} := by decide
  have hi : solidCFD.idem u = 1 := by
    rw [solidCFD_δ.2.1]
    decide +kernel
  have h1 := congrArg TorusAlgebra.r₁ (congrFun (congrFun hdf v) 1)
  have h0 := congrArg TorusAlgebra.e₁ (hf u 0)
  have hd := congrArg TorusAlgebra.e₁ (congrFun (congrFun hfg u) u)
  have hvv : TorusAlgebra.e₀ (solidCFD.δ v v) = 0 := by
    rw [solidCFD_δ.1]
    decide +kernel
  simp [slopeMinusOne, hu, huv, hi, hδ, hvu, hvv, h123, Matrix.mul_apply, Fin.sum_univ_two,
    TypeD.idMatrix,
    TorusAlgebra.mul_def, TorusAlgebra.add_def, TorusAlgebra.zero_def, TorusAlgebra.ι,
    TorusAlgebra.ρ] at h1 h0 hd
  rw [h1, ← h0] at hd
  simp at hd

/-- **The Euler characteristic.**  A map of the manifold to the circle with degrees `w 0` and `w 1`
along the axes gives a relation modulo two of the numbers of generators in the two idempotents. -/
theorem isCFD_sum_idem {M : Type} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M}
    {G : Type} [Fintype G] [DecidableEq G] {N : TypeD G} (h : IsCFD bd φ N) (f : C(M, Circle))
    (w : Fin 2 → ℤ) (hw : ∀ s (γ : C(Circle, M)),
      (∀ t : ℝ, γ (Circle.exp (2 * Real.pi * t)) = φ (axisPoint s t)) →
        Circle.degree (f.comp γ) = w s) :
    ∑ x, (if N.idem x = 0 then (w 1 : ZMod 2) else w 0) = 0 :=
  GeneratorCount.sum_idem_eq_zero h f w hw

/-- The manifold counts: no structure with one generator, such as the invariants of the solid tori
with an axis as meridian, is that of the solid torus whose meridian has slope one. -/
theorem oneGenerator_not_isCFD (N : TypeD (Fin 1)) : ¬ IsCFD edge solidParam N := fun h => by
  have key := isCFD_sum_idem h ⟨Prod.snd, continuous_snd⟩ ![1, -1] fun s γ hγ => by
    refine Circle.degree_eq_of_lift (F := fun t => (![1, -1] s : ℤ) * t) (by fun_prop) (fun t => ?_)
      (mul_add _ 0 _)
    have e : t = 2 * Real.pi * (t / (2 * Real.pi)) := by field_simp
    rw [ContinuousMap.comp_apply, e, hγ]
    fin_cases s <;> simp [axisPoint, solidParam, polar]
  simp at key

/-! ### Holomorphic curves -/

section Curves

open _root_.BorderedFloer.AnalyticDiagramTest (diagonalTorus torusCircle)
open _root_.BorderedFloer.TriangleCurve (start finish structureFamily)
open _root_.BorderedFloer.TorusPart FloerTheory.BorderedUniqueness

/-- The diagonal diagram of the holomorphic theory is on the same torus: with its arcs closed up to
loops it has the code of the solid torus. -/
theorem diagonalTorus_isBorderedCodeAt : IsLoopPair diagonalTorus diagonalLoop ∧
    ∃ (pt : Fin 3 → diagonalTorus.Surface)
      (c : Fin 3 → OpenPartialHomeomorph (univ : Set diagonalTorus.Surface) ℂ)
      (w : diagonalTorus.Surface), (∀ p, (toSurface (pt p) : Space) = crossing p) ∧
        IsBorderedCodeAt univ diagonalTorus.alpha (upperCircles diagonalTorus) diagonalLoop 0
          solidEdge solidLow solidUp solidBase pt c w := by
  have hS : (⋃ i : Fin 0, range (i.elim0 : Circle → Space)) ∪ (⋃ s, range (solidLoop s)) ∪
      (⋃ j, range (solidBeta j)) ⊆ surface := by
    refine union_subset (union_subset (iUnion_subset fun i => i.elim0) (iUnion_subset fun s => ?_))
      (iUnion_subset fun _ => ?_) <;> rintro _ ⟨u, rfl⟩
    · exact toSurface_diagonalLoop s u ▸ (toSurface _).2
    · simp [surface, collar, core, solidBeta, meridian, norm_polar]
  obtain ⟨pt, w, hpt, -, h⟩ := isBorderedCodeAt_pullback toSurface
    (a' := diagonalTorus.alpha) (b' := upperCircles diagonalTorus) (fun i => i.elim0)
    (fun _ => mem_range_diagonal) toSurface_diagonalLoop hS solid_isBorderedCodeAt
  exact ⟨isLoopPair_diagonalLoop, pt, _, w, hpt, h⟩

/-- The generators of the code as generators of the diagonal diagram. -/
def asGenerator (x : SolidGen) : diagonalTorus.Generator :=
  if x.1 = {2} then start else finish

theorem asGenerator_eq (x : SolidGen) :
    x.1 = {2} ∧ asGenerator x = start ∨ x.1 = {1} ∧ asGenerator x = finish := by
  rcases (by decide +kernel : ∀ x : SolidGen, x.1 = {2} ∨ x.1 = {1} ∧ x.1 ≠ {2}) x with h | h
  exacts [Or.inl ⟨h, if_pos h⟩, Or.inr ⟨h.1, if_neg h.2⟩]

/-- **The polygons are the holomorphic curves** on the diagonal diagram of the solid torus: the
structure matrix of its code consists of the coefficients of `δ¹`, read in the torus algebra. -/
theorem diagonalTorus_typeDMatrix : Function.Bijective asGenerator ∧
    ∀ x y, typeDMatrix 0 solidEdge solidLow solidUp solidBase x y =
      algebraPart (diagonalTorus.typeDCoefficient structureFamily (asGenerator x)
        (asGenerator y)) := by
  classical
  have hne := DiagonalCounts.start_ne_finish
  refine ⟨⟨fun x y h => ?_, fun y => ?_⟩, fun x y => ?_⟩
  · rcases asGenerator_eq x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
      rcases asGenerator_eq y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] at h
    exacts [Subtype.ext (hx.trans hy.symm), (hne h).elim, (hne h.symm).elim,
      Subtype.ext (hx.trans hy.symm)]
  · rcases DiagonalCounts.generator_eq y with rfl | rfl
    exacts [⟨⟨{2}, by decide +kernel⟩, if_pos rfl⟩, ⟨⟨{1}, by decide +kernel⟩, if_neg (by decide)⟩]
  · refine (solidArrow_eq x y).2.2.trans ?_
    rw [DiagonalCounts.typeDCoefficient_eq, apply_ite algebraPart, map_zero]
    refine if_congr (and_congr ?_ ?_) ?_ rfl
    · rcases asGenerator_eq x with ⟨hx, ex⟩ | ⟨hx, ex⟩
      exacts [iff_of_true hx ex, iff_of_false (by rw [hx]; decide) fun h => hne (h.symm.trans ex)]
    · rcases asGenerator_eq y with ⟨hy, ey⟩ | ⟨hy, ey⟩
      exacts [iff_of_false (by rw [hy]; decide) fun h => hne (ey.symm.trans h), iff_of_true hy ey]
    · rw [map_mul, map_mul, map_add, algebraPart_idempotent, algebraPart_idempotent]
      refine Eq.trans ?_ (congrArg₂ (fun a b => _ * (a + b) * _)
        (algebraPart_chordElement (c := (0, 1)) (by decide))
        (algebraPart_chordElement (c := (2, 3)) (by decide))).symm
      decide +kernel

/-- **The invariant by holomorphic curves.**  The type D structure of the diagonal diagram counts
curves with Reeb chords; over the torus algebra it is the invariant of the solid torus. -/
theorem diagonalTorus_isCFD :
    (∃ N : TypeDStructure (borderedDGA torusCircle.reverse),
      diagonalTorus.IsTypeDStructure structureFamily N) ∧
    ∀ N : TypeDStructure (borderedDGA torusCircle.reverse),
      diagonalTorus.IsTypeDStructure structureFamily N → IsCFD edge solidParam (typeDPart N) := by
  refine ⟨DiagonalCounts.exists_typeDStructure, fun N hN =>
    isCFD_of_isHomotopyEquivalent solid_isCFD ?_⟩
  obtain ⟨-, e, hi, hδ⟩ := hN
  obtain ⟨hb, hm⟩ := diagonalTorus_typeDMatrix
  let f := Equiv.ofBijective asGenerator hb
  have hf : ∀ a, asGenerator (f.symm (e a)) = e a := fun a => f.apply_symm_apply (e a)
  have key : ∀ x, (diagonalTorus.occupied (asGenerator x))ᶜ.card = 1 ∧
      generatorIdem solidLow x.1 = partIdem (diagonalTorus.occupied (asGenerator x))ᶜ := fun x => by
    rcases asGenerator_eq x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;> rw [hx, ex]
    · rw [DiagonalCounts.occupied_eq.1]
      decide +kernel
    · rw [DiagonalCounts.occupied_eq.2]
      decide +kernel
  have ho : ∀ a, N.idem a = (diagonalTorus.occupied (asGenerator (f.symm (e a))))ᶜ := fun a =>
    (hi a).trans (by rw [hf])
  refine typeDPart_isHomotopyEquivalent (e.trans f.symm) (fun a => ?_) (fun a => ?_) fun a b => ?_
  · exact ho a ▸ (key _).1
  · exact ho a ▸ (key _).2
  · rw [hδ, ← hf a, ← hf b]
    exact hm _ _

/-- The reflection of the finger diagram in the diagonal of the square, on the ends. -/
def flip (d : Fin 6 × ZMod 4) : Fin 6 × ZMod 4 := (d.1, if d.1 = 0 then 1 - d.2 else -d.2)

/-- The arcs of the reflected diagram, whose meridian is `α`. -/
def flippedEdge (d : Fin 6 × ZMod 4) : Fin 6 × ZMod 4 := flip (fingerEdge (flip d))

/-- The α-curve through a crossing of the reflected diagram. -/
def flippedLow : Fin 6 → Fin 0 ⊕ Fin 2 :=
  ![Sum.inr 1, Sum.inr 1, Sum.inr 1, Sum.inr 1, Sum.inr 0, Sum.inr 0]

/-- The arrows of the reflected diagram. -/
def flippedArrow (x y : Finset (Fin 6)) : TorusAlgebra :=
  if x = {2} ∧ y = {3} then TorusAlgebra.ι 1 else if x = {5} ∧ y = {4} then TorusAlgebra.ι 0 else
    if x = {4} ∧ y = {3} ∨ x = {5} ∧ y = {2} then TorusAlgebra.ρ {1} else
    if x = {1} ∧ y = {4} then TorusAlgebra.ρ {2} else
    if x = {5} ∧ y = {1} then TorusAlgebra.ρ {3} else
    if x = {5} ∧ y = {3} then TorusAlgebra.ρ {1, 2, 3} else 0

/-- The generators of the reflected diagram. -/
abbrev FlippedGen : Type :=
  {x : Finset (Fin 6) // IsBorderedGenerator 0 flippedLow fingerUp x}

/-- The structure matrix of the reflected diagram, as a function. -/
def flippedMatrix : FlippedGen → FlippedGen → TorusAlgebra :=
  fun x y => typeDMatrix 0 flippedEdge flippedLow fingerUp (faceOf flippedEdge (0, 0)) x y

/-- The polygons of the reflected diagram. -/
theorem flippedMatrix_eq : ∀ x y, flippedMatrix x y = flippedArrow x.1 y.1 := by decide +kernel

/-- The reflected diagram is nice. -/
theorem flipped_isNice : HasSmallFaces 0 flippedEdge (faceOf flippedEdge (0, 0)) := by
  unfold HasSmallFaces
  decide +kernel

/-- The arrows, between the idempotents, make up a differential. -/
theorem flippedArrow_eq : ∀ x y : FlippedGen,
    TorusAlgebra.ι (generatorIdem flippedLow x.1) * flippedArrow x.1 y.1 *
        TorusAlgebra.ι (generatorIdem flippedLow y.1) = flippedArrow x.1 y.1 ∧
      (∑ z : FlippedGen, flippedArrow x.1 z.1 * flippedArrow z.1 y.1) = 0 := by
  decide +kernel

/-- The type D structure of the reflected diagram. -/
def flippedCFD : TypeD FlippedGen where
  idem x := generatorIdem flippedLow x.1
  δ := fun x y => flippedArrow x.1 y.1
  idem_mul_δ_mul_idem x y := (flippedArrow_eq x y).1
  δ_mul_δ := Matrix.ext fun x y => (flippedArrow_eq x y).2

/-- One generator in `ι₁` with `δ x = ρ₂₃ x`. -/
def longChord : TypeD (Fin 1) where
  idem _ := 1
  δ := !![TorusAlgebra.ρ {2, 3}]
  idem_mul_δ_mul_idem x y := by fin_cases x; fin_cases y; decide +kernel
  δ_mul_δ := by decide +kernel

/-- The reflected diagram has the invariant of the solid torus with meridian `α`. -/
theorem flipped_isHomotopyEquivalent : flippedCFD.IsHomotopyEquivalent longChord := by
  refine ⟨Matrix.of fun x _ => if x.1 = {1} then TorusAlgebra.ι 1 else
      if x.1 = {4} then TorusAlgebra.ρ {3} else 0,
    Matrix.of fun _ x => if x.1 = {1} then TorusAlgebra.ι 1 else
      if x.1 = {5} then TorusAlgebra.ρ {2} else 0,
    Matrix.of fun x y => if y.1 = {2} ∧ x.1 = {3} then TorusAlgebra.ι 1 else
      if y.1 = {5} ∧ x.1 = {4} then TorusAlgebra.ι 0 else
      if y.1 = {2} ∧ x.1 = {4} then TorusAlgebra.ρ {1, 2, 3} else 0,
    0, ?_, ?_, ?_, fun x y => by simp, ?_, ?_, ?_, ?_⟩
  · exact isCompatible_of_decide _ _ _ (by decide +kernel)
  · exact isCompatible_of_decide _ _ _ (by decide +kernel)
  · exact isCompatible_of_decide _ _ _ (by decide +kernel)
  all_goals exact Matrix.ext (forall₂_eq_of_decide _ _ (by decide +kernel))

/-- **The curves of the standard diagram** of the solid torus with meridian `α`, which has a single
crossing.  Their type D structure, with a long chord, is up to homotopy equivalence what the
polygons give once the diagram is made nice by a finger. -/
theorem flipped_isHomotopyEquivalent_curves :
    (∃ N, AnalyticDiagramTest.solidTorus.IsTypeDStructure RectangleCurve.structureFamily N) ∧
      ∀ N, AnalyticDiagramTest.solidTorus.IsTypeDStructure RectangleCurve.structureFamily N →
        flippedCFD.IsHomotopyEquivalent (typeDPart N) := by
  refine ⟨FloerTheory.BorderedExamples.exists_isTypeDStructure
    ⟨univ, Filter.univ_mem, FloerTheory.BorderedExamples.structureFamily_mem univ⟩, fun N hN => ?_⟩
  obtain ⟨-, e, hi, hδ⟩ := hN
  have hg : ∀ a, e a = SolidTorusCrossing.gen := fun a =>
    FloerTheory.BorderedExamples.generator_eq_gen (e a)
  have hidem : ∀ a, N.idem a = {0} := fun a => by
    rw [hi, hg, FloerTheory.BorderedExamples.occupied_gen]
    decide
  refine TypeDTest.isHomotopyEquivalent_trans flipped_isHomotopyEquivalent
    (TypeDTest.isHomotopyEquivalent_symm (typeDPart_isHomotopyEquivalent
      ⟨fun _ => 0, fun _ => e.symm SolidTorusCrossing.gen, fun a => ?_, fun i => ?_⟩
        (fun a => ?_) (fun a => ?_) fun a b => ?_))
  · exact e.symm_apply_eq.2 (hg a).symm
  · exact Subsingleton.elim _ _
  · rw [hidem]
    decide
  · rw [hidem]
    show (1 : ZMod 2) = partIdem {0}
    decide
  · rw [hδ, hg, hg, FloerTheory.BorderedExamples.typeDCoefficient_solidTorus, map_mul, map_mul,
      algebraPart_idempotent]
    refine Eq.trans ?_ (congrArg (fun a => _ * a * _)
      (algebraPart_chordElement (c := (0, 2)) (by decide))).symm
    show TorusAlgebra.ρ {2, 3} = _
    decide +kernel

end Curves

end

end BorderedFloer.BorderedDiagramTest

namespace Supplements.BorderedDiagram

open BorderedFloer HeegaardFloer SolidTorus BorderedDiagramTest

/-- The invariant of the solid torus whose meridian has slope one: a generator `x` in `ι₀` and a
generator `y` in `ι₁`, with `δ¹ x = (ρ₁ + ρ₃) ⊗ y` and `δ¹ y = 0`. -/
theorem exists_isCFD_solidTorus : ∃ N : TypeD (Fin 2), IsCFD edge solidParam N ∧
    N.idem = ![0, 1] ∧ N.δ = !![0, TorusAlgebra.ρ {1} + TorusAlgebra.ρ {3}; 0, 0] := by
  let N : TypeD (Fin 2) :=
    { idem := ![0, 1]
      δ := !![0, TorusAlgebra.ρ {1} + TorusAlgebra.ρ {3}; 0, 0]
      idem_mul_δ_mul_idem := fun x y => by fin_cases x <;> fin_cases y <;> decide +kernel
      δ_mul_δ := by decide +kernel }
  let e : Fin 2 → SolidGen := ![⟨{2}, by decide +kernel⟩, ⟨{1}, by decide +kernel⟩]
  refine ⟨N, isCFD_of_isHomotopyEquivalent solid_isCFD
    (CurveUniqueness.isHomotopyEquivalent_of_renaming
      (Equiv.ofBijective e (by decide +kernel)) (fun x => ?_) (fun x y => ?_)), rfl, rfl⟩
  · fin_cases x <;> decide +kernel
  · rw [solidCFD_δ.1]
    fin_cases x <;> fin_cases y <;> decide +kernel

end Supplements.BorderedDiagram
