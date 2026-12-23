import Canon.BorderedFloer.HolomorphicCurves
import Canon.BorderedFloer.HolomorphicCurves.Witnesses.ConstantCurve
import Canon.BorderedFloer.StrandsAlgebra
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.BorderedFloer.ChordIota
import Canon.Lemmas.BorderedFloer.CountModule.EndChords
import Canon.Lemmas.BorderedFloer.CountModule.Levels
import Canon.Lemmas.BorderedFloer.CurveArea
import Canon.Lemmas.BorderedFloer.CurveImage.Holomorphic
import Canon.Lemmas.BorderedFloer.CurveImage.Translation
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.CurveRegularity
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.BorderedFloer.DomainCorners
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.GenusTwo.TwoChords
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Juxtaposition
import Canon.Lemmas.BorderedFloer.RectangleCurve
import Canon.Lemmas.BorderedFloer.SolidTorusCrossing
import Canon.Lemmas.BorderedFloer.SphereModel
import Canon.Lemmas.BorderedFloer.SplitCircle
import Canon.Lemmas.BorderedFloer.TorusPerturbation
import Canon.Lemmas.BorderedFloer.TriangleCount
import Canon.Lemmas.BorderedFloer.TriangleCurve
import Canon.Lemmas.BorderedFloer.TrivialStrip
import Canon.Lemmas.BorderedFloer.TrivialStrip.Smooth
import Canon.Lemmas.BorderedFloer.WeakCurve.Ends
import Canon.Lemmas.BorderedFloer.WeakCurve.Transport
import Canon.Lemmas.FurtherTheory.BorderedFloer.EndCorners
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerModel
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexOrientation
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tests for holomorphic curves of bordered diagrams and their combinatorics

* The linking and the Maslov component of sets of chords, from their definition, for products and
  under the differential.
* The complex structure of the diagram is admissible, its negative is not; generic properties, which
  hold on dense sets of structures.
* The almost complex structures of `Σ × [0, 1] × ℝ` with the four conditions of the source are the
  products of the admissible paths with the strip; countably many generic properties hold together.
* Sources have finitely many components and one label at each puncture, and no puncture lies inside.
  Their surfaces are Hausdorff, and no Klein bottle is one.
* Generalized generators have `g` points, `k` of them on arcs, and the generators are those with at
  most one on each arc; on a diagram of genus two there is one with two points on one arc.
* The curves are the maps of the source, with its ten conditions.  They run between generalized
  generators, have a homology class and finite energy, and are moved by translations of the height.
* The trivial strip over the crossing of the genus one diagram, the triangle with one chord on the
  diagonal diagram of the solid torus and the rectangle with two chords on its standard diagram are
  curves; the stretched strip and the triangle with another chord are none.
* Two maps are one point exactly when they differ by a reparametrisation and a translation.  Every
  curve is a point of a moduli space, which knows its ends, its class and the number of heights of
  its punctures and depends only on the topological type of the source; the rectangle is one for one
  order of its punctures only.
* A curve with strongly boundary monotone chords is embedded exactly when the Euler characteristic
  of its source is the embedded one.  There are embedded curves only for compatible classes and
  chords, among them the constant curve over each generator and the rectangle with its two chords.
* The triangle is the only curve of its chord and ends up to translation, so their count is one;
  empty and downward chords and the sphere give no count.
* A property that is generic though not universal, and one that is not generic.
* Values of strong boundary monotonicity, and the criterion by products in the algebra.
* The Euler measure of a region is its Euler characteristic less a quarter of its corners; Euler
  measure and index are additive, and the index drops by one at a collision of levels.
-/

namespace BorderedFloer.HolomorphicCurvesTest

open BorderedFloer Set Filter HeegaardFloer AnalyticDiagramTest Canon.Models
open scoped Manifold ContDiff Topology Real

/-- The linking of two chords on four points takes the five values of the source.  For chords with
a common end it is a half, up to sign. -/
theorem twiceLink_values :
    twiceLink ({(0, 1)} : Finset (Fin 4 × Fin 4)) {(1, 2)} = 1 ∧
      twiceLink ({(1, 2)} : Finset (Fin 4 × Fin 4)) {(0, 1)} = -1 ∧
      twiceLink ({(0, 2)} : Finset (Fin 4 × Fin 4)) {(1, 3)} = 2 ∧
      twiceLink ({(1, 3)} : Finset (Fin 4 × Fin 4)) {(0, 2)} = -2 ∧
      twiceLink ({(0, 1)} : Finset (Fin 4 × Fin 4)) {(2, 3)} = 0 ∧
      twiceLink ({(0, 3)} : Finset (Fin 4 × Fin 4)) {(1, 2)} = 0 ∧
      twiceLink ({(0, 1)} : Finset (Fin 4 × Fin 4)) {(0, 2)} = 1 ∧
      twiceLink ({(0, 2)} : Finset (Fin 4 × Fin 4)) {(0, 1)} = -1 := by
  decide

/-- Linking is antisymmetric. -/
theorem twiceLink_antisymm : ∀ a b : Fin 4 × Fin 4, a.1 < a.2 → b.1 < b.2 →
    twiceLink {a} {b} = -twiceLink {b} {a} := by
  decide

/-- The source's definition: `ι` is the number of inversions minus the multiplicity at the
initial points, also when horizontal strands are present. -/
theorem twiceIota_inv {n : ℕ} (f : Strand n) : twiceIota f.moving =
    2 * (f.inv : ℤ) - ∑ i ∈ f.source, ∑ b ∈ f.moving, twiceMultiplicity b i :=
  ChordIota.twiceIota_moving f

/-- The source's formula: on a consistent set of chords `ι` is minus the linking of the pairs and
minus half the number of chords. -/
theorem twiceIota_formula {n : ℕ} (f : Strand n) : 2 * twiceIota f.moving =
    -(∑ a ∈ f.moving, ∑ b ∈ f.moving, |twiceLink {a} {b}|) - 2 * f.moving.card := by
  let φ : Fin n × Fin n → Fin n × Fin n → ℤ := fun a b =>
    2 * (if a.1 < b.1 ∧ b.2 < a.2 then 1 else 0) - twiceMultiplicity b a.1
  have hφ : twiceIota f.moving = ∑ a ∈ f.moving, ∑ b ∈ f.moving, φ a b := by
    simp only [φ, twiceIota, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_one]
  have hone : (f.moving.card : ℤ) = ∑ a ∈ f.moving, ∑ b ∈ f.moving, if a = b then 1 else 0 := by
    simp
  -- the contributions of a pair in both orders
  have key : ∀ a ∈ f.moving, ∀ b ∈ f.moving,
      φ a b + φ b a = -|twiceLink {a} {b}| - 2 * if a = b then 1 else 0 := by
    intro a ha b hb
    have h1 := ChordIota.lt_of_mem_moving ha
    have h2 := ChordIota.lt_of_mem_moving hb
    obtain ⟨ha, -⟩ := Strand.mem_moving.1 ha
    obtain ⟨hb, -⟩ := Strand.mem_moving.1 hb
    have h3 : a.1 = b.1 → a = b := fun e => Prod.ext e (Option.some.inj (ha.symm.trans (e ▸ hb)))
    have h4 : a.2 = b.2 → a = b := fun e => Prod.ext (f.inj ha (e ▸ hb)) e
    obtain ⟨⟨a, _⟩, ⟨a', _⟩⟩ := a
    obtain ⟨⟨b, _⟩, ⟨b', _⟩⟩ := b
    simp only [φ, twiceLink, twiceMultiplicity, Finset.sum_singleton, Fin.lt_def, Fin.ext_iff,
      Prod.mk.injEq, abs_eq_max_neg] at *
    grind
  have h2 : twiceIota f.moving + twiceIota f.moving =
      ∑ a ∈ f.moving, ∑ b ∈ f.moving, (φ a b + φ b a) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => φ b a), hφ]
  rw [two_mul, h2, hone, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b hb => key a ha b hb

/-- **Products.**  `ι` of a product of strand diagrams that is not zero is the sum of those of the
factors and their linking. -/
theorem twiceIota_comp {n : ℕ} {f g : Strand n} (h : f.Composable g) :
    twiceIota (f.comp g).moving =
      twiceIota f.moving + twiceIota g.moving + twiceLink f.moving g.moving :=
  (ChordIota.twiceIota_comp_eq_iff h.1).2 h

open StrandsAlgebra in
/-- **The differential** lowers `ι` by one. -/
theorem twiceIota_differential {n : ℕ} {f g : Strand n} (h : differential (single f) g ≠ 0) :
    twiceIota g.moving = twiceIota f.moving - 2 := by
  rw [differential_apply] at h
  obtain ⟨f', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨q, hq, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  obtain ⟨⟨hg, hinv⟩, hf⟩ := h
  obtain rfl : f' = f := by_contra fun hne => hf (if_neg hne)
  obtain ⟨m, l, hl, hm, hlt, hle, hml⟩ := Strand.exists_of_mem_inversions hq
  obtain ⟨g', hg', hs, -⟩ := Strand.exists_swap hl hm (hlt.le.trans hle) (hle.trans hml.le)
  obtain rfl : g = g' := Subtype.ext (hg.symm.trans hg'.symm)
  exact (Strand.inv_succ_iff_twiceIota hs (Strand.mult_swap hl hm hlt hle hml hs hg')).1 hinv

/-- For sequences the linkings of earlier with later sets are added, so the order matters. -/
theorem twiceIotaSequence_values :
    twiceIotaSequence ([{(0, 1)}, {(1, 2)}] : List (Finset (Fin 4 × Fin 4))) = -1 ∧
      twiceIotaSequence ([{(1, 2)}, {(0, 1)}] : List (Finset (Fin 4 × Fin 4))) = -3 ∧
      twiceIotaSequence ([{(0, 1)}, {(1, 2)}, {(2, 3)}] : List (Finset (Fin 4 × Fin 4))) = -1 ∧
      twiceIotaSequence ([{(0, 2)}, {(1, 3)}] : List (Finset (Fin 4 × Fin 4))) = 0 ∧
      twiceIotaSequence ([{(0, 2), (1, 3)}] : List (Finset (Fin 4 × Fin 4))) = -4 ∧
      twiceIotaSequence ([] : List (Finset (Fin 4 × Fin 4))) = 0 := by
  decide

/-- The number of intervals common to a chord and to a second one moved down by one interval. -/
theorem sum_shifted_indicators {n : ℕ} (a b : Fin n × Fin n) :
    ∑ i ∈ Finset.range n, (if (a.1 : ℕ) ≤ i ∧ i < a.2 then (1 : ℤ) else 0) *
        (if (b.1 : ℕ) ≤ i + 1 ∧ i + 1 < b.2 then 1 else 0) =
      ((min (a.2 : ℕ) ((b.2 : ℕ) - 1) - max (a.1 : ℕ) ((b.1 : ℕ) - 1) : ℕ) : ℤ) := by
  rw [← Nat.card_Ico, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [ite_zero_mul_ite_zero, mul_one, Nat.cast_one]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, max_le_iff, lt_min_iff]
  have := a.2.isLt
  omega

/-- In the numbers `u i`, `v i` of chords over the intervals, the linking is half the sum of
`u i * v (i + 1) - u (i + 1) * v i`. -/
theorem twiceLink_eq_sum_intervals {n : ℕ} (ρ σ : Finset (Fin n × Fin n))
    (hρ : ∀ c ∈ ρ, c.1 < c.2) (hσ : ∀ c ∈ σ, c.1 < c.2) :
    let u := fun (τ : Finset (Fin n × Fin n)) (i : ℕ) =>
      ∑ c ∈ τ, if (c.1 : ℕ) ≤ i ∧ i < c.2 then (1 : ℤ) else 0
    twiceLink ρ σ = ∑ i ∈ Finset.range n, (u ρ i * u σ (i + 1) - u ρ (i + 1) * u σ i) := by
  intro u
  simp only [u, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, twiceLink]
  rw [Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hswap := Finset.sum_congr (s₁ := Finset.range n) rfl fun i (_ : i ∈ _) =>
    mul_comm (if (a.1 : ℕ) ≤ i + 1 ∧ i + 1 < a.2 then (1 : ℤ) else 0)
      (if (b.1 : ℕ) ≤ i ∧ i < b.2 then 1 else 0)
  rw [Finset.sum_sub_distrib, hswap, sum_shifted_indicators, sum_shifted_indicators]
  have h1 : (a.1 : ℕ) < a.2 := hρ a ha
  have h2 : (b.1 : ℕ) < b.2 := hσ b hb
  have := a.2.isLt
  simp only [twiceMultiplicity, Fin.lt_def, Fin.ext_iff]
  split_ifs <;> omega

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The domain of the empty curve is zero on the regions. -/
theorem empty_domain (u : Empty → H.Surface) : H.IsDomain u fun _ => 0 := by
  refine ⟨fun _ _ _ _ => rfl, ∅, Set.countable_empty, fun a _ => ?_⟩
  rw [Subsingleton.elim (u ⁻¹' {a}) ∅, Set.ncard_empty, Nat.cast_zero]

/-! ### Almost complex structures -/

/-- The complex structure of the diagram is split over every set. -/
theorem standard_mem_structuresSplitOver (V : Set H.Surface) :
    ((fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) :
      EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V :=
  smul_I_mem_structuresSplitOver H V

/-- **Example.** The product of the two complex structures is admissible. -/
theorem standard_mem_admissibleStructures :
    ((fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) :
      EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.admissibleStructures :=
  ⟨univ, univ_mem, standard_mem_structuresSplitOver H univ⟩

/-- **Non-example.** The opposite structure has the wrong orientation. -/
theorem opposite_notMem_admissibleStructures :
    ((fun _ _ => -((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) :
      EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∉ H.admissibleStructures := by
  rintro ⟨V, -, h⟩
  have := (h.2 0 (left_mem_Icc.2 zero_le_one)).1 H.puncture (1 : ℂ) one_ne_zero
  change 0 < ((starRingEnd ℂ) 1 * -(Complex.I * 1)).im at this
  norm_num at this

/-- **Non-example.** A family that vanishes somewhere is no admissible structure. -/
theorem notMem_admissibleStructures_of_zero {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    {a : H.Surface} (h : J 0 a = 0) : J ∉ H.admissibleStructures := by
  rintro ⟨V, -, hJ⟩
  have := (hJ.2 0 (left_mem_Icc.2 zero_le_one)).1 a (1 : ℂ) one_ne_zero
  rw [h] at this
  change 0 < ((starRingEnd ℂ) 1 * (0 : ℂ)).im at this
  simp at this

/-- An admissible structure is that of the diagram on a neighbourhood of the puncture, so at the
puncture. -/
theorem admissibleStructures_at_puncture {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (h : J ∈ H.admissibleStructures) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : ℂ) :
    (J s H.puncture v : ℂ) = Complex.I * v := by
  obtain ⟨V, hV, hJ⟩ := h
  exact (hJ.2 s hs).2 H.puncture (mem_of_mem_nhds hV) v

/-- Split over the whole surface, the only structure is the complex one. -/
theorem structuresSplitOver_univ {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (h : J ∈ H.structuresSplitOver univ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a : H.Surface)
    (v : ℂ) : (J s a v : ℂ) = Complex.I * v :=
  (h.2 s hs).2 a trivial v

/-- There is a small neighbourhood of the puncture. -/
theorem exists_small_neighbourhood :
    ∃ V, IsOpen V ∧ H.puncture ∈ V ∧ closure V ⊆ H.endChart.source := by
  obtain ⟨hp, h0, ht, -, -⟩ := H.endChart_spec
  refine ⟨H.endChart.source ∩ H.endChart ⁻¹' Metric.ball 0 (1 / 2),
    H.endChart.isOpen_inter_preimage Metric.isOpen_ball, ⟨hp, by simp [h0]⟩, ?_⟩
  have hsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ H.endChart.target := by
    rw [ht]
    exact Metric.closedBall_subset_ball (by norm_num)
  refine (closure_minimal ?_ (((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono hsub)).isClosed)).trans ?_
  · rintro a ⟨ha, hb⟩
    exact ⟨H.endChart a, Metric.ball_subset_closedBall hb, H.endChart.left_inv ha⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact H.endChart.map_target (hsub hw)

/-- What always holds holds generically, and what never holds does not. -/
theorem generic_true_not_false :
    H.HoldsForGenericStructure (fun _ => True) ∧ ¬ H.HoldsForGenericStructure fun _ => False := by
  refine ⟨fun V _ _ _ => ⟨univ, IsGδ.univ, dense_univ, fun _ _ => trivial⟩, fun h => ?_⟩
  obtain ⟨V, h1, h2, h3⟩ := exists_small_neighbourhood H
  obtain ⟨G, -, hG, hP⟩ := h V h1 h2 h3
  have : Nonempty (H.structuresSplitOver V) := ⟨⟨_, standard_mem_structuresSplitOver H V⟩⟩
  obtain ⟨J, hJ⟩ := hG.nonempty
  exact hP J hJ

/-- At the puncture every admissible structure is the complex one. -/
theorem generic_at_puncture : H.HoldsForGenericStructure fun J =>
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, (J s H.puncture v : ℂ) = Complex.I * v :=
  fun _ _ hp _ => ⟨univ, IsGδ.univ, dense_univ, fun J _ s hs v => (J.2.2 s hs).2 _ hp v⟩

/-- Admissibility is generic: the structures split over a neighbourhood are admissible. -/
theorem generic_admissible : H.HoldsForGenericStructure fun J =>
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.admissibleStructures :=
  fun V hV hp _ => ⟨univ, IsGδ.univ, dense_univ, fun J _ => ⟨V, hV.mem_nhds hp, J.2⟩⟩

/-- What follows from a generic property is generic. -/
theorem generic_mono {P Q : H.StructureFamily → Prop} (h : H.HoldsForGenericStructure P)
    (hPQ : ∀ J, P J → Q J) : H.HoldsForGenericStructure Q := fun V h1 h2 h3 => by
  obtain ⟨G, hG, hd, hP⟩ := h V h1 h2 h3
  exact ⟨G, hG, hd, fun J hJ => hPQ _ (hP J hJ)⟩

/-! ### The almost complex structures of the source -/

/-- A real endomorphism of the plane with square `-1` turns all vectors the same way. -/
theorem im_conj_mul_pos {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (L v) = -v) {v w : ℂ}
    (h : 0 < ((starRingEnd ℂ) v * L v).im) (hw : w ≠ 0) : 0 < ((starRingEnd ℂ) w * L w).im := by
  -- in the basis `v`, `L v` every vector is turned by `det` times a sum of squares
  set d := ((starRingEnd ℂ) v * L v).im with hd
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, w = x • v + y • L v := by
    have e1 : d = v.re * (L v).im - v.im * (L v).re := by simp [hd]; ring
    refine ⟨(w.re * (L v).im - w.im * (L v).re) / d, (v.re * w.im - v.im * w.re) / d, ?_⟩
    have h0 : d ≠ 0 := h.ne'
    apply Complex.ext <;> simp <;> field_simp <;> rw [e1] <;> ring
  have e : ((starRingEnd ℂ) (x • v + y • L v) * L (x • v + y • L v)).im = (x ^ 2 + y ^ 2) * d := by
    rw [L.map_add, L.map_smul, L.map_smul, hL, hd]
    simp
    ring
  rw [e]
  refine mul_pos (lt_of_le_of_ne (by positivity) fun h0 => hw ?_) h
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  simp [hx, hy]

/-- The points at which an almost complex structure induces the orientation form an open set. -/
theorem isOpen_setOf_turns
    {J : ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
    (hJ : Continuous fun z : TangentBundle 𝓘(ℝ, ℂ) H.Surface =>
      (⟨z.1, J z.1 z.2⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface))
    (hsq : ∀ a v, J a (J a v) = -v) :
    IsOpen {a | 0 < (J a (1 : ℂ) : ℂ).im} := by
  refine isOpen_iff_mem_nhds.2 fun a₀ h₀ => ?_
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) a₀
  have ha₀ : a₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let K : H.Surface → ℂ := fun a => (e ⟨a, J a (e.symm a 1)⟩).2
  have hK : ContinuousAt K a₀ := by
    have h1 : ContinuousAt (fun a => (⟨a, e.symm a 1⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface)) a₀ := by
      refine (e.continuousAt_symm_prodMk_left (v := (1 : ℂ)) ha₀).congr ?_
      filter_upwards [e.open_baseSet.mem_nhds ha₀] with a ha
      exact (e.mk_symm ha 1).symm
    exact continuous_snd.continuousAt.comp
      ((e.continuousAt (e.mem_source.2 ha₀)).comp ((hJ.continuousAt).comp h1))
  -- the trivialisation is complex linear on the fibres, so it changes no sign
  have hsign : ∀ a ∈ e.baseSet, 0 < (K a).im ↔ 0 < (J a (1 : ℂ) : ℂ).im := by
    intro a ha
    let T : ℂ → ℂ := fun v => (e (⟨a, v⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface)).2
    have hT : ∀ v : ℂ, T v = v * T 1 := by
      intro v
      have hl : IsLinearMap ℝ T := e.linear ℝ ha
      have hI : T Complex.I = Complex.I * T 1 := by
        simpa using ComplexStructurePath.trivializationAt_smul_I (X := H.Surface)
          (x₀ := a₀) (x := a) (by simpa [e] using ha) (1 : ℂ)
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hv, hl.map_add, hl.map_smul, hl.map_smul, hI]
      conv_rhs => rw [hv]
      simp only [Complex.real_smul]
      ring
    set v : ℂ := e.symm a 1 with hv
    have h1 : v * T 1 = 1 := by
      rw [← hT]
      exact congrArg Prod.snd (e.apply_mk_symm ha 1)
    have hv0 : v ≠ 0 := left_ne_zero_of_mul_eq_one h1
    let L : ℂ →L[ℝ] ℂ := J a
    have him : ((starRingEnd ℂ) v * L v).im = Complex.normSq v * (K a).im := by
      rw [← Complex.im_ofReal_mul, Complex.normSq_eq_conj_mul_self]
      show _ = ((starRingEnd ℂ) v * v * T (L v)).im
      rw [hT (L v), mul_mul_mul_comm, h1, mul_one]
    have hn : 0 < Complex.normSq v := Complex.normSq_pos.2 hv0
    have h1' : ((starRingEnd ℂ) 1 * L 1).im = (L 1).im := by rw [map_one, one_mul]
    show 0 < (K a).im ↔ 0 < (L 1).im
    rw [← mul_pos_iff_of_pos_left hn, ← him, ← h1']
    exact ⟨fun h => im_conj_mul_pos (hsq a) h one_ne_zero, fun h => im_conj_mul_pos (hsq a) h hv0⟩
  have hpos : ∀ᶠ a in 𝓝 a₀, 0 < (K a).im :=
    (Complex.continuous_im.continuousAt.comp hK).eventually (lt_mem_nhds ((hsign a₀ ha₀).2 h₀))
  filter_upwards [hpos, e.open_baseSet.mem_nhds ha₀] with a ha hab
  exact (hsign a hab).1 ha

/-- An almost complex structure of the surface that is the complex structure at the puncture
induces the orientation everywhere. -/
theorem turns_of_puncture
    {J : ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
    (hJ : Continuous fun z : TangentBundle 𝓘(ℝ, ℂ) H.Surface =>
      (⟨z.1, J z.1 z.2⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface))
    (hsq : ∀ a v, J a (J a v) = -v) (hp : (J H.puncture (1 : ℂ) : ℂ) = Complex.I)
    (a : H.Surface) {v : ℂ} (hv : v ≠ 0) :
    let w : ℂ := J a v
    0 < ((starRingEnd ℂ) v * w).im := by
  have ho := isOpen_setOf_turns H hJ hsq
  have ho' := isOpen_setOf_turns H (J := fun a => -J a)
    ((hJ.comp (hJ.comp hJ)).congr fun z => by
      show (⟨z.1, J z.1 (J z.1 (J z.1 z.2))⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface) = _
      rw [hsq]
      rfl)
    fun a v => by
      show -(J a (-J a v)) = -v
      rw [map_neg, neg_neg, hsq]
  have hne : ∀ (L : ℂ →L[ℝ] ℂ), (∀ v, L (L v) = -v) → (L 1).im ≠ 0 := fun L hL h0 => by
    have e : L 1 = (L 1).re • (1 : ℂ) := Complex.ext (by simp) (by simp [h0])
    have h2 := hL 1
    rw [e, map_smul, e, smul_smul] at h2
    have := congrArg Complex.re h2
    simp at this
    nlinarith [mul_self_nonneg (L 1).re]
  have hcl : IsClopen {a | 0 < (J a (1 : ℂ) : ℂ).im} := by
    refine ⟨⟨?_⟩, ho⟩
    convert ho' using 1
    ext a
    let L : ℂ →L[ℝ] ℂ := J a
    show ¬ 0 < (L 1).im ↔ 0 < (-L 1).im
    rw [Complex.neg_im, neg_pos, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hne L (hsq a)), le_of_lt⟩
  have ha : a ∈ {a | 0 < (J a (1 : ℂ) : ℂ).im} :=
    (hcl.eq_univ ⟨H.puncture, by simp [hp]⟩).symm ▸ mem_univ a
  let L : ℂ →L[ℝ] ℂ := J a
  exact im_conj_mul_pos (hsq a) (v := 1) (by rw [map_one, one_mul]; exact ha) hv

/-- The conditions of the source on an almost complex structure `J` of `Σ × [0, 1] × ℝ`, with the
puncture filled in: it is smooth, the projection to the strip is holomorphic, `J` takes `∂/∂s` to
`∂/∂t`, translations are holomorphic and `J` is the product structure near the puncture.  The
strip consists of the complex numbers `s + i t` with `0 ≤ s ≤ 1`. -/
structure IsAdmissibleOnProduct (J : ∀ q : H.Surface × ℂ,
    TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q →L[ℝ] TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q) :
    Prop where
  smooth : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent ∞
    (fun z : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ) =>
      (⟨z.1, J z.1 z.2⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ)))
    {z | z.1.2.re ∈ Icc (0 : ℝ) 1}
  sq : ∀ a w, w.re ∈ Icc (0 : ℝ) 1 → ∀ v, J (a, w) (J (a, w) v) = -v
  projection : ∀ a w, w.re ∈ Icc (0 : ℝ) 1 → ∀ v : ℂ × ℂ,
    (J (a, w) v : ℂ × ℂ).2 = Complex.I * v.2
  vertical : ∀ a w, w.re ∈ Icc (0 : ℝ) 1 → J (a, w) ((0, 1) : ℂ × ℂ) = ((0, Complex.I) : ℂ × ℂ)
  translation : ∀ a w, w.re ∈ Icc (0 : ℝ) 1 → ∀ (r : ℝ) (v : ℂ × ℂ),
    (J (a, w + r * Complex.I) v : ℂ × ℂ) = J (a, w) v
  split : ∃ V ∈ 𝓝 H.puncture, ∀ a ∈ V, ∀ w, w.re ∈ Icc (0 : ℝ) 1 → ∀ v : ℂ × ℂ,
    J (a, w) v = ((Complex.I * v.1, Complex.I * v.2) : ℂ × ℂ)

/-- **The notion of the source.** The almost complex structures of `Σ × [0, 1] × ℝ` with the
conditions of the source preserve both factors: they are the products of the admissible paths
with the complex structure of the strip. -/
theorem isAdmissibleOnProduct_iff (J : ∀ q : H.Surface × ℂ,
    TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q →L[ℝ] TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q) :
    IsAdmissibleOnProduct H J ↔ ∃ j ∈ H.admissibleStructures,
      ∀ a w, w.re ∈ Icc (0 : ℝ) 1 → ∀ v : ℂ × ℂ,
        J (a, w) v = ((j w.re a v.1, Complex.I * v.2) : ℂ × ℂ) := by
  constructor
  · intro h
    let L : ℝ → H.Surface → (ℂ × ℂ →L[ℝ] ℂ × ℂ) := fun s a => J (a, (s : ℂ))
    let K : ℝ → H.Surface → (ℂ →L[ℝ] ℂ) := fun s a =>
      (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((L s a).comp (ContinuousLinearMap.inl ℝ ℂ ℂ))
    -- on the fibres of the two projections
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a v, L s a (v, 0) = (K s a v, 0) := by
      intro s hs a v
      refine Prod.ext rfl ?_
      have := h.projection a s hs (v, 0)
      rw [mul_zero] at this
      exact this
    have h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a w, L s a (0, w) = (0, Complex.I * w) := by
      intro s hs a w
      have e1 : L s a (0, 1) = (0, Complex.I) := h.vertical a s hs
      have e2 : L s a (0, Complex.I) = (0, -1) := by
        have e3 : L s a (L s a (0, 1)) = -(0, 1) := h.sq a s hs ((0, 1) : ℂ × ℂ)
        rw [e1] at e3
        rw [e3]
        simp
      have hw : ((0, w) : ℂ × ℂ) = w.re • (0, 1) + w.im • (0, Complex.I) :=
        Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      rw [hw, map_add, map_smul, map_smul, e1, e2]
      exact Prod.ext (by simp) (Complex.ext (by simp) (by simp))
    have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a v, K s a (K s a v) = -v := by
      intro s hs a v
      have e : L s a (L s a (v, 0)) = -(v, 0) := h.sq a s hs ((v, 0) : ℂ × ℂ)
      rw [h1 s hs, h1 s hs] at e
      exact congrArg Prod.fst e
    have hJ : ∀ a w, w.re ∈ Icc (0 : ℝ) 1 → ∀ v : ℂ × ℂ,
        J (a, w) v = ((K w.re a v.1, Complex.I * v.2) : ℂ × ℂ) := by
      intro a w hw v
      have e := h.translation a w.re hw w.im v
      rw [Complex.re_add_im] at e
      refine e.trans ?_
      show L w.re a v = _
      have hv : v = (v.1, 0) + (0, v.2) := by simp
      rw [hv, map_add, h1 _ hw, h2 _ hw]
      simp
    have hsm : IsAlmostComplexPath 𝓘(ℝ, ℂ) (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) := by
      refine ⟨hsq, ?_⟩
      have hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ).tangent) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent ∞
          fun a : ℝ × TangentBundle 𝓘(ℝ, ℂ) H.Surface =>
            (equivTangentBundleProd 𝓘(ℝ, ℂ) H.Surface 𝓘(ℝ, ℂ) ℂ).symm
              (a.2, Bundle.zeroSection ℂ (TangentSpace 𝓘(ℝ, ℂ)) (a.1 : ℂ)) :=
        contMDiff_equivTangentBundleProd_symm.comp (contMDiff_snd.prodMk
          ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ))).comp
            (Complex.ofRealCLM.contMDiff.comp contMDiff_fst)))
      exact (contMDiff_fst.comp contMDiff_equivTangentBundleProd).comp_contMDiffOn
        (h.smooth.comp hψ.contMDiffOn fun a ha => ha.1)
    refine ⟨K, ?_, hJ⟩
    obtain ⟨V, hV, hsp⟩ := h.split
    refine ⟨V, hV, hsm, fun s hs => ⟨fun a v hv => ?_, fun a ha v => ?_⟩⟩
    · refine turns_of_puncture H (J := K s) ?_ (hsq s hs) ?_ a hv
      · exact continuousOn_univ.1 ((hsm.2.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn fun z _ => ⟨hs, mem_univ z⟩))
      · have := congrArg Prod.fst (hsp H.puncture (mem_of_mem_nhds hV) s hs (1, 0))
        rw [mul_one] at this
        exact this
    · exact congrArg Prod.fst (hsp a ha s hs (v, 0))
  · rintro ⟨j, ⟨V, hV, hj, hj'⟩, hJ⟩
    refine ⟨?_, fun a w hw v => ?_, fun a w hw v => by rw [hJ a w hw], fun a w hw => ?_,
      fun a w hw r v => ?_, V, hV, fun a ha w hw v => ?_⟩
    · have hπ := contMDiff_equivTangentBundleProd (n := ∞) (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
        (I' := 𝓘(ℝ, ℂ)) (M' := ℂ)
      have hre : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent 𝓘(ℝ, ℝ) ∞
          fun z : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ) => z.1.2.re :=
        Complex.reCLM.contMDiff.comp
          (contMDiff_snd.comp (Bundle.contMDiff_proj (TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)))))
      refine ((contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
        ((hj.2.comp (hre.prodMk (contMDiff_fst.comp hπ)).contMDiffOn
          fun z hz => ⟨hz, mem_univ _⟩).prodMk ((ComplexStructurePath.contMDiff_tangent_smul_I
            (E := ℂ) (X := ℂ)).comp (contMDiff_snd.comp hπ)).contMDiffOn))).congr fun z hz => ?_
      obtain ⟨⟨a, w⟩, v⟩ := z
      exact congrArg (Bundle.TotalSpace.mk (a, w)) (hJ a w hz v)
    · refine (congrArg (J (a, w)) (hJ a w hw v)).trans ((hJ a w hw _).trans ?_)
      refine Prod.ext (hj.1 _ hw a v.1) ?_
      show Complex.I * (Complex.I * v.2) = -v.2
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · rw [hJ a w hw]
      refine Prod.ext (map_zero (j w.re a)) (mul_one _)
    · have e : (w + r * Complex.I).re = w.re := by simp
      rw [hJ a w hw, hJ a _ (e.symm ▸ hw), e]
    · rw [hJ a w hw]
      exact Prod.ext ((hj' _ hw).2 a ha v.1) rfl

/-- Every admissible structure is split over one of the small open neighbourhoods of the puncture
over which generic structures are taken. -/
theorem mem_admissibleStructures_iff {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} :
    J ∈ H.admissibleStructures ↔ ∃ V, IsOpen V ∧ H.puncture ∈ V ∧ closure V ⊆ H.endChart.source ∧
      J ∈ H.structuresSplitOver V := by
  refine ⟨fun ⟨V, hV, hJ⟩ => ?_, fun ⟨V, hV, hp, _, hJ⟩ => ⟨V, hV.mem_nhds hp, hJ⟩⟩
  obtain ⟨U, hU, hpU, hUs⟩ := exists_splitRegion H
  refine ⟨U ∩ interior V, hU.inter isOpen_interior, ⟨hpU, mem_interior_iff_mem_nhds.2 hV⟩,
    (closure_mono inter_subset_left).trans hUs, hJ.1, fun s hs =>
      ⟨(hJ.2 s hs).1, fun a ha => (hJ.2 s hs).2 a (interior_subset ha.2)⟩⟩

/-- **Generic properties are dense**: so are, among all admissible structures, those with a generic
property. -/
theorem generic_dense {P : H.StructureFamily → Prop} (h : H.HoldsForGenericStructure P) :
    Dense {J : H.admissibleStructures | P (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)} := by
  intro J
  obtain ⟨V, hV, hp, hc, hJ⟩ := (mem_admissibleStructures_iff H).1 J.2
  obtain ⟨G, -, hG, hP⟩ := h V hV hp hc
  let i : H.structuresSplitOver V → H.admissibleStructures :=
    fun J => ⟨J, V, hV.mem_nhds hp, J.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  refine closure_mono ?_ (image_closure_subset_closure_image hi (mem_image_of_mem i (hG ⟨J, hJ⟩)))
  rintro _ ⟨J, hJ, rfl⟩
  exact hP J hJ

/-- The structures split over a set form a Baire space, so that generic ones exist. -/
theorem baireSpace_structures (V : Set H.Surface) : BaireSpace (H.structuresSplitOver V) :=
  baireSpace_structuresSplitOver H V

/-- **Countably many generic properties hold together for a generic structure**, as the source
needs for all partitions at once. -/
theorem generic_forall {ι : Type*} [Countable ι] {P : ι → H.StructureFamily → Prop}
    (h : ∀ i, H.HoldsForGenericStructure (P i)) :
    H.HoldsForGenericStructure fun J => ∀ i, P i J := by
  intro V h1 h2 h3
  have := baireSpace_structuresSplitOver H V
  choose G hG hd hP using fun i => h i V h1 h2 h3
  exact ⟨⋂ i, G i, .iInter hG, dense_iInter_of_Gδ hG hd, fun J hJ i => hP i J (mem_iInter.1 hJ i)⟩

/-! ### Decorated sources and generalized generators -/

section Sources

variable (S : DecoratedSource k)

/-- A source has finitely many components. -/
theorem finite_components : Finite (ConnectedComponents S.Surface) := by
  obtain ⟨_, _, -⟩ := S.surface_spec
  have : LocallyConnectedSpace S.Surface :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.Surface
  infer_instance

/-- The surface of a source is Hausdorff: a disc with a doubled point is none. -/
theorem t2Space_surface : T2Space S.Surface := by
  obtain ⟨-, _, hS, -⟩ := S.surface_spec
  exact hS.toT2Space

open StatementNotions.OpenModuli in
/-- **Non-example.** A Klein bottle is the surface of no source: a Riemann surface is orientable. -/
theorem isEmpty_homeomorph_kleinBottle : IsEmpty (Manifold.KleinBottle ≃ₜ S.Surface) := by
  obtain ⟨-, _, _, -⟩ := S.surface_spec
  refine ⟨fun e => Manifold.KleinBottle.not_isOrientable ?_⟩
  have h1 : IsManifold (𝓡∂ 2) 1 S.Surface := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o, -⟩ := exists_isComplexOrientation (J := fun _ : S.Surface => timesI)
    (fun _ => timesI_timesI) ((contMDiff_timesI (I := 𝓘(ℝ, ℝ)) (B := ℝ)).continuous.comp
      (Continuous.prodMk_right (0 : ℝ)))
  have h2 := e.isManifold_pullback (𝓡∂ 2) 1
  have h3 : @Manifold.IsOrientableB _ _ _ _ _ (𝓡∂ 2) Manifold.KleinBottle _
      e.chartedSpacePullback h2 _ := by
    let _ := e.chartedSpacePullback (H := EuclideanHalfSpace 2)
    exact Manifold.IsOrientableB.of_diffeomorph le_rfl (e.diffeomorphPullback (𝓡∂ 2) 1).symm ⟨o⟩
  exact @Manifold.isOrientable_of_isOrientable _ _ _ _ _ _ _ _ _ _ e.chartedSpacePullback h2
    _ _ _ _ _ _ (𝓡∂ 2) _ _ (by simp) rfl h3

/-- Each puncture has one label: the numbers of punctures of the three kinds add up to the number
of all. -/
theorem ncard_punctures : (S.minus ∪ S.plus ∪ S.east).ncard =
    S.minus.ncard + S.plus.ncard + S.east.ncard := by
  obtain ⟨hf, h1, h2⟩ := S.label_spec
  rw [ncard_union_eq h2 (hf.subset subset_union_left) (hf.subset subset_union_right),
    ncard_union_eq h1 (hf.subset (subset_union_left.trans subset_union_left))
      (hf.subset (subset_union_right.trans subset_union_left))]

/-- **Non-example.** A disc with a puncture inside is no source: if the surface is the closed unit
disc, the punctures lie on the unit circle. -/
theorem norm_puncture_disc (φ : S.Surface ≃ₜ Metric.closedBall (0 : ℂ) 1) {q : S.Surface}
    (hq : q ∈ S.minus ∪ S.plus ∪ S.east) : ‖(φ q : ℂ)‖ = 1 := by
  obtain ⟨-, _, -, hb⟩ := S.surface_spec
  have h := hb hq
  rw [← TopManifold.boundary_eq_modelBoundary,
    ← TopManifold.mem_boundary_iff_of_isOpenEmbedding φ.isOpenEmbedding,
    TopManifold.boundary_complexClosedBall] at h
  exact h

end Sources

section Generators

variable {H} (x : H.GeneralizedGenerator)

/-- A generalized generator has `g` points, one on each β-circle. -/
theorem generalizedGenerator_ncard : x.1.ncard = H.genus := by
  rw [show x.1 = range x.point from subset_antisymm
    (fun a ha => x.exists_point_eq ha) (range_subset_iff.2 fun j => (x.point_mem j).1),
    ncard_range_of_injective x.point_injective, Nat.card_fin]

/-- Of its points `k` lie on arcs. -/
theorem generalizedGenerator_arcs : (x.1 ∩ ⋃ i, range (H.arc i)).ncard = k := by
  choose f hf hu using fun l => x.2.2.2 l
  have hA : (x.1 ∩ ⋃ l, range (H.alpha l)).ncard = H.alphaCount := by
    have hx : x.1 ∩ ⋃ l, range (H.alpha l) = range f := by
      refine subset_antisymm (fun a ha => ?_) ?_
      · obtain ⟨l, hl⟩ := mem_iUnion.1 ha.2
        exact ⟨l, (hu l a ⟨ha.1, hl⟩).symm⟩
      · rintro _ ⟨l, rfl⟩
        exact ⟨(hf l).1, mem_iUnion.2 ⟨l, (hf l).2⟩⟩
    rw [hx, ncard_range_of_injective, Nat.card_fin]
    intro l m hlm
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.2 hne) (hf l).2 (hlm ▸ (hf m).2)
  have hsplit : x.1 = (x.1 ∩ ⋃ l, range (H.alpha l)) ∪ (x.1 ∩ ⋃ i, range (H.arc i)) := by
    refine subset_antisymm (fun a ha => ?_) (union_subset inter_subset_left inter_subset_left)
    rcases (x.2.1 ha).1.1 with (h | h) | h
    · exact absurd h (x.2.1 ha).1.2
    · exact .inl ⟨ha, h⟩
    · exact .inr ⟨ha, h⟩
  have hdis : Disjoint (x.1 ∩ ⋃ l, range (H.alpha l)) (x.1 ∩ ⋃ i, range (H.arc i)) :=
    disjoint_left.2 fun a ha hb => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 ha.2
      obtain ⟨i, hi⟩ := mem_iUnion.1 hb.2
      exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 l) hi hl
  have hfin : x.1.Finite := (finite_crossings H).subset fun a ha => ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩
  have hg := generalizedGenerator_ncard x
  rw [hsplit, ncard_union_eq hdis (hfin.inter_of_left _) (hfin.inter_of_left _), hA,
    AnalyticBorderedDiagram.genus] at hg
  omega

/-- The generators are the generalized generators with at most one point on each arc. -/
theorem range_generalized : range (AnalyticBorderedDiagram.Generator.generalized (H := H)) =
    {x | ∀ i, (x.1 ∩ range (H.arc i)).Subsingleton} := by
  refine subset_antisymm (range_subset_iff.2 fun x => x.2.2.2.2) fun x hx => ?_
  exact ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hx⟩, rfl⟩

end Generators

/-- With two arcs, of which a generalized generator meets one in one point, all are generators. -/
theorem surjective_generalized {Z : PointedMatchedCircle 1} (H : AnalyticBorderedDiagram Z) :
    Function.Surjective (AnalyticBorderedDiagram.Generator.generalized (H := H)) := by
  refine range_eq_univ.1 (eq_univ_of_forall fun x => ?_)
  rw [range_generalized]
  intro i
  obtain ⟨a, ha⟩ := ncard_eq_one.1 (generalizedGenerator_arcs x)
  exact (ha ▸ subsingleton_singleton).anti
    (inter_subset_inter_right _ (subset_iUnion (fun i => range (H.arc i)) i))

/-- **Example.** On a diagram of genus two with four arcs there is a generalized generator with both
its points on one arc. -/
theorem exists_generalized_two_points : ∃ x : GenusTwo.diagram.GeneralizedGenerator,
    (x.1 ∩ range (GenusTwo.diagram.arc (1 : Fin 4))).ncard = 2 := by
  choose p hp using GenusTwo.range_beta_inter_arc_nonempty
  have hβ : ∀ {i j : Fin 2}, p i ∈ range (GenusTwo.beta j) → i = j := fun {i j} h =>
    by_contra fun hne => disjoint_left.1 (GenusTwo.disjoint_beta hne) (hp i).1 h
  have hinj : Function.Injective p := fun i j e => hβ (e ▸ (hp j).1)
  refine ⟨⟨range p, ?_, fun j => ⟨p j, ⟨⟨j, rfl⟩, (hp j).1⟩, ?_⟩, fun i => i.elim0⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨⟨Or.inr (mem_iUnion.2 ⟨_, (hp j).2⟩), fun h => ?_⟩, mem_iUnion.2 ⟨j, (hp j).1⟩⟩
    exact disjoint_left.1 (GenusTwo.diagram.circle_spec.1 j).2 (hp j).1
      (mem_singleton_iff.1 h ▸ GenusTwo.diagram.endChart_spec.1)
  · rintro _ ⟨⟨i, rfl⟩, h⟩
    rw [hβ h]
  · exact (congrArg ncard (inter_eq_left.2 (range_subset_iff.2 fun j => (hp j).2))).trans
      ((ncard_range_of_injective hinj).trans (Nat.card_fin 2))

/-- So with four arcs not all generalized generators are generators. -/
theorem not_surjective_generalized : ¬ Function.Surjective
    (AnalyticBorderedDiagram.Generator.generalized (H := GenusTwo.diagram)) := by
  intro h
  obtain ⟨x, hx⟩ := exists_generalized_two_points
  have hs := range_generalized.subset (h x) (1 : Fin 4)
  have := (ncard_le_one hs.finite).2 fun a ha b hb => hs ha hb
  omega

/-- **Non-example.** No points do not form a generalized generator if there are β-circles. -/
theorem not_generalizedGenerator_empty (hg : 0 < H.genus) :
    ¬ ∃ x : H.GeneralizedGenerator, x.1 = ∅ := by
  rintro ⟨x, hx⟩
  have := generalizedGenerator_ncard x
  rw [hx, ncard_empty] at this
  exact hg.ne this

/-! ### The conditions of the source -/

section Conditions

variable {H} {J : H.admissibleStructures} {S : DecoratedSource k}
  [ChartedSpace (EuclideanHalfSpace 2) S.Surface] {u : S.Surface → H.Surface} {v : S.Surface → ℂ}
  {n : H.Surface → ℤ}

/-- **Ends.**  A curve runs from one generalized generator to another: at its punctures at `-∞`, and
likewise at those at `+∞`, it has the values of a generalized generator, each once. -/
theorem curve_ends (h : H.IsCurve J S u v) :
    ∃ x y : H.GeneralizedGenerator, BijOn u S.minus x.1 ∧ BijOn u S.plus y.1 :=
  h.exists_ends

/-- So there are `g` punctures at each end, and every component of the source has some at each. -/
theorem curve_punctures (h : H.IsCurve J S u v) :
    S.minus.ncard = H.genus ∧ S.plus.ncard = H.genus ∧
      ∀ q, (connectedComponent q ∩ S.minus).Nonempty ∧
        (connectedComponent q ∩ S.plus).Nonempty := by
  have hw := h.isWeakCurve
  have := hw.source.1
  have := hw.source.2
  exact ⟨hw.ncard_punctures.1, hw.ncard_punctures.2.1,
    fun q => ⟨hw.isStripMap.meets q, hw.isStripMap.meets_top q⟩⟩

/-- **The homology class.**  Every curve has a class, given by the multiplicities of its domain:
they are not negative, and they vanish at the basepoint. -/
theorem curve_class (h : H.IsCurve J S u v) :
    ∃ n, H.IsDomain u n ∧ (∀ a, 0 ≤ n a) ∧ ∀ a ∈ H.baseRay, n a = 0 := by
  have hw := h.isWeakCurve
  have := hw.source.1
  have := hw.source.2
  obtain ⟨V, -, hJ⟩ := J.2
  obtain ⟨n, hn, h0, hz⟩ := hw.exists_isDomain hJ
  refine ⟨n, hn, h0, fun a ha => ?_⟩
  have ha' : a ∉ H.alphaSet ∪ H.betaSet := fun h' => by
    obtain ⟨h1, h2⟩ := DomainFiniteness.baseRay_subset H ha
    refine h'.elim h2 fun h' => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj h1
  exact hz a ha' fun ⟨q, hq⟩ => h.avoids q (hq ▸ mem_biUnion ha (mem_connectedComponentIn ha'))

/-- **Finite energy.**  The projection of a curve to the surface has finite energy in each chart of
the source. -/
theorem curve_energy (h : H.IsCurve J S u v)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : FloerAnalysis.IsInvariantI g)
    {e : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S.Surface) :
    FloerAnalysis.energy g (BorderedRiemannSurface.insideTarget e)
      (u ∘ BorderedRiemannSurface.insideParam e) < ⊤ := by
  have hw := h.isWeakCurve
  have := hw.source.1
  have := hw.source.2
  obtain ⟨V, -, hV⟩ := J.2
  obtain ⟨n, hn, -⟩ := hw.exists_isDomain hV
  obtain ⟨B, hB, hBd, hBr⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  obtain ⟨M, hM⟩ := (hB.image fun a => (n a).toNat).bddAbove
  obtain ⟨C, hC⟩ := CurveArea.exists_energy_le H hg hV
  refine (hC S.Surface _ _ _ _ _ u v n M hw hn (fun a ha => ?_) e he).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top M))
  obtain ⟨b, hb, hba⟩ := hBr a ha
  rw [← hn.1 a ha b hba]
  exact Int.toNat_le.1 (hM (mem_image_of_mem _ hb))

/-- The real line acts on the curves by translation of the height. -/
theorem curve_translate (h : H.IsCurve J S u v) (r : ℝ) :
    H.IsCurve J S u fun q => v q + r * Complex.I := by
  have hiff : ∀ q w, v q + r * Complex.I = w ↔ v q = w - r * Complex.I := fun q w =>
    eq_sub_iff_add_eq.symm
  have hre : ∀ w : ℂ, (w - r * Complex.I).re = w.re := fun w => by simp
  exact {
    source := h.source
    holomorphic := ⟨fun q hq => ⟨(h.holomorphic.1 q hq).1,
      (h.holomorphic.1 q hq).2.add contMDiffAt_const⟩, fun e he z hz ht => by
        obtain ⟨h1, h2⟩ := h.holomorphic.2 e he z hz ht
        exact ⟨h1.add_const _, by simpa using h2⟩⟩
    strip := fun q hq => by simpa using h.strip q hq
    boundary := fun q hq => by simpa using h.boundary q hq
    continuous := ⟨h.continuous.1, fun q hq => (h.continuous.2 q hq).add continuousAt_const⟩
    eq_puncture_iff := h.eq_puncture_iff
    branchedCover := by
      refine ⟨fun q c => ?_, ?_⟩
      · obtain ⟨p, hp, hpc⟩ := h.branchedCover.1 q (c - r * Complex.I)
        exact ⟨p, hp, fun e => hpc ((hiff p c).1 e)⟩
      · obtain ⟨B, hB, hBw⟩ := h.branchedCover.2
        refine ⟨(fun w => w + r * Complex.I) '' B, hB.image _, fun w hw hwB => ?_⟩
        simp only [hiff]
        exact hBw _ (by rwa [hre]) fun h' => hwB ⟨_, h', by simp⟩
    tendsto := ⟨fun q hq => by simpa using tendsto_atBot_add_const_right _ r (h.tendsto.1 q hq),
      fun q hq => by simpa using tendsto_atTop_add_const_right _ r (h.tendsto.2 q hq)⟩
    hasChord := h.hasChord
    avoids := h.avoids
    monotone := fun t => by
      have e1 : (t : ℂ) * Complex.I - r * Complex.I = (t - r : ℝ) * Complex.I := by
        push_cast; ring
      have e2 : (1 : ℂ) + t * Complex.I - r * Complex.I = 1 + (t - r : ℝ) * Complex.I := by
        push_cast; ring
      simpa only [hiff, e1, e2] using h.monotone (t - r) }

variable (H) in
/-- The maps of the source: a decorated source is a compact surface less its punctures with a
complex structure, and `(u, v)` maps it to `Σ × [0, 1] × ℝ`, smoothly up to the boundary and with
the ten conditions of the source. -/
structure IsSourceCurve (J : H.admissibleStructures) (S : DecoratedSource k)
    [ChartedSpace (EuclideanHalfSpace 2) S.Surface] (u : S.Surface → H.Surface)
    (v : S.Surface → ℂ) : Prop where
  /-- The complex structure. -/
  source : BorderedRiemannSurface S.Surface ∧
    S.minus ∪ S.plus ∪ S.east ⊆ (𝓡∂ 2).boundary S.Surface
  /-- The target, with the boundary on `α × {1} × ℝ` and `β × {0} × ℝ`. -/
  target : (∀ q ∉ S.minus ∪ S.plus ∪ S.east, u q ≠ H.puncture ∧ (v q).re ∈ Icc (0 : ℝ) 1) ∧
    ∀ q ∈ (𝓡∂ 2).boundary S.Surface \ (S.minus ∪ S.plus ∪ S.east),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- The map is smooth, also at the boundary. -/
  smooth : ∀ q ∉ S.minus ∪ S.plus ∪ S.east,
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u q ∧ ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v q
  /-- (1), (4) It is holomorphic, its energy is finite, and so its projection to the punctured
  surface extends to the punctures at `∓∞`. -/
  holomorphic : (∀ e ∈ atlas (EuclideanHalfSpace 2) S.Surface,
    let s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
    let U := u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    let W := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    (∀ z ∈ s, DifferentiableAt ℂ W z ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
      J.1 (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))) ∧
    ∀ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p,
      FloerAnalysis.IsInvariantI g → FloerAnalysis.energy g s U < ⊤) ∧
    ∀ q ∈ S.minus ∪ S.plus, ContinuousAt u q ∧ u q ≠ H.puncture
  /-- (2), (3) It is proper, and extends over the punctures `e` to a proper map. -/
  proper : (∀ K ⊆ {H.puncture}ᶜ ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1}, IsCompact K →
      IsCompact {q | q ∉ S.minus ∪ S.plus ∪ S.east ∧ (u q, v q) ∈ K}) ∧
    (∀ K ⊆ univ ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1}, IsCompact K →
      IsCompact {q | q ∉ S.minus ∪ S.plus ∧ (u q, v q) ∈ K}) ∧
    ∀ q ∈ S.east, ContinuousAt u q ∧ ContinuousAt v q ∧ u q = H.puncture
  /-- (5) The projection to the strip is a `g`-fold branched cover, constant on no component. -/
  cover : (∀ q c, ∃ r ∈ connectedComponent q \ (S.minus ∪ S.plus), v r ≠ c) ∧
    ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      {q | q ∉ S.minus ∪ S.plus ∧ v q = w}.ncard = H.genus
  /-- (6), (7) The height tends to `∓∞` at the punctures `-` and `+`. -/
  ends : (∀ q ∈ S.minus, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot) ∧
    ∀ q ∈ S.plus, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- (8) At the punctures `e` the projection to the surface tends to the chords. -/
  chords : ∀ q : S.east, H.HasChord u q (S.chord q)
  /-- (9) It does not cover the region of the basepoint. -/
  avoids : ∀ q, u q ∉ H.baseRegion
  /-- (10) It is weakly boundary monotone. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ S.minus ∪ S.plus ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
    ∀ i, ∃! q, q ∉ S.minus ∪ S.plus ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)

/-- The map of the source of a curve is proper off the ends. -/
theorem curve_proper (h : H.IsCurve J S u v) {K : Set (H.Surface × ℂ)} (hK : IsCompact K) :
    IsCompact {q | q ∉ S.minus ∪ S.plus ∧ (u q, v q) ∈ K} := by
  have hw := h.isWeakCurve
  have := hw.source.1
  have := hw.source.2
  refine (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)).isCompact
  by_cases hP : q ∈ S.minus ∪ S.plus
  · obtain ⟨M, hM⟩ := (hK.image (Complex.continuous_im.comp continuous_snd).abs).bddAbove
    have hev : ∀ᶠ r in 𝓝[≠] q, M < |(v r).im| := hP.elim
      (fun h' => (tendsto_abs_atBot_atTop.comp (h.tendsto.1 q h')).eventually_gt_atTop M)
      fun h' => (tendsto_abs_atTop_atTop.comp (h.tendsto.2 q h')).eventually_gt_atTop M
    filter_upwards [eventually_nhdsWithin_iff.1 hev] with r hr hrA
    exact (hr fun e : r = q => hrA.1 (e ▸ hP)).not_ge (hM ⟨_, hrA.2, rfl⟩)
  · have hc : ContinuousAt (fun r => (u r, v r)) q := h.continuous.1.continuousAt.prodMk
      (hw.continuous.2.continuousAt ((hw.punctures.1.subset subset_union_left
        ).isClosed.isOpen_compl.mem_nhds hP))
    filter_upwards [hc.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds fun h' => hq ⟨hP, h'⟩)]
      with r hr hrA
    exact hr hrA.2

/-- **The curves are those of the source**, with its ten conditions, among them properness and
finite energy. -/
theorem isCurve_iff : H.IsCurve J S u v ↔ IsSourceCurve H J S u v := by
  constructor
  · intro h
    exact {
      source := h.source
      target := ⟨fun q hq => ⟨fun e => hq (Or.inr ((h.eq_puncture_iff q).1 e)),
        h.strip q fun e => hq (Or.inl e)⟩, h.boundary⟩
      smooth := h.holomorphic.1
      holomorphic := ⟨fun e he => ⟨fun z hz => h.holomorphic.2 e he z hz.1 hz.2,
        fun _ hg => curve_energy h hg he⟩, fun q hq => ⟨h.continuous.1.continuousAt,
          fun e => disjoint_left.1 S.label_spec.2.2 hq ((h.eq_puncture_iff q).1 e)⟩⟩
      proper := by
        refine ⟨fun K hK hc => ?_, fun K _ hc => curve_proper h hc, fun q hq =>
          ⟨h.continuous.1.continuousAt, h.continuous.2 q hq, (h.eq_puncture_iff q).2 hq⟩⟩
        convert curve_proper h hc using 1
        ext q
        exact ⟨fun hq => ⟨fun e => hq.1 (Or.inl e), hq.2⟩, fun hq => ⟨fun e => e.elim hq.1
          fun hE => (hK hq.2).1 ((h.eq_puncture_iff q).2 hE), hq.2⟩⟩
      cover := h.branchedCover
      ends := h.tendsto
      chords := h.hasChord
      avoids := h.avoids
      monotone := h.monotone }
  · intro h
    exact {
      source := h.source
      holomorphic := ⟨h.smooth, fun e he z hz ht => (h.holomorphic.1 e he).1 z ⟨hz, ht⟩⟩
      strip := fun q hq => by
        by_cases hE : q ∈ S.east
        · have := StripCover.IsStripMap.neBot_punctured (X := S.Surface) q
          have := h.source.1
          show v q ∈ Complex.re ⁻¹' Icc (0 : ℝ) 1
          refine (isClosed_Icc.preimage Complex.continuous_re).mem_of_tendsto
            ((h.proper.2.2 q hE).2.1.tendsto.mono_left nhdsWithin_le_nhds) (b := 𝓝[≠] q) ?_
          have hfin := S.label_spec.1.subset (sdiff_subset (t := {q}))
          filter_upwards [nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds fun e => e.2 rfl),
            self_mem_nhdsWithin] with r hr hrq
          exact (h.target.1 r fun e => hr ⟨e, hrq⟩).2
        · exact (h.target.1 q fun e => e.elim hq hE).2
      boundary := h.target.2
      continuous := ⟨continuous_iff_continuousAt.2 fun q => by
        by_cases hP : q ∈ S.minus ∪ S.plus
        · exact (h.holomorphic.2 q hP).1
        by_cases hE : q ∈ S.east
        · exact (h.proper.2.2 q hE).1
        · exact (h.smooth q fun e => e.elim hP hE).1.continuousAt,
        fun q hq => (h.proper.2.2 q hq).2.1⟩
      eq_puncture_iff := fun q => ⟨fun e => by_contra fun hE => by
        by_cases hP : q ∈ S.minus ∪ S.plus
        · exact (h.holomorphic.2 q hP).2 e
        · exact (h.target.1 q fun e => e.elim hP hE).1 e, fun hE => (h.proper.2.2 q hE).2.2⟩
      branchedCover := h.cover
      tendsto := h.ends
      hasChord := h.chords
      avoids := h.avoids
      monotone := h.monotone }

end Conditions

/-! ### Examples of sources and curves -/

section Examples

open TrivialStrip

/-- **Example.** The disc with one puncture `-`, one puncture `+` and, at further points of its
boundary, punctures `e` with chords. -/
def disc {k : ℕ} (E : Set CayleyDisc.Surface) (c : E → Fin (4 * k) × Fin (4 * k))
    (hE : E.Finite ∧ ∀ q ∈ E, ‖CayleyDisc.val q‖ = 1 ∧ q ∉ bottom ∪ top)
    (hc : ∀ q, (c q).1 < (c q).2) : DecoratedSource k where
  Surface := CayleyDisc.Surface
  minus := bottom
  plus := top
  east := E
  chord := c
  surface_spec := by
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    rintro q ((rfl | rfl) | hq)
    exacts [(CayleyDisc.mem_boundary_iff _).2 (CayleyDisc.norm_centre _),
      (CayleyDisc.mem_boundary_iff _).2 (CayleyDisc.norm_centre _),
      (CayleyDisc.mem_boundary_iff _).2 (hE.2 q hq).1]
  label_spec := by
    refine ⟨((finite_singleton _).union (finite_singleton _)).union hE.1, ?_,
      disjoint_right.2 fun q hq => (hE.2 q hq).2⟩
    rw [bottom, top, Set.disjoint_singleton]
    intro h
    have := congrArg CayleyDisc.val h
    norm_num [CayleyDisc.val_pole, CayleyDisc.centre] at this
  chord_lt := hc

noncomputable instance {k : ℕ} {E : Set CayleyDisc.Surface} {c : E → Fin (4 * k) × Fin (4 * k)}
    {hE hc} : ChartedSpace (EuclideanHalfSpace 2) (disc E c hE hc).Surface :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) CayleyDisc.Surface)

/-- The disc without punctures `e`. -/
abbrev stripSource (k : ℕ) : DecoratedSource k :=
  disc ∅ (fun q => q.2.elim) ⟨finite_empty, fun _ h => h.elim⟩ fun q => q.2.elim

/-- The two further punctures lie on the circle. -/
theorem vertex_spec : ∀ q ∈ ({TriangleCurve.vertex, RectangleCurve.secondVertex} :
    Set CayleyDisc.Surface), ‖CayleyDisc.val q‖ = 1 ∧ q ∉ bottom ∪ top := by
  have h := RectangleCurve.isCurve_rectangle.punctures
  exact fun q hq => ⟨(CayleyDisc.mem_boundary_iff q).1 (h.2.1 (Or.inr hq)),
    fun e => disjoint_left.1 h.2.2.2 e hq⟩

/-- The disc with one puncture `e`. -/
abbrev triangleSource (c : Fin (4 * 1) × Fin (4 * 1)) (hc : c.1 < c.2) : DecoratedSource 1 :=
  disc {TriangleCurve.vertex} (fun _ => c) ⟨finite_singleton _, fun q hq =>
    vertex_spec q (Or.inl hq)⟩ fun _ => hc

open Classical in
/-- The disc with two punctures `e`. -/
noncomputable abbrev rectangleSource : DecoratedSource 1 :=
  disc {TriangleCurve.vertex, RectangleCurve.secondVertex}
    (fun q => if q.1 = TriangleCurve.vertex then ((1 : Fin 4), (2 : Fin 4)) else ((0 : Fin 4), 1))
    ⟨by simp, vertex_spec⟩ fun q => by split_ifs <;> decide

/-- **Values.** On a circle with four points the chords at the punctures `e` of the sources are the
six Reeb chords `ρ₁`, `ρ₂`, `ρ₃`, `ρ₁₂`, `ρ₂₃` and `ρ₁₂₃`. -/
theorem chord_values : {c | ∃ (S : DecoratedSource 1) (q : S.east), S.chord q = c} =
    {(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)} := by
  have key : ∀ c : Fin (4 * 1) × Fin (4 * 1), c.1 < c.2 ↔ c = (0, 1) ∨ c = (1, 2) ∨ c = (2, 3) ∨
      c = (0, 2) ∨ c = (1, 3) ∨ c = (0, 3) := by
    decide
  refine Set.ext fun c => ⟨?_, fun h => ⟨triangleSource c ((key c).2 h), ⟨_, rfl⟩, rfl⟩⟩
  rintro ⟨S, q, rfl⟩
  exact (key _).1 (S.chord_lt q)

/-- **Example.** The trivial strip over the crossing of the genus one diagram is a curve. -/
theorem trivialStrip_isCurve (J : crossing.admissibleStructures) :
    crossing.IsCurve J (stripSource 0) constMap (strip 1) where
  source := by
    refine ⟨inferInstanceAs (BorderedRiemannSurface CayleyDisc.Surface), ?_⟩
    rintro q ((rfl | rfl) | hq)
    exacts [(CayleyDisc.mem_boundary_iff _).2 (CayleyDisc.norm_centre _),
      (CayleyDisc.mem_boundary_iff _).2 (CayleyDisc.norm_centre _), hq.elim]
  holomorphic := by
    refine ⟨fun q hq => ⟨contMDiffAt_const (c := point),
      contMDiffAt_strip fun h => hq (Or.inl h)⟩, ?_⟩
    rintro _ ⟨b, rfl⟩ U W z hz -
    refine ⟨(holomorphic_strip_one b hz).1, ?_⟩
    rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = 0 from mfderiv_const (c := point)]
    exact (map_zero _).symm
  strip q _ := strip_re_mem 1 q
  boundary q hq := (strip_boundary 1 hq.1).imp
    (fun h => ⟨h, Or.inl (Or.inr (mem_iUnion.2 ⟨_, point_mem.1⟩))⟩)
    fun h => ⟨h, mem_iUnion.2 ⟨_, point_mem.2⟩⟩
  continuous := ⟨continuous_const (y := point), fun q hq => hq.elim⟩
  eq_puncture_iff q := iff_of_false point_ne_puncture (notMem_empty q)
  branchedCover := by
    refine ⟨fun q c => ?_, ∅, finite_empty,
      fun w hw _ => ncard_fibre one_ne_zero (Ioo_subset_Icc_self hw)⟩
    have hc : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w ≠ c → ∃ r ∈ connectedComponent q \ (bottom ∪ top),
        strip 1 r ≠ c := fun w hw hwc => by
      obtain ⟨r, ⟨hr, hrw⟩, -⟩ := existsUnique_strip (c := 1) one_ne_zero hw
      have : PreconnectedSpace (stripSource 0).Surface :=
        inferInstanceAs (PreconnectedSpace CayleyDisc.Surface)
      exact ⟨r, ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hr⟩,
        hrw.trans_ne hwc⟩
    by_cases h : c = 0
    · exact hc 1 (by simp) (h ▸ one_ne_zero)
    · exact hc 0 (by simp) (Ne.symm h)
  tendsto := tendsto_strip one_pos
  hasChord q := q.2.elim
  avoids q h := by
    obtain ⟨a, -, ha⟩ := mem_iUnion₂.1 h
    exact connectedComponentIn_subset _ _ ha
      (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨_, point_mem.1⟩))))
  monotone t := by
    have key : ∀ {w : ℂ}, w.re ∈ Icc (0 : ℝ) 1 → ∀ {C : Set crossing.Surface}, point ∈ C →
        ∃! q, q ∉ bottom ∪ top ∧ strip 1 q = w ∧ constMap q ∈ C := fun hw C hC => by
      obtain ⟨q, ⟨h1, h2⟩, hu⟩ := existsUnique_strip (c := 1) one_ne_zero hw
      exact ⟨q, ⟨h1, h2, hC⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
    exact ⟨fun j => key (by simp) ⟨1, rfl⟩, fun i => key (by simp) ⟨1, rfl⟩⟩

/-- **Non-example.** Stretched in height, the strip has the same boundary behaviour but is not
holomorphic. -/
theorem stretchedStrip_not_isCurve (J : crossing.admissibleStructures) :
    ¬ crossing.IsCurve J (stripSource 0) constMap (strip 2) := by
  intro h
  exact not_holomorphic_strip (show (2 : ℝ) ≠ 1 by norm_num)
    (h.holomorphic.2 _ ⟨true, rfl⟩ Complex.I (by simp) trivial).1

/-- The complex structure of the torus, an admissible structure. -/
noncomputable abbrev torusStructure : diagonalTorus.admissibleStructures :=
  ⟨TriangleCurve.structureFamily, standard_mem_admissibleStructures _⟩

/-- **Example.** The triangle on the diagonal diagram of the solid torus is a curve with one chord
at its third corner. -/
theorem triangle_isCurve : diagonalTorus.IsCurve torusStructure (triangleSource (0, 1) (by decide))
    TriangleCurve.triangleMap (strip 1) :=
  TriangleCurve.isCurve_triangle.isCurve fun q => by
    obtain ⟨_, rfl⟩ := q
    exact TriangleCurve.hasChord_vertex

/-- **Example.** So there are curves with a puncture `e`. -/
theorem exists_curve_with_chord : ∃ (J : diagonalTorus.admissibleStructures)
    (S : DecoratedSource 1) (_ : ChartedSpace (EuclideanHalfSpace 2) S.Surface)
    (u : S.Surface → diagonalTorus.Surface) (v : S.Surface → ℂ),
    S.east.Nonempty ∧ diagonalTorus.IsCurve J S u v :=
  ⟨torusStructure, triangleSource (0, 1) (by decide), inferInstance, _, _, ⟨_, rfl⟩,
    triangle_isCurve⟩

/-- **Non-example.** The triangle does not carry another chord. -/
theorem triangle_other_chord : ¬ diagonalTorus.IsCurve torusStructure
    (triangleSource (2, 3) (by decide)) TriangleCurve.triangleMap (strip 1) := by
  intro h
  have hc := h.hasChord ⟨TriangleCurve.vertex, rfl⟩
  have hs := Strips.isSimpleCurve_of_isCurve TriangleCurve.isCurve_triangle
  exact absurd (hs.eq_of_hasChord hc TriangleCurve.hasChord_vertex) (by decide)

/-- **Example.** On the standard diagram of the solid torus the lower half of the square is a curve
with the chord from the second point to the third and the one from the first to the second. -/
theorem rectangle_isCurve : solidTorus.IsCurve
    ⟨RectangleCurve.structureFamily, standard_mem_admissibleStructures _⟩ rectangleSource
    RectangleCurve.rectangleMap (strip 1) :=
  RectangleCurve.isCurve_rectangle.isCurve fun q => by
    obtain ⟨q, rfl | rfl⟩ := q
    · exact (congrArg (solidTorus.HasChord RectangleCurve.rectangleMap TriangleCurve.vertex)
        (if_pos rfl)).mpr RectangleCurve.hasChord_vertex
    · exact (congrArg (solidTorus.HasChord RectangleCurve.rectangleMap RectangleCurve.secondVertex)
        (if_neg RectangleCurve.vertex_ne_secondVertex.symm)).mpr
          RectangleCurve.hasChord_secondVertex

end Examples

/-- A chord is reached by a map near a boundary point. -/
theorem exists_hasChord {c : Fin (4 * k) × Fin (4 * k)} (hc : c.1 < c.2) :
    ∃ u : EuclideanHalfSpace 2 → H.Surface,
      H.HasChord u (EuclideanHalfSpace.ofComplex 0) c := by
  let w := EuclideanHalfSpace.toComplex
  let θ : EuclideanHalfSpace 2 → ℝ := fun r =>
    H.angle c.1 + (H.angle c.2 - H.angle c.1) * ((w r).arg / π)
  let ρ : EuclideanHalfSpace 2 → ℝ := fun r => min ‖w r‖ (1 / 2)
  let p : EuclideanHalfSpace 2 → ℂ := fun r => (ρ r : ℂ) * Complex.exp ((θ r : ℂ) * Complex.I)
  have hρ : ∀ r, 0 ≤ ρ r := fun r => le_min (norm_nonneg _) (by norm_num)
  have hn : ∀ r, ‖p r‖ = ρ r := fun r => by
    simp [p, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (hρ r)]
  have hpt : ∀ r, p r ∈ H.endChart.target := fun r => by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, hn]
    exact (min_le_right _ _).trans_lt (by norm_num)
  have harg : ∀ r, (w r).arg / π ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨div_nonneg (Complex.arg_nonneg_iff.2 r.2) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩
  have hang : H.angle c.2 < H.angle c.1 := H.angle_spec.1 hc
  refine ⟨fun r => H.endChart.symm (p r), hc, univ, univ_mem, θ, ?_, fun r _ => ?_, ?_⟩
  · intro r hr
    have h0 : w r ≠ 0 := fun h => hr.2 <| by
      show r = EuclideanHalfSpace.ofComplex 0
      rw [← h, EuclideanHalfSpace.ofComplex_toComplex]
    have hA : ContinuousWithinAt Complex.arg {z | 0 ≤ z.im} (w r) := by
      by_cases hs : w r ∈ Complex.slitPlane
      · exact (Complex.continuousAt_arg hs).continuousWithinAt
      · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
        exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero
          (lt_of_le_of_ne hs.1 fun h => h0 (Complex.ext h hs.2)) hs.2
    exact continuousWithinAt_const.add (continuousWithinAt_const.mul
      ((hA.comp CayleyDisc.continuous_toComplex.continuousWithinAt fun q _ => q.2).div_const π))
  · refine ⟨H.endChart.map_target (hpt r), ?_, ?_, ?_⟩
    · rw [H.endChart.right_inv (hpt r), hn]
    · nlinarith [(harg r).1, (harg r).2]
    · nlinarith [(harg r).1, (harg r).2]
  · intro U' hU' a ha
    have hb : ∀ t : ℝ, EuclideanHalfSpace.ofComplex (t : ℂ) ∈
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun t => by
      show (𝓡∂ 2).IsBoundaryPoint _
      rw [ModelWithCorners.isBoundaryPoint_iff,
        frontier_range_modelWithCornersEuclideanHalfSpace]
      show (0 : ℝ) = (EuclideanHalfSpace.ofComplex (t : ℂ)).val 0
      simpa [eq_comm] using (EuclideanHalfSpace.ofComplex_val (z := (t : ℂ)) (by simp)).1
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((EuclideanHalfSpace.continuous_ofComplex.comp Complex.continuous_ofReal).continuousAt
        (x := (0 : ℝ)) (by simpa using hU'))
    have key : ∀ t : ℝ, t ≠ 0 → |t| < ε → EuclideanHalfSpace.ofComplex (t : ℂ) ∈
        (U' ∩ univ ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) \
          {EuclideanHalfSpace.ofComplex 0} ∧ w (EuclideanHalfSpace.ofComplex (t : ℂ)) = t := by
      intro t ht htε
      have e : w (EuclideanHalfSpace.ofComplex (t : ℂ)) = t :=
        EuclideanHalfSpace.toComplex_ofComplex (by simp)
      refine ⟨⟨⟨⟨hball (by simpa [Real.dist_eq] using htε), trivial⟩, hb t⟩, fun h => ht ?_⟩, e⟩
      have h' : w (EuclideanHalfSpace.ofComplex (t : ℂ)) = w (EuclideanHalfSpace.ofComplex 0) :=
        congrArg w h
      rw [e, show w (EuclideanHalfSpace.ofComplex 0) = 0 from
        EuclideanHalfSpace.toComplex_ofComplex (by simp)] at h'
      exact_mod_cast h'
    rcases ha with rfl | rfl
    · obtain ⟨hm, e⟩ := key (ε / 2) (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
      refine ⟨_, hm, ?_⟩
      simp only [θ, e, Complex.arg_ofReal_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)]
      simp
    · obtain ⟨hm, e⟩ := key (-(ε / 2)) (by linarith)
        (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      refine ⟨_, hm, ?_⟩
      simp only [θ, e, Complex.arg_ofReal_of_neg (by linarith : -(ε / 2) < 0)]
      rw [div_self Real.pi_ne_zero]
      ring

/-! ### The points of the moduli spaces -/

section Moduli

variable {H} {J : H.admissibleStructures} {S : DecoratedSource k} {x y : H.GeneralizedGenerator}
  {n : H.Surface → ℤ} {m : ℕ} {P : S.east → Fin m}

/-- Two maps are one point exactly when they differ by a reparametrisation and a translation. -/
theorem mk_eq_mk_iff {a b : H.SourceMap} :
    (Quot.mk _ a : H.MapClass) = Quot.mk _ b ↔ a.IsTranslate b := by
  have he : Equivalence (AnalyticBorderedDiagram.SourceMap.IsTranslate (H := H)) := by
    refine ⟨fun a => ⟨.refl _, 0, by simp, fun q r h => ?_, fun _ => rfl, by simp⟩, ?_, ?_⟩
    · rw [show q = r from Subtype.ext h]
    · rintro a b ⟨Φ, t, ⟨hm, hp, he⟩, hc, hu, hv⟩
      refine ⟨Φ.symm, -t, ⟨?_, ?_, ?_⟩, fun q r h => (hc r q ?_).symm, fun q => ?_, fun q hq => ?_⟩
      · rw [← hm, ← image_comp]; simp
      · rw [← hp, ← image_comp]; simp
      · rw [← he, ← image_comp]; simp
      · rw [← h]; simp
      · rw [← hu]; simp
      · have hq' : Φ.symm q ∉ a.1.minus ∪ a.1.plus := fun h => hq (by
          rw [← hm, ← hp, ← image_union]; exact ⟨_, h, by simp⟩)
        have := hv _ hq'
        rw [Φ.apply_symm_apply] at this
        rw [this]; push_cast; ring
    · rintro a b c ⟨Φ, t, ⟨hm, hp, he⟩, hc, hu, hv⟩ ⟨Ψ, s, ⟨hm', hp', he'⟩, hc', hu', hv'⟩
      refine ⟨Φ.trans Ψ, t + s, ⟨?_, ?_, ?_⟩, fun q r h => ?_, fun q => ?_, fun q hq => ?_⟩
      · rw [← hm', ← hm, ← image_comp]; rfl
      · rw [← hp', ← hp, ← image_comp]; rfl
      · rw [← he', ← he, ← image_comp]; rfl
      · have hq : Φ q ∈ b.1.east := he ▸ mem_image_of_mem Φ q.2
        rw [hc' ⟨_, hq⟩ r h, hc q ⟨_, hq⟩ rfl]
      · exact (hu' _).trans (hu q)
      · have hq' : Φ q ∉ b.1.minus ∪ b.1.plus := by
          rw [← hm, ← hp, ← image_union]
          exact fun ⟨p, h, e⟩ => hq (Φ.injective e ▸ h)
        refine (hv' _ hq').trans ?_
        rw [hv q hq]; push_cast; ring
  exact Quot.eq.trans he.eqvGen_iff

/-- Maps that differ by a translation in `ℝ` are one point. -/
theorem mk_translate (a : H.SourceMap) (t : ℝ) :
    (Quot.mk _ ⟨a.1, a.2.1, fun q => a.2.2 q + t * Complex.I⟩ : H.MapClass) = Quot.mk _ a :=
  (Quot.sound ⟨Homeomorph.refl _, t, ⟨image_id _, image_id _, image_id _⟩,
    fun q r h => by rw [show q = r from Subtype.ext h], fun _ => rfl, fun _ _ => rfl⟩).symm

/-- **Every curve is a point of a moduli space**, for the order of the heights of its punctures. -/
theorem exists_mem_sourceModuliSpace [ChartedSpace (EuclideanHalfSpace 2) S.Surface]
    {u : S.Surface → H.Surface} {v : S.Surface → ℂ} (h : H.IsCurve J S u v) :
    ∃ (x y : H.GeneralizedGenerator) (n : H.Surface → ℤ) (m : ℕ) (P : S.east → Fin m),
      Quot.mk _ ⟨S, u, v⟩ ∈ H.sourceModuliSpace J x y n S P := by
  obtain ⟨x, y, hx, hy⟩ := h.exists_ends
  obtain ⟨n, hn, -⟩ := curve_class h
  have : Finite S.east := (S.label_spec.1.subset subset_union_right).to_subtype
  have hT : (range fun q : S.east => (v q).im).Finite := finite_range _
  let e := hT.toFinset.orderIsoOfFin rfl
  let f : S.east → hT.toFinset := fun q => ⟨(v q).im, by simp⟩
  refine ⟨x, y, n, _, fun q => e.symm (f q), ?_, ‹_›, u, v, h, hx, hy, hn, fun q r => ?_, rfl⟩
  · intro i
    obtain ⟨q, hq⟩ := hT.mem_toFinset.1 (e i).2
    exact ⟨q, e.symm_apply_eq.2 (Subtype.ext hq)⟩
  · exact e.symm.lt_iff_lt

/-- The ends and the class are those of the moduli space, so no curve is in two of them. -/
theorem sourceModuliSpace_unique {J' : H.admissibleStructures} {S' : DecoratedSource k}
    {x' y' : H.GeneralizedGenerator} {n' : H.Surface → ℤ} {m' : ℕ} {P' : S'.east → Fin m'}
    {c : H.MapClass} (h : c ∈ H.sourceModuliSpace J x y n S P)
    (h' : c ∈ H.sourceModuliSpace J' x' y' n' S' P') :
    x = x' ∧ y = y' ∧ EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := by
  obtain ⟨-, _, u, v, hc, hx, hy, hn, -, rfl⟩ := h
  obtain ⟨-, _, u', v', hc', hx', hy', hn', -, e⟩ := h'
  obtain ⟨Φ, t, ⟨hm, hp, -⟩, -, hu, -⟩ := mk_eq_mk_iff.1 e
  simp only at hm hp hu
  have hends : ∀ {A : Set S.Surface} {A' : Set S'.Surface} {a a' : Set H.Surface}, Φ '' A = A' →
      BijOn u A a → BijOn u' A' a' → a = a' := by
    rintro A _ a a' rfl h1 h2
    rw [← h1.image_eq, ← h2.image_eq, image_image]
    exact (image_congr fun q _ => hu q).symm
  have hn₁ := (AnalyticBorderedDiagram.isDomain_iff_of_homeomorph Φ hu n').2 hn'
  refine ⟨Subtype.ext (hends hm hx hx'), Subtype.ext (hends hp hy hy'), fun a ha => ?_⟩
  obtain ⟨B, hB, hnB⟩ := hn.2
  obtain ⟨B', hB', hnB'⟩ := hn₁.2
  obtain ⟨b, hb, hbB⟩ := DomainCorners.exists_mem_component ha (hB.union hB')
  have hb' := connectedComponentIn_subset _ _ hb
  rw [← hn.1 a ha b hb, ← hn₁.1 a ha b hb, hnB b fun e => e.elim hb' fun e => hbB (Or.inl e),
    hnB' b fun e => e.elim hb' fun e => hbB (Or.inr e)]

/-- **The parts of the partition are the heights of the punctures**, so their number is known to the
curve. -/
theorem sourceModuliSpace_parts {J' : H.admissibleStructures} {S' : DecoratedSource k}
    {x' y' : H.GeneralizedGenerator} {n' : H.Surface → ℤ} {m' : ℕ} {P' : S'.east → Fin m'}
    {c : H.MapClass} (h : c ∈ H.sourceModuliSpace J x y n S P)
    (h' : c ∈ H.sourceModuliSpace J' x' y' n' S' P') : m = m' := by
  obtain ⟨hP, _, u, v, -, -, -, -, hv, rfl⟩ := h
  obtain ⟨hP', _, u', v', -, -, -, -, hv', e⟩ := h'
  obtain ⟨Φ, t, ⟨-, -, he⟩, -, -, ht⟩ := mk_eq_mk_iff.1 e
  have hE : ∀ q : S.east, Φ q ∈ S'.east := fun q => he.le (mem_image_of_mem _ q.2)
  have hlt : ∀ q r : S.east, P q < P r ↔ P' ⟨_, hE q⟩ < P' ⟨_, hE r⟩ := fun q r => by
    have h1 : ∀ q : S.east, v' (Φ q) = v q + t * Complex.I := fun q =>
      ht q fun hq => (disjoint_left.1 S.label_spec.2.2 hq q.2).elim
    rw [hv, hv', h1, h1]
    simp
  have heq : ∀ q r : S.east, P q = P r ↔ P' ⟨_, hE q⟩ = P' ⟨_, hE r⟩ := fun q r => by
    rw [← not_iff_not, ← ne_eq, ← ne_eq, lt_or_lt_iff_ne.symm, lt_or_lt_iff_ne.symm, hlt, hlt]
  have hbij : Function.Bijective fun i => P' ⟨_, hE (Function.surjInv hP i)⟩ := by
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · rw [← Function.surjInv_eq hP i, ← Function.surjInv_eq hP j]
      exact (heq _ _).2 h
    · obtain ⟨⟨r, hr⟩, rfl⟩ := hP' i
      obtain ⟨q, hq, rfl⟩ := he.ge hr
      exact ⟨P ⟨q, hq⟩, (heq _ ⟨q, hq⟩).1 (Function.surjInv_eq hP _)⟩
  simpa using Fintype.card_of_bijective hbij

end Moduli

/-- **The topological type of the source.**  Sources of the same topological type, with the same
labels, chords and ordered partition, have the same moduli space. -/
theorem sourceModuliSpace_homeomorph {J : H.admissibleStructures} {S S' : DecoratedSource k}
    {x y : H.GeneralizedGenerator} {n : H.Surface → ℤ} (Φ : S'.Surface ≃ₜ S.Surface)
    (hm : Φ ⁻¹' S.minus = S'.minus) (hp : Φ ⁻¹' S.plus = S'.plus) (he : Φ ⁻¹' S.east = S'.east)
    (hc : ∀ (q : S'.east) (r : S.east), Φ q = r → S'.chord q = S.chord r) {m : ℕ}
    {P : S.east → Fin m} {P' : S'.east → Fin m}
    (hP : ∀ (q : S'.east) (r : S.east), Φ q = r → P' q = P r) :
    H.sourceModuliSpace J x y n S P = H.sourceModuliSpace J x y n S' P' :=
  AnalyticBorderedDiagram.sourceModuliSpace_eq_of_homeomorph Φ hm hp he hc hP

section PolygonPoints

open TrivialStrip

/-- **Example.** The triangle is a point of the moduli space of its class, from one crossing to
another, for the only partition of its one puncture. -/
theorem triangle_mem_sourceModuliSpace :
    Quot.mk _ ⟨triangleSource (0, 1) (by decide), TriangleCurve.triangleMap, strip 1⟩ ∈
      diagonalTorus.sourceModuliSpace torusStructure TriangleCurve.start.generalized
        TriangleCurve.finish.generalized TriangleCurve.multiplicity
        (triangleSource (0, 1) (by decide)) fun _ => (0 : Fin 1) := by
  have h := TriangleCurve.isCurve_triangle
  refine ⟨fun i => ⟨⟨TriangleCurve.vertex, rfl⟩, (Subsingleton.elim i 0).symm⟩, _, _, _,
    triangle_isCurve, h.asymptotic.1.2 ▸ h.asymptotic.1.1.bijOn_image,
    h.asymptotic.2.2 ▸ h.asymptotic.2.1.bijOn_image, TriangleCurve.isDomain_triangle,
    fun q r => ?_, rfl⟩
  obtain ⟨_, rfl⟩ := q
  obtain ⟨_, rfl⟩ := r
  simp

open Classical in
/-- **Example.** The rectangle is a point of the moduli space of its class for the partition in
which the puncture with the chord from the second to the third point comes first. -/
theorem rectangle_mem_sourceModuliSpace :
    Quot.mk _ ⟨rectangleSource, RectangleCurve.rectangleMap, strip 1⟩ ∈
      solidTorus.sourceModuliSpace
        ⟨RectangleCurve.structureFamily, standard_mem_admissibleStructures _⟩
        SolidTorusCrossing.gen.generalized SolidTorusCrossing.gen.generalized
        RectangleCurve.multiplicity rectangleSource
        fun q => if q.1 = TriangleCurve.vertex then (0 : Fin 2) else 1 := by
  have h := RectangleCurve.isCurve_rectangle
  have hne := RectangleCurve.vertex_ne_secondVertex.symm
  have h0 : (strip 1 TriangleCurve.vertex).im = 0 := by rw [TriangleCurve.strip_vertex]; simp
  have h1 := RectangleCurve.strip_secondVertex.2
  let P : rectangleSource.east → Fin 2 := fun q => if q.1 = TriangleCurve.vertex then 0 else 1
  have e0 : ∀ h, P ⟨TriangleCurve.vertex, h⟩ = 0 := fun _ => if_pos rfl
  have e1 : ∀ h, P ⟨RectangleCurve.secondVertex, h⟩ = 1 := fun _ => if_neg hne
  have key : ∀ {q r : rectangleSource.east} {a b : Fin 2}, P q = a → P r = b →
      ((a < b) ↔ (strip 1 q.1).im < (strip 1 r.1).im) →
        (P q < P r ↔ (strip 1 q.1).im < (strip 1 r.1).im) := by
    rintro q r _ _ rfl rfl h
    exact h
  refine ⟨fun i => ?_, _, _, _, rectangle_isCurve, h.asymptotic.1.2 ▸ h.asymptotic.1.1.bijOn_image,
    h.asymptotic.2.2 ▸ h.asymptotic.2.1.bijOn_image, RectangleCurve.isDomain_rectangle,
    fun q r => ?_, rfl⟩
  · fin_cases i
    · exact ⟨⟨_, Or.inl rfl⟩, e0 _⟩
    · exact ⟨⟨_, Or.inr rfl⟩, e1 _⟩
  · obtain ⟨q, rfl | rfl⟩ := q <;> obtain ⟨r, rfl | rfl⟩ := r
    · exact key (e0 _) (e0 _) (by simp)
    · exact key (e0 _) (e1 _) (by simp [h0, h1])
    · exact key (e1 _) (e0 _) (by simp [h0, h1.le])
    · exact key (e1 _) (e1 _) (by simp)

open Classical in
/-- **Non-example.** It is no point of the moduli space for the opposite order. -/
theorem rectangle_notMem_sourceModuliSpace :
    Quot.mk _ ⟨rectangleSource, RectangleCurve.rectangleMap, strip 1⟩ ∉
      solidTorus.sourceModuliSpace
        ⟨RectangleCurve.structureFamily, standard_mem_admissibleStructures _⟩
        SolidTorusCrossing.gen.generalized SolidTorusCrossing.gen.generalized
        RectangleCurve.multiplicity rectangleSource
        fun q => if q.1 = TriangleCurve.vertex then (1 : Fin 2) else 0 := by
  rintro ⟨-, _, u, v, -, -, -, -, hPv, e⟩
  have hne := RectangleCurve.vertex_ne_secondVertex.symm
  obtain ⟨Φ, t, ⟨-, -, hE⟩, hc, -, hv⟩ := mk_eq_mk_iff.1 e
  have hchord : ∀ q : rectangleSource.east, rectangleSource.chord q = ((1 : Fin 4), (2 : Fin 4)) ↔
      q.1 = TriangleCurve.vertex := by
    rintro ⟨q, rfl | rfl⟩
    · exact iff_of_true (if_pos rfl) rfl
    · exact iff_of_false ((if_neg hne).trans_ne (by decide)) hne
  have hfix : ∀ q : rectangleSource.east, Φ q = q := fun q => by
    have hq : Φ q ∈ rectangleSource.east := hE.subset (mem_image_of_mem Φ q.2)
    have h1 : Φ q = TriangleCurve.vertex ↔ q.1 = TriangleCurve.vertex :=
      (hchord ⟨Φ q, hq⟩).symm.trans ((iff_of_eq (congrArg (· = ((1 : Fin 4), (2 : Fin 4)))
        (hc q ⟨_, hq⟩ rfl))).trans (hchord q))
    obtain ⟨q, rfl | rfl⟩ := q
    · exact h1.2 rfl
    · exact hq.resolve_left fun e => hne (h1.1 e)
  have hv' : ∀ q : rectangleSource.east, (v q).im = (strip 1 q.1).im + t := fun q => by
    have := hv q fun h => disjoint_left.1 rectangleSource.label_spec.2.2 h q.2
    rw [hfix q] at this
    simpa using congrArg Complex.im this
  have h1 := RectangleCurve.strip_secondVertex.2
  have h0 : (strip 1 TriangleCurve.vertex).im = 0 := by rw [TriangleCurve.strip_vertex]; simp
  have := (hPv ⟨_, Or.inl rfl⟩ ⟨_, Or.inr rfl⟩).2 (by rw [hv', hv']; simpa [h0] using h1)
  exact absurd ((iff_of_eq (congrArg₂ (· < ·) (if_pos rfl) (if_neg hne))).1 this)
    (show ¬ (1 : Fin 2) < 0 by decide)

/-- **Non-example.** Nor is it one for the partition with a single part: its two punctures lie at
different heights. -/
theorem rectangle_notMem_onePart :
    Quot.mk _ ⟨rectangleSource, RectangleCurve.rectangleMap, strip 1⟩ ∉
      solidTorus.sourceModuliSpace
        ⟨RectangleCurve.structureFamily, standard_mem_admissibleStructures _⟩
        SolidTorusCrossing.gen.generalized SolidTorusCrossing.gen.generalized
        RectangleCurve.multiplicity rectangleSource fun _ => (0 : Fin 1) := by
  rintro ⟨-, _, u, v, -, -, -, -, hPv, e⟩
  obtain ⟨Φ, t, ⟨-, -, hE⟩, -, -, hv⟩ := mk_eq_mk_iff.1 e
  have key : ∀ q ∈ rectangleSource.east, ∃ r : rectangleSource.east,
      (v r).im = (strip 1 q).im + t := fun q hq => by
    refine ⟨⟨Φ q, hE.subset (mem_image_of_mem Φ hq)⟩, ?_⟩
    have := hv q fun h => disjoint_left.1 rectangleSource.label_spec.2.2 h hq
    simpa using congrArg Complex.im this
  obtain ⟨q, hq⟩ := key TriangleCurve.vertex (Or.inl rfl)
  obtain ⟨r, hr⟩ := key RectangleCurve.secondVertex (Or.inr rfl)
  refine lt_irrefl _ ((hPv q r).2 ?_)
  rw [hq, hr, TriangleCurve.strip_vertex]
  simpa using RectangleCurve.strip_secondVertex.2

open Classical in
/-- **Example.** The rectangle is an embedded curve that carries the chord from the second to the
third point and then, higher, the one from the first to the second. -/
theorem rectangle_mem_moduliSpace :
    Quot.mk _ ⟨rectangleSource, RectangleCurve.rectangleMap, strip 1⟩ ∈
      solidTorus.moduliSpace RectangleCurve.structureFamily SolidTorusCrossing.gen
        SolidTorusCrossing.gen RectangleCurve.multiplicity RectangleCurve.chordSets := by
  have h := RectangleCurve.isCurve_rectangle
  have hJ := standard_mem_admissibleStructures solidTorus
  have hne := RectangleCurve.vertex_ne_secondVertex.symm
  let P : rectangleSource.east → Fin 2 := fun q => if q.1 = TriangleCurve.vertex then 0 else 1
  have key : ∀ (i : Fin 2) (q : rectangleSource.east) (c : Fin 4 × Fin 4),
      (∀ r, P r = i ↔ r = q) → rectangleSource.chord q = c →
        BijOn rectangleSource.chord (P ⁻¹' {i}) ({c} : Finset (Fin 4 × Fin 4)) := by
    rintro i q _ hq rfl
    rw [Finset.coe_singleton, show P ⁻¹' {i} = {q} from Set.ext hq]
    exact bijOn_singleton.2 rfl
  refine ⟨hJ, h.isStronglyBoundaryMonotone univ_mem fun _ _ _ _ _ => rfl, rectangleSource, P,
    fun i => ?_, ((AnalyticBorderedDiagram.isEmbeddedCurve_iff hJ
      RectangleCurve.isDomain_rectangle).1 h).2.2, rectangle_mem_sourceModuliSpace⟩
  obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by fin_cases i <;> simp
  · refine key 0 ⟨_, Or.inl rfl⟩ _ ?_ (if_pos rfl)
    rintro ⟨q, rfl | rfl⟩
    · exact iff_of_true (if_pos rfl) rfl
    · exact iff_of_false ((if_neg hne).trans_ne (by decide)) fun e => hne (congrArg Subtype.val e)
  · refine key 1 ⟨_, Or.inr rfl⟩ _ ?_ (if_neg hne)
    rintro ⟨q, rfl | rfl⟩
    · exact iff_of_false ((if_pos rfl).trans_ne (by decide)) fun e =>
        hne (congrArg Subtype.val e).symm
    · exact iff_of_true (if_neg hne) rfl

/-- **Example.** There are embedded curves with two chords at the same height. -/
theorem exists_two_chords_at_one_height : ∃ J x y n, ∃ a b c d : Fin (4 * 2),
    a < b ∧ b < c ∧ c < d ∧
      (GenusTwo.diagram.moduliSpace J x y n [{(a, c), (b, d)}]).Nonempty :=
  GenusTwo.nonempty_moduliSpace_linked

end PolygonPoints

/-! ### Embedded curves -/

section Embedded

variable {H} {J : H.admissibleStructures} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **Embedded curves and the Euler characteristic.**  Let a curve from `x` to `y` in the class with
multiplicities `n` carry the sets of chords `ρs` at increasing heights, and let `x` and `ρs` be
strongly boundary monotone.  It is embedded exactly when the Euler characteristic of its source is
the embedded one. -/
theorem characteristic_eq_iff {S : DecoratedSource k}
    [ChartedSpace (EuclideanHalfSpace 2) S.Surface] {u : S.Surface → H.Surface}
    {v : S.Surface → ℂ} (h : H.IsCurve J S u v) (hn : H.IsDomain u n) (hx : BijOn u S.minus x.1)
    (hy : BijOn u S.plus y.1) (hρ : IsStronglyBoundaryMonotone Z (H.occupied x) ρs)
    {P : S.east → Fin ρs.length} (hP : Function.Surjective P)
    (hc : ∀ i, BijOn S.chord (P ⁻¹' {i}) ρs[(i : ℕ)])
    (hPv : ∀ q r, P q < P r ↔ (v q).im < (v r).im) :
    (AlgebraicTopology.eulerCharacteristic S.Surface : ℚ) = H.embeddedCharacteristic x y n ρs ↔
      InjOn (fun q => (u q, v q)) (S.minus ∪ S.plus ∪ S.east)ᶜ ∧
        ∀ e ∈ atlas (EuclideanHalfSpace 2) S.Surface, ∀ z : ℂ, 0 < z.im →
          EuclideanHalfSpace.ofComplex z ∈ e.target →
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z (1 : ℂ) : ℂ)
                ≠ 0 ∨ deriv (v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z ≠ 0 := by
  have hd := h.isCurveData hx hy hρ hP hc hPv
  have hne : ∀ ρ ∈ ρs, ρ.Nonempty := fun ρ hm => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
    obtain ⟨q, hq⟩ := hP ⟨i, hi⟩
    exact ⟨_, (hc ⟨i, hi⟩).mapsTo hq⟩
  have key := AnalyticBorderedDiagram.isEmbeddedCurve_iff (x := x) (y := y) (ρs := ρs)
    (Pm := S.minus) (Pp := S.plus) (E := S.east) (v := v) J.2 hn
  refine ⟨fun hχ => ?_, fun hemb => (key.1 { hd with
    holomorphic := fun e he => ⟨(hd.holomorphic e he).1, (hd.holomorphic e he).2.1, fun z hz =>
      ⟨(hd.holomorphic e he).2.2 z hz, hemb.2 e he z hz.1 hz.2⟩⟩
    embedded := hemb.1
    nonempty_chords := hne }).2.2⟩
  have he := key.2 ⟨hd, hne, hχ⟩
  exact ⟨he.embedded, fun e he' z hz ht => ((he.holomorphic e he').2.2 z ⟨hz, ht⟩).2⟩

/-- **Strong boundary monotonicity.**  The points of the embedded moduli space are curves, for an
admissible structure, that are embedded and meet each arc at most once at each height. -/
theorem moduliSpace_points {J : H.StructureFamily} {c : H.MapClass}
    (hc : c ∈ H.moduliSpace J x y n ρs) : ∃ (hJ : J ∈ H.admissibleStructures)
      (S : DecoratedSource k) (_ : ChartedSpace (EuclideanHalfSpace 2) S.Surface)
      (u : S.Surface → H.Surface) (v : S.Surface → ℂ), c = Quot.mk _ ⟨S, u, v⟩ ∧
        H.IsCurve ⟨J, hJ⟩ S u v ∧ InjOn (fun q => (u q, v q)) (S.minus ∪ S.plus ∪ S.east)ᶜ ∧
        ∀ (t : ℝ) (i), {q | q ∉ S.minus ∪ S.plus ∪ S.east ∧ v q = 1 + t * Complex.I ∧
          u q ∈ range (H.arc i)}.Subsingleton := by
  obtain ⟨hJ, S, _, u, v, h, hn, he, rfl⟩ := AnalyticBorderedDiagram.exists_isEmbeddedCurve hc
  exact ⟨hJ, S, _, u, v, rfl, h, he.embedded, fun t => (he.monotone t).2.2⟩

/-- The chords lead from the arcs occupied by `x` to those occupied by `y`. -/
theorem moduliSpace_occupied {J : H.StructureFamily} (h : (H.moduliSpace J x y n ρs).Nonempty) :
    AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) ρs = H.occupied y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨hJ, S, _, u, v, -, -, he, -⟩ := AnalyticBorderedDiagram.exists_isEmbeddedCurve hc
  obtain ⟨V, hV, hJV⟩ := hJ
  have := he.source.1
  have := he.source.2
  exact CurveOccupancy.occupiedAfter_eq he hV fun s hs => (hJV.2 s hs).2

/-- **Compatible pairs.**  There are embedded curves only if the class and the chords are
compatible: the multiplicity of the class in a sector at the puncture is the number of chords that
pass it. -/
theorem moduliSpace_compatible {J : H.StructureFamily} (h : (H.moduliSpace J x y n ρs).Nonempty)
    (j : Fin (4 * k + 1)) : n (H.sectorPoint j) = ∑ l : Fin ρs.length, ∑ c ∈ ρs[(l : ℕ)],
      if (c.1 : ℕ) < j ∧ (j : ℕ) ≤ c.2 then 1 else 0 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨hJ, S, _, u, v, -, hn, he, -⟩ := AnalyticBorderedDiagram.exists_isEmbeddedCurve hc
  obtain ⟨V, hV, hJV⟩ := hJ
  have := he.source.1
  have := he.source.2
  exact Strips.Adjunction.domain_sectorPoint (Strips.isSimpleCurve_of_isCurve he) hV
    (fun s hs => (hJV.2 s hs).2) hn j

/-- On a provincially admissible diagram only finitely many classes have embedded curves with given
ends and chords. -/
theorem finite_classes (hadm : H.IsProvinciallyAdmissible) :
    ∃ s : Set (H.Surface → ℤ), s.Finite ∧ ∀ n, (H.moduliSpace J.1 x y n ρs).Nonempty →
      ∃ n' ∈ s, EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := by
  obtain ⟨V, hV, hJ⟩ := J.2
  obtain ⟨s, -, hs, hcov⟩ := DomainCorners.finite_domains hadm hV x y ρs
  refine ⟨s, hs, fun n ⟨c, hc⟩ => ?_⟩
  obtain ⟨_, S, _, u, v, -, hn, he, -⟩ := AnalyticBorderedDiagram.exists_isEmbeddedCurve hc
  exact hcov n ⟨_, hJ, S.Surface, _, _, _, _, _, u, v, he, hn⟩

/-- **The expected dimension.**  The index is the expected dimension `g - χ(S) + 2 e(B) + |P|` of
the curves whose source has the embedded Euler characteristic. -/
theorem embeddedIndex_eq : H.embeddedIndex x y n ρs =
    H.genus - H.embeddedCharacteristic x y n ρs + 2 * H.eulerMeasure n + ρs.length := by
  rw [AnalyticBorderedDiagram.embeddedCharacteristic, AnalyticBorderedDiagram.embeddedIndex]
  ring

end Embedded

section ExamplePoints

open TrivialStrip

variable {H}

/-- The constant map over a generalized generator takes each of its points once at either end, and
its class is zero. -/
theorem const_spec (x : H.GeneralizedGenerator) :
    BijOn (fun p => x.point p.1) (DecoratedSource.discs k H.genus).minus x.1 ∧
      BijOn (fun p => x.point p.1) (DecoratedSource.discs k H.genus).plus x.1 ∧
        H.IsDomain (fun p : (DecoratedSource.discs k H.genus).Surface => x.point p.1)
          fun _ => 0 := by
  have hb : ∀ b : Bool, BijOn (fun p : (DecoratedSource.discs k H.genus).Surface => x.point p.1)
      {p | p.2 ∈ ({CayleyDisc.pole b} : Set CayleyDisc.Surface)} x.1 := fun b =>
    ⟨fun p _ => (x.point_mem p.1).1, fun p hp q hq e => Sigma.ext (x.point_injective e)
      (heq_of_eq ((show p.2 = _ from hp).trans (show q.2 = _ from hq).symm)), fun a ha => by
        obtain ⟨j, rfl⟩ := x.exists_point_eq ha
        exact ⟨⟨j, CayleyDisc.pole b⟩, rfl, rfl⟩⟩
  refine ⟨hb true, hb false, fun _ _ _ _ => rfl, x.1, ?_, fun a ha => ?_⟩
  · exact ((finite_crossings H).subset fun a ha => ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩).countable
  · rw [show (fun p : (DecoratedSource.discs k H.genus).Surface => x.point p.1) ⁻¹' {a} = ∅ from
      eq_empty_of_forall_notMem fun p hp => ha (Or.inr ((show x.point p.1 = a from hp) ▸
        (x.point_mem p.1).1)), ncard_empty, Nat.cast_zero]

/-- **Example.** Over each generalized generator there is a constant curve, with `g` discs as its
source, in the zero class. -/
theorem const_mem_sourceModuliSpace (J : H.admissibleStructures) (x : H.GeneralizedGenerator) :
    Quot.mk _ ⟨DecoratedSource.discs k H.genus, fun p => x.point p.1, fun p => strip 1 p.2⟩ ∈
      H.sourceModuliSpace J x x (fun _ => 0) (DecoratedSource.discs k H.genus)
        fun q => (q.2.elim : Fin 0) :=
  ⟨fun i => i.elim0, _, _, _, AnalyticBorderedDiagram.isCurve_const J x, (const_spec x).1,
    (const_spec x).2.1, (const_spec x).2.2, fun q => q.2.elim, rfl⟩

/-- **Example.** Over a generator the constant curve is embedded. -/
theorem const_mem_moduliSpace (J : H.admissibleStructures) (x : H.Generator) :
    Quot.mk _ ⟨DecoratedSource.discs k H.genus, fun p => x.generalized.point p.1,
      fun p => strip 1 p.2⟩ ∈ H.moduliSpace J.1 x x (fun _ => 0) [] := by
  have hρ : IsStronglyBoundaryMonotone Z (H.occupied x) [] :=
    ⟨CurveArcs.card_occupied x, by simp, fun i => i.elim0⟩
  obtain ⟨hx, hy, hn⟩ := const_spec x.generalized
  refine ⟨J.2, hρ, DecoratedSource.discs k H.genus, fun q => q.2.elim, fun i => i.elim0, ?_,
    const_mem_sourceModuliSpace J x.generalized⟩
  refine (characteristic_eq_iff (AnalyticBorderedDiagram.isCurve_const J x.generalized) hn hx hy hρ
    (P := fun q => q.2.elim) (fun i => i.elim0) (fun i => i.elim0) fun q => q.2.elim).2
      ⟨fun p hp q hq e => ?_, ?_⟩
  · refine Sigma.ext (x.generalized.point_injective (congrArg Prod.fst e))
      (heq_of_eq (injOn_strip one_ne_zero (fun h => hp (Or.inl h)) (fun h => hq (Or.inl h))
        (congrArg Prod.snd e)))
  · intro e he z hz _
    obtain ⟨j, b, rfl⟩ := FloerTheory.BorderedNice.DiscFamily.exists_chart he
    exact Or.inr (holomorphic_strip_one b hz).2

end ExamplePoints

/-! ### The index and the count -/

/-- The zero class has Euler measure zero. -/
theorem eulerMeasure_zero : H.eulerMeasure (fun _ => 0) = 0 := by
  simp [AnalyticBorderedDiagram.eulerMeasure, FloerAnalysis.eulerMeasure, FloerAnalysis.regionValue]

/-- The index of the zero class is the number of sets of chords plus their `ι`. -/
theorem embeddedIndex_zero (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H.embeddedIndex x y (fun _ => 0) ρs = ρs.length + (twiceIotaSequence ρs : ℚ) / 2 := by
  simp [AnalyticBorderedDiagram.embeddedIndex, eulerMeasure_zero, FloerAnalysis.pointMeasureAt]

/-- The embedded Euler characteristic of the zero class is `g - ι`, so that of `g` discs without
chords. -/
theorem embeddedCharacteristic_zero (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H.embeddedCharacteristic x y (fun _ => 0) ρs = H.genus - (twiceIotaSequence ρs : ℚ) / 2 := by
  simp [AnalyticBorderedDiagram.embeddedCharacteristic, eulerMeasure_zero,
    FloerAnalysis.pointMeasureAt]

/-- Without embedded curves the count is zero. -/
theorem curveCount_eq_zero (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (h : ∀ n : H.Surface → ℤ, H.embeddedIndex x y n ρs = 1 → H.moduliSpace J x y n ρs = ∅) :
    H.curveCount J x y ρs = 0 := by
  rw [AnalyticBorderedDiagram.curveCount, show {c | ∃ n,
    H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J x y n ρs} = ∅ from
      eq_empty_of_forall_notMem fun c ⟨n, hn, hc⟩ => (h n hn).subset hc]
  simp

/-- No curve carries a chord that does not go up. -/
theorem curveCount_downward (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) {ρ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hρ : ρ ∈ ρs) {c : Fin (4 * k) × Fin (4 * k)} (hc : c ∈ ρ) (hd : c.2 ≤ c.1) :
    H.curveCount J x y ρs = 0 :=
  curveCount_eq_zero H J x y ρs fun _ _ => eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ =>
    (h.2.1 ρ hρ c hc).not_ge hd

/-- No curve carries an empty set of chords. -/
theorem curveCount_empty_set (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (h : ∅ ∈ ρs) :
    H.curveCount J x y ρs = 0 := by
  refine curveCount_eq_zero H J x y ρs fun _ _ => eq_empty_of_forall_notMem ?_
  rintro _ ⟨_, -, S, P, hP, -, hsurj, -⟩
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  obtain ⟨q, hq⟩ := hsurj ⟨i, hi⟩
  have := (hP ⟨i, hi⟩).mapsTo hq
  simp [e] at this

/-- The trivial strip has index zero, so it is no rigid curve. -/
theorem trivialStrip_index :
    crossing.embeddedIndex TrivialStrip.gen TrivialStrip.gen (fun _ => 0) [] = 0 := by
  rw [embeddedIndex_zero]
  simp [twiceIotaSequence]

/-- **Example.** The trivial strip is a point of the embedded moduli space of its crossing. -/
theorem trivialStrip_mem_moduliSpace (J : crossing.admissibleStructures) :
    Quot.mk _ ⟨stripSource 0, TrivialStrip.constMap, TrivialStrip.strip 1⟩ ∈
      crossing.moduliSpace J.1 TrivialStrip.gen TrivialStrip.gen (fun _ => 0) [] := by
  have h : ContractibleSpace (stripSource 0).Surface :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hb : ∀ c : CayleyDisc.Surface,
      BijOn TrivialStrip.constMap {c} TrivialStrip.gen.generalized.1 := fun c =>
    ⟨fun _ _ => rfl, injOn_singleton _ _, fun _ h => ⟨c, rfl, h.symm⟩⟩
  refine ⟨J.2, ⟨CurveArcs.card_occupied _, by simp, fun i => i.elim0⟩, stripSource 0,
    fun q => q.2.elim, fun i => i.elim0, ?_, fun i => i.elim0, inferInstance, _, _,
    trivialStrip_isCurve J, hb _, hb _, ⟨fun _ _ _ _ => rfl, {TrivialStrip.point},
      countable_singleton _, fun a ha => ?_⟩, fun q => q.2.elim, rfl⟩
  · rw [(FloerAnalysis.MorseCount.euler_contractible _).2, embeddedCharacteristic_zero]
    norm_num [twiceIotaSequence, crossing]
  · have hc : TrivialStrip.constMap ⁻¹' {a} = ∅ := eq_empty_of_forall_notMem fun _ h =>
      ha (Or.inr (mem_singleton_iff.1 h).symm)
    exact (congrArg Nat.cast ((congrArg ncard hc).trans (ncard_empty _))).symm

section Sphere

open DiagramModels Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- On the sphere nothing is counted: its one curve, the empty one, has index zero. -/
theorem sphere_count_zero (J : sphereDiagram.StructureFamily)
    (ρs : List (Finset (Fin (4 * 0) × Fin (4 * 0)))) :
    sphereDiagram.curveCount J sphereGenerator sphereGenerator ρs = 0 := by
  cases ρs with
  | cons ρ rest =>
    refine curveCount_empty_set _ J _ _ _ ?_
    rw [Subsingleton.elim ρ ∅]
    exact List.mem_cons_self
  | nil =>
    refine curveCount_eq_zero _ J _ _ _ fun n hi => eq_empty_of_forall_notMem fun c hc => ?_
    obtain ⟨_, S, _, u, v, -, ⟨hreg, B, hB, hn⟩, hu, -⟩ :=
      AnalyticBorderedDiagram.exists_isEmbeddedCurve hc
    have : IsEmpty S.Surface := ⟨fun q => by
      obtain ⟨r, -, hr⟩ := hu.branchedCover.1 q
      rw [show S.minus = ∅ from image_eq_empty.1 hu.asymptotic.1.2] at hr
      exact hr⟩
    have hz : ∀ a ∉ sphereDiagram.alphaSet ∪ sphereDiagram.betaSet, n a = 0 := by
      intro a ha
      obtain ⟨b, hb, hbB⟩ := DomainCorners.exists_mem_component ha hB
      rw [← hreg a ha b hb, hn b fun h => h.elim (connectedComponentIn_subset _ _ hb) hbB,
        eq_empty_of_isEmpty (u ⁻¹' {b}), ncard_empty, Nat.cast_zero]
    have hR0 : ∀ R ∈ FloerAnalysis.regions (fun _ : Fin 1 => sphereDiagram.alphaSet)
        (fun _ : Fin 1 => sphereDiagram.betaSet), FloerAnalysis.regionValue n R = 0 := by
      rintro _ ⟨a, ha, rfl⟩
      have hne : (connectedComponentIn (FloerAnalysis.offCurves
          (fun _ : Fin 1 => sphereDiagram.alphaSet) fun _ : Fin 1 => sphereDiagram.betaSet)
          a).Nonempty := ⟨a, mem_connectedComponentIn ha⟩
      rw [FloerAnalysis.regionValue, dif_pos hne, hz _ ?_]
      simpa [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, not_or] using
        connectedComponentIn_subset _ _ hne.some_mem
    have he : FloerAnalysis.eulerMeasure (fun _ : Fin 1 => sphereDiagram.alphaSet)
        (fun _ : Fin 1 => sphereDiagram.betaSet) n = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun R => by
        classical
        rw [finsum_eq_if]
        split_ifs with hR
        · simp [hR0 R hR]
        · rfl
    simp [AnalyticBorderedDiagram.embeddedIndex, AnalyticBorderedDiagram.eulerMeasure, he,
      sphereGenerator, twiceIotaSequence] at hi

end Sphere

/-- **Value.** The domain of the triangle has Euler measure zero, its three corners being two
crossings and one end of arcs at the puncture, and its class has index one. -/
theorem triangle_index :
    diagonalTorus.eulerMeasure TriangleCurve.multiplicity = 0 ∧
      diagonalTorus.embeddedIndex TriangleCurve.start TriangleCurve.finish
        TriangleCurve.multiplicity [{((0 : Fin 4), (1 : Fin 4))}] = 1 :=
  ⟨TriangleCurve.eulerMeasure_triangle, TriangleCurve.embeddedIndex_triangle⟩

/-- **Value.** Over all classes of index one there is, up to translation, no other curve with
these ends and this chord: the count is one. -/
theorem triangle_curveCount :
    diagonalTorus.curveCount TriangleCurve.structureFamily TriangleCurve.start TriangleCurve.finish
      [{((0 : Fin 4), (1 : Fin 4))}] = 1 :=
  TriangleCurve.curveCount_triangle

/-- **Value.** The sectors at the puncture are met in clockwise order, the last one between the
last arc and a full turn. -/
theorem sectorPoint_values :
    diagonalTorus.sectorPoint (1 : Fin 5) = diagonalTorus.endChart.symm
        ((1 / 2 : ℂ) * Complex.exp ((-(π / 2) : ℝ) * Complex.I)) ∧
      diagonalTorus.sectorPoint (4 : Fin 5) = diagonalTorus.endChart.symm
        ((1 / 2 : ℂ) * Complex.exp ((-(15 * π / 8) : ℝ) * Complex.I)) := by
  constructor <;> unfold AnalyticBorderedDiagram.sectorPoint <;>
    norm_num [diagonalTorus, directions] <;> ring_nf

/-! ### A generic property that is not universal -/

/-- At every point outside the chart at the puncture, also on its frontier, a generic structure
differs from the complex structure of the torus. -/
theorem generic_ne {a : solidTorus.Surface} (ha : a ∉ solidTorus.endChart.source) :
    solidTorus.HoldsForGenericStructure fun J => (J 0 a (1 : ℂ) : ℂ) ≠ Complex.I := by
  intro V _ _ hV
  refine ⟨{J | ((J : EndomorphismPath 𝓘(ℝ, ℂ) solidTorus.Surface) 0 a (1 : ℂ) : ℂ) ≠ Complex.I},
    IsOpen.isGδ ?_, TorusPerturbation.mem_closure_ne fun h => ha (hV h), fun _ hJ => hJ⟩
  exact isOpen_ne_fun (X := ℂ) (Y := solidTorus.structuresSplitOver V)
    (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp
      (GenericPathSanity.continuous_apply_point (E := ℂ) (X := AngleTorus) (s := 0)
        ⟨le_rfl, zero_le_one⟩ a)).comp continuous_subtype_val)
    continuous_const

/-- The complex structure of the torus is not generic. -/
theorem not_generic_standard {a : solidTorus.Surface} (ha : a ∉ solidTorus.endChart.source) :
    ¬ solidTorus.HoldsForGenericStructure fun J => (J 0 a (1 : ℂ) : ℂ) = Complex.I := by
  intro h
  obtain ⟨V, -, -, -, J, -, h1, h2⟩ := exists_of_holdsForGenericStructure
    solidTorus (holdsForGenericStructure_and solidTorus h (generic_ne ha))
  exact h2 h1

/-! ### Strong boundary monotonicity -/

/-- On the torus a chord leaves from the occupied pair and frees it. -/
theorem isStronglyBoundaryMonotone_torus :
    IsStronglyBoundaryMonotone torusCircle {0} [{(0, 1)}, {(1, 2)}] ∧
      IsStronglyBoundaryMonotone torusCircle {0} [{(0, 2)}] ∧
      ¬ IsStronglyBoundaryMonotone torusCircle {0} [{(1, 2)}] ∧
      ¬ IsStronglyBoundaryMonotone torusCircle {0} [{(0, 1)}, {(0, 1)}] ∧
      ¬ IsStronglyBoundaryMonotone torusCircle {0} [{(2, 0)}] ∧
      ¬ IsStronglyBoundaryMonotone torusCircle ∅ [] := by
  simp [IsStronglyBoundaryMonotone, AnalyticBorderedDiagram.occupiedAfter, Fin.forall_fin_succ,
    Set.InjOn, torusCircle]

/-- **Non-example.** The second chord of a set may not leave from the pair at which the first one
arrives. -/
theorem not_isStronglyBoundaryMonotone_abutting :
    ¬ IsStronglyBoundaryMonotone torusCircle {0} [{(0, 1), (1, 2)}] := by
  simp [IsStronglyBoundaryMonotone, AnalyticBorderedDiagram.occupiedAfter, torusCircle]

/-- A set arrives only at pairs that are free or that it leaves itself, and leaves each pair
once. -/
theorem isStronglyBoundaryMonotone_split :
    IsStronglyBoundaryMonotone DiagramModels.splitCircle {0, 2} [{(0, 1), (4, 5)}] ∧
      IsStronglyBoundaryMonotone DiagramModels.splitCircle {0, 1} [{(0, 1), (1, 2)}] ∧
      ¬ IsStronglyBoundaryMonotone DiagramModels.splitCircle {0, 1} [{(0, 1)}] ∧
      ¬ IsStronglyBoundaryMonotone DiagramModels.splitCircle {0, 2} [{(0, 1), (2, 7)}] ∧
      ¬ IsStronglyBoundaryMonotone DiagramModels.splitCircle {0, 2} [{(0, 5), (4, 7)}] := by
  simp [IsStronglyBoundaryMonotone, AnalyticBorderedDiagram.occupiedAfter, Fin.forall_fin_succ,
    Set.InjOn, DiagramModels.splitCircle]

/-- After its sets a sequence occupies the arrival pairs and what was not left. -/
theorem occupiedAfter_values :
    AnalyticBorderedDiagram.occupiedAfter torusCircle {0} [{(0, 1)}] = {1} ∧
      AnalyticBorderedDiagram.occupiedAfter torusCircle {0} [{(0, 1)}, {(1, 2)}] = {0} ∧
      AnalyticBorderedDiagram.occupiedAfter DiagramModels.splitCircle {0, 2} [{(4, 5)}] =
        {0, 3} := by
  decide

open MatchedAlgebra in
/-- **The criterion of the source.**  A set `o` of `k` pairs and a sequence of sets of chords are
strongly boundary monotone exactly when `I(o) ⊗ a(ρ₁) ⊗ ⋯ ⊗ a(ρₙ)` is not zero over the idempotents,
that is, when there are `o = s₀, …, sₙ` with `I(sᵢ) a(ρᵢ₊₁) I(sᵢ₊₁) ≠ 0` for each `i`. -/
theorem isStronglyBoundaryMonotone_iff {o : Finset (Fin (2 * k))} (ho : o.card = k)
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} :
    IsStronglyBoundaryMonotone Z o ρs ↔ ∃ s : ℕ → Finset (Fin (2 * k)), s 0 = o ∧
      ∀ i (hi : i < ρs.length),
        idempotent Z (s i) * chordElement Z ρs[i] * idempotent Z (s (i + 1)) ≠ 0 := by
  classical
  have hne : ∀ s t ρ, idempotent Z s * chordElement Z ρ * idempotent Z t ≠ 0 ↔
      HasSection Z s ρ ∧ pairsAfter Z s ρ = t := fun s t ρ => by
    rw [idempotent_mul_chordElement_mul_idempotent, ne_eq, ite_eq_right_iff, Classical.not_imp,
      and_comm]
    refine and_congr_left fun _ => ⟨fun h => by_contra fun hs => h ?_, fun ⟨f, hf, hm, hs⟩ h => ?_⟩
    · apply toStrands_injective
      ext f
      rw [idempotent_mul_apply]
      split_ifs with hfs
      · exact if_neg fun hf => hs ⟨f, hf.1, hf.2, hfs⟩
      · rfl
    · have := idempotent_mul_apply (chordElement Z ρ) s f
      rw [h, if_pos hs] at this
      exact zero_ne_one (this.trans (if_pos ⟨hf, hm⟩))
  have hstep : ∀ i (hi : i < ρs.length), pairsAfter Z
      (AnalyticBorderedDiagram.occupiedAfter Z o (ρs.take i)) ρs[i] =
        AnalyticBorderedDiagram.occupiedAfter Z o (ρs.take (i + 1)) := fun i hi => by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, AnalyticBorderedDiagram.occupiedAfter,
      AnalyticBorderedDiagram.occupiedAfter, List.foldl_append]
    rfl
  simp only [hne]
  constructor
  · intro h
    refine ⟨fun i => AnalyticBorderedDiagram.occupiedAfter Z o (ρs.take i), rfl,
      fun i hi => ⟨?_, hstep i hi⟩⟩
    obtain ⟨h₁, h₂, hin, hout⟩ := h.2.2 ⟨i, hi⟩
    exact hasSection_of_injOn (h.2.1 _ (List.getElem_mem hi)) h₁ h₂ hin hout
  · rintro ⟨s, rfl, h⟩
    have hs : ∀ i ≤ ρs.length,
        s i = AnalyticBorderedDiagram.occupiedAfter Z (s 0) (ρs.take i) := fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih => exact fun hi => by rw [← (h i hi).2, ih (Nat.le_of_succ_le hi), hstep i hi]
    refine ⟨ho, fun ρ hρ => ?_, fun i => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
      exact (levelSpec_of_hasSection (h i hi).1).1
    · exact (levelSpec_of_hasSection (hs i i.2.le ▸ (h i i.2).1)).2

/-! ### The Euler measure and the index of domains -/

/-- The regions of a diagram are finitely many. -/
theorem finite_regions : (FloerAnalysis.regions (fun _ : Fin 1 => H.alphaSet)
    (fun _ : Fin 1 => H.betaSet)).Finite := by
  obtain ⟨B, hB, -, hmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  refine (hB.image (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ)).subset ?_
  simp only [FloerAnalysis.regions, FloerAnalysis.offCurves, FloerAnalysis.curveUnion, iUnion_const]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨z, hz, hzc⟩ := hmeet a ha
  exact ⟨z, hz, (connectedComponentIn_eq hzc).symm⟩

/-- The Euler measure is additive. -/
theorem eulerMeasure_add (n n' : H.Surface → ℤ) :
    H.eulerMeasure (n + n') = H.eulerMeasure n + H.eulerMeasure n' := by
  have hval : ∀ R, FloerAnalysis.regionValue (n + n') R =
      FloerAnalysis.regionValue n R + FloerAnalysis.regionValue n' R := fun R => by
    unfold FloerAnalysis.regionValue
    split_ifs <;> simp
  simp only [AnalyticBorderedDiagram.eulerMeasure, FloerAnalysis.eulerMeasure, hval, Int.cast_add,
    add_mul, Pi.add_apply, Finset.sum_add_distrib]
  rw [finsum_mem_add_distrib (finite_regions H)]
  ring

/-- The corners of a set at the puncture: the ends of the arcs with one of their two sides, such
that the points near the puncture a little to this side of the end lie in the set. -/
def endCorners (R : Set H.Surface) : Set (Fin (4 * k) × ℤˣ) :=
  {e | ∀ᶠ t : ℝ in 𝓝[>] 0, H.endChart.symm
    ((t : ℂ) * Complex.exp (((H.angle e.1 + ((e.2 : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) ∈ R}

/-- **The Euler measure of a region** is its Euler characteristic less a quarter of the number of
its corners, those at crossings and those at the ends of the arcs. -/
theorem eulerMeasure_region {R : Set H.Surface} (hR : R ∈ FloerAnalysis.regions
    (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)) :
    H.eulerMeasure (R.indicator 1) = (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
      ((FloerAnalysis.cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ => H.betaSet) R : ℚ) +
        (endCorners H R).ncard) / 4 := by
  have h : ((endCorners H R).ncard : ℤ) = _ :=
    FurtherTheory.ncard_endCorners (p := H.sectorPoint) (fun _ => rfl) hR
  rw [AnalyticBorderedDiagram.eulerMeasure, FurtherTheory.eulerMeasure_indicator hR,
    ← Int.cast_natCast (R := ℚ) (endCorners H R).ncard, h]
  push_cast
  ring

/-- Four times the point measure at a crossing is the sum over the quarters of any chart. -/
theorem pointMeasureAt_eq_quadrantSum {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {m : H.Surface → ℤ} (z : H.Generator) (hm : ∀ a ∈ z.1, H.HasQuadrantSum n a (m a)) :
    (∑ᶠ a ∈ z.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n a) = ((∑ᶠ a ∈ z.1, m a : ℤ) : ℚ) / 4 := by
  have hfin : z.1.Finite :=
    (finite_crossings H).subset fun a ha => ⟨(z.2.1 ha).1.1, (z.2.1 ha).2⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨c, hc, q, hq, hs⟩ := hm a ((Set.Finite.mem_toFinset hfin).1 ha)
  rw [EmbeddedDomain.pointMeasureAt_eq H hn hc hq, hs]

/-- **Additivity under juxtaposition.**  If there are embedded curves from `x` to `w` in the class
`n` with the chords `ρs` and from `w` to `y` in the class `n'` with the chords `σs`, the index of
the sum of the classes with all these chords is the sum of the two indices. -/
theorem embeddedIndex_juxtaposition {J : H.StructureFamily} {x w y : H.Generator}
    {n n' : H.Surface → ℤ} {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : (H.moduliSpace J x w n ρs).Nonempty)
    (h' : (H.moduliSpace J w y n' σs).Nonempty) :
    H.embeddedIndex x y (n + n') (ρs ++ σs) =
      H.embeddedIndex x w n ρs + H.embeddedIndex w y n' σs := by
  obtain ⟨_, hcc⟩ := h
  obtain ⟨_, hcc'⟩ := h'
  obtain ⟨⟨V, hV, hJ⟩, S, _, u, v, -, hn, hc, -⟩ :=
    AnalyticBorderedDiagram.exists_isEmbeddedCurve hcc
  obtain ⟨-, S', _, u', v', -, hn', hc', -⟩ := AnalyticBorderedDiagram.exists_isEmbeddedCurve hcc'
  obtain ⟨-, ⟨-, hup, -⟩, -⟩ := hcc
  obtain ⟨-, ⟨-, hup', -⟩, -⟩ := hcc'
  have hx := (Boundedness.isPositiveDomain_of_isCurve hc hJ hn).corners
  have hy := (Boundedness.isPositiveDomain_of_isCurve hc' hJ hn').corners
  have hsplit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w :=
    fun s hs a ha z => (hJ.2 s hs).2 a ha z
  choose! mf hmf using fun p (hq : p ∈ H.alphaSet ∩ H.betaSet) =>
    IndexAdditivity.exists_hasQuadrantSum hx hq
  choose! mg hmg using fun p (hq : p ∈ H.alphaSet ∩ H.betaSet) =>
    IndexAdditivity.exists_hasQuadrantSum hy hq
  have hm : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum (n + n') p (mf p + mg p) :=
    fun p hq => IndexAdditivity.hasQuadrantSum_add hn.1 hn'.1 (hmf p hq) (hmg p hq)
  have key := IndexAdditivity.index_add hn.1 hn'.1 hup hup'
    (fun s hs t ht hoff => EastInfinity.domain_eq_chordCount hc hV hsplit hn hs ht hoff)
    (fun s hs t ht hoff => EastInfinity.domain_eq_chordCount hc' hV hsplit hn' hs ht hoff)
    hx hy hmf hmg hm
  have hgen : ∀ z : H.Generator, ∀ a ∈ z.1, a ∈ H.alphaSet ∩ H.betaSet :=
    fun z a ha => ⟨(z.2.1 ha).1.1, (z.2.1 ha).2⟩
  have hnn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, (n + n') b = (n + n') a :=
    fun a ha b hb => by simp [hn.1 a ha b hb, hn'.1 a ha b hb]
  simp only [AnalyticBorderedDiagram.embeddedIndex, eulerMeasure_add, List.length_append,
    pointMeasureAt_eq_quadrantSum H hn.1 _ fun a ha => hmf a (hgen _ a ha),
    pointMeasureAt_eq_quadrantSum H hn'.1 _ fun a ha => hmg a (hgen _ a ha),
    pointMeasureAt_eq_quadrantSum H hnn _ fun a ha => hm a (hgen _ a ha)]
  have key' := congrArg (fun z : ℤ => (z : ℚ)) key
  push_cast at key' ⊢
  linarith

/-- **Collision of levels.**  When two consecutive sets of chords that lie apart on the circle
become one, the expected dimension drops by one. -/
theorem embeddedIndex_collision (x y : H.Generator) (n : H.Surface → ℤ)
    {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hup : ∀ τ ∈ σs, ∀ c ∈ τ, c.1 < c.2) (hρ : ∀ a ∈ ρ, a.1 < a.2) (hσ : ∀ b ∈ σ, b.1 < b.2)
    (h : ∀ a ∈ ρ, ∀ b ∈ σ, a.2 < b.1) :
    H.embeddedIndex x y n (ρs ++ (ρ ∪ σ) :: σs) =
      H.embeddedIndex x y n (ρs ++ ρ :: σ :: σs) - 1 := by
  have hd : Disjoint ρ σ := Finset.disjoint_left.2 fun a ha hb =>
    lt_asymm (hρ a ha) (h a ha a hb)
  have hsum : ∀ f : Fin (4 * k) × Fin (4 * k) → ℤ,
      ∑ c ∈ ρ ∪ σ, f c = ∑ c ∈ ρ, f c + ∑ c ∈ σ, f c := fun f => Finset.sum_union hd
  have hout : ∀ a ∈ ρ, ∀ b ∈ σ, twiceMultiplicity b a.1 = 0 ∧ twiceMultiplicity b a.2 = 0 ∧
      twiceMultiplicity a b.1 = 0 := by
    intro a ha b hb
    have h1 := hρ a ha
    have h2 := hσ b hb
    have h3 := h a ha b hb
    simp only [twiceMultiplicity, Fin.lt_def, Fin.ext_iff] at *
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  have hlink : twiceLink ρ σ = 0 := Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
    rw [(hout a ha b hb).1, (hout a ha b hb).2.1, sub_self]
  have hiota : twiceIota (ρ ∪ σ) = twiceIota ρ + twiceIota σ := by
    have hnest : (((ρ ∪ σ) ×ˢ (ρ ∪ σ)).filter fun q => q.1.1 < q.2.1 ∧ q.2.2 < q.1.2) =
        ((ρ ×ˢ ρ).filter fun q => q.1.1 < q.2.1 ∧ q.2.2 < q.1.2) ∪
          ((σ ×ˢ σ).filter fun q => q.1.1 < q.2.1 ∧ q.2.2 < q.1.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
      constructor
      · rintro ⟨⟨ha | ha, hb | hb⟩, h1, h2⟩
        · exact Or.inl ⟨⟨ha, hb⟩, h1, h2⟩
        · exact absurd ((h a ha b hb).trans (hσ b hb)) (lt_asymm h2)
        · exact absurd ((hρ b hb).trans (h b hb a ha)) (lt_asymm h1)
        · exact Or.inr ⟨⟨ha, hb⟩, h1, h2⟩
      · rintro (⟨⟨ha, hb⟩, h1⟩ | ⟨⟨ha, hb⟩, h1⟩)
        · exact ⟨⟨Or.inl ha, Or.inl hb⟩, h1⟩
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, h1⟩
    rw [twiceIota, twiceIota, twiceIota, hnest, Finset.card_union_of_disjoint]
    · simp only [hsum]
      have e1 : ∑ a ∈ ρ, ∑ b ∈ σ, twiceMultiplicity b a.1 = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => (hout a ha b hb).1
      have e2 : ∑ a ∈ σ, ∑ b ∈ ρ, twiceMultiplicity b a.1 = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => (hout b hb a ha).2.2
      simp only [Finset.sum_add_distrib, e1, e2]
      push_cast
      ring
    · refine Finset.disjoint_left.2 fun q h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
      exact Finset.disjoint_left.1 hd h1.1.1 h2.1.1
  have hmult : ChordIota.mult (ρ ∪ σ) = ChordIota.mult ρ + ChordIota.mult σ :=
    funext fun p => hsum fun c => twiceMultiplicity c p
  have key := ChordIota.twiceIotaSequence_collide (l := ρs) hup hρ hσ
    (fun a ha => (Finset.mem_union.1 ha).elim (hρ a) (hσ a)) hmult
  rw [hiota, hlink] at key
  simp only [AnalyticBorderedDiagram.embeddedIndex, key, List.length_append, List.length_cons]
  push_cast
  ring

/-- **Exchange of levels.**  Of two chords such that one ends where the other begins, the order in
which the first comes before the second has the larger expected dimension, by one. -/
theorem embeddedIndex_exchange (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))) {a b c : Fin (4 * k)} (hab : a < b)
    (hbc : b < c) :
    H.embeddedIndex x y n (ρs ++ {(a, b)} :: {(b, c)} :: σs) =
      H.embeddedIndex x y n (ρs ++ {(b, c)} :: {(a, b)} :: σs) + 1 := by
  have key : ∀ ρs : List (Finset (Fin (4 * k) × Fin (4 * k))),
      twiceIotaSequence (ρs ++ {(a, b)} :: {(b, c)} :: σs) =
        twiceIotaSequence (ρs ++ {(b, c)} :: {(a, b)} :: σs) + 2 := by
    intro ρs
    induction ρs with
    | nil =>
      have h1 : twiceLink {(a, b)} {(b, c)} = 1 := by
        simp [twiceLink, twiceMultiplicity, hab.not_gt, hab.ne, (hab.trans hbc).ne]
      have h2 : twiceLink {(b, c)} {(a, b)} = -1 := by
        simp [twiceLink, twiceMultiplicity, hbc.not_gt, hbc.ne', (hab.trans hbc).ne']
      simp only [List.nil_append, twiceIotaSequence, List.map_cons, List.sum_cons, h1, h2]
      ring
    | cons ρ ρs ih =>
      simp only [List.cons_append, twiceIotaSequence, ih, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons]
      ring
  simp only [AnalyticBorderedDiagram.embeddedIndex, key, List.length_append, List.length_cons]
  push_cast
  ring

/-- Adding the whole surface to a class adds the Euler measure of the surface to the index, and one
for each of the `g` points of either generator. -/
theorem embeddedIndex_add_one (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H.embeddedIndex x y (n + 1) ρs =
      H.embeddedIndex x y n ρs + H.eulerMeasure 1 + 2 * H.genus := by
  have hz : ∀ z : H.Generator, (∑ᶠ a ∈ z.1, FloerAnalysis.pointMeasureAt
      (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) (n + 1) a) =
        (∑ᶠ a ∈ z.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
          (fun _ : Fin 1 => H.betaSet) n a) + H.genus := by
    intro z
    have hsub : ∀ a ∈ z.1, a ∈ H.alphaSet ∩ H.betaSet := fun a ha => ⟨(z.2.1 ha).1.1, (z.2.1 ha).2⟩
    have hfin : z.1.Finite := (finite_crossings H).subset hsub
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      ← CurveProjection.ncard_generator z, ncard_eq_toFinset_card _ hfin, Finset.cast_card,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨c, hc⟩ := H.exists_isCrossingChart (hsub a (hfin.mem_toFinset.1 ha))
    have h := EmbeddedDomain.isCrossing_of_chart H hc
    rw [FloerAnalysis.pointMeasureAt, FloerAnalysis.pointMeasureAt, dif_pos h, dif_pos h]
    simp [Finset.sum_add_distrib, add_div]
  rw [AnalyticBorderedDiagram.embeddedIndex, hz, hz, eulerMeasure_add,
    AnalyticBorderedDiagram.embeddedIndex]
  ring

/-- Adding the whole surface to a class adds the Euler measure of the surface to the embedded Euler
characteristic, less one for each of the `g` points of either generator. -/
theorem embeddedCharacteristic_add_one (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H.embeddedCharacteristic x y (n + 1) ρs =
      H.embeddedCharacteristic x y n ρs + H.eulerMeasure 1 - 2 * H.genus := by
  have h := embeddedIndex_add_one H x y n ρs
  rw [embeddedIndex_eq, embeddedIndex_eq, eulerMeasure_add] at h
  linarith

/-- The multiplicities of a set of chords over the intervals between neighbouring points. -/
def intervals {n : ℕ} (ρ : Finset (Fin n × Fin n)) (i : ℕ) : ℤ :=
  ∑ c ∈ ρ, if (c.1 : ℕ) ≤ i ∧ i < c.2 then 1 else 0

/-- The product of the grading group of the strands algebra: its elements have a Maslov component,
of which twice the value comes first, and multiplicities over the intervals. -/
def gradingMul (n : ℕ) (g h : ℤ × (ℕ → ℤ)) : ℤ × (ℕ → ℤ) :=
  (g.1 + h.1 + ∑ i ∈ Finset.range n, (g.2 i * h.2 (i + 1) - g.2 (i + 1) * h.2 i), g.2 + h.2)

/-- For a sequence of sets of chords `ι` is the Maslov component of the product of their
gradings. -/
theorem twiceIotaSequence_grading {n : ℕ} (ρs : List (Finset (Fin n × Fin n)))
    (hup : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) :
    (ρs.map fun ρ => (twiceIota ρ, intervals ρ)).foldr (gradingMul n) (0, 0) =
      (twiceIotaSequence ρs, (ρs.map intervals).sum) := by
  induction ρs with
  | nil => rfl
  | cons ρ ρs ih =>
    have hρ := hup ρ List.mem_cons_self
    have hs : ∀ σ ∈ ρs, ∀ c ∈ σ, c.1 < c.2 := fun σ hσ => hup σ (List.mem_cons_of_mem _ hσ)
    have hlink : ∀ l : List (Finset (Fin n × Fin n)), (∀ σ ∈ l, ∀ c ∈ σ, c.1 < c.2) →
        (l.map (twiceLink ρ)).sum = ∑ i ∈ Finset.range n,
          (intervals ρ i * (l.map intervals).sum (i + 1) -
            intervals ρ (i + 1) * (l.map intervals).sum i) := by
      intro l hl
      induction l with
      | nil => simp
      | cons σ l ihl =>
        rw [List.map_cons, List.sum_cons, ihl fun τ hτ => hl τ (List.mem_cons_of_mem _ hτ),
          twiceLink_eq_sum_intervals ρ σ hρ (hl σ List.mem_cons_self), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, intervals]
        ring
    rw [List.map_cons, List.foldr_cons, ih hs, gradingMul]
    simp only [twiceIotaSequence, List.map_cons, List.sum_cons, hlink ρs hs]
    refine Prod.ext ?_ rfl
    simp only
    ring

/-- **The index from the source.**  For the triangle and the rectangle the index is the expected
dimension `g - χ(S) + 2 e(B) + |P|` that belongs to their source, a disc. -/
theorem embeddedIndex_eq_source :
    diagonalTorus.embeddedIndex TriangleCurve.start TriangleCurve.finish
        TriangleCurve.multiplicity [{((0 : Fin 4), (1 : Fin 4))}] =
      diagonalTorus.genus - AlgebraicTopology.eulerCharacteristic CayleyDisc.Surface +
        2 * diagonalTorus.eulerMeasure TriangleCurve.multiplicity + 1 ∧
    solidTorus.embeddedIndex SolidTorusCrossing.gen SolidTorusCrossing.gen
        RectangleCurve.multiplicity RectangleCurve.chordSets =
      solidTorus.genus - AlgebraicTopology.eulerCharacteristic CayleyDisc.Surface +
        2 * solidTorus.eulerMeasure RectangleCurve.multiplicity + 2 := by
  have : ContractibleSpace CayleyDisc.Surface :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  rw [TriangleCurve.embeddedIndex_triangle, TriangleCurve.eulerMeasure_triangle,
    RectangleCurve.embeddedIndex_rectangle, RectangleCurve.eulerMeasure_rectangle,
    (FloerAnalysis.MorseCount.euler_contractible _).2]
  norm_num [diagonalTorus, solidTorus]

/-- **The embedded Euler characteristic.**  For the triangle and the rectangle it is that of their
source, a disc. -/
theorem embeddedCharacteristic_values :
    diagonalTorus.embeddedCharacteristic TriangleCurve.start TriangleCurve.finish
        TriangleCurve.multiplicity [{((0 : Fin 4), (1 : Fin 4))}] = 1 ∧
      solidTorus.embeddedCharacteristic SolidTorusCrossing.gen SolidTorusCrossing.gen
        RectangleCurve.multiplicity RectangleCurve.chordSets = 1 ∧
      AlgebraicTopology.eulerCharacteristic CayleyDisc.Surface = 1 := by
  have h : ContractibleSpace CayleyDisc.Surface :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have h1 := embeddedIndex_eq (x := TriangleCurve.start) (y := TriangleCurve.finish)
    (n := TriangleCurve.multiplicity) (ρs := [{((0 : Fin 4), (1 : Fin 4))}])
  have h2 := embeddedIndex_eq (x := SolidTorusCrossing.gen) (y := SolidTorusCrossing.gen)
    (n := RectangleCurve.multiplicity) (ρs := RectangleCurve.chordSets)
  rw [TriangleCurve.embeddedIndex_triangle, TriangleCurve.eulerMeasure_triangle] at h1
  rw [RectangleCurve.embeddedIndex_rectangle, RectangleCurve.eulerMeasure_rectangle] at h2
  norm_num [diagonalTorus, solidTorus] at h1 h2
  exact ⟨by linarith, by linarith, (FloerAnalysis.MorseCount.euler_contractible _).2⟩

end BorderedFloer.HolomorphicCurvesTest
