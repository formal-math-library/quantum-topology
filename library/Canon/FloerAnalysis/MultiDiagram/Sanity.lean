/-
Tests for multi-diagrams, their multi-periodic domains, admissibility and data.
-/
import Canon.FloerAnalysis.HatComplex.Sanity
import Canon.FloerAnalysis.MultiDiagram
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairOrder
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Models.FloerAnalysis.SphereMultiDiagrams
import Canon.Models.FloerAnalysis.TorusTripleDiagram

/-!
# Tests for multi-diagrams

* Examples: four great circles on the sphere, three concentric circles, three straight circles on
  the torus.  Non-example: a diagram with a family twice.
* Pairs: a pointed diagram is the pair of its two families; exchanging two families turns the discs
  round, so that a bigon has degree `1` in one order and `-1` in the other; Example 8.1 of the
  source, a circle with an isotopic copy of another.
* Multi-periodic domains: for two families they are the periodic domains of the pair; a periodic
  domain of any pair is one; the quadruple has a doubly periodic one, the torus triple one that
  is doubly periodic for no pair, and the constant one is none.
* Admissibility: it passes to every pair; the quadruple and the torus triple are admissible, the
  concentric triple is not.
* Data: they restrict to analytic data of every pair and exist; on the quadruple the basepoints
  alone meet too few regions and the complement of the tori is too large.
* Recovery: with one basepoint a multi-diagram is a `g`-tuple of attaching circles in each
  family, and every such datum gives one; admissibility implies weak admissibility, where only
  sums of doubly periodic domains are tested.
* Generic paths: they are nearly symmetric; a property of one pair holds for generic paths exactly
  when it holds for a generic path of that pair; what holds so for each pair holds for all at once;
  the paths of two pairs are independent.
-/

namespace FloerAnalysis.MultiDiagramSanity

open Set Manifold3
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

variable {n : ℕ} (D : MultiDiagram n)

/-! ### General facts -/

/-- The points of all the circles. -/
theorem iUnion_circleSet_eq (i : Fin n) :
    ⋃ l, circleSet (D.curve l) = circleSet (D.curve i) ∪
      ⋃ l ∈ {l | l ≠ i}, circleSet (D.curve l) := by
  ext x
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨l, h⟩
    by_cases hl : l = i
    · exact Or.inl (hl ▸ h)
    · exact Or.inr ⟨l, hl, h⟩
  · rintro (h | ⟨l, -, h⟩) <;> exact ⟨_, h⟩

/-- The circles of a family form a closed set. -/
theorem isClosed_circleSet (i : Fin n) : IsClosed (circleSet (D.curve i)) :=
  isClosed_iUnion_of_finite fun m =>
    (isCompact_range (D.curve_isSmoothEmbedding i m).isEmbedding.continuous).isClosed

/-- A multi-periodic domain is constant on every region of all the circles and vanishes at the
basepoints. -/
theorem eq_of_mem_region {φ : D.Surface → ℤ} (hφ : D.IsMultiPeriodicDomain φ) {x y : D.Surface}
    (hx : x ∉ ⋃ l, circleSet (D.curve l))
    (hy : y ∈ connectedComponentIn (⋃ l, circleSet (D.curve l))ᶜ x) :
    φ y = φ x ∧ ∀ m, φ (D.w m) = 0 := by
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, two_pos.trans_le D.two_le⟩⟩
  rw [iUnion_circleSet_eq D i, compl_eq_univ_sdiff] at hy
  rw [iUnion_circleSet_eq D i] at hx
  exact ⟨(hφ i).1 x ⟨mem_univ x, hx⟩ y hy, fun m => (hφ i).2.1 _ ⟨m, rfl⟩⟩

/-- The negative of a multi-periodic domain is one. -/
theorem neg_isMultiPeriodicDomain {φ : D.Surface → ℤ} (hφ : D.IsMultiPeriodicDomain φ) :
    D.IsMultiPeriodicDomain fun x => -φ x := fun i => (hφ i).neg

/-- A periodic domain of a pair of families, which vanishes at the basepoints, is multi-periodic:
the doubly periodic domains are among the multi-periodic ones. -/
theorem isMultiPeriodicDomain_of_pair {i j : Fin n} (hij : i ≠ j) {φ : D.Surface → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) φ) :
    D.IsMultiPeriodicDomain φ :=
  D.isMultiPeriodicDomain_of_pair hij hφ

/-- An admissible multi-diagram has every pair admissible. -/
theorem isAdmissible_pair (h : D.IsAdmissible) (i j : Fin n) (hij : i ≠ j) :
    (D.pair i j hij).IsAdmissible :=
  h.pair hij

/-- Every component of an open set has points off all the circles. -/
theorem exists_off {U : Set D.Surface} (hU : IsOpen U) {x : D.Surface} (hx : x ∈ U) :
    ∃ y ∈ connectedComponentIn U x, y ∉ ⋃ i, ⋃ c, range (D.curve i c) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  exact D.dense_compl_curves.inter_open_nonempty _ hU.connectedComponentIn
    ⟨x, mem_connectedComponentIn hx⟩

/-! ### Two families -/

/-- The family other than the first of two. -/
theorem others_zero (E : MultiDiagram 2) :
    (⋃ j ∈ {j : Fin 2 | j ≠ 0}, circleSet (E.curve j)) = circleSet (E.curve 1) ∧
      (⋃ j ∈ {j : Fin 2 | j ≠ 1}, circleSet (E.curve j)) = circleSet (E.curve 0) := by
  constructor <;> ext x <;> simp [Fin.exists_fin_two]

/-- For two families a multi-periodic domain is a periodic domain of the pair. -/
theorem isMultiPeriodicDomain_two_iff (E : MultiDiagram 2) (φ : E.Surface → ℤ) :
    E.IsMultiPeriodicDomain φ ↔
      IsPeriodicDomain univ (circleSet (E.curve 0)) (circleSet (E.curve 1)) (range E.w) φ := by
  refine ⟨fun h => ?_, isMultiPeriodicDomain_of_pair E (by decide)⟩
  have h0 : IsPeriodicDomain univ (circleSet (E.curve 0))
      (⋃ j ∈ {j : Fin 2 | j ≠ 0}, circleSet (E.curve j)) (range E.w) φ := h 0
  rwa [(others_zero E).1] at h0

/-- For two families admissibility is that of the pointed diagram of the pair. -/
theorem isAdmissible_two_iff (E : MultiDiagram 2) :
    E.IsAdmissible ↔ (E.pair 0 1 (by decide)).IsAdmissible := by
  refine ⟨fun h => isAdmissible_pair E h 0 1 _, fun h φ hφ hne => ?_⟩
  have hS : ∀ {x : E.Surface}, x ∉ ⋃ l, circleSet (E.curve l) ↔
      x ∈ univ \ (circleSet (E.curve 0) ∪ circleSet (E.curve 1)) := by
    intro x
    simp [Fin.exists_fin_two]
  obtain ⟨y, hy, hy'⟩ := hne
  obtain ⟨⟨a, ha, hpos⟩, b, hb, hneg⟩ := isAdmissibleDiagram_iff_exists_pos_and_neg.1 h φ
    ((isMultiPeriodicDomain_two_iff E φ).1 hφ) ⟨y, hS.1 hy, hy'⟩
  exact ⟨⟨a, hS.2 ha, hpos⟩, b, hS.2 hb, hneg⟩

/-- No diagram has the same family twice. -/
theorem curve_ne {i j : Fin n} (hij : i ≠ j) : D.curve i ≠ D.curve j := fun h => by
  refine D.transverse i j hij ⟨0, D.d_pos⟩ ⟨0, D.d_pos⟩ 1 1 (by rw [h]) ?_
  rw [h, ← Complex.normSq_eq_conj_mul_self]
  exact Complex.ofReal_im _

/-- There is at least one basepoint, and two basepoints never share a piece of the surface cut
along one family. -/
theorem basepoints (i : Fin n) : 0 < D.k ∧ ∀ a b,
    D.w a ∈ connectedComponentIn (circleSet (D.curve i))ᶜ (D.w b) → a = b := by
  have hb : ∀ b, D.w b ∈ (circleSet (D.curve i))ᶜ := fun b => D.w_notMem b i
  refine ⟨?_, fun a b h => (D.component i _ (hb b)).unique h (mem_connectedComponentIn (hb b))⟩
  obtain ⟨p, -, hp⟩ := exists_off D isOpen_univ (mem_univ (Classical.arbitrary D.Surface))
  obtain ⟨m, -, -⟩ := D.component i p fun h => hp (mem_iUnion.2 ⟨i, h⟩)
  exact m.pos

/-- Two basepoints in one region of all the circles are equal: every region has at most one, so
each basepoint can be taken for the marked point of its region. -/
theorem basepoints_distinct_regions (a b : Fin D.k)
    (h : D.w a ∈ connectedComponentIn (⋃ l, circleSet (D.curve l))ᶜ (D.w b)) : a = b := by
  have i : Fin n := ⟨0, two_pos.trans_le D.two_le⟩
  exact (basepoints D i).2 a b
    (connectedComponentIn_mono _ (compl_subset_compl.2 (subset_iUnion _ i)) h)

/-! ### The torus triple -/

/-- The pairs of angles inside the `k`-th fundamental strip of a form. -/
theorem convex_form_preimage (k : Fin 3) :
    Convex ℝ (TorusTriple.form k ⁻¹' Ioo 0 (2 * Real.pi)) := by
  have h1 : IsLinearMap ℝ fun z : ℂ => z.re + z.im :=
    ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩
  fin_cases k
  · exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
  · exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt _)
  · have e : TorusTriple.form 2 ⁻¹' Ioo 0 (2 * Real.pi) =
        {z : ℂ | Real.pi < z.re + z.im} ∩ {z | z.re + z.im < 3 * Real.pi} := by
      ext z
      simp [TorusTriple.form]
      intro _
      constructor <;> intro h <;> linarith
    exact e ▸ (convex_halfSpace_gt h1 Real.pi).inter (convex_halfSpace_lt h1 (3 * Real.pi))

/-- A periodic domain of two of the three circles of the torus takes one value off all three:
two of the circles leave the torus in one piece. -/
theorem eq_of_pair_periodic {i j : Fin 3} (hij : i ≠ j) {b : Set HeegaardFloer.AngleTorus}
    {φ : HeegaardFloer.AngleTorus → ℤ} (h : IsPeriodicDomain univ (range (TorusTriple.curve i))
      (range (TorusTriple.curve j)) b φ) {x y : HeegaardFloer.AngleTorus}
    (hx : x ∉ ⋃ l, range (TorusTriple.curve l)) (hy : y ∉ ⋃ l, range (TorusTriple.curve l)) :
    φ x = φ y := by
  set π := Real.pi
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  set K := TorusTriple.form i ⁻¹' Ioo 0 (2 * π) ∩ TorusTriple.form j ⁻¹' Ioo 0 (2 * π)
  have hrep : ∀ r, ∃ z ∈ K, HeegaardFloer.AngleTorus.proj z ∈ TorusTriple.regionSet r := by
    intro r
    obtain ⟨z, hz, k, l, hzK⟩ : ∃ z ∈ TorusTriple.piece r, ∃ k l : ℤ,
        (⟨z.re + k * (2 * π), z.im + l * (2 * π)⟩ : ℂ) ∈ K := by
      refine ⟨![(⟨1, 1⟩ : ℂ), ⟨π, π⟩, ⟨2 * π - 1, 2 * π - 1⟩] r, ?_,
        ![if i ≠ 0 ∧ j ≠ 0 then 1 else 0, 0, if i ≠ 0 ∧ j ≠ 0 then -1 else 0] r,
        ![if i ≠ 1 ∧ j ≠ 1 then 1 else 0, 0, if i ≠ 1 ∧ j ≠ 1 then -1 else 0] r, ?_⟩
      · fin_cases r <;> norm_num [TorusTriple.piece] <;> (repeat' constructor) <;> linarith
      · fin_cases r <;> fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
          simp (config := { decide := true }) [K, TorusTriple.form] <;>
          (repeat' constructor) <;> linarith
    exact ⟨_, hzK, ⟨z, hz, Prod.ext (Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩)
      (Circle.exp_eq_exp.2 ⟨-l, by push_cast; ring⟩)⟩⟩
  have hpre : IsPreconnected (HeegaardFloer.AngleTorus.proj '' K) :=
    ((convex_form_preimage i).inter (convex_form_preimage j)).isPreconnected.image _
      HeegaardFloer.AngleTorus.continuous_proj.continuousOn
  have havoid : HeegaardFloer.AngleTorus.proj '' K ⊆
      univ \ (range (TorusTriple.curve i) ∪ range (TorusTriple.curve j)) := by
    rintro _ ⟨z, hz, rfl⟩
    have key : ∀ m, TorusTriple.form m z ∈ Ioo 0 (2 * π) →
        HeegaardFloer.AngleTorus.proj z ∉ range (TorusTriple.curve m) := fun m hm hmem => by
      obtain ⟨q, hq⟩ := Circle.exp_eq_one.1 ((TorusTriple.proj_mem_range_curve z m).1 hmem)
      rw [hq] at hm
      have a1 : (0 : ℝ) < q := pos_of_mul_pos_left hm.1 (by positivity)
      have a2 : (q : ℝ) < 1 := by nlinarith [hm.2]
      norm_cast at a1 a2
      omega
    exact ⟨mem_univ _, fun h => h.elim (key i hz.1) (key j hz.2)⟩
  have hsub : (⋃ l, range (TorusTriple.curve l))ᶜ ⊆
      univ \ (range (TorusTriple.curve i) ∪ range (TorusTriple.curve j)) := fun z hz =>
    ⟨mem_univ z, fun h => hz (h.elim (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)⟩
  have hconst : ∀ x ∈ (⋃ l, range (TorusTriple.curve l))ᶜ,
      ∀ y ∈ connectedComponentIn (⋃ l, range (TorusTriple.curve l))ᶜ x, φ y = φ x :=
    fun x hx y hy => h.1 x (hsub hx) y (connectedComponentIn_mono x hsub hy)
  have key : ∀ x ∉ ⋃ l, range (TorusTriple.curve l), ∀ z ∈ K,
      φ x = φ (HeegaardFloer.AngleTorus.proj z) := fun x hx z hz => by
    obtain ⟨r, hr⟩ := TorusTriple.exists_mem_regionSet hx
    obtain ⟨z', hz', hr'⟩ := hrep r
    rw [TorusTriple.eq_of_mem_regionSet hconst hr' hr]
    exact h.1 _ (havoid ⟨z, hz, rfl⟩) _
      (hpre.subset_connectedComponentIn ⟨z, hz, rfl⟩ havoid ⟨z', hz', rfl⟩)
  obtain ⟨z, hz, -⟩ := hrep 0
  rw [key x hx z hz, key y hy z hz]

/-- The points `(1, 1)` and `(π, π)` are in the first triangle and in the hexagon. -/
theorem mem_regionSet_one_one : HeegaardFloer.AngleTorus.proj ⟨1, 1⟩ ∈ TorusTriple.regionSet 0 :=
  ⟨⟨1, 1⟩, ⟨by norm_num, by norm_num, by have := Real.pi_gt_three; norm_num; linarith⟩, rfl⟩

/-- Example. On the torus triple the domain `1, 0, -1` is triply periodic, and periodic for no
pair. -/
theorem exists_triplyPeriodic : TorusTriple.diagram.IsMultiPeriodicDomain TorusTriple.domain ∧
    (∀ i j, i ≠ j → ¬ IsPeriodicDomain univ (range (TorusTriple.curve i))
      (range (TorusTriple.curve j)) (range TorusTriple.diagram.w) TorusTriple.domain) := by
  refine ⟨TorusTriple.isMultiPeriodicDomain_domain, fun i j hij h => ?_⟩
  have := eq_of_pair_periodic hij h (TorusTriple.regionSet_subset 0 mem_regionSet_one_one)
    (TorusTriple.regionSet_subset 1 TorusTriple.basepoint_mem)
  rw [TorusTriple.domain_of_mem_regionSet mem_regionSet_one_one,
    TorusTriple.domain_of_mem_regionSet TorusTriple.basepoint_mem] at this
  simp at this

/-- Non-example. With the basepoint in a triangle every pair of the torus triple is admissible and
the triple is not: the domain less one is triply periodic and nowhere positive. -/
theorem pairs_admissible_not_isAdmissible : ∃ E : MultiDiagram 3,
    (∀ i j h, (E.pair i j h).IsAdmissible) ∧ ¬ E.IsAdmissible := by
  have hp := TorusTriple.regionSet_subset 0 mem_regionSet_one_one
  set p := HeegaardFloer.AngleTorus.proj ⟨1, 1⟩
  refine ⟨TorusTriple.diagramAt p hp, fun i j hij φ hφ _ y hy => ?_, fun had => ?_⟩
  · change IsPeriodicDomain univ (⋃ _ : Fin 1, range (TorusTriple.curve i))
      (⋃ _ : Fin 1, range (TorusTriple.curve j)) (range fun _ : Fin 1 => p) φ at hφ
    change y ∈ univ \ ((⋃ _ : Fin 1, range (TorusTriple.curve i)) ∪
      ⋃ _ : Fin 1, range (TorusTriple.curve j)) at hy
    rw [iUnion_const, iUnion_const] at hφ hy
    obtain ⟨z, hz, hzoff⟩ := exists_off (TorusTriple.diagramAt p hp)
      (U := univ \ (range (TorusTriple.curve i) ∪ range (TorusTriple.curve j)))
      (isOpen_univ.sdiff (IsClosed.union
        (isCompact_range (TorusTriple.isSmoothEmbedding_curve i).isEmbedding.continuous).isClosed
        (isCompact_range (TorusTriple.isSmoothEmbedding_curve j).isEmbedding.continuous).isClosed))
      hy
    replace hzoff : z ∉ ⋃ l, range (TorusTriple.curve l) := by simpa using hzoff
    rw [← hφ.1 y hy z hz, eq_of_pair_periodic hij hφ hzoff hp]
    exact hφ.2.1 p ⟨0, rfl⟩
  · have hdom : (TorusTriple.diagramAt p hp).IsMultiPeriodicDomain fun x =>
        TorusTriple.domain x + -1 := by
      intro i
      show IsPeriodicDomain univ (⋃ _ : Fin 1, range (TorusTriple.curve i))
        (⋃ j ∈ {j : Fin 3 | j ≠ i}, ⋃ _ : Fin 1, range (TorusTriple.curve j))
        (range fun _ : Fin 1 => p) _
      rw [(TorusTriple.union_others i).1, (TorusTriple.union_others i).2]
      exact TorusTriple.isPeriodicDomain_domain i (-1) (by
        rintro _ ⟨_, rfl⟩
        rw [TorusTriple.domain_of_mem_regionSet mem_regionSet_one_one]
        rfl)
    have hb := TorusTriple.basepoint_mem
    obtain ⟨⟨x, hx, hpos⟩, -⟩ := had _ hdom ⟨TorusTriple.basepoint,
      fun h => TorusTriple.regionSet_subset 1 hb (by simpa using h),
      by rw [TorusTriple.domain_of_mem_regionSet hb]; norm_num⟩
    obtain ⟨r, hr⟩ := TorusTriple.exists_mem_regionSet fun h => hx (by simpa using h)
    rw [TorusTriple.domain_of_mem_regionSet hr] at hpos
    fin_cases r <;> norm_num at hpos

/-- The torus triple is admissible. -/
theorem isAdmissible_torusTriple : TorusTriple.diagram.IsAdmissible := by
  intro φ hφ ⟨p, hp, hne⟩
  have hU : ∀ x : HeegaardFloer.AngleTorus, x ∉ (⋃ i, ⋃ c, range (TorusTriple.diagram.curve i c)) ↔
      x ∉ ⋃ j, range (TorusTriple.curve j) := fun x => by simp
  have hper : ∀ i, IsPeriodicDomain univ (range (TorusTriple.curve i)) (TorusTriple.others i)
      (range TorusTriple.diagram.w) φ := fun i => by
    have h : IsPeriodicDomain univ (⋃ _ : Fin 1, range (TorusTriple.curve i))
        (⋃ j ∈ {j : Fin 3 | j ≠ i}, ⋃ _ : Fin 1, range (TorusTriple.curve j))
        (range TorusTriple.diagram.w) φ := hφ i
    rwa [(TorusTriple.union_others i).1, (TorusTriple.union_others i).2] at h
  have hconst : ∀ x ∈ (⋃ j, range (TorusTriple.curve j))ᶜ,
      ∀ y ∈ connectedComponentIn (⋃ j, range (TorusTriple.curve j))ᶜ x, φ y = φ x :=
    fun x hx y hy => by
      refine (hper 0).1 x ?_ y ?_ <;>
        rw [TorusTriple.range_union_others, ← compl_eq_univ_sdiff] <;> assumption
  have hne0 : ∀ r, (TorusTriple.regionSet r).Nonempty := by
    have := Real.pi_pos
    intro r
    refine ⟨_, ![(⟨1, 1⟩ : ℂ), ⟨Real.pi, Real.pi⟩,
      ⟨2 * Real.pi - 1, 2 * Real.pi - 1⟩] r, ?_, rfl⟩
    have := Real.pi_gt_three
    fin_cases r <;> norm_num [TorusTriple.piece] <;> repeat' constructor
    all_goals linarith
  obtain ⟨p₀, h₀⟩ := hne0 0
  obtain ⟨p₂, h₂⟩ := hne0 2
  have h1 : φ TorusTriple.basepoint = 0 := (hper 0).2.1 _ ⟨0, rfl⟩
  have hrel := TorusTriple.crossing_relation (hper 1) h₀ TorusTriple.basepoint_mem h₂
  have hoff : ∀ {r x}, x ∈ TorusTriple.regionSet r →
      x ∉ (⋃ i, ⋃ c, range (TorusTriple.diagram.curve i c)) := fun {r x} h =>
    (hU x).2 (TorusTriple.regionSet_subset r h)
  obtain ⟨r, hr⟩ := TorusTriple.exists_mem_regionSet ((hU p).1 hp)
  have hpr : ∀ {q}, q ∈ TorusTriple.regionSet r → φ q = φ p :=
    fun hq => TorusTriple.eq_of_mem_regionSet hconst hr hq
  fin_cases r
  · have := hpr h₀
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨p₂, hoff h₂, by omega⟩, p₀, hoff h₀, by omega⟩
    · exact ⟨⟨p₀, hoff h₀, by omega⟩, p₂, hoff h₂, by omega⟩
  · exact absurd ((hpr TorusTriple.basepoint_mem).symm.trans h1) hne
  · have := hpr h₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨p₀, hoff h₀, by omega⟩, p₂, hoff h₂, by omega⟩
    · exact ⟨⟨p₂, hoff h₂, by omega⟩, p₀, hoff h₀, by omega⟩

/-! ### The sphere -/

/-- The inner side of a round circle. -/
noncomputable def innerIndicator (m : ℂ) (R : ℝ) : OnePoint ℂ → ℤ :=
  (SphereMulti.inner m R).indicator fun _ => 1

/-- The indicator of the inner side is constant on the pieces of the sphere off a set that
contains the circle. -/
theorem innerIndicator_eq {m : ℂ} {R : ℝ} (hR : 0 < R) {C : Set (OnePoint ℂ)}
    (hC : range (FourCircles.roundCurve m R) ⊆ C) {x y : OnePoint ℂ}
    (hy : y ∈ connectedComponentIn (univ \ C) x) :
    innerIndicator m R y = innerIndicator m R x := by
  have hi : IsOpen (SphereMulti.inner m R) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have ho : IsOpen (SphereMulti.outer m R) :=
    ((isCompact_closedBall m R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hd : Disjoint (SphereMulti.inner m R) (SphereMulti.outer m R) :=
    disjoint_left.2 fun z hz hz' => hz' (image_mono Metric.ball_subset_closedBall hz)
  have hsub : connectedComponentIn (univ \ C) x ⊆
      SphereMulti.inner m R ∪ SphereMulti.outer m R :=
    SphereMulti.inner_union_outer m hR ▸
      (connectedComponentIn_subset _ _).trans fun z hz h => hz.2 (hC h)
  have hx : x ∈ connectedComponentIn (univ \ C) x := by
    refine mem_connectedComponentIn ?_
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hy
    exact hy
  have hpre := isPreconnected_connectedComponentIn (F := univ \ C) (x := x)
  rcases hsub hx with h | h
  · have hs := hpre.subset_left_of_subset_union hi ho hd hsub ⟨x, hx, h⟩
    rw [innerIndicator, indicator_of_mem (hs hy), indicator_of_mem h]
  · have hs := hpre.subset_left_of_subset_union ho hi hd.symm (by rwa [union_comm]) ⟨x, hx, h⟩
    rw [innerIndicator, indicator_of_notMem fun h' => disjoint_left.1 hd h' (hs hy),
      indicator_of_notMem fun h' => disjoint_left.1 hd h' h]

/-- A function constant on the pieces of the sphere cut along one circle is periodic for any
family against the others. -/
theorem isPeriodicDomain_innerIndicator {m : ℂ} {R : ℝ} (hR : 0 < R) (e : ℤ)
    {X Y : Set (OnePoint ℂ)}
    (h : range (FourCircles.roundCurve m R) ⊆ X ∨ range (FourCircles.roundCurve m R) ⊆ Y) :
    IsPeriodicDomain univ X Y ∅ fun x => e * innerIndicator m R x := by
  rcases h with h | h
  · exact isPeriodicDomain_of_forall_lower_component
      (fun x _ y hy => congrArg (e * ·) (innerIndicator_eq hR h hy))
      fun y hy => absurd hy (notMem_empty y)
  · exact isPeriodicDomain_of_forall_upper_component
      (fun x _ y hy => congrArg (e * ·) (innerIndicator_eq hR h hy))
      fun y hy => absurd hy (notMem_empty y)

/-- The sets of the circles of the quadruple. -/
theorem circleSet_quadruple (i : Fin 4) :
    circleSet (SphereMulti.quadruple.curve i) = range (FourCircles.curve i) :=
  SphereMulti.iUnion_range_const _

/-- A point of the sphere off all the great circles. -/
theorem coe_notMem_quadruple {v : ℂ} :
    (v : OnePoint ℂ) ∉ (⋃ i, ⋃ c, range (SphereMulti.quadruple.curve i c)) ↔
      ∀ i, FourCircles.side i v ≠ 0 := by
  change (v : OnePoint ℂ) ∉ (⋃ i : Fin 4, ⋃ _ : Fin 1, range (FourCircles.curve i)) ↔ _
  simp [FourCircles.range_curve, FourCircles.circle, OnePoint.coe_injective.mem_set_image]

/-- Example. The quadruple is admissible: a multi-periodic domain without negative coefficient
is zero. -/
theorem isAdmissible_quadruple : SphereMulti.quadruple.IsAdmissible := by
  have hset : (⋃ i, ⋃ c, range (SphereMulti.quadruple.curve i c)) = ⋃ i, FourCircles.circle i :=
    iUnion_congr fun i => (circleSet_quadruple i).trans (FourCircles.range_curve i)
  have key : ∀ φ, SphereMulti.quadruple.IsMultiPeriodicDomain φ →
      (∀ x ∉ ⋃ i, FourCircles.circle i, 0 ≤ φ x) → ∀ x ∉ ⋃ i, FourCircles.circle i, φ x = 0 := by
    intro φ hφ h0
    refine FourCircles.eq_zero_of_nonneg (b := range SphereMulti.basepoint) (fun i => ?_)
      ((hφ 0).2.1 _ ⟨(0 : Fin 2), rfl⟩) ((hφ 0).2.1 _ ⟨(1 : Fin 2), rfl⟩) h0
    have h : IsPeriodicDomain univ (circleSet (SphereMulti.quadruple.curve i))
        (⋃ j ∈ {j | j ≠ i}, circleSet (SphereMulti.quadruple.curve j))
        (range SphereMulti.quadruple.w) φ := hφ i
    simp only [circleSet_quadruple, FourCircles.range_curve] at h
    exact h
  intro φ hφ hne
  rw [hset] at hne ⊢
  obtain ⟨p, hp, hne⟩ := hne
  constructor
  · by_contra h
    exact hne (neg_eq_zero.1 (key _ (neg_isMultiPeriodicDomain _ hφ)
      (fun x hx => neg_nonneg.2 (not_lt.1 fun hlt => h ⟨x, hx, hlt⟩)) p hp))
  · by_contra h
    exact hne (key φ hφ (fun x hx => not_lt.1 fun hlt => h ⟨x, hx, hlt⟩) p hp)

/-- The difference of the inner sides of the first two great circles. -/
noncomputable def doublyPeriodic : OnePoint ℂ → ℤ := fun x =>
  1 * innerIndicator (-FourCircles.dir 0) (Real.sqrt 2) x +
    -1 * innerIndicator (-FourCircles.dir 1) (Real.sqrt 2) x

/-- Example. The quadruple has a doubly periodic domain, of the first two families, with both
signs: so multi-periodic domains need not vanish, and may use only some of the families. -/
theorem doublyPeriodic_spec :
    IsPeriodicDomain univ (circleSet (SphereMulti.quadruple.curve 0))
      (circleSet (SphereMulti.quadruple.curve 1)) (range SphereMulti.quadruple.w) doublyPeriodic ∧
      SphereMulti.quadruple.IsMultiPeriodicDomain doublyPeriodic ∧
      doublyPeriodic (((-6 / 5 : ℝ) : ℂ) : OnePoint ℂ) = 1 ∧
      (((-6 / 5 : ℝ) : ℂ) : OnePoint ℂ) ∉
        (⋃ i, ⋃ c, range (SphereMulti.quadruple.curve i c)) := by
  have h : IsPeriodicDomain univ (circleSet (SphereMulti.quadruple.curve 0))
      (circleSet (SphereMulti.quadruple.curve 1)) (range SphereMulti.quadruple.w)
      doublyPeriodic := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    refine IsPeriodicDomain.add (isPeriodicDomain_innerIndicator h2 1 (.inl ?_))
      (isPeriodicDomain_innerIndicator h2 (-1) (.inr ?_)) ?_
    · rw [circleSet_quadruple]
      rfl
    · rw [circleSet_quadruple]
      rfl
    · have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt zero_le_one]; norm_num
      rintro _ ⟨m, rfl⟩
      change Fin 2 at m
      change 1 * innerIndicator _ _ (SphereMulti.basepoint m) +
        -1 * innerIndicator _ _ (SphereMulti.basepoint m) = 0
      fin_cases m
      · have hin : ∀ k, ((0 : ℂ) : OnePoint ℂ) ∈
            SphereMulti.inner (-FourCircles.dir k) (Real.sqrt 2) := fun k => by
          simp only [SphereMulti.inner, OnePoint.coe_injective.mem_set_image, Metric.mem_ball]
          rw [dist_comm, dist_zero_right]
          exact SphereMulti.norm_dir_lt k
        simp [innerIndicator, SphereMulti.basepoint, indicator_of_mem (hin _)]
      · simp [innerIndicator, SphereMulti.basepoint, SphereMulti.inner]
  refine ⟨h, isMultiPeriodicDomain_of_pair _ (show (0 : Fin 4) ≠ 1 by decide) h, ?_,
    coe_notMem_quadruple.2 fun i => ?_⟩
  · have hs : ∀ k, ((-6 / 5 : ℝ) : ℂ) ∈ Metric.ball (-FourCircles.dir k) (Real.sqrt 2) ↔
        FourCircles.side k ((-6 / 5 : ℝ) : ℂ) < 0 := fun k => by
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, Complex.norm_def,
        Real.sqrt_lt_sqrt_iff (Complex.normSq_nonneg _), FourCircles.side_eq, sub_neg]
    have a : ((-6 / 5 : ℝ) : ℂ) ∈ Metric.ball (-FourCircles.dir 0) (Real.sqrt 2) :=
      (hs 0).2 (by norm_num [FourCircles.side, FourCircles.dir, Complex.normSq_apply])
    have b : ((-6 / 5 : ℝ) : ℂ) ∉ Metric.ball (-FourCircles.dir 1) (Real.sqrt 2) := fun h =>
      absurd ((hs 1).1 h) (by norm_num [FourCircles.side, FourCircles.dir, Complex.normSq_apply])
    unfold doublyPeriodic innerIndicator SphereMulti.inner
    rw [indicator_of_mem ((OnePoint.coe_injective.mem_set_image).2 a),
      indicator_of_notMem fun hm => b (OnePoint.coe_injective.mem_set_image.1 hm)]
    norm_num
  · fin_cases i <;> norm_num [FourCircles.side, FourCircles.dir, Complex.normSq_apply]

/-- The coefficients of both signs of the doubly periodic domain. -/
theorem doublyPeriodic_signs :
    (∃ p ∉ ⋃ i, ⋃ c, range (SphereMulti.quadruple.curve i c), 0 < doublyPeriodic p) ∧
      ∃ p ∉ ⋃ i, ⋃ c, range (SphereMulti.quadruple.curve i c), doublyPeriodic p < 0 :=
  isAdmissible_quadruple _ doublyPeriodic_spec.2.1
    ⟨_, doublyPeriodic_spec.2.2.2, by rw [doublyPeriodic_spec.2.2.1]; exact one_ne_zero⟩

/-- The indicator of the annulus between the first two concentric circles. -/
noncomputable def annulus : OnePoint ℂ → ℤ := fun x =>
  1 * innerIndicator 0 (SphereMulti.radius 1) x + -1 * innerIndicator 0 (SphereMulti.radius 0) x

/-- Non-example. The concentric triple is not admissible: the annulus between two of the circles
is a non-zero multi-periodic domain without a negative coefficient. -/
theorem not_isAdmissible_concentric :
    SphereMulti.concentric.IsMultiPeriodicDomain annulus ∧
      ¬ SphereMulti.concentric.IsAdmissible := by
  have hR := SphereMulti.radius_pos
  have hc : ∀ i, circleSet (SphereMulti.concentric.curve i) =
      range (FourCircles.roundCurve 0 (SphereMulti.radius i)) := fun i =>
    SphereMulti.iUnion_range_const _
  have hv : ∀ (i : Fin 3) (v : ℂ), (innerIndicator 0 (SphereMulti.radius i) (v : OnePoint ℂ)) =
      if ‖v‖ < SphereMulti.radius i then 1 else 0 := fun i v => by
    simp [innerIndicator, indicator, SphereMulti.inner, OnePoint.coe_injective.mem_set_image]
  have hinf : ∀ i, innerIndicator 0 (SphereMulti.radius i) (OnePoint.infty : OnePoint ℂ) = 0 :=
    fun i => by simp [innerIndicator, SphereMulti.inner]
  have h : SphereMulti.concentric.IsMultiPeriodicDomain annulus := by
    refine isMultiPeriodicDomain_of_pair _ (show (1 : Fin 3) ≠ 0 by decide) (IsPeriodicDomain.add
      (isPeriodicDomain_innerIndicator (hR 1) 1 (.inl (hc 1).ge))
      (isPeriodicDomain_innerIndicator (hR 0) (-1) (.inr (hc 0).ge)) ?_)
    rintro _ ⟨m, rfl⟩
    change Fin 2 at m
    change 1 * innerIndicator _ _ (SphereMulti.basepoint m) +
      -1 * innerIndicator _ _ (SphereMulti.basepoint m) = 0
    fin_cases m <;> simp [SphereMulti.basepoint, hv, hinf, hR]
  refine ⟨h, fun had => ?_⟩
  have hout : (((3 / 2 : ℝ) : ℂ) : OnePoint ℂ) ∉
      ⋃ i, ⋃ c, range (SphereMulti.concentric.curve i c) := by
    intro hm
    obtain ⟨i, c, hi⟩ := mem_iUnion₂.1 hm
    have := (SphereMulti.mem_range_roundCurve (hR i)).1 hi
    fin_cases i <;> norm_num [SphereMulti.radius, Complex.norm_real] at this
  obtain ⟨-, x, -, hx⟩ := had _ h ⟨_, hout, by
    simp only [annulus, hv]
    norm_num [SphereMulti.radius, Complex.norm_real]⟩
  revert hx
  induction x using OnePoint.rec with
  | infty => simp [annulus, hinf]
  | coe v =>
    simp only [annulus, hv]
    split_ifs with h1 h0 <;> norm_num
    norm_num [SphereMulti.radius] at h1
    norm_num [SphereMulti.radius] at *
    linarith

/-! ### Generators and pairs -/

/-- The generators of the pair diagram are those of the two families. -/
theorem generator_pair (i j : Fin n) (h : i ≠ j) : (D.pair i j h).Generator = D.Generator i j := rfl

/-- No point lies on the tori of three families, so that there are no constant triangles. -/
theorem inter_torus_eq_empty {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    HeegaardFloer.torus (range ∘ D.curve i) ∩ HeegaardFloer.torus (range ∘ D.curve j) ∩
      HeegaardFloer.torus (range ∘ D.curve l) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨⟨p, hp, rfl⟩, q, hq, hqp⟩, r, hr, hrp⟩
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 hqp
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r (q ∘ σ)).1 hrp
  have k : Fin D.d := ⟨0, D.d_pos⟩
  refine eq_empty_iff_forall_notMem.1 (D.no_triple_point i j l hij hjl hil k (σ k) (τ k))
    (q (σ k)) ⟨⟨hp k, hq (σ k)⟩, ?_⟩
  rw [show q (σ k) = r (τ k) from congrFun hτ k]
  exact hr (τ k)

/-- The two families of a pointed diagram, in their order. -/
abbrev ofPointed (P : PointedDiagram) : MultiDiagram 2 where
  two_le := le_rfl
  genus := P.genus
  k := P.k
  d := P.d
  d_add_one := P.d_add_one
  d_pos := P.d_pos
  Surface := P.Surface
  isOfType := P.isOfType
  curve := ![P.lower, P.upper]
  w := P.w
  curve_isSmoothEmbedding i m := by
    fin_cases i
    exacts [P.lower_isSmoothEmbedding m, P.upper_isSmoothEmbedding m]
  curve_disjoint i := by
    fin_cases i
    exacts [P.lower_disjoint, P.upper_disjoint]
  transverse i j hij := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, P.transverse, Duality.crosses_symm P.transverse, absurd rfl hij]
  no_triple_point i j l hij hjl hil := by omega
  w_injective := P.w_injective
  w_notMem m i h := by
    fin_cases i
    exacts [P.w_notMem m (Or.inl h), P.w_notMem m (Or.inr h)]
  component i := by
    fin_cases i
    exacts [P.lower_component, P.upper_component]

/-- Recovery: the pair of the two families of a pointed diagram is that diagram. -/
theorem pair_ofPointed (P : PointedDiagram) : (ofPointed P).pair 0 1 (by decide) = P := rfl

/-- Exchanging the two families turns the discs round: the degree of `x` over `y` in one order is
the degree of `y` over `x` in the other. -/
theorem hasDegreeDifference_pair_swap {i j : Fin n} (h : i ≠ j) (x y : D.Generator i j) (m : ℤ) :
    (D.pair j i h.symm).HasDegreeDifference ⟨x, x.2.symm⟩ ⟨y, y.2.symm⟩ m ↔
      (D.pair i j h).HasDegreeDifference y x m := by
  set P := D.pair i j h
  constructor
  · rintro ⟨φ, μ, nw, hμ, hw, rfl⟩
    obtain ⟨ψ, rfl⟩ := (Duality.classEquiv (Tα := HeegaardFloer.torus (Set.range ∘ D.curve i))
      (Tβ := HeegaardFloer.torus (Set.range ∘ D.curve j))).surjective φ
    exact ⟨ψ, μ, nw, (Duality.hasClassMaslovIndex_classEquiv_iff SymmetricProductSpace.mk_eq_mk_iff
        P.isCurveFamily_lower P.isCurveFamily_upper P.crosses ψ μ).1 hμ,
      fun i => (Duality.hasClassMultiplicity_classEquiv_iff ψ (nw i)).1 (hw i), rfl⟩
  · rintro ⟨ψ, μ, nw, hμ, hw, rfl⟩
    exact ⟨Duality.classEquiv ψ, μ, nw,
      (Duality.hasClassMaslovIndex_classEquiv_iff SymmetricProductSpace.mk_eq_mk_iff
        P.isCurveFamily_lower P.isCurveFamily_upper P.crosses ψ μ).2 hμ,
      fun i => (Duality.hasClassMultiplicity_classEquiv_iff ψ (nw i)).2 (hw i), rfl⟩

/-- Orientation. The real and the unit circle of the sphere bound a bigon from `1` to `-1`. So `1`
lies one degree above `-1` in the pair of the two families in this order, and one degree below in
the pair in the other order. -/
theorem pair_degree (m : ℤ) :
    (∀ x y : ((ofPointed SpherePair.diagram).pair 0 1 (by decide)).Generator,
      x.1 = SpherePair.plusPoint → y.1 = SpherePair.minusPoint →
        (((ofPointed SpherePair.diagram).pair 0 1 (by decide)).HasDegreeDifference x y m ↔
          m = 1)) ∧
      ∀ x y : ((ofPointed SpherePair.diagram).pair 1 0 (by decide)).Generator,
        x.1 = SpherePair.plusPoint → y.1 = SpherePair.minusPoint →
          (((ofPointed SpherePair.diagram).pair 1 0 (by decide)).HasDegreeDifference x y m ↔
            m = -1) := by
  constructor
  · rintro ⟨_, hx⟩ ⟨_, hy⟩ rfl rfl
    refine (HatComplexSanity.hasDegreeDifference_iff SpherePair.plus SpherePair.minus m).trans ?_
    rw [SpherePair.grade_plus, SpherePair.grade_minus]
    omega
  · rintro ⟨_, hx⟩ ⟨_, hy⟩ rfl rfl
    refine (hasDegreeDifference_pair_swap (ofPointed SpherePair.diagram) (i := 0) (j := 1)
      (by decide) SpherePair.plus SpherePair.minus m).trans
        ((HatComplexSanity.hasDegreeDifference_iff SpherePair.minus SpherePair.plus m).trans ?_)
    rw [SpherePair.grade_plus, SpherePair.grade_minus]
    omega

/-- Strong admissibility passes to the pairs, as the source says of quadruples. Let `c` give the
values of the first Chern classes on the doubly periodic domains. If every sum of such domains that
is not zero, with values of sum `2 m ≥ 0`, has a coefficient greater than `m`, then so has every
periodic domain of one pair that is not zero and has the value `2 m`. -/
theorem stronglyAdmissible_pair (c : Fin n × Fin n → (D.Surface → ℤ) → ℤ)
    (h : ∀ (s : Finset (Fin n × Fin n)) (φ : Fin n × Fin n → D.Surface → ℤ),
      (∀ a ∈ s, a.1 ≠ a.2 ∧ IsPeriodicDomain univ (circleSet (D.curve a.1))
        (circleSet (D.curve a.2)) (range D.w) (φ a)) →
      (∃ p ∉ ⋃ i, circleSet (D.curve i), ∑ a ∈ s, φ a p ≠ 0) →
      ∀ m : ℕ, ∑ a ∈ s, c a (φ a) = 2 * m →
        ∃ p ∉ ⋃ i, circleSet (D.curve i), (m : ℤ) < ∑ a ∈ s, φ a p)
    {i j : Fin n} (hij : i ≠ j) {φ : D.Surface → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet (D.pair i j hij).lower)
      (circleSet (D.pair i j hij).upper) (range (D.pair i j hij).w) φ)
    (hne : ∃ p ∉ circleSet (D.pair i j hij).lower ∪ circleSet (D.pair i j hij).upper, φ p ≠ 0)
    {m : ℕ} (hm : c (i, j) φ = 2 * m) :
    ∃ p ∉ circleSet (D.pair i j hij).lower ∪ circleSet (D.pair i j hij).upper, (m : ℤ) < φ p := by
  have hsub : circleSet (D.pair i j hij).lower ∪ circleSet (D.pair i j hij).upper ⊆
      ⋃ i, circleSet (D.curve i) :=
    union_subset (subset_iUnion (fun i => circleSet (D.curve i)) i)
      (subset_iUnion (fun i => circleSet (D.curve i)) j)
  obtain ⟨p, hp, hne⟩ := hne
  obtain ⟨q, hq, hqoff⟩ := exists_off D
    ((isClosed_circleSet D i).union (isClosed_circleSet D j)).isOpen_compl hp
  rw [compl_eq_univ_sdiff] at hq
  obtain ⟨r, hr, hlt⟩ := h {(i, j)} (fun _ => φ) (by simpa using ⟨hij, hφ⟩)
    ⟨q, hqoff, by simpa [hφ.1 p ⟨trivial, hp⟩ q hq] using hne⟩ m (by simpa using hm)
  exact ⟨r, fun h => hr (hsub h), by simpa using hlt⟩

/-- Two concentric circles of the triple have no generator, though every family alone has a
torus. -/
theorem generator_concentric (i j : Fin 3) :
    IsEmpty (SphereMulti.concentric.Generator i j) ↔ i ≠ j := by
  constructor
  · rintro h rfl
    exact h.false ⟨SymmetricProductSpace.mk fun _ => FourCircles.roundCurve 0
      (SphereMulti.radius i) 1, ⟨_, fun _ => mem_range_self 1, rfl⟩,
      ⟨_, fun _ => mem_range_self 1, rfl⟩⟩
  · refine fun h => ⟨fun x => ?_⟩
    obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
    obtain rfl := HeegaardFloer.TorusModel.mk_injective (hpx.trans hqx.symm)
    obtain ⟨s, hs⟩ := hp ⟨0, one_pos⟩
    obtain ⟨t, ht⟩ := hq ⟨0, one_pos⟩
    have h1 : FourCircles.roundCurve 0 (SphereMulti.radius j) t ∈
        range (FourCircles.roundCurve 0 (SphereMulti.radius i)) := ⟨s, hs.trans ht.symm⟩
    rw [FourCircles.roundCurve, SphereMulti.mem_range_roundCurve (SphereMulti.radius_pos i)] at h1
    simp [SphereMulti.radius, dist_eq_norm, Circle.norm_coe] at h1
    norm_cast at h1
    exact h (Fin.ext (by omega))

/-- The first two great circles meet in the two generators of their pair. -/
theorem card_generator_quadruple : Nat.card (SphereMulti.quadruple.Generator 0 1) = 2 := by
  set P : Bool → SymmetricProductSpace (OnePoint ℂ) 1 := fun b =>
    SymmetricProductSpace.mk fun _ => (FourCircles.crossing 0 b : OnePoint ℂ) with hP
  have hmem : ∀ v : ℂ, FourCircles.side 0 v = 0 ∧ FourCircles.side 1 v = 0 ↔
      ∃ b, v = FourCircles.crossing 0 b := by
    refine fun v => ⟨fun ⟨h0, h1⟩ => ?_, ?_⟩
    · simp [FourCircles.side, FourCircles.dir, Complex.normSq_apply] at h0 h1
      have hre : v.re = v.im := by linarith
      have hsum : FourCircles.root true + FourCircles.root false = -1 := by
        simp [FourCircles.root]; ring
      have hprod : (v.re - FourCircles.root true) * (v.re - FourCircles.root false) = 0 := by
        nlinarith [FourCircles.root_eq true, FourCircles.root_eq false]
      rcases mul_eq_zero.1 hprod with h | h
      · exact ⟨true, by apply Complex.ext <;>
          simp [FourCircles.crossing, FourCircles.next, FourCircles.dir] <;> linarith⟩
      · exact ⟨false, by apply Complex.ext <;>
          simp [FourCircles.crossing, FourCircles.next, FourCircles.dir] <;> linarith⟩
    · rintro ⟨b, rfl⟩
      exact ⟨(FourCircles.crossing_spec 0 b).1, (FourCircles.crossing_spec 0 b).2.1⟩
  have hset : HeegaardFloer.torus (range ∘ SphereMulti.quadruple.curve 0) ∩
      HeegaardFloer.torus (range ∘ SphereMulti.quadruple.curve 1) = range P := by
    ext x
    constructor
    · rintro ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩
      obtain rfl := HeegaardFloer.TorusModel.mk_injective (hpx.trans hqx.symm)
      have hp' : p ⟨0, one_pos⟩ ∈ range (FourCircles.curve 0) := hp _
      have hq' : p ⟨0, one_pos⟩ ∈ range (FourCircles.curve 1) := hq _
      rw [FourCircles.range_curve] at hp' hq'
      obtain ⟨v, hv, hvp⟩ := hp'
      obtain ⟨v', hv', hvp'⟩ := hq'
      obtain rfl := OnePoint.coe_injective (hvp.trans hvp'.symm)
      obtain ⟨b, rfl⟩ := (hmem v).1 ⟨hv, hv'⟩
      refine ⟨b, ?_⟩
      rw [← hpx]
      exact congrArg SymmetricProductSpace.mk (funext fun k => by
        rw [Subsingleton.elim k ⟨0, one_pos⟩]; exact hvp)
    · rintro ⟨b, rfl⟩
      have h := (hmem _).2 ⟨b, rfl⟩
      exact ⟨⟨_, fun _ => show _ ∈ range (FourCircles.curve 0) by
          rw [FourCircles.range_curve]; exact ⟨_, h.1, rfl⟩, rfl⟩,
        ⟨_, fun _ => show _ ∈ range (FourCircles.curve 1) by
          rw [FourCircles.range_curve]; exact ⟨_, h.2, rfl⟩, rfl⟩⟩
  have hinj : Function.Injective P := fun b b' h => by
    have h' := congrArg Complex.re
      (OnePoint.coe_injective (congrFun (HeegaardFloer.TorusModel.mk_injective h) 0))
    simp [FourCircles.crossing, FourCircles.next, FourCircles.dir] at h'
    have ht := FourCircles.root_sign true
    have hf := FourCircles.root_sign false
    simp at ht hf
    cases b <;> cases b' <;> first
      | rfl
      | linarith
  show Nat.card ↥(HeegaardFloer.torus (range ∘ SphereMulti.quadruple.curve 0) ∩
    HeegaardFloer.torus (range ∘ SphereMulti.quadruple.curve 1)) = 2
  rw [hset]
  exact (Nat.card_range_of_injective hinj).trans (Nat.card_eq_fintype_card.trans Fintype.card_bool)

/-! ### Isotopic circles -/

section Isotopic

open CliffordFinger FloerTheory.CliffordMoves HeegaardFloer TorusSphereMaps

/-- For one circle in each family the generators are the common points of the two circles. -/
theorem card_torus_inter {S : Type*} [TopologicalSpace S] (a b : Fin 1 → Set S) :
    Nat.card ↥(HeegaardFloer.torus a ∩ HeegaardFloer.torus b) = (a 0 ∩ b 0).ncard := by
  have h : HeegaardFloer.torus a ∩ HeegaardFloer.torus b =
      (fun p : S => SymmetricProductSpace.mk fun _ : Fin 1 => p) '' (a 0 ∩ b 0) := by
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, q, hq, hqx⟩
      obtain rfl := HeegaardFloer.TorusModel.mk_injective hqx
      exact ⟨q 0, ⟨hp 0, hq 0⟩, congrArg SymmetricProductSpace.mk (funext fun k => by
        rw [Subsingleton.elim k 0])⟩
    · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
      exact ⟨⟨_, fun k => Subsingleton.elim 0 k ▸ hp, rfl⟩, _,
        fun k => Subsingleton.elim 0 k ▸ hq, rfl⟩
  rw [h]
  exact (Nat.card_image_of_injective (fun p q hpq =>
    congrFun (HeegaardFloer.TorusModel.mk_injective hpq) 0) _)

/-- The standard circles of the torus, which are a diagram of the three-sphere, and a finger move of
the second. -/
noncomputable abbrev isotopicTriple : MultiDiagram 3 :=
  AnalyticBridge.tripleOf (D := upperBase) one_pos (isSmoothEmbedding_fingerAt 1)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    (fun i j s t _ => transverse_lower_finger (i := i) (j := j) (s := s) (t := t))
    (fun i j s t h => transverse_upper_finger (i := i) (j := j) (s := s) (t := t) h)
    no_triple_point point_notMem_finger.1 fun _ hp =>
      isPreconnected_compl_fingers.1.subset_connectedComponentIn hp subset_rfl
        point_notMem_finger.1

/-- Example 8.1 of the source in genus one. The third circle is isotopic to the second one off the
basepoint. With the first circle both make diagrams of the three-sphere, which have one generator;
together they make a diagram of `S¹ × S²`, which has two. -/
theorem isotopicTriple_pairs :
    IsSmoothCircleIsotopy (range isotopicTriple.w) (isotopicTriple.curve 1)
        (isotopicTriple.curve 2) ∧
      Nat.card (isotopicTriple.pair 0 1 (by decide)).Generator = 1 ∧
      Nat.card (isotopicTriple.pair 0 2 (by decide)).Generator = 1 ∧
      Nat.card (isotopicTriple.pair 1 2 (by decide)).Generator = 2 := by
  have hw : range (fun _ : Fin 1 => point) = {point} := range_const
  have hf : ∀ q : AngleTorus, q ∈ range (finger 0) ↔ q.1 = Circle.exp (Real.pi + (q.2 : ℂ).re) :=
    fun q => by
      have h1 : ∀ u : Circle, finger 0 u = AngleTorus.mk (Circle.exp (Real.pi + (u : ℂ).re)) u :=
        fun u => by
          show AngleTorus.mk (Circle.exp (fingerHeight 1 u)) u = _
          rw [fingerHeight, one_mul]
      exact ⟨fun ⟨u, hu⟩ => by rw [← hu, h1]; rfl, fun h => ⟨q.2,
        (h1 _).trans (Prod.ext h.symm rfl)⟩⟩
  have hl : ∀ q : AngleTorus, q ∈ range (lowerCircle 0) ↔ q.2 = Circle.exp Real.pi := fun q =>
    TorusCircles.mem_range_meridianCurve (i := 0)
  have hu : ∀ q : AngleTorus, q ∈ range (upperCircle 0) ↔ q.1 = Circle.exp Real.pi := fun q =>
    TorusCircles.mem_range_longitudeCurve (i := 0)
  refine ⟨hw ▸ isotopy_finger, ?_, ?_, ?_⟩
  · refine (card_torus_inter (fun i => range (lowerCircle i)) fun i => range (upperCircle i)).trans
      (ncard_eq_one.2 ⟨AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi), ?_⟩)
    ext q
    rw [mem_inter_iff, hl, hu, mem_singleton_iff]
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩
  · refine (card_torus_inter (fun i => range (lowerCircle i)) fun i => range (finger i)).trans
      (ncard_eq_one.2 ⟨AngleTorus.mk (Circle.exp (Real.pi + (Circle.exp Real.pi : ℂ).re))
        (Circle.exp Real.pi), ?_⟩)
    ext q
    rw [mem_inter_iff, hl, hf, mem_singleton_iff]
    exact ⟨fun h => Prod.ext (h.1 ▸ h.2) h.1, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  · obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = Complex.I := ⟨Circle.exp (Real.pi / 2), by
      rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]⟩
    have hc' : ((c⁻¹ : Circle) : ℂ) = -Complex.I := by rw [Circle.coe_inv, hc, Complex.inv_I]
    have key : ∀ u : Circle, Circle.exp Real.pi = Circle.exp (Real.pi + (u : ℂ).re) ↔
        u = c ∨ u = c⁻¹ := by
      intro u
      constructor
      · intro h
        have hr := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u)
        have h0 : (u : ℂ).re = 0 := by
          rw [Circle.exp_add, left_eq_mul] at h
          obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
          rw [hn, abs_mul, abs_of_pos Real.two_pi_pos] at hr
          have h1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
          have h2 : |n| < 1 := by exact_mod_cast h1
          rw [hn, Int.abs_lt_one_iff.1 h2, Int.cast_zero, zero_mul]
        have h1 : ((u : ℂ).im - 1) * ((u : ℂ).im + 1) = 0 := by
          have := Circle.normSq_coe u
          rw [Complex.normSq_apply, h0] at this
          linarith
        refine (mul_eq_zero.1 h1).imp (fun h => Circle.ext (Complex.ext ?_ ?_)) fun h =>
          Circle.ext (Complex.ext ?_ ?_)
        · rw [h0, hc, Complex.I_re]
        · rw [hc, Complex.I_im, sub_eq_zero.1 h]
        · rw [h0, hc', Complex.neg_re, Complex.I_re, neg_zero]
        · rw [hc', Complex.neg_im, Complex.I_im, eq_neg_of_add_eq_zero_left h]
      · rintro (rfl | rfl)
        · rw [hc, Complex.I_re, add_zero]
        · rw [hc', Complex.neg_re, Complex.I_re, neg_zero, add_zero]
    refine (card_torus_inter (fun i => range (upperCircle i)) fun i => range (finger i)).trans
      (ncard_eq_two.2 ⟨AngleTorus.mk (Circle.exp Real.pi) c,
        AngleTorus.mk (Circle.exp Real.pi) c⁻¹, fun h => ?_, ?_⟩)
    · have h1 := congrArg Complex.im (hc'.symm.trans
        ((congrArg (fun q : AngleTorus => (q.2 : ℂ)) h).symm.trans hc))
      norm_num at h1
    · ext q
      rw [mem_inter_iff, hu, hf, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ((key q.2).1 (h1 ▸ h2)).imp (Prod.ext h1) (Prod.ext h1)
      · rintro (rfl | rfl)
        exacts [⟨rfl, (key c).2 (Or.inl rfl)⟩, ⟨rfl, (key c⁻¹).2 (Or.inr rfl)⟩]

end Isotopic

/-! ### Data -/

/-- Data of a multi-diagram are analytic data of every pair of its families, with the same marked
points, open set and metric. -/
theorem exists_pairData (A : MultiAnalyticData D) (i j : Fin n) (h : i ≠ j) :
    ∃ B : AnalyticData (D.pair i j h), B.marked = A.marked ∧ B.nearDiagonal = A.nearDiagonal ∧
      B.metric = A.metric :=
  ⟨A.pairData i j h, rfl, rfl, rfl⟩

/-- Every multi-diagram has data, for instance the quadruple. -/
theorem nonempty_data : Nonempty (MultiAnalyticData D) ∧
    Nonempty (MultiAnalyticData SphereMulti.quadruple) :=
  ⟨D.nonempty_multiAnalyticData, SphereMulti.quadruple.nonempty_multiAnalyticData⟩

/-- Non-example. The basepoints alone do not mark every region of the quadruple, and the
complement of all the tori is the open set of no data: its closure is everything. -/
theorem marked_ne_and_nearDiagonal_ne (A : MultiAnalyticData SphereMulti.quadruple) :
    A.marked ≠ range SphereMulti.basepoint ∧
      A.nearDiagonal ≠ (⋃ i, HeegaardFloer.torus (range ∘ SphereMulti.quadruple.curve i))ᶜ := by
  refine ⟨fun hA => ?_, fun hA => ?_⟩
  · obtain ⟨-, hφ, h1, hp⟩ := doublyPeriodic_spec
    obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion _ hp
    rw [hA] at hz
    obtain ⟨m, rfl⟩ := hz
    obtain ⟨h2, h3⟩ := eq_of_mem_region SphereMulti.quadruple hφ hp hzc
    exact one_ne_zero (h1.symm.trans (h2.symm.trans (h3 m)))
  · set f : OnePoint ℂ → SymmetricProductSpace (OnePoint ℂ) 1 := fun x =>
      SymmetricProductSpace.mk fun _ => x with hf
    have hfs : Function.Surjective f := fun y => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective y
      exact ⟨p 0, congrArg SymmetricProductSpace.mk (funext fun k => by
        rw [Subsingleton.elim k 0])⟩
    have hd : Dense (f '' (⋃ i, range (FourCircles.curve i))ᶜ) :=
      hfs.denseRange.dense_image (SymmetricProductSpace.mk.continuous.comp
        (continuous_pi fun _ => continuous_id))
        (show Dense (⋃ i, range (FourCircles.curve i))ᶜ from
          (iUnion_congr fun i => circleSet_quadruple i) ▸ SphereMulti.quadruple.dense_compl_curves)
    have hsub : f '' (⋃ i, range (FourCircles.curve i))ᶜ ⊆ A.nearDiagonal := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hA]
      intro hm
      obtain ⟨i, r, hr, he⟩ := mem_iUnion.1 hm
      obtain rfl := HeegaardFloer.TorusModel.mk_injective he
      exact hx (mem_iUnion.2 ⟨i, hr ⟨0, one_pos⟩⟩)
    refine disjoint_left.1 (A.disjoint_closure 0)
      (closure_mono hsub (hd (f (FourCircles.curve 0 1))))
      ⟨fun _ => FourCircles.curve 0 1, fun _ => mem_range_self _, rfl⟩

/-! ### Generic paths -/

variable {D}

/-- What holds for a generic path of every pair holds for generic paths of all pairs at once. -/
theorem holdsForGenericPaths_of_forall (A : MultiAnalyticData D)
    {P : Fin n → Fin n → (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : ∀ i j, (hij : i < j) → (A.pairData i j hij.ne).HoldsForGenericPath (P i j)) :
    A.HoldsForGenericPaths fun J => ∀ i j, i < j → P i j (J i j) :=
  ⟨P, fun i j hij => h i j hij, fun _ hJ => hJ⟩

/-- A property of one pair holds for generic paths of the multi-diagram exactly when it holds for
a generic path of that pair. -/
theorem holdsForGenericPaths_pair_iff (A : MultiAnalyticData D) {i j : Fin n} (hij : i < j)
    (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop) :
    A.HoldsForGenericPaths (fun J => P (J i j)) ↔
      (A.pairData i j hij.ne).HoldsForGenericPath P := by
  classical
  constructor
  · rintro ⟨P', hP', hQ⟩
    have hex : ∀ a b, a < b → ∃ J, P' a b J := fun a b hab => by
      obtain ⟨J, -, -, hJ⟩ := HeegaardFloer.GenericPathSanity.exists_of_holdsForGenericPath_mk
        (U := ⊤) (hP' a b hab)
      exact ⟨J, hJ⟩
    refine HeegaardFloer.GenericPathSanity.holdsForGenericPath_mono (fun K _ hK => ?_)
      (hP' i j hij)
    have := hQ (fun a b => if a = i ∧ b = j then K else
      if hab : a < b then (hex a b hab).choose else K) fun a b hab => by
        by_cases e : a = i ∧ b = j
        · simp only [if_pos e]
          rw [e.1, e.2]
          exact hK
        · simp only [if_neg e, dif_pos hab]
          exact (hex a b hab).choose_spec
    simpa using this
  · intro h
    refine ⟨fun a b J => a = i ∧ b = j → P J, fun a b hab => ?_, fun J hJ => hJ i j hij ⟨rfl, rfl⟩⟩
    by_cases e : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := e
      exact HeegaardFloer.GenericPathSanity.holdsForGenericPath_mono (fun _ _ hP _ => hP) h
    · exact HeegaardFloer.GenericPathSanity.holdsForGenericPath_of_forall fun _ _ he =>
        absurd he e

/-- Nothing is not generic. -/
theorem not_holdsForGenericPaths_false (A : MultiAnalyticData D) :
    ¬ A.HoldsForGenericPaths fun _ => False := fun h =>
  have h01 : (⟨0, two_pos.trans_le D.two_le⟩ : Fin n) <
      ⟨1, one_lt_two.trans_le D.two_le⟩ := Nat.zero_lt_one
  HeegaardFloer.GenericPathSanity.not_holdsForGenericPath_false_mk
    ((holdsForGenericPaths_pair_iff A h01 fun _ => False).1 h)

/-! ### Existence -/

/-- Only triple points are excluded: circles of two families may meet. -/
theorem exists_circles_meet : ∃ E : MultiDiagram 4, ∃ c c',
    (range (E.curve 0 c) ∩ range (E.curve 1 c')).Nonempty := by
  obtain ⟨⟨x⟩, -⟩ := Nat.card_pos_iff.1 (card_generator_quadruple.symm ▸ two_pos)
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  obtain rfl := HeegaardFloer.TorusModel.mk_injective (hpx.trans hqx.symm)
  exact ⟨SphereMulti.quadruple, _, _, p ⟨0, one_pos⟩, hp ⟨0, one_pos⟩, hq ⟨0, one_pos⟩⟩

/-- There are quadruples: one of genus zero with two basepoints and one circle in each family. -/
theorem exists_quadruple : ∃ E : MultiDiagram 4, E.genus = 0 ∧ E.k = 2 ∧ E.d = 1 :=
  ⟨SphereMulti.quadruple, rfl, rfl, rfl⟩

/-- A multi-diagram needs two families. -/
theorem isEmpty_multiDiagram_zero : IsEmpty (MultiDiagram 0) :=
  ⟨fun E => absurd E.two_le (by decide)⟩

/-- There is an admissible quadruple with a non-zero multi-periodic domain. -/
theorem exists_isAdmissible_periodic_ne_zero : ∃ E : MultiDiagram 4, E.IsAdmissible ∧
    ∃ φ, E.IsMultiPeriodicDomain φ ∧ ∃ p ∉ ⋃ i, ⋃ c, range (E.curve i c), φ p ≠ 0 :=
  ⟨SphereMulti.quadruple, isAdmissible_quadruple, doublyPeriodic, doublyPeriodic_spec.2.1, _,
    doublyPeriodic_spec.2.2.2, by rw [doublyPeriodic_spec.2.2.1]; exact one_ne_zero⟩

/-- There is a triple whose pairs have no generators: no circle meets one of another family. -/
theorem exists_isEmpty_generator :
    ∃ E : MultiDiagram 3, ∀ i j, i ≠ j → IsEmpty (E.Generator i j) :=
  ⟨SphereMulti.concentric, fun i j h => (generator_concentric i j).2 h⟩

/-- The marked points of data see every multi-periodic domain. -/
theorem exists_periodic_ne_zero_at_marked : ∃ E : MultiDiagram 4, ∃ φ,
    E.IsMultiPeriodicDomain φ ∧ ∀ A : MultiAnalyticData E, ∃ z ∈ A.marked, φ z ≠ 0 := by
  refine ⟨SphereMulti.quadruple, doublyPeriodic, doublyPeriodic_spec.2.1, fun A => ?_⟩
  obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion _ doublyPeriodic_spec.2.2.2
  refine ⟨z, hz, ?_⟩
  rw [(eq_of_mem_region SphereMulti.quadruple doublyPeriodic_spec.2.1
    doublyPeriodic_spec.2.2.2 hzc).1, doublyPeriodic_spec.2.2.1]
  exact one_ne_zero

/-- On some quadruple with data nothing is not generic. -/
theorem exists_not_holdsForGenericPaths_false : ∃ E : MultiDiagram 4,
    ∃ A : MultiAnalyticData E, ¬ A.HoldsForGenericPaths fun _ => False :=
  ⟨SphereMulti.quadruple, (SphereMulti.quadruple.nonempty_multiAnalyticData).some,
    not_holdsForGenericPaths_false _⟩

/-- The paths of different pairs are chosen independently: that two pairs have one and the same
path, on all of the real line, does not hold for generic paths. -/
theorem not_holdsForGenericPaths_eq (A : MultiAnalyticData D) {i j : Fin n} (hij : i < j)
    (l : Fin n) :
    ¬ A.HoldsForGenericPaths fun J => J i j = J j l := by
  classical
  rintro ⟨P, hP, hQ⟩
  have hex : ∀ a b, ∃ J, a < b → P a b J := fun a b => by
    by_cases hab : a < b
    · obtain ⟨J, -, -, hJ⟩ :=
        HeegaardFloer.GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) (hP a b hab)
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hab⟩
  choose J₀ hJ₀ using hex
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      ∀ J, P i j J → J = F := ⟨J₀ j l, fun J hJ => by
    have := hQ (fun a b => if a = i ∧ b = j then J else J₀ a b) fun a b hab => by
      by_cases he : a = i ∧ b = j
      · rw [if_pos he, he.1, he.2]
        exact hJ
      · rw [if_neg he]
        exact hJ₀ a b hab
    have hne : ¬(j = i ∧ l = j) := fun h => hij.ne h.1.symm
    simpa [hne] using this⟩
  obtain ⟨J, -, -, hJ⟩ := HeegaardFloer.GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤)
    (HeegaardFloer.GenericPathSanity.holdsForGenericPath_of_univ
      (h := (A.pairData i j hij.ne).exists_isNearlySymmetric)
      (HeegaardFloer.GenericPathSanity.holdsForGenericPath_congr
      (HeegaardFloer.GenericPathSanity.holdsForGenericPath_iff_model_univ.1 (hP i j hij))))
  have key : ∀ C : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      F 2 = C := fun C => by
    have h2 := hF _ (hJ (fun s => if s ∈ Icc (0 : ℝ) 1 then J s else C)
      fun s hs => (if_pos hs).symm)
    rw [← h2]
    exact if_neg (by norm_num)
  have h1 := (key (fun _ => 0)).symm.trans (key fun _ => ContinuousLinearMap.id ℝ (Fin D.d → ℂ))
  have h2 := congrArg (fun C : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x =>
    C (SymmetricProductSpace.mk fun _ => Classical.arbitrary D.Surface) (fun _ => (1 : ℂ))
      ⟨0, D.d_pos⟩) h1
  exact zero_ne_one h2

/-- On some quadruple with data it is not generic that two pairs have the same path. -/
theorem exists_paths_independent : ∃ E : MultiDiagram 4,
    ∃ A : MultiAnalyticData E, ¬ A.HoldsForGenericPaths fun J => J 0 1 = J 1 2 :=
  ⟨SphereMulti.quadruple, (SphereMulti.quadruple.nonempty_multiAnalyticData).some,
    not_holdsForGenericPaths_eq _ (show (0 : Fin 4) < 1 by decide) 2⟩

/-! ### One basepoint -/

/-- With one basepoint every family has as many circles as the genus and leaves the surface in
one piece: they are complete sets of attaching circles. -/
theorem onePointed (E : MultiDiagram n) (hk : E.k = 1) :
    E.d = E.genus ∧ 0 < E.genus ∧ ∀ i, IsConnected (circleSet (E.curve i))ᶜ := by
  have hd := E.d_add_one
  have hpos := E.d_pos
  refine ⟨by omega, by omega, fun i => ⟨⟨E.w ⟨0, by omega⟩, E.w_notMem _ i⟩, ?_⟩⟩
  have hsub : Subsingleton (Fin E.k) := by
    rw [hk]
    infer_instance
  have h : ∀ p ∈ (circleSet (E.curve i))ᶜ,
      p ∈ connectedComponentIn (circleSet (E.curve i))ᶜ (E.w ⟨0, by omega⟩) := by
    intro p hp
    obtain ⟨m, hm, -⟩ := E.component i p hp
    rw [Subsingleton.elim (⟨0, by omega⟩ : Fin E.k) m]
    change p ∈ connectedComponentIn (⋃ c, range (E.curve i c))ᶜ (E.w m)
    rw [← connectedComponentIn_eq hm]
    exact mem_connectedComponentIn hp
  have e : connectedComponentIn (circleSet (E.curve i))ᶜ (E.w ⟨0, by omega⟩) =
      (circleSet (E.curve i))ᶜ := (connectedComponentIn_subset _ _).antisymm h
  exact e ▸ isPreconnected_connectedComponentIn

/-- Conversely `g ≥ 1` circles in each of at least two families on a surface of genus `g`, each
family leaving it connected, in general position and off one basepoint, are a multi-diagram with
that basepoint. -/
theorem exists_onePointed {n g : ℕ} (hn : 2 ≤ n) (hg : 0 < g) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] (hS : Surface.IsOfType S g 0 0)
    (c : Fin n → Fin g → Circle → S) (z : S)
    (hemb : ∀ i m, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i m))
    (hdisj : ∀ i, Pairwise fun m m' => Disjoint (range (c i m)) (range (c i m')))
    (htr : ∀ i j, i ≠ j → ∀ m m' s t, c i m s = c j m' t →
      ((starRingEnd ℂ) (HeegaardFloer.velocity (c i m) s) *
        HeegaardFloer.velocity (c j m') t).im ≠ 0)
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (c i m) ∩ range (c j m') ∩ range (c l m'') = ∅)
    (hz : ∀ i, z ∉ circleSet (c i)) (hconn : ∀ i, IsPreconnected (circleSet (c i))ᶜ) :
    ∃ E : MultiDiagram n, E.k = 1 ∧ E.genus = g ∧ E.Surface = S ∧ HEq E.curve c ∧
      HEq E.w (fun _ : Fin 1 => z) :=
  ⟨{ two_le := hn, genus := g, k := 1, d := g, d_add_one := rfl, d_pos := hg, Surface := S,
      isOfType := hS, curve := c, w := fun _ => z, curve_isSmoothEmbedding := hemb,
      curve_disjoint := hdisj, transverse := htr, no_triple_point := h3,
      w_injective := fun a b _ => Subsingleton.elim a b, w_notMem := fun _ i => hz i,
      component := fun i _ hp => ⟨0,
        (hconn i).subset_connectedComponentIn hp subset_rfl (hz i),
        fun _ _ => Subsingleton.elim _ _⟩ },
    rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

/-! ### Weak admissibility -/

/-- Multi-periodic domains can be added. -/
theorem isMultiPeriodicDomain_add {φ ψ : D.Surface → ℤ} (hφ : D.IsMultiPeriodicDomain φ)
    (hψ : D.IsMultiPeriodicDomain ψ) : D.IsMultiPeriodicDomain fun x => φ x + ψ x := fun l =>
  IsPeriodicDomain.add ⟨(hφ l).1, fun _ hy => absurd hy (notMem_empty _), (hφ l).2.2⟩
    ⟨(hψ l).1, fun _ hy => absurd hy (notMem_empty _), (hψ l).2.2⟩
    fun y hy => by rw [(hφ l).2.1 y hy, (hψ l).2.1 y hy, add_zero]

/-- A sum of doubly periodic domains of any pairs is multi-periodic. -/
theorem isMultiPeriodicDomain_sum_pairs {ι : Type*} (s : Finset ι) (a b : ι → Fin n)
    (hab : ∀ k ∈ s, a k ≠ b k) (φ : ι → D.Surface → ℤ)
    (hφ : ∀ k ∈ s, IsPeriodicDomain univ (circleSet (D.curve (a k)))
      (circleSet (D.curve (b k))) (range D.w) (φ k)) :
    D.IsMultiPeriodicDomain fun x => ∑ k ∈ s, φ k x := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro l
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact isMultiPeriodicDomain_add (isMultiPeriodicDomain_of_pair D
      (hab k (Finset.mem_insert_self _ _)) (hφ k (Finset.mem_insert_self _ _)))
      (ih (fun j hj => hab j (Finset.mem_insert_of_mem hj))
        fun j hj => hφ j (Finset.mem_insert_of_mem hj))

/-- An admissible multi-diagram is weakly admissible: every non-trivial domain that is a sum of
doubly periodic domains has coefficients of both signs. -/
theorem weaklyAdmissible_of_isAdmissible (h : D.IsAdmissible) {ι : Type*} (s : Finset ι)
    (a b : ι → Fin n) (hab : ∀ k ∈ s, a k ≠ b k) (φ : ι → D.Surface → ℤ)
    (hφ : ∀ k ∈ s, IsPeriodicDomain univ (circleSet (D.curve (a k)))
      (circleSet (D.curve (b k))) (range D.w) (φ k))
    (hne : ∃ p ∉ ⋃ i, ⋃ c, range (D.curve i c), ∑ k ∈ s, φ k p ≠ 0) :
    (∃ p ∉ ⋃ i, ⋃ c, range (D.curve i c), 0 < ∑ k ∈ s, φ k p) ∧
      ∃ p ∉ ⋃ i, ⋃ c, range (D.curve i c), ∑ k ∈ s, φ k p < 0 :=
  h _ (isMultiPeriodicDomain_sum_pairs s a b hab φ hφ) hne

/-! ### Properties of data -/

/-- The data of a multi-diagram are a Kähler structure with `j`, finitely many points off all the
circles and an open set that has the diagonal and the divisor of every basepoint, so that the
tuples with a basepoint are away from every torus. -/
theorem data_properties (A : MultiAnalyticData D) :
    A.marked.Finite ∧ (∀ i m, Disjoint A.marked (range (D.curve i m))) ∧
      IsOpen A.nearDiagonal ∧
      (∀ (p : D.Surface) (v w : ℂ),
        A.metric.inner p (Complex.I * v) (Complex.I * w) = A.metric.inner p v w) ∧
      (∀ p, ¬ Function.Injective p → SymmetricProductSpace.mk p ∈ A.nearDiagonal) ∧
      ∀ (m : Fin D.k) (p : Fin D.d → D.Surface) (l : Fin D.d), p l = D.w m →
        SymmetricProductSpace.mk p ∈ A.nearDiagonal := by
  obtain ⟨J, hJ⟩ := A.exists_isNearlySymmetric
  have i₀ : Fin n := ⟨0, two_pos.trans_le D.two_le⟩
  obtain ⟨⟨hf, -, hV, hdiag, hdiv, -, hg⟩, -⟩ := hJ i₀ i₀
  refine ⟨hf, fun i m => disjoint_left.2 fun x hx hxi => ?_, hV, hg,
    fun p hp => hdiag ⟨p, hp, rfl⟩, fun m p l hl => hdiv ⟨p, ⟨l, hl ▸ A.w_mem m⟩, rfl⟩⟩
  exact disjoint_left.1 (hJ i i).1.2.1 hx (mem_iUnion.2 ⟨m, Or.inl hxi⟩)

/-- The paths that are generic are paths of nearly symmetric structures. -/
theorem holdsForGenericPaths_isPath (A : MultiAnalyticData D) :
    A.HoldsForGenericPaths fun J => ∀ i j (h : i < j), (A.pairData i j h.ne).IsPath (J i j) :=
  ⟨fun i j J => ∀ h : i < j, (A.pairData i j h.ne).IsPath J,
    fun i j hij => HeegaardFloer.GenericPathSanity.holdsForGenericPath_of_univ
      (h := (A.pairData i j hij.ne).exists_isNearlySymmetric)
      (HeegaardFloer.GenericPathSanity.holdsForGenericPath_of_forall fun _ hJ _ => hJ),
    fun _ hJ i j h => hJ i j h h⟩


end FloerAnalysis.MultiDiagramSanity
