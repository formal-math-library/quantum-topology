/-
The model of an empty bigon or square with the corners of a domain.
-/
import Canon.Lemmas.FloerAnalysis.NICE.PolygonSides

/-!
# The model of an empty polygon

Let a function with the corners of a domain from `x` to `y` be a polygon disc with two or four
corners and no point of `x` or `y` inside.  By the defect of the domain at a crossing each corner is a point of exactly
one of the two tuples and off the corners the tuples agree.  A curve meets each tuple once, so
the ends of a side are one point of `x` and one of `y`, and the common points are outside the
polygon.

## Main results

* `FloerAnalysis.Cells.CurvePair.IsPolygonDisc.exists_bigonModel`: two corners give a bigon.
* `FloerAnalysis.Cells.CurvePair.IsPolygonDisc.exists_squareModel`: four corners give a square.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer SymmetricProductSpace
open scoped ComplexConjugate Real

namespace FloerAnalysis.Cells.CurvePair

open NICE (circlePoint arc norm_circlePoint circlePoint_ne circlePoint_add_two_pi DiscChart Corners
  IsParametrisationOf BigonModel SquareModel)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d} {f : S → ℤ} {e : ℂ → S} {x y : SymmetricProductSpace S d}

omit [RiemannSurface S] in
/-- A tuple on both tori has no repeated point. -/
theorem nodup_points {z : SymmetricProductSpace S d} (hz : z ∈ torus (P.circles false)) :
    (points z).Nodup := by
  obtain ⟨p, rfl, -, hinj⟩ := exists_lift_of_mem_torus false hz
  exact nodup_points_mk.2 hinj

omit [RiemannSurface S] in
/-- A tuple on both tori has one point on each circle. -/
theorem eq_of_mem_points_circle {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) {q r : S} (hq : q ∈ points z)
    (hr : r ∈ points z) {c : Bool} {i : Fin d} (hqi : q ∈ P.circles c i)
    (hri : r ∈ P.circles c i) : q = r := by
  have hzc : z ∈ torus (P.circles c) := by
    cases c
    exacts [hz.1, hz.2]
  obtain ⟨p, rfl, hp, -⟩ := exists_lift_of_mem_torus c hzc
  have key : ∀ {q}, q ∈ points (SymmetricProductSpace.mk p : SymmetricProductSpace S d) →
      q ∈ P.circles c i → q = p i := by
    intro q hq hqi
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
    obtain rfl : k = i := by
      by_contra hne
      exact Set.disjoint_left.1 ((P.isCurveFamily c).disjoint hne) (hp k) hqi
    rfl
  exact (key hq hqi).trans (key hr hri).symm

namespace IsPolygonDisc

/-- A corner is the image of an angle in every turn. -/
theorem exists_angle_of_isCorner (h : P.IsPolygonDisc f e) (a : ℝ) {p : P.Crossing}
    (hp : P.IsCorner f p) : ∃ t ∈ Ico a (a + 2 * π), e (circlePoint t) = p := by
  obtain ⟨j, hj, hj'⟩ := hp
  obtain ⟨ξ, hξ, he⟩ := h.image_sphere.symm ▸ (P.frontier_of_corner h.const p hj hj').1
  obtain ⟨t, ht, rfl⟩ := NICE.exists_circlePoint_eq a (mem_sphere_zero_iff_norm.1 hξ)
  exact ⟨t, ht, he⟩

/-- A corner is a point of exactly one of the tuples. -/
theorem mem_iff_of_isCorner (h : P.IsPolygonDisc f e) (hxT : x ∈ torus (P.circles false))
    (hyT : y ∈ torus (P.circles false))
    (hdef : P.HasDefect x y f) {p : P.Crossing}
    (hp : P.IsCorner f p) : (p : S) ∈ points x ↔ (p : S) ∉ points y := by
  classical
  have : Nonempty S := ⟨(p : S)⟩
  obtain ⟨j, hj, hj'⟩ := hp
  have h0 : ∀ k, k ≠ j → P.dartValue f (p, k) = 0 := fun k hk =>
    (h.zero_or_one _ (P.cornerPoint_mem_off _)).resolve_right (hj' k hk)
  have hd := hdef p
  have hne : ((points y).count (p : S) : ℤ) - (points x).count (p : S) ≠ 0 := by
    rw [← hd]
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp +decide [hj, h0]
  have hx1 := Multiset.nodup_iff_count_le_one.1 (nodup_points hxT) (p : S)
  have hy1 := Multiset.nodup_iff_count_le_one.1 (nodup_points hyT) (p : S)
  rw [← Multiset.count_pos, ← Multiset.count_eq_zero]
  omega

/-- Away from the corners the tuples agree. -/
theorem mem_iff_of_not_isCorner (h : P.IsPolygonDisc f e)
    (hdef : P.HasDefect x y f) {p : P.Crossing}
    (hp : ¬ P.IsCorner f p) : (p : S) ∈ points x ↔ (p : S) ∈ points y := by
  classical
  have : Nonempty S := ⟨(p : S)⟩
  have h01 : ∀ k, P.dartValue f (p, k) ≠ 1 → P.dartValue f (p, k) = 0 := fun k =>
    (h.zero_or_one _ (P.cornerPoint_mem_off _)).resolve_right
  have hd := hdef p
  have hsum : P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) -
      P.dartValue f (p, 2) = 0 := by
    rcases bool_shapes fun j => decide (P.dartValue f (p, j) = 1) with
      ⟨j, h1, h'⟩ | ⟨j, h1, h2, h3, h4⟩ | ⟨j, h1, h2, h3, h4⟩ | ⟨j, h1, h'⟩ | h1 | h1
    · exact absurd ⟨j, of_decide_eq_true h1, fun k hk => of_decide_eq_false (h' k hk)⟩ hp
    · have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      have e3 := h01 _ (of_decide_eq_false h3)
      have e4 := h01 _ (of_decide_eq_false h4)
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp only [zero_add, show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
          show (1 : ZMod 4) + 3 = 0 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
          show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl,
          show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl,
          show (3 : ZMod 4) + 3 = 2 from rfl] at e1 e2 e3 e4 <;> omega
    · exfalso
      have hcl : ∀ k, (p : S) ∈ closure (P.quarter (p, k)) := fun k => by
        have := P.axis_mem_closure_quarter p k k (Or.inl rfl) le_rfl one_pos
        rwa [Complex.ofReal_zero, zero_mul, (P.frame p).symm_zero] at this
      have hK : (p : S) ∈ P.polygonSet f := closure_mono (fun r hr =>
        (⟨P.quarter_subset_off _ hr, (P.eq_dartValue_of_mem_quarter h.const hr).trans
          (of_decide_eq_true h1)⟩ : r ∈ P.off ∧ f r = 1)) (hcl j)
      have hni : (p : S) ∉ interior (P.polygonSet f) :=
        P.notMem_interior_of_mem_closure h.const (closure_mono (fun r hr =>
          (⟨P.quarter_subset_off _ hr, (P.eq_dartValue_of_mem_quarter h.const hr).trans_ne
            (of_decide_eq_false h2)⟩ : r ∈ P.off ∧ f r ≠ 1)) (hcl (j + 1)))
      obtain ⟨ξ, hξ, he⟩ : (p : S) ∈ e '' sphere 0 1 := by
        rw [h.image_sphere]
        exact ⟨subset_closure hK, hni⟩
      exact h.not_hasOppositeQuarters hξ p he ⟨j, of_decide_eq_true h1, of_decide_eq_false h2,
        of_decide_eq_true h3, of_decide_eq_false h4⟩
    · exact absurd ⟨j, of_decide_eq_false h1, fun k hk => of_decide_eq_true (h' k hk)⟩
        (h.no_three p)
    · simp [fun k => of_decide_eq_true (h1 k)]
    · simp [fun k => h01 k (of_decide_eq_false (h1 k))]
  rw [hsum] at hd
  rw [← Multiset.count_pos, ← Multiset.count_pos]
  omega

/-- The points of a tuple in the polygon are corners. -/
theorem isCorner_of_mem_points (h : P.IsPolygonDisc f e)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hdef : P.HasDefect x y f)
    (hne : ∀ q, q ∈ points x ∨ q ∈ points y → q ∉ interior (P.polygonSet f))
    (hex : ∃ p, P.IsCorner f p) {p : P.Crossing} (hp : (p : S) ∈ points x ∨ (p : S) ∈ points y)
    (hK : (p : S) ∈ P.polygonSet f) : P.IsCorner f p := by
  by_contra hnc
  obtain ⟨ξ, hξ, he⟩ : (p : S) ∈ e '' sphere 0 1 := by
    rw [h.image_sphere]
    exact ⟨subset_closure hK, hne _ hp⟩
  obtain ⟨t, -, rfl⟩ := NICE.exists_circlePoint_eq 0 (mem_sphere_zero_iff_norm.1 hξ)
  obtain ⟨p₀, hp₀⟩ := hex
  obtain ⟨s₀, hs₀, he₀⟩ := h.exists_angle_of_isCorner t hp₀
  have hnt : ¬ P.IsCornerAt f e t := by
    rintro ⟨q, hq, hqe⟩
    exact hnc (Subtype.ext (he.symm.trans hqe) ▸ hq)
  set T : Set ℝ := {s | s ∈ Icc t s₀ ∧ P.IsCornerAt f e s}
  have hclosed : IsClosed T := by
    have hfin : {q : S | ∃ q' : P.Crossing, P.IsCorner f q' ∧ q = (q' : S)}.Finite :=
      P.finite_crossings_set.subset fun q ⟨q', _, hq⟩ => hq ▸ q'.2
    exact isClosed_Icc.inter (hfin.isClosed.preimage h.continuous_circle)
  obtain ⟨s, ⟨hs, hsc⟩, hleast⟩ := (isCompact_Icc.of_isClosed_subset hclosed
    fun s hs => hs.1).exists_isLeast ⟨s₀, ⟨hs₀.1, le_rfl⟩, p₀, hp₀, he₀⟩
  have hts : t < s := lt_of_le_of_ne hs.1 fun heq => hnt (heq ▸ hsc)
  obtain ⟨c, i, hside⟩ := h.exists_side hts fun u hu huc =>
    hu.2.not_ge (hleast ⟨⟨hu.1.le, hu.2.le.trans hs.2⟩, huc⟩)
  obtain ⟨q, hq, hqe⟩ := hsc
  have hqi : (q : S) ∈ P.circles c i := hqe ▸ hside _ ⟨s, right_mem_Icc.2 hts.le, rfl⟩
  have hpi : (p : S) ∈ P.circles c i := he ▸ hside _ ⟨t, left_mem_Icc.2 hts.le, rfl⟩
  have hboth := h.mem_iff_of_not_isCorner hdef hnc
  have hone := h.mem_iff_of_isCorner hxT.1 hyT.1 hdef hq
  have hpq : (p : S) ≠ q := fun heq => hnc (Subtype.ext heq ▸ hq)
  by_cases hqx : (q : S) ∈ points x
  · exact hpq (eq_of_mem_points_circle hxT (hp.elim id hboth.2) hqx hpi hqi)
  · refine hpq (eq_of_mem_points_circle hyT (hp.elim hboth.1 id) ?_ hpi hqi)
    by_contra hqy
    exact hqx (hone.2 hqy)

/-- The angles of the corners in a turn, in increasing order. -/
theorem exists_angles (h : P.IsPolygonDisc f e) {m : ℕ}
    (hm : {p : P.Crossing | P.IsCorner f p}.ncard = m) (a : ℝ) :
    ∃ θ : Fin m → ℝ, StrictMono θ ∧
      range θ = {t | t ∈ Ico a (a + 2 * π) ∧ P.IsCornerAt f e t} := by
  classical
  set Z := {t | t ∈ Ico a (a + 2 * π) ∧ P.IsCornerAt f e t}
  have hinj : InjOn (fun t => e (circlePoint t)) Z := fun s hs t ht heq => by
    have hn : ∀ u, circlePoint u ∈ closedBall (0 : ℂ) 1 := fun u =>
      mem_closedBall_zero_iff.2 (norm_circlePoint u).le
    have hcp := h.injOn (hn s) (hn t) heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact circlePoint_ne hlt (by linarith [hs.1.1, ht.1.2]) hcp
    · exact circlePoint_ne hgt (by linarith [ht.1.1, hs.1.2]) hcp.symm
  have himg : (fun t => e (circlePoint t)) '' Z =
      Subtype.val '' {p : P.Crossing | P.IsCorner f p} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ⟨-, p, hp, he⟩, rfl⟩
      exact ⟨p, hp, he.symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨t, ht, he⟩ := h.exists_angle_of_isCorner a hp
      exact ⟨t, ⟨ht, p, hp, he⟩, he⟩
  have hfin : Z.Finite := Finite.of_finite_image
    (himg ▸ (Set.toFinite _).image Subtype.val) hinj
  have hcard : hfin.toFinset.card = m := by
    rw [← ncard_eq_toFinset_card Z hfin, ← hinj.ncard_image, himg,
      ncard_image_of_injective _ Subtype.val_injective, hm]
  exact ⟨hfin.toFinset.orderEmbOfFin hcard, OrderEmbedding.strictMono _, by
    rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]⟩

/-- **A side with both its ends**: one curve, open in it, with one end in each tuple. -/
theorem exists_side_ends (h : P.IsPolygonDisc f e)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hdef : P.HasDefect x y f) {A B : ℝ} (hAB : A < B)
    (hlt : B < A + 2 * π) (hA : P.IsCornerAt f e A) (hB : P.IsCornerAt f e B)
    (hno : ∀ t ∈ Ioo A B, ¬ P.IsCornerAt f e t) :
    ∃ c i, (∀ ζ ∈ arc A B, e ζ ∈ P.circles c i) ∧
      (∀ ζ ∈ arc A B, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ, e ξ ∈ P.circles c i → ξ ∈ arc A B) ∧
      (e (circlePoint A) ∈ points x ↔ e (circlePoint B) ∈ points y) ∧
      (e (circlePoint A) ∈ points y ↔ e (circlePoint B) ∈ points x) := by
  obtain ⟨c, i, hside⟩ := h.exists_side hAB hno
  refine ⟨c, i, hside, h.side_open hAB hA hB hno hside, ?_⟩
  have hn : ∀ u, circlePoint u ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (norm_circlePoint u).le
  have hne : e (circlePoint A) ≠ e (circlePoint B) := fun heq =>
    circlePoint_ne hAB hlt (h.injOn (hn A) (hn B) heq)
  have key : ∀ {z : SymmetricProductSpace S d}, z ∈ torus (P.circles false) ∩ torus (P.circles true)
      → e (circlePoint A) ∈ points z → e (circlePoint B) ∉ points z := fun hz h1 h2 =>
    hne (eq_of_mem_points_circle hz h1 h2 (hside _ ⟨A, left_mem_Icc.2 hAB.le, rfl⟩)
      (hside _ ⟨B, right_mem_Icc.2 hAB.le, rfl⟩))
  obtain ⟨p, hp, hpe⟩ := hA
  obtain ⟨q, hq, hqe⟩ := hB
  have h1 := h.mem_iff_of_isCorner hxT.1 hyT.1 hdef hp
  have h2 := h.mem_iff_of_isCorner hxT.1 hyT.1 hdef hq
  have h3 := key hxT
  have h4 := key hyT
  rw [← hpe] at h1
  rw [← hqe] at h2
  tauto

/-- The conjugate of a point of the circle. -/
theorem conj_circlePoint (t : ℝ) : conj (circlePoint t) = circlePoint (-t) := by
  rw [circlePoint, circlePoint, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul_comm]

/-- Some parametrisation starts at a point of `x` along the first family. -/
theorem exists_start (h : P.IsPolygonDisc f e)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hdef : P.HasDefect x y f) {m : ℕ} (hm2 : 2 ≤ m)
    (hm : {p : P.Crossing | P.IsCorner f p}.ncard = m) :
    ∃ (e' : ℂ → S) (t₀ : ℝ), P.IsPolygonDisc f e' ∧ P.IsCornerAt f e' t₀ ∧
      e' (circlePoint t₀) ∈ points x ∧
      ∃ B > t₀, ∀ ζ ∈ arc t₀ B, e' ζ ∈ P.union false := by
  obtain ⟨θ, hθ, hrange⟩ := h.exists_angles hm 0
  have hmem : ∀ k, θ k ∈ Ico (0 : ℝ) (0 + 2 * π) ∧ P.IsCornerAt f e (θ k) := fun k => by
    have hk : θ k ∈ range θ := mem_range_self k
    rwa [hrange] at hk
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have h01 : (0 : Fin (m + 2)) < 1 := by simp
  obtain ⟨-, -, -, -, hxy, -⟩ := h.exists_side_ends hxT hyT hdef (hθ h01)
    (by linarith [(hmem 0).1.1, (hmem 1).1.2]) (hmem 0).2 (hmem 1).2 fun t ht htc => by
      obtain ⟨k, rfl⟩ : t ∈ range θ := hrange ▸ ⟨⟨by linarith [(hmem 0).1.1, ht.1],
        by linarith [(hmem 1).1.2, ht.2]⟩, htc⟩
      have k0 : (0 : Fin (m + 2)) < k := hθ.lt_iff_lt.1 ht.1
      have k1 : k < 1 := hθ.lt_iff_lt.1 ht.2
      rw [Fin.lt_def] at k0 k1
      simp only [Fin.val_zero, Fin.val_one] at k0 k1
      omega
  obtain ⟨t₀, ht₀, hx₀⟩ : ∃ t₀, P.IsCornerAt f e t₀ ∧ e (circlePoint t₀) ∈ points x := by
    by_cases hx : e (circlePoint (θ 0)) ∈ points x
    · exact ⟨_, (hmem 0).2, hx⟩
    · obtain ⟨q, hq, hqe⟩ := (hmem 1).2
      refine ⟨_, (hmem 1).2, ?_⟩
      rw [hqe, h.mem_iff_of_isCorner hxT.1 hyT.1 hdef hq, ← hqe]
      exact mt hxy.2 hx
  obtain ⟨B, hB, c, i, hc⟩ := h.exists_side_after t₀
  cases c
  · exact ⟨e, t₀, h, ht₀, hx₀, B, hB, fun ζ hζ => mem_union_of_mem_circles (hc ζ hζ)⟩
  obtain ⟨A, hA, c', i', hc'⟩ := h.exists_side_before t₀
  have hcc := h.family_ne hA hB ht₀ (fun ζ hζ => mem_union_of_mem_circles (hc' ζ hζ))
    fun ζ hζ => mem_union_of_mem_circles (hc ζ hζ)
  obtain rfl : c' = false := by simpa using hcc
  obtain ⟨p, hp, hpe⟩ := ht₀
  refine ⟨fun z => e (conj z), -t₀, h.comp_conj, ⟨p, hp, ?_⟩, ?_, -A, neg_lt_neg hA, ?_⟩
  · simp only [conj_circlePoint, neg_neg, hpe]
  · simpa only [conj_circlePoint, neg_neg] using hx₀
  · rintro _ ⟨s, hs, rfl⟩
    simp only [conj_circlePoint]
    exact mem_union_of_mem_circles (hc' _ ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩)

/-- The coefficient on the open disc is one. -/
theorem eq_one_of_mem_image_ball (h : P.IsPolygonDisc f e) {q : S} (hq : q ∈ P.off)
    (hqe : q ∈ e '' ball 0 1) : f q = 1 := by
  by_contra hne
  obtain ⟨ξ, hξ, rfl⟩ := hqe
  exact P.notMem_polygonSet h.const hq hne (interior_subset (h.mem_interior hξ))

/-- The coefficient off the closed disc is zero. -/
theorem eq_zero_of_notMem_image (h : P.IsPolygonDisc f e) {q : S} (hq : q ∈ P.off)
    (hqe : q ∉ e '' closedBall 0 1) : f q = 0 :=
  (h.zero_or_one q hq).resolve_right fun h1 =>
    hqe (h.image_closedBall ▸ interior_subset (P.mem_interior_polygonSet h.const hq h1))

/-- The corners are in the polygon. -/
theorem mem_polygonSet_of_isCornerAt (h : P.IsPolygonDisc f e) (t : ℝ) :
    e (circlePoint t) ∈ P.polygonSet f :=
  h.image_closedBall ▸ mem_image_of_mem e (mem_closedBall_zero_iff.2 (norm_circlePoint t).le)

open Classical in
/-- The points of the two tuples outside the polygon agree. -/
theorem filter_points_eq (h : P.IsPolygonDisc f e)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hdef : P.HasDefect x y f) :
    (points y).filter (· ∉ P.polygonSet f) = (points x).filter (· ∉ P.polygonSet f) := by
  refine (Multiset.Nodup.ext ((nodup_points hyT.1).filter _) ((nodup_points hxT.1).filter _)).2
    fun q => ?_
  simp only [Multiset.mem_filter]
  refine and_congr_left fun hq => ?_
  by_cases hqc : q ∈ P.crossings
  · refine (h.mem_iff_of_not_isCorner hdef (p := ⟨q, hqc⟩) ?_).symm
    rintro ⟨j, hj, hj'⟩
    exact hq (isClosed_closure.frontier_subset (P.frontier_of_corner h.const ⟨q, hqc⟩ hj hj').1)
  · exact iff_of_false (fun hm => hqc (mem_crossings_of_mem_points hyT hm))
      fun hm => hqc (mem_crossings_of_mem_points hxT hm)

open Classical in
/-- **The points of a tuple**: its corners and the points outside the polygon. -/
theorem points_eq (h : P.IsPolygonDisc f e)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hdef : P.HasDefect x y f)
    (hne : ∀ q, q ∈ points x ∨ q ∈ points y → q ∉ interior (P.polygonSet f))
    (hex : ∃ p, P.IsCorner f p) {z : SymmetricProductSpace S d} (hz : z = x ∨ z = y)
    (hzT : z ∈ torus (P.circles false) ∩ torus (P.circles true)) {L : List S} (hL : L.Nodup)
    (hLK : ∀ q ∈ L, q ∈ P.polygonSet f)
    (hiff : ∀ p : P.Crossing, P.IsCorner f p → ((p : S) ∈ points z ↔ (p : S) ∈ L))
    (hLc : ∀ q ∈ L, ∃ p : P.Crossing, P.IsCorner f p ∧ q = p) :
    points z = (L : Multiset S) + (points z).filter (· ∉ P.polygonSet f) := by
  have hn := nodup_points hzT.1
  refine (hn.ext ?_).2 fun q => ?_
  · refine Multiset.nodup_add.2 ⟨hL, hn.filter _, ?_⟩
    exact Multiset.disjoint_left.2 fun hq hq' => (Multiset.mem_filter.1 hq').2 (hLK _ hq)
  simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.mem_filter]
  refine ⟨fun hq => ?_, fun hq => hq.elim (fun hqL => ?_) And.left⟩
  · by_cases hK : q ∈ P.polygonSet f
    · obtain ⟨p, rfl⟩ : ∃ p : P.Crossing, (p : S) = q :=
        ⟨⟨q, mem_crossings_of_mem_points hzT hq⟩, rfl⟩
      refine Or.inl ((hiff p (h.isCorner_of_mem_points hxT hyT hdef hne hex ?_ hK)).1 hq)
      rcases hz with rfl | rfl
      exacts [Or.inl hq, Or.inr hq]
    · exact Or.inr ⟨hq, hK⟩
  · obtain ⟨p, hp, rfl⟩ := hLc q hqL
    exact (hiff p hp).2 hqL

/-- **A bigon.** A polygon disc with two corners with the corners of a domain, without a point of
the tuples inside, gives a bigon model in every chart of it. -/
theorem exists_bigonModel [Nonempty S] (h : P.IsPolygonDisc f e) {C : DiscChart S}
    (hp : IsParametrisationOf C e) (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hdef : P.HasDefect x y f)
    (hne : ∀ q, q ∈ points x ∨ q ∈ points y → q ∉ interior (P.polygonSet f))
    (hm : {p : P.Crossing | P.IsCorner f p}.ncard = 2) :
    ∃ M : BigonModel (P.circles false) (P.circles true) x y, M.chart = C := by
  classical
  obtain ⟨e, t₀, h', ht₀, hx₀, B₀, hB₀, hB₀'⟩ := h.exists_start hxT hyT hdef le_rfl hm
  replace hp : IsParametrisationOf C e :=
    ⟨h'.continuousOn, h'.injOn,
      hp.image_closedBall.trans (h.image_closedBall.trans h'.image_closedBall.symm),
      hp.image_sphere.trans (h.image_sphere.trans h'.image_sphere.symm)⟩
  clear h
  have hπ := Real.pi_pos
  obtain ⟨θ, hθ, hrange⟩ := h'.exists_angles hm t₀
  have hmem : ∀ k, θ k ∈ Ico t₀ (t₀ + 2 * π) ∧ P.IsCornerAt f e (θ k) := fun k => by
    have hk : θ k ∈ range θ := mem_range_self k
    rwa [hrange] at hk
  obtain ⟨k, hk⟩ : t₀ ∈ range θ := hrange ▸ ⟨left_mem_Ico.2 (by linarith), ht₀⟩
  have h00 : θ 0 = t₀ := le_antisymm (hk ▸ hθ.monotone (Fin.zero_le k)) (hmem 0).1.1
  set t₁ := θ 1
  have h01 : t₀ < t₁ := h00 ▸ hθ (by decide)
  have h10 : t₁ < t₀ + 2 * π := (hmem 1).1.2
  have hall : ∀ t ∈ Ico t₀ (t₀ + 2 * π), P.IsCornerAt f e t → t = t₀ ∨ t = t₁ := fun t ht htc => by
    obtain ⟨l, rfl⟩ : t ∈ range θ := hrange ▸ ⟨ht, htc⟩
    match l with
    | 0 => exact Or.inl h00
    | 1 => exact Or.inr rfl
  have hper : P.IsCornerAt f e (t₀ + 2 * π) := by
    simpa only [IsCornerAt, circlePoint_add_two_pi] using ht₀
  obtain ⟨c, i, hi, hi', hxy, -⟩ := h'.exists_side_ends hxT hyT hdef h01 h10 ht₀ (hmem 1).2
    fun t ht htc => by
      rcases hall t ⟨ht.1.le, ht.2.trans h10⟩ htc with rfl | rfl
      exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
  obtain ⟨c', j, hj, hj', -, -⟩ := h'.exists_side_ends hxT hyT hdef h10
    (by linarith) (hmem 1).2 hper fun t ht htc => by
      rcases hall t ⟨(h01.trans ht.1).le, ht.2⟩ htc with rfl | rfl
      exacts [h01.not_gt ht.1, lt_irrefl _ ht.1]
  obtain ⟨A, hA, cA, iA, hA'⟩ := h'.exists_side_before t₀
  have hcA := fun ζ hζ => mem_union_of_mem_circles (hA' ζ hζ)
  obtain rfl : c = false := (h'.family_ne hA h01 ht₀ hcA
    fun ζ hζ => mem_union_of_mem_circles (hi ζ hζ)).trans
      (h'.family_ne hA hB₀ ht₀ hcA hB₀').symm
  obtain rfl : c' = true := h'.family_ne h01 h10 (hmem 1).2
    (fun ζ hζ => mem_union_of_mem_circles (hi ζ hζ)) fun ζ hζ => mem_union_of_mem_circles (hj ζ hζ)
  have hy₁ : e (circlePoint t₁) ∈ points y := hxy.1 hx₀
  have hex : ∃ p, P.IsCorner f p := by
    obtain ⟨p, hp, -⟩ := ht₀
    exact ⟨p, hp⟩
  have hcorner : ∀ p : P.Crossing, P.IsCorner f p →
      (p : S) = e (circlePoint t₀) ∨ (p : S) = e (circlePoint t₁) := fun p hp => by
    obtain ⟨t, ht, he⟩ := h'.exists_angle_of_isCorner t₀ hp
    rcases hall t ht ⟨p, hp, he⟩ with rfl | rfl
    exacts [Or.inl he.symm, Or.inr he.symm]
  set R := (points x).filter (· ∉ P.polygonSet f) with hRdef
  have hx : points x = ↑[e (circlePoint t₀)] + R :=
    h'.points_eq hxT hyT hdef hne hex (Or.inl rfl) hxT (List.nodup_singleton _)
      (fun q hq => List.mem_singleton.1 hq ▸ h'.mem_polygonSet_of_isCornerAt t₀)
      (fun p hp => ⟨fun hpx => List.mem_singleton.2 ((hcorner p hp).resolve_right fun he =>
          (h'.mem_iff_of_isCorner hxT.1 hyT.1 hdef hp).1 hpx (he ▸ hy₁)),
        fun hpl => List.mem_singleton.1 hpl ▸ hx₀⟩)
      fun q hq => by obtain ⟨p, hp, he⟩ := ht₀; exact ⟨p, hp, List.mem_singleton.1 hq ▸ he⟩
  have hy : points y = ↑[e (circlePoint t₁)] + R := by
    rw [hRdef, ← h'.filter_points_eq hxT hyT hdef]
    exact h'.points_eq hxT hyT hdef hne hex (Or.inr rfl) hyT (List.nodup_singleton _)
      (fun q hq => List.mem_singleton.1 hq ▸ h'.mem_polygonSet_of_isCornerAt t₁)
      (fun p hp => ⟨fun hpy => List.mem_singleton.2 ((hcorner p hp).resolve_left fun he =>
          (h'.mem_iff_of_isCorner hxT.1 hyT.1 hdef hp).1 (he ▸ hx₀) hpy),
        fun hpl => List.mem_singleton.1 hpl ▸ hy₁⟩)
      fun q hq => by obtain ⟨p, hp, he⟩ := (hmem 1).2; exact ⟨p, hp, List.mem_singleton.1 hq ▸ he⟩
  rw [Multiset.coe_singleton, Multiset.singleton_add] at hx hy
  refine NICE.exists_bigonModel_of_hasDefect P hp hxT hyT hdef (fun q => h'.eq_one_of_mem_image_ball)
    (fun q => h'.eq_zero_of_notMem_image) h01 h10 ?_ hx hy hi hj hi' hj'
  exact fun q hq => h'.image_closedBall ▸ (Multiset.mem_filter.1 hq).2

/-- **A square.** A polygon disc with four corners with the corners of a domain, without a point
of the tuples inside, gives a square model in every chart of it. -/
theorem exists_squareModel [Nonempty S] (h : P.IsPolygonDisc f e) {C : DiscChart S}
    (hp : IsParametrisationOf C e) (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hdef : P.HasDefect x y f)
    (hne : ∀ q, q ∈ points x ∨ q ∈ points y → q ∉ interior (P.polygonSet f))
    (hm : {p : P.Crossing | P.IsCorner f p}.ncard = 4) :
    ∃ M : SquareModel (P.circles false) (P.circles true) x y, M.chart = C := by
  classical
  obtain ⟨e, t₀, h', ht₀, hx₀, B₀, hB₀, hB₀'⟩ := h.exists_start hxT hyT hdef (by norm_num) hm
  replace hp : IsParametrisationOf C e :=
    ⟨h'.continuousOn, h'.injOn,
      hp.image_closedBall.trans (h.image_closedBall.trans h'.image_closedBall.symm),
      hp.image_sphere.trans (h.image_sphere.trans h'.image_sphere.symm)⟩
  clear h
  have hπ := Real.pi_pos
  obtain ⟨θ, hθ, hrange⟩ := h'.exists_angles hm t₀
  have hmem : ∀ k, θ k ∈ Ico t₀ (t₀ + 2 * π) ∧ P.IsCornerAt f e (θ k) := fun k => by
    have hk : θ k ∈ range θ := mem_range_self k
    rwa [hrange] at hk
  obtain ⟨k, hk⟩ : t₀ ∈ range θ := hrange ▸ ⟨left_mem_Ico.2 (by linarith), ht₀⟩
  have h00 : θ 0 = t₀ := le_antisymm (hk ▸ hθ.monotone (Fin.zero_le k)) (hmem 0).1.1
  set T : Corners :=
    ⟨t₀, θ 1, θ 2, θ 3, h00 ▸ hθ (by decide), hθ (by decide), hθ (by decide), (hmem 3).1.2⟩
  obtain ⟨l1, l2, l3, l4⟩ : t₀ < θ 1 ∧ θ 1 < θ 2 ∧ θ 2 < θ 3 ∧ θ 3 < t₀ + 2 * π :=
    ⟨T.h01, T.h12, T.h23, T.h30⟩
  have hall : ∀ t ∈ Ico t₀ (t₀ + 2 * π), P.IsCornerAt f e t →
      t = t₀ ∨ t = θ 1 ∨ t = θ 2 ∨ t = θ 3 := fun t ht htc => by
    obtain ⟨l, rfl⟩ : t ∈ range θ := hrange ▸ ⟨ht, htc⟩
    match l with
    | 0 => exact Or.inl h00
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  have hper : P.IsCornerAt f e (t₀ + 2 * π) := by
    simpa only [IsCornerAt, circlePoint_add_two_pi] using ht₀
  have hno : ∀ {A B}, t₀ ≤ A → B ≤ t₀ + 2 * π →
      (∀ t, t = t₀ ∨ t = θ 1 ∨ t = θ 2 ∨ t = θ 3 → t ∉ Ioo A B) →
      ∀ t ∈ Ioo A B, ¬ P.IsCornerAt f e t := fun hA hB hout t ht htc =>
    hout t (hall t ⟨hA.trans ht.1.le, ht.2.trans_le hB⟩ htc) ht
  obtain ⟨c₀, i, hi, hi', hxy₀, -⟩ := h'.exists_side_ends hxT hyT hdef l1 (by linarith) ht₀
    (hmem 1).2 (hno le_rfl (by linarith) fun t ht hI => by
      rcases ht with rfl | rfl | rfl | rfl <;> linarith [hI.1, hI.2])
  obtain ⟨c₁, k, hk₁, hk', -, hyx₁⟩ := h'.exists_side_ends hxT hyT hdef l2 (by linarith)
    (hmem 1).2 (hmem 2).2 (hno l1.le (by linarith) fun t ht hI => by
      rcases ht with rfl | rfl | rfl | rfl <;> linarith [hI.1, hI.2])
  obtain ⟨c₂, j, hj, hj', hxy₂, -⟩ := h'.exists_side_ends hxT hyT hdef l3 (by linarith)
    (hmem 2).2 (hmem 3).2 (hno (by linarith) (by linarith) fun t ht hI => by
      rcases ht with rfl | rfl | rfl | rfl <;> linarith [hI.1, hI.2])
  obtain ⟨c₃, l, hl, hl', -, -⟩ := h'.exists_side_ends hxT hyT hdef l4 (by linarith)
    (hmem 3).2 hper (hno (by linarith) le_rfl fun t ht hI => by
      rcases ht with rfl | rfl | rfl | rfl <;> linarith [hI.1, hI.2])
  obtain ⟨A, hA, cA, iA, hA'⟩ := h'.exists_side_before t₀
  have hcA := fun ζ hζ => mem_union_of_mem_circles (hA' ζ hζ)
  obtain rfl : c₀ = false := (h'.family_ne hA l1 ht₀ hcA
    fun ζ hζ => mem_union_of_mem_circles (hi ζ hζ)).trans
      (h'.family_ne hA hB₀ ht₀ hcA hB₀').symm
  obtain rfl : c₁ = true := h'.family_ne l1 l2 (hmem 1).2
    (fun ζ hζ => mem_union_of_mem_circles (hi ζ hζ)) fun ζ hζ => mem_union_of_mem_circles (hk₁ ζ hζ)
  obtain rfl : c₂ = false := h'.family_ne l2 l3 (hmem 2).2
    (fun ζ hζ => mem_union_of_mem_circles (hk₁ ζ hζ)) fun ζ hζ => mem_union_of_mem_circles (hj ζ hζ)
  obtain rfl : c₃ = true := h'.family_ne l3 l4 (hmem 3).2
    (fun ζ hζ => mem_union_of_mem_circles (hj ζ hζ)) fun ζ hζ => mem_union_of_mem_circles (hl ζ hζ)
  have hy₁ : e (circlePoint (θ 1)) ∈ points y := hxy₀.1 hx₀
  have hx₂ : e (circlePoint (θ 2)) ∈ points x := hyx₁.1 hy₁
  have hy₃ : e (circlePoint (θ 3)) ∈ points y := hxy₂.1 hx₂
  have hn : ∀ u, circlePoint u ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (norm_circlePoint u).le
  have hne02 : e (circlePoint t₀) ≠ e (circlePoint (θ 2)) := fun he =>
    circlePoint_ne (l1.trans l2) (by linarith) (h'.injOn (hn _) (hn _) he)
  have hne13 : e (circlePoint (θ 1)) ≠ e (circlePoint (θ 3)) := fun he =>
    circlePoint_ne (l2.trans l3) (by linarith) (h'.injOn (hn _) (hn _) he)
  have hex : ∃ p, P.IsCorner f p := by
    obtain ⟨p, hp, -⟩ := ht₀
    exact ⟨p, hp⟩
  have hcorner : ∀ p : P.Crossing, P.IsCorner f p →
      (p : S) = e (circlePoint t₀) ∨ (p : S) = e (circlePoint (θ 1)) ∨
        (p : S) = e (circlePoint (θ 2)) ∨ (p : S) = e (circlePoint (θ 3)) := fun p hp => by
    obtain ⟨t, ht, he⟩ := h'.exists_angle_of_isCorner t₀ hp
    rcases hall t ht ⟨p, hp, he⟩ with rfl | rfl | rfl | rfl
    exacts [Or.inl he.symm, Or.inr (Or.inl he.symm), Or.inr (Or.inr (Or.inl he.symm)),
      Or.inr (Or.inr (Or.inr he.symm))]
  have hat : ∀ {t}, P.IsCornerAt f e t → ∀ q, q = e (circlePoint t) →
      q ∈ P.polygonSet f ∧ ∃ p : P.Crossing, P.IsCorner f p ∧ q = p := by
    rintro t ⟨p, hp, he⟩ q rfl
    exact ⟨h'.mem_polygonSet_of_isCornerAt t, p, hp, he⟩
  set R := (points x).filter (· ∉ P.polygonSet f) with hRdef
  have hx : points x = ↑[e (circlePoint t₀), e (circlePoint (θ 2))] + R :=
    h'.points_eq hxT hyT hdef hne hex (Or.inl rfl) hxT (by simp [hne02])
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        exact hq.elim (fun he => (hat ht₀ q he).1) fun he => (hat (hmem 2).2 q he).1)
      (fun p hp => by
        have hone := h'.mem_iff_of_isCorner hxT.1 hyT.1 hdef hp
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hcorner p hp with he | he | he | he <;> rw [he] at hone ⊢
        · exact iff_of_true hx₀ (Or.inl rfl)
        · have hn : e (circlePoint (θ 1)) ∉ points x := fun h => hone.1 h hy₁
          exact iff_of_false hn (Or.rec (fun h => hn (h ▸ hx₀)) fun h => hn (h ▸ hx₂))
        · exact iff_of_true hx₂ (Or.inr rfl)
        · have hn : e (circlePoint (θ 3)) ∉ points x := fun h => hone.1 h hy₃
          exact iff_of_false hn (Or.rec (fun h => hn (h ▸ hx₀)) fun h => hn (h ▸ hx₂)))
      fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        exact hq.elim (fun he => (hat ht₀ q he).2) fun he => (hat (hmem 2).2 q he).2
  have hy : points y = ↑[e (circlePoint (θ 1)), e (circlePoint (θ 3))] + R := by
    rw [hRdef, ← h'.filter_points_eq hxT hyT hdef]
    exact h'.points_eq hxT hyT hdef hne hex (Or.inr rfl) hyT (by simp [hne13])
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        exact hq.elim (fun he => (hat (hmem 1).2 q he).1) fun he => (hat (hmem 3).2 q he).1)
      (fun p hp => by
        have hone := h'.mem_iff_of_isCorner hxT.1 hyT.1 hdef hp
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hcorner p hp with he | he | he | he <;> rw [he] at hone ⊢
        · have hn : e (circlePoint t₀) ∉ points y := hone.1 hx₀
          exact iff_of_false hn (Or.rec (fun h => hn (h ▸ hy₁)) fun h => hn (h ▸ hy₃))
        · exact iff_of_true hy₁ (Or.inl rfl)
        · have hn : e (circlePoint (θ 2)) ∉ points y := hone.1 hx₂
          exact iff_of_false hn (Or.rec (fun h => hn (h ▸ hy₁)) fun h => hn (h ▸ hy₃))
        · exact iff_of_true hy₃ (Or.inr rfl))
      fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        exact hq.elim (fun he => (hat (hmem 1).2 q he).2) fun he => (hat (hmem 3).2 q he).2
  rw [← Multiset.cons_coe, Multiset.coe_singleton, Multiset.cons_add,
    Multiset.singleton_add] at hx hy
  have hij : i ≠ j := fun he => hne02 (eq_of_mem_points_circle hxT hx₀ hx₂
    (hi _ ⟨t₀, left_mem_Icc.2 l1.le, rfl⟩) (he ▸ hj _ ⟨θ 2, left_mem_Icc.2 l3.le, rfl⟩))
  have hkl : k ≠ l := fun he => hne02 (eq_of_mem_points_circle hxT hx₀ hx₂
    (by simpa only [circlePoint_add_two_pi, ← he] using
      hl _ ⟨t₀ + 2 * π, right_mem_Icc.2 l4.le, rfl⟩)
    (hk₁ _ ⟨θ 2, right_mem_Icc.2 l2.le, rfl⟩))
  refine NICE.exists_squareModel P hp hxT hyT hdef (fun q => h'.eq_one_of_mem_image_ball)
    (fun q => h'.eq_zero_of_notMem_image) T ?_ hx hy hij hkl hi hj hk₁ hl hi' hj' hk' hl'
  exact fun q hq => h'.image_closedBall ▸ (Multiset.mem_filter.1 hq).2

end IsPolygonDisc

end FloerAnalysis.Cells.CurvePair
