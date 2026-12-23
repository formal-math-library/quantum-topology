import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopFunction
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowLoop
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class

/-!
# Parallel strands on the right of the loop

On the right of the loop round the centre the loop and the bent strand outside it are parallel
strands: each half of the right part is cut between the two.

## Main results

* `BordismPresentation.StringNets.hasValue_rightPart`: the value on the right.
* `BordismPresentation.StringNets.exists_windowLoop`: the graph with the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- The lower half of the right part. -/
abbrev lowerRight : Set ℂ := rightPart ∩ lowerSide Complex.I (1 / 2)

/-- The upper half of the right part. -/
abbrev upperRight : Set ℂ := rightPart ∩ upperSide Complex.I (1 / 2)

/-- The normal of the cut between the strand and the loop below the middle. -/
noncomputable abbrev lowerNormal : ℂ := ⟨-1, 3 / 4⟩

/-- The normal of the cut between the strand and the loop above the middle. -/
noncomputable abbrev upperNormal : ℂ := ⟨-1, -(3 / 4)⟩

theorem conj_I_mul (z : ℂ) : (conj Complex.I * z).re = z.im ∧ (conj Complex.I * z).im = -z.re :=
  ⟨by simp, by simp⟩

theorem conj_lowerNormal_mul (z : ℂ) : (conj lowerNormal * z).re = -z.re + 3 / 4 * z.im ∧
    (conj lowerNormal * z).im = -z.im - 3 / 4 * z.re :=
  ⟨by simp, by simp; ring⟩

theorem conj_upperNormal_mul (z : ℂ) : (conj upperNormal * z).re = -z.re - 3 / 4 * z.im ∧
    (conj upperNormal * z).im = -z.im + 3 / 4 * z.re :=
  ⟨by simp, by simp⟩

theorem lowerNormal_ne_zero : lowerNormal ≠ 0 := fun e => by
  simpa using congrArg Complex.re e

theorem upperNormal_ne_zero : upperNormal ≠ 0 := fun e => by
  simpa using congrArg Complex.re e

theorem isPiece_rightPart : IsPiece rightPart := isPiece_box (by norm_num) le_rfl le_rfl le_rfl

theorem isPiece_rightHalves : IsPiece lowerRight ∧ IsPiece upperRight :=
  ⟨isPiece_rightPart.inter_lowerSide _ _, isPiece_rightPart.inter_upperSide _ _⟩

theorem mem_rightHalves {z : ℂ} : (z ∈ lowerRight ↔ z ∈ rightPart ∧ z.im ≤ 1 / 2) ∧
    (z ∈ upperRight ↔ z ∈ rightPart ∧ 1 / 2 ≤ z.im) := by
  constructor <;> rw [mem_inter_iff, mem_ofPred_eq, (conj_I_mul z).1]

theorem mem_interior_rightPart {z : ℂ} (a : 9 / 16 < z.re) (b : z.re < 1) (c : 0 < z.im)
    (d : z.im < 1) : z ∈ interior rightPart := by
  rw [interior_box]
  exact ⟨⟨a, b⟩, c, d⟩

theorem mem_interior_lowerRight {z : ℂ} (a : 9 / 16 < z.re) (b : z.re < 1) (c : 0 < z.im)
    (d : z.im < 1 / 2) : z ∈ interior lowerRight :=
  mem_interior_inter_lowerSide Complex.I_ne_zero
    (mem_interior_rightPart a b c (by linarith)) (by rwa [(conj_I_mul _).1])

theorem mem_interior_upperRight {z : ℂ} (a : 9 / 16 < z.re) (b : z.re < 1) (c : 1 / 2 < z.im)
    (d : z.im < 1) : z ∈ interior upperRight :=
  mem_interior_inter_upperSide Complex.I_ne_zero
    (mem_interior_rightPart a b (by linarith) d) (by rwa [(conj_I_mul _).1])

theorem mem_frontier_rightSide {z : ℂ} (hre : z.re = 9 / 16) (him : z.im ∈ Icc (0 : ℝ) 1) :
    z ∈ frontier rightPart :=
  mem_frontier_box ⟨hre.ge, by linarith⟩ him (.inl hre)

theorem mem_frontier_lowerRight {z : ℂ} (hre : z.re = 9 / 16)
    (him : z.im ∈ Icc (0 : ℝ) (1 / 2)) : z ∈ frontier lowerRight :=
  mem_frontier_inter (mem_frontier_rightSide hre ⟨him.1, by linarith [him.2]⟩)
    isPiece_rightPart.isClosed (show (conj Complex.I * z).re ≤ 1 / 2 by
      rw [(conj_I_mul z).1]; exact him.2)

theorem mem_frontier_upperRight {z : ℂ} (hre : z.re = 9 / 16)
    (him : z.im ∈ Icc (1 / 2 : ℝ) 1) : z ∈ frontier upperRight :=
  mem_frontier_inter (mem_frontier_rightSide hre ⟨by linarith [him.1], him.2⟩)
    isPiece_rightPart.isClosed (show 1 / 2 ≤ (conj Complex.I * z).re by
      rw [(conj_I_mul z).1]; exact him.1)

theorem mem_frontier_middle {z : ℂ} (hz : z ∈ rightPart) (e : z.im = 1 / 2) :
    z ∈ frontier lowerRight ∧ z ∈ frontier upperRight :=
  ⟨mem_frontier_inter_lowerSide Complex.I_ne_zero hz ((conj_I_mul z).1.trans e),
    mem_frontier_inter_upperSide Complex.I_ne_zero hz ((conj_I_mul z).1.trans e)⟩

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [RigidCategory D] [PivotalCategoryB D]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {G G₁ : ColouredGraph D σ U} {a : D × Bool} {i : D}

/-- The strand below the middle. -/
theorem hasValue_strand_below (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) :
    HasValue G₁.toGraphData h (lowerRight ∩ lowerSide lowerNormal (-7 / 16))
      [⟨⟨9 / 16, 1 / 12⟩, opposite a⟩, ⟨⟨7 / 8, 1 / 2⟩, a⟩] (linePairing.cup [a]) := by
  have hY : (⟨7 / 8, 1 / 2⟩ : ℂ) ∈ rightPart ∧ (⟨5 / 8, 1 / 2⟩ : ℂ) ∈ rightPart := by
    constructor <;> constructor <;> constructor <;> norm_num
  have hQ := isPiece_rightHalves.1.inter_lowerSide lowerNormal (-7 / 16)
  refine (isStrand_addLoop hd hs hdata (m := ⟨23 / 32, 7 / 24⟩) hQ
      (hs.restrictBefore isPiece_unitSquare hd.injOn
    hQ.subset (a := 1 / 6) (b := 7 / 12) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by apply Complex.ext <;> norm_num) (by apply Complex.ext <;> norm_num)
    (by apply Complex.ext <;> norm_num)
    (mem_interior_inter_lowerSide lowerNormal_ne_zero
      (mem_interior_lowerRight (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by rw [(conj_lowerNormal_mul _).1]; norm_num))
    (mem_frontier_inter (mem_frontier_lowerRight rfl (by norm_num)) isPiece_rightHalves.1.isClosed
      (show (conj lowerNormal * _).re ≤ _ by rw [(conj_lowerNormal_mul _).1]; norm_num))
    (mem_frontier_inter (mem_frontier_middle hY.1 rfl).1 isPiece_rightHalves.1.isClosed
      (show (conj lowerNormal * _).re ≤ _ by rw [(conj_lowerNormal_mul _).1]; norm_num)) ?_) ?_ ?_
    (fun hv => by norm_num [(conj_lowerNormal_mul _).1] at hv)).hasValue_cup
  · rintro z ⟨hz | hz, hzQ, -⟩ <;>
      obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;>
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := mem_rightHalves.1.1 hzQ <;> simp at h1 h2 h3 h4 h5
    · rcases le_total l (7 / 12) with hl | hl
      · exact .inl (mem_segment_of_coords ((l - 1 / 6) * (12 / 5))
          ⟨by linarith, by linarith⟩ (by simp; ring) (by simp; ring))
      · exact .inr (mem_segment_of_coords ((l - 7 / 12) * (12 / 5))
          ⟨by linarith, by linarith⟩ (by simp; ring) (by simp; ring))
    · obtain rfl : l = 0 := le_antisymm (by linarith) l0
      exact .inr (by simpa using right_mem_segment ℝ _ (⟨7 / 8, 1 / 2⟩ : ℂ))
  · obtain ⟨Y, d⟩ := a
    rintro z hz ⟨hz1, hz2, hz3, hz4⟩
    have : z.re = 1 / 2 + 3 / 4 * z.im := by
      cases d <;> rcases hz with hz | hz <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;> simp <;> ring
    linarith
  · rintro z ⟨hzL, hzn⟩ hzs
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := mem_rightHalves.1.1 hzL
    replace hzn : -z.re + 3 / 4 * z.im ≤ -7 / 16 := (conj_lowerNormal_mul z).1 ▸ hzn
    have key : z.re = 1 / 2 + 3 / 4 * z.im ∧ z.im ∈ Icc (1 / 12 : ℝ) (1 / 2) := by
      rcases hzs with ⟨e1, e2⟩ | ⟨e1, e2⟩ |
        ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
          refine ⟨?_, ?_, ?_⟩ <;> linarith
    obtain ⟨Y, d⟩ := a
    cases d <;> rcases le_total z.im (7 / 24) with hl | hl
    · exact .inr (mem_segment_of_coords ((7 / 24 - z.im) * (24 / 5))
        ⟨by linarith, by linarith [key.2.1]⟩ (by simp; linarith [key.1]) (by simp; ring))
    · exact .inl (mem_segment_of_coords ((1 / 2 - z.im) * (24 / 5))
        ⟨by linarith [key.2.2], by linarith⟩ (by simp; linarith [key.1]) (by simp; ring))
    · exact .inl (mem_segment_of_coords ((z.im - 1 / 12) * (24 / 5))
        ⟨by linarith [key.2.1], by linarith⟩ (by simp; linarith [key.1]) (by simp; ring))
    · exact .inr (mem_segment_of_coords ((z.im - 7 / 24) * (24 / 5))
        ⟨by linarith, by linarith [key.2.2]⟩ (by simp; linarith [key.1]) (by simp; ring))

omit [T2Space S] in
/-- The loop below the middle, round its vertex. -/
theorem hasValue_loop_below (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) :
    HasValue G₁.toGraphData h (lowerRight ∩ upperSide lowerNormal (-7 / 16))
      [⟨⟨9 / 16, 3 / 8⟩, (i, false)⟩, ⟨⟨5 / 8, 1 / 2⟩, (i, true)⟩]
      (linePairing.cup [(i, true)]) := by
  have hY : (⟨7 / 8, 1 / 2⟩ : ℂ) ∈ rightPart ∧ (⟨5 / 8, 1 / 2⟩ : ℂ) ∈ rightPart := by
    constructor <;> constructor <;> constructor <;> norm_num
  have hon := fun z (hz : z ∈ unitSquare) => isOnWindow_of_loop hd hs hdata (z := z) hz
  have hγ0 : h (loopChart (rim 0)) = h ⟨5 / 8, 3 / 8⟩ := by
    refine congrArg h ((loopChart_rim.1 (by norm_num)).trans ?_)
    norm_num
  have hmi : (⟨5 / 8, 3 / 8⟩ : ℂ) ∈ interior (lowerRight ∩ upperSide lowerNormal (-7 / 16)) :=
    mem_interior_inter_upperSide lowerNormal_ne_zero
      (mem_interior_lowerRight (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by rw [(conj_lowerNormal_mul _).1]; norm_num)
  have hQ := isPiece_rightHalves.1.inter_upperSide lowerNormal (-7 / 16)
  have hY := mem_frontier_inter (T := upperSide lowerNormal (-7 / 16))
    (mem_frontier_middle hY.2 rfl).1 isPiece_rightHalves.1.isClosed
    (show -7 / 16 ≤ (conj lowerNormal * (⟨5 / 8, 1 / 2⟩ : ℂ)).re by
      rw [(conj_lowerNormal_mul _).1]; norm_num)
  have hD := mem_frontier_inter (T := upperSide lowerNormal (-7 / 16))
    (mem_frontier_lowerRight (z := ⟨9 / 16, 3 / 8⟩) rfl (by norm_num))
    isPiece_rightHalves.1.isClosed
    (show -7 / 16 ≤ (conj lowerNormal * (⟨9 / 16, 3 / 8⟩ : ℂ)).re by
      rw [(conj_lowerNormal_mul _).1]; norm_num)
  obtain ⟨H, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := G₁
  obtain rfl : H = _ := hdata
  refine hasValue_cup_swap (Eq.mp ?_ (HasValue.vertex
    (G := loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) (h := h)
    (Q := lowerRight ∩ upperSide lowerNormal (-7 / 16))
    (L := [⟨⟨5 / 8, 1 / 2⟩, (i, true)⟩, ⟨⟨9 / 16, 3 / 8⟩, (i, false)⟩])
    (Fin.last _) ⟨5 / 8, 3 / 8⟩ (by simp [GraphData.ends]) ⟨hmi, ?_, by simp, ?_, ?_, ?_, ?_⟩))
  · congr 1
    rw [← turnOn_eq_cup]
    simp [castLine]
  · intro z hz
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    exacts [hY, hD]
  · simpa using hγ0
  · intro j x z hx hz
    rcases j with - | - | j
    · simp at hx hz
      subst hx hz
      refine ⟨fun t => t / 8, by simp, fun x _ y _ hxy => by simp only; linarith, by fun_prop,
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
      simp [GraphData.germ]
      refine congrArg h ((loopChart_rim.1 (by linarith [ht.2])).trans ?_)
      apply Complex.ext <;> simp <;> ring
    · simp at hx hz
      subst hx hz
      refine ⟨fun t => t / 16, by simp, fun x _ y _ hxy => by simp only; linarith, by fun_prop,
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
      simp [GraphData.germ]
      refine congrArg h ((loopChart_rim.2.2.2 (by linarith [ht.2])).trans ?_)
      apply Complex.ext <;> simp <;> ring
    · simp at hz
  · rintro w ⟨z, hz, e⟩
    induction w using Fin.lastCases with
    | last => rfl
    | cast w =>
      simp only [Fin.snoc_castSucc] at e
      exact absurd (mem_image_of_mem h (hQ.subset hz))
        (disjoint_left.1 hs.disjoint_vertex ⟨w, e.symm⟩)
  · rintro e t ht ⟨z, hz, eq⟩
    rw [← eq]
    obtain ⟨hzL, hzn⟩ := hz
    replace hzn : -7 / 16 ≤ -z.re + 3 / 4 * z.im := (conj_lowerNormal_mul z).1 ▸ hzn
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := mem_rightHalves.1.1 hzL
    rcases hon z (isPiece_rightPart.subset ⟨⟨h1, h2⟩, h3, h4⟩)
        (eq ▸ edge_mem_support _ e ht) with ⟨e1, e2⟩ | ⟨e1, e2⟩ |
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> try linarith
    · exact ⟨_, List.mem_cons_self .., mem_image_of_mem h (mem_segment_of_coords
        ((z.im - 3 / 8) * 8) ⟨by linarith, by linarith⟩ (by simp; linarith) (by simp; linarith))⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), mem_image_of_mem h
        (mem_segment_of_coords ((5 / 8 - z.re) * 16) ⟨by linarith, by linarith⟩
          (by simp; linarith) (by simp; linarith))⟩

/-- The strand above the middle. -/
theorem hasValue_strand_above (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) :
    HasValue G₁.toGraphData h (upperRight ∩ lowerSide upperNormal (-19 / 16))
      [⟨⟨7 / 8, 1 / 2⟩, opposite a⟩, ⟨⟨9 / 16, 11 / 12⟩, a⟩] (linePairing.cup [a]) := by
  have hY : (⟨7 / 8, 1 / 2⟩ : ℂ) ∈ rightPart ∧ (⟨5 / 8, 1 / 2⟩ : ℂ) ∈ rightPart := by
    constructor <;> constructor <;> constructor <;> norm_num
  have hQ := isPiece_rightHalves.2.inter_lowerSide upperNormal (-19 / 16)
  refine (isStrand_addLoop hd hs hdata (m := ⟨23 / 32, 17 / 24⟩) hQ
      (hs.restrictAfter isPiece_unitSquare hd.injOn
    hQ.subset (a := 0) (b := 5 / 12) (c := 5 / 6) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by apply Complex.ext <;> norm_num) (by apply Complex.ext <;> norm_num)
    (by apply Complex.ext <;> norm_num)
    (mem_interior_inter_lowerSide upperNormal_ne_zero
      (mem_interior_upperRight (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by rw [(conj_upperNormal_mul _).1]; norm_num))
    (mem_frontier_inter (mem_frontier_middle hY.1 rfl).2 isPiece_rightHalves.2.isClosed
      (show (conj upperNormal * _).re ≤ _ by rw [(conj_upperNormal_mul _).1]; norm_num))
    (mem_frontier_inter (mem_frontier_upperRight rfl (by norm_num)) isPiece_rightHalves.2.isClosed
      (show (conj upperNormal * _).re ≤ _ by rw [(conj_upperNormal_mul _).1]; norm_num)) ?_) ?_ ?_
    (fun hv => by norm_num [(conj_upperNormal_mul _).1] at hv)).hasValue_cup
  · rintro z ⟨hz | hz, hzQ, -⟩ <;>
      obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;>
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := mem_rightHalves.2.1 hzQ <;> simp at h1 h2 h3 h4 h5
    · obtain rfl : l = 1 := le_antisymm l1 (by linarith)
      exact .inl (by simpa using left_mem_segment ℝ (⟨7 / 8, 1 / 2⟩ : ℂ) _)
    · rcases le_total l (5 / 12) with hl | hl
      · exact .inl (mem_segment_of_coords (l * (12 / 5))
          ⟨by linarith, by linarith⟩ (by simp; ring) (by simp; ring))
      · exact .inr (mem_segment_of_coords ((l - 5 / 12) * (12 / 5))
          ⟨by linarith, by linarith⟩ (by simp; ring) (by simp; ring))
  · obtain ⟨Y, d⟩ := a
    rintro z hz ⟨hz1, hz2, hz3, hz4⟩
    have : z.re = 5 / 4 - 3 / 4 * z.im := by
      cases d <;> rcases hz with hz | hz <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;> simp <;> ring
    linarith
  · rintro z ⟨hzT, hzn⟩ hzs
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := mem_rightHalves.2.1 hzT
    replace hzn : -z.re - 3 / 4 * z.im ≤ -19 / 16 := (conj_upperNormal_mul z).1 ▸ hzn
    have key : z.re = 5 / 4 - 3 / 4 * z.im ∧ z.im ∈ Icc (1 / 2 : ℝ) (11 / 12) := by
      rcases hzs with ⟨e1, e2⟩ | ⟨e1, e2⟩ |
        ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
          refine ⟨?_, ?_, ?_⟩ <;> linarith
    obtain ⟨Y, d⟩ := a
    cases d <;> rcases le_total z.im (17 / 24) with hl | hl
    · exact .inr (mem_segment_of_coords ((17 / 24 - z.im) * (24 / 5))
        ⟨by linarith, by linarith [key.2.1]⟩ (by simp; linarith [key.1]) (by simp; ring))
    · exact .inl (mem_segment_of_coords ((11 / 12 - z.im) * (24 / 5))
        ⟨by linarith [key.2.2], by linarith⟩ (by simp; linarith [key.1]) (by simp; ring))
    · exact .inl (mem_segment_of_coords ((z.im - 1 / 2) * (24 / 5))
        ⟨by linarith [key.2.1], by linarith⟩ (by simp; linarith [key.1]) (by simp; ring))
    · exact .inr (mem_segment_of_coords ((z.im - 17 / 24) * (24 / 5))
        ⟨by linarith, by linarith [key.2.2]⟩ (by simp; linarith [key.1]) (by simp; ring))

omit [T2Space S] in
/-- The loop above the middle. -/
theorem hasValue_loop_above (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) :
    HasValue G₁.toGraphData h (upperRight ∩ upperSide upperNormal (-19 / 16))
      [⟨⟨5 / 8, 1 / 2⟩, (i, false)⟩, ⟨⟨9 / 16, 5 / 8⟩, (i, true)⟩]
      (linePairing.cup [(i, true)]) := by
  have hY : (⟨7 / 8, 1 / 2⟩ : ℂ) ∈ rightPart ∧ (⟨5 / 8, 1 / 2⟩ : ℂ) ∈ rightPart := by
    constructor <;> constructor <;> constructor <;> norm_num
  have hQ := isPiece_rightHalves.2.inter_upperSide upperNormal (-19 / 16)
  refine IsStrand.hasValue_cup (m := ⟨5 / 8, 5 / 8⟩) (a := (i, true))
    (isStrand_loop hd hs hdata (1 / 8) (1 / 4)
    (5 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mem_interior_inter_upperSide upperNormal_ne_zero
      (mem_interior_upperRight (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by rw [(conj_upperNormal_mul _).1]; norm_num))
    (mem_frontier_inter (mem_frontier_middle hY.2 rfl).2 isPiece_rightHalves.2.isClosed
      (show _ ≤ (conj upperNormal * _).re by rw [(conj_upperNormal_mul _).1]; norm_num))
    (mem_frontier_inter (mem_frontier_upperRight rfl (by norm_num)) isPiece_rightHalves.2.isClosed
      (show _ ≤ (conj upperNormal * _).re by rw [(conj_upperNormal_mul _).1]; norm_num)) hQ.subset
    (fun t ⟨t0, t1⟩ => ⟨?_, ?_⟩) ?_ (fun hv => by norm_num [(conj_I_mul _).1] at hv))
  · rw [loopChart_rim.1 (by linarith)]
    apply Complex.ext <;> simp <;> ring
  · rw [loopChart_rim.2.1 (by linarith) (by linarith)]
    apply Complex.ext <;> simp <;> ring
  · rintro z ⟨hzT, hzn⟩ hzs
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := mem_rightHalves.2.1 hzT
    replace hzn : -19 / 16 ≤ -z.re - 3 / 4 * z.im := (conj_upperNormal_mul z).1 ▸ hzn
    rcases hzs with ⟨e1, e2⟩ | ⟨e1, e2⟩ |
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> try linarith
    · exact .inl (mem_segment_of_coords ((z.im - 1 / 2) * 8) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; linarith))
    · exact .inr (mem_segment_of_coords ((5 / 8 - z.re) * 16) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; linarith))

/-- **Parallel strands on the right of the loop.** -/
theorem hasValue_rightPart (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) :
    HasValue G₁.toGraphData h rightPart
      [⟨⟨9 / 16, 3 / 8⟩, (i, false)⟩, ⟨⟨9 / 16, 1 / 12⟩, opposite a⟩,
        ⟨⟨9 / 16, 11 / 12⟩, a⟩, ⟨⟨9 / 16, 5 / 8⟩, (i, true)⟩]
      (linePairing.cup [a, (i, true)]) := by
  have vL := IsCutLegs.hasValue_nested (a := a) (c := (i, true))
    (isCutLegs_of_midpoint lowerNormal_ne_zero (s := ⟨9 / 16, 1 / 6⟩) (t := ⟨13 / 16, 1 / 2⟩)
      (mem_interior_lowerRight (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_lowerRight rfl (by norm_num))
      (mem_frontier_middle (by constructor <;> constructor <;> norm_num) rfl).1
      (by rw [(conj_lowerNormal_mul _).1]; norm_num) (by rw [(conj_lowerNormal_mul _).1]; norm_num)
      (by rw [(conj_lowerNormal_mul _).2, (conj_lowerNormal_mul _).2]; norm_num) (by simp)
      (by simp [(conj_lowerNormal_mul _).1]; norm_num) List.Pairwise.nil
      (by simp [cross]; norm_num) (by simp [cross]; norm_num)
      (by simp [cross]; norm_num) (by simp [cross]; norm_num)) (hasValue_strand_below hd hs hdata)
        (hasValue_loop_below hd hs hdata)
  have vT := IsCutLegs.hasValue_nested (a := a) (c := (i, true))
    (isCutLegs_of_midpoint upperNormal_ne_zero (s := ⟨13 / 16, 1 / 2⟩) (t := ⟨9 / 16, 5 / 6⟩)
      (mem_interior_upperRight (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_middle (by constructor <;> constructor <;> norm_num) rfl).2
      (mem_frontier_upperRight rfl (by norm_num))
      (by rw [(conj_upperNormal_mul _).1]; norm_num) (by rw [(conj_upperNormal_mul _).1]; norm_num)
      (by rw [(conj_upperNormal_mul _).2, (conj_upperNormal_mul _).2]; norm_num) (by simp)
      (by simp [(conj_upperNormal_mul _).1]; norm_num) List.Pairwise.nil
      (by simp [cross]; norm_num) (by simp [cross]; norm_num)
      (by simp [cross]; norm_num) (by simp [cross]; norm_num)) (hasValue_strand_above hd hs hdata)
        (hasValue_loop_above hd hs hdata)
  -- across the middle
  have hcut : IsCutLegs rightPart Complex.I (1 / 2)
      [⟨⟨9 / 16, 3 / 8⟩, (i, false)⟩, ⟨⟨9 / 16, 1 / 12⟩, opposite a⟩]
      [⟨⟨7 / 8, 1 / 2⟩, a⟩, ⟨⟨5 / 8, 1 / 2⟩, (i, true)⟩]
      [⟨⟨9 / 16, 11 / 12⟩, a⟩, ⟨⟨9 / 16, 5 / 8⟩, (i, true)⟩] := by
    refine isCutLegs_of_midpoint Complex.I_ne_zero (s := ⟨9 / 16, 1 / 2⟩) (t := ⟨1, 1 / 2⟩)
      (mem_interior_rightPart (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_rightSide rfl (by norm_num))
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
      (conj_I_mul _).1 (conj_I_mul _).1 (by rw [(conj_I_mul _).2, (conj_I_mul _).2]; norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨mem_interior_rightPart (by norm_num) (by norm_num) (by norm_num) (by norm_num),
          (conj_I_mul _).1⟩,
        mem_interior_rightPart (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        (conj_I_mul _).1⟩
    · simp; norm_num
    · simp; norm_num
    all_goals simp [cross]; norm_num
  refine Eq.mp ?_ (hcut.hasValue_parallel (G := G₁.toGraphData) (h := h)
    (uc := [(i, false), opposite a]) (Z := [a, (i, true)])
    rfl rfl rfl (linePairing.cup [a, (i, true)]) ?_ ?_)
  · congr 1
    exact Category.comp_id _
  · erw [Category.comp_id]
    exact vL
  · erw [Category.comp_id]
    exact vT

/-- **The loop beside the strand**: to a graph that is one bent strand a small loop round the
centre is added, so that it is parallel strands on the right and four strands with a band on the
left. -/
theorem exists_windowLoop {Q : Set S} (hU : IsOpen U) (hQU : Qᶜ ⊆ U) (hd : IsEmbeddedDisc σ univ h)
    (hhQ : h '' unitSquare ∩ Q = {h squareCentre})
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1) (i : D) :
    ∃ (G₁ : ColouredGraph D σ U) (g : ℂ → S),
      IsPunctureDisc σ Q (h squareCentre) G.toGraphData g ∧
      G₁.toGraphData = loopData G.toGraphData (g ∘ rim) i ∧
      G.AgreeOutside G₁.toGraphData (h '' unitSquare) ∧ IsLeftWindow G₁.toGraphData h a i ∧
      HasValue G₁.toGraphData h rightPart
        [⟨⟨9 / 16, 3 / 8⟩, (i, false)⟩, ⟨⟨9 / 16, 1 / 12⟩, opposite a⟩,
          ⟨⟨9 / 16, 11 / 12⟩, a⟩, ⟨⟨9 / 16, 5 / 8⟩, (i, true)⟩]
        (linePairing.cup [a, (i, true)]) := by
  have hcentre : loopChart squareCentre = squareCentre := by
    rw [loopChart_apply]
    apply Complex.ext <;> norm_num [squareCentre]
  have hg : IsPunctureDisc σ Q (h squareCentre) G.toGraphData (h ∘ loopChart) := by
    refine ⟨isEmbeddedDisc_comp_affine hd _ (det_similarity_linear_pos
      (div_ne_zero Complex.I_ne_zero (by norm_num)) _) mapsTo_loopChart, congrArg h hcentre,
      subset_antisymm (fun x hx => hhQ.subset ⟨?_, hx.2⟩) ?_, disjoint_right.2 ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hx.1
      exact mem_image_of_mem h (mapsTo_loopChart hz)
    · exact singleton_subset_iff.2 ⟨⟨_, interior_subset squareCentre_mem_interior,
        congrArg h hcentre⟩, (hhQ.superset rfl).2⟩
    · rintro _ ⟨z, hz, rfl⟩ hzs
      have hb : (loopChart z).re ≤ 5 / 8 ∧ 3 / 8 ≤ (loopChart z).im ∧
          (loopChart z).im ≤ 5 / 8 := by
        simp only [loopChart_apply]
        exact ⟨by linarith [hz.2.1], by linarith [hz.1.1], by linarith [hz.1.2]⟩
      rcases hs.mem_coords hd (mapsTo_loopChart hz) hzs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        linarith [hb.1, hb.2.1, hb.2.2]
  obtain ⟨G₁, hdata⟩ := exists_loopGraph hU G (hg.isFreeLoop_rim.mono hQU) i
  refine ⟨G₁, _, hg, hdata, ?_, isLeftWindow_loop hd hs hdata, hasValue_rightPart hd hs hdata⟩
  rw [hdata]
  exact agreeOutside_loopData _ _ i fun t ht =>
    mem_image_of_mem h (mapsTo_loopChart (RimLoop.rim_mem ht))

end BordismPresentation.StringNets
