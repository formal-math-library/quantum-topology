/-
The charts of the solid tori of a row and the segments of the bands on their rims.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Segments
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.TriangleTori.Place
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Meet

/-!
# The charts of a row

Each triangle is listed against its orientation, so that its rim runs positively round each of its
vertices, as the arcs do.  The piece of the triangle is then a disc times a circle, and the bands
have segments of the boundary of the disc on which the places along their arcs go forwards.

## Main definitions

* `Canon.ShadowRow.IsRowCharts`: the charts and the segments.

## Main results

* `Canon.ShadowRow.IsCornerPictures.exists_isRowCharts`: they exist;
* `Canon.ShadowRow.exists_corner_listing`: the listing of a triangle turned to a corner.
-/

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
  Canon.CraneYetter
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem set_perm (a b c : E) : ({a, b, c} : Finset E) = {b, c, a} := by
  ext; simp; tauto

/-- A listing of a triangle, turned so that a given vertex is in the middle. -/
theorem exists_corner_listing {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) {a b c v : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hε : ε.toFun ![a, b, c] = -1)
    (hv : v ∈ ({a, b, c} : Finset E)) :
    ∃ (a' c' : E) (τ : ℝ), ({v, a', c'} : Finset E) = {a, b, c} ∧
      ({a', v, c'} : Finset E) = {a, b, c} ∧ a' ≠ v ∧ a' ≠ c' ∧ v ≠ c' ∧
      ε.toFun ![v, a', c'] = 1 ∧ ∀ s, triangleRim a' v c' s = triangleRim a b c (s + τ) := by
  have key : ∀ p q r : E, ε.toFun ![p, q, r] = -1 → ε.toFun ![q, p, r] = 1 := fun p q r h => by
    rw [ε.toFun_swap p q r, h]; rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · refine ⟨c, b, 2 / 3, ?_, ?_, hac.symm, hbc.symm, hab,
      key _ _ _ (by rw [toFun_cyclic ε b c v, toFun_cyclic ε v b c]; exact hε), fun s => ?_⟩
    · rw [Finset.pair_comm]
    · exact set_perm c v b
    · rw [triangleRim_rotate hbc hab.symm, triangleRim_rotate hab hac, add_assoc]
      norm_num
  · refine ⟨a, c, 0, ?_, rfl, hab, hac, hbc, key _ _ _ hε, fun s => by rw [add_zero]⟩
    exact Finset.insert_comm v a {c}
  · refine ⟨b, a, 1 / 3, ?_, (set_perm a b v).symm, hbc, hab.symm, hac.symm,
      key _ _ _ (by rw [toFun_cyclic ε a b v]; exact hε), fun s => triangleRim_rotate hab hac s⟩
    rw [Finset.pair_comm]
    exact (set_perm v a b)

variable {K : SimplicialComplex ℝ E} {X : Set E}

/-- A point of the middle third of a rim, in the corner. -/
theorem rimPoint_spec (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) {a b c z : E}
    (ht : ({a, b, c} : Finset E) ∈ (restrict K X).faces) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {s : ℝ} (hs : s ∈ Icc (1 / 6) (1 / 2)) (hz : z ∈ levelFibre K X {a, b, c}) :
    piecePoint K {a, b, c} (triangleRim a b c s) z ∈
        cornerPiece K X b ∩ levelPiece K X {a, b, c} ∧
      pathPlace K {a, b, c} {b, a} {b, c} (piecePoint K {a, b, c} (triangleRim a b c s) z) =
        3 * s - 1 / 2 ∧
      fibrePoint K {a, b, c} (piecePoint K {a, b, c} (triangleRim a b c s) z) = z :=
  ⟨(cornerPiece_inter_levelPiece_triangle hcard ht hab hac hbc).symm.subset
      ⟨(s, z), ⟨hs, hz⟩, rfl⟩, pathPlace_triangleRim hcard ht hab hac hbc hs hz⟩

variable [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame} {A : E → Bool → Set E}
  {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2} {reg : RowBlock ε F → Set E}
  {face : RowJoint ε F → Set E} {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ}
  {rim : RowBlock ε F → Fin 10 → Set E} {angle : RowBlock ε F → Fin 10 → E → Circle}
  (P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ))

/-- The charts of the pieces of the triangles over circles `φ`, and the segments from `lo` to `hi`
of the bands on their rims, with the places and the turns of the angles along them. -/
structure IsRowCharts (A : E → Bool → Set E) (φ : Triangle (restrict K X) → Circle → E)
    (chart : Triangle (restrict K X) → ℂ × Circle → E) (lo hi : RowBlock ε F → Fin 10 → ℝ)
    (place turn : RowBlock ε F → Fin 10 → ℝ → ℝ) (base : RowBlock ε F → Fin 10 → E → Circle) :
    Prop where
  listing : ∀ Δ, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Δ.1 = {a, b, c} ∧
    ε.toFun ![a, b, c] = -1 ∧ ∀ (s : ℝ) w, chart Δ (Circle.exp (2 * π * s), w) =
      piecePoint K Δ.1 (triangleRim a b c s) (φ Δ w)
  bijOn_chart : ∀ Δ, BijOn (chart Δ) (closedBall 0 1 ×ˢ univ) (levelPiece K X Δ.1)
  continuousOn_chart : ∀ Δ, ContinuousOn (chart Δ) (closedBall 0 1 ×ˢ univ)
  chart_eq_imp : ∀ Δ Δ', ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle),
    ∀ p' ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle),
      chart Δ p = chart Δ' p' → Δ = Δ' ∧ p = p'
  exists_region : ∀ Δ (z : ℂ) w, ‖z‖ = 1 → ∃ ξ, chart Δ (z, w) ∈ reg ξ
  segment : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, lo ξ a ≤ hi ξ a ∧ hi ξ a ≤ lo ξ a + 1 ∧
    ContinuousOn (place ξ a) (Icc (lo ξ a) (hi ξ a)) ∧ place ξ a (lo ξ a) ≤ 1 / 4 ∧
    3 / 4 ≤ place ξ a (hi ξ a)
  mem_rim : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ (w : Circle) (y : E),
    y = chart (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * t) : ℂ), w) →
      y ∈ reg ξ ∧ y ∈ rim ξ a ∧ (P ξ).picture y = toSphereThree
        (ribbonTube ((blockPattern ε F ξ).arcs.arc a) (place ξ a t, (angle ξ a y : ℂ)))
  segment_disjoint : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, ∀ η, ∀ b ∈ blockArcSet ε F η,
    (arcStrand ε F ξ a).1 = (arcStrand ε F η b).1 → (ξ, a) ≠ (η, b) →
      Disjoint ((fun t => Circle.exp (2 * π * t)) '' Icc (lo ξ a) (hi ξ a))
        ((fun t => Circle.exp (2 * π * t)) '' Ioo (lo η b) (hi η b))
  chart_region : ∀ ξ Δ (z : ℂ) w, ‖z‖ ≤ 1 → chart Δ (z, w) ∈ reg ξ →
    ∃ a ∈ blockArcSet ε F ξ, (arcStrand ε F ξ a).1 = Δ ∧
      ∃ t ∈ Icc (lo ξ a) (hi ξ a), z = Circle.exp (2 * π * t)
  continuous_turn : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, Continuous (turn ξ a)
  turn_sub : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ,
    turn ξ a (hi ξ a) - turn ξ a (lo ξ a) = -((blockShape ε F ξ).halves a : ℝ) / 2
  angle_eq : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ w : Circle,
    angle ξ a (chart (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * t) : ℂ), w)) =
      Circle.exp (2 * π * turn ξ a t) * base ξ a (φ (arcStrand ε F ξ a).1 w)
  continuousOn_base : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ,
    ContinuousOn (base ξ a) (levelFibre K X (arcStrand ε F ξ a).1.1)
  injOn_base : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ,
    InjOn (base ξ a) (levelFibre K X (arcStrand ε F ξ a).1.1)
  base_im_iff : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ,
    ∀ z ∈ levelFibre K X (arcStrand ε F ξ a).1.1,
      ((base ξ a z : ℂ).im = 0 ↔ z ∈ A (blockVertex ε F ξ) true ∩ A (blockVertex ε F ξ) false)

variable {P}

/-- **The charts of a row**: the rims of the triangles run as the arcs. -/
theorem IsCornerPictures.exists_isRowCharts [FiniteDimensional ℝ E]
    (h : IsCornerPictures K X ε F A ends reg face coord rim angle P) (hK : K.faces.Finite)
    (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hT : IsSpineComplex (restrict K X))
    (hends : ∀ v t, (ends v t false : Finset E) ∪ ends v t true = t)
    {φ : Triangle (restrict K X) → Circle → E} (hφ : ∀ Δ, Continuous (φ Δ))
    (hφ' : ∀ Δ, BijOn (φ Δ) univ (levelFibre K X Δ.1)) :
    ∃ (chart : Triangle (restrict K X) → ℂ × Circle → E) (lo hi : RowBlock ε F → Fin 10 → ℝ)
      (place turn : RowBlock ε F → Fin 10 → ℝ → ℝ)
      (base : RowBlock ε F → Fin 10 → E → Circle),
      IsRowCharts P A φ chart lo hi place turn base := by
  classical
  -- the listings and the charts
  have hlist : ∀ Δ : Triangle (restrict K X), ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Δ.1 = {a, b, c} ∧
      ε.toFun ![a, b, c] = -1 := fun Δ => by
    obtain ⟨a, b, c, hab, hac, hbc, e⟩ := Finset.card_eq_three.1 Δ.2.2
    rcases ε.toFun_eq_one_or _ (isOrderedFace_triple.2 ⟨hab, hac, hbc, e ▸ Δ.2.1⟩) with h1 | h1
    · exact ⟨a, c, b, hac, hab, hbc.symm, e.trans (by rw [Finset.pair_comm]),
        by rw [ε.toFun_swap_last a b c, h1]⟩
    · exact ⟨a, b, c, hab, hac, hbc, e, h1⟩
  choose pa pb pc hab hac hbc hΔ hε using hlist
  choose χ hχc hχb hχe hχn using fun Δ => exists_triangleChart hcard (hΔ Δ ▸ Δ.2.1) hK (hab Δ)
    (hac Δ) (hbc Δ) (hφ Δ) (hΔ Δ ▸ hφ' Δ)
  have hmemV : ∀ ξ, ({blockVertex ε F ξ} : Finset E) ∈ (restrict K X).faces ∧
      ∀ j : BlockBand ε F ξ, blockVertex ε F ξ ∈ (bandTriangle ε F ξ j).1 := fun ξ => by
    obtain ⟨y, hy⟩ := exists_isNode_blockVertex ε F ξ
    obtain ⟨t⟩ := exists_vertexTree ε F hT hy
    have hv := t.mem_bandTriangle hT ⟨ξ, rfl⟩
    exact ⟨(restrict K X).down_closed (bandTriangle ε F ξ (Classical.arbitrary _)).2.1
      (Finset.singleton_subset_iff.2 (hv _)) (Finset.singleton_nonempty _), hv⟩
  -- the segments
  have hseg : ∀ ξ a, ∃ (a' c' : E) (τ x₀ x₁ : ℝ) (pl tu : ℝ → ℝ) (ba : E → Circle),
      ∀ ha : a ∈ blockArcSet ε F ξ,
        ({blockVertex ε F ξ, a', c'} : Finset E) = (arcStrand ε F ξ a).1.1 ∧
        ({a', blockVertex ε F ξ, c'} : Finset E) = (arcStrand ε F ξ a).1.1 ∧
        a' ≠ blockVertex ε F ξ ∧ a' ≠ c' ∧ blockVertex ε F ξ ≠ c' ∧
        ε.toFun ![blockVertex ε F ξ, a', c'] = 1 ∧
        (∀ s, triangleRim a' (blockVertex ε F ξ) c' s =
          triangleRim (pa (arcStrand ε F ξ a).1) (pb (arcStrand ε F ξ a).1)
            (pc (arcStrand ε F ξ a).1) (s + τ)) ∧
        x₀ < x₁ ∧ IsBandSegment P A (blockVertex ε F ξ) a' c' ξ
          ⟨a, (mem_blockArcSet ε F ξ).1 ha⟩ x₀ x₁ pl tu ba := by
    intro ξ a
    by_cases ha : a ∈ blockArcSet ε F ξ
    · have hv : blockVertex ε F ξ ∈ (arcStrand ε F ξ a).1.1 :=
        (hmemV ξ).2 ⟨a, (mem_blockArcSet ε F ξ).1 ha⟩
      rw [hΔ] at hv
      obtain ⟨a', c', τ, e, e', n₁, n₂, n₃, h1, hrot⟩ :=
        exists_corner_listing ε (hab _) (hac _) (hbc _) (hε _) hv
      rw [← hΔ] at e e'
      obtain ⟨x₀, x₁, pl, tu, ba, hs, hlt⟩ := h.exists_bandSegment hcard hT hends
        (hφ (arcStrand ε F ξ a).1) (e ▸ hφ' _)
        ⟨e ▸ (arcStrand ε F ξ a).1.2.1, by simp, e ▸ (arcStrand ε F ξ a).1.2.2⟩ h1 rfl
        ⟨a, (mem_blockArcSet ε F ξ).1 ha⟩ e.symm
      exact ⟨a', c', τ, x₀, x₁, pl, tu, ba, fun _ => ⟨e, e', n₁, n₂, n₃, h1, hrot, hlt, hs⟩⟩
    · exact ⟨0, 0, 0, 0, 0, id, id, fun _ => 1, fun h => absurd h ha⟩
  choose sa sc τ x₀ x₁ pl tu ba hS using hseg
  let σ : RowBlock ε F → Fin 10 → ℝ → ℝ := fun ξ a t => 3 * (t - τ ξ a) - 1 / 2
  let lo : RowBlock ε F → Fin 10 → ℝ := fun ξ a => τ ξ a + 1 / 6 + x₀ ξ a / 3
  let hi : RowBlock ε F → Fin 10 → ℝ := fun ξ a => τ ξ a + 1 / 6 + x₁ ξ a / 3
  have hσ : ∀ ξ a t, t ∈ Icc (lo ξ a) (hi ξ a) ↔ σ ξ a t ∈ Icc (x₀ ξ a) (x₁ ξ a) := fun ξ a t => by
    simp only [σ, lo, hi, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  -- the point over a parameter of a segment
  have hpoint : ∀ ξ a (ha : a ∈ blockArcSet ε F ξ), ∀ x ∈ Icc (0 : ℝ) 1, ∀ w : Circle,
      χ (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * (τ ξ a + 1 / 6 + x / 3)) : ℂ), w) ∈
          cornerPiece K X (blockVertex ε F ξ) ∩
            levelPiece K X {blockVertex ε F ξ, sa ξ a, sc ξ a} ∧
        pathPlace K {blockVertex ε F ξ, sa ξ a, sc ξ a} {blockVertex ε F ξ, sa ξ a}
          {blockVertex ε F ξ, sc ξ a}
          (χ (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * (τ ξ a + 1 / 6 + x / 3)) : ℂ), w)) = x ∧
        fibrePoint K {blockVertex ε F ξ, sa ξ a, sc ξ a}
          (χ (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * (τ ξ a + 1 / 6 + x / 3)) : ℂ), w)) =
            φ (arcStrand ε F ξ a).1 w := by
    intro ξ a ha x hx w
    obtain ⟨e, e', n₁, n₂, n₃, -, hrot, -⟩ := hS ξ a ha
    have hz := e' ▸ (hφ' (arcStrand ε F ξ a).1).mapsTo (mem_univ w)
    obtain ⟨h1, h2, h3⟩ := rimPoint_spec hcard (e' ▸ (arcStrand ε F ξ a).1.2.1) n₁ n₂ n₃
      (s := 1 / 6 + x / 3) ⟨by linarith [hx.1], by linarith [hx.2]⟩ hz
    rw [e', hrot, show (1 / 6 + x / 3 + τ ξ a : ℝ) = τ ξ a + 1 / 6 + x / 3 by ring] at h1 h2 h3
    rw [hχe, ← hΔ, e]
    exact ⟨h1, h2.trans (by ring), h3⟩
  have hseg' : ∀ ξ a, a ∈ blockArcSet ε F ξ → ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ w : Circle,
      σ ξ a t ∈ Icc (0 : ℝ) 1 ∧
      χ (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * t) : ℂ), w) ∈ rim ξ a ∧
      pathPlace K {blockVertex ε F ξ, sa ξ a, sc ξ a} {blockVertex ε F ξ, sa ξ a}
        {blockVertex ε F ξ, sc ξ a}
        (χ (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * t) : ℂ), w)) = σ ξ a t ∧
      fibrePoint K {blockVertex ε F ξ, sa ξ a, sc ξ a}
        (χ (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * t) : ℂ), w)) =
          φ (arcStrand ε F ξ a).1 w := by
    intro ξ a ha t ht w
    obtain ⟨-, -, -, -, -, -, -, hlt, hs⟩ := hS ξ a ha
    have hx : σ ξ a t ∈ uIcc (x₀ ξ a) (x₁ ξ a) := by
      rw [uIcc_of_le hlt.le]; exact (hσ ξ a t).1 ht
    have hI := uIcc_subset_Icc hs.mem₀ hs.mem₁ hx
    obtain ⟨h1, h2, h3⟩ := hpoint ξ a ha _ hI w
    rw [show τ ξ a + 1 / 6 + σ ξ a t / 3 = t by simp only [σ]; ring] at h1 h2 h3
    exact ⟨hI, (hs.mem_rim_iff _).2 ⟨h1, h2.symm ▸ hx⟩, h2, h3⟩
  refine ⟨χ, lo, hi, fun ξ a t => pl ξ a (σ ξ a t), fun ξ a t => tu ξ a (σ ξ a t), ba,
    fun Δ => ⟨pa Δ, pb Δ, pc Δ, hab Δ, hac Δ, hbc Δ, hΔ Δ, hε Δ, fun s w => by rw [hχe, ← hΔ]⟩,
    fun Δ => hΔ Δ ▸ hχb Δ, hχc, fun Δ Δ' p hp p' hp' e => ?_, fun Δ z w hz => ?_,
    fun ξ a ha => ?_, fun ξ a ha t ht w y hy => ?_, fun ξ a ha η b hb hlab hne => ?_,
    fun ξ Δ z w hz hy => ?_, fun ξ a ha => ?_, fun ξ a ha => ?_, fun ξ a ha t ht w => ?_,
    fun ξ a ha => ?_, fun ξ a ha => ?_, fun ξ a ha => ?_⟩
  · obtain rfl : Δ = Δ' := by
      by_contra hne
      have h1 := hΔ Δ ▸ (hχb Δ).mapsTo hp
      have h2 := hΔ Δ' ▸ (hχb Δ').mapsTo hp'
      exact disjoint_left.1 (disjoint_levelPiece_triangle hcard Δ.2.1 Δ'.2.1 Δ.2.2 Δ'.2.2
        fun e => hne (Subtype.ext e)) h1 (e ▸ h2)
    exact ⟨rfl, (hχb Δ).injOn hp hp' e⟩
  · obtain ⟨v, hv, hy⟩ := (hχn Δ z w hz.le).2 hz
    obtain ⟨ξ, -, hξ⟩ := h.cover v hv _ hy
    exact ⟨ξ, hξ⟩
  · obtain ⟨-, -, -, -, -, -, -, hlt, hs⟩ := hS ξ a ha
    refine ⟨by simp only [lo, hi]; linarith, by simp only [lo, hi]; linarith [hs.mem₀.1, hs.mem₁.2],
      hs.continuousOn.comp (by fun_prop) fun t ht => ?_, ?_, ?_⟩
    · rw [uIcc_of_le hlt.le]; exact (hσ ξ a t).1 ht
    · convert hs.le₀ using 2; simp only [σ, lo]; ring
    · convert hs.le₁ using 2; simp only [σ, hi]; ring
  · subst hy
    obtain ⟨-, hr, hp, -⟩ := hseg' ξ a ha t ht w
    refine ⟨h.rim_subset ξ a ha hr, hr, ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, hs⟩ := hS ξ a ha
    rw [hs.picture_eq _ hr, hp]
  · -- two segments with a common point inside the second
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
    obtain ⟨-, hr, hp, -⟩ := hseg' ξ a ha t ht 1
    obtain ⟨-, hr', hp', -⟩ := hseg' η b hb t' (Ioo_subset_Icc_self ht') 1
    simp only at e
    rw [← hlab, e] at hr' hp'
    obtain ⟨e₁, -, na₁, na₂, na₃, hE₁, -, hlt, hs⟩ := hS ξ a ha
    obtain ⟨e₂, -, -, -, -, hE₂, -, hlt', hs'⟩ := hS η b hb
    have hx' : σ η b t' ∈ Ioo (x₀ η b) (x₁ η b) := by
      simp only [σ, lo, hi, mem_Ioo] at ht' ⊢
      constructor <;> linarith
    have hy := ((hs.mem_rim_iff _).1 hr).1
    have hy' := ((hs'.mem_rim_iff _).1 hr').1
    have ht₂ : ({blockVertex ε F η, sa η b, sc η b} : Finset E) ∈
        facesAt K X (blockVertex ε F η) 3 :=
      ⟨e₂ ▸ (arcStrand ε F η b).1.2.1, by simp, e₂ ▸ (arcStrand ε F η b).1.2.2⟩
    by_cases hv : blockVertex ε F ξ = blockVertex ε F η
    · -- at one vertex the paths are one
      have hsame : sa ξ a = sa η b ∧ sc ξ a = sc η b := by
        have mem : ∀ u, u ∈ ({blockVertex ε F η, sa η b, sc η b} : Finset E) →
            u = blockVertex ε F η ∨ u = sa η b ∨ u = sc η b := fun u => by simp
        have q₁ := mem (sa ξ a) (by rw [e₂, ← hlab, ← e₁]; simp)
        have q₂ := mem (sc ξ a) (by rw [e₂, ← hlab, ← e₁]; simp)
        rw [← hv] at q₁ q₂
        rcases q₁.resolve_left na₁ with q | q <;> rcases q₂.resolve_left na₃.symm with q' | q'
        · exact absurd (q.trans q'.symm) na₂
        · exact ⟨q, q'⟩
        · -- the other way round the orientation would change
          rw [q, q', hv, ε.toFun_swap_last _ (sa η b) (sc η b), hE₂] at hE₁
          norm_num at hE₁
        · exact absurd (q.trans q'.symm) na₂
      have hv' := hv
      rw [hv, hsame.1, hsame.2] at hp hy hs
      have hxeq : σ ξ a t = σ η b t' := hp.symm.trans hp'
      have hmem : σ η b t' ∈ uIcc (x₀ ξ a) (x₁ ξ a) :=
        hxeq ▸ hp ▸ ((hs.mem_rim_iff _).1 hr).2
      rw [uIcc_of_le hlt.le] at hmem
      have huniq := fun w₁ w₂ => hs.eq_of_mem_inter (x := w₁) (x' := w₂) hcard ht₂ h hT
        (hφ (arcStrand ε F η b).1) (e₂ ▸ hφ' _) hs' hv' (fun e => hne (by
          obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
          exact Prod.ext rfl (congrArg Subtype.val (eq_of_heq e))))
      simp only [uIcc_of_le hlt.le, uIcc_of_le hlt'.le] at huniq
      rcases hmem.1.eq_or_lt with g | g
      · rcases le_or_gt (x₁ ξ a) (x₁ η b) with g' | g'
        · linarith [huniq _ (x₁ ξ a) ⟨hmem, Ioo_subset_Icc_self hx'⟩
            ⟨⟨hlt.le, le_rfl⟩, ⟨by linarith [hx'.1], g'⟩⟩]
        · linarith [huniq _ (x₁ η b) ⟨hmem, Ioo_subset_Icc_self hx'⟩
            ⟨⟨by linarith [hx'.2], g'.le⟩, ⟨hlt'.le, le_rfl⟩⟩, hx'.2]
      · rcases le_or_gt (x₀ ξ a) (x₀ η b) with g' | g'
        · linarith [huniq _ (x₀ η b) ⟨hmem, Ioo_subset_Icc_self hx'⟩
            ⟨⟨g', by linarith [hx'.1, hmem.2]⟩, ⟨le_rfl, hlt'.le⟩⟩, hx'.1]
        · linarith [huniq _ (x₀ ξ a) ⟨hmem, Ioo_subset_Icc_self hx'⟩
            ⟨⟨le_rfl, hlt.le⟩, ⟨g'.le, by linarith [hx'.2]⟩⟩]
    · obtain ⟨he, hf⟩ := mem_facesAt_of_mem_inter hcard (hmemV η).1 (hmemV ξ).1 (Ne.symm hv)
        ⟨hy'.1, hy.1⟩
      obtain ⟨hA, hC, -, hu⟩ := pair_mem_facesAt ht₂
      have hsub := subset_of_mem_levelFibre he.1 hcard ⟨hf, hy'.2⟩
      rcases eq_or_eq_of_subset he hA hC (hsub.trans hu.symm.subset) with q | q <;> rw [q] at hf
      · have := (mem_levelFibre_iff_pathPlace hcard ht₂ hA hC hu hy').1 hf
        rw [hp'] at this
        linarith [hx'.1, hs'.mem₀.1]
      · have := (mem_levelFibre_iff_pathPlace hcard ht₂ hC hA (by rw [Finset.union_comm, hu])
          hy').1 hf
        rw [pathPlace_swap, hp', sub_eq_zero] at this
        linarith [hx'.2, hs'.mem₁.2]
  · have hy1 : ‖z‖ = 1 := (hχn Δ z w hz).1 ⟨_, (hmemV ξ).1, h.reg_subset ξ hy⟩
    have hzD : (z, w) ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle) :=
      ⟨mem_closedBall_zero_iff.2 hz, mem_univ w⟩
    have hyL := hΔ Δ ▸ (hχb Δ).mapsTo hzD
    obtain ⟨j, hj, hr⟩ := h.exists_rim ξ Δ.1 Δ.2.1 Δ.2.2 _ ⟨hy, hyL⟩
    have ha : (j : Fin 10) ∈ blockArcSet ε F ξ := (mem_blockArcSet ε F ξ).2 j.2
    obtain rfl : (arcStrand ε F ξ j).1 = Δ := Subtype.ext hj
    obtain ⟨e, -, -, -, -, -, -, hlt, hs⟩ := hS ξ j ha
    obtain ⟨hmem, hx⟩ := (hs.mem_rim_iff _).1 hr
    set x := pathPlace K {blockVertex ε F ξ, sa ξ j, sc ξ j} {blockVertex ε F ξ, sa ξ j}
      {blockVertex ε F ξ, sc ξ j} (χ (arcStrand ε F ξ j).1 (z, w))
    obtain ⟨h1, h2, h3⟩ := hpoint ξ j ha x (uIcc_subset_Icc hs.mem₀ hs.mem₁ hx) w
    rw [uIcc_of_le hlt.le] at hx
    refine ⟨j, ha, rfl, τ ξ j + 1 / 6 + x / 3, ⟨by simp only [lo]; linarith [hx.1],
      by simp only [hi]; linarith [hx.2]⟩, ?_⟩
    have hzw : (((Circle.exp (2 * π * (τ ξ j + 1 / 6 + x / 3)) : Circle) : ℂ), w) ∈
        closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle) :=
      ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, mem_univ w⟩
    obtain ⟨t₀, ht₀⟩ := exists_exp_turns (⟨z, mem_sphere_zero_iff_norm.2 hy1⟩ : Circle)
    have ht₃ : ({blockVertex ε F ξ, sa ξ j, sc ξ j} : Finset E) ∈
        facesAt K X (blockVertex ε F ξ) 3 :=
      ⟨e ▸ (arcStrand ε F ξ j).1.2.1, by simp, e ▸ (arcStrand ε F ξ j).1.2.2⟩
    obtain ⟨hA, hC, -, hu⟩ := pair_mem_facesAt ht₃
    have hfib : fibrePoint K {blockVertex ε F ξ, sa ξ j, sc ξ j}
        (χ (arcStrand ε F ξ j).1 (z, w)) = φ (arcStrand ε F ξ j).1 w := by
      have hzt : z = Circle.exp (2 * π * t₀) := congrArg Subtype.val ht₀.symm
      rw [hzt, hχe, e, hΔ]
      exact (piecePoint_triangleWeights hcard (hΔ _ ▸ (arcStrand ε F ξ j).1.2.1) (hab _) (hac _)
        (hbc _) (rimWeights_spec t₀).1 (hΔ _ ▸ (hφ' _).mapsTo (mem_univ w))).2.2
    exact congrArg Prod.fst ((hχb _).injOn hzD hzw ((bijOn_pathPlace hcard ht₃ hA hC hu).injOn hmem h1
      (Prod.ext h2.symm (hfib.trans h3.symm))))
  · exact (hS ξ a ha).2.2.2.2.2.2.2.2.continuous_turn.comp (by fun_prop)
  · convert (hS ξ a ha).2.2.2.2.2.2.2.2.turn_sub using 3 <;> simp only [σ, lo, hi] <;> ring
  · obtain ⟨-, hr, hp, hf⟩ := hseg' ξ a ha t ht w
    rw [(hS ξ a ha).2.2.2.2.2.2.2.2.angle_eq _ hr, hp, hf]
  · obtain ⟨e, -, -, -, -, -, -, -, hs⟩ := hS ξ a ha
    exact e ▸ hs.continuousOn_base
  · obtain ⟨e, -, -, -, -, -, -, -, hs⟩ := hS ξ a ha
    exact e ▸ hs.injOn_base
  · obtain ⟨e, -, -, -, -, -, -, -, hs⟩ := hS ξ a ha
    exact e ▸ hs.base_im_iff

end Canon.ShadowRow

end
