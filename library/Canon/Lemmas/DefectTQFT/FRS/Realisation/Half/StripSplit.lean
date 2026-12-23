/-
A diagram that draws a normal strip has a line to the right of a vertical.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripShape
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripWord

/-!
# The line of a drawn strip

The ribbons on or right of the vertical of a normal strip are the tail of a planar diagram with a
line.  Below the field two ribbons of the tail pass a vertex on the line, above it one, so the
number of further points tells the stage of the vertex.

## Main results

* `DefectTQFT.FRS.IsStripDrawing.coupon_cases`: the coupons of a drawn strip.
* `DefectTQFT.FRS.IsStripDrawing.isLineSplit`: the drawing has a line.
* `DefectTQFT.FRS.IsStripDrawing.mem_tailTrace_iff_le`: its tail at the edges.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous Function
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (IsNetworkCoupon bottomHeight linePassing tailTrace row)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

namespace IsStripDrawing

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}
  {N : Network X} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {ℓ : ℝ} {src tgt : Mod C A}
  {B B' : Boundary C} {T : Diagram B B'} (hT : IsStripDrawing Γ N T)

include hT

/-- The coupons are vertices and edges left of the line, or they cross it, vertices of the
boundary or fields, with their legs on the line or on its sides. -/
theorem coupon_cases (h : IsHalfStrip Γ N a b ℓ src tgt) (c : Fin T.graph.coupons) :
    (IsNetworkCoupon A T c ∧ ∀ q ∈ unitSquare, (T.plaque c q).2.1 < ℓ) ∨
    ∃ c₀, ShowsCoupon Γ N T c c₀ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (T.plaque c (0, t)).2.1 < ℓ) ∧
      (∃ q ∈ unitSquare, q.2 = 0 ∧ (T.plaque c q).2 = (ℓ, bottomHeight T c)) ∧
      ∃ (as : List (Fin T.graph.ribbons)) (r : Fin T.graph.ribbons),
        T.graph.legs c true = (as ++ [r]).map (fun x => (x, false)) ∧
          (∀ x ∈ as, (T.strand x 0).2.1 < ℓ) ∧ (T.strand r 0).2.1 = ℓ ∧
          ((∃ y x, N.kind c₀ = .boundaryVertex y ∧ T.graph.legs c false = [(x, true)] ∧
              (T.strand x 0).2.1 = ℓ ∧ T.colouring.ribbon x = (X.segmentLabel y).X ∧
              T.colouring.ribbon r = (X.segmentLabel y).X ∧
              Arrow.mk (T.colouring.coupon c) =
                Arrow.mk (boundaryFan A (X.segmentLabel y).X as.length)) ∨
            ∃ β x x', N.kind c₀ = .boundaryField β ∧
              T.graph.legs c false = [(x, true), (x', true)] ∧ as = [] ∧
              (T.strand x 0).2.1 = ℓ ∧ ℓ < (T.strand x' 0).2.1 ∧
              T.colouring.ribbon x = (X.bdrySource β).X ∧
              T.colouring.ribbon x' = X.bdryColour β ∧
              T.colouring.ribbon r = (X.bdryTarget β).X ∧
              Arrow.mk (T.colouring.coupon c) = Arrow.mk (X.bdryField β)) := by
  obtain ⟨c₀, hc⟩ := hT.exists_showsCoupon c
  have hu := hT.isUprightDiagram h
  rcases h.coupon c₀ hc.inside with ⟨hf, hleft⟩ | ⟨hb, x₀, hx₀, hcross, -⟩
  · refine Or.inl ⟨?_, fun q hq => ?_⟩
    · have hL : ∀ top, T.graph.legs c top =
          ((T.graph.legs c top).map Prod.fst).map fun x => (x, !top) := fun top =>
        FrobeniusNetwork.eq_map_fst fun p hp => hu.ends p.1 p.2 c top hp
      have hlf := (hc.legs false).length_eq
      have hlt := (hc.legs true).length_eq
      rcases hf with ⟨k', top, hk, ⟨h₁, h₂⟩, h₃⟩ | ⟨x, y, ⟨h₁, h₂⟩, h₃⟩ <;> rw [h₁] at hlf <;>
        rw [h₂] at hlt
      · exact Or.inl ⟨k', (T.graph.legs c true).map Prod.fst,
          by rw [List.length_map, hlt, List.length_map, hk], List.length_eq_zero_iff.1 hlf,
          hL true, hc.arrow.trans h₃⟩
      · obtain ⟨p, p', hl⟩ := List.length_eq_two.1 hlf
        refine Or.inr ⟨p.1, p'.1, ?_, List.length_eq_zero_iff.1 hlt, hc.arrow.trans h₃⟩
        rw [hL false, hl]
        rfl
    · rw [hc.point q hq]
      exact hleft q hq
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨as, r, htop, has, hr⟩ := hT.top_legs h hc hx₀ hcross
  refine Or.inr ⟨c₀, hc, fun t ht => ?_, ?_, as, r, htop, has, hr, ?_⟩
  · rw [hc.point _ ⟨h0, ht⟩]
    exact (hcross _ ⟨h0, ht⟩).1.2 hx₀.1
  · have hp : ((x₀, (0 : ℝ)) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, h0⟩
    obtain ⟨l, w, bt, tp, -, -, hrect⟩ := hc.rect
    refine ⟨_, hp, rfl, Prod.ext ?_ ?_⟩
    · rw [hc.point _ hp]
      exact (hcross _ hp).2.2 rfl
    · rw [bottomHeight, hrect _ hp, hrect _ ⟨h0, h0⟩]
  -- the colour of the last leg on top
  have hlast : ∀ {top : List (Fin N.graph.ribbons)} {r₀ : Fin N.graph.ribbons},
      N.graph.legs c₀ true = (top ++ [r₀]).map (fun x => (x, false)) →
        as.length = top.length ∧ T.colouring.ribbon r = N.colouring.ribbon r₀ := by
    intro top r₀ he
    have hl := hc.legs true
    rw [htop, he, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hl
    have hlen : as.length = top.length := by simpa using hl.length_eq
    have hd := List.forall₂_drop_append _ _ _ hl
    rw [← hlen, List.drop_left] at hd
    exact ⟨hlen, (List.forall₂_cons.1 hd).1.2.2⟩
  -- a leg at the bottom
  have hbot : ∀ {p : Fin T.graph.ribbons × Bool} {r₀ : Fin N.graph.ribbons},
      (p.2 = true ∧ N.strand r₀ (level true) = (Γ (T.strand p.1 (level p.2)).2, 0) ∧
        T.colouring.ribbon p.1 = N.colouring.ribbon r₀) →
      p = (p.1, true) ∧ (N.EndsAsModule r₀ → (T.strand p.1 0).2.1 = ℓ) ∧
        ((∃ β, N.IsBoundaryLeg β r₀) → ℓ < (T.strand p.1 0).2.1) := by
    intro p r₀ hp
    obtain ⟨h1, h2⟩ := hT.leg_iff h (p₀ := (r₀, true)) hp.2.1
    obtain ⟨s1, s2, -⟩ := hT.side_const h p.1
      (show level p.2 ∈ Icc (0 : ℝ) 1 by cases p.2 <;> simp [level])
    exact ⟨Prod.ext rfl hp.1, fun e => s1.1 (h1.1 e), fun e => s2.1 (h2.1 e)⟩
  rcases hb with ⟨y, hk, x, x', top, ⟨h₁, h₂⟩, hx, hx', -, harr⟩ |
    ⟨β, hk, bot, top, ⟨h₁, h₂⟩, hbc, htc, harr⟩
  · obtain ⟨hlen, hcol⟩ := hlast h₂
    refine Or.inl ⟨y, ?_⟩
    have hl := hc.legs false
    rw [h₁] at hl
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.1 hl.length_eq
    rw [hp] at hl
    obtain ⟨hp1, -⟩ := List.forall₂_cons.1 hl
    obtain ⟨hpe, hm, -⟩ := hbot hp1
    exact ⟨p.1, hk, by rw [hp, ← hpe],
      hm ⟨c₀, Or.inl ⟨y, hk⟩, by rw [h₁]; rfl⟩, hp1.2.2.trans hx, hcol.trans hx',
      by rw [hlen]; exact hc.arrow.trans harr⟩
  · rw [hk] at hbc htc harr
    obtain ⟨t₀, rfl, ht₀⟩ : ∃ t₀, top = [] ++ [t₀] ∧
        N.colouring.ribbon t₀ = (X.bdryTarget β).X := by
      obtain ⟨t₀, rfl⟩ := List.length_eq_one_iff.1
        (show top.length = 1 by simpa [CouponKind.top] using congrArg List.length htc)
      exact ⟨t₀, rfl, by simpa [CouponKind.top] using htc⟩
    obtain ⟨hlen, hcol⟩ := hlast h₂
    obtain ⟨u₀, u₁, rfl⟩ := List.length_eq_two.1
      (show bot.length = 2 by simpa [CouponKind.bottom] using congrArg List.length hbc)
    simp only [CouponKind.bottom, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbc
    have hl := hc.legs false
    rw [h₁] at hl
    obtain ⟨p, p', hp⟩ := List.length_eq_two.1 hl.length_eq
    rw [hp] at hl
    obtain ⟨hp1, hl'⟩ := List.forall₂_cons.1 hl
    obtain ⟨hp2, -⟩ := List.forall₂_cons.1 hl'
    obtain ⟨hpe, hm, -⟩ := hbot hp1
    obtain ⟨hpe', -, hleg⟩ := hbot hp2
    exact Or.inr ⟨β, p.1, p'.1, hk, by rw [hp, ← hpe, ← hpe'],
      List.length_eq_zero_iff.1 hlen, hm ⟨c₀, Or.inr ⟨β, hk⟩, by rw [h₁]; rfl⟩,
      hleg ⟨β, c₀, hk, by rw [h₁]; rfl⟩, hp1.2.2.trans hbc.1, hp2.2.2.trans hbc.2,
      hcol.trans ht₀, hc.arrow.trans harr⟩

/-- The heights of a ribbon on or right of the line increase. -/
theorem strictMonoOn_height (h : IsNormalStrip Γ N a b ℓ src tgt) {r : Fin T.graph.ribbons}
    (hr : ℓ ≤ (T.strand r 0).2.1) :
    StrictMonoOn (fun s => (T.strand r s).2.2) (Icc (0 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (T.strand_contDiff r).continuous.snd.snd.continuousOn
    fun s hs => by
      rw [← TangleB.Curve.deriv_snd_snd ((T.strand_contDiff r).differentiable (by simp) s)]
      exact hT.rises h hr (interior_subset hs)

/-- A leg at a coupon left of the line is left of it. -/
theorem leg_lt (h : IsHalfStrip Γ N a b ℓ src tgt) {c : Fin T.graph.coupons}
    (hc : ∀ q ∈ unitSquare, (T.plaque c q).2.1 < ℓ) {r : Fin T.graph.ribbons} {e top : Bool}
    (hm : (r, e) ∈ T.graph.legs c top) : (T.strand r 0).2.1 < ℓ := by
  obtain ⟨x, hx, hp⟩ := FrobeniusNetwork.exists_leg_point T hm
  refine not_le.1 fun hle => ?_
  have hle' := (hT.side_const h r (show level e ∈ Icc (0 : ℝ) 1 by
    cases e <;> simp [level])).2.2.2 hle
  rw [hp] at hle'
  exact not_lt.2 hle' (hc _ ⟨hx, by cases top <;> simp [level]⟩)

/-- A ribbon right of the line ends at the field. -/
theorem exists_field_of_right (h : IsNormalStrip Γ N a b ℓ src tgt)
    (hB' : ∀ p ∈ B'.pts, p.1.2 ≤ ℓ) {r : Fin T.graph.ribbons} (hr : ℓ < (T.strand r 0).2.1) :
    ∃ d d₀ β, ShowsCoupon Γ N T d d₀ ∧ N.kind d₀ = .boundaryField β ∧
      CoversLineAt Γ N ℓ d₀ (bottomHeight T d) ∧ (T.strand r 1).2.2 = bottomHeight T d := by
  have hh := h.toIsHalfStrip
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr1 : ℓ < (T.strand r 1).2.1 := (hT.side_const hh r h1).2.1.2 hr
  by_cases hf : T.graph.IsFree (r, true)
  · obtain ⟨top, p, hp, -, -, hv⟩ := T.free_end _ hf
    have he : T.strand r 1 = (p.1.1, p.1.2, level top) := by simpa [level] using hv.1
    cases top
    · have hlt := hT.strictMonoOn_height h hr.le (left_mem_Icc.2 zero_le_one) h1 zero_lt_one
      have hnn := (hT.strand_mem r (left_mem_Icc.2 zero_le_one)).2.1
      simp only [he, level, Bool.false_eq_true, if_false] at hlt
      exact absurd hlt (not_lt.2 hnn)
    · rw [he] at hr1
      exact absurd hr1 (not_lt.2 (hB' p hp))
  simp only [RibbonGraphB.IsFree, not_and, not_forall, not_not] at hf
  obtain ⟨d, top, hd⟩ := hf (hT.annular r)
  have hu := hT.isUprightDiagram hh
  obtain rfl : top = false := by simpa using hu.ends _ _ _ _ hd
  rcases hT.coupon_cases hh d with ⟨-, hleft⟩ | ⟨d₀, hd₀, -, ⟨q, hq, -, hqe⟩, as, r', -, -, -,
    ⟨y, x, -, hbot, hx, -⟩ | ⟨β, x, x', hk, -⟩⟩
  · exact absurd (hT.leg_lt hh hleft hd) (not_lt.2 hr.le)
  · rw [hbot, List.mem_singleton, Prod.mk.injEq] at hd
    rw [hd.1, hx] at hr
    exact absurd hr (lt_irrefl _)
  · refine ⟨d, d₀, β, hd₀, hk, ?_, ?_⟩
    · simpa [hqe] using hd₀.covers (ℓ := ℓ) hq (by rw [hqe])
    · simpa [level] using hu.strand_level hd

/-- Above the field one ribbon on or right of the line passes a vertex on it. -/
theorem linePassing_eq_singleton (h : IsNormalStrip Γ N a b ℓ src tgt)
    (hB' : ∀ p ∈ B'.pts, p.1.2 ≤ ℓ) {c : Fin T.graph.coupons} {x : Fin T.graph.ribbons}
    (hbot : T.graph.legs c false = [(x, true)]) (hx : (T.strand x 0).2.1 = ℓ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (hq0 : q.2 = 0) (hqe : (T.plaque c q).2 = (ℓ, bottomHeight T c))
    (hb : FieldBelow Γ N ℓ (bottomHeight T c)) :
    linePassing T (fun r => ℓ ≤ (T.strand r 0).2.1) c = {x} := by
  have hh := h.toIsHalfStrip
  have hu := hT.isUprightDiagram hh
  ext r
  constructor
  · rintro ⟨hr, s, hs, hse⟩
    rcases eq_or_lt_of_le hr with e | e
    · have hP : T.strand r s = T.plaque c q := by
        obtain ⟨l, w, bt, tp, -, -, hrect⟩ := hu.upright c
        refine Prod.ext ?_ (Eq.trans (b := (ℓ, bottomHeight T c)) (Prod.ext ?_ hse) hqe.symm)
        · rw [(hT.inPlane r s hs).1, hrect q hq]
        · exact (hT.side_const hh r hs).1.2 e.symm
      obtain ⟨e', top, hm, -, hlev⟩ := T.strand_plaque r c s q hs hq hP
      cases top
      · rw [hbot, List.mem_singleton, Prod.mk.injEq] at hm
        exact hm.1
      · simp [hq0, level] at hlev
    · obtain ⟨d, d₀, β, hd, hk, -, he⟩ := hT.exists_field_of_right h hB' e
      obtain ⟨c₁, β', t', hk', ⟨hin', p, ⟨q', hq', rfl⟩, hpe⟩, ht'⟩ := hb
      obtain rfl : c₁ = d₀ := (h.field d₀ β hk hd.inside).2.2.2 c₁ β' hk' hin'
      rw [← hd.point q' hq'] at hpe
      obtain ⟨l, w, bt, tp, -, hlt, hrect⟩ := hd.rect
      have hdt : bottomHeight T d ≤ t' := by
        rw [show t' = (T.plaque d q').2.2 by rw [hpe], bottomHeight, hrect q' hq',
          hrect _ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩]
        have := mul_nonneg (sub_nonneg.2 hlt.le) hq'.2.1
        simp only [mul_zero, add_zero]
        linarith
      have hle := (hT.strictMonoOn_height h e.le).monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
      simp only [hse, he] at hle
      exact absurd (hle.trans hdt) (not_le.2 ht')
  · rintro rfl
    refine ⟨hx.ge, 1, right_mem_Icc.2 zero_le_one, ?_⟩
    simpa [level, bottomHeight] using
      hu.strand_level (show (r, true) ∈ T.graph.legs c false by simp [hbot])

/-- Below the field two ribbons on or right of the line pass a vertex on it. -/
theorem two_le_linePassing (h : IsNormalStrip Γ N a b ℓ src tgt)
    (hB' : ∀ p ∈ B'.pts, p.1.2 ≤ ℓ) (hB : ∃ p ∈ B.pts, ℓ < p.1.2) {c : Fin T.graph.coupons}
    {x : Fin T.graph.ribbons} (hbot : T.graph.legs c false = [(x, true)])
    (hx : (T.strand x 0).2.1 = ℓ) (hb : ¬ FieldBelow Γ N ℓ (bottomHeight T c)) :
    2 ≤ (linePassing T (fun r => ℓ ≤ (T.strand r 0).2.1) c).ncard := by
  have hh := h.toIsHalfStrip
  have hu := hT.isUprightDiagram hh
  obtain ⟨p, hp, hlt⟩ := hB
  obtain ⟨⟨r, e⟩, -, hre⟩ := T.boundary_covered false p hp
  have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hr : ℓ < (T.strand r 0).2.1 := (hT.side_const hh r hl).2.1.1 (by
    have : (T.strand r (level e)).2.1 = p.1.2 := by simp [hre]
    rwa [this])
  obtain ⟨d, d₀, β, hd, hk, hcov, he⟩ := hT.exists_field_of_right h hB' hr
  have hcd : bottomHeight T c ≤ bottomHeight T d :=
    not_lt.1 fun h' => hb ⟨d₀, β, _, hk, hcov, h'⟩
  have hmono := (hT.strictMonoOn_height h hr.le).monotoneOn
  have h0 : (T.strand r 0).2.2 ≤ 0 := by
    have := hmono (left_mem_Icc.2 zero_le_one) hl hl.1
    dsimp only at this hre
    rw [hre] at this
    simpa [level] using this
  have hc0 : 0 < bottomHeight T c :=
    (T.plaque_mem_openCube c (0, 0) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩).2.1
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc zero_le_one
    (T.strand_contDiff r).continuous.snd.snd.continuousOn
    (show bottomHeight T c ∈ Icc (T.strand r 0).2.2 (T.strand r 1).2.2 from
      ⟨h0.trans hc0.le, he ▸ hcd⟩)
  have hx1 := hu.strand_level (show (x, true) ∈ T.graph.legs c false by simp [hbot])
  have hne : x ≠ r := fun e' => by rw [← e', hx] at hr; exact lt_irrefl _ hr
  rw [← ncard_pair hne]
  refine ncard_le_ncard ?_ (toFinite _)
  rintro y (rfl | rfl)
  · exact ⟨hx.ge, 1, right_mem_Icc.2 zero_le_one, by simpa [level, bottomHeight] using hx1⟩
  · exact ⟨hr.le, s, hs, hse⟩

/-- **The drawing has a line.** -/
theorem isLineSplit (h : IsNormalStrip Γ N a b ℓ src tgt) (hlen : B.colWord.length = m)
    (hB' : ∀ p ∈ B'.pts, p.1.2 ≤ ℓ) (hB : m = 2 → ∃ p ∈ B.pts, ℓ < p.1.2) :
    FrobeniusNetwork.IsLineSplit A T (fun r => ℓ ≤ (T.strand r 0).2.1)
      (StripAbsorbs X (HasFieldIn Γ N) src B.colWord) ℓ := by
  have hh := h.toIsHalfStrip
  have hu := hT.isUprightDiagram hh
  have htail : ∀ r, ℓ ≤ (T.strand r 0).2.1 → ∀ s ∈ Icc (0 : ℝ) 1, ℓ ≤ (T.strand r s).2.1 :=
    fun r hr s hs => (hT.side_const hh r hs).2.2.2 hr
  have hother : ∀ r, ¬ ℓ ≤ (T.strand r 0).2.1 → ∀ s ∈ Icc (0 : ℝ) 1, (T.strand r s).2.1 < ℓ :=
    fun r hr s hs => not_le.1 fun h' => hr ((hT.side_const hh r hs).2.2.1 h')
  refine ⟨⟨hu, fun r _ _ _ _ => hT.dir r, fun r hr => hT.colour_left hh (not_le.1 hr),
    fun r hr => ⟨hT.dir r, fun s hs => hT.rises h hr hs⟩,
    fun r r' hr hr' s hs s' hs' _ => (hother r' hr' s' hs').trans_le (htail r hr s hs),
    fun c => ?_⟩, htail, hother, fun c r e top hm hr t ht => ?_, fun c r hm hr s hs => ?_⟩
  · rcases hT.coupon_cases hh c with ⟨hnet, hleft⟩ |
      ⟨c₀, hc, hedge, ⟨q, hq, hq0, hqe⟩, as, r, htop, has, hr, hcase⟩
    · exact Or.inl ⟨hnet.readsAsPieces, fun r e top hm => not_le.2 (hT.leg_lt hh hleft hm)⟩
    refine Or.inr (Or.inl
      ⟨fun r' hr' s hs t ht _ => (hedge t ht).trans_le (htail r' hr' s hs), ?_⟩)
    have hcov : CoversLineAt Γ N ℓ c₀ (bottomHeight T c) := by
      simpa [hqe] using hc.covers (ℓ := ℓ) hq (by rw [hqe])
    rcases hcase with ⟨y, x, hk, hbot, hx, hcx, hcr, harr⟩ |
      ⟨β, x, x', hk, hbot, rfl, hx, hx', hcx, hcx', hcr, harr⟩
    · refine ⟨[x], as, r, List.cons_ne_nil _ _, hbot, htop, by simp [hx], fun x' hx' =>
        not_le.2 (has x' hx'), hr.ge, fun rest g hg hn φ hφ => ?_⟩
      obtain ⟨hst, hss⟩ := h.stage c₀ y _ hk hcov
      suffices key : ∀ (M M' : C), M = (X.segmentLabel y).X → M' = (X.segmentLabel y).X →
          ∀ g : tensorList ([(M, true)].map signedObj) ⟶
            tensorList ((row A (List.replicate as.length true) ++ [(M', true)]).map signedObj),
          Arrow.mk g = Arrow.mk (boundaryFan A (X.segmentLabel y).X as.length) →
          ∀ φ, StripAbsorbs X (HasFieldIn Γ N) src B.colWord ([(M, true)] ++ rest) φ →
            ∃ φ', StripAbsorbs X (HasFieldIn Γ N) src B.colWord ((M', true) :: rest) φ' ∧
              φ ≫ FrobeniusNetwork.lineHom g rest ≫
                  (castIso signedObj (List.append_assoc _ _ _)).hom =
                FrobeniusNetwork.spreadTail A ((M', true) :: rest) φ' as.length from
        key _ _ hcx hcr g (hg.trans harr) φ hφ
      rintro _ _ rfl rfl g hg φ hφ
      refine ⟨φ, hφ, StripAbsorbs.fan hφ (fun e => hss fun hb => ?_)
        (fun β hβ hw hrest => ?_) _ g hg⟩
      · obtain ⟨d, β, -, hkd, ⟨hdin, -⟩, -⟩ := id hb
        rw [hT.linePassing_eq_singleton h hB' hbot hx hq hq0 hqe hb, ncard_singleton] at hn
        have hlen' : rest.length + 1 = m := (congrArg List.length e).trans hlen
        simp only [List.length_cons, List.length_nil] at hn
        have := (h.field d β hkd hdin).2.2.1
        omega
      · obtain ⟨d, hkd, hdin⟩ := hβ
        rw [(h.field d β hkd hdin).2.1]
        refine hst (by_contra fun hb => ?_)
        have h2 := hT.two_le_linePassing h hB' (hB (h.field d β hkd hdin).2.2.1) hbot hx hb
        have : rest.length = 0 := congrArg List.length hrest
        simp only [List.length_cons, List.length_nil] at hn
        omega
    · refine ⟨[x, x'], [], r, List.cons_ne_nil _ _, hbot, htop, by simp [hx, hx'.le],
        by simp, hr.ge, fun rest g hg _ φ hφ => ?_⟩
      suffices key : ∀ (M U M' : C), M = (X.bdrySource β).X → U = X.bdryColour β →
          M' = (X.bdryTarget β).X → ∀ g : tensorList ([(M, true), (U, true)].map signedObj) ⟶
            tensorList ((row A (List.replicate 0 true) ++ [(M', true)]).map signedObj),
          Arrow.mk g = Arrow.mk (X.bdryField β) →
          ∀ φ, StripAbsorbs X (HasFieldIn Γ N) src B.colWord ([(M, true), (U, true)] ++ rest) φ →
            ∃ φ', StripAbsorbs X (HasFieldIn Γ N) src B.colWord ((M', true) :: rest) φ' ∧
              φ ≫ FrobeniusNetwork.lineHom g rest ≫
                  (castIso signedObj (List.append_assoc _ _ _)).hom =
                FrobeniusNetwork.spreadTail A ((M', true) :: rest) φ' 0 from
        key _ _ _ hcx hcx' hcr g (hg.trans harr) φ hφ
      rintro _ _ _ rfl rfl rfl g hg φ hφ
      exact StripAbsorbs.field ⟨c₀, hk, hc.inside⟩ (h.field c₀ β hk hc.inside).1
        (by rw [hlen, (h.field c₀ β hk hc.inside).2.2.1]) hφ g hg
  · rcases hT.coupon_cases hh c with ⟨-, hleft⟩ | ⟨c₀, -, hedge, -⟩
    · exact absurd (hT.leg_lt hh hleft hm) (not_lt.2 hr)
    · exact hedge t ht
  · rcases hT.coupon_cases hh c with ⟨-, hleft⟩ | ⟨c₀, -, -, -, as, r', htop, has, hr', -⟩
    · exact absurd (hT.leg_lt hh hleft hm) (not_lt.2 hr)
    · rw [htop, List.mem_map] at hm
      obtain ⟨r'', hr'', e⟩ := hm
      obtain rfl : r'' = r := (Prod.mk.inj e).1
      rcases List.mem_append.1 hr'' with h' | h'
      · exact absurd (has _ h') (not_lt.2 hr)
      · obtain rfl := List.mem_singleton.1 h'
        exact (hT.side_const hh _ hs).1.2 hr'

/-- The points of the edges on the tail are those on or right of the line. -/
theorem mem_tailTrace_iff_le (h : IsHalfStrip Γ N a b ℓ src tgt) (top : Bool)
    {p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (hp : p ∈ (if top then B' else B).pts) :
    (p.1.2, level top) ∈ tailTrace T (fun r => ℓ ≤ (T.strand r 0).2.1) ↔ ℓ ≤ p.1.2 := by
  constructor
  · intro hm
    obtain ⟨r, hr, s, hs, e⟩ := mem_iUnion₂.1 hm
    have := (hT.side_const h r hs).2.2.2 hr
    rwa [congrArg Prod.fst e] at this
  · intro hle
    obtain ⟨⟨r, e⟩, -, hre⟩ := T.boundary_covered top p hp
    have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    have he : (T.strand r (level e)).2 = (p.1.2, level top) := congrArg Prod.snd hre
    refine mem_biUnion (show ℓ ≤ (T.strand r 0).2.1 from (hT.side_const h r hl).2.2.1 ?_)
      ⟨level e, hl, he⟩
    rw [congrArg Prod.fst he]
    exact hle

end IsStripDrawing

end DefectTQFT.FRS

end
