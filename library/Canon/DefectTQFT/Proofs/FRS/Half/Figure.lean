/-
The strip that a network nice in a half disc shows in a chart over it.
-/
import Canon.DefectTQFT.Proofs.FRS.Half.Sides
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Rim
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Leg
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.LineLabel

/-!
# The figure of a half disc chart

A column chart over a half disc has the line of depth `1` on a vertical; a network which is nice in
the half disc shows there straight lines near both edges and keeps its coupons in the open square.
It shows then a strip with a line: module ribbons rising on the vertical, coupons crossing it
upwards, the modules of the segments before and after the field, and only the ribbon of the field
on the right.

## Main definitions

* `DefectTQFT.FRS.IsHalfChart P W R Γ N a ℓ β`: such charts.
* `DefectTQFT.FRS.fieldSpan Γ N ℓ`: the places of the vertical covered by a field.

## Main results

* `DefectTQFT.FRS.exists_halfBottom`: the bottom places.
* `DefectTQFT.FRS.IsHalfChart.isHalfStrip`: the strip.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Disc)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- A chart over a half disc in which the network has its coupons in the open square and straight
lines near both edges, up from the places `a` and the vertical `ℓ` and down from the vertical and,
below an insertion, from `β`. -/
structure IsHalfChart (P : Model D) (W : Disc X.carrier) (R : ℝ) (Γ : ColumnChart X) (N : Network X)
    {n : ℕ} (a : Fin n → ℝ) (ℓ β : ℝ) : Prop where
  ball : IsHalfBall P W R N
  part : IsHalfDiscPart P N W
  sides : IsLineChart P Γ ℓ
  mem_reach : ∀ q ∈ Γ.dom, Γ q ∈ P.reach (halfBall W R)
  mem_line : ℓ ∈ Ioo (0 : ℝ) 1
  mem_leg : β ∈ Ioo ℓ 1
  strictMono : StrictMono a
  mem_top : ∀ i, a i ∈ Ioo (0 : ℝ) ℓ
  centre : ∃ t ∈ Ioo (0 : ℝ) 1, Γ (ℓ, t) = P.push W.centrePt
  inside : ∀ q ∈ columnRect, Γ q ∈ N.trace → q.1 ∈ Ioo (0 : ℝ) 1
  straight : ∃ ε > 0, ∀ q ∈ columnRect,
    (1 - ε ≤ q.2 → (q.1 < ℓ → (Γ q ∈ N.trace ↔ q.1 ∈ range a)) ∧ (ℓ < q.1 → Γ q ∉ N.trace)) ∧
      (q.2 ≤ ε → (q.1 < ℓ → Γ q ∉ N.trace) ∧
        (ℓ < q.1 → (Γ q ∈ N.trace ↔ q.1 = β ∧ ∃ b, X.bdryPt b = W.centrePt)))
  coupon_inside : ∀ c, N.plaque c '' unitSquare ⊆ P.reach W.openPart →
    N.plaque c '' unitSquare ⊆ Γ '' openSquare
  /-- Over the centre the square goes up to the line. -/
  leg_up : ∀ x ∈ unitSquare, ℓ < x.1 → P.proj (Γ x) = W.centrePt →
    ∀ y, P.depth (Γ x) ≤ P.depth y → P.depth y < 1 → P.proj y = W.centrePt → y ∈ Γ '' unitSquare

omit [RightRigidCategory C] in
/-- The bottom places: the vertical, and below an insertion the place of its ribbon. -/
theorem exists_halfBottom {W : Disc X.carrier} {ℓ β : ℝ} (hℓ : ℓ ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo ℓ 1) :
    ∃ (m : ℕ) (b : Fin m → ℝ), StrictMono b ∧ (∀ i, b i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, (i.1 = 0 → b i = ℓ) ∧ (i.1 ≠ 0 → ℓ < b i)) ∧
      (∀ x, x ∈ range b ↔ x = ℓ ∨ (x = β ∧ ∃ b, X.bdryPt b = W.centrePt)) ∧
      ((∃ b, X.bdryPt b = W.centrePt) → m = 2) ∧ ((¬ ∃ b, X.bdryPt b = W.centrePt) → m = 1) := by
  by_cases h : ∃ b, X.bdryPt b = W.centrePt
  · refine ⟨2, ![ℓ, β], Fin.strictMono_iff_lt_succ.2 (by simp [Fin.forall_fin_one, hβ.1]),
      Fin.forall_fin_two.2 ⟨hℓ, hℓ.1.trans hβ.1, hβ.2⟩,
      Fin.forall_fin_two.2 ⟨by simp, by simp [hβ.1]⟩, fun x => ?_, fun _ => rfl,
      fun h' => absurd h h'⟩
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr ⟨rfl, h⟩]
    · rintro (rfl | ⟨rfl, -⟩)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · refine ⟨1, ![ℓ], Subsingleton.strictMono _, fun i => by simpa using hℓ,
      fun i => ⟨by simp, fun hi => absurd (by omega) hi⟩, fun x => ?_, fun h' => absurd h' h,
      fun _ => rfl⟩
    constructor
    · rintro ⟨i, rfl⟩
      exact Or.inl (by simp)
    · rintro (rfl | ⟨-, h'⟩)
      exacts [⟨0, rfl⟩, absurd h' h]

/-- On the vertical, the places covered by a field coupon in the square. -/
def fieldSpan (Γ : ColumnChart X) (N : Network X) (ℓ : ℝ) : Set ℝ :=
  {u | ∃ c β, N.kind c = .boundaryField β ∧ CoversLineAt Γ N ℓ c u}

/-- The coordinates of the points of a coupon in the square. -/
theorem ColumnChart.inv_plaque (Γ : ColumnChart X) {N : Network X} {c : Fin N.graph.coupons}
    (hc : N.plaque c '' unitSquare ⊆ Γ '' openSquare) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Γ.inv (N.plaque c q) ∈ openSquare ∧ Γ (Γ.inv (N.plaque c q)) = N.plaque c q := by
  have hsub : openSquare ⊆ Γ.dom := openSquare_subset_columnRect.trans Γ.rect_subset
  have hm := hc (mem_image_of_mem _ hq)
  exact ⟨((Γ.mem_image_iff hsub).1 hm).2, Γ.apply_inv (image_mono hsub hm)⟩

namespace IsHalfChart

variable {P : Model D} {W : Disc X.carrier} {R : ℝ} {Γ : ColumnChart X} {N : Network X} {n : ℕ}
  {a : Fin n → ℝ} {ℓ β : ℝ} (h : IsHalfChart P W R Γ N a ℓ β)
include h

theorem openPart_subset : W.openPart ⊆ halfBall W R :=
  W.openPart_subset_carrier.trans h.ball.carrier_subset

/-- The vertical of the rectangle is in the domain. -/
theorem line_dom {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) : (ℓ, t) ∈ Γ.dom :=
  Γ.rect_subset ⟨Ioo_subset_Icc_self h.mem_line, ht⟩

/-- Left of the vertical the depth exceeds `1`. -/
theorem one_lt_depth_iff {q : ℝ × ℝ} (hq : q ∈ Γ.dom) : 1 < P.depth (Γ q) ↔ q.1 < ℓ := by
  obtain ⟨h1, h2⟩ := h.sides q hq
  rcases lt_trichotomy q.1 ℓ with hlt | heq | hgt
  · refine iff_of_true (lt_of_le_of_ne (not_lt.1 fun h' => lt_asymm hlt (h2.1 h'))
      fun e => hlt.ne (h1.1 e.symm)) hlt
  · exact iff_of_false (by rw [h1.2 heq]; exact lt_irrefl 1) heq.not_lt
  · exact iff_of_false (not_lt.2 (h2.2 hgt).le) (lt_asymm hgt)

/-- The vertical is covered. -/
theorem line_covered {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) : Γ (ℓ, t) ∈ N.trace := by
  have hd := (h.sides _ (h.line_dom ht)).1.2 rfl
  exact h.ball.line _ hd (P.proj_mem_of_mem_reach (h.mem_reach _ (h.line_dom ht)) hd.le)

theorem slice {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hm : (N.strand r s).1 ∈ Γ '' Γ.dom) :
    (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1) ∧ (N.strand r s).1 ∈ P.reach (halfBall W R) := by
  obtain ⟨q, hq, he⟩ := hm
  have hmem := he ▸ h.mem_reach q hq
  exact ⟨h.ball.planar.slice r s hs hmem, h.ball.planar.framing r s hs hmem, hmem⟩

/-- A coupon which meets the chart over the rectangle is one over the half disc. -/
theorem coupon_cases (c : Fin N.graph.coupons) :
    N.plaque c '' unitSquare ⊆ Γ '' openSquare ∨
      Disjoint (N.plaque c '' unitSquare) (Γ '' columnRect) :=
  (h.ball.coupon c).imp (h.coupon_inside c) fun hdis =>
    hdis.mono_right (image_subset_iff.2 fun q hq => h.mem_reach q (Γ.rect_subset hq))

/-- A coupon in the square lies over the half disc. -/
theorem coupon_reach {c : Fin N.graph.coupons} (hc : N.plaque c '' unitSquare ⊆ Γ '' openSquare) :
    N.plaque c '' unitSquare ⊆ P.reach W.openPart := by
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨by simp, by simp⟩
  refine (h.ball.coupon c).resolve_right fun hdis => ?_
  obtain ⟨p, hp, he⟩ := hc (mem_image_of_mem _ hq)
  exact hdis.notMem_of_mem_left (mem_image_of_mem _ hq)
    (he ▸ h.mem_reach p (Γ.rect_subset (openSquare_subset_columnRect hp)))

/-- A coupon in the square is inner, or it crosses the vertical upwards at an inner place. -/
theorem coupon_shape {c : Fin N.graph.coupons}
    (hc : N.plaque c '' unitSquare ⊆ Γ '' openSquare) :
    (N.IsFanOrEdge c ∧ ∀ q ∈ unitSquare, (Γ.inv (N.plaque c q)).1 < ℓ) ∨
    ((N.IsBoundaryFan c ∨ N.IsBoundaryFieldCoupon c) ∧ ∃ x₀ ∈ Ioo (0 : ℝ) 1,
      CrossesAt P.depth (N.plaque c) x₀ ∧
      (∀ y, N.kind c = .boundaryVertex y →
        ∃ t ∈ Icc (0 : ℝ) 1, P.proj (N.plaque c (x₀, t)) = y.1) ∧
      (∀ q ∈ unitSquare, ((Γ.inv (N.plaque c q)).1 < ℓ ↔ q.1 < x₀) ∧
        ((Γ.inv (N.plaque c q)).1 = ℓ ↔ q.1 = x₀)) ∧
      StrictMonoOn (fun t => (Γ.inv (N.plaque c (x₀, t))).2) (Icc 0 1)) := by
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨by simp, by simp⟩
  have hdom : ∀ q ∈ unitSquare, Γ.inv (N.plaque c q) ∈ Γ.dom := fun q hq =>
    Γ.rect_subset (openSquare_subset_columnRect (Γ.inv_plaque hc hq).1)
  rcases h.ball.planar.coupon c _ hq (P.reach_mono h.openPart_subset
    (h.coupon_reach hc (mem_image_of_mem _ hq))) with ⟨h1, h2⟩ | ⟨h1, x₀, hx₀, hcr, hy, -⟩
  · refine Or.inl ⟨h1, fun q hq => (h.one_lt_depth_iff (hdom q hq)).1 ?_⟩
    rw [(Γ.inv_plaque hc hq).2]
    exact h2 q hq
  · refine Or.inr ⟨h1, x₀, hx₀, hcr, hy, fun q hq => ?_, h.sides.strictMonoOn_coupon hx₀ hcr
      (hc.trans (image_mono (openSquare_subset_columnRect.trans Γ.rect_subset)))⟩
    obtain ⟨e1, e2⟩ := h.sides _ (hdom q hq)
    rw [(Γ.inv_plaque hc hq).2] at e1 e2
    refine ⟨?_, e1.symm.trans (hcr q hq).1⟩
    rw [← h.one_lt_depth_iff (hdom q hq), (Γ.inv_plaque hc hq).2]
    constructor
    · intro hgt
      rcases lt_trichotomy q.1 x₀ with hlt | heq | hgt'
      · exact hlt
      · exact absurd ((hcr q hq).1.2 heq) hgt.ne'
      · exact absurd ((hcr q hq).2.2 hgt') (lt_asymm hgt)
    · intro hlt
      exact lt_of_le_of_ne (not_lt.1 fun h' => lt_asymm hlt ((hcr q hq).2.1 h'))
        fun e => hlt.ne ((hcr q hq).1.1 e.symm)

/-- A coupon which crosses the vertical covers an interval of it. -/
theorem covers_interval {c : Fin N.graph.coupons}
    (hc : N.plaque c '' unitSquare ⊆ Γ '' openSquare) :
    {u | CoversLineAt Γ N ℓ c u}.OrdConnected ∧
      ∀ u ∈ {u | CoversLineAt Γ N ℓ c u}, ∃ u' ∈ {u | CoversLineAt Γ N ℓ c u}, u' ≠ u := by
  rcases h.coupon_shape hc with ⟨-, hlt⟩ | ⟨-, x₀, hx₀, -, -, hside, hmono⟩
  · have : {u | CoversLineAt Γ N ℓ c u} = ∅ := eq_empty_of_forall_notMem fun u hu => by
      obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := hu.2
      exact (hlt q hq).ne (congrArg Prod.fst he)
    rw [this]
    exact ⟨ordConnected_empty, fun u hu => absurd hu (notMem_empty u)⟩
  set g : ℝ → ℝ := fun t => (Γ.inv (N.plaque c (x₀, t))).2 with hg
  have hmem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((x₀, t) : ℝ × ℝ) ∈ unitSquare := fun ht =>
    ⟨Ioo_subset_Icc_self hx₀, ht⟩
  have heq : {u | CoversLineAt Γ N ℓ c u} = g '' Icc 0 1 := by
    ext u
    constructor
    · rintro ⟨-, _, ⟨q, hq, rfl⟩, he⟩
      have hq1 : q.1 = x₀ := (hside q hq).2.1 (congrArg Prod.fst he)
      refine ⟨q.2, hq.2, ?_⟩
      show (Γ.inv (N.plaque c (x₀, q.2))).2 = u
      rw [← hq1]
      exact congrArg Prod.snd he
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hc, N.plaque c (x₀, t), mem_image_of_mem _ (hmem ht),
        Prod.ext ((hside _ (hmem ht)).2.2 rfl) rfl⟩
  rw [heq]
  refine ⟨(isPreconnected_Icc.image g ?_).ordConnected, ?_⟩
  · intro t ht
    have hd : N.plaque c (x₀, t) ∈ Γ '' Γ.dom := hc.trans
      (image_mono (openSquare_subset_columnRect.trans Γ.rect_subset))
        (mem_image_of_mem _ (hmem ht))
    exact continuous_snd.continuousAt.comp_continuousWithinAt
      ((Γ.contMDiffAt_inv hd).continuousAt.comp_continuousWithinAt
        (f := fun u => N.plaque c (x₀, u)) (((N.plaque_contMDiffOn c).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn fun u hu => hmem hu) t ht))
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_ne t 0 with rfl | hne
    · exact ⟨g 1, mem_image_of_mem g (right_mem_Icc.2 zero_le_one),
        (hmono ht (right_mem_Icc.2 zero_le_one) one_pos).ne'⟩
    · exact ⟨g 0, mem_image_of_mem g (left_mem_Icc.2 zero_le_one),
        (hmono (left_mem_Icc.2 zero_le_one) ht (lt_of_le_of_ne ht.1 hne.symm)).ne⟩

/-- A field coupon in the square is that of the centre, and covers it. -/
theorem field_spec {c : Fin N.graph.coupons} {b : X.Bdry} (hc : N.kind c = .boundaryField b)
    (hin : N.plaque c '' unitSquare ⊆ Γ '' openSquare) :
    X.bdryPt b = W.centrePt ∧ P.push W.centrePt ∈ N.plaque c '' unitSquare ∧
      ∀ c' b', N.kind c' = .boundaryField b' → N.plaque c' '' unitSquare ⊆ Γ '' openSquare →
        c' = c := by
  have hdepth : ∀ {c b}, N.kind c = .boundaryField b →
      N.plaque c '' unitSquare ⊆ P.reach W.openPart →
      ∃ q ∈ unitSquare, P.depth (N.plaque c q) ≤ 1 := fun {c b} hc hW => by
    obtain ⟨q, hq, he⟩ := h.part.field_push c b hc hW
    exact ⟨q, hq, by rw [he, (P.push_boundary _ (X.bdryPt_boundary b)).1]⟩
  obtain ⟨hpt, huniq⟩ := h.part.field_unique h.ball hc (h.coupon_reach hin)
    (hdepth hc (h.coupon_reach hin))
  exact ⟨hpt, hpt ▸ h.part.field_push c b hc (h.coupon_reach hin), fun c' b' hc' hin' =>
    huniq c' b' hc' (h.coupon_reach hin') (hdepth hc' (h.coupon_reach hin'))⟩

/-- The insertion at the centre has its field coupon in the square. -/
theorem exists_field {b : X.Bdry} (hb : X.bdryPt b = W.centrePt) :
    ∃ c, N.kind c = .boundaryField b ∧ N.plaque c '' unitSquare ⊆ Γ '' openSquare := by
  obtain ⟨c, -, hc, -, hW, -⟩ := h.part.exists_field_leg h.ball hb
  exact ⟨c, hc, h.coupon_inside c hW⟩

theorem ordConnected_fieldSpan : (fieldSpan Γ N ℓ).OrdConnected := by
  refine ⟨?_⟩
  rintro u ⟨c, b, hc, hu⟩ u' ⟨c', b', hc', hu'⟩ v hv
  obtain rfl := (h.field_spec hc hu.1).2.2 c' b' hc' hu'.1
  exact ⟨c', b, hc, (h.covers_interval hu.1).1.out hu hu' hv⟩

/-- The place of the centre is covered by the field. -/
theorem centre_mem_fieldSpan {b : X.Bdry} (hb : X.bdryPt b = W.centrePt) {tc : ℝ}
    (htc : tc ∈ Icc (-1 : ℝ) 2) (he : Γ (ℓ, tc) = P.push W.centrePt) :
    tc ∈ fieldSpan Γ N ℓ := by
  obtain ⟨c, hc, hin⟩ := h.exists_field hb
  exact ⟨c, b, hc, hin, _, he ▸ (h.field_spec hc hin).2.1, Γ.inv_apply (h.line_dom htc)⟩

/-- On a connected part of the vertical apart from the field, and at the ends of it, one is on one
side of the field. -/
theorem fieldBelow_iff {S : Set ℝ} (hS : _root_.IsPreconnected S)
    (hdis : Disjoint S (fieldSpan Γ N ℓ)) {t u : ℝ} (ht : t ∈ closure S) (hu : u ∈ S) :
    FieldBelow Γ N ℓ t ↔ FieldBelow Γ N ℓ u := by
  have hiff : ∀ v, FieldBelow Γ N ℓ v ↔ ∃ v' ∈ fieldSpan Γ N ℓ, v' < v := fun v =>
    ⟨fun ⟨c, b, v', hk, hv', hlt⟩ => ⟨v', ⟨c, b, hk, hv'⟩, hlt⟩,
      fun ⟨v', ⟨c, b, hk, hv'⟩, hlt⟩ => ⟨c, b, v', hk, hv', hlt⟩⟩
  have hside : ∀ v' ∈ fieldSpan Γ N ℓ, ∀ {x y}, x ∈ S → y ∈ S → v' < x → v' < y :=
    fun v' hv' x y hx hy hlt => by
      by_contra hle
      exact hdis.notMem_of_mem_left (hS.ordConnected.out hy hx ⟨not_lt.1 hle, hlt.le⟩) hv'
  rw [hiff, hiff]
  constructor
  · rintro ⟨v', hv', hlt⟩
    obtain ⟨x, hxv, hxS⟩ := mem_closure_iff_nhds.1 ht _ (Ioi_mem_nhds hlt)
    exact ⟨v', hv', hside v' hv' hxS hu hxv⟩
  · rintro ⟨v', hv', hlt⟩
    have hle : v' ≤ t := le_of_not_gt fun hlt' => by
      obtain ⟨x, hxv, hxS⟩ := mem_closure_iff_nhds.1 ht _ (Iio_mem_nhds hlt')
      exact lt_asymm (show x < v' from hxv) (hside v' hv' hu hxS hlt)
    rcases hle.lt_or_eq with hl | rfl
    · exact ⟨v', hv', hl⟩
    obtain ⟨c, b, hk, hv⟩ := hv'
    obtain ⟨v'', hv'', hne⟩ := (h.covers_interval hv.1).2 _ hv
    rcases hne.lt_or_gt with hl | hgt
    · exact ⟨v'', ⟨c, b, hk, hv''⟩, hl⟩
    -- the other covered places are also below all of the part
    have hm : v'' ∈ fieldSpan Γ N ℓ := ⟨c, b, hk, hv''⟩
    obtain ⟨x, hxv, hxS⟩ := mem_closure_iff_nhds.1 ht _ (Iio_mem_nhds hgt)
    have hx : v' < x := hside v' ⟨c, b, hk, hv⟩ hu hxS hlt
    exact absurd (h.ordConnected_fieldSpan.out ⟨c, b, hk, hv⟩ hm ⟨hx.le, le_of_lt hxv⟩)
      (hdis.notMem_of_mem_left hxS)

/-- **The modules on the vertical**: one before the field, one after it. -/
theorem exists_modules :
    ∃ src tgt : Mod C A,
      (∀ b, X.bdryPt b = W.centrePt → X.bdrySource b = src ∧ X.bdryTarget b = tgt) ∧
      ((¬ ∃ b, X.bdryPt b = W.centrePt) → src = tgt) ∧
      ∀ u ∈ Icc (-1 : ℝ) 2, u ∉ fieldSpan Γ N ℓ →
        ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), P.proj (Γ (ℓ, u)) = y.1 →
          (FieldBelow Γ N ℓ u → X.segmentLabel y = tgt) ∧
            (¬ FieldBelow Γ N ℓ u → X.segmentLabel y = src) := by
  obtain ⟨tc, htc, he⟩ := h.centre
  set J : Set ℝ := Icc (-1) 2
  have htJ : tc ∈ J := ⟨by linarith [htc.1], by linarith [htc.2]⟩
  have hJ : ∀ u ∈ J, (ℓ, u) ∈ Γ.dom ∧ P.depth (Γ (ℓ, u)) = 1 := fun u hu =>
    ⟨h.line_dom hu, (h.sides _ (h.line_dom hu)).1.2 rfl⟩
  have hbd : ∀ u ∈ J, P.proj (Γ (ℓ, u)) ∈ (𝓡∂ 2).boundary X.carrier := fun u hu =>
    P.proj_mem_boundary (hJ u hu).2.le
  have honly : ∀ u ∈ J, P.proj (Γ (ℓ, u)) ∈ range X.bdryPt →
      P.proj (Γ (ℓ, u)) = W.centrePt ∧ u = tc := fun u hu hm => by
    have hc : P.proj (Γ (ℓ, u)) = W.centrePt := h.ball.marks
      ⟨Or.inr hm, P.proj_mem_of_mem_reach (h.mem_reach _ (h.line_dom hu)) (hJ u hu).2.le⟩
    refine ⟨hc, ?_⟩
    have : Γ (ℓ, u) = Γ (ℓ, tc) := by rw [he, P.eq_push_proj (hJ u hu).2, hc]
    exact congrArg Prod.snd (Γ.injOn (h.line_dom hu) (h.line_dom htJ) this)
  by_cases hf : ∃ b, X.bdryPt b = W.centrePt
  · obtain ⟨b, hb⟩ := hf
    have hproj : P.proj (Γ (ℓ, tc)) = X.bdryPt b := by
      rw [he, hb, (P.push_boundary _ (hb ▸ X.bdryPt_boundary b)).2]
    refine ⟨X.bdrySource b, X.bdryTarget b, fun b' hb' => ?_, fun hn => absurd ⟨b, hb⟩ hn,
      fun u hu hnot y hy => ?_⟩
    · rw [X.bdryPt_injective (hb'.trans hb.symm)]
      exact ⟨rfl, rfl⟩
    have hne : u ≠ tc := fun e => hnot (e ▸ h.centre_mem_fieldSpan hb htJ he)
    obtain ⟨h1, h2⟩ := segmentLabel_line (Γ := Γ) (ℓ := ℓ) (J := J) ordConnected_Icc hJ
      (Icc_mem_nhds (by linarith [htc.1]) (by linarith [htc.2]))
      (h.sides.depth_diff (h.line_dom htJ)).2 hproj
      (fun w hw hwt hm => hwt (honly w hw hm).2) hu hy
    refine ⟨fun hbel => h2 ?_, fun hbel => h1 ?_⟩
    · obtain ⟨c, b', v, hk, hv, hvu⟩ := hbel
      by_contra hle
      exact hnot (h.ordConnected_fieldSpan.out ⟨c, b', hk, hv⟩
        (h.centre_mem_fieldSpan hb htJ he) ⟨hvu.le, not_lt.1 hle⟩)
    · refine lt_of_le_of_ne (not_lt.1 fun hlt => hbel ?_) hne
      obtain ⟨c, b', hk, hc⟩ := h.centre_mem_fieldSpan hb htJ he
      exact ⟨c, b', tc, hk, hc, hlt⟩
  · have hno : ∀ u ∈ J, P.proj (Γ (ℓ, u)) ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt :=
      fun u hu => ⟨hbd u hu, fun hm => hf (by
        obtain ⟨b, hb⟩ := hm
        exact ⟨b, hb.trans (honly u hu ⟨b, hb⟩).1⟩)⟩
    refine ⟨X.segmentLabel ⟨_, hno tc htJ⟩, X.segmentLabel ⟨_, hno tc htJ⟩,
      fun b hb => absurd ⟨b, hb⟩ hf, fun _ => rfl, fun u hu _ y hy => ?_⟩
    have := segmentLabel_eq_on_interval (X := X) ordConnected_Icc
      (continuousOn_proj_line (P := P) hJ) hno hu htJ
    have hyu : y = ⟨_, hno u hu⟩ := Subtype.ext hy.symm
    exact ⟨fun _ => hyu ▸ this, fun _ => hyu ▸ this⟩

/-- The ribbons of the vertical carry the modules of their side. -/
theorem line_colour {src tgt : Mod C A}
    (hlab : ∀ u ∈ Icc (-1 : ℝ) 2, u ∉ fieldSpan Γ N ℓ →
      ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), P.proj (Γ (ℓ, u)) = y.1 →
        (FieldBelow Γ N ℓ u → X.segmentLabel y = tgt) ∧
          (¬ FieldBelow Γ N ℓ u → X.segmentLabel y = src))
    {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (he : (N.strand r s).1 = Γ (ℓ, t)) :
    (FieldBelow Γ N ℓ t → N.colouring.ribbon r = tgt.X) ∧
      (¬ FieldBelow Γ N ℓ t → N.colouring.ribbon r = src.X) := by
  have ht' : (ℓ, t) ∈ Γ.dom := h.line_dom ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : P.depth (N.strand r s).1 = 1 := by rw [he]; exact (h.sides _ ht').1.2 rfl
  have hend : N.EndsAsModule r := (h.ball.planar.line r s hs
    (h.slice hs ⟨_, ht', he.symm⟩).2.2 hd).1
  have hline : ∀ u ∈ Icc (0 : ℝ) 1, P.depth (N.strand r u).1 = 1 := fun u hu =>
    (h.part.module_line r hend u hu).1
  -- the places of the ribbon near the parameter
  set O : Set (ℝ × ℝ) := Γ.dom ∩ Prod.snd ⁻¹' Ioo (-1) 2 with hO
  have hOd : O ⊆ Γ.dom := inter_subset_left
  have hOo : IsOpen O := Γ.isOpen_dom.inter (isOpen_Ioo.preimage continuous_snd)
  set f : ℝ → X.carrier := fun u => (N.strand r u).1 with hf
  have hfc : ContinuousOn f (Icc 0 1) :=
    continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ((hfc s hs).preimage_mem_nhdsWithin
    ((Γ.isOpen_image hOo hOd).mem_nhds (show f s ∈ Γ '' O from
      ⟨(ℓ, t), ⟨ht', by linarith [ht.1], by linarith [ht.2]⟩, he.symm⟩)))
  set I : Set ℝ := Ioo (0 : ℝ) 1 ∩ Metric.ball s δ with hI
  have hIsub : I ⊆ Icc (0 : ℝ) 1 := fun u hu => Ioo_subset_Icc_self hu.1
  set g : ℝ → ℝ := fun u => (Γ.inv (f u)).2 with hg
  have hgd : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ Metric.ball s δ →
      (Γ.inv (f u) = (ℓ, g u)) ∧ g u ∈ Ioo (-1 : ℝ) 2 ∧ Γ (ℓ, g u) = f u := fun u hu hub => by
    obtain ⟨hm, hmem⟩ := (Γ.mem_image_iff hOd).1 (hsub ⟨hub, hu⟩)
    have e : Γ.inv (f u) = (ℓ, g u) := Prod.ext ((h.sides _ (Γ.inv_mem hm)).1.1 (by
      rw [Γ.apply_inv hm]; exact hline u hu)) rfl
    exact ⟨e, hmem.2, by rw [← e, Γ.apply_inv hm]⟩
  have hgc : ContinuousOn g (Icc 0 1 ∩ Metric.ball s δ) := fun u hu =>
    continuous_snd.continuousAt.comp_continuousWithinAt
      ((Γ.contMDiffAt_inv ((Γ.mem_image_iff hOd).1 (hsub ⟨hu.2, hu.1⟩)).1).continuousAt
        |>.comp_continuousWithinAt ((hfc u hu.1).mono inter_subset_left))
  have hcl : s ∈ closure I := by
    rw [hI, mem_closure_iff_nhds]
    intro V hV
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 (show s ∈ closure (Ioo (0 : ℝ) 1) by
      rwa [closure_Ioo zero_ne_one]) _ (inter_mem hV (Metric.ball_mem_nhds s hδ))
    exact ⟨v, hv.1, hv', hv.2⟩
  have hSdis : Disjoint (g '' I) (fieldSpan Γ N ℓ) := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨c, b, -, hin, hmem⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hinv⟩ := hmem
    have hs' := hgd u (hIsub hu) hu.2
    have hfq : f u = N.plaque c q := by
      rw [← hs'.2.2, ← hinv, (Γ.inv_plaque hin hq).2]
    have h0 := (h.slice (hIsub hu) ((Γ.mem_image_iff hOd).1 (hsub ⟨hu.2, hIsub hu⟩)).1).1
    obtain ⟨e, -, -, hlev, -⟩ := N.strand_plaque r c u (hIsub hu) q hq (Prod.ext hfq h0)
    cases e <;> simp [level] at hlev <;> linarith [hu.1.1, hu.1.2]
  have hpre : _root_.IsPreconnected (g '' I) := by
    refine IsPreconnected.image ?_ g (hgc.mono fun u hu => ⟨hIsub hu, hu.2⟩)
    exact ((convex_Ioo (0 : ℝ) 1).inter (convex_ball s δ)).isPreconnected
  have htcl : t ∈ closure (g '' I) := by
    have hgs : g s = t := by
      show (Γ.inv (N.strand r s).1).2 = t
      rw [he, Γ.inv_apply ht']
    exact hgs ▸ ((hgc s ⟨hs, Metric.mem_ball_self hδ⟩).mono fun u hu =>
      ⟨hIsub hu, hu.2⟩).mem_closure_image hcl
  obtain ⟨u, hu⟩ := closure_nonempty_iff.1 ⟨s, hcl⟩
  obtain ⟨hinv, hgu, hΓ⟩ := hgd u (hIsub hu) hu.2
  have hgu' : g u ∈ Icc (-1 : ℝ) 2 := Ioo_subset_Icc_self hgu
  have hnot : g u ∉ fieldSpan Γ N ℓ := hSdis.notMem_of_mem_left (mem_image_of_mem g hu)
  have hy : P.proj (f u) ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := by
    refine ⟨P.proj_mem_boundary (hline u (hIsub hu)).le, fun ⟨b, hb⟩ => hnot ?_⟩
    have hmark : X.bdryPt b = W.centrePt := h.ball.marks ⟨Or.inr (mem_range_self b),
      hb ▸ P.proj_mem_of_mem_reach (hΓ ▸ h.mem_reach _ (h.line_dom hgu')) (hline u (hIsub hu)).le⟩
    exact h.centre_mem_fieldSpan hmark hgu' (hΓ.trans
      ((P.eq_push_proj (hline u (hIsub hu))).trans (congrArg P.push (hb.symm.trans hmark))))
  have hcol := (h.ball.planar.line r u (hIsub hu)
    (show f u ∈ _ from hΓ ▸ h.mem_reach _ (h.line_dom hgu')) (hline u (hIsub hu))).2 ⟨_, hy⟩ rfl
  obtain ⟨h1, h2⟩ := hlab (g u) hgu' hnot ⟨_, hy⟩ (congrArg P.proj hΓ)
  rw [h.fieldBelow_iff hpre hSdis htcl (mem_image_of_mem g hu)]
  exact ⟨fun hb => hcol.trans (congrArg Mod.X (h1 hb)),
    fun hb => hcol.trans (congrArg Mod.X (h2 hb))⟩

/-- The vertices on the vertical are on the segments of their sides. -/
theorem stage {src tgt : Mod C A}
    (hlab : ∀ u ∈ Icc (-1 : ℝ) 2, u ∉ fieldSpan Γ N ℓ →
      ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), P.proj (Γ (ℓ, u)) = y.1 →
        (FieldBelow Γ N ℓ u → X.segmentLabel y = tgt) ∧
          (¬ FieldBelow Γ N ℓ u → X.segmentLabel y = src))
    {c : Fin N.graph.coupons} {y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)} {t : ℝ}
    (hc : N.kind c = .boundaryVertex y) (ht : CoversLineAt Γ N ℓ c t) :
    (FieldBelow Γ N ℓ t → X.segmentLabel y = tgt) ∧
      (¬ FieldBelow Γ N ℓ t → X.segmentLabel y = src) := by
  rcases h.coupon_shape ht.1 with ⟨-, hlt⟩ | ⟨-, x₀, hx₀, -, hy, hside, -⟩
  · obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := ht.2
    exact absurd (congrArg Prod.fst he) (hlt q hq).ne
  obtain ⟨t', ht', hproj⟩ := hy y hc
  have hq : ((x₀, t') : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, ht'⟩
  obtain ⟨hsq, hΓ⟩ := Γ.inv_plaque ht.1 hq
  set u := (Γ.inv (N.plaque c (x₀, t'))).2 with hu
  have hinv : Γ.inv (N.plaque c (x₀, t')) = (ℓ, u) := Prod.ext ((hside _ hq).2.2 rfl) rfl
  have hcov : u ∈ {u | CoversLineAt Γ N ℓ c u} := ⟨ht.1, _, mem_image_of_mem _ hq, hinv⟩
  have hdis : Disjoint {u | CoversLineAt Γ N ℓ c u} (fieldSpan Γ N ℓ) := by
    rw [disjoint_left]
    rintro v ⟨-, _, ⟨p, hp, rfl⟩, e1⟩ ⟨c', b, hk, hin', _, ⟨p', hp', rfl⟩, e2⟩
    have : N.plaque c p = N.plaque c' p' := by
      rw [← (Γ.inv_plaque ht.1 hp).2, e1, ← e2, (Γ.inv_plaque hin' hp').2]
    rw [← (N.plaque_injective c c' p hp p' hp' this).1, hc] at hk
    simp at hk
  rw [h.fieldBelow_iff (h.covers_interval ht.1).1.isPreconnected hdis
    (subset_closure (show t ∈ {u | CoversLineAt Γ N ℓ c u} from ht)) hcov]
  refine hlab u ⟨by linarith [hsq.2.1], by linarith [hsq.2.2]⟩ (hdis.notMem_of_mem_left hcov) y ?_
  rw [← hinv, hΓ, hproj]

/-- A point of the collar in the square is linked to the vertical. -/
theorem linked_right {x : ℝ × ℝ} (hx : x ∈ Γ ⁻¹' N.trace ∩ unitSquare) (hxℓ : ℓ < x.1) :
    (ℓ, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) x := by
  set K := Γ ⁻¹' N.trace ∩ unitSquare with hK
  have hxd : x ∈ Γ.dom := Γ.rect_subset (unitSquare_subset_columnRect hx.2)
  -- the vertical
  have hvert : ∀ t ∈ Icc (0 : ℝ) 1,
      (ℓ, (1 : ℝ)) ∈ connectedComponentIn K (ℓ, t) := fun t ht =>
    (isPreconnected_Icc.image (fun u => ((ℓ, u) : ℝ × ℝ))
      (continuous_const.prodMk continuous_id).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ht) (by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨h.line_covered ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          Ioo_subset_Icc_self h.mem_line, hu⟩) (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
  -- through a coupon on the vertical
  have hcoup : ∀ {c}, N.plaque c '' unitSquare ⊆ Γ '' openSquare → ∀ {q}, q ∈ unitSquare →
      ℓ ≤ (Γ.inv (N.plaque c q)).1 →
      (ℓ, (1 : ℝ)) ∈ connectedComponentIn K (Γ.inv (N.plaque c q)) := by
    intro c hc q hq hle
    rcases h.coupon_shape hc with ⟨-, hlt⟩ | ⟨-, x₀, hx₀, -, -, hside, -⟩
    · exact absurd hle (hlt q hq).not_ge
    have hq₀ : ((x₀, (0 : ℝ)) : ℝ × ℝ) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self hx₀, left_mem_Icc.2 zero_le_one⟩
    have hcont : ContinuousOn (fun q => Γ.inv (N.plaque c q)) unitSquare := fun p hp =>
      (Γ.contMDiffAt_inv (hc.trans (image_mono (openSquare_subset_columnRect.trans Γ.rect_subset))
        (mem_image_of_mem _ hp))).continuousAt.comp_continuousWithinAt
        ((N.plaque_contMDiffOn c).continuousOn p hp)
    have himg : (fun q => Γ.inv (N.plaque c q)) '' unitSquare ⊆ K := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hps, hpe⟩ := Γ.inv_plaque hc hp
      exact ⟨show Γ _ ∈ N.trace from hpe.symm ▸ Or.inl (mem_iUnion.2 ⟨c, p, hp, rfl⟩),
        Ioo_subset_Icc_self hps.1, Ioo_subset_Icc_self hps.2⟩
    have hconn := (((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1)).isPreconnected.image _
      hcont).subset_connectedComponentIn (mem_image_of_mem _ hq) himg (mem_image_of_mem _ hq₀)
    rw [connectedComponentIn_eq hconn,
      show Γ.inv (N.plaque c (x₀, 0)) = (ℓ, (Γ.inv (N.plaque c (x₀, 0))).2) from
        Prod.ext ((hside _ hq₀).2.2 rfl) rfl]
    exact hvert _ (Ioo_subset_Icc_self (Γ.inv_plaque hc hq₀).1.2)
  rcases hx.1 with hxT | hxT
  · obtain ⟨c, q, hq, he⟩ := mem_iUnion.1 hxT
    have hc := (h.coupon_cases c).resolve_right fun hdis => hdis.notMem_of_mem_left
      ⟨q, hq, he⟩ (mem_image_of_mem _ (unitSquare_subset_columnRect hx.2))
    have hxe : Γ.inv (N.plaque c q) = x := by rw [he, Γ.inv_apply hxd]
    exact hxe ▸ hcoup hc hq (hxe.symm ▸ hxℓ.le)
  · obtain ⟨r, s, hs, he⟩ := mem_iUnion.1 hxT
    replace he : (N.strand r s).1 = Γ x := he
    have hmem := (h.slice hs ⟨x, hxd, he.symm⟩).2.2
    have hd1 : P.depth (N.strand r s).1 < 1 := by
      rw [he]; exact (h.sides x hxd).2.2 hxℓ
    obtain ⟨b, hb, -⟩ := h.ball.planar.outer r s hs hmem hd1
    obtain ⟨hpt, -, c, -, hcW, hend⟩ := h.part.leg_range h.ball hb hs hmem
    obtain ⟨-, hmono, hleg⟩ := h.part.leg_line b r hb
    -- the rest of the ribbon stays in the square
    have hin : ∀ u ∈ Icc s 1, (N.strand r u).1 ∈ Γ '' unitSquare := fun u hu => by
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
      refine h.leg_up x hx.2 hxℓ ?_ _ ?_ (hleg u huI).1 (hpt ▸ (hleg u huI).2)
      · rw [← he]; exact hpt ▸ (hleg s hs).2
      · rw [← he]; exact hmono.monotoneOn hs huI hu.1
    have hsub : unitSquare ⊆ Γ.dom := unitSquare_subset_columnRect.trans Γ.rect_subset
    have hcont : ContinuousOn (fun u => Γ.inv (N.strand r u).1) (Icc s 1) := fun u hu =>
      (Γ.contMDiffAt_inv (image_mono hsub (hin u hu))).continuousAt.comp_continuousWithinAt
        (f := fun u => (N.strand r u).1)
        (((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn).mono
          (Icc_subset_Icc_left hs.1)) u hu)
    have himg : (fun u => Γ.inv (N.strand r u).1) '' Icc s 1 ⊆ K := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hm, hsq⟩ := (Γ.mem_image_iff hsub).1 (hin u hu)
      exact ⟨show Γ _ ∈ N.trace from (Γ.apply_inv hm).symm ▸
        Or.inr (mem_iUnion.2 ⟨r, u, ⟨hs.1.trans hu.1, hu.2⟩, rfl⟩), hsq⟩
    have hconn := (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
      (mem_image_of_mem _ (left_mem_Icc.2 hs.2)) himg (mem_image_of_mem _ (right_mem_Icc.2 hs.2))
    rw [show Γ.inv (N.strand r s).1 = x by rw [he, Γ.inv_apply hxd]] at hconn
    obtain ⟨q, hq, hqe⟩ := hend
    rw [connectedComponentIn_eq hconn, ← hqe]
    refine hcoup (h.coupon_inside c hcW) hq ?_
    have hend1 := (hleg 1 (right_mem_Icc.2 zero_le_one)).1
    rw [← hqe, ← (Γ.inv_plaque (h.coupon_inside c hcW) hq).2] at hend1
    exact ((h.sides _ (Γ.rect_subset (openSquare_subset_columnRect
      (Γ.inv_plaque (h.coupon_inside c hcW) hq).1))).2.1 hend1).le

/-- **The strip of a half disc chart.** -/
theorem isHalfStrip {m : ℕ} {b : Fin m → ℝ} (hbmono : StrictMono b)
    (hbI : ∀ i, b i ∈ Ioo (0 : ℝ) 1) (hbℓ : ∀ i, (i.1 = 0 → b i = ℓ) ∧ (i.1 ≠ 0 → ℓ < b i))
    (hbr : ∀ x, x ∈ range b ↔ x = ℓ ∨ (x = β ∧ ∃ e, X.bdryPt e = W.centrePt))
    (hm2 : (∃ e, X.bdryPt e = W.centrePt) → m = 2) (hm1 : (¬ ∃ e, X.bdryPt e = W.centrePt) → m = 1)
    {src tgt : Mod C A}
    (hst : ∀ e, X.bdryPt e = W.centrePt → X.bdrySource e = src ∧ X.bdryTarget e = tgt)
    (hno : (¬ ∃ e, X.bdryPt e = W.centrePt) → src = tgt)
    (hlab : ∀ u ∈ Icc (-1 : ℝ) 2, u ∉ fieldSpan Γ N ℓ →
      ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), P.proj (Γ (ℓ, u)) = y.1 →
        (FieldBelow Γ N ℓ u → X.segmentLabel y = tgt) ∧
          (¬ FieldBelow Γ N ℓ u → X.segmentLabel y = src))
    (hleft : ∀ x ∈ Γ ⁻¹' N.trace ∩ unitSquare, x.1 < ℓ →
      ∃ i, x ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare)
        ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1)) :
    IsHalfStrip Γ N (Fin.snoc a ℓ : Fin (n + 1) → ℝ) b ℓ src tgt := by
  have hrange : ∀ x, x ∈ range (Fin.snoc a ℓ : Fin (n + 1) → ℝ) ↔ x = ℓ ∨ x ∈ range a := fun x => by
    rw [Fin.range_snoc, mem_insert_iff]
  have hdom : ∀ {r : Fin N.graph.ribbons} {s : ℝ}, (N.strand r s).1 ∈ Γ '' columnRect →
      (N.strand r s).1 ∈ Γ '' Γ.dom := fun h' => image_mono Γ.rect_subset h'
  have hsign : ∀ {r : Fin N.graph.ribbons} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (N.strand r s).1 ∈ Γ '' columnRect →
      (P.depth (N.strand r s).1 = 1 ↔ (Γ.inv (N.strand r s).1).1 = ℓ) ∧
        (P.depth (N.strand r s).1 < 1 ↔ ℓ < (Γ.inv (N.strand r s).1).1) ∧
        (1 < P.depth (N.strand r s).1 ↔ (Γ.inv (N.strand r s).1).1 < ℓ) := fun hs hm => by
    have hq := Γ.inv_mem (hdom hm)
    have h1 := h.sides _ hq
    have h2 := h.one_lt_depth_iff hq
    rw [Γ.apply_inv (hdom hm)] at h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  refine
    { strip := ⟨?_, hbmono, ?_, hbI, h.coupon_cases, ?_, ?_, h.inside, ?_⟩
      mem_line := h.mem_line
      top_line := ?_, bottom_line := hbℓ, covered := fun t ht => h.line_covered ht
      coupon := fun c hc => (h.coupon_shape hc).imp_right fun ⟨h1, x₀, hx₀, _, _, h2, h3⟩ =>
        ⟨h1, x₀, hx₀, h2, h3⟩
      left := ?_, line := ?_, right := ?_, leg_start := ?_, field := ?_, no_field := ?_
      stage := fun c y t hc ht => h.stage hlab hc ht
      line_colour := fun r s hs t ht he => h.line_colour hlab hs ht he
      linked := ?_ }
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hj⟩ | hj
    · rw [hj, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h.strictMono (Fin.lt_def.2 (by
        have := congrArg Fin.val hj; simp at this; omega))
    · rw [hj, Fin.snoc_last, Fin.snoc_castSucc]
      exact (h.mem_top i).2
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]; exact h.mem_line
    · rw [Fin.snoc_castSucc]
      exact ⟨(h.mem_top i).1, (h.mem_top i).2.trans h.mem_line.2⟩
  · exact fun r s hs hm => ⟨(h.slice hs (hdom hm)).1, (h.slice hs (hdom hm)).2.1⟩
  · intro p hp
    obtain ⟨q, hq, he⟩ := hp
    exact h.ball.ends p (he ▸ h.mem_reach q (Γ.rect_subset hq))
  · obtain ⟨ε, hε, hstr⟩ := h.straight
    refine ⟨ε, hε, fun q hq => ⟨fun hq2 => ?_, fun hq2 => ?_⟩⟩
    · rw [hrange]
      rcases lt_trichotomy q.1 ℓ with hlt | heq | hgt
      · simp [hlt.ne, ((hstr q hq).1 hq2).1 hlt]
      · exact iff_of_true ((Prod.ext heq rfl : q = (ℓ, q.2)) ▸ h.line_covered hq.2) (Or.inl heq)
      · refine iff_of_false (((hstr q hq).1 hq2).2 hgt) ?_
        rintro (e | ⟨i, e⟩)
        exacts [hgt.ne' e, lt_asymm hgt (e ▸ (h.mem_top i).2)]
    · rw [hbr]
      rcases lt_trichotomy q.1 ℓ with hlt | heq | hgt
      · refine iff_of_false (((hstr q hq).2 hq2).1 hlt) ?_
        rintro (e | ⟨e, -⟩)
        exacts [hlt.ne e, lt_asymm hlt (e ▸ h.mem_leg.1)]
      · exact iff_of_true ((Prod.ext heq rfl : q = (ℓ, q.2)) ▸ h.line_covered hq.2) (Or.inl heq)
      · simp [hgt.ne', ((hstr q hq).2 hq2).2 hgt]
  · refine Fin.lastCases (Or.inr ⟨Fin.snoc_last .., rfl⟩) fun i => Or.inl ?_
    rw [Fin.snoc_castSucc]
    exact (h.mem_top i).2
  · intro r s hs hm hlt
    exact h.ball.planar.inner r s hs (h.slice hs (hdom hm)).2.2 ((hsign hs hm).2.2.2 hlt)
  · intro r s hs hm
    refine ⟨⟨fun hr => (hsign hs hm).1.1 (h.part.module_line r hr s hs).1, fun he =>
      (h.ball.planar.line r s hs (h.slice hs (hdom hm)).2.2 ((hsign hs hm).1.2 he)).1⟩,
      fun hr => h.sides.risesAt hs (hdom hm) ?_ (fun u hu => (h.part.module_line r hr u hu).1)
        (h.part.module_line r hr s hs).2⟩
    filter_upwards [((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) s
      hs).preimage_mem_nhdsWithin ((Γ.isOpen_image Γ.isOpen_dom subset_rfl).mem_nhds (hdom hm)),
      self_mem_nhdsWithin] with u hu huI using (h.slice huI hu).1
  · intro r s hs hm
    refine ⟨fun ⟨e, he⟩ => (hsign hs hm).2.1.1 ((h.part.leg_line e r he).2.2 s hs).1, fun hgt => ?_⟩
    obtain ⟨e, he, -⟩ := h.ball.planar.outer r s hs (h.slice hs (hdom hm)).2.2
      ((hsign hs hm).2.1.2 hgt)
    exact ⟨e, he⟩
  · intro e r he hm
    obtain ⟨q, hq, hqe⟩ := hm
    have := P.le_depth_of_mem_reach (h.mem_reach q (Γ.rect_subset hq))
    rw [hqe] at this
    linarith [(h.part.leg_line e r he).1]
  · intro c e hc hin
    obtain ⟨hpt, -, huniq⟩ := h.field_spec hc hin
    exact ⟨(hst e hpt).1, (hst e hpt).2, hm2 ⟨e, hpt⟩, huniq⟩
  · intro hnone
    have hne : ¬ ∃ e, X.bdryPt e = W.centrePt := fun ⟨e, he⟩ => by
      obtain ⟨c, hc, hin⟩ := h.exists_field he
      exact hnone c e hc hin
    exact ⟨hm1 hne, hno hne⟩
  · intro x hx
    rcases lt_trichotomy x.1 ℓ with hlt | heq | hgt
    · exact hleft x hx hlt
    · refine ⟨Fin.last n, ?_⟩
      rw [Fin.snoc_last]
      exact (isPreconnected_Icc.image (fun u => ((ℓ, u) : ℝ × ℝ))
        (continuous_const.prodMk continuous_id).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)) (by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨h.line_covered ⟨by linarith [hu.1], by linarith [hu.2]⟩,
            Ioo_subset_Icc_self h.mem_line, hu⟩)
        ⟨x.2, hx.2.2, Prod.ext heq.symm rfl⟩
    · refine ⟨Fin.last n, ?_⟩
      rw [Fin.snoc_last, ← connectedComponentIn_eq (h.linked_right hx hgt)]
      exact mem_connectedComponentIn hx

end IsHalfChart

end DefectTQFT.FRS

end
