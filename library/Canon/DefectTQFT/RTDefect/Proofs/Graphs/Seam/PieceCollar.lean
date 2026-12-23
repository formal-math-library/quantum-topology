/-
The collar of a network of the prescription, circle by circle.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic

/-!
# The collar of a network, circle by circle

On a sheet without bulk insertions a network of the prescription meets the collar only in the
lines of the module ribbons, in the halves of the boundary coupons beside them and in the ribbons
of the fields.  Each of these lies over one circle of the boundary: that of the point which names
the coupon or of the insertion.

## Main results

* `FieldTheoryResults.RTDefect.proj_vertex_mem`, `FieldTheoryResults.RTDefect.proj_field_mem`,
  `FieldTheoryResults.RTDefect.proj_leg_mem`: the circles.
* `FieldTheoryResults.RTDefect.one_lt_depth_plaque`: inner coupons are beyond the collar.
-/

open CategoryTheory MonoidalCategory Set DefectTQFT.FRS
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [Preadditive C] [MonoidalPreadditive C] [MonoidalCategory C] [Category.{v} C] in
/-- A continuous image of a connected set in the collar lies over one circle. -/
theorem proj_mem_component {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {d : Y → ℝ} {π : Y → Y} (hc : IsCollar d π)
    {S : Set Y} (hS : IsPreconnected S) (hd : ∀ x ∈ S, d x ≤ 1) {x y : Y} (hx : x ∈ S)
    (hy : y ∈ S) : π x ∈ connectedComponentIn ((𝓡∂ 2).boundary Y) (π y) :=
  (hS.image π fun z hz => (hc.2.1 z (hd z hz)).continuousAt.continuousWithinAt)
    |>.subset_connectedComponentIn (mem_image_of_mem π hy)
      (by rintro _ ⟨z, hz, rfl⟩; exact (hc.2.2.2.2.mapsTo (hd z hz)).1) (mem_image_of_mem π hx)

variable (N : Network X)

/-- The coupon is a boundary vertex or a field. -/
def IsBoundaryCoupon (c : Fin N.graph.coupons) : Prop :=
  (∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b

variable {N}

/-- A leg belongs to one coupon. -/
theorem coupon_eq_of_mem_legs {c c' : Fin N.graph.coupons} {top : Bool}
    {z : Fin N.graph.ribbons × Bool} (h : z ∈ N.graph.legs c top) (h' : z ∈ N.graph.legs c' top) :
    c = c' := by
  by_contra hne
  exact N.graph.legs_disjoint c top c' top (fun e => hne (congrArg Prod.fst e)) h h'

/-- Without bulk insertions all ribbons are planar. -/
theorem isPlanar_of_isEmpty [IsEmpty X.Bulk] (r : Fin N.graph.ribbons) : N.IsPlanar r :=
  fun p => isEmptyElim p

variable {D : Double X} (hN : N.IsFRS D) {d : X.carrier → ℝ}
  {π : X.carrier → X.carrier} (hc : IsCollar d π) (hsh : N.IsShiftedBoundary d π)

/-- The ends of ribbons sit on the bases in their order. -/
theorem exists_attached_places (c : Fin N.graph.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ j z, (N.graph.legs c top)[j]? = some z → ∃ hj : j < xs.length,
        (N.strand z.1 (level z.2)).1 = N.plaque c (xs[j], level top) := by
  obtain ⟨xs, hs, hm, hf⟩ := N.legs_attached c top
  rw [List.forall₂_iff_get] at hf
  refine ⟨xs, hs, hm, fun j z hj => ?_⟩
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact ⟨hf.1 ▸ hj', congrArg Prod.fst (hf.2 j hj' (hf.1 ▸ hj')).1⟩

include hN hsh in
/-- The points of a boundary coupon in the collar form a half square which holds the leg of a
field strictly inside. -/
theorem exists_crossing {c : Fin N.graph.coupons} (hcb : IsBoundaryCoupon N c) :
    ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesAt d (N.plaque c) x₀ ∧
      (∀ y, N.kind c = .boundaryVertex y →
        ∃ t ∈ Icc (0 : ℝ) 1, π (N.plaque c (x₀, t)) = y.1) ∧
      ∀ b r, N.kind c = .boundaryField b → N.IsBoundaryLeg b r →
        d (N.strand r 1).1 < 1 ∧ ∃ x ∈ Ioo x₀ 1, (N.strand r 1).1 = N.plaque c (x, 0) := by
  obtain ⟨x₀, hx₀, hcr, hy₀⟩ := hsh.2.2.1 c hcb
  have hat : ∀ (x : ℝ) (e : Bool), x ∈ Ioo (0 : ℝ) 1 → d (N.plaque c (x, level e)) = 1 → x = x₀ :=
    fun x e hx h => ((hcr (x, level e)
      ⟨Ioo_subset_Icc_self hx, by cases e <;> simp [level]⟩).1.1 h)
  obtain ⟨bot, top, ⟨hb, -⟩, eb, -, -⟩ := hN.1.1 c
  refine ⟨x₀, hx₀, hcr, hy₀, ?_⟩
  · rintro b r hk ⟨c', hk', hr⟩
    obtain rfl : c' = c := (hN.1.2.2.2.1 b).unique hk' hk
    obtain ⟨m, u, rfl⟩ : ∃ m u, bot = [m, u] := by
      rw [hk] at eb
      match bot, eb with
      | [m, u], _ => exact ⟨m, u, rfl⟩
      | [], h => simp [CouponKind.bottom] at h
      | [_], h => simp [CouponKind.bottom] at h
      | _ :: _ :: _ :: _, h => simp [CouponKind.bottom] at h
    obtain ⟨xs, hs, hm, key⟩ := exists_attached_places c' false
    obtain ⟨hi, he⟩ := key 1 (r, true) hr
    have hb0 : (N.graph.legs c' false)[0]? = some (m, true) := by rw [hb]; rfl
    obtain ⟨hj, hj'⟩ := key 0 (m, true) hb0
    have h1 := hsh.2.1 _ ⟨c', Or.inr ⟨b, hk⟩, hb0⟩ 1 (right_mem_Icc.2 zero_le_one)
    rw [show (1 : ℝ) = level true from rfl, hj'] at h1
    have hlt : xs[0] < xs[1] := hs.getElem_lt_getElem_iff.2 Nat.zero_lt_one
    have hx : xs[0] = x₀ := hat _ false (hm _ (List.getElem_mem hj)) h1
    have hm1 := hm _ (List.getElem_mem hi)
    refine ⟨?_, xs[1], ⟨hx ▸ hlt, hm1.2⟩, he⟩
    rw [show (1 : ℝ) = level true from rfl, he]
    exact (hcr _ ⟨Ioo_subset_Icc_self hm1, by simp [level]⟩).2.2 (hx ▸ hlt)

/-- The part of a boundary coupon in the collar is connected. -/
theorem isPreconnected_collarSquare {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    {c : Fin N.graph.coupons} (hcr : CrossesAt d (N.plaque c) x₀) :
    IsPreconnected (N.plaque c '' (Icc x₀ 1 ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ N.plaque c '' (Icc x₀ 1 ×ˢ Icc (0 : ℝ) 1), d x ≤ 1) ∧
      ∀ q ∈ unitSquare, d (N.plaque c q) ≤ 1 → q ∈ Icc x₀ 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hsub : Icc x₀ 1 ×ˢ Icc (0 : ℝ) 1 ⊆ unitSquare :=
    prod_mono (Icc_subset_Icc_left hx₀.1.le) Subset.rfl
  refine ⟨(isPreconnected_Icc.prod isPreconnected_Icc).image _
    ((N.plaque_contMDiffOn c).continuousOn.mono hsub), ?_, fun q hq hle => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rcases hq.1.1.eq_or_lt with h | h
    · exact ((hcr q (hsub hq)).1.2 h.symm).le
    · exact ((hcr q (hsub hq)).2.2 h).le
  · rcases hle.eq_or_lt with h | h
    · exact ⟨⟨((hcr q hq).1.1 h).ge, hq.1.2⟩, hq.2⟩
    · exact ⟨⟨((hcr q hq).2.1 h).le, hq.1.2⟩, hq.2⟩

include hN hc hsh in
/-- **A boundary vertex lies over the circle of the point which names it.** -/
theorem proj_vertex_mem {c : Fin N.graph.coupons} {y} (hk : N.kind c = .boundaryVertex y)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (hd : d (N.plaque c q) ≤ 1) :
    π (N.plaque c q) ∈ connectedComponentIn ((𝓡∂ 2).boundary X.carrier) y.1 := by
  obtain ⟨x₀, hx₀, hcr, hy, -⟩ := exists_crossing hN hsh (Or.inl ⟨y, hk⟩)
  obtain ⟨t, ht, hty⟩ := hy y hk
  obtain ⟨hS, hle, hmem⟩ := isPreconnected_collarSquare hx₀ hcr
  rw [← hty]
  exact proj_mem_component hc hS hle (mem_image_of_mem _ (hmem q hq hd))
    (mem_image_of_mem _ ⟨⟨le_rfl, hx₀.2.le⟩, ht⟩)

/-- A point of a ribbon is on no module ribbon unless it is one. -/
theorem endsAsModule_of_mem {r r' : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hsl : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0) (hr' : N.EndsAsModule r')
    (h : (N.strand r s).1 ∈ (fun s => (N.strand r' s).1) '' Icc 0 1) : N.EndsAsModule r := by
  obtain ⟨s', hs', e⟩ := h
  rwa [(N.strand_injective r r' s hs s' hs'
    (Prod.ext e.symm ((hsl r s hs).trans (hsl r' s' hs').symm))).1]

/-- A leg of a field is no module ribbon. -/
theorem not_endsAsModule_leg {b : X.Bdry} {r : Fin N.graph.ribbons} (h : N.IsBoundaryLeg b r) :
    ¬ N.EndsAsModule r := by
  rintro ⟨c', -, h'⟩
  obtain ⟨c, hk, hr⟩ := h
  obtain rfl := coupon_eq_of_mem_legs (List.mem_of_getElem? h') (List.mem_of_getElem? hr)
  exact absurd ((List.getElem?_inj (List.getElem?_eq_some_iff.1 h').1
    (N.graph.legs_nodup c' false)).1 (h'.trans hr.symm)) (by simp)

include hN hsh in
/-- **The leg of a field stays in the collar.** -/
theorem depth_leg_lt_one [IsEmpty X.Bulk] {b : X.Bdry} {r : Fin N.graph.ribbons}
    (h : N.IsBoundaryLeg b r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : IsCollar d π) :
    d (N.strand r s).1 < 1 := by
  obtain ⟨c, hk, hr⟩ := id h
  obtain ⟨x₀, hx₀, hcr, -, hleg⟩ := exists_crossing hN hsh (Or.inr ⟨b, hk⟩)
  have hend := (hleg b r hk h).1
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, d (N.strand r u).1 ≠ 1 := by
    intro u hu he
    have hsl : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0 := fun r =>
      (hN.2.1.1 r (isPlanar_of_isEmpty r)).1
    rcases hsh.1 _ he with ⟨r', hr', hm⟩ | ⟨c', -, q, hq, hm⟩
    · exact not_endsAsModule_leg h (endsAsModule_of_mem hu hsl hr' hm)
    · obtain ⟨e, top, hmem, hue, -⟩ :=
        N.strand_plaque r c' u hu q hq (Prod.ext hm.symm (hsl r u hu))
      cases e
      · rw [show level false = (0 : ℝ) from rfl] at hue
        subst hue
        rw [(hN.2.1.2.2.1 b r h).1, (hc.1.eq_zero_iff _).2 (X.bdryPt_boundary b)] at he
        exact zero_ne_one he
      · rw [show level true = (1 : ℝ) from rfl] at hue
        exact (hend.trans_eq (hue ▸ he).symm).ne rfl
  have hcont : ContinuousOn (fun u => d (N.strand r u).1) (Icc 0 1) :=
    hc.1.contMDiff.continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn)
  by_contra! hge
  obtain ⟨u, hu, he⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.2 zero_le_one) hs
    hcont ⟨hend.le, hge⟩
  exact hne u hu he

include hN hc hsh in
/-- **The leg of a field lies over the circle of its insertion.** -/
theorem proj_leg_mem [IsEmpty X.Bulk] {b : X.Bdry} {r : Fin N.graph.ribbons}
    (h : N.IsBoundaryLeg b r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    π (N.strand r s).1 ∈ connectedComponentIn ((𝓡∂ 2).boundary X.carrier) (X.bdryPt b) := by
  have e : (N.strand r 0).1 = X.bdryPt b := congrArg Prod.fst (hN.2.1.2.2.1 b r h).1
  rw [← hc.2.2.1 _ (X.bdryPt_boundary b), ← e]
  refine proj_mem_component hc (isPreconnected_Icc.image _
    (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn)) ?_
    (mem_image_of_mem _ hs) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  rintro _ ⟨u, hu, rfl⟩
  exact (depth_leg_lt_one hN hsh h hu hc).le

include hN hc hsh in
/-- **A field lies over the circle of its insertion.** -/
theorem proj_field_mem [IsEmpty X.Bulk] {c : Fin N.graph.coupons} {b : X.Bdry}
    (hk : N.kind c = .boundaryField b) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hd : d (N.plaque c q) ≤ 1) :
    π (N.plaque c q) ∈ connectedComponentIn ((𝓡∂ 2).boundary X.carrier) (X.bdryPt b) := by
  obtain ⟨x₀, hx₀, hcr, -, hleg⟩ := exists_crossing hN hsh (Or.inr ⟨b, hk⟩)
  obtain ⟨bot, top, ⟨hb, -⟩, eb, -, -⟩ := hN.1.1 c
  obtain ⟨r, hr⟩ : ∃ r, (N.graph.legs c false)[1]? = some (r, true) := by
    rw [hk] at eb
    have hlen := congrArg List.length eb
    simp [CouponKind.bottom] at hlen
    refine ⟨bot[1]'(by omega), ?_⟩
    rw [hb, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rfl
  have hrl : N.IsBoundaryLeg b r := ⟨c, hk, hr⟩
  obtain ⟨hlt, x, hx, he⟩ := hleg b r hk hrl
  obtain ⟨hS, hle, hmem⟩ := isPreconnected_collarSquare hx₀ hcr
  have h1 := proj_leg_mem hN hc hsh hrl (right_mem_Icc.2 zero_le_one)
  rw [he] at h1
  rw [connectedComponentIn_eq h1]
  exact proj_mem_component hc hS hle (mem_image_of_mem _ (hmem q hq hd))
    (mem_image_of_mem _ ⟨Ioo_subset_Icc_self hx, left_mem_Icc.2 zero_le_one⟩)

include hN hsh in
/-- **Inner coupons are beyond the collar.** -/
theorem one_lt_depth_plaque [IsEmpty X.Bulk] {c : Fin N.graph.coupons}
    (hk : ¬ IsBoundaryCoupon N c) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    1 < d (N.plaque c q) := by
  by_contra! hd
  have hsl : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0 := fun r =>
    (hN.2.1.1 r (isPlanar_of_isEmpty r)).1
  have hmem : N.plaque c q ∈ N.shadow := Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
  rcases hsh.2.2.2.2 _ ⟨hmem, hd⟩ with (⟨r', hr', s, hs, he⟩ | ⟨c', hc', q', hq', he⟩) |
      ⟨b, r', hr', s, hs, he⟩
  · obtain ⟨e, top, hl, -, -⟩ := N.strand_plaque r' c s hs q hq (Prod.ext he (hsl r' s hs))
    cases e
    · obtain ⟨bot, tp, ⟨hb, ht⟩, -⟩ := hN.1.1 c
      obtain rfl : top = true := by
        cases top
        · rw [hb] at hl; simp at hl
        · rfl
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
      have htg := hN.1.2.2.2.2.1 c i r' hi
      obtain ⟨c₁, hc₁, h₁⟩ := hr'
      have hend : N.EndsAtEdge r' := by
        match hkc : N.kind c with
        | .pair p => exact isEmptyElim p
        | .bulkField p => exact isEmptyElim p
        | .boundaryVertex y => exact absurd (Or.inl ⟨y, hkc⟩) hk
        | .boundaryField b => exact absurd (Or.inr ⟨b, hkc⟩) hk
        | .vertex => simpa [Network.HasTarget, hkc] using htg
        | .edge => simpa [Network.HasTarget, hkc] using htg
      obtain ⟨c₂, hc₂, h₂⟩ := hend
      obtain rfl := coupon_eq_of_mem_legs (List.mem_of_getElem? h₁) h₂
      rcases hc₁ with ⟨y, hy⟩ | ⟨b, hb'⟩
      · exact absurd (hy.symm.trans hc₂) (by simp)
      · exact absurd (hb'.symm.trans hc₂) (by simp)
    · obtain ⟨bot, tp, ⟨hb, ht⟩, -⟩ := hN.1.1 c
      obtain rfl : top = false := by
        cases top
        · rfl
        · rw [ht] at hl; simp at hl
      obtain ⟨c₁, hc₁, h₁⟩ := hr'
      exact hk (coupon_eq_of_mem_legs hl (List.mem_of_getElem? h₁) ▸ hc₁)
  · exact hk ((N.plaque_injective c' c q' hq' q hq he).1 ▸ hc')
  · obtain ⟨e, top, hl, -, -⟩ := N.strand_plaque r' c s hs q hq (Prod.ext he (hsl r' s hs))
    obtain ⟨cb, hkb, hlb⟩ := id hr'
    cases e
    · exact ((hN.1.2.2.2.2.2 r' false).2 ⟨rfl, Or.inr ⟨b, hr'⟩⟩).2 c top hl
    · obtain ⟨bot, tp, ⟨hb, ht⟩, -⟩ := hN.1.1 c
      obtain rfl : top = false := by
        cases top
        · rfl
        · rw [ht] at hl; simp at hl
      exact hk (coupon_eq_of_mem_legs hl (List.mem_of_getElem? hlb) ▸ Or.inr ⟨b, hkb⟩)

end FieldTheoryResults.RTDefect

end
