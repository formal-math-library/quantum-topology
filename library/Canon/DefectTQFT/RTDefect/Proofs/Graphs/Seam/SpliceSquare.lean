/-
A fragment spliced into the plane of a coupon.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.FragmentNetwork
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.PlaneVectors
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.WaitingSplice
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Exists

/-!
# Splices of fragments

Straight data whose ribbons leave the box of a coupon plane on the lines of the legs of the
coupon take the place of the coupon: their drawing and the network are spliced along the frontier
of the box.

## Main definitions

* `FieldTheoryResults.RTDefect.spliceBox`: the open box.
* `FieldTheoryResults.RTDefect.HasLegsOf`: the data leave the box on the lines of the legs.

## Main results

* `FieldTheoryResults.RTDefect.exists_spliceSquare`: the spliced network, as a substitution near the
  waiting square which shows the data.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology DefectTQFT.FRS
open DefectTQFT.FRS.Network DefectTQFT.RTDefect
open RibbonGraphB (level outward unitSquare IsSameCoupon)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The open box along whose frontier a fragment is spliced. -/
def spliceBox : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2

/-- The ribbons of the data which run to the height `-2` or `3` are on the lines of the legs of the
coupon, none runs to both, and every leg is continued by such a ribbon. -/
structure HasLegsOf (T : StraightData A) (H : Network X) (c : Fin H.graph.coupons)
    (place : H.LegIndex c → ℝ) : Prop where
  /-- Ribbons from below stand on lower legs. -/
  low : ∀ t, (T.levels t).1 = -2 → ∃ j : H.LegIndex c, j.1 = false ∧ place j = T.place t
  /-- Ribbons to above stand on upper legs. -/
  high : ∀ t, (T.levels t).2 = 3 → ∃ j : H.LegIndex c, j.1 = true ∧ place j = T.place t
  /-- No ribbon passes through. -/
  not_through : ∀ t, (T.levels t).1 ∈ Ioo (0 : ℝ) 1 ∨ (T.levels t).2 ∈ Ioo (0 : ℝ) 1
  /-- Every leg is continued. -/
  leg : ∀ j : H.LegIndex c, ∃ t, T.place t = place j ∧
    bif j.1 then (T.levels t).2 = 3 else (T.levels t).1 = -2

omit [RightRigidCategory C] in
/-- The velocity of an upright segment drawn through a plane. -/
theorem curveVelocity_upright {Ψ : ℝ × ℝ → X.carrier} (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ)
    (p lo L : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (fun s => (Ψ (p, lo + s * L), (0 : ℝ))) s =
      (L • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ (p, lo + s * L) ((0 : ℝ), (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)), 0) := by
  have hγ : HasDerivAt (fun s : ℝ => ((p, lo + s * L) : ℝ × ℝ)) (0, L) s :=
    (hasDerivAt_const s p).prodMk ((((hasDerivAt_id' s).mul_const L).const_add lo).congr_deriv
      (one_mul L))
  have h := ((hΨ.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    (hasMFDerivAt_iff_hasFDerivAt.2 hγ.hasFDerivAt)).hasMFDerivWithinAt (s := Icc (0 : ℝ) 1)
  rw [curveVelocity_slice (f := fun s => Ψ (p, lo + s * L)) hs h.mdifferentiableWithinAt]
  refine Prod.ext ?_ rfl
  let d : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ (p, lo + s * L)
  refine ((DFunLike.congr_fun
    (h.mfderivWithin (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt) (1 : ℝ)).trans ?_)
  show d ((1 : ℝ) • ((0 : ℝ), L)) = L • d (0, 1)
  rw [← map_smul]
  simp

namespace IsCouponPlane

variable {H : Network X} {c : Fin H.graph.coupons} {l r : ℝ} {place : H.LegIndex c → ℝ}
  {Ψ : ℝ × ℝ → X.carrier} (h : IsCouponPlane H c l r place Ψ)
include h

/-- The coupon lies in the rectangle. -/
theorem plaque_subset (hlr : l ≤ r) :
    H.plaque c '' unitSquare ⊆ Ψ '' (Icc l r ×ˢ Icc (1 / 3 : ℝ) (2 / 3)) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨σ, hσ, -⟩ := h.square.symm
  refine ⟨rectPoint l r (σ ⟨q, hq⟩), ?_, (hσ ⟨q, hq⟩).symm⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (σ ⟨q, hq⟩).2
  simp only [rectPoint]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

variable (hdir : ∀ j : H.LegIndex c, (legAt j).2 = !j.1)
  (hslice : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (H.strand ρ s).2 = 0)
include hdir hslice

/-- **A leg seen in the box is in it until its base**: the times between a time at a height of
the box and the end at the coupon are in the box. -/
theorem times_mem_box {ρ : Fin H.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : (H.strand ρ s).1 ∈ Ψ '' spliceBox) :
    ∃ j : H.LegIndex c, (legAt j).1 = ρ ∧
      ∀ u ∈ uIcc s (level (!j.1)), (H.strand ρ u).1 ∈ Ψ '' spliceBox := by
  obtain ⟨q, hq, he⟩ := hin
  obtain ⟨j, rfl, hp, hside, -⟩ := h.ribbon ρ s hs q he.symm
  refine ⟨j, rfl, fun u hu => ?_⟩
  set f : Icc (0 : ℝ) 1 → X.carrier := fun u => (H.strand (legAt j).1 u).1
  have hfc : Continuous f := continuous_fst.comp
    (continuousOn_iff_continuous_domRestrict.1 (H.strand_contMDiffOn (legAt j).1).continuousOn)
  have hfi : Injective f := fun a b e => Subtype.ext (H.strand_injective _ _ a a.2 b b.2
    (Prod.ext e ((hslice _ _ a.2).trans (hslice _ _ b.2).symm))).2
  set base : ℝ := (1 + level j.1) / 3 with hbase
  have hbs : base ∈ sideHeights j.1 := by
    cases hj : j.1 <;> norm_num [hbase, hj, sideHeights, level]
  have hseg : uIcc q.2 base ⊆ sideHeights j.1 ∩ Ioo (-1 : ℝ) 2 := fun t ht => by
    refine ⟨?_, ordConnected_Ioo.uIcc_subset hq.2 ?_ ht⟩
    · cases hj : j.1 <;> simp only [hj, sideHeights, cond_true, cond_false] at hside hbs ⊢
      · exact ordConnected_Iic.uIcc_subset hside hbs ht
      · exact ordConnected_Ici.uIcc_subset hside hbs ht
    · cases hj : j.1 <;> norm_num [hbase, hj, level]
  -- the times of the segment from the point to the base form an interval
  set G : Set X.carrier := (fun t => Ψ (place j, t)) '' uIcc q.2 base
  have hG : IsPreconnected G := isPreconnected_uIcc.image _
    (h.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hGf : G ⊆ range f := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨v, hv, e⟩ := h.line j t (hseg ht).1
    exact ⟨⟨v, hv⟩, e⟩
  have hI := ((hG.preimage_of_isClosedMap hfi hfc.isClosedMap hGf).image _
    continuous_subtype_val.continuousOn).ordConnected
  have hm₁ : s ∈ Subtype.val '' (f ⁻¹' G) :=
    ⟨⟨s, hs⟩, ⟨q.2, left_mem_uIcc, by rw [← hp]; exact he⟩, rfl⟩
  have hm₂ : level (!j.1) ∈ Subtype.val '' (f ⁻¹' G) := by
    refine ⟨⟨level (!j.1), level_mem_Icc _⟩, ⟨base, right_mem_uIcc, ?_⟩, rfl⟩
    show Ψ (place j, base) = (H.strand (legAt j).1 (level (!j.1))).1
    rw [← hdir j]
    exact (h.point j).symm
  obtain ⟨v, ⟨t, ht, e⟩, rfl⟩ := hI.uIcc_subset hm₁ hm₂ hu
  exact ⟨(place j, t), ⟨hp ▸ hq.1, (hseg ht).2⟩, e⟩

omit hdir hslice in
/-- A leg leaves the box at two times at least. -/
theorem two_times_outside (j : H.LegIndex c) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, u ≠ v ∧
      (H.strand (legAt j).1 u).1 ∉ Ψ '' spliceBox ∧
      (H.strand (legAt j).1 v).1 ∉ Ψ '' spliceBox := by
  have key : ∀ t ∈ sideHeights j.1, t ∉ Ioo (-1 : ℝ) 2 → ∃ u ∈ Icc (0 : ℝ) 1,
      (H.strand (legAt j).1 u).1 = Ψ (place j, t) ∧
        (H.strand (legAt j).1 u).1 ∉ Ψ '' spliceBox := fun t ht hn => by
    obtain ⟨u, hu, e⟩ := h.line j t ht
    refine ⟨u, hu, e, fun ⟨q, hq, e'⟩ => hn ?_⟩
    rw [h.injective (e'.trans e)] at hq
    exact hq.2
  cases hj : j.1
  · obtain ⟨u, hu, eu, nu⟩ := key (-3) (by norm_num [sideHeights, hj]) (by norm_num)
    obtain ⟨v, hv, ev, nv⟩ := key (-2) (by norm_num [sideHeights, hj]) (by norm_num)
    refine ⟨u, hu, v, hv, fun e => ?_, nu, nv⟩
    subst e
    simpa using h.injective (eu.symm.trans ev)
  · obtain ⟨u, hu, eu, nu⟩ := key 3 (by norm_num [sideHeights, hj]) (by norm_num)
    obtain ⟨v, hv, ev, nv⟩ := key 4 (by norm_num [sideHeights, hj]) (by norm_num)
    refine ⟨u, hu, v, hv, fun e => ?_, nu, nv⟩
    subst e
    simpa using h.injective (eu.symm.trans ev)

end IsCouponPlane

/-- The legs of a waiting square are of colour `A` and point upwards. -/
theorem legs_of_isPendingCoupon {H : Network X} {c : Fin H.graph.coupons}
    (hc : IsPendingCoupon H c) (j : H.LegIndex c) :
    (legAt j).2 = !j.1 ∧ H.colouring.ribbon (legAt j).1 = A := by
  obtain ⟨-, bot, top, ⟨hb, ht⟩, hcase⟩ := hc
  have hall : ∀ L, (∀ Y ∈ L, Y = A) → ∀ l : List (Fin H.graph.ribbons),
      l.map H.colouring.ribbon = L → ∀ x ∈ l, H.colouring.ribbon x = A :=
    fun L hL l hl x hx => hL _ (hl ▸ List.mem_map_of_mem hx)
  obtain ⟨hA, hA'⟩ : (∀ x ∈ bot, H.colouring.ribbon x = A) ∧
      ∀ x ∈ top, H.colouring.ribbon x = A := by
    rcases hcase with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
      exact ⟨hall _ (by simp) _ h1, hall _ (by simp) _ h2⟩
  have hm := legAt_mem j
  cases hj : j.1 <;> rw [hj] at hm <;> [rw [hb] at hm; rw [ht] at hm] <;>
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hm <;> rw [← e]
  exacts [⟨rfl, hA x hx⟩, ⟨rfl, hA' x hx⟩]

/-- **The fragment spliced into the plane of a waiting square.** -/
theorem exists_spliceSquare {D : Double X} {H : Network X} {c : Fin H.graph.coupons} {l r : ℝ}
    {place : H.LegIndex c → ℝ} {Ψ : ℝ × ℝ → X.carrier} (h : IsCouponPlane H c l r place Ψ)
    (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) (hH : IsNearlyFRS H) (hc : IsPendingCoupon H c)
    {d : X.carrier → ℝ} (hdeep : ∀ q, 1 < d (Ψ q))
    {T : StraightData A} {fan : T.Coupon → Bool} (hF : T.IsFragment fan)
    (hT : HasLegsOf T H c place) [IsEmpty X.Bulk] :
    ∃ (F H' : Network X), F.shadow = Ψ '' T.picture ∧
      IsSubstitutedNear d (Ψ '' spliceBox) F H H' ∧
      ShowsSketch H' Ψ T ∧ AgreeOn D.height H H' (Ψ '' columnSlice)ᶜ := by
  obtain ⟨F, rib, cou, hrib, hcou, hshape, hFsl, hfinish, hstart, hshadow⟩ :=
    exists_fragmentNetwork hF h.smooth h.injective h.positive h.interior
  have hdir : ∀ j : H.LegIndex c, (legAt j).2 = !j.1 := fun j =>
    (legs_of_isPendingCoupon hc j).1
  have hcol : ∀ j : H.LegIndex c, H.colouring.ribbon (legAt j).1 = A := fun j =>
    (legs_of_isPendingCoupon hc j).2
  have hslice := hH.slice
  have hvert := hH.vertical
  have hfree : ∀ ρ e, H.graph.IsFree (ρ, e) → (H.strand ρ (level e)).1 ∉ range Ψ := by
    rintro ρ e hf ⟨q, hq⟩
    obtain ⟨rfl, b, hb⟩ := (hH.free ρ e).1 hf
    have hbd := X.bdryPt_boundary b
    rw [show H.strand ρ (level false) = H.strand ρ 0 from rfl, hH.leg_start b ρ hb] at hq
    rw [← show Ψ q = X.bdryPt b from hq, ← ModelWithCorners.compl_interior] at hbd
    exact hbd (h.interior q)
  let Γ := planeChart h.smooth h.injective h.positive h.interior
  -- a margin at the sides
  obtain ⟨δ, hδ, hδT, hδd, hδl, hδr⟩ : ∃ δ > (0 : ℝ),
      (∀ t, T.place t ∈ Icc δ (1 - δ)) ∧
      (∀ d, δ ≤ (T.rect d).1.1 ∧ (T.rect d).1.2 ≤ 1 - δ) ∧ δ ≤ l ∧ r ≤ 1 - δ := by
    have hle : ∀ {x : ℝ}, 0 < x → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ x := fun hx =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx)
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ t, T.place t ∈ Icc δ (1 - δ)) ∧
        (∀ d, δ ≤ (T.rect d).1.1 ∧ (T.rect d).1.2 ≤ 1 - δ) ∧ δ ≤ l ∧ r ≤ 1 - δ := by
      refine (eventually_all.2 fun t => ?_).and ((eventually_all.2 fun d => ?_).and
        ((hle hl).and ((hle (sub_pos.2 hr)).mono fun δ hδ => by linarith)))
      · filter_upwards [hle (T.place_mem t).1, hle (sub_pos.2 (T.place_mem t).2)] with δ h1 h2
        exact ⟨h1, by linarith⟩
      · filter_upwards [hle (T.rect_mem d).1, hle (sub_pos.2 (T.rect_mem d).2.2.1)] with δ h1 h2
        exact ⟨h1, by linarith⟩
    obtain ⟨δ, hδ, h0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, h0, hδ⟩
  set ring : Set (ℝ × ℝ) :=
    (Ioo (-1 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 3) \ (Icc δ (1 - δ) ×ˢ Icc (0 : ℝ) 1) with hring
  have hboxopen : IsOpen (Ψ '' spliceBox) :=
    Γ.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) (subset_univ _)
  have hringopen : IsOpen (Ψ '' ring) := Γ.isOpen_image
    ((isOpen_Ioo.prod isOpen_Ioo).sdiff (isClosed_Icc.prod isClosed_Icc)) (subset_univ _)
  have hclos : closure (Ψ '' spliceBox) ⊆ Ψ '' columnRect :=
    closure_minimal (image_mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩)
      (isCompact_columnRect.image h.smooth.continuous).isClosed
  have hfr : frontier (Ψ '' spliceBox) ⊆ Ψ '' ring := by
    rw [hboxopen.frontier_eq]
    rintro x ⟨hx, hxn⟩
    obtain ⟨q, ⟨⟨q1, q2⟩, q3, q4⟩, rfl⟩ := hclos hx
    refine ⟨q, ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨⟨a1, a2⟩, b1, b2⟩ => hxn (mem_image_of_mem Ψ
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)⟩, rfl⟩
  have hmem : ∀ q, Ψ q ∈ Ψ '' spliceBox ↔ q ∈ spliceBox := fun q => h.injective.mem_set_image
  have hrect : ∀ d, ∀ q ∈ unitSquare, ∃ p ∈ Icc δ (1 - δ) ×ˢ Icc (0 : ℝ) 1,
      p ∈ spliceBox ∧ F.plaque (cou d) q = Ψ p := fun d q hq => by
    refine ⟨((T.rect d).1.1 + q.1 * ((T.rect d).1.2 - (T.rect d).1.1),
      (T.rect d).2.1 + q.2 * ((T.rect d).2.2 - (T.rect d).2.1)), ?_, ?_, by rw [(hcou d).1]⟩
    all_goals
      obtain ⟨h1, h2, h3, h4⟩ := T.rect_mem d
      obtain ⟨h5, h6⟩ := hF.heights d
      obtain ⟨h7, h8⟩ := hδd d
      obtain ⟨⟨a, b⟩, a', b'⟩ := hq
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;>
        nlinarith [mul_nonneg a (sub_nonneg.2 h2.le), mul_nonneg a' (sub_nonneg.2 h4.le),
          mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 h2.le),
          mul_nonneg (sub_nonneg.2 b') (sub_nonneg.2 h4.le)]
  -- the height of a point of the fragment
  set ht : T.Ribbon → ℝ → ℝ := fun t s =>
    (T.levels t).1 + s * ((T.levels t).2 - (T.levels t).1) with hht
  have hFst : ∀ t s, F.strand (rib t) s = (Ψ (T.place t, ht t s), (0 : ℝ)) := fun t s => by
    rw [(hrib t).1]
  have hmono : ∀ t, StrictMono (ht t) := fun t a b hab => by
    simp only [hht]
    nlinarith [T.levels_lt t]
  have hlev : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ht t s ∈ Icc (T.levels t).1 (T.levels t).2 :=
    fun t s hs => by
      constructor <;> simp only [hht] <;> nlinarith [hs.1, hs.2, T.levels_lt t]
  have hFbox : ∀ t s, (F.strand (rib t) s).1 ∈ Ψ '' spliceBox ↔ ht t s ∈ Ioo (-1 : ℝ) 2 :=
    fun t s => by
      rw [hFst, hmem]
      exact ⟨fun h => h.2, fun h => ⟨T.place_mem t, h⟩⟩
  have hsides : ∀ t, ((T.levels t).1 ∈ Ioo (0 : ℝ) 1 ∨ (T.levels t).1 = -2) ∧
      ((T.levels t).2 ∈ Ioo (0 : ℝ) 1 ∨ (T.levels t).2 = 3) := fun t =>
    ⟨(hF.lower t).symm.imp_left And.left, (hF.upper t).symm.imp_left And.left⟩
  have hbd : ∀ t, (T.levels t).1 < 1 ∧ 0 < (T.levels t).2 := fun t =>
    ⟨(hsides t).1.elim And.right fun e => by rw [e]; norm_num,
      (hsides t).2.elim And.left fun e => by rw [e]; norm_num⟩
  -- the two networks can be cut at the box
  have hFs : F.IsSpliceable (Ψ '' spliceBox) (Ψ '' ring) := by
    refine ⟨fun i => Or.inl ?_, fun ρ => ?_, fun ρ => ?_, fun ρ => ?_, fun ρ s _ _ => ?_⟩
    · obtain ⟨d, rfl⟩ := cou.surjective i
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, -, hp, e⟩ := hrect d q hq
      exact e ▸ mem_image_of_mem Ψ hp
    all_goals obtain ⟨t, rfl⟩ := rib.surjective ρ
    · have hnf : ∀ y, (y ∈ Ioo (0 : ℝ) 1 ∨ y = -2 ∨ y = 3) →
          Ψ (T.place t, y) ∉ frontier (Ψ '' spliceBox) := fun y hy hf => by
        rw [hboxopen.frontier_eq] at hf
        rcases hy with hy | rfl | rfl
        · exact hf.2 (mem_image_of_mem Ψ ⟨T.place_mem t, by linarith [hy.1], by linarith [hy.2]⟩)
        all_goals
          obtain ⟨q, hq, e⟩ := hclos hf.1
          rw [h.injective e] at hq
          linarith [hq.2.1, hq.2.2]
      rw [hFst, hFst]
      refine ⟨hnf _ ?_, hnf _ ?_⟩ <;> simp only [hht]
      · rw [zero_mul, add_zero]
        exact (hsides t).1.imp_right Or.inl
      · rw [one_mul, add_sub_cancel]
        exact (hsides t).2.imp_right Or.inr
    · refine ⟨fun a ha b hb s hs => ⟨⟨ha.1.1.trans hs.1, hs.2.trans hb.1.2⟩, fun hin => ?_⟩⟩
      have hm := hmono t
      have hca := fun h' => ha.2 ((hFbox t a).2 h')
      have hcb := fun h' => hb.2 ((hFbox t b).2 h')
      obtain ⟨i1, i2⟩ := (hFbox t s).1 hin
      have h1 := hm.monotone hs.1
      have h2 := hm.monotone hs.2
      have c1 : ht t a ≤ -1 := not_lt.1 fun h' => hca ⟨h', h1.trans_lt i2⟩
      have c2 : 2 ≤ ht t b := not_lt.1 fun h' => hcb ⟨i1.trans_le h2, h'⟩
      rcases hT.not_through t with h' | h'
      · linarith [(hlev t a ha.1).1, h'.1]
      · linarith [(hlev t b hb.1).2, h'.2]
    · intro hne
      obtain ⟨s₀, hs₀, hout⟩ := hne
      have hd := T.levels_lt t
      have hor : (T.levels t).1 = -2 ∨ (T.levels t).2 = 3 := by
        by_contra hno
        rw [not_or] at hno
        refine hout ((hFbox t s₀).2 ⟨?_, ?_⟩)
        · linarith [((hsides t).1.resolve_right hno.1).1, (hlev t s₀ hs₀).1]
        · linarith [((hsides t).2.resolve_right hno.2).2, (hlev t s₀ hs₀).2]
      have key : ∀ y ∈ Icc (T.levels t).1 (T.levels t).2, y ∉ Ioo (-1 : ℝ) 2 →
          ∃ s ∈ F.outsideTimes (Ψ '' spliceBox) (rib t), ht t s = y := fun y hy hn => by
        have e : ht t ((y - (T.levels t).1) / ((T.levels t).2 - (T.levels t).1)) = y := by
          simp only [hht]
          rw [div_mul_cancel₀ _ (sub_pos.2 hd).ne', add_sub_cancel]
        refine ⟨_, ⟨⟨div_nonneg (by linarith [hy.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hy.2])⟩, fun hin => hn ?_⟩, e⟩
        rw [← e]
        exact (hFbox t _).1 hin
      obtain ⟨hlo, hhi⟩ := hbd t
      rcases hor with h' | h'
      · obtain ⟨u, hu, eu⟩ := key (-2) ⟨h'.le, by linarith⟩ (by norm_num)
        obtain ⟨v, hv, ev⟩ := key (-3 / 2) ⟨by linarith, by linarith⟩ (by norm_num)
        exact ⟨u, hu, v, hv, fun e => by rw [e, ev] at eu; norm_num at eu⟩
      · obtain ⟨u, hu, eu⟩ := key 3 ⟨by linarith, h'.ge⟩ (by norm_num)
        obtain ⟨v, hv, ev⟩ := key (5 / 2) ⟨by linarith, by linarith⟩ (by norm_num)
        exact ⟨u, hu, v, hv, fun e => by rw [e, ev] at eu; norm_num at eu⟩
    · rw [hFst, (hrib t).2.1]
      exact ⟨rfl, rfl⟩
  have honly : ∀ i, i ≠ c → Disjoint (H.plaque i '' unitSquare) (closure (Ψ '' spliceBox)) :=
    fun i hi => (h.only i hi).mono_right (hclos.trans (image_subset_range _ _))
  have hcbox : H.plaque c '' unitSquare ⊆ Ψ '' spliceBox :=
    (h.plaque_subset hlr).trans (image_mono fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
  have hHs : H.IsSpliceable (Ψ '' spliceBox) (Ψ '' ring) := by
    refine ⟨fun i => ?_, fun ρ => ?_, fun ρ => ?_, fun ρ => ?_,
      fun ρ s hs _ => ⟨hslice ρ s hs, hvert ρ s hs⟩⟩
    · by_cases hi : i = c
      exacts [Or.inl (hi ▸ hcbox), Or.inr (honly i hi)]
    · suffices key : ∀ e, (H.strand ρ (level e)).1 ∉ frontier (Ψ '' spliceBox) from
        ⟨key false, key true⟩
      intro e hf
      rw [hboxopen.frontier_eq] at hf
      by_cases hfr' : H.graph.IsFree (ρ, e)
      · exact hfree ρ e hfr' ((hclos.trans (image_subset_range _ _)) hf.1)
      obtain ⟨c', top, hm⟩ : ∃ c' top, (ρ, e) ∈ H.graph.legs c' top := by
        by_contra hn
        exact hfr' ⟨H.annular_eq ρ, fun c' top hm => hn ⟨c', top, hm⟩⟩
      have hpt := point_mem_plaque_of_mem_legs (b := (ρ, e)) hm
      by_cases hi : c' = c
      · subst hi; exact hf.2 (hcbox hpt)
      · exact disjoint_left.1 (honly c' hi) hpt hf.1
    · refine ⟨fun a ha b hb s hs => ⟨⟨ha.1.1.trans hs.1, hs.2.trans hb.1.2⟩, fun hin => ?_⟩⟩
      obtain ⟨j, -, hu⟩ :=
        h.times_mem_box hdir hslice ⟨ha.1.1.trans hs.1, hs.2.trans hb.1.2⟩ hin
      cases hj : j.1 <;> rw [hj] at hu
      · exact hb.2 (hu b (mem_uIcc_of_le hs.2 (by simpa [level] using hb.1.2)))
      · exact ha.2 (hu a (mem_uIcc_of_ge (by simpa [level] using ha.1.1) hs.1))
    · intro _
      by_cases hall : ∀ s ∈ Icc (0 : ℝ) 1, (H.strand ρ s).1 ∉ Ψ '' spliceBox
      · exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, hall 0 ⟨le_rfl, zero_le_one⟩⟩, 1,
          ⟨⟨zero_le_one, le_rfl⟩, hall 1 ⟨zero_le_one, le_rfl⟩⟩, zero_ne_one⟩
      push Not at hall
      obtain ⟨s, hs, hin⟩ := hall
      obtain ⟨j, rfl, -⟩ := h.times_mem_box hdir hslice hs hin
      obtain ⟨u, hu, v, hv, hne, nu, nv⟩ := h.two_times_outside j
      exact ⟨u, ⟨hu, nu⟩, v, ⟨hv, nv⟩, hne⟩
  -- over the band both networks are the lines of the legs
  have hvel : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, curveVelocity (F.strand (rib t)) s =
      (((T.levels t).2 - (T.levels t).1) • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ (T.place t, ht t s)
        ((0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)), 0) := fun t s hs => by
    rw [(hrib t).1]
    exact curveVelocity_upright h.smooth _ _ _ hs
  have hsame : ∀ (t : T.Ribbon) (s : ℝ) (ρ : Fin H.graph.ribbons) (τ : ℝ), s ∈ Icc (0 : ℝ) 1 →
      τ ∈ Icc (0 : ℝ) 1 → (H.strand ρ τ).1 = Ψ (T.place t, ht t s) →
        SameAt (F.strand (rib t)) (F.framing (rib t)) s (H.strand ρ) (H.framing ρ) τ ∧
          F.colouring.ribbon (rib t) = H.colouring.ribbon ρ := fun t s ρ τ hs hτ e => by
    obtain ⟨j, rfl, -, -, x, hx, hv⟩ := h.ribbon ρ τ hτ _ e
    refine ⟨⟨?_, ?_, ((T.levels t).2 - (T.levels t).1) / x,
      div_pos (sub_pos.2 (T.levels_lt t)) hx, ?_⟩, (hrib t).2.2.trans (hcol j).symm⟩
    · rw [hFst]
      exact Prod.ext e.symm (hslice _ τ hτ).symm
    · rw [(hrib t).2.1, hvert _ τ hτ]
    · rw [hvel t s hs]
      refine Prod.ext ?_ ?_
      · show _ = _ • (curveVelocity (H.strand (legAt j).1) τ).1
        rw [hv]
        exact ((smul_smul _ _ _).trans (congrArg (· • _) (div_mul_cancel₀ _ hx.ne'))).symm
      · show (0 : ℝ) = _ • (curveVelocity (H.strand (legAt j).1) τ).2
        rw [curveVelocity_snd_eq_zero (H.strand_contMDiffOn _) hτ (hslice _), smul_zero]
  have hbeyond : ∀ p y, p ∈ Icc δ (1 - δ) → (p, y) ∈ ring → y < 0 ∨ 1 < y := fun p y hp hm => by
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    exact hm.2 ⟨hp, hn⟩
  have hnoC : ∀ (M : Network X), (∀ i, Disjoint (M.plaque i '' unitSquare) (Ψ '' ring)) →
      {w ∈ M.couponFigure | ∃ q, (w.1 q).1 ∈ Ψ '' ring} = ∅ := fun M hM => by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨⟨i, -, hsame⟩, q, hq⟩
    obtain ⟨σ, hσ, -⟩ := id hsame
    rw [hσ] at hq
    exact disjoint_left.1 (hM i) (mem_image_of_mem _ (σ q).2) hq
  have hagree : AgreeOn D.height F H (Ψ '' ring) := by
    refine ⟨Set.ext fun z => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨⟨ρ, s, hs, hh, a, ha, b, hb, c', rfl⟩, hU⟩
      obtain ⟨t, rfl⟩ := rib.surjective ρ
      have hU' : (T.place t, ht t s) ∈ ring := by
        rw [hFst] at hU
        exact h.injective.mem_set_image.1 hU
      obtain ⟨j, hj, hjs⟩ : ∃ j, place j = T.place t ∧ ht t s ∈ sideHeights j.1 := by
        obtain ⟨h1, h2⟩ := hlev t s hs
        rcases hbeyond _ _ (hδT t) hU' with hy | hy
        · obtain ⟨j, hj, hp⟩ := hT.low t ((hsides t).1.resolve_left fun h' => by linarith [h'.1])
          exact ⟨j, hp, by rw [hj]; simp [sideHeights]; linarith⟩
        · obtain ⟨j, hj, hp⟩ := hT.high t ((hsides t).2.resolve_left fun h' => by linarith [h'.2])
          exact ⟨j, hp, by rw [hj]; simp [sideHeights]; linarith⟩
      obtain ⟨τ, hτ, e⟩ := h.line j _ hjs
      obtain ⟨hsm, hc⟩ := hsame t s _ τ hs hτ (by rw [e, hj])
      exact ⟨mem_strandFigure_of_sameAt hτ hsm hc hh ha hb, hU⟩
    · rintro ⟨⟨ρ, τ, hτ, hh, a, ha, b, hb, c', rfl⟩, hU⟩
      obtain ⟨q, hq, e⟩ := hU
      obtain ⟨j, rfl, hqp, hqs, -⟩ := h.ribbon ρ τ hτ q e.symm
      obtain ⟨t, htp, hend⟩ := hT.leg j
      have hy := hbeyond q.1 q.2 (by rw [hqp, ← htp]; exact hδT t) hq
      have hqI : q.2 ∈ Icc (T.levels t).1 (T.levels t).2 := by
        cases hj : j.1 <;> simp only [hj, cond_true, cond_false, sideHeights] at hend hqs
        · exact ⟨by linarith [hq.1.2.1],
            by rcases hy with hy | hy <;> linarith [(hbd t).2, show q.2 ≤ 1 / 3 from hqs]⟩
        · exact ⟨by rcases hy with hy | hy <;> linarith [(hbd t).1, show 2 / 3 ≤ q.2 from hqs],
            by linarith [hq.1.2.2]⟩
      obtain ⟨s, hs, hse⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ht t s = q.2 := by
        have hd := sub_pos.2 (T.levels_lt t)
        refine ⟨(q.2 - (T.levels t).1) / ((T.levels t).2 - (T.levels t).1),
          ⟨div_nonneg (by linarith [hqI.1]) hd.le,
            (div_le_one hd).2 (by linarith [hqI.2])⟩, ?_⟩
        simp only [hht]
        rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]
      obtain ⟨hsm, hc⟩ := hsame t s _ τ hs hτ (by rw [← e, htp, ← hqp, hse])
      exact ⟨mem_strandFigure_of_sameAt hs hsm.symm hc.symm hh ha hb, q, hq, e⟩
    · rw [hnoC F (fun i => ?fragment), hnoC H (fun i => ?network)]
      case fragment =>
        obtain ⟨d, rfl⟩ := cou.surjective i
        refine disjoint_left.2 ?_
        rintro _ ⟨q, hq, rfl⟩ hm
        obtain ⟨p, hp, -, e⟩ := hrect d q hq
        rw [e, h.injective.mem_set_image] at hm
        exact hm.2 hp
      case network =>
        by_cases hi : i = c
        · refine disjoint_left.2 fun x hx hm => ?_
          obtain ⟨p, hp, rfl⟩ := h.plaque_subset hlr (hi ▸ hx)
          rw [h.injective.mem_set_image] at hm
          exact hm.2 ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
            by linarith [hp.2.1], by linarith [hp.2.2]⟩
        · exact (h.only i hi).mono_right (image_subset_range _ _)
  obtain ⟨H', hH'⟩ := exists_isSplice hFs hHs hboxopen hringopen hfr
    (fun x hx => by
      obtain ⟨q, -, rfl⟩ := hx
      refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e => ?_
      have hb := (D.isBoundaryDefining.eq_zero_iff _).1 e.symm
      rw [← ModelWithCorners.compl_interior] at hb
      exact hb (h.interior q)) hagree
  have hshows : ShowsSketch H' Ψ T := by
    refine ⟨fun ρ s hs q hq e => ?_, fun t y hy hy' => ?_, fun d => ?_, fun i => ?_⟩
    · have hbox : (H'.strand ρ s).1 ∈ Ψ '' spliceBox := by
        by_contra hout
        obtain ⟨ρ', s', hs', -, e', -⟩ := hH'.exists_source_out ρ hs hout
        obtain ⟨j, -, hp, -⟩ := h.ribbon ρ' s' hs' q (by rw [← e', e])
        obtain ⟨t, htp, -⟩ := hT.leg j
        exact hout (e ▸ mem_image_of_mem Ψ ⟨hp ▸ htp ▸ T.place_mem t, hq.2⟩)
      obtain ⟨ρ', s', hs', hc, e', -, x, hx, hv⟩ := hH'.exists_source_in ρ hs hbox
      obtain ⟨t, rfl⟩ := rib.surjective ρ'
      rw [hFst, Prod.ext_iff] at e'
      obtain rfl := h.injective (e'.1.symm.trans e)
      refine ⟨t, rfl, hlev t s' hs', hc.trans (hrib t).2.2,
        x * ((T.levels t).2 - (T.levels t).1), mul_pos hx (sub_pos.2 (T.levels_lt t)), ?_⟩
      rw [hv, hvel t s' hs']
      exact smul_smul _ _ _
    · have hd := sub_pos.2 (T.levels_lt t)
      set s := (y - (T.levels t).1) / ((T.levels t).2 - (T.levels t).1) with hsdef
      have hse : ht t s = y := by
        simp only [hht, hsdef]
        rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]
      have hs : s ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hy.1]) hd.le, (div_le_one hd).2 (by linarith [hy.2])⟩
      obtain ⟨ρ, τ, hτ, -, e, -⟩ := hH'.ribbon_in (rib t) s hs ((hFbox t s).2 (hse ▸ hy'))
      exact ⟨ρ, τ, hτ, by rw [e, hFst, hse]⟩
    · refine ⟨(hF.heights d).1, (hF.heights d).2, ?_⟩
      obtain ⟨i, hi⟩ := hH'.coupon_in (cou d) (by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨p, -, hp, e⟩ := hrect d q hq
        exact e ▸ mem_image_of_mem Ψ hp)
      refine ⟨i, hi.coupon.trans (hcou d).2, ?_⟩
      convert IsSameCoupon.refl (unitSquare.domRestrict (H'.plaque i)) using 1
      funext q
      show _ = H'.plaque i q
      rw [hi.plaque, (hcou d).1]
      exact congrArg Ψ (Prod.ext (by simp [StraightData.square, mul_comm])
        (by simp [StraightData.square, mul_comm]))
    · rcases hH'.coupon i with ⟨hsub, i₀, hi⟩ | ⟨hd', i₀, hi⟩
      · obtain ⟨d, rfl⟩ := cou.surjective i₀
        refine Or.inr ⟨d, hi.coupon.trans (hcou d).2, ?_⟩
        convert IsSameCoupon.refl (unitSquare.domRestrict (H'.plaque i)) using 1
        funext q
        show _ = H'.plaque i q
        rw [hi.plaque, (hcou d).1]
        exact congrArg Ψ (Prod.ext (by simp [StraightData.square, mul_comm])
          (by simp [StraightData.square, mul_comm]))
      · have hne : i₀ ≠ c := by
          rintro rfl
          have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
          exact disjoint_left.1 hd' (mem_image_of_mem _ hq)
            (subset_closure (hi.plaque ▸ hcbox (mem_image_of_mem _ hq)))
        exact Or.inl (hi.plaque ▸ (h.only i₀ hne).mono_right (image_subset_range _ _))
  refine ⟨F, H', hshadow,
    { isOpen := hboxopen
      deep := fun x hx => by
        obtain ⟨q, -, rfl⟩ := hclos hx
        exact hdeep q
      inner := fun x hx => by
        obtain ⟨q, -, rfl⟩ := hclos hx
        exact h.interior q
      spliceable := ⟨_, hFs, hHs⟩
      splice := hH'
      fragment := hshape
      finish := hfinish
      start := hstart
      slice := fun ρ s hs => (hFsl ρ s hs).1
      vertical := fun ρ s hs => (hFsl ρ s hs).2
      waiting := fun i hi => by
        by_cases hne : i = c
        · exact hne ▸ hc
        · have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
          exact absurd (subset_closure (hi (mem_image_of_mem _ h0)))
            (disjoint_left.1 (honly i hne) (mem_image_of_mem _ h0))
      exists_waiting := ⟨c, hcbox⟩
      cross := fun ρ s hs hfs => by
        obtain ⟨q, -, e⟩ := hclos (frontier_subset_closure hfs)
        obtain ⟨j, rfl, -⟩ := h.ribbon ρ s hs q e.symm
        exact ⟨c, (legAt j).2, j.1, hcbox, legAt_mem j⟩ },
    hshows, (hH'.agreeOn_out hHs.coupon).symm.mono
      (compl_subset_compl.2 (image_mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩))⟩

end FieldTheoryResults.RTDefect

end
