/-
Fragments drawn in planes of world sheets.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.DrawnFragment
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.FragmentData

/-!
# Fragments in planes

The straight data of a fragment drawn through an embedded plane of a world sheet is a network in
the slice of vertices and edges, over the drawing, whose ribbons end at edges or beyond the box.

## Main results

* `FieldTheoryResults.RTDefect.exists_fragmentNetwork`: the network with its laws.
-/

open CategoryTheory MonoidalCategory Set DefectTQFT.FRS DefectTQFT.RTDefect
open DefectTQFT.FrobeniusNetwork
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The affine image of the unit square is the rectangle. -/
theorem image_unitSquare_affine {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (fun q : ℝ × ℝ => (a + q.1 * (b - a), c + q.2 * (d - c))) '' unitSquare =
      Icc a b ×ˢ Icc c d := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => ?_) fun p hp => ?_
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · refine ⟨((p.1 - a) / (b - a), (p.2 - c) / (d - c)),
      ⟨⟨div_nonneg (by linarith [hp.1.1]) (by linarith), ?_⟩,
        div_nonneg (by linarith [hp.2.1]) (by linarith), ?_⟩, ?_⟩
    · exact (div_le_one (by linarith)).2 (by linarith [hp.1.2])
    · exact (div_le_one (by linarith)).2 (by linarith [hp.2.2])
    · have h1 : b - a ≠ 0 := by linarith
      have h2 : d - c ≠ 0 := by linarith
      simp only [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2, add_sub_cancel]

/-- The affine image of the unit interval is the interval. -/
theorem image_Icc_affine (x : ℝ) {u v : ℝ} (h : u < v) :
    (fun s : ℝ => (x, u + s * (v - u))) '' Icc 0 1 = {x} ×ˢ Icc u v := by
  refine Subset.antisymm (image_subset_iff.2 fun s hs => ⟨rfl, ?_, ?_⟩) fun p hp => ?_
  · nlinarith [hs.1]
  · nlinarith [hs.2]
  · refine ⟨(p.2 - u) / (v - u), ⟨div_nonneg (by linarith [hp.2.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hp.2.2])⟩, Prod.ext hp.1.symm ?_⟩
    simp only [div_mul_cancel₀ _ (by linarith : v - u ≠ 0), add_sub_cancel]

/-- **A fragment in a plane.**  The ribbons and the rectangles of the data become those of a
network in the slice over the drawing, with vertices and edges for coupons. -/
theorem exists_fragmentNetwork [IsEmpty X.Bulk] {T : StraightData A} {fan : T.Coupon → Bool}
    (hT : T.IsFragment fan) {Ψ : ℝ × ℝ → X.carrier} (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ)
    (hΨi : Function.Injective Ψ) (hΨp : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      planeOrientation).PreservesAt X.orientation Ψ q)
    (hint : ∀ q, Ψ q ∈ (𝓡∂ 2).interior X.carrier) :
    ∃ (N : Network X) (rib : T.Ribbon ≃ Fin N.graph.ribbons)
      (cou : T.Coupon ≃ Fin N.graph.coupons),
      (∀ t, N.strand (rib t) = (fun s => (Ψ (T.place t,
          (T.levels t).1 + s * ((T.levels t).2 - (T.levels t).1)), (0 : ℝ))) ∧
        N.framing (rib t) = (fun _ => (0, 1)) ∧ N.colouring.ribbon (rib t) = A) ∧
      (∀ d, N.plaque (cou d) = (fun q => Ψ
          ((T.rect d).1.1 + q.1 * ((T.rect d).1.2 - (T.rect d).1.1),
            (T.rect d).2.1 + q.2 * ((T.rect d).2.2 - (T.rect d).2.1))) ∧
        Arrow.mk (N.colouring.coupon (cou d)) = Arrow.mk (T.morph d)) ∧
      (∀ c, N.HasShape c ∧ (N.kind c = .vertex ∨ N.kind c = .edge)) ∧
      (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand ρ s).2 = 0 ∧ N.framing ρ s = (0, 1)) ∧
      (∀ ρ, (N.strand ρ 1).1 ∈ Ψ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) → N.EndsAtEdge ρ) ∧
      (∀ ρ, N.graph.IsFree (ρ, false) →
        (N.strand ρ 0).1 ∉ Ψ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2)) ∧
      N.shadow = Ψ '' T.picture := by
  have hmap : ∀ (l : List T.Ribbon), l.map (fun _ => A) = List.replicate l.length A := fun l =>
    List.map_const' ..
  let kind : T.Coupon → CouponKind X := fun d => bif fan d then .vertex else .edge
  obtain ⟨N, rib, cou, hrib, hcou⟩ := exists_shownNetwork T kind
    (fun d => by
      cases hd : fan d
      · rw [hmap, (hT.edge d hd).1]; simp [kind, hd, CouponKind.bottom]
      · rw [(hT.vertex d hd).1]; simp [kind, hd, CouponKind.bottom])
    (fun d => by
      cases hd : fan d
      · rw [(hT.edge d hd).2.1]; simp [kind, hd, CouponKind.top]
      · rw [hmap, (hT.vertex d hd).2.1]; simp [kind, hd, CouponKind.top])
    (fun d => by
      cases hd : fan d
      · simpa [kind, hd, CouponKind.morphism] using (hT.edge d hd).2.2
      · simpa [kind, hd, CouponKind.morphism] using (hT.vertex d hd).2.2)
    hΨ hΨi hΨp hint
  refine ⟨N, rib, cou, hrib, fun d => ⟨(hcou d).1, (hcou d).2.2.2.1⟩, fun c => ?_,
    fun ρ s _ => ?_, fun ρ hin => ?_, fun ρ hfree hin => ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := cou.surjective c
    refine ⟨(hcou d).2.2.1, ?_⟩
    rw [(hcou d).2.1]
    cases hd : fan d <;> simp [kind, hd]
  · obtain ⟨t, rfl⟩ := rib.surjective ρ
    exact ⟨by rw [(hrib t).1], by rw [(hrib t).2.1]⟩
  · obtain ⟨t, rfl⟩ := rib.surjective ρ
    rw [(hrib t).1] at hin
    have hq := (hΨi.mem_set_image).1 hin
    rcases hT.upper t with h | ⟨-, d, hd, ht⟩
    · have := hq.2.2
      simp only [h, one_mul] at this
      linarith
    · refine ⟨cou d, ?_, ?_⟩
      · rw [(hcou d).2.1]
        simp [kind, hd]
      · rw [(hcou d).2.2.2.2.1]
        exact List.mem_map_of_mem ht
  · obtain ⟨t, rfl⟩ := rib.surjective ρ
    rw [(hrib t).1] at hin
    have hq := (hΨi.mem_set_image).1 hin
    rcases hT.lower t with h | ⟨-, d, ht⟩
    · have := hq.2.1
      simp only [h, zero_mul, add_zero] at this
      linarith
    · refine hfree.2 (cou d) true ?_
      rw [(hcou d).2.2.2.2.2]
      exact List.mem_map_of_mem ht
  · rw [StraightData.picture, image_union, image_iUnion, image_iUnion]
    show (⋃ c, N.plaque c '' unitSquare) ∪ _ = _
    rw [union_comm, ← rib.surjective.iUnion_comp, ← cou.surjective.iUnion_comp]
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun t => ?_) (iUnion_congr fun d => ?_)
    · rw [← image_Icc_affine _ (T.levels_lt t), image_image, (hrib t).1]
      exact Set.ext fun x => ⟨fun hx => (mem_iUnion.1 hx).elim fun _ hx => hx,
        fun hx => mem_iUnion.2 ⟨fun p => isEmptyElim p, hx⟩⟩
    · rw [← image_unitSquare_affine (T.rect_mem d).2.1 (T.rect_mem d).2.2.2, image_image,
        (hcou d).1]

end FieldTheoryResults.RTDefect

end
