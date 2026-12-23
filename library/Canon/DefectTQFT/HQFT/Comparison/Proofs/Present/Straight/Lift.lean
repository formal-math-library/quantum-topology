/-
Lifts of graphs with straight coupons in a free slab.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Clearing
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Coupons

/-!
# Straight lifts

Once the coupons of a lift are straight, its arcs continue them straight for a short while, and
a clearing of the slab about the coupons pushes the link and the rest of the arcs out.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphLift.eventually_straightEnds`: the straight ends of the arcs.
* `FieldTheoryResults.SurgeryHQFT.GraphLift.exists_isStraight`: every lift moves to a straight one.
-/

open Set Filter Topology Function Metric CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A straight coupon depends continuously on the point of the box. -/
theorem continuous_straightCoupon (g p r : ℕ) (b : ℝ) : Continuous (straightCoupon g p r b) := by
  unfold straightCoupon
  fun_prop

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- The surgery map of a lift is injective off its link. -/
theorem GraphLift.eq_of_surgery_eq (Q : GraphLift P) {z z' : E3} (hz : ∀ i t, Q.link i t ≠ z)
    (hz' : ∀ i t, Q.link i t ≠ z')
    (h : Q.surgery (Knot.stereoInv z) = Q.surgery (Knot.stereoInv z')) : z = z' := by
  obtain ⟨-, -, _, _, _, he, -⟩ := Q.isSurgeryMap
  have hm : ∀ {z : E3}, (∀ i t, Q.link i t ≠ z) →
      Knot.stereoInv z ∈ Q.link.toSphere.complement := fun hz =>
    (Knot.Link.mem_complement _ _).2 fun i t e => hz i t (Knot.stereoInv_injective e)
  exact Knot.stereoInv_injective
    (congrArg Subtype.val (he.injective (a₁ := ⟨_, hm hz⟩) (a₂ := ⟨_, hm hz'⟩) h))

/-- If the coupons of a lift are straight, so are the ends of the middle lines of its arcs. -/
theorem GraphLift.eventually_straightEnds (Q : GraphLift P) {b : ℝ}
    (hQ : ∀ c, ∀ᶠ q in 𝓝ˢ box,
      Q.coupon c q = straightCoupon P.ports (P.portStart c) (P.graph.size c) b q) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ a : P.graph.Arc,
      Q.arc a (1 / 2, t, 0) = straightCoupon P.ports (P.portStart (P.graph.perm a).1)
        (P.graph.size (P.graph.perm a).1) b
        (portPlace (P.graph.size (P.graph.perm a).1) (P.graph.perm a).2 (1 / 2), 1 + 3 * t, 0) ∧
      Q.arc a (1 / 2, 1 + t, 0) = straightCoupon P.ports (P.portStart a.1) (P.graph.size a.1) b
        (portPlace (P.graph.size a.1) a.2 (1 / 2), 3 * t, 0) := by
  have along : ∀ {γ : ℝ → ℝ × ℝ × ℝ} {R : ℝ × ℝ × ℝ → Prop}, Continuous γ → γ 0 ∈ box →
      (∀ᶠ q in 𝓝ˢ box, R q) → ∀ᶠ t in 𝓝 0, R (γ t) := fun hγ h0 hR =>
    (hγ.tendsto 0).eventually (hR.filter_mono (nhds_le_nhdsSet h0))
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine eventually_all.2 fun a => Filter.Eventually.and ?_ ?_
  · obtain ⟨δ, hδ, H⟩ := P.graph.arc_end a
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ,
      along (γ := fun t => (1 / 2, t, 0)) (by fun_prop) ⟨hhalf, by norm_num, by norm_num⟩
        (Q.arc_eq a),
      along (γ := fun t => (portPlace (P.graph.size (P.graph.perm a).1) (P.graph.perm a).2 (1 / 2),
          1 + 3 * t, 0)) (by fun_prop)
        ⟨P.graph.portPlace_mem (P.graph.perm a), by norm_num, by norm_num⟩
        ((Q.coupon_eq _).and (hQ (P.graph.perm a).1))] with t ht harc hcoup
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [← hcoup.2]
    exact Q.eq_of_surgery_eq harc.1 hcoup.1.1
      (harc.2.symm.trans ((H _ hhalf 0 (by norm_num) t ht).trans hcoup.1.2))
  · obtain ⟨δ, hδ, H⟩ := P.graph.arc_start a
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ,
      along (γ := fun t => (1 / 2, 1 + t, 0)) (by fun_prop) ⟨hhalf, by norm_num, by norm_num⟩
        (Q.arc_eq a),
      along (γ := fun t => (portPlace (P.graph.size a.1) a.2 (1 / 2), 3 * t, 0)) (by fun_prop)
        ⟨P.graph.portPlace_mem a, by norm_num, by norm_num⟩
        ((Q.coupon_eq _).and (hQ a.1))] with t ht harc hcoup
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [← hcoup.2]
    exact Q.eq_of_surgery_eq harc.1 hcoup.1.1
      (harc.2.symm.trans ((H _ hhalf 0 (by norm_num) t ht).trans hcoup.1.2))

/-- **Straight lifts.**  Every lift of the thickened graph moves to one with the coupons straight
side by side and a slab about them free of the link and of the arcs away from their ends. -/
theorem GraphLift.exists_isStraight {P : Filling S φ} (Q : GraphLift P) :
    ∃ (Q' : GraphLift P) (d b η : ℝ), Q'.IsStraight d b η := by
  obtain ⟨Q₁, hc⟩ := Q.exists_straightCoupons (b := 1 / 4) (by norm_num)
  obtain ⟨η₀, hη₀, hends⟩ := Metric.eventually_nhds_iff.1 (Q₁.eventually_straightEnds hc)
  simp only [Real.dist_eq, sub_zero] at hends
  set η := min η₀ (1 / 4)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  set g : ℝ := (P.ports : ℝ)
  set lo : Fin P.graph.coupons → ℝ :=
    fun c => g + 9 / 8 - P.portStart c - P.graph.size c with hlo
  set hi : Fin P.graph.coupons → ℝ := fun c => g + 7 / 8 - P.portStart c with hhi
  -- what has to leave the slab
  have hline : ∀ a : P.graph.Arc,
      ContDiffOn ℝ ∞ (fun t : ℝ => Q₁.arc a (1 / 2, t, 0)) (Icc η (1 - η)) := fun a => by
    obtain ⟨U, -, hbox, hs, -, -⟩ := Q₁.isSpaceBox_arc a
    exact hs.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => ((1 / 2 : ℝ), t, (0 : ℝ))).contDiffOn
      fun t ht => hbox ⟨by norm_num, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num⟩
  set K : Set E3 := (⋃ i, Q₁.link i '' Icc 0 (2 * Real.pi)) ∪
    ⋃ a : P.graph.Arc, (fun t : ℝ => Q₁.arc a (1 / 2, t, 0)) '' Icc η (1 - η)
  have hK : IsCompact K :=
    (isCompact_iUnion fun i => isCompact_Icc.image (Q₁.link.contDiff i).continuous).union
      (isCompact_iUnion fun a => isCompact_Icc.image_of_continuousOn (hline a).continuousOn)
  have hKbox : ∀ c, ∀ z ∈ K, z 0 ∈ Icc (lo c) (hi c) → |z 1| ≤ 1 / 4 → 1 / 8 < |z 2| := by
    intro c z hz h₀ h₁
    by_contra h₂
    obtain ⟨q, hq, rfl⟩ := exists_mem_box_straightCoupon (P.graph.size_pos c) (by norm_num) h₀ h₁
      (not_lt.1 h₂)
    have hcq := (hc c).self_of_nhdsSet q hq
    have hcoup := (Q₁.coupon_eq c).self_of_nhdsSet q hq
    rcases hz with hz | hz <;> simp only [mem_iUnion, mem_image] at hz
    · obtain ⟨i, t, -, e⟩ := hz
      exact hcoup.1 i t (e.trans hcq.symm)
    · obtain ⟨a, t, ht, e⟩ := hz
      have hp : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box :=
        ⟨by norm_num, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num⟩
      have e' : P.graph.arc a (1 / 2, t, 0) = P.graph.coupon c q :=
        ((Q₁.arc_eq a).self_of_nhdsSet _ hp).2.trans
          ((congrArg (fun z => Q₁.surgery (Knot.stereoInv z)) (e.trans hcq.symm)).trans
            hcoup.2.symm)
      rcases P.graph.arc_coupon a c _ hp q hq e' with ⟨h, -⟩ | ⟨h, -⟩
      · linarith [ht.2, show t = 1 from h]
      · linarith [ht.1, show t = 0 from h]
  -- a line off the curves
  have hproj : ContDiff ℝ 1 fun z : E3 => (z 1, z 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  obtain ⟨y, ⟨hy₁, hy₂⟩, hy⟩ := exists_notMem_image_curves
    (f := Sum.elim (fun i t => (Q₁.link i t 1, Q₁.link i t 2))
      (fun (a : P.graph.Arc) t => (Q₁.arc a (1 / 2, t, 0) 1, Q₁.arc a (1 / 2, t, 0) 2)))
    (a := Sum.elim (fun _ => 0) fun _ => η) (b := Sum.elim (fun _ => 2 * Real.pi) fun _ => 1 - η)
    (fun j => match j with
      | .inl i => (hproj.comp ((Q₁.link.contDiff i).of_le (by simp))).contDiffOn
      | .inr a => hproj.comp_contDiffOn ((hline a).of_le (by simp)))
    ((isOpen_Ioo (a := -(1 / 4 : ℝ)) (b := 1 / 4)).prod
      (isOpen_Ioo (a := -(1 / 8 : ℝ)) (b := 1 / 8)))
    ⟨(0, 0), by norm_num⟩
  have hyK : ∀ z ∈ K, (z 1, z 2) ≠ y := by
    rintro z (hz | hz) e <;> simp only [mem_iUnion, mem_image] at hz
    · obtain ⟨i, t, ht, rfl⟩ := hz
      exact hy (.inl i) ⟨t, ht, e⟩
    · obtain ⟨a, t, ht, rfl⟩ := hz
      exact hy (.inr a) ⟨t, ht, e⟩
  obtain ⟨δ, hδ, ψ, Kψ, hKψ, hψK, hψo, ⟨N, hN, hNbox, hψN⟩, hclear⟩ :=
    exists_slab_clearing lo hi (b := 1 / 4) (h := 1 / 8) (by norm_num) (by norm_num) hK hKbox
      (abs_le.2 ⟨hy₁.1.le, hy₁.2.le⟩) (abs_le.2 ⟨hy₂.1.le, hy₂.2.le⟩) hyK 0 (g + 2) 2
  -- the ends that stay in the part at rest
  have hmemN : ∀ c, ∀ q ∈ box,
      straightCoupon P.ports (P.portStart c) (P.graph.size c) (1 / 4) q ∈ N := fun c q hq => by
    obtain ⟨h₀, h₁, h₂⟩ := straightCoupon_mem (g := P.ports) (p := P.portStart c)
      (P.graph.size_pos c) (by norm_num : (0 : ℝ) < 1 / 4) hq
    exact hNbox c _ h₀ h₁ h₂
  have hrest : ∀ᶠ t : ℝ in 𝓝 0, ∀ a : P.graph.Arc,
      straightCoupon P.ports (P.portStart (P.graph.perm a).1) (P.graph.size (P.graph.perm a).1)
        (1 / 4) (portPlace (P.graph.size (P.graph.perm a).1) (P.graph.perm a).2 (1 / 2),
          1 + 3 * t, 0) ∈ N ∧
      straightCoupon P.ports (P.portStart a.1) (P.graph.size a.1) (1 / 4)
        (portPlace (P.graph.size a.1) a.2 (1 / 2), 3 * t, 0) ∈ N := by
    refine eventually_all.2 fun a => Filter.Eventually.and ?_ ?_
    · exact ((continuous_straightCoupon _ _ _ _).comp (by fun_prop :
        Continuous fun t : ℝ => (portPlace (P.graph.size (P.graph.perm a).1) (P.graph.perm a).2
          (1 / 2), 1 + 3 * t, (0 : ℝ)))).continuousAt.eventually_mem
        (hN.mem_nhds (hmemN _ _
          ⟨P.graph.portPlace_mem (P.graph.perm a), by norm_num, by norm_num⟩))
    · exact ((continuous_straightCoupon _ _ _ _).comp (by fun_prop :
        Continuous fun t : ℝ => (portPlace (P.graph.size a.1) a.2 (1 / 2), 3 * t,
          (0 : ℝ)))).continuousAt.eventually_mem
        (hN.mem_nhds (hmemN _ _ ⟨P.graph.portPlace_mem a, by norm_num, by norm_num⟩))
  obtain ⟨η₁, hη₁, hrest⟩ := Metric.eventually_nhds_iff.1 hrest
  simp only [Real.dist_eq, sub_zero] at hrest
  set η' := min η (min η₁ (4 / 3 * δ))
  have hη' : 0 < η' := lt_min hη (lt_min hη₁ (by linarith))
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'1 : η' ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hη'δ : η' ≤ 4 / 3 * δ := (min_le_right _ _).trans (min_le_right _ _)
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  set d : ℝ := 1 / 4 + 3 / 4 * η' with hd
  -- what lies in the slab comes from outside the curves
  have hslab : ∀ z : E3, ψ z ∈ pageSlab P.ports d →
      z ∉ K ∧ ∀ c, z 0 ∈ Icc (lo c) (hi c) → |z 1| ≤ d := fun z hz => by
    obtain ⟨h₀, h₁, h₂⟩ := hz
    obtain ⟨hzK, e₀, e₁⟩ := hclear (ψ z) ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
      (h₁.trans (by linarith)) (h₂.trans (by linarith))
    rw [ψ.symm_apply_apply] at hzK e₀ e₁
    exact ⟨hzK, fun c hc => by rw [e₁ c (e₀ ▸ hc)]; exact h₁⟩
  refine ⟨Q₁.moved ψ hKψ hψK hψo, d, 1 / 4, η', by norm_num, by linarith, hη', fun c => ?_,
    fun a t ht => ?_, fun i t h => ?_, fun a t ht h => ?_⟩
  · filter_upwards [hc c, ((hN.preimage (continuous_straightCoupon P.ports (P.portStart c)
      (P.graph.size c) (1 / 4))).mem_nhdsSet.2 fun q hq => hmemN c q hq)] with q hq hqN
    show ψ (Q₁.coupon c q) = _
    rw [hq]
    exact hψN hqN
  · show ψ (Q₁.arc a (1 / 2, t, 0)) = _ ∧ ψ (Q₁.arc a (1 / 2, 1 + t, 0)) = _
    obtain ⟨e₁, e₂⟩ := hends (show |t| < η₀ by linarith) a
    obtain ⟨n₁, n₂⟩ := hrest (show |t| < η₁ by linarith) a
    rw [e₁, e₂]
    exact ⟨hψN n₁, hψN n₂⟩
  · obtain ⟨t', ht', e⟩ := (Q₁.link.periodic' i).exists_mem_Ico₀ Real.two_pi_pos t
    change ψ (Q₁.link i t) ∈ pageSlab P.ports d at h
    exact (hslab _ h).1 (Or.inl (mem_iUnion.2 ⟨i, t', Ico_subset_Icc_self ht', e.symm⟩))
  · by_contra hne
    simp only [not_or, not_lt] at hne
    obtain ⟨hzK, hzd⟩ := hslab (Q₁.arc a (1 / 2, t, 0)) h
    -- the straight ends are too far from the boxes to lie in the slab
    have hfoot : ∀ (b : P.graph.Arc) (v : ℝ),
        straightCoupon P.ports (P.portStart b.1) (P.graph.size b.1) (1 / 4)
          (portPlace (P.graph.size b.1) b.2 (1 / 2), v, 0) 0 ∈ Icc (lo b.1) (hi b.1) := by
      intro b v
      have := (straightCoupon_mem (g := P.ports) (p := P.portStart b.1) (P.graph.size_pos b.1)
        (by norm_num : (0 : ℝ) < 1 / 4) (q := (portPlace (P.graph.size b.1) b.2 (1 / 2), 0, 0))
        ⟨P.graph.portPlace_mem b, by norm_num, by norm_num⟩).1
      simpa [straightCoupon, hlo, hhi] using this
    by_cases h₁ : t < η
    · have hta : |t| < η₀ := by rw [abs_of_nonneg ht.1]; linarith
      rw [(hends hta a).1] at hzd
      have := abs_le.1 (hzd (P.graph.perm a).1 (hfoot (P.graph.perm a) _))
      simp [straightCoupon] at this
      linarith
    by_cases h₂ : 1 - η < t
    · have hta : |t - 1| < η₀ := by rw [abs_of_nonpos (by linarith [ht.2])]; linarith
      have e := (hends hta a).2
      rw [add_sub_cancel] at e
      rw [e] at hzd
      have := abs_le.1 (hzd a.1 (hfoot a _))
      simp [straightCoupon] at this
      linarith
    exact hzK (Or.inr (mem_iUnion.2 ⟨a, t, ⟨not_lt.1 h₁, not_lt.1 h₂⟩, rfl⟩))

end FieldTheoryResults.SurgeryHQFT

end
