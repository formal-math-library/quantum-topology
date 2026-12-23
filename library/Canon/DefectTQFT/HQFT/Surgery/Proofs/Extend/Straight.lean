/-
Straight lifts with the same number of link components.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Lift

/-!
# Straight lifts, keeping the link

Every lift of a thickened graph moves to a straight one with as many link components.  The moves
are those of `FieldTheoryResults.SurgeryHQFT.GraphLift.exists_isStraight`, whose statement forgets the link.

## Main results

* `ShortProofs.SurgeryHQFT.exists_straightCoupons_components`: straight coupons.
* `ShortProofs.SurgeryHQFT.exists_isStraight_components`: straight lifts.
-/

open Set Filter Topology Function Metric CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- Straight coupons, the number of components kept. -/
theorem exists_straightCoupons_components (Q : GraphLift P) {b : ℝ} (hb : 0 < b) :
    ∃ Q' : GraphLift P, Q'.components = Q.components ∧ ∀ c, ∀ᶠ q in 𝓝ˢ box,
      Q'.coupon c q = straightCoupon P.ports (P.portStart c) (P.graph.size c) b q := by
  set S₀ : Fin P.graph.coupons → ℝ × ℝ × ℝ → E3 :=
    fun c => straightCoupon P.ports (P.portStart c) (P.graph.size c) b
  set K : Set E3 := {z | ∀ i, z i ∈ Icc (![0, 0, -1] i) (![1, 1, 1] i)}
  have hKbox : ∀ z, z ∈ K ↔ Knot.coords3 z ∈ box := fun z => by
    simp [K, box, Fin.forall_fin_succ, Knot.coords3_apply]
    tauto
  choose W hW hWK hWi hWe using fun c => (Q.isSpaceBox_coupon c).exists_chart
  have himg : ∀ c, ∀ y ∈ (Q.coupon c ∘ Knot.coords3) '' K, ∃ q ∈ box, Q.coupon c q = y ∧
      P.graph.coupon c q = Q.surgery (Knot.stereoInv y) := by
    rintro c _ ⟨z, hz, rfl⟩
    exact ⟨_, (hKbox z).1 hz, rfl, ((Q.coupon_eq c).self_of_nhdsSet _ ((hKbox z).1 hz)).2⟩
  obtain ⟨J, hJ, hJi, hJo, hJc⟩ := FurtherProofs.SurgeryHQFT.exists_boxesBall
    (o := Manifold.Orientation.euclidean 3)
    (lo := fun _ : Fin P.graph.coupons => ![0, 0, -1]) (hi := fun _ => ![1, 1, 1])
    (fun _ i => by fin_cases i <;> simp) hW (fun c z hz => hWK c ((hKbox z).1 hz))
    (e := fun c => Q.coupon c ∘ Knot.coords3) hWi hWe
    (fun c c' hne => disjoint_left.2 fun y hy hy' => by
      obtain ⟨q, hq, -, e⟩ := himg c y hy
      obtain ⟨q', hq', -, e'⟩ := himg c' y hy'
      exact (P.graph.coupon_disjoint c c' hne).ne_of_mem (mem_image_of_mem _ hq)
        (mem_image_of_mem _ hq') (e.trans e'.symm))
    (b := fun c => S₀ c ∘ Knot.coords3)
    (fun c => (det_straightCoupon_pos (P.graph.size_pos c) hb 0).2.1.injOn)
    (fun c z _ => by
      have h := det_straightCoupon_pos (g := P.ports) (p := P.portStart c)
        (P.graph.size_pos c) hb z
      have ho : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
          (S₀ c ∘ Knot.coords3) z :=
        Manifold.Orientation.preservesAt_ofModel_of_det_pos _ h.2.2
      exact ⟨isLocalDiffeomorphAt_of_preservesAt
        (Eventually.of_forall fun _ => h.1.contDiffAt) ho, ho⟩)
    (fun c c' hne => disjoint_left.2 fun y hy hy' => by
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', e⟩ := hy'
      have h := (straightCoupon_mem (g := P.ports) (p := P.portStart c) (P.graph.size_pos c) hb
        ((hKbox z).1 hz)).1
      have h' := (straightCoupon_mem (g := P.ports) (p := P.portStart c') (P.graph.size_pos c') hb
        ((hKbox z').1 hz')).1
      have e₀ : S₀ c' (Knot.coords3 z') 0 = S₀ c (Knot.coords3 z) 0 :=
        congrArg (fun y : E3 => y 0) e
      simp only [S₀] at e₀
      rw [e₀] at h'
      rcases P.portStart_separated hne with s | s <;>
      · have : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 s
        push_cast at this
        linarith [h.1, h.2, h'.1, h'.2])
    (k := id) (Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph injective_id
    fun z => (Manifold.Orientation.euclidean 3).preservesAt_id z
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun c : Fin P.graph.coupons =>
    (FurtherProofs.SurgeryHQFT.isCompact_box ![0, 0, -1] ![1, 1, 1]).image
      (det_straightCoupon_pos (g := P.ports) (p := P.portStart c) (P.graph.size_pos c) hb
        0).1.continuous).isBounded.subset_ball 0
  obtain ⟨D, KD, hKD, hDK, hDo, hDJ⟩ := exists_compactlySupported_eqOn
    (contMDiff_iff_contDiff.1 hJ.contMDiff) hJi
    (fun z => Manifold.Orientation.det_pos_of_preservesAt_euclidean (hJo z)) R
  refine ⟨Q.moved D.symm hKD (fun z hz => ?_) ?_, rfl, fun c => ?_⟩
  · nth_rewrite 1 [← hDK z hz]
    exact D.symm_apply_apply z
  · exact hDo.of_inverse D.apply_symm_apply (D.contMDiff.mdifferentiable (by simp))
      (D.symm.contMDiff.mdifferentiable (by simp))
  have hmaps : MapsTo Skein.ofCoords3 box K := fun q hq => (hKbox _).2 (by simpa using hq)
  have hball : ∀ᶠ z in 𝓝ˢ K, S₀ c (Knot.coords3 z) ∈ ball (0 : E3) R :=
    (isOpen_ball.preimage
      (det_straightCoupon_pos (g := P.ports) (p := P.portStart c) (P.graph.size_pos c) hb
        0).1.continuous).mem_nhdsSet.2 fun z hz =>
      hR (mem_iUnion.2 ⟨c, mem_image_of_mem _ hz⟩)
  filter_upwards [(Skein.ofCoords3.continuous.tendsto_nhdsSet hmaps).eventually
    ((hJc c).and hball)] with q hq
  simp only [Function.comp_apply, Skein.coords3_ofCoords3] at hq
  show D.symm (Q.coupon c q) = S₀ c q
  rw [← hq.1, ← hDJ (ball_subset_closedBall hq.2)]
  exact D.symm_apply_apply _

/-- **Straight lifts**, the number of components kept, with coupons of height one half. -/
theorem exists_isStraight_components (Q : GraphLift P) :
    ∃ (Q' : GraphLift P) (d η : ℝ), Q'.components = Q.components ∧ Q'.IsStraight d (1 / 4) η := by
  obtain ⟨Q₁, hcomp, hc⟩ := exists_straightCoupons_components Q (b := 1 / 4) (by norm_num)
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
  refine ⟨Q₁.moved ψ hKψ hψK hψo, d, η', hcomp, by norm_num, by linarith, hη', fun c => ?_,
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

end ShortProofs.SurgeryHQFT

end
