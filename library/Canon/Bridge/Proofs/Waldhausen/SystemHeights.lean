import Canon.Bridge.Proofs.Waldhausen.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary

/-!
# The surgered surface does not depend on the thickness of the slabs

Thinning the slabs of a disc system stretches the surgered surface along the heights: the system
with any smaller heights has a homeomorphic surgered surface and so the same weight.

* `WaldhausenSphere.DiscSystem.withHeights`
* `WaldhausenSphere.DiscSystem.weight_withHeights`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- The stretch of `[-R, R]` that is linear inside `a` and carries `a` to `b`. -/
def stretch (a b R t : ℝ) : ℝ :=
  if |t| ≤ a then t * (b / a)
  else if 0 < t then b + (t - a) * ((R - b) / (R - a)) else -b + (t + a) * ((R - b) / (R - a))

/-- The stretch is odd. -/
theorem stretch_neg {a b R : ℝ} (ha : 0 < a) (t : ℝ) :
    stretch a b R (-t) = -stretch a b R t := by
  unfold stretch
  rw [abs_neg]
  by_cases h : |t| ≤ a
  · rw [if_pos h, if_pos h]
    ring
  · rw [if_neg h, if_neg h]
    have hne : t ≠ 0 := fun h0 => h (by rw [h0, abs_zero]; exact ha.le)
    rcases hne.lt_or_gt with ht | ht
    · rw [if_pos (by linarith : 0 < -t), if_neg ht.not_gt]
      ring
    · rw [if_neg (by linarith : ¬0 < -t), if_pos ht]
      ring

/-- Within the old half-thickness the stretch is linear. -/
theorem stretch_of_abs_le {a b R t : ℝ} (ht : |t| ≤ a) : stretch a b R t = t * (b / a) := if_pos ht

/-- Beyond the old half-thickness the stretch is affine up to the outer radius. -/
theorem stretch_of_le {a b R t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    stretch a b R t = b + (t - a) * ((R - b) / (R - a)) := by
  rcases ht.eq_or_lt with rfl | h
  · rw [stretch_of_abs_le (abs_of_pos ha).le, sub_self, zero_mul, add_zero,
      mul_div_cancel₀ _ ha.ne']
  · rw [stretch, if_neg (by rw [abs_of_pos (ha.trans h)]; linarith), if_pos (ha.trans h)]

/-- The stretch fixes the outer radius. -/
theorem stretch_apply_R {a b R : ℝ} (ha : 0 < a) (haR : a < R) : stretch a b R R = R := by
  rw [stretch_of_le ha haR.le, mul_div_cancel₀ _ (sub_ne_zero.2 haR.ne')]
  ring

/-- The stretch keeps the interval up to the outer radius and carries the outside of the old slab
outside the new one. -/
theorem stretch_mem {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b < R) {t : ℝ}
    (ht : |t| ≤ R) : |stretch a b R t| ≤ R ∧ (a ≤ |t| → b ≤ |stretch a b R t|) := by
  suffices ∀ s, 0 ≤ s → s ≤ R → |stretch a b R s| ≤ R ∧ (a ≤ s → b ≤ |stretch a b R s|) by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht ⊢
      exact this t h ht
    · rw [abs_of_nonpos h] at ht ⊢
      have := this (-t) (neg_nonneg.2 h) ht
      rwa [stretch_neg ha, abs_neg] at this
  intro s hs hsR
  rcases le_total s a with h | h
  · rw [stretch_of_abs_le (by rwa [abs_of_nonneg hs]), abs_of_nonneg (by positivity)]
    refine ⟨(mul_le_mul_of_nonneg_right h (by positivity)).trans ?_, fun h' => ?_⟩
    · rw [mul_div_cancel₀ _ ha.ne']
      exact hbR.le
    · rw [le_antisymm h h', mul_div_cancel₀ _ ha.ne']
  · have h1 : 0 ≤ (s - a) * ((R - b) / (R - a)) :=
      mul_nonneg (sub_nonneg.2 h) (div_nonneg (by linarith) (by linarith))
    have h2 : (s - a) * ((R - b) / (R - a)) ≤ R - b := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith), mul_comm (R - b)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [stretch_of_le ha h, abs_of_nonneg (by linarith)]
    exact ⟨by linarith, fun _ => by linarith⟩

/-- Stretching back undoes a stretch. -/
theorem stretch_stretch {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b < R) (t : ℝ) :
    stretch b a R (stretch a b R t) = t := by
  suffices ∀ s, 0 ≤ s → stretch b a R (stretch a b R s) = s by
    rcases le_total 0 t with h | h
    · exact this t h
    · have := this (-t) (neg_nonneg.2 h)
      rw [stretch_neg ha, stretch_neg hb] at this
      exact neg_injective this
  intro s hs
  rcases le_total s a with h | h
  · rw [stretch_of_abs_le (a := a) (by rwa [abs_of_nonneg hs]), stretch_of_abs_le]
    · field_simp
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (mul_div_cancel₀ _ ha.ne').le
  · have h1 : 0 ≤ (s - a) * ((R - b) / (R - a)) :=
      mul_nonneg (sub_nonneg.2 h) (div_nonneg (by linarith) (by linarith))
    rw [stretch_of_le ha h, stretch_of_le hb (by linarith)]
    have h3 : (R - b) ≠ 0 := sub_ne_zero.2 hbR.ne'
    have h4 : (R - a) ≠ 0 := sub_ne_zero.2 haR.ne'
    field_simp
    ring

/-- The stretch is continuous. -/
theorem continuous_stretch {a b R : ℝ} (ha : 0 < a) : Continuous (stretch a b R) := by
  refine continuous_if_le continuous_abs continuous_const (by fun_prop) ?_ fun t ht => ?_
  · refine ContinuousOn.if' (fun t ht => ?_) (fun t ht => ?_) (by fun_prop) (by fun_prop)
    all_goals
      have hfr : t = 0 := by simpa [frontier_Ioi] using (show t ∈ frontier (Ioi (0 : ℝ)) from ht.2)
      exact absurd (show a ≤ |t| from ht.1) (by rw [hfr, abs_zero]; exact ha.not_ge)
  · rcases (abs_eq ha.le).1 ht with h | h
    · rw [h, if_pos ha, sub_self, zero_mul, add_zero, mul_div_cancel₀ _ ha.ne']
    · rw [h, if_neg (by linarith), neg_add_cancel, zero_mul, add_zero, neg_mul,
        mul_div_cancel₀ _ ha.ne']

/-- Zeros of the model stay zeros under the stretch. -/
theorem handleModel_stretch {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b < R)
    {p : ℂ × ℝ} (hp : |p.2| ≤ R) :
    handleModel b (p.1, stretch a b R p.2) = handleModel a p := by
  rcases le_total |p.2| a with h | h
  · rw [stretch_of_abs_le h, handleModel, handleModel]
    congr 3
    field_simp
  · rw [handleModel_of_le hb ((stretch_mem ha hb haR hbR hp).2 h), handleModel_of_le ha h]

/-- A thinner slab lies in a thicker one. -/
theorem slab_subset_slab {a b : ℝ} (hab : a ≤ b) : slab a ⊆ slab b :=
  Set.prod_mono (closedBall_subset_closedBall (by linarith))
    (Icc_subset_Icc (by linarith) hab)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace DiscSystem

variable {h : N → ℝ} (D : DiscSystem h)

/-- The system with thinner slabs. -/
def withHeights (τ : Fin D.card → ℝ) (hτ : ∀ i, 0 < τ i) (hle : ∀ i, τ i ≤ D.height i) :
    DiscSystem h where
  card := D.card
  chart := D.chart
  height := τ
  height_pos := hτ
  isMeridianChart := D.isMeridianChart
  slab_subset i := (slab_subset_slab (hle i)).trans (D.slab_subset i)
  pairwise_disjoint i j hij := (D.pairwise_disjoint hij).mono
    (image_mono (slab_subset_slab (hle i))) (image_mono (slab_subset_slab (hle j)))

/-- A little above each slab there is room that meets no other slab. -/
theorem exists_room [T2Space N] : ∃ R : Fin D.card → ℝ, (∀ i, D.height i < R i) ∧
    (∀ i, closedBall (0 : ℂ) (1 + D.height i) ×ˢ Icc (-R i) (R i) ⊆ (D.chart i).source) ∧
    Pairwise (Disjoint on fun i =>
      D.chart i '' (closedBall (0 : ℂ) (1 + D.height i) ×ˢ Icc (-R i) (R i))) := by
  classical
  -- separate the slabs by open sets
  have hcpt : ∀ i, IsCompact (D.chart i '' slab (D.height i)) := fun i =>
    (isCompact_slab _).image_of_continuousOn ((D.chart i).continuousOn.mono (D.slab_subset i))
  have hsep : ∀ i, ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧ D.chart i '' slab (D.height i) ⊆ U ∧
      (⋃ j ∈ ({i}ᶜ : Finset (Fin D.card)), D.chart j '' slab (D.height j)) ⊆ V ∧ Disjoint U V :=
    fun i => SeparatedNhds.of_isCompact_isCompact (hcpt i)
      (Finset.isCompact_biUnion _ fun j _ => hcpt j) (disjoint_iUnion₂_right.2 fun j hj =>
        D.pairwise_disjoint (by simpa [eq_comm] using hj))
  choose U V hU hV hsU hsV hUV using hsep
  let O : Fin D.card → Set N := fun i => U i ∩ ⋂ j ∈ ({i}ᶜ : Finset (Fin D.card)), V j
  have hO : ∀ i, IsOpen (O i) := fun i => (hU i).inter (isOpen_biInter_finset fun j _ => hV j)
  have hsO : ∀ i, D.chart i '' slab (D.height i) ⊆ O i := fun i x hx => ⟨hsU i hx,
    mem_iInter₂.2 fun j hj => hsV j (mem_iUnion₂.2 ⟨i, by simpa [eq_comm] using hj, hx⟩)⟩
  have hOd : Pairwise (Disjoint on O) := fun i j hij => (hUV i).mono inter_subset_left
    fun x hx => mem_iInter₂.1 hx.2 i (by simpa using hij)
  have hroom : ∀ i, ∃ R, D.height i < R ∧
      closedBall (0 : ℂ) (1 + D.height i) ×ˢ Icc (-R) R ⊆
        (D.chart i).source ∩ D.chart i ⁻¹' O i := fun i => by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_slab (D.height i)).exists_thickening_subset_open
      ((D.chart i).isOpen_inter_preimage (hO i))
      (fun p hp => ⟨D.slab_subset i hp, hsO i (mem_image_of_mem _ hp)⟩)
    refine ⟨D.height i + δ / 2, by linarith, fun p hp => hsub (mem_thickening_iff.2 ?_)⟩
    have h0 := D.height_pos i
    refine ⟨(p.1, max (-D.height i) (min (D.height i) p.2)),
      ⟨hp.1, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have hlo := hp.2.1
    have hhi := hp.2.2
    rcases le_total (D.height i) p.2 with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1]
      rcases le_total (-D.height i) p.2 with h2 | h2
      · rw [max_eq_right h2, sub_self, abs_zero]
        exact hδ
      · rw [max_eq_left h2, abs_of_nonpos (by linarith)]
        linarith
  choose R hR hRsub using hroom
  refine ⟨R, hR, fun i p hp => (hRsub i hp).1, fun i j hij => (hOd hij).mono ?_ ?_⟩ <;>
    exact image_subset_iff.2 fun p hp => (hRsub _ hp).2

variable [T2Space N]

/-- Thinner slabs leave the weight as it is. -/
theorem weight_withHeights (τ : Fin D.card → ℝ) (hτ : ∀ i, 0 < τ i) (hle : ∀ i, τ i ≤ D.height i) :
    (D.withHeights τ hτ hle).weight = D.weight := by
  classical
  obtain ⟨R, hR, hRsub, hRd⟩ := D.exists_room
  let box : Fin D.card → Set (ℂ × ℝ) := fun i =>
    closedBall (0 : ℂ) (1 + D.height i) ×ˢ Icc (-R i) (R i)
  have hboxc : ∀ i, IsClosed (D.chart i '' box i) := fun i =>
    (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      ((D.chart i).continuousOn.mono (hRsub i))).isClosed
  have key : ∀ a b : Fin D.card → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      ∀ (hale : ∀ i, a i ≤ D.height i) (hble : ∀ i, b i ≤ D.height i) (ha' : ∀ i, 0 < a i)
        (hb' : ∀ i, 0 < b i), ∃ Ψ : (D.withHeights a ha' hale).zeros →
          (D.withHeights b hb' hble).zeros, Continuous Ψ ∧
          ∀ x : (D.withHeights a ha' hale).zeros,
            (∀ i, ∀ p ∈ box i, D.chart i p = (x : N) →
              ((Ψ x : N) = D.chart i (p.1, stretch (a i) (b i) (R i) p.2))) ∧
            ((∀ i, (x : N) ∉ D.chart i '' box i) → (Ψ x : N) = x) := by
    intro a b ha hb hale hble ha' hb'
    have haR : ∀ i, a i < R i := fun i => (hale i).trans_lt (hR i)
    have hbR : ∀ i, b i < R i := fun i => (hble i).trans_lt (hR i)
    let ψ : N → N := fun x => if hx : ∃ i, x ∈ D.chart i '' box i then
      D.chart hx.choose (((D.chart hx.choose).symm x).1,
        stretch (a hx.choose) (b hx.choose) (R hx.choose) ((D.chart hx.choose).symm x).2) else x
    have hψin : ∀ i, ∀ p ∈ box i,
        ψ (D.chart i p) = D.chart i (p.1, stretch (a i) (b i) (R i) p.2) := fun i p hp => by
      have hx : ∃ j, D.chart i p ∈ D.chart j '' box j := ⟨i, mem_image_of_mem _ hp⟩
      have hj : hx.choose = i := by_contra fun hne =>
        disjoint_left.1 (hRd hne) hx.choose_spec (mem_image_of_mem _ hp)
      simp only [ψ, dif_pos hx, hj, (D.chart i).left_inv (hRsub i hp)]
    have hψout : ∀ x, (∀ i, x ∉ D.chart i '' box i) → ψ x = x := fun x hx =>
      dif_neg fun ⟨i, hi⟩ => hx i hi
    have hstr : ∀ i, ∀ p ∈ box i, (p.1, stretch (a i) (b i) (R i) p.2) ∈ box i := fun i p hp =>
      ⟨hp.1, abs_le.1 (stretch_mem (ha i) (hb i) (haR i) (hbR i) (abs_le.2 hp.2)).1⟩
    set Da := D.withHeights a ha' hale
    set Db := D.withHeights b hb' hble
    -- within a box the surface is the zero set of the model
    have hbox : ∀ (c : Fin D.card → ℝ) (hc : ∀ i, 0 < c i) (hcle : ∀ i, c i ≤ D.height i) (i),
        ∀ p ∈ box i, D.chart i p ∈ (D.withHeights c hc hcle).zeros ↔ handleModel (c i) p = 0 := by
      intro c hc hcle i p hp
      rw [zeros, mem_union_iUnion_iff]
      have hq : ∀ j, slab (c j) ⊆ box j := fun j q hq =>
        ⟨closedBall_subset_closedBall (by linarith [hcle j]) hq.1,
          Icc_subset_Icc (by linarith [hcle j, hR j]) (by linarith [hcle j, hR j]) hq.2⟩
      have hother : ∀ j, ∀ q ∈ slab (c j), D.chart j q = D.chart i p → j = i ∧ q = p :=
        fun j q hqs he => by
          obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (hRd hne)
            (mem_image_of_mem _ (hq j hqs)) (he ▸ mem_image_of_mem _ hp)
          exact ⟨rfl, (D.chart j).injOn (hRsub j (hq j hqs)) (hRsub j hp) he⟩
      have hout : p ∉ slab (c i) → (handleModel (c i) p = 0 ↔ h (D.chart i p) = 0) := fun hn =>
        (handleModel_iff_of_notMem (hc i) hn).2.trans
          ((D.isMeridianChart i).eq_zero_iff p (hRsub i hp)).symm
      by_cases hps : p ∈ slab (c i)
      · refine ⟨?_, fun h0 => Or.inr ⟨i, p, hps, h0, rfl⟩⟩
        rintro (⟨-, hn⟩ | ⟨j, q, hqs, h0, he⟩)
        · exact absurd (mem_iUnion.2 ⟨i, mem_image_of_mem _ hps⟩) hn
        · obtain ⟨rfl, rfl⟩ := hother j q hqs he
          exact h0
      · constructor
        · rintro (⟨h0, -⟩ | ⟨j, q, hqs, -, he⟩)
          · exact (hout hps).2 h0
          · obtain ⟨rfl, rfl⟩ := hother j q hqs he
            exact absurd hqs hps
        · refine fun h0 => Or.inl ⟨(hout hps).1 h0, fun hs => ?_⟩
          obtain ⟨j, q, hqs, he⟩ := mem_iUnion.1 hs
          obtain ⟨rfl, rfl⟩ := hother j q hqs he
          exact hps hqs
    have hmaps : ∀ x ∈ Da.zeros, ψ x ∈ Db.zeros := fun x hx => by
      by_cases hxb : ∃ i, x ∈ D.chart i '' box i
      · obtain ⟨i, p, hp, rfl⟩ := hxb
        rw [hψin i p hp]
        refine (hbox b hb' hble i _ (hstr i p hp)).2 ?_
        rw [handleModel_stretch (ha i) (hb i) (haR i) (hbR i) (abs_le.2 hp.2)]
        exact (hbox a ha' hale i p hp).1 hx
      · have hxb' : ∀ i, x ∉ D.chart i '' box i := fun i hi => hxb ⟨i, hi⟩
        rw [hψout x hxb']
        have hnot : ∀ (c : Fin D.card → ℝ) (hc : ∀ i, 0 < c i) (hcle : ∀ i, c i ≤ D.height i),
            x ∉ (D.withHeights c hc hcle).slabs := fun c hc hcle hs => by
          obtain ⟨j, q, (hq : q ∈ slab (c j)), hqx⟩ := mem_iUnion.1 hs
          exact hxb' j ⟨q, ⟨closedBall_subset_closedBall (by linarith [hcle j]) hq.1,
            Icc_subset_Icc (by linarith [hcle j, hR j]) (by linarith [hcle j, hR j]) hq.2⟩, hqx⟩
        rcases hx with ⟨h0, -⟩ | hx
        · exact Or.inl ⟨h0, hnot b hb' hble⟩
        · obtain ⟨j, q, hq, hqx⟩ := mem_iUnion.1 hx
          exact absurd (mem_iUnion.2 ⟨j, mem_image_of_mem _ hq.1⟩ : D.chart j q ∈ Da.slabs)
            (hqx ▸ hnot a ha' hale)
    refine ⟨fun x => ⟨ψ x, hmaps x x.2⟩, Continuous.subtype_mk ?_ _,
      fun x => ⟨fun i p hp he => (congrArg ψ he).symm.trans (hψin i p hp), hψout x⟩⟩
    -- continuity on a finite closed cover
    let P : Option (Fin D.card) → Set Da.zeros := fun o => o.elim
      {x | ∀ i, ∀ p ∈ box i, D.chart i p = (x : N) → |p.2| = R i}
      fun i => Subtype.val ⁻¹' (D.chart i '' box i)
    have hcov : ⋃ o, P o = univ := eq_univ_of_forall fun x => by
      by_cases hxb : ∃ i, (x : N) ∈ D.chart i '' box i
      · exact mem_iUnion.2 ⟨some hxb.choose, hxb.choose_spec⟩
      · exact mem_iUnion.2 ⟨none, fun i p hp he => absurd ⟨i, p, hp, he⟩ hxb⟩
    -- the open boxes hold all of the surface but their two ends
    have hopen : ∀ i, IsOpen (D.chart i '' ((D.chart i).source ∩
        (ball 0 (1 + D.height i) ×ˢ Ioo (-R i) (R i)))) := fun i =>
      (D.chart i).isOpen_image_of_subset_source ((D.chart i).open_source.inter
        (isOpen_ball.prod isOpen_Ioo)) inter_subset_left
    have hclosed : ∀ o, IsClosed (P o) := by
      rintro (_ | i)
      · have : P none = Subtype.val ⁻¹' (⋃ i, D.chart i '' ((D.chart i).source ∩
            (ball 0 (1 + D.height i) ×ˢ Ioo (-R i) (R i))))ᶜ := by
          ext x
          constructor
          · intro hx hu
            obtain ⟨i, p, ⟨hps, hp1, hp2⟩, he⟩ := mem_iUnion.1 hu
            exact (abs_lt.2 hp2).ne (hx i p
              ⟨ball_subset_closedBall hp1, Ioo_subset_Icc_self hp2⟩ he)
          · intro hu i p hp he
            by_contra hne
            refine hu (mem_iUnion.2 ⟨i, p, ⟨hRsub i hp, mem_ball_zero_iff.2 ?_,
              abs_lt.1 ((abs_le.2 hp.2).lt_of_ne hne)⟩, he⟩)
            have h0 := (hbox a ha' hale i p hp).1 (by rw [he]; exact x.2)
            have h1 := handleModel_le (a i) p
            nlinarith [norm_nonneg p.1, D.height_pos i]
        rw [this]
        exact ((isOpen_iUnion hopen).isClosed_compl).preimage continuous_subtype_val
      · exact (hboxc i).preimage continuous_subtype_val
    refine (locallyFinite_of_finite _).continuous hcov hclosed ?_
    rintro (_ | i)
    · refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
      show ψ x = x
      by_cases hxb : ∃ i, (x : N) ∈ D.chart i '' box i
      · obtain ⟨i, p, hp, he⟩ := hxb
        rw [← he, hψin i p hp]
        refine congrArg _ (Prod.ext rfl ?_)
        rcases (abs_eq ((abs_nonneg _).trans_eq (hx i p hp he))).1 (hx i p hp he) with h | h
        · show stretch (a i) (b i) (R i) p.2 = p.2
          rw [h, stretch_apply_R (ha i) (haR i)]
        · show stretch (a i) (b i) (R i) p.2 = p.2
          rw [h, stretch_neg (ha i), stretch_apply_R (ha i) (haR i)]
      · exact hψout x fun i hi => hxb ⟨i, hi⟩
    · have hv : ContinuousOn (fun x : Da.zeros => (D.chart i).symm x) (P (some i)) :=
        (D.chart i).continuousOn_symm.comp continuous_subtype_val.continuousOn
          fun x ⟨p, hp, he⟩ => he ▸ (D.chart i).map_source (hRsub i hp)
      refine ((D.chart i).continuousOn.comp (hv.fst.prodMk
        ((continuous_stretch (b := b i) (R := R i) (ha i)).comp_continuousOn hv.snd))
          fun x ⟨p, hp, he⟩ => ?_).congr fun x ⟨p, hp, he⟩ => ?_
      · show (((D.chart i).symm (x : N)).1, _) ∈ (D.chart i).source
        rw [comp_apply, ← he, (D.chart i).left_inv (hRsub i hp)]
        exact hRsub i (hstr i p hp)
      · show ψ (x : N) = D.chart i (((D.chart i).symm (x : N)).1, _)
        rw [comp_apply, ← he, hψin i p hp, (D.chart i).left_inv (hRsub i hp)]
  obtain ⟨Ψ, hΨc, hΨ⟩ := key τ D.height hτ D.height_pos hle (fun i => le_rfl) hτ D.height_pos
  obtain ⟨Φ, hΦc, hΦ⟩ := key D.height τ D.height_pos hτ (fun i => le_rfl) hle D.height_pos hτ
  have hinv : ∀ (a b : Fin D.card → ℝ) (x y z : N), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ i, a i ≤ D.height i) → (∀ i, b i ≤ D.height i) →
      ((∀ i, ∀ p ∈ box i, D.chart i p = x →
          y = D.chart i (p.1, stretch (a i) (b i) (R i) p.2)) ∧
        ((∀ i, x ∉ D.chart i '' box i) → y = x)) →
      ((∀ i, ∀ p ∈ box i, D.chart i p = y →
          z = D.chart i (p.1, stretch (b i) (a i) (R i) p.2)) ∧
        ((∀ i, y ∉ D.chart i '' box i) → z = y)) → z = x := by
    intro a b x y z ha hb hale hble hy hz
    have haR : ∀ i, a i < R i := fun i => (hale i).trans_lt (hR i)
    have hbR : ∀ i, b i < R i := fun i => (hble i).trans_lt (hR i)
    by_cases hxb : ∃ i, x ∈ D.chart i '' box i
    · obtain ⟨i, p, hp, rfl⟩ := hxb
      have hq : (p.1, stretch (a i) (b i) (R i) p.2) ∈ box i :=
        ⟨hp.1, abs_le.1 (stretch_mem (ha i) (hb i) (haR i) (hbR i) (abs_le.2 hp.2)).1⟩
      rw [hz.1 i _ hq (hy.1 i p hp rfl).symm, stretch_stretch (ha i) (hb i) (haR i) (hbR i)]
    · have hy' := hy.2 fun i hi => hxb ⟨i, hi⟩
      rw [hz.2 fun i hi => hxb ⟨i, hy' ▸ hi⟩, hy']
  have e : (D.withHeights τ hτ hle).zeros ≃ₜ
      (D.withHeights D.height D.height_pos fun i => le_rfl).zeros :=
    { toFun := Ψ
      invFun := Φ
      left_inv := fun x => Subtype.ext
        (hinv τ D.height _ _ _ hτ D.height_pos hle (fun i => le_rfl) (hΨ x) (hΦ (Ψ x)))
      right_inv := fun x => Subtype.ext
        (hinv D.height τ _ _ _ D.height_pos hτ (fun i => le_rfl) hle (hΦ x) (hΨ (Φ x)))
      continuous_toFun := hΨc
      continuous_invFun := hΦc }
  exact surfaceWeight_congr e

end DiscSystem

end WaldhausenSphere
