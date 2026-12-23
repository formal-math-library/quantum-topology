/-
A band apart from the others, with straight ends along the boundary component of its ends.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EndExchange
import Canon.Lemmas.Skein.EndNormal.Main

/-!
# Straight ends next to an arc apart from the rest

Let the projection of one band lie in an open set `V` and those of the other bands outside a
closed set `C₀`, and let the ends on the boundary component of a half-plane chart lie in the
chart at different points.  By an isotopy these ends become straight thin ribbons, with heights
far apart compared with their width, and the two projections stay where they were.

## Main definition and statement

* `Export.IsPrepared`: the normal form.
* `Export.exists_isPrepared`: every such tangle is isotopic to one in normal form.
-/

noncomputable section

open Set Function Filter Topology
open Skein (halfPlanePt)
open scoped Manifold ContDiff

namespace Export

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- The band `i` projects into `V` and the others outside `C₀`; the ends over the boundary
component of `ψ (0, 0)` are the ones indexed by `E`, straight ribbons of half-width `ρ` at
the points `ψ (0, Y q)` and the heights `H q`, which are far apart. -/
structure IsPrepared (ψ : EuclideanHalfSpace 2 → F) (V C₀ : Set F) (i : Fin m) (ρ : ℝ)
    (E : Finset (Fin m × Bool)) (Y H : Fin m × Bool → ℝ) (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin m → ℝ × ℝ → F × ℝ) : Prop where
  arc : ∀ p ∈ Skein.bandRect, (a i p).1 ∈ V
  rest : ∀ p ∈ Skein.bandSystemSet c a, p ∈ a i '' Skein.bandRect ∨ p.1 ∉ C₀
  mem : ∀ b, (i, b) ∈ E
  endPoint : ∀ q ∈ E, a q.1 (Skein.endParam q.2, 0) = (ψ (halfPlanePt 0 (Y q)), H q)
  injOn : InjOn Y E
  straight : ∀ q ∈ E, ∃ N, IsStraightAt ψ (Skein.bandSystemSet c a) ρ N (Y q) (H q)
  ends : ∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F →
    connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0)) →
    ∃ q ∈ E, p.1 = ψ (halfPlanePt 0 (Y q))
  gap : ∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → 50 * ρ ≤ |H q - H q'|

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A map of the rectangle carries its thin sub-rectangles into a neighbourhood of its core. -/
theorem eventually_forall_thin_mem {G : ℝ × ℝ → F} (hG : ContinuousOn G Skein.bandRect)
    {O : Set F} (hO : IsOpen O) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, G (t, 0) ∈ O) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ Skein.bandRect, G (p.1, δ * p.2) ∈ O := by
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hG O hO
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_singleton (x := (0 : ℝ))) hU (by
      rintro ⟨t, s⟩ ⟨ht, hs⟩
      obtain rfl : s = 0 := hs
      exact (hUeq.subset ⟨h0 t ht, ⟨ht, by simp⟩⟩).1)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  filter_upwards [Ioo_mem_nhdsGT (lt_min he one_pos)] with δ hδ p hp
  have habs : |δ * p.2| ≤ δ := by
    rw [abs_mul, abs_of_pos hδ.1]
    exact mul_le_of_le_one_right hδ.1.le (abs_le.2 hp.2)
  have hU' : (p.1, δ * p.2) ∈ U := hAB ⟨hA hp.1, hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact habs.trans_lt (hδ.2.trans_le (min_le_left _ _)))⟩
  exact (hUeq.superset ⟨hU', hp.1,
    abs_le.1 (habs.trans (hδ.2.le.trans (min_le_right _ _)))⟩).1

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F}
  {ψ : EuclideanHalfSpace 2 → F} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A band with a straight end makes the tangle straight at the end point. -/
theorem exists_isStraightAt (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    {j : Fin m} {e : Bool} {y t ρ : ℝ} (hρ : 0 < ρ) (hbd : ψ (halfPlanePt 0 y) ∈ (𝓡∂ 2).boundary F)
    (hs : Skein.KRel.IsStraightEnd ψ y t ρ (a j) e)
    (honly : ∀ q : Fin m × Bool, (a q.1 (Skein.endParam q.2, 0)).1 = ψ (halfPlanePt 0 y) →
      q = (j, e)) :
    ∃ N, IsStraightAt ψ (Skein.bandSystemSet c a) ρ N y t := by
  obtain ⟨w, κ, hw, hw4, hκ, hwin⟩ := hs
  set D : Fin m → Set (ℝ × ℝ) := fun j' =>
    Skein.bandRect ∩ {p | j' = j → w ≤ Skein.KRel.fromEnd e p.1} with hD
  set R := Skein.bandSet c ∪ ⋃ j', a j' '' D j'
  have hR : IsCompact R := by
    refine IsCompact.union ?_ (isCompact_iUnion fun j' => ?_)
    · rw [Skein.bandSet_eq_iUnion]
      exact isCompact_iUnion fun k => h.1.1.isCompact_band k
    · refine ((isCompact_Icc.prod isCompact_Icc).inter_right ?_).image_of_continuousOn
        ((h.1.continuousOn_arc j').mono inter_subset_left)
      by_cases hj : j' = j
      · simp only [hj, forall_const]
        refine isClosed_le continuous_const ?_
        cases e <;> simp only [Skein.KRel.fromEnd_false, Skein.KRel.fromEnd_true] <;> fun_prop
      · simp [hj]
  refine ⟨(Prod.fst '' R)ᶜ, (hR.image continuous_fst).isClosed.isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨p, hp, hpy⟩
    have hpb : p.1 ∈ (𝓡∂ 2).boundary F := hpy ▸ hbd
    rcases hp with ⟨k, s, u, hu, rfl⟩ | hp
    · exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.1.1.2.2.2.2 k s u hu)) (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb)
    · obtain ⟨j', ⟨u, s⟩, ⟨hus, hw'⟩, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨b, rfl⟩ : ∃ b : Bool, u = Skein.endParam b := by
        rcases (h.1.2.2.2.2.1 j' _ hus).1 (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb) with
          hu | hu
        exacts [⟨false, hu⟩, ⟨true, hu⟩]
      have := honly (j', b) (((h.2.1 j' _ (by cases b <;> simp [Skein.endParam]) s hus.2).2).symm
        |>.trans hpy)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      have hw'' : w ≤ Skein.KRel.fromEnd b (Skein.endParam b) := hw' rfl
      rw [← Skein.KRel.fromEnd_zero, Skein.KRel.fromEnd_fromEnd] at hw''
      linarith
  · intro z hz s hzs
    rcases hzs with hc | ha
    · exact absurd ⟨_, .inl hc, rfl⟩ hz
    · obtain ⟨j', ⟨u, v⟩, huv, heq⟩ := mem_iUnion.1 ha
      obtain ⟨rfl, hlt⟩ : j' = j ∧ Skein.KRel.fromEnd e u < w := by
        by_contra hcon
        exact hz ⟨_, .inr (mem_iUnion.2 ⟨j', (u, v), ⟨huv, fun hj => not_lt.1 fun hlt =>
          hcon ⟨hj, hlt⟩⟩, heq⟩), rfl⟩
      set τ := Skein.KRel.fromEnd e u
      have hτ : τ ∈ Icc (0 : ℝ) w := ⟨(Skein.KRel.fromEnd_mem_Icc e huv.1).1, hlt.le⟩
      have hv := hwin τ hτ v huv.2
      rw [Skein.KRel.fromEnd_fromEnd, heq] at hv
      obtain ⟨h1, h2⟩ := Prod.mk.inj hv
      refine ⟨κ * τ, mul_nonneg hκ.le hτ.1, h1, ?_⟩
      rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le (abs_le.2 huv.2)
  · refine ⟨κ * w, by positivity, fun x hx s hs => ?_⟩
    have hτ : x / κ ∈ Icc (0 : ℝ) w :=
      ⟨div_nonneg hx.1 hκ.le, by rw [div_le_iff₀ hκ]; linarith [hx.2]⟩
    have hv : (s - t) / ρ ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_div, abs_of_pos hρ, div_le_one hρ]
      exact hs
    refine .inr (mem_iUnion.2 ⟨j, (Skein.KRel.fromEnd e (x / κ), (s - t) / ρ),
      ⟨Skein.KRel.fromEnd_mem_Icc e ⟨hτ.1, hτ.2.trans (hw4.trans (by norm_num))⟩, hv⟩, ?_⟩)
    rw [hwin _ hτ _ hv]
    field_simp
    ring_nf

/-- **The normal form.** -/
theorem exists_isPrepared (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (i : Fin m) {V C₀ : Set F}
    (hV : IsOpen V) (hC : IsClosed C₀) (harc : ∀ p ∈ Skein.bandRect, (a i p).1 ∈ V)
    (hrest : ∀ p ∈ Skein.bandSystemSet c a, p ∈ a i '' Skein.bandRect ∨ p.1 ∉ C₀)
    (hinj : ∀ q q' : Fin m × Bool,
      (a q.1 (Skein.endParam q.2, 0)).1 = (a q'.1 (Skein.endParam q'.2, 0)).1 → q = q')
    (hi : ∀ b, connectedComponentIn ((𝓡∂ 2).boundary F) (a i (Skein.endParam b, 0)).1 =
      connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0)))
    (hcover : ∀ q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary F) (a q.1 (Skein.endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0)) →
      (a q.1 (Skein.endParam q.2, 0)).1 ∈ range ψ) :
    ∃ (c' : Fin n → ℝ × ℝ → F × ℝ) (a' : Fin m → ℝ × ℝ → F × ℝ)
      (h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (ρ : ℝ)
      (E : Finset (Fin m × Bool)) (Y H : Fin m × Bool → ℝ), 0 < ρ ∧
      IsPrepared ψ V C₀ i ρ E Y H c' a' ∧
      ∀ σ : Fin m → Bool → ℤˣ,
        (Skein.StatedTangle.ofParam h σ).IsotopicB (Skein.StatedTangle.ofParam h' σ) := by
  classical
  set x : Fin m × Bool → F := fun q => (a q.1 (Skein.endParam q.2, 0)).1 with hxdef
  set K₀ := connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0))
  set E := Finset.univ.filter fun q => connectedComponentIn ((𝓡∂ 2).boundary F) (x q) = K₀ with hE
  have hmemE : ∀ q, q ∈ E ↔ connectedComponentIn ((𝓡∂ 2).boundary F) (x q) = K₀ := fun q => by
    simp [hE]
  have hrect : ∀ b, (Skein.endParam b, (0 : ℝ)) ∈ Skein.bandRect := fun b => by
    cases b <;> simp [Skein.endParam, Skein.bandRect]
  have h01 : ∀ b, Skein.endParam b = 0 ∨ Skein.endParam b = 1 := fun b => by
    cases b <;> simp [Skein.endParam]
  have hxb : ∀ q, x q ∈ (𝓡∂ 2).boundary F := fun q => Skein.TangleStack.mem_boundary_prod_real_iff.1
    ((h.1.2.2.2.2.1 q.1 _ (hrect q.2)).2 (h01 q.2))
  choose Y hY using fun q => show ∃ y, q ∈ E → ψ (halfPlanePt 0 y) = x q from
    if hq : q ∈ E then
      let ⟨y, hy⟩ := exists_bpt_eq hψ (hxb q) (hcover q ((hmemE q).1 hq))
      ⟨y, fun _ => by rw [← Skein.eq_halfPlanePt_zero (Skein.HalfPlaneBoundary.bpt_val_zero y)
        (Skein.HalfPlaneBoundary.bpt_val_one y)]; exact hy⟩
    else ⟨0, fun hq' => absurd hq' hq⟩
  set H : Fin m × Bool → ℝ := fun q => (a q.1 (Skein.endParam q.2, 0)).2
  -- the open sets for the projections
  set O : Fin m → Set F := fun j => if j = i then V else C₀ᶜ with hO
  have hOo : ∀ j, IsOpen (O j) := fun j => by
    rw [hO]; dsimp only; split_ifs
    exacts [hV, hC.isOpen_compl]
  have haO : ∀ j, ∀ p ∈ Skein.bandRect, (a j p).1 ∈ O j := fun j p hp => by
    rw [hO]; dsimp only; split_ifs with hj
    · exact hj ▸ harc p hp
    · refine (hrest _ (.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hp⟩))).resolve_left ?_
      rintro ⟨p', hp', e⟩
      exact hj (h.1.2.2.2.1 j i p hp p' hp' e.symm).1
  -- vertical ribbons, and thin ones
  obtain ⟨c₁, a₁, h₁, ρ₁, w, hρ₁, hw, hw4, hiso₁, hc₁, ha₁, hrib₁⟩ :=
    h.exists_isotopicB_verticalEnds_cores
  have evA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ∀ p ∈ Skein.bandRect, (a₁ j (p.1, δ * p.2)).1 ∈ O j :=
    eventually_all.2 fun j => eventually_forall_thin_mem
      (continuous_fst.comp_continuousOn (h₁.1.continuousOn_arc j)) (hOo j) fun t ht => by
        show (a₁ j (t, 0)).1 ∈ O j
        rw [ha₁]
        exact haO j _ ⟨ht, by simp⟩
  have evC : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, ∀ p ∈ Skein.bandRect, (c₁ k (p.1, δ * p.2)).1 ∈ C₀ᶜ :=
    eventually_all.2 fun k => eventually_forall_thin_mem
      (continuous_fst.comp_continuousOn (h₁.1.1.1 k).continuous.continuousOn) hC.isOpen_compl
      fun t _ => by
        show (c₁ k (t, 0)).1 ∈ C₀ᶜ
        rw [hc₁]
        refine (hrest _ (.inl ⟨k, t, 0, by simp, rfl⟩)).resolve_left ?_
        rintro ⟨p', hp', e⟩
        exact Set.disjoint_left.1 h.1.2.2.2.2.2 ⟨k, t, 0, by simp, rfl⟩
          (mem_iUnion.2 ⟨i, p', hp', e⟩)
  have evH : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ E, ∀ q' ∈ E, q ≠ q' →
      50 * (ρ₁ * δ) ≤ |H q - H q'| := by
    refine (Finset.eventually_all E).2 fun q hq => (Finset.eventually_all E).2 fun q' hq' => ?_
    by_cases hqq : q = q'
    · exact Eventually.of_forall fun _ hne => absurd hqq hne
    have hpos : 0 < |H q - H q'| := by
      refine abs_pos.2 (sub_ne_zero.2 fun e => hqq (hinj q q' ?_))
      exact congrArg Prod.fst (h.2.2.2 (a q.1 _) (.inr (mem_iUnion.2 ⟨q.1, mem_image_of_mem _
        (hrect q.2)⟩)) (a q'.1 _) (.inr (mem_iUnion.2 ⟨q'.1, mem_image_of_mem _ (hrect q'.2)⟩))
        ((h.1.2.2.2.2.1 q.1 _ (hrect q.2)).2 (h01 q.2))
        ((h.1.2.2.2.2.1 q'.1 _ (hrect q'.2)).2 (h01 q'.2))
        (((hmemE q).1 hq).trans ((hmemE q').1 hq').symm) e)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < |H q - H q'| / (50 * ρ₁) by positivity)] with δ hδ _
    have := (lt_div_iff₀ (by positivity)).1 hδ.2
    linarith
  obtain ⟨δ, ⟨hδA, hδC, hδH⟩, hδ, hδ1⟩ :=
    (((evA.and (evC.and evH))).and (Ioo_mem_nhdsGT (one_pos (α := ℝ)))).exists
  set ρ := ρ₁ * δ
  have hρ : 0 < ρ := mul_pos hρ₁ hδ
  set c₂ := Skein.thinBand δ c₁ with hc₂def
  set a₂ := Skein.thinBand δ a₁
  have h₂ := h₁.thinBand hδ hδ1.le
  have hiso₂ : ∀ σ : Fin m → Bool → ℤˣ, (Skein.StatedTangle.ofParam h₁ σ).IsotopicB
      (Skein.StatedTangle.ofParam h₂ σ) := fun σ => h₁.isotopicB_thinBand σ hδ hδ1.le rfl rfl
  have hcC : ∀ y ∈ Skein.bandSet c₂, y.1 ∉ C₀ := by
    rintro _ ⟨k, s, u, hu, rfl⟩
    have hper : Periodic (fun v => c₁ k (v, δ * u)) 1 := fun v => h₁.1.1.2.1 k v _
    rw [hc₂def, Skein.thinBand_apply, show c₁ k (s, δ * u) = c₁ k (Int.fract s, δ * u) by
      rw [Int.fract]; simpa using (hper.sub_int_mul_eq (x := s) ⌊s⌋).symm]
    exact hδC k (Int.fract s, u) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 hu⟩
  have hrib₂ : ∀ j e, Skein.KRel.IsRibbonEnd ρ (a₂ j) e w ∧
      a₂ j (Skein.KRel.fromEnd e 0, 0) = (x (j, e), H (j, e)) := by
    intro j e
    refine ⟨fun τ hτ s => ?_, ?_⟩
    · have ht : Skein.KRel.fromEnd e τ ∈ Icc (0 : ℝ) 1 :=
        Skein.KRel.fromEnd_mem_Icc e ⟨hτ.1, by linarith [hτ.2]⟩
      have hn : Skein.KRel.fromEnd e τ ≤ w ∨ 1 - w ≤ Skein.KRel.fromEnd e τ := by
        cases e
        · exact .inl hτ.2
        · exact .inr (by simp only [Skein.KRel.fromEnd_true]; linarith [hτ.2])
      simp only [a₂, Skein.thinBand_apply, mul_zero]
      rw [hrib₁ j _ ht hn, ha₁]
      simp only [ρ, mul_assoc]
    · simp only [a₂, Skein.thinBand_apply, mul_zero]
      rw [ha₁, Skein.KRel.fromEnd_zero]
  -- the ends on the component are made straight one after the other
  have key : ∀ P : Finset (Fin m × Bool), P ⊆ E → ∃ (a₃ : Fin m → ℝ × ℝ → F × ℝ)
      (h₃ : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c₂ a₃),
      (∀ σ : Fin m → Bool → ℤˣ, (Skein.StatedTangle.ofParam h₂ σ).IsotopicB
        (Skein.StatedTangle.ofParam h₃ σ)) ∧
      (∀ j, ∀ p ∈ Skein.bandRect, (a₃ j p).1 ∈ O j) ∧
      (∀ j e, a₃ j (Skein.KRel.fromEnd e 0, 0) = (x (j, e), H (j, e))) ∧
      (∀ q ∈ P, Skein.KRel.IsStraightEnd ψ (Y q) (H q) ρ (a₃ q.1) q.2) ∧
      ∀ q ∉ P, Skein.KRel.IsRibbonEnd ρ (a₃ q.1) q.2 w := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨a₂, h₂, fun σ => Skein.StatedTangle.IsotopicB.refl _,
        fun j p hp => (congrArg (fun y : F × ℝ => y.1 ∈ O j)
          (Skein.thinBand_apply δ a₁ j p.1 p.2)).mpr (hδA j p hp), fun j e => (hrib₂ j e).2, fun q hq => by simp at hq,
        fun q _ => (hrib₂ q.1 q.2).1⟩
    | insert q P hq ih =>
      intro hP
      obtain ⟨a₃, h₃, hiso₃, hO₃, hpt₃, hstr₃, hrest₃⟩ :=
        ih fun _ hq' => hP (Finset.mem_insert_of_mem hq')
      obtain ⟨j, e⟩ := q
      have hqE : (j, e) ∈ E := hP (Finset.mem_insert_self _ _)
      have hP' : Continuous fun v : ℝ × ℝ => ψ (halfPlanePt v.1 v.2) :=
        hψ.1.continuous.comp Skein.continuous_halfPlanePt
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ((hOo j).preimage hP') (0, Y (j, e)) (by
        show ψ (halfPlanePt 0 (Y (j, e))) ∈ O j
        rw [hY _ hqE]
        exact haO j _ (hrect e))
      obtain ⟨φ, hφ, hφψ⟩ := exists_affineChart hψ (Y (j, e)) (show (0 : ℝ) < r / 4 by positivity)
        (show (0 : ℝ) < r / 4 by positivity)
      obtain ⟨a₄, h₄, hiso₄, hstr₄, hoff, hloc⟩ := Skein.KRel.exists_isotopicB_isStraightEnd
        (isOrientedHalfDisc_of_isPositiveHalfPlaneChart hφ) h₃ hw hw4 hρ (hrest₃ _ hq)
        (y₀ := 0) (by norm_num) (by
          rw [hpt₃, hφψ 0 0 le_rfl, mul_zero, add_zero]
          exact (hY _ hqE).symm)
      have hsame : ∀ q' : Fin m × Bool, q' ≠ (j, e) → ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s,
          a₄ q'.1 (Skein.KRel.fromEnd q'.2 τ, s) = a₃ q'.1 (Skein.KRel.fromEnd q'.2 τ, s) := by
        rintro ⟨j', e'⟩ hne τ hτ s
        refine hoff j' _ fun hj => ?_
        exact Skein.KRel.half_lt_fromEnd_fromEnd (fun he => hne (Prod.ext hj he)) hτ.2
      have hstr : Skein.KRel.IsStraightEnd ψ (Y (j, e)) (H (j, e)) ρ (a₄ j) e := by
        obtain ⟨w', κ, hw', hw4', hκ, hwin⟩ := hstr₄
        refine ⟨w', r / 4 * κ, hw', hw4', by positivity, fun τ hτ s hs => ?_⟩
        rw [hwin τ hτ s hs, hφψ _ _ (mul_nonneg hκ.le hτ.1), mul_zero, add_zero, hpt₃,
          ← mul_assoc (r / 4) κ τ]
      refine ⟨a₄, h₄, fun σ => (hiso₃ σ).trans (hiso₄ σ), fun j' p hp => ?_, fun j' e' => ?_,
        fun q' hq' => ?_, fun q' hq' => ?_⟩
      · by_cases hj : j' = j
        · subst hj
          rcases hloc j' p hp with e' | ⟨z, hz, e'⟩
          · exact e' ▸ hO₃ j' p hp
          · have hz0 := abs_le.1 (hz 0)
            have hz1 := abs_le.1 (hz 1)
            have hz' : 0 ≤ z.1 0 := z.2
            rw [← e', ← halfPlanePt_coords z, hφψ _ _ hz']
            refine hball (show (_, _) ∈ Metric.ball ((0 : ℝ), Y (j', e)) r from ?_)
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
              add_sub_cancel_left, abs_lt, abs_lt]
            constructor <;> constructor <;> nlinarith
        · rw [hoff j' p fun h => absurd h hj]
          exact hO₃ j' p hp
      · by_cases hne : ((j', e') : Fin m × Bool) = (j, e)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
          obtain ⟨w', κ', hw', -, -, hwin⟩ := hstr
          rw [hwin 0 ⟨le_rfl, hw'.le⟩ 0 (by simp), mul_zero, hY _ hqE, mul_zero, add_zero]
        · exact (hsame _ hne 0 ⟨le_rfl, by norm_num⟩ 0).trans (hpt₃ j' e')
      · rcases Finset.mem_insert.1 hq' with rfl | hq'P
        · exact hstr
        · exact (hstr₃ q' hq'P).congr (hsame q' fun h => hq (h ▸ hq'P))
      · exact (hrest₃ q' fun h => hq' (Finset.mem_insert_of_mem h)).congr hw4
          (hsame q' fun h => hq' (h ▸ Finset.mem_insert_self _ _))
  obtain ⟨a₃, h₃, hiso₃, hO₃, hpt, hstr, -⟩ := key E subset_rfl
  have hpt' : ∀ q : Fin m × Bool, a₃ q.1 (Skein.endParam q.2, 0) = (x q, H q) := fun q => by
    rw [← Skein.KRel.fromEnd_zero]
    exact hpt q.1 q.2
  refine ⟨c₂, a₃, h₃, ρ, E, Y, H, hρ,
    ⟨fun p hp => by simpa [hO] using hO₃ i p hp, fun p hp => ?_, fun b => (hmemE _).2 (hi b),
      fun q hq => by rw [hpt', hY q hq],
      fun q hq q' hq' e => hinj q q' (((hY q hq).symm.trans
        (congrArg (fun y => ψ (halfPlanePt 0 y)) e)).trans (hY q' hq')),
      fun q hq => exists_isStraightAt h₃ hρ (mem_boundary_halfPlanePt hψ _) (hstr q hq)
        fun q' e => hinj q' q ?_,
      fun p hp hpb hpc => ?_, hδH⟩,
    fun σ => (hiso₁ σ).trans ((hiso₂ σ).trans (hiso₃ σ))⟩
  · rcases hp with hp | hp
    · exact .inr (hcC p hp)
    · obtain ⟨j, p', hp', rfl⟩ := mem_iUnion.1 hp
      by_cases hj : j = i
      · exact .inl (hj ▸ mem_image_of_mem _ hp')
      · exact .inr (by simpa [hO, hj] using hO₃ j p' hp')
  · rw [hpt', hY q hq] at e
    exact e
  · obtain ⟨j, u, hu, s, hs, rfl⟩ :=
      h₃.exists_end_of_mem_boundary hp (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb)
    obtain ⟨b, rfl⟩ : ∃ b : Bool, u = Skein.endParam b := by
      rcases hu with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    have e : (a₃ j (Skein.endParam b, s)).1 = x (j, b) := by
      rw [(h₃.2.1 j _ (by cases b <;> simp [Skein.endParam]) s hs).2, hpt' (j, b)]
    rw [e] at hpc ⊢
    exact ⟨(j, b), (hmemE _).2 hpc, (hY _ ((hmemE _).2 hpc)).symm⟩

end Export

end
