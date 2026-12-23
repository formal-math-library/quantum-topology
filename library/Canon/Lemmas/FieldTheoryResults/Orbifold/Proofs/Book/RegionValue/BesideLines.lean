/-
Moves of the figure beside straight lines that keep the values of diagrams.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.OffLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PlanePath

/-!
# Moves beside straight lines

A diagram made of straight lines over a centred boundary and a figure in a compact part of the
open cube off the lines keeps its value when the heights of the figure change affinely inside the
cube, and when figure and lines follow a path of embeddings of the plane that keeps the lines in
the middle of the square: the lines only need to follow the path of their places, so their
framings stay.

## Main results

* `FieldTheoryResults.Orbifold.map_ptObj_pointList_image`: the row of points moved keeping their order.
* `FieldTheoryResults.Orbifold.exists_heightMoved`: affine changes of heights.
* `FieldTheoryResults.Orbifold.exists_movedBesideLines`: paths of the plane.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Metric RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Points of the middle line moved along it in the same order show the same row of objects. -/
theorem map_ptObj_pointList_image {A A' : Boundary C} (hA : A.IsCentred) (f : ℝ × ℝ → ℝ × ℝ)
    (hA' : A'.pts = (fun a => (f a.1, a.2)) '' A.pts)
    (h : ∀ a ∈ A.pts, ∀ b ∈ A.pts, a.1.2 < b.1.2 → (f a.1).2 < (f b.1).2) :
    A.pointList.map Boundary.ptObj = A'.pointList.map Boundary.ptObj := by
  rw [← Boundary.eq_pointList A' (l := A.pointList.map fun a => (f a.1, a.2)) ?_ fun a => ?_]
  · rw [List.map_map]
    rfl
  · rw [List.pairwise_map]
    refine A.pairwise_pointList.imp_of_mem fun {a b} ha hb hab => ?_
    rcases hab with hlt | ⟨-, hlt⟩
    · exact Or.inl (h a (A.mem_pointList.1 ha) b (A.mem_pointList.1 hb) hlt)
    · rw [(hA a (A.mem_pointList.1 ha)).1, (hA b (A.mem_pointList.1 hb)).1] at hlt
      exact (lt_irrefl _ hlt).elim
  · simp [hA', Boundary.mem_pointList]

/-- Heights in the open interval of a compact part of the open cube stay strictly between two
heights in it. -/
theorem exists_heightBounds {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openCube) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < 1 ∧ ∀ x ∈ K, x.2.2 ∈ Ioo p q := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, fun x hx => hx.elim⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne (f := fun x : ℝ × ℝ × ℝ => x.2.2) (by fun_prop)
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne (f := fun x : ℝ × ℝ × ℝ => x.2.2) (by fun_prop)
  have ha' : a.2.2 ∈ Ioo (0 : ℝ) 1 := (hKo ha).2
  have hb' : b.2.2 ∈ Ioo (0 : ℝ) 1 := (hKo hb).2
  have hab : a.2.2 ≤ b.2.2 := hmin hb
  refine ⟨a.2.2 / 2, (b.2.2 + 1) / 2, by linarith [ha'.1], by linarith [ha'.1, hb'.2],
    by linarith [hb'.2], fun x hx => ⟨?_, ?_⟩⟩
  · have : a.2.2 ≤ x.2.2 := hmin hx
    linarith [ha'.1]
  · have : x.2.2 ≤ b.2.2 := hmax hx
    linarith [hb'.2]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Straight lines are kept by changes of the heights of the unit interval. -/
theorem cylinder_map_heightMap (A : Boundary C) {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hd : ∀ z, 0 < deriv h z) (hs : Function.Surjective h) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    A.cylinder.map (heightMap h) = A.cylinder := by
  have hm := strictMono_of_deriv_pos hd
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨a, ha, h t, ⟨h0 ▸ hm.monotone ht.1, h1 ▸ hm.monotone ht.2⟩, deriv h t * x,
      mul_pos (hd t) hx, y, hy, deriv h t * w, ?_⟩
    simp [fderiv_heightMap (hh _), heightLin_apply, heightMap, mul_assoc]
  · rintro ⟨a, ha, s, hs', x, hx, y, hy, w, rfl⟩
    obtain ⟨t, rfl⟩ := hs s
    refine ⟨_, ⟨a, ha, t, ⟨?_, ?_⟩, x / deriv h t, div_pos hx (hd t), y, hy, w / deriv h t, rfl⟩,
      ?_⟩
    · exact hm.le_iff_le.1 (by rw [h0]; exact hs'.1)
    · exact hm.le_iff_le.1 (by rw [h1]; exact hs'.2)
    · have hd' := (hd t).ne'
      simp [fderiv_heightMap (hh _), heightLin_apply, heightMap, ← mul_assoc,
        mul_div_cancel₀ _ hd']

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **Affine changes of the heights of the figure beside straight lines keep the value.** -/
theorem exists_heightMoved {A : Boundary C} (hA : A.IsCentred) (D : Diagram A A) {T : Figure C}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openCube) (hT : LiesIn T K)
    (hD : D.figure = T ⊔ A.cylinder) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    ∃ D' : Diagram A A, D'.figure = T.map (heightMap fun t => β * t + α) ⊔ A.cylinder ∧
      D'.presentedVal hθ hA hA = D.presentedVal hθ hA hA := by
  obtain ⟨p, q, hp, hpq, hq, hKh⟩ := exists_heightBounds hK hKo
  obtain ⟨h, hh, hd, hn0, hn1, haff, -, hs, h0, h1⟩ :=
    exists_height_profile (b := α) hβ hp hpq hq
      (by have := mul_pos hβ hp; linarith)
      (by have := mul_lt_mul_of_pos_left hq hβ; linarith)
  obtain ⟨D', hD'⟩ := D.exists_map_height hh hd h0 h1
  refine ⟨D', ?_, ((Diagram.isotopic_of_map_height hh hd hn0 hn1 hD').presentedVal_eq hθ hA
    hA).symm⟩
  have hnear : ∀ x ∈ K, heightMap h =ᶠ[𝓝 x] heightMap fun t => β * t + α := fun x hx => by
    filter_upwards [(show Continuous fun y : ℝ × ℝ × ℝ => y.2.2 by fun_prop).continuousAt
      |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hKh x hx))] with y hy
    simp [heightMap, (haff _ (Ioo_subset_Icc_self hy)).1]
  rw [hD', hD, Figure.map_sup, cylinder_map_heightMap A (hh.differentiable (by simp)) hd hs h0 h1,
    Figure.map_congr (fun z hz => hnear _ (hT.1 z hz))
      fun w hw x => (hnear _ (hT.2 w hw x)).eq_of_nhds]

include hθ in
/-- **Paths of the plane beside straight lines.**  Along a path of embeddings of an open set that
keeps the places of the lines in the middle of the square, the figure and the lines move without
changing the value. -/
theorem exists_movedBesideLines {A A' : Boundary C} (hA : A.IsCentred) (hA' : A'.IsCentred)
    {U : Set (ℝ × ℝ)} {P : ℝ → ℝ × ℝ → ℝ × ℝ} (hP : IsPlanePath U P)
    (hpts : ∀ a ∈ A.pts, a.1 ∈ U ∧ ∀ t ∈ Icc (0 : ℝ) 1, (P t a.1).1 = 1 / 2)
    (hA'p : A'.pts = (fun a => (P 1 a.1, a.2)) '' A.pts)
    (hw : A.pointList.map Boundary.ptObj = A'.pointList.map Boundary.ptObj)
    (D : Diagram A A) {T : Figure C} {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hKA : ∀ p ∈ K, ∀ a ∈ A.pts, (p.1, p.2.1) ≠ a.1) (hKU : ∀ p ∈ K, (p.1, p.2.1) ∈ U)
    (hT : LiesIn T K) (hD : D.figure = T ⊔ A.cylinder) :
    ∃ D' : Diagram A' A', D'.figure = T.map (planeLift (P 1)) ⊔ A'.cylinder ∧
      D.presentedVal hθ hA hA ≫ eqToHom (congrArg tensorList hw) =
        eqToHom (congrArg tensorList hw) ≫ D'.presentedVal hθ hA' hA' := by
  classical
  have : Fintype A.pts := A.finite.fintype
  -- a room about the projection of the figure, off the places of the lines
  obtain ⟨U₁, hU₁, hKU₁, hU₁U, hU₁c⟩ := exists_open_between_and_isCompact_closure
    (K := (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) '' K) (hK.image (by fun_prop))
    (hP.isOpen.sdiff (A.finite.image Prod.fst).isClosed)
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hKU p hp, by rintro ⟨a, ha, e⟩; exact hKA p hp a ha e.symm⟩)
  have hcP : ∀ a ∈ A.pts, Continuous fun t => P t a.1 := fun a ha =>
    (hP.contDiff_apply (hpts a ha).1).continuous
  let track := fun a : A.pts => (fun t : ℝ => (t, P t a.1.1)) '' Icc (0 : ℝ) 1
  have hτ : ∀ a, IsCompact (track a) := fun a =>
    isCompact_Icc.image (continuous_id.prodMk (hcP a.1 a.2))
  let img := (fun z : ℝ × ℝ × ℝ => (z.1, P z.1 z.2)) '' (Icc (0 : ℝ) 1 ×ˢ closure U₁)
  have himg : IsCompact img := (isCompact_Icc.prod hU₁c).image_of_continuousOn
    (continuous_fst.continuousOn.prodMk (hP.smooth.continuousOn.mono
      (prod_mono (subset_univ _) (hU₁U.trans sdiff_subset))))
  -- a radius of the rooms about the lines
  have hmem : ∀ a, ∀ᶠ δ in 𝓝[>] (0 : ℝ), thickening δ (track a) ⊆ univ ×ˢ openSquare ∧
      ball a.1.1 δ ⊆ U ∧ Disjoint (ball a.1.1 δ) U₁ ∧ Disjoint (thickening δ (track a)) img ∧
      ∀ b, b ≠ a → Disjoint (thickening δ (track a)) (thickening δ (track b)) := by
    intro a
    have hsub : track a ⊆ univ ×ˢ openSquare := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨mem_univ _, hP.mem t ht _ (hpts a.1 a.2).1⟩
    have hoff : a.1.1 ∉ closure U₁ := fun h => (hU₁U h).2 ⟨a.1, a.2, rfl⟩
    have hd₁ : Disjoint (track a) img := by
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨⟨s, q⟩, ⟨-, hq⟩, e⟩
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      exact hoff (hP.injOn _ ht (hU₁U hq).1 (hpts a.1 a.2).1 e ▸ hq)
    have hd₂ : ∀ b, b ≠ a → Disjoint (track a) (track b) := fun b hb => by
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨s, -, e⟩
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      exact hb (Subtype.ext (A.position_injective _ b.2 _ a.2
        (hP.injOn _ ht (hpts b.1 b.2).1 (hpts a.1 a.2).1 e)))
    have hsmall : ∀ {X Y : Set (ℝ × ℝ × ℝ)}, IsCompact X → IsCompact Y → Disjoint X Y →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint (thickening δ X) (thickening δ Y) := fun hX hY h => by
      obtain ⟨δ, hδ, h'⟩ := h.exists_thickenings hX hY.isClosed
      filter_upwards [Ioo_mem_nhdsGT hδ] with e he
      exact h'.mono (thickening_mono he.2.le _) (thickening_mono he.2.le _)
    obtain ⟨δ₀, hδ₀, h₀⟩ := (hτ a).exists_thickening_subset_open
      (isOpen_univ.prod isOpen_openSquare) hsub
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.mem_nhds_iff.1
      ((hP.isOpen.inter isClosed_closure.isOpen_compl).mem_nhds ⟨(hpts a.1 a.2).1, hoff⟩)
    have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ b, b ≠ a →
        Disjoint (thickening δ (track a)) (thickening δ (track b)) :=
      eventually_all.2 fun b => by
        by_cases hb : b = a
        · exact Eventually.of_forall fun _ h => absurd hb h
        · exact (hsmall (hτ a) (hτ b) (hd₂ b hb)).mono fun _ h _ => h
    filter_upwards [Ioo_mem_nhdsGT hδ₀, Ioo_mem_nhdsGT hδ₁, h₂, hsmall (hτ a) himg hd₁,
      self_mem_nhdsWithin] with δ he₀ he₁ he₂ he₃ hδ
    have hb := (ball_subset_ball he₁.2.le).trans h₁
    exact ⟨(thickening_mono he₀.2.le _).trans h₀, hb.trans inter_subset_left,
      disjoint_left.2 fun q hq hq' => (hb hq).2 (subset_closure hq'),
      he₃.mono_right (self_subset_thickening hδ _), he₂⟩
  obtain ⟨δ, hall, hδ⟩ := ((eventually_all.2 hmem).and self_mem_nhdsWithin).exists
  -- the path: the given one near the figure, translations near the lines
  let B := fun a : A.pts => ball a.1.1 δ
  let Q : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q =>
    if q ∈ U₁ then P t q else q + ∑ a, if q ∈ B a then P t a.1.1 - a.1.1 else 0
  have hin : ∀ a, ∀ q ∈ B a, ∀ t ∈ Icc (0 : ℝ) 1,
      (t, q + (P t a.1.1 - a.1.1)) ∈ thickening δ (track a) := fun a q hq t ht => by
    refine mem_thickening_iff.2 ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self]
    refine max_lt hδ ?_
    show dist (q + (P t a.1.1 - a.1.1)) (P t a.1.1) < δ
    rw [dist_eq_norm, show q + (P t a.1.1 - a.1.1) - P t a.1.1 = q - a.1.1 by abel,
      ← dist_eq_norm]
    exact mem_ball.1 hq
  have hbb : ∀ a b, ∀ q ∈ B a, q ∈ B b → a = b := fun a b q hq hq' => by
    by_contra hne
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 := hin a q hq 0 h0
    have h2 := hin b q hq' 0 h0
    rw [hP.zero _ (hpts a.1 a.2).1, sub_self, add_zero] at h1
    rw [hP.zero _ (hpts b.1 b.2).1, sub_self, add_zero] at h2
    exact (((hall a).2.2.2.2 b (Ne.symm hne))).notMem_of_mem_left h1 h2
  have hQB : ∀ t a, ∀ q ∈ B a, Q t q = q + (P t a.1.1 - a.1.1) := fun t a q hq => by
    have hq₁ : q ∉ U₁ := ((hall a).2.2.1).notMem_of_mem_left hq
    rw [show Q t q = q + ∑ b, (if q ∈ B b then P t b.1.1 - b.1.1 else 0) from if_neg hq₁,
      Finset.sum_eq_single a (fun b _ hb => if_neg fun h => hb (hbb b a q h hq))
        fun h => absurd (Finset.mem_univ a) h, if_pos hq]
  have hQU : ∀ t, ∀ q ∈ U₁, Q t q = P t q := fun t q hq => if_pos hq
  have hU₁' : U₁ ⊆ U := subset_closure.trans (hU₁U.trans sdiff_subset)
  let V := U₁ ∪ ⋃ a, B a
  have hdB : ∀ t a, ∀ q ∈ B a, fderiv ℝ (Q t) q = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    fun t a q hq => by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun q => q + (P t a.1.1 - a.1.1)) (by
        filter_upwards [isOpen_ball.mem_nhds hq] with y hy using hQB t a y hy)]
      exact ((hasFDerivAt_id q).add_const _).fderiv
  have hQ : IsPlanePath V Q :=
    { isOpen := hU₁.union (isOpen_iUnion fun _ => isOpen_ball)
      smooth := fun z hz => by
        refine ContDiffAt.contDiffWithinAt ?_
        rcases hz.2 with h | h
        · refine (hP.smooth.contDiffAt ((isOpen_univ.prod hP.isOpen).mem_nhds
            ⟨mem_univ z.1, hU₁' h⟩)).congr_of_eventuallyEq ?_
          filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU₁.mem_nhds h)] with y hy
          exact hQU y.1 _ hy
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h
          refine (contDiff_snd.add (((hP.contDiff_apply (hpts a.1 a.2).1).comp
            contDiff_fst).sub (contDiff_const (c := a.1.1)))).contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
            (isOpen_ball.mem_nhds ha)] with y hy
          exact hQB y.1 a _ hy
      zero := fun q hq => by
        rcases hq with h | h
        · rw [hQU 0 q h, hP.zero q (hU₁' h)]
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h
          rw [hQB 0 a q ha, hP.zero _ (hpts a.1 a.2).1, sub_self, add_zero]
      mem := fun t ht q hq => by
        rcases hq with h | h
        · exact hQU t q h ▸ hP.mem t ht q (hU₁' h)
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h
          exact hQB t a q ha ▸ ((hall a).1 (hin a q ha t ht)).2
      injOn := fun t ht q hq q' hq' e => by
        have hUB : ∀ q ∈ U₁, ∀ a, ∀ q' ∈ B a, Q t q ≠ Q t q' := fun q hq a q' hq' e => by
          rw [hQU t q hq, hQB t a q' hq'] at e
          exact ((hall a).2.2.2.1).notMem_of_mem_left (hin a q' hq' t ht)
            ⟨(t, q), ⟨ht, subset_closure hq⟩, Prod.ext rfl e⟩
        rcases hq with h | h <;> rcases hq' with h' | h'
        · rw [hQU t q h, hQU t q' h'] at e
          exact hP.injOn t ht (hU₁' h) (hU₁' h') e
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h'
          exact absurd e (hUB q h a q' ha)
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h
          exact absurd e.symm (hUB q' h' a q ha)
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h
          obtain ⟨b, hb⟩ := mem_iUnion.1 h'
          obtain rfl : a = b := by
            by_contra hne
            have h₁ := hin a q ha t ht
            rw [← hQB t a q ha, e, hQB t b q' hb] at h₁
            exact ((hall a).2.2.2.2 b (Ne.symm hne)).notMem_of_mem_left h₁ (hin b q' hb t ht)
          rw [hQB t a q ha, hQB t a q' hb] at e
          exact add_right_cancel e
      det_pos := fun t ht q hq => by
        rcases hq with h | h
        · rw [Filter.EventuallyEq.fderiv_eq (f := P t) (by
            filter_upwards [hU₁.mem_nhds h] with y hy using hQU t y hy)]
          exact hP.det_pos t ht q (hU₁' h)
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h
          simp [hdB t a q ha, ContinuousLinearMap.det] }
  have hQa : ∀ t, ∀ a ∈ A.pts, Q t a.1 = P t a.1 := fun t a ha => by
    rw [hQB t ⟨a, ha⟩ _ (mem_ball_self hδ)]
    abel
  have hm : MovesCentred V Q A := fun a ha => by
    have hb : a.1 ∈ B ⟨a, ha⟩ := mem_ball_self hδ
    refine ⟨Or.inr (mem_iUnion.2 ⟨_, hb⟩), fun t _ => ?_, ?_, ?_⟩
    · simp [hdB t _ _ hb]
    · rw [hQa 1 a ha]
      exact (hpts a ha).2 1 (right_mem_Icc.2 zero_le_one)
    · simp [hdB 1 _ _ hb]
  have hA'Q : A'.pts = (fun a => (Q 1 a.1, a.2)) '' A.pts :=
    hA'p.trans (image_congr fun a ha => by rw [hQa 1 a ha])
  -- the support lies in the rooms
  have hDV : ∀ p ∈ D.support, ((p.1, p.2.1) : ℝ × ℝ) ∈ V := by
    have hTV : ∀ p ∈ K, ((p.1, p.2.1) : ℝ × ℝ) ∈ V := fun p hp =>
      Or.inl (hKU₁ (mem_image_of_mem _ hp))
    rintro p (hp | hp)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      have hz : (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
          (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
            D.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      rw [hD] at hz
      rcases hz with hz | ⟨a, ha, t, -, x, -, y, -, w, e⟩
      · exact hTV _ (hT.1 _ hz)
      · have e₁ : D.strand r s = (a.1.1, a.1.2, t) := congrArg Prod.fst e
        rw [e₁]
        exact Or.inr (mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self hδ⟩)
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      have hz : ((fun p : unitSquare => D.plaque c p), Arrow.mk (D.colouring.coupon c)) ∈
          D.figure.2 := ⟨c, rfl⟩
      rw [hD] at hz
      exact hTV _ (hT.2 _ (hz.resolve_right fun h => h) ⟨q, hq⟩)
  -- the lanes of the lines
  let e := (Fintype.equivFin A.pts).symm
  let a := fun i => (e i).1
  have ha : range a = A.pts := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [a]⟩⟩
  have hai : Function.Injective a := Subtype.val_injective.comp e.injective
  obtain ⟨L, hL⟩ := hQ.exists_track hm hA ha hai
  obtain ⟨-, htm, ht0, ht1⟩ := time_facts
  let M := L.tracks (fun i => (a i).2.2.1) fun i => (a i).2.2.2
  have h0 : A.pts = (M.boundary 0).pts := by
    refine ha.symm.trans (congrArg range (funext fun i => ?_))
    simp only [M, Lanes.tracks, hL, ht0 0 (by norm_num), hQ.zero _ (hm _ (e i).2).1,
      ← (hA _ (e i).2).2, a]
  have h1 : A'.pts = (M.boundary 1).pts := by
    refine hA'Q.trans (((congrArg (image _) ha.symm).trans (range_comp _ _).symm).trans
      (congrArg range (funext fun i => ?_)))
    simp only [M, Lanes.tracks, hL, ht1 1 (by norm_num), Function.comp_apply,
      ← (hA _ (e i).2).2, a]
  obtain ⟨MA, hMA⟩ := M.exists_diagram A A' h0 h1
  obtain ⟨D', hD', hv⟩ := hQ.exists_moved hθ hA hA hA' hA' hm hm hA'Q hA'Q D hDV ha ha L hL L hL
    hMA hMA
  have hval : MA.presentedVal hθ hA hA' = eqToHom (congrArg tensorList hw) := by
    have hpos : ∀ i t, (L.pos i t).1 = 1 / 2 := fun i t => by
      rw [hL, hQa _ _ (e i).2]
      exact (hpts _ (e i).2).2 _ (htm t)
    refine (isCentredEvaluation_presentedVal hθ).upright hA hA' MA _ hw ?_ ?_
    · rw [hMA]
      rfl
    · rw [hMA]
      rintro _ ⟨i, s, -, x, hx, y, hy, w, rfl⟩
      have hvel : (deriv (L.pos i) s).1 = 0 := by
        have h := ((L.contDiff_pos i).differentiable (by simp) s).hasDerivAt
        have hf := (hasFDerivAt_fst (p := L.pos i s)).comp_hasDerivAt s h
        rw [show (Prod.fst ∘ L.pos i : ℝ → ℝ) = fun _ => 1 / 2 from funext (hpos i)] at hf
        simpa using (hf.unique (hasDerivAt_const s (1 / 2 : ℝ)))
      refine ⟨hpos i s, ?_, ?_⟩
      · cases h : (a i).2.2.2 <;> simp [MovingPoints.velocity, outward, h, hx.ne', M, Lanes.tracks]
      · simp [MovingPoints.velocity, MovingPoints.normal, hvel, hy, M, Lanes.tracks]
  rw [hval] at hv
  refine ⟨D', ?_, hv⟩
  rw [hD', hD, Figure.map_sup]
  refine congrArg₂ _ (Figure.map_congr (fun z hz => ?_) fun z hz x => ?_) ?_
  · have hπ : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ) := by fun_prop
    filter_upwards [hπ.continuousAt.preimage_mem_nhds
      (hU₁.mem_nhds (hKU₁ (mem_image_of_mem _ (hT.1 z hz))))] with y hy
    simp [planeLift, hQU 1 _ hy]
  · simp [planeLift, hQU 1 _ (hKU₁ (mem_image_of_mem _ (hT.2 z hz x)))]
  · have hdl : ∀ x ∈ A.pts, ∀ (s : ℝ) (v : ℝ × ℝ × ℝ),
        fderiv ℝ (planeLift (Q 1)) (x.1.1, x.1.2, s) v = v := fun x hx s v => by
      have hπ : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ) := by fun_prop
      rw [Filter.EventuallyEq.fderiv_eq
        (f := fun p => p + ((P 1 x.1 - x.1).1, (P 1 x.1 - x.1).2, (0 : ℝ))) (by
        filter_upwards [hπ.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (x := (x.1.1, x.1.2)) (mem_ball_self hδ))] with y hy
        rw [planeLift, hQB 1 ⟨x, hx⟩ _ hy]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp), fderiv_add_const, fderiv_fun_id]
      rfl
    have hpt : ∀ x ∈ A.pts, ∀ s : ℝ,
        planeLift (Q 1) (x.1.1, x.1.2, s) = ((Q 1 x.1).1, (Q 1 x.1).2, s) := fun _ _ _ => rfl
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
    · rintro ⟨_, ⟨x, hx, s, hs, r, hr, y, hy, w, rfl⟩, rfl⟩
      exact ⟨_, hA'Q ▸ mem_image_of_mem _ hx, s, hs, r, hr, y, hy, w, by
        simp only [hdl x hx, hpt x hx]⟩
    · rintro ⟨x', hx', s, hs, r, hr, y, hy, w, rfl⟩
      rw [hA'Q] at hx'
      obtain ⟨x, hx, rfl⟩ := hx'
      exact ⟨_, ⟨x, hx, s, hs, r, hr, y, hy, w, rfl⟩, by simp only [hdl x hx, hpt x hx]⟩

end FieldTheoryResults.Orbifold

end
