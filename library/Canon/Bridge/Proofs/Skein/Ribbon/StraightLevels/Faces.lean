import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.RowWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingBoxes
import Canon.Other.Proofs.Skein.RibbonSkeinModule

/-!
# Straightening the faces of a relation

The graphs of a relation of drawings cross the top and the bottom of the cube transversally and
agree outside it. They are moved near these two faces so that they stay equal outside the cube
and there are straight at the places of nested rows. The map that straightens a row depends at
each height only on the points of the row there, so it is the same for all graphs outside the cube.

## Main results

* `RibbonSkein.OtherBridge.exists_straightFaces`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle ManifoldOrientation CouponColour)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding columnBox
  columnBox_subset closedBox IsFramedLeft IsVertical IsWordPicture IsDrawing GraphAgreesWith
  eq_of_range_eq)
open Canon.Skein.RibbonExamples (Space)
open Canon.Skein.RibbonTangle (IsEnd restrict_ribbonSet)

universe u v w

section Drawings

variable {V : Type u} [CategoryTheory.Category.{v} V] [CategoryTheory.MonoidalCategory V]
  [CategoryTheory.RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M}
  {K : RibbonPicture V (CouponColour V) I M}
  {P : SpacePicture V (CouponColour V)} {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
  {s t : List (TangleEnd V)} {d : SlicedTangle V (CouponColour V) s t}

omit [CategoryTheory.RightRigidCategory V] in
/-- The cube is the column between the heights minus one and one. -/
theorem closedBox_eq_columnBox : closedBox = columnBox (-1) 1 :=
  Set.ext fun z => ⟨fun h => ⟨h 0, h 2, abs_le.1 (h 1)⟩, fun h i => by
    fin_cases i
    exacts [h.1, abs_le.2 h.2.2, h.2.1]⟩

/-- A graph that agrees with a drawing shows the drawing in the column and is the common picture
outside it. -/
theorem pictures_of_agreesWith (hφ : IsPositiveEmbedding o φ) (hd : IsDrawing P d)
    (hT : GraphAgreesWith φ K P T) :
    (spacePicture φ T).restrict (columnBox (-1) 1) = P ∧
      (RibbonPicture.ofGraph T.1).restrict (φ '' columnBox (-1) 1)ᶜ = K := by
  rw [← closedBox_eq_columnBox]
  have hin : ∀ z ∈ P.points, z ∈ closedBox := fun z hz i => by
    obtain ⟨h0, h1, h2⟩ := hd.1 z hz
    fin_cases i
    exacts [h0.le, h1, h2.le]
  have hK : ∀ x ∈ K.points, x ∉ φ '' closedBox := fun x hx => disjoint_left.1 hT.1 hx
  refine ⟨Prod.ext (Set.ext fun e => ⟨fun ⟨he, hm⟩ => ?_, fun he => ?_⟩)
    (Set.ext fun c => ⟨fun ⟨hc, p, hp⟩ => ?_, fun hc => ?_⟩),
    Prod.ext (Set.ext fun e => ⟨fun ⟨he, hm⟩ => ?_, fun he => ?_⟩)
    (Set.ext fun c => ⟨fun ⟨hc, p, hp⟩ => ?_, fun hc => ?_⟩)⟩
  · change mapPoint φ e ∈ (RibbonPicture.ofGraph T.1).ribbons at he
    rw [hT.2.1] at he
    rcases he with he | ⟨e', he', h'⟩
    · exact absurd (mem_image_of_mem φ hm) (hK _ (.inl ⟨_, he, rfl⟩))
    · exact mapPoint_injective hφ h' ▸ he'
  · refine ⟨?_, hin _ (.inl ⟨e, he, rfl⟩)⟩
    show mapPoint φ e ∈ (RibbonPicture.ofGraph T.1).ribbons
    rw [hT.2.1]
    exact .inr ⟨e, he, rfl⟩
  · change (φ ∘ c.1, c.2) ∈ (RibbonPicture.ofGraph T.1).coupons at hc
    rw [hT.2.1] at hc
    rcases hc with hc | ⟨c', hc', h'⟩
    · exact absurd (mem_image_of_mem φ hp) (hK _ (.inr (mem_iUnion₂.2 ⟨_, hc, p, rfl⟩)))
    · rwa [← show c' = c from Prod.ext (hφ.1.injective.comp_left (congrArg Prod.fst h'))
        (congrArg Prod.snd h' :)]
  · refine ⟨?_, ⟨0, le_rfl, zero_le_one⟩, hin _ (.inr (mem_iUnion₂.2 ⟨c, hc, _, rfl⟩))⟩
    show (φ ∘ c.1, c.2) ∈ (RibbonPicture.ofGraph T.1).coupons
    rw [hT.2.1]
    exact .inr ⟨c, hc, rfl⟩
  · rw [hT.2.1] at he
    exact he.resolve_right fun ⟨e', he', h'⟩ =>
      hm (h' ▸ mem_image_of_mem φ (hin _ (.inl ⟨e', he', rfl⟩)))
  · exact ⟨hT.2.1.symm ▸ .inl he, hK _ (.inl ⟨e, he, rfl⟩)⟩
  · rw [hT.2.1] at hc
    exact hc.resolve_right fun ⟨c', hc', h'⟩ =>
      hp (h' ▸ mem_image_of_mem φ (hin _ (.inr (mem_iUnion₂.2 ⟨c', hc', p, rfl⟩))))
  · exact ⟨hT.2.1.symm ▸ .inl hc, ⟨0, le_rfl, zero_le_one⟩,
      hK _ (.inr (mem_iUnion₂.2 ⟨c, hc, _, rfl⟩))⟩

/-- A graph that agrees with a drawing has a row near a face, with the ends of vertical strands
of the drawing there. -/
theorem exists_graphRow_of_agreesWith [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (hd : IsDrawing P d) (hT : GraphAgreesWith φ K P T) {u : List (TangleEnd V)} {c c' y₀ : ℝ}
    (hc : -1 ≤ c) (hcc : c < c') (hc' : c' ≤ 1) (hy₀ : |y₀| = 1) (hy : y₀ = c ∨ y₀ = c')
    (hv : IsVertical (P.restrict {z | z 1 ∈ Icc c c'}) u c c') :
    ∃ δ > 0, ∃ g : Fin u.length → ℝ → Space, IsGraphRow φ T g u.get (y₀ - δ) (y₀ + δ) := by
  obtain ⟨hP, hout⟩ := pictures_of_agreesWith hφ hd hT
  obtain ⟨hQ, γ, ⟨-, hγy, hset, hrib⟩, hord⟩ := hv
  rw [restrict_ribbonSet] at hset
  have hy₀c : y₀ ∈ Icc c c' := by rcases hy with rfl | rfl <;> simp [hcc.le]
  have hsub : ∀ y ∈ Icc c c', columnBox y y ⊆ columnBox (-1) 1 := fun y hy =>
    columnBox_subset (hc.trans hy.1) (hy.2.trans hc')
  have hlevel : ∀ y ∈ Icc c c', strandSet φ T ∩ columnBox y y = range fun k => γ k y := by
    intro y hy
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      obtain rfl : z 1 = y := le_antisymm hz'.2.2.2 hz'.2.2.1
      have hzP : z ∈ P.ribbonSet := by
        rw [← hP, restrict_ribbonSet, ribbonSet_spacePicture hφ]
        exact ⟨hz, hsub _ hy hz'⟩
      obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.1 (hset.subset ⟨hzP, hy⟩)
      exact ⟨k, by rw [hγy k v hv]⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨hzP, -⟩ := hset.superset (mem_iUnion.2 ⟨k, y, hy, rfl⟩)
      obtain ⟨h0, -, h2⟩ := hd.1 _ (.inl hzP)
      rw [← hP, restrict_ribbonSet, ribbonSet_spacePicture hφ] at hzP
      exact ⟨hzP.1, h0.le, h2.le, by simp [hγy k y hy]⟩
  have hγP : ∀ k, ∀ y ∈ Icc c c', γ k y ∈ P.points := fun k y hy =>
    .inl (hset.superset (mem_iUnion.2 ⟨k, y, hy, rfl⟩)).1
  obtain ⟨δ, hδ, g, e, hg, -⟩ := exists_graphRow_of_level hφ (T := T) (fun k => γ k y₀)
    (fun k => hγy k y₀ hy₀c) (fun i j hij => hord i j hij y₀ hy₀c)
    (fun k => ⟨(hd.1 _ (hγP k y₀ hy₀c)).1, (hd.1 _ (hγP k y₀ hy₀c)).2.2⟩) (hlevel y₀ hy₀c)
    (disjoint_left.2 fun z hz hz' => by
      have hzb := hsub y₀ hy₀c hz'
      obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hz
      have hi : ((fun r : Icc (0 : ℝ × ℝ) 1 => T.1.coupon i r), T.1.label i) ∈
          (RibbonPicture.ofGraph T.1).coupons := ⟨i, rfl⟩
      rw [hT.2.1] at hi
      rcases hi with hi | ⟨q, hq, hqe⟩
      · refine disjoint_left.1 hT.1 (.inr (mem_iUnion₂.2 ⟨_, hi, ⟨p, hp⟩, rfl⟩)) ?_
        show T.1.coupon i p ∈ _
        rw [he, closedBox_eq_columnBox]
        exact mem_image_of_mem φ hzb
      · have hz1 : z 1 = y₀ := le_antisymm hz'.2.2.2 hz'.2.2.1
        have hqz : q.1 ⟨p, hp⟩ = z :=
          hφ.1.injective ((congrFun (congrArg Prod.fst hqe) ⟨p, hp⟩ :).trans he)
        have hb : q.1 ⟨p, hp⟩ 1 ∈ Icc (-1 : ℝ) 1 := by rw [hqz]; exact hzb.2.2
        have := coupon_height_mem_of_isWordPicture hd.2.1 hq hb ⟨p, hp⟩
        rw [hqz, hz1, mem_Ioo, ← abs_lt, hy₀] at this
        exact this.false)
    (fun k d' hd' he => by
      have hm : d' ∈ ((spacePicture φ T).restrict (columnBox (-1) 1)).ribbons :=
        ⟨hd', he ▸ hsub y₀ hy₀c ((hlevel y₀ hy₀c).superset ⟨k, rfl⟩).2⟩
      rw [hP] at hm
      exact hT.2.2 d' hm (by rw [he, hγy k y₀ hy₀c, hy₀]))
  obtain ⟨y, hyc, hyδ⟩ : ∃ y ∈ Ioo c c', y ∈ Icc (y₀ - δ) (y₀ + δ) := by
    have hm := lt_min hδ (sub_pos.2 hcc)
    have h1 := min_le_left δ (c' - c)
    have h2 := min_le_right δ (c' - c)
    rcases hy with rfl | rfl
    · exact ⟨y₀ + min δ (c' - y₀) / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact ⟨y₀ - min δ (y₀ - c) / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hy' := Ioo_subset_Icc_self hyc
  refine ⟨δ, hδ, g, ?_⟩
  suffices he : e = u.get by rwa [he] at hg
  funext k
  have hgγ : (fun k => g k y) = fun k => γ k y :=
    eq_of_range_eq (hg.strictMono y hyδ) (fun i j hij => hord i j hij y hy')
      ((hg.range_eq hyδ).trans (hlevel y hy'))
  obtain ⟨d', hd', he⟩ := (hset.superset (mem_iUnion.2 ⟨k, y, hy', rfl⟩)).1
  have hd'' : d' ∈ (spacePicture φ T).ribbons := by
    rw [← hP] at hd'
    exact hd'.1
  have h1 : IsEnd d' (e k) :=
    (hg.direction d' hd'' k y hyδ (he.trans (congrFun hgγ k).symm)).1
  exact h1.unique ((hrib d' ⟨hd', by
    rw [mem_ofPred_eq, show d'.framed.proj = γ k y from he, hγy k y hy']; exact hy'⟩).2 k y hyc he)

/-- **Straightening the faces.** Graphs that agree with drawings in a cube are isotopic to graphs
that still are equal outside the cube and show the words straight near its faces. -/
theorem exists_straightFaces [T2Space M] (hφ : IsPositiveEmbedding o φ) {n : ℕ}
    {d : Fin n → SlicedTangle V (CouponColour V) s t}
    {P : Fin n → SpacePicture V (CouponColour V)}
    {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (h : ∀ i, IsDrawing (P i) (d i) ∧ GraphAgreesWith φ K (P i) (T i)) :
    ∃ T₁ : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M,
      (∀ i, (T i).IsIsotopic (T₁ i) ∧ IsColumnWord φ (T₁ i) (d i).slices s t (-1) 1) ∧
      ∀ i j, (RibbonPicture.ofGraph (T₁ i).1).restrict (φ '' columnBox (-1) 1)ᶜ =
        (RibbonPicture.ofGraph (T₁ j).1).restrict (φ '' columnBox (-1) 1)ᶜ := by
  have hbot : ∀ i, ∃ δ > 0, ∃ g : Fin s.length → ℝ → Space,
      IsGraphRow φ (T i) g s.get (-1 - δ) (-1 + δ) := fun i => by
    obtain ⟨m, hm, hm'⟩ := exists_bottom_vertical (d i).isPath (h i).1.2.1 (by norm_num)
    exact exists_graphRow_of_agreesWith hφ (h i).1 (h i).2 (c := -1) (c' := (-1 + m) / 2) le_rfl
      (by linarith [hm.1]) (by linarith [hm.2]) (by simp) (.inl rfl)
      (hm' _ ⟨by linarith [hm.1], by linarith [hm.1]⟩).1
  have htop : ∀ i, ∃ δ > 0, ∃ g : Fin t.length → ℝ → Space,
      IsGraphRow φ (T i) g t.get (1 - δ) (1 + δ) := fun i => by
    obtain ⟨m, hm, hm'⟩ := exists_top_vertical (d i).isPath (h i).1.2.1 (by norm_num)
    exact exists_graphRow_of_agreesWith hφ (h i).1 (h i).2 (c := (m + 1) / 2) (c' := 1)
      (by linarith [hm.1]) (by linarith [hm.2]) le_rfl (by simp) (.inr rfl)
      (hm' _ ⟨by linarith [hm.2], by linarith [hm.2]⟩)
  choose δb hδb gb hgb using hbot
  choose δt hδt gt hgt using htop
  obtain ⟨δ, hsmall, hδ⟩ : ∃ δ : ℝ, (δ ≤ 1 / 4 ∧ ∀ i, δ ≤ δb i ∧ δ ≤ δt i) ∧ 0 < δ :=
    (((eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)).and (eventually_all.2 fun i =>
      (eventually_le_nhds (hδb i)).and (eventually_le_nhds (hδt i)))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and self_mem_nhdsWithin).exists
  obtain ⟨hδ4, hδi⟩ := hsmall
  have hb : ∀ i, IsGraphRow φ (T i) (gb i) s.get (-1 - δ) (-1 + δ) := fun i =>
    (hgb i).mono (by linarith [(hδi i).1]) (by linarith [(hδi i).1])
  have ht : ∀ i, IsGraphRow φ (T i) (gt i) t.get (1 - δ) (1 + δ) := fun i =>
    (hgt i).mono (by linarith [(hδi i).2]) (by linarith [(hδi i).2])
  set η := δ / 16 with hηdef
  have hη : 0 < η := by positivity
  set bot : Set Space := columnBox (-1 - δ) (-1 + δ)
  set top : Set Space := columnBox (1 - δ) (1 + δ)
  set big : Set Space := columnBox (-1 - δ) (1 + δ)
  set box : Set Space := columnBox (-1) 1
  have hdisj : Disjoint top bot := disjoint_left.2 fun z hz hz' => by
    linarith [hz.2.2.1, hz'.2.2.2]
  -- the two moves
  have hsteps : ∀ i, ∃ T', (T i).IsIsotopic T' ∧
      IsColumnWord φ T' (d i).slices s t (-1) 1 ∧
      (RibbonPicture.ofGraph T'.1).restrict (φ '' big)ᶜ =
        (RibbonPicture.ofGraph (T i).1).restrict (φ '' big)ᶜ ∧
      (spacePicture φ T').restrict bot =
        (movePoint (rowShear (gb i) (-1 - δ) (-1 + δ) η) ''
          ((spacePicture φ (T i)).restrict bot).ribbons, ∅) ∧
      (spacePicture φ T').restrict top =
        (movePoint (rowShear (gt i) (1 - δ) (1 + δ) η) ''
          ((spacePicture φ (T i)).restrict top).ribbons, ∅) := by
    intro i
    obtain ⟨hP, -⟩ := pictures_of_agreesWith hφ (h i).1 (h i).2
    have hslab : slabPicture φ (T i) (-1) 1 = flatten (P i) := congrArg flatten hP
    have hP' : ∀ z ∈ (P i).points, |z 0| < 1 ∧ |z 2| < 1 := fun z hz =>
      ⟨((h i).1.1 z hz).1, ((h i).1.1 z hz).2.2⟩
    have hl : ∀ e ∈ (P i).ribbons, IsFramedLeft e := fun e he =>
      Canon.Skein.RibbonLevel.isFramedLeft_of_isWordPicture (h i).1.2.1 e he
        (abs_le.1 ((h i).1.1 _ (.inl ⟨e, he, rfl⟩)).2.1)
    have hleft : ∀ e ∈ (slabPicture φ (T i) (-1) 1).ribbons, IsFramedLeft e := by
      rw [hslab]
      rintro _ ⟨e, he, rfl⟩
      exact isFramedLeft_flattenPoint.2 (hl e he).2
    have hword : IsWordPicture (slabPicture φ (T i) (-1) 1) (d i).slices s (-1) 1 :=
      (h i).1.2.1.of_cores_eq ((cores_flatten (P i)).symm.trans (congrArg _ hslab.symm))
        (congrArg Prod.snd hslab).symm hleft
    have hstrand : ∀ q ∈ strandSet φ (T i), q ∈ box → |q 0| < 1 ∧ |q 2| < 1 := fun q hq hm =>
      hP' q (.inl (by rw [← hP, restrict_ribbonSet, ribbonSet_spacePicture hφ]; exact ⟨hq, hm⟩))
    have hcoupon : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, (T i).1.coupon c p ∈ φ '' box) →
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (T i).1.coupon c p ∈
          φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo (-1 : ℝ) 1} := by
      rintro c ⟨p₀, hp₀, hm⟩ p hp
      have hc : ((fun r : Icc (0 : ℝ × ℝ) 1 => (T i).1.coupon c r), (T i).1.label c) ∈
          (RibbonPicture.ofGraph (T i).1).coupons := ⟨c, rfl⟩
      rw [(h i).2.2.1] at hc
      rcases hc with hc | ⟨q, hq, hqe⟩
      · exact absurd (show (T i).1.coupon c p₀ ∈ φ '' closedBox by rwa [closedBox_eq_columnBox])
          (disjoint_left.1 (h i).2.1 (.inr (mem_iUnion₂.2 ⟨_, hc, ⟨p₀, hp₀⟩, rfl⟩)))
      · have hqz := fun r : Icc (0 : ℝ × ℝ) 1 => (congrFun (congrArg Prod.fst hqe) r :)
        have hz : ∀ r, q.1 r ∈ (P i).points := fun r =>
          .inr (mem_iUnion₂.2 ⟨q, hq, r, rfl⟩)
        exact ⟨q.1 ⟨p, hp⟩, ⟨(hP' _ (hz _)).1, (hP' _ (hz _)).2,
          coupon_height_mem_of_isWordPicture (h i).1.2.1 hq
            (p₀ := ⟨p₀, hp₀⟩) (abs_le.1 ((h i).1.1 _ (hz _)).2.1) _⟩, hqz _⟩
    obtain ⟨T', hm₁, hF, hnone₁, -, hv₁, hs₁, hc₁, hl₁, hr₁⟩ :=
      (hb i).exists_straightened_move hφ hη hstrand hcoupon hleft
    obtain ⟨T'', hm₂, hG, hnone₂, haway, hv₂, hs₂, hc₂, hl₂, hr₂⟩ :=
      ((ht i).of_moved hm₁ hφ hdisj hnone₁).exists_straightened_move hφ hη hs₁ hc₁ hl₁
    have hw₂ : IsWordPicture (slabPicture φ T'' (-1) 1) (d i).slices s (-1) 1 := by
      simpa using hv₂.isWordPicture (hv₁.isWordPicture hword)
    have hmem : ∀ {C D : Set Space}, C ⊆ D → ∀ {A B : RibbonPicture V (CouponColour V) I M},
        A.restrict (φ '' C)ᶜ = B.restrict (φ '' C)ᶜ →
        A.restrict (φ '' D)ᶜ = B.restrict (φ '' D)ᶜ := fun {C D} hCD {A B} hAB => by
      have hsub : (φ '' D)ᶜ ⊆ (φ '' C)ᶜ := compl_subset_compl.2 (image_mono hCD)
      have e : ∀ A : RibbonPicture V (CouponColour V) I M,
          (A.restrict (φ '' C)ᶜ).restrict (φ '' D)ᶜ = A.restrict (φ '' D)ᶜ := fun A =>
        RibbonPicture.restrict_restrict A hsub
      rw [← e A, hAB, e B]
    refine ⟨T'', Relation.EqvGen.trans _ _ _ hm₁.1 hm₂.1,
      ⟨by norm_num, (d i).isPath, hw₂, hs₂, hc₂, hl₂, δ / 2, by positivity, by linarith,
        IsNestRow.congr (hr₁ _ _ le_rfl (by linarith) (by linarith) (by linarith)
          (by linarith)) (haway _ _ (.inl (by linarith))),
        hr₂ _ _ (by linarith) (by linarith) (by linarith) (by linarith) le_rfl⟩,
      (hmem (columnBox_subset (by linarith) le_rfl) hm₂.2).trans
        (hmem (columnBox_subset le_rfl (by linarith)) hm₁.2), ?_, ?_⟩
    · rw [show (spacePicture φ T'').restrict bot = (spacePicture φ T').restrict bot from
        haway _ _ (.inl (by linarith)), hF]
      exact Prod.ext rfl ((congrArg Prod.snd (hF (-1 - δ) (-1 + δ))).symm.trans hnone₁)
    · refine (hG (1 - δ) (1 + δ)).trans (Prod.ext (congrArg (image _) (Set.ext fun e => ?_))
        ((congrArg Prod.snd (hG (1 - δ) (1 + δ))).symm.trans hnone₂))
      exact and_congr_left fun he =>
        hm₁.mem_ribbons_iff hφ.1.injective (disjoint_left.1 hdisj he)
  choose T₁ hiso hcol hout hbotpic htoppic using hsteps
  refine ⟨T₁, fun i => ⟨hiso i, hcol i⟩, fun i j => ?_⟩
  have hK : ∀ i, (RibbonPicture.ofGraph (T i).1).restrict (φ '' box)ᶜ = K := fun i =>
    (pictures_of_agreesWith hφ (h i).1 (h i).2).2
  have hsame : ∀ {i j : Fin n} {e : RibbonPoint V (𝓡 3) Space}, e.framed.proj ∉ box →
      e ∈ (spacePicture φ (T i)).ribbons → e ∈ (spacePicture φ (T j)).ribbons :=
    fun {i j e} he hm => ((Set.ext_iff.1 (congrArg Prod.fst ((hK i).trans (hK j).symm))
      (mapPoint φ e)).1 ⟨hm, fun ⟨q, hq, hqe⟩ => he (hφ.1.injective hqe ▸ hq)⟩).1
  refine restrict_compl_congr hφ (C := big) (B := box) ?_ ?_
  · rw [hout i, hout j]
    have hsub : box ⊆ big := columnBox_subset (by linarith) (by linarith)
    have e : ∀ i, ((RibbonPicture.ofGraph (T i).1).restrict (φ '' box)ᶜ).restrict (φ '' big)ᶜ =
        (RibbonPicture.ofGraph (T i).1).restrict (φ '' big)ᶜ := fun i =>
      RibbonPicture.restrict_restrict _ (compl_subset_compl.2 (image_mono hsub))
    rw [← e i, hK i, ← e j, hK j]
  have hlow : ∀ i j, ∀ e ∈ ((spacePicture φ (T₁ i)).restrict bot).ribbons,
      e.framed.proj 1 < -1 → e ∈ (spacePicture φ (T₁ j)).ribbons := by
    intro i j e he hy
    rw [hbotpic i] at he
    obtain ⟨e₀, ⟨he₀, hm⟩, rfl⟩ := he
    have hy₀ : e₀.framed.proj 1 < -1 := by
      have : rowShear (gb i) (-1 - δ) (-1 + δ) η e₀.framed.proj 1 < -1 := hy
      rwa [((hb i).exists_straightened hφ hη).2.1] at this
    have he₁ : e₀ ∈ ((spacePicture φ (T j)).restrict bot).ribbons :=
      ⟨hsame (fun hh => by linarith [hh.2.2.1]) he₀, hm⟩
    have := (Set.ext_iff.1 (congrArg Prod.fst (hbotpic j))
      (movePoint (rowShear (gb j) (-1 - δ) (-1 + δ) η) e₀)).2 ⟨e₀, he₁, rfl⟩
    convert this.1 using 1
    refine movePoint_congr ?_ (direction_proj_of_mem_ribbons hφ.1.injective he₀)
    filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto _).eventually
      ((isOpen_gt' (-1 : ℝ)).mem_nhds hy₀)] with z hz
    by_cases hzI : z 1 ∈ Ioo (-1 - δ) (-1 + δ)
    · exact rowShear_congr fun k => (hb i).eq_of_level (hb j) (Ioo_subset_Icc_self hzI)
        (Ioo_subset_Icc_self hzI) (by
          rw [← ribbonSet_spacePicture hφ, ← ribbonSet_spacePicture hφ]
          ext q
          refine and_congr_left fun hq => ?_
          constructor <;> rintro ⟨r, hr, rfl⟩ <;>
            exact ⟨r, hsame (fun hh => by
              have h1 : r.framed.proj 1 ≤ z 1 := hq.2.2.2
              have h2 : z 1 < -1 := hz
              linarith [hh.2.2.1]) hr, rfl⟩) k
    · rw [((hb i).exists_straightened hφ hη).2.2.1 z hzI,
        ((hb j).exists_straightened hφ hη).2.2.1 z hzI]
  have hhigh : ∀ i j, ∀ e ∈ ((spacePicture φ (T₁ i)).restrict top).ribbons,
      1 < e.framed.proj 1 → e ∈ (spacePicture φ (T₁ j)).ribbons := by
    intro i j e he hy
    rw [htoppic i] at he
    obtain ⟨e₀, ⟨he₀, hm⟩, rfl⟩ := he
    have hy₀ : 1 < e₀.framed.proj 1 := by
      have : 1 < rowShear (gt i) (1 - δ) (1 + δ) η e₀.framed.proj 1 := hy
      rwa [((ht i).exists_straightened hφ hη).2.1] at this
    have he₁ : e₀ ∈ ((spacePicture φ (T j)).restrict top).ribbons :=
      ⟨hsame (fun hh => by linarith [hh.2.2.2]) he₀, hm⟩
    have := (Set.ext_iff.1 (congrArg Prod.fst (htoppic j))
      (movePoint (rowShear (gt j) (1 - δ) (1 + δ) η) e₀)).2 ⟨e₀, he₁, rfl⟩
    convert this.1 using 1
    refine movePoint_congr ?_ (direction_proj_of_mem_ribbons hφ.1.injective he₀)
    filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto _).eventually
      ((isOpen_lt' (1 : ℝ)).mem_nhds hy₀)] with z hz
    by_cases hzI : z 1 ∈ Ioo (1 - δ) (1 + δ)
    · exact rowShear_congr fun k => (ht i).eq_of_level (ht j) (Ioo_subset_Icc_self hzI)
        (Ioo_subset_Icc_self hzI) (by
          rw [← ribbonSet_spacePicture hφ, ← ribbonSet_spacePicture hφ]
          ext q
          refine and_congr_left fun hq => ?_
          constructor <;> rintro ⟨r, hr, rfl⟩ <;>
            exact ⟨r, hsame (fun hh => by
              have h1 : z 1 ≤ r.framed.proj 1 := hq.2.2.1
              have h2 : 1 < z 1 := hz
              linarith [hh.2.2.2]) hr, rfl⟩) k
    · rw [((ht i).exists_straightened hφ hη).2.2.1 z hzI,
        ((ht j).exists_straightened hφ hη).2.2.1 z hzI]
  have hcase : ∀ z ∈ big \ box, (z ∈ bot ∧ z 1 < -1) ∨ z ∈ top ∧ 1 < z 1 := by
    rintro z ⟨⟨h0, h2, h1⟩, hz⟩
    rcases lt_or_ge (z 1) (-1) with hlt | hge
    · exact .inl ⟨⟨h0, h2, h1.1, by linarith⟩, hlt⟩
    · have : 1 < z 1 := not_le.1 fun hle => hz ⟨h0, h2, hge, hle⟩
      exact .inr ⟨⟨h0, h2, by linarith, h1.2⟩, this⟩
  have hsub : ∀ i j, ((spacePicture φ (T₁ i)).restrict (big \ box)).ribbons ⊆
      ((spacePicture φ (T₁ j)).restrict (big \ box)).ribbons := fun i j e he => by
    refine ⟨?_, he.2⟩
    rcases hcase _ he.2 with h' | h'
    exacts [hlow i j e ⟨he.1, h'.1⟩ h'.2, hhigh i j e ⟨he.1, h'.1⟩ h'.2]
  have hnone : ∀ i, ((spacePicture φ (T₁ i)).restrict (big \ box)).coupons = ∅ := fun i => by
    refine eq_empty_of_forall_notMem fun c ⟨hc, p, hp⟩ => ?_
    rcases hcase _ hp with h' | h'
    · exact notMem_empty c ((congrArg Prod.snd (hbotpic i)).subset ⟨hc, p, h'.1⟩)
    · exact notMem_empty c ((congrArg Prod.snd (htoppic i)).subset ⟨hc, p, h'.1⟩)
  exact Prod.ext ((hsub i j).antisymm (hsub j i)) ((hnone i).trans (hnone j).symm)

end Drawings

end RibbonSkein.OtherBridge
