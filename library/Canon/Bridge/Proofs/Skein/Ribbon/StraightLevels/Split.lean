import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.ColumnPieces
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.Tilt
import Canon.Bridge.Proofs.Skein.Ribbon.SlabPersist

/-!
# Straightening between a first slice and the rest

In a clear column the graph may cross the level between the first slice and the rest horizontally.
It is moved inside the column so that it is straight around a level just below, with the slice below
it and the rest above it.

## Main results

* `RibbonSkein.OtherBridge.IsColumnWord.exists_split`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle ManifoldOrientation)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding IsFramedLeft IsSlice IsStraightRow
  IsVertical IsWordPicture columnBox columnBox_subset isWordPicture_restrict_iff)
open Canon.Skein.RibbonExamples (Space)
open Canon.Skein.RibbonTangle (HasEnds IsEnd)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A slice is seen in every picture with the same part in the slab. -/
theorem isSlice_of_restrict_eq {P Q : SpacePicture κ Coupon} {x : SlicedTangle.Slice κ Coupon}
    {a b : ℝ} (h : IsSlice P x a b)
    (he : Q.restrict {z | z 1 ∈ Icc a b} = P.restrict {z | z 1 ∈ Icc a b}) : IsSlice Q x a b := by
  have hU : ∀ {U : Set Space}, U ⊆ {z | z 1 ∈ Icc a b} → Q.restrict U = P.restrict U := fun hU => by
    rw [← RibbonPicture.restrict_restrict Q hU, he, RibbonPicture.restrict_restrict P hU]
  have hpts : ∀ z ∈ Q.points, z 1 ∈ Icc a b → z ∈ P.points := by
    rintro z (⟨d, hd, rfl⟩ | hz) hy
    · exact .inl ⟨d, ((Set.ext_iff.1 (congrArg Prod.fst he) d).1 ⟨hd, hy⟩).1, rfl⟩
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
      exact .inr (mem_iUnion₂.2
        ⟨q, ((Set.ext_iff.1 (congrArg Prod.snd he) q).1 ⟨hq, p, hy⟩).1, p, rfl⟩)
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  refine ⟨p, q, hp, hq, hpq, fun z hz' hy => hz z (hpts z hz' hy) hy, ?_, ?_, ?_⟩
  · rw [hU fun z hz' => hz'.1]; exact hl
  · rw [hU fun z hz' => hz'.1]; exact hm
  · rw [hU fun z hz' => hz'.1]; exact hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- A slab is its own part in its column. -/
theorem slabPicture_restrict_self (a b : ℝ) :
    (slabPicture φ T a b).restrict (columnBox a b) = slabPicture φ T a b :=
  Prod.ext (sep_eq_self_iff_mem_true.2 (by rintro _ ⟨d, hd, rfl⟩; exact hd.2))
    (sep_eq_self_iff_mem_true.2 fun c hc => hc.2)

/-- A word that starts above a straight row in a clear column is shown from the bottom of the
row. -/
theorem IsNestRow.isWordPicture_above (hφ : IsPositiveEmbedding o φ) {a b p m : ℝ}
    (hcoupon : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b})
    {s t : List (TangleEnd κ)} {w : List (SlicedTangle.Slice κ Coupon)}
    (hrow : IsNestRow φ T s p m) (hw : SlicedTangle.IsPath s w t)
    (hword : IsWordPicture (slabPicture φ T a b) w s m b) (ha : a ≤ p) (hpm : p < m) (hmb : m < b) :
    IsWordPicture (slabPicture φ T a b) w s p b := by
  have hres := slabPicture_restrict hφ hcoupon ha hmb.le
  have hsame : (slabPicture φ T a b).restrict (columnBox p m) =
      (slabPicture φ T p m).restrict (columnBox p m) := by
    rw [← hres, RibbonPicture.restrict_restrict _ fun z hz => hz.2.2]
  have hrow' : IsStraightRow (slabPicture φ T a b) s (fun k => nestPlace k) p m :=
    IsStraightRow.congr hrow hsame
  have hvert : IsWordPicture (slabPicture φ T a b) [] s p m := by
    show IsVertical _ _ _ _
    rw [hres, ← slabPicture_restrict_self p m]
    exact IsStraightRow.isVertical hrow le_rfl le_rfl
  have hends := IsStraightRow.hasEnds hrow' (y := m) ⟨hpm.le, le_rfl⟩ (U := columnBox a b)
    fun z hz => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hz ▸ ⟨ha.trans hpm.le, hmb.le⟩⟩⟩
  rw [slabPicture_restrict_self] at hends
  simpa using hvert.append (rfl : SlicedTangle.IsPath s [] s) hword hw hpm hmb hends

/-- **Straight between the first slice and the rest.** -/
theorem IsColumnWord.exists_split [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {x : SlicedTangle.Slice κ Coupon} {w : List (SlicedTangle.Slice κ Coupon)}
    {s t : List (TangleEnd κ)} {a b : ℝ} (h : IsColumnWord φ T (x :: w) s t a b) :
    ∃ (T' : ClosedEmbeddedRibbonGraph κ Coupon I M) (e δ : ℝ),
      0 < δ ∧ 4 * δ < b - a ∧ a + 2 * δ < e - δ ∧ e + δ < b - 2 * δ ∧
      IsMovedIn φ (columnBox (a + δ) (b - δ)) T T' ∧
      (∀ q ∈ strandSet φ T', q ∈ columnBox a b → |q 0| < 1 ∧ |q 2| < 1) ∧
      (∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T'.1.coupon c p ∈ φ '' columnBox a b) →
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
          T'.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b}) ∧
      (∀ d ∈ (slabPicture φ T' a b).ribbons, IsFramedLeft d) ∧
      IsNestRow φ T' x.src a (a + 2 * δ) ∧ IsNestRow φ T' x.tgt (e - δ) (e + δ) ∧
      IsNestRow φ T' t (b - 2 * δ) b ∧ IsSlice (slabPicture φ T' a b) x (a + δ) e ∧
      IsWordPicture (slabPicture φ T' a b) w x.tgt e b := by
  obtain ⟨η₀, hη₀, hη₀', hs₀, ht₀⟩ := h.straight
  obtain ⟨hsrc, hpath⟩ := h.isPath
  obtain ⟨c, hc, hx, hrest⟩ := h.word
  obtain ⟨m₁, m₂, hm₁, hm₁₂, hm₂, hmid⟩ := exists_middle hx
  obtain ⟨m, hm, hbot⟩ := exists_bottom_vertical hpath hrest hc.2
  obtain ⟨hac, hcb⟩ := id hc
  obtain ⟨hcm, hmb⟩ := id hm
  -- paths through the level
  set r₀ := (m₂ + c) / 2 with hr₀
  set r₀' := (c + m) / 2 with hr₀'
  obtain ⟨-, -, hv⟩ := hmid a r₀ le_rfl hm₁ (by linarith) (by linarith)
  obtain ⟨hv', -⟩ := hbot r₀' ⟨by linarith, by linarith⟩
  obtain ⟨γ, hγ, hy, hset, hQ, hord, -, hend⟩ :=
    exists_joined (by linarith) (by linarith) hv hv'
  rw [slabPicture_restrict hφ h.coupon (by linarith) (by linarith)] at hset hQ hend
  rw [ribbonSet_slabPicture_eq hφ] at hset
  set r := (r₀ + c) / 2 with hr
  set r' := (c + r₀') / 2 with hr'
  have hI : Icc r r' ⊆ Icc r₀ r₀' := Icc_subset_Icc (by linarith) (by linarith)
  have hab : columnBox r r' ⊆ columnBox a b :=
    columnBox_subset (by linarith) (by linarith)
  have hmem : ∀ k, ∀ y ∈ Icc r₀ r₀', γ k y ∈ strandSet φ T ∩ columnBox r₀ r₀' := fun k y hy' =>
    hset.superset (mem_iUnion.2 ⟨k, y, hy', rfl⟩)
  have hcover : strandSet φ T ∩ columnBox r r' = ⋃ k, γ k '' Icc r r' := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun k => ?_)
    · obtain ⟨k, y, hy', rfl⟩ := mem_iUnion.1 (hset.subset
        ⟨hz.1, hz.2.1, hz.2.2.1, hI hz.2.2.2⟩)
      exact mem_iUnion.2 ⟨k, y, hy k y hy' ▸ hz.2.2.2, rfl⟩
    · rintro _ ⟨y, hy', rfl⟩
      obtain ⟨h1, h2⟩ := hmem k y (hI hy')
      exact ⟨h1, h2.1, h2.2.1, (hy k y (hI hy')).symm ▸ hy'⟩
  have hnone : Disjoint (couponSet φ T) (columnBox r r') :=
    (disjoint_couponSet_of_slab hφ h.coupon (by linarith) (by linarith) hQ).mono_right
      (columnBox_subset (by linarith) (by linarith))
  have hpos : ∀ {T₀ : ClosedEmbeddedRibbonGraph κ Coupon I M} {a' b' : ℝ},
      (∀ d ∈ (slabPicture φ T₀ a' b').ribbons, IsFramedLeft d) →
      ∀ d ∈ (spacePicture φ T₀).ribbons, d.framed.proj ∈ columnBox a' b' → 0 < planeDet d :=
    fun h₀ d hd hm' => isFramedLeft_flattenPoint.1 (h₀ _ ⟨d, ⟨hd, hm'⟩, rfl⟩)
  obtain ⟨lo, hi, T₁, hlo, hlh, hhi, hmv₁, hdet₁, g, hg⟩ := exists_tilted hφ
    (c := c) (lo := r) (hi := r') (e := x.tgt.get) ⟨by linarith, by linarith⟩
    (fun k => (hγ k).mono hI) (fun k y hy' => hy k y (hI hy'))
    (fun y hy' i j hij => hord i j hij y (hI hy'))
    (fun k y hy' => h.strand _ (hmem k y (hI hy')).1
      (columnBox_subset (by linarith) (by linarith) (hmem k y (hI hy')).2))
    hcover hnone (fun d hd hm' => hpos h.left d hd (hab hm'))
    fun d hd k y hy' hne he => hend _ ⟨d, ⟨hd, he.symm ▸ (hmem k y (hI hy')).2⟩, rfl⟩ k y
      ((lt_or_gt_of_ne hne).imp (fun h' => ⟨by linarith [hy'.1], h'⟩)
        fun h' => ⟨h', by linarith [hy'.2]⟩) he
  -- the moved graph is as clear
  have hCr : columnBox lo hi ⊆ columnBox r r' := columnBox_subset hlo.le hhi.le
  have hstrand₁ : ∀ q ∈ strandSet φ T₁, q ∈ columnBox a b → |q 0| < 1 ∧ |q 2| < 1 :=
      fun q hq hm' => by
    by_cases hr'' : q ∈ columnBox r r'
    · obtain ⟨k, y, hy', rfl⟩ := mem_iUnion.1 (hg.cover.subset ⟨hq, hr''⟩)
      exact hg.inside k y hy'
    · exact h.strand q ((hmv₁.strandSet_diff hφ).subset ⟨hq, fun h' => hr'' (hCr h')⟩).1 hm'
  have hcoupon₁ : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T₁.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
        T₁.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b} := by
    rintro c' ⟨p, hp, z, hz, he⟩ p' hp'
    have hout : z ∉ columnBox lo hi := fun hz' => disjoint_left.1 hg.coupons
      (mem_iUnion.2 ⟨c', p, hp, he.symm⟩) (hCr hz')
    obtain ⟨⟨i, hi'⟩, -⟩ := (congrArg Prod.snd hmv₁.2).subset
      ⟨⟨c', rfl⟩, ⟨p, hp⟩, fun ⟨q, hq, hqe⟩ => hout (hφ.1.injective (hqe.trans he.symm) ▸ hq)⟩
    have hi'' : ∀ r : Icc (0 : ℝ × ℝ) 1, T.1.coupon i r = T₁.1.coupon c' r := fun r =>
      congrFun (congrArg Prod.fst hi') r
    exact hi'' ⟨p', hp'⟩ ▸ h.coupon i ⟨p, hp, z, hz, he.trans (hi'' ⟨p, hp⟩).symm⟩ p' hp'
  have hleft₁ : ∀ d ∈ (slabPicture φ T₁ a b).ribbons, IsFramedLeft d := by
    rintro _ ⟨d, ⟨hd, hm'⟩, rfl⟩
    refine isFramedLeft_flattenPoint.2 ?_
    by_cases hr'' : d.framed.proj ∈ columnBox r r'
    · exact hdet₁ d hd hr''
    · exact hpos h.left d
        ((hmv₁.mem_ribbons_iff hφ.1.injective fun h' => hr'' (hCr h')).1 hd) hm'
  -- the levels
  set e := (r + min lo c) / 2 with he
  set top := (r' + max hi c) / 2 with htop
  have hre : r < e ∧ e < lo ∧ e < c := by
    have h1 : r < min lo c := lt_min hlo (by linarith)
    refine ⟨?_, ?_, ?_⟩ <;> linarith [min_le_left lo c, min_le_right lo c]
  have htr : hi < top ∧ c < top ∧ top < r' := by
    have h1 : max hi c < r' := max_lt hhi (by linarith)
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left hi c, le_max_right hi c]
  set η₁ := min ((e - r) / 16) ((r' - top) / 8) with hη₁def
  have hη₁ : 0 < η₁ := lt_min (by linarith) (by linarith)
  set δ := min (min ((m₁ - a) / 4) (η₀ / 4))
      (min ((e - r) / 4) (min ((b - r') / 4) ((top - e) / 4)))
    with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hδ' : δ ≤ (m₁ - a) / 4 ∧ δ ≤ η₀ / 4 ∧ δ ≤ (e - r) / 4 ∧ δ ≤ (b - r') / 4 ∧
      δ ≤ (top - e) / 4 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hδ1, hδ2, hδ3, hδ4, hδ5⟩ := hδ'
  have hη₁' : η₁ ≤ (e - r) / 16 ∧ η₁ ≤ (r' - top) / 8 := ⟨min_le_left _ _, min_le_right _ _⟩
  obtain ⟨hη₁1, hη₁2⟩ := hη₁'
  obtain ⟨T₂, hmv₂, -, -, haway, hmove, hstrand₂, hcoupon₂, hleft₂, hrow⟩ :=
    hg.exists_straightened_move hφ hη₁ hstrand₁ hcoupon₁ hleft₁
  have hsame : ∀ a' b', b' < lo ∨ hi < a' → (spacePicture φ T₁).restrict (columnBox a' b') =
      (spacePicture φ T).restrict (columnBox a' b') := fun a' b' h' =>
    hmv₁.restrict_eq hφ.1.injective (disjoint_left.2 fun z hz hz' => by
      rcases h' with h' | h' <;> linarith [hz.2.2.1, hz.2.2.2, hz'.2.2.1, hz'.2.2.2])
  have hrows : ∀ {u : List (TangleEnd κ)} {a' b' : ℝ}, b' < r ∨ r' < a' → IsNestRow φ T u a' b' →
      IsNestRow φ T₂ u a' b' := fun {u a' b'} h' hu => hu.congr ((haway a' b' h').trans
    (hsame a' b' (h'.imp (fun h => h.trans hlo) fun h => hhi.trans h)))
  have hw₁ : IsWordPicture (slabPicture φ T₁ a b) w x.tgt top b := by
    rw [← isWordPicture_restrict_iff le_rfl le_rfl,
      slabPicture_restrict hφ hcoupon₁ (by linarith) le_rfl, slabPicture,
      hsame top b (.inr htr.1), ← slabPicture,
      ← slabPicture_restrict hφ h.coupon (by linarith) le_rfl,
      isWordPicture_restrict_iff le_rfl le_rfl]
    exact (hbot top ⟨htr.2.1, by linarith⟩).2
  have hx₁ : IsSlice (slabPicture φ T₁ a b) x (a + δ) e := by
    refine isSlice_of_restrict_eq (hmid (a + δ) e (by linarith) (by linarith) (by linarith)
      hre.2.2.le).2.1 ?_
    rw [slabPicture_restrict hφ hcoupon₁ (by linarith) (by linarith),
      slabPicture_restrict hφ h.coupon (by linarith) (by linarith), slabPicture,
      hsame _ e (.inl hre.2.1), slabPicture]
  refine ⟨T₂, e, δ, hδ, by linarith, by linarith, by linarith, ?_, hstrand₂, hcoupon₂, hleft₂,
    hrows (.inl (by linarith)) (hsrc ▸ hs₀.mono le_rfl (by linarith)),
    hrow _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    hrows (.inr (by linarith)) (ht₀.mono (by linarith) le_rfl), ?_, ?_⟩
  · have hsub : columnBox r r' ⊆ columnBox (a + δ) (b - δ) :=
      columnBox_subset (by linarith) (by linarith)
    exact (hmv₁.mono (hCr.trans hsub)).trans (hmv₂.mono hsub)
  · simpa using (hmove.mono (by linarith) (by linarith)).isSlice hx₁
  · refine (hrow e top (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)).isWordPicture_above hφ hcoupon₂ hpath ?_ (by linarith)
      (by linarith) (by linarith)
    simpa using (hmove.mono (by linarith) le_rfl).isWordPicture hw₁

end RibbonSkein.OtherBridge
