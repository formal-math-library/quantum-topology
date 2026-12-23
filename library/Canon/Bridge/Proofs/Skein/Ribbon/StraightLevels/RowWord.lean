import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.RowShift
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.ColumnWord
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.OrderedMove
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.SliceEnds

/-!
# Straightening a row seen by a word

The map that straightens a row keeps the heights and the order on horizontal lines, so it carries
what a clear column shows to slices of the same kinds, and moves nothing away from the slab of the
row.

## Main results

* `RibbonSkein.OtherBridge.IsGraphRow.exists_straightened_move`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle ManifoldOrientation)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding coord columnBox
  columnBox_subset IsFramedLeft IsVertical IsWordPicture flatCoupon eq_of_range_eq)
open Canon.Skein.RibbonExamples (Space)

universe u v w

section Pictures

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- A word shows vertical strands with its last ends just below the top. -/
theorem exists_top_vertical {w : List (SlicedTangle.Slice κ Coupon)} {s t : List (TangleEnd κ)}
    {a b : ℝ} (hw : SlicedTangle.IsPath s w t) (h : IsWordPicture P w s a b) (hab : a < b) :
    ∃ m ∈ Ico a b, ∀ b' ∈ Ioo m b, IsVertical (P.restrict {z | z 1 ∈ Icc b' b}) t b' b := by
  induction w generalizing s a with
  | nil =>
    obtain rfl : s = t := hw
    refine ⟨a, ⟨le_rfl, hab⟩, fun b' hb => ?_⟩
    have h' := Canon.Skein.IsVertical.restrict_slab h hb.1.le le_rfl
    rwa [RibbonPicture.restrict_restrict P (U := {z : Space | z 1 ∈ Icc a b})
      fun z hz => ⟨hb.1.le.trans hz.1, hz.2⟩] at h'
  | cons x w ih =>
    obtain ⟨c, hc, -, hrest⟩ := h
    obtain ⟨m, hm, hm'⟩ := ih hw.2 hrest hc.2
    exact ⟨m, ⟨hc.1.le.trans hm.1, hm.2⟩, hm'⟩

/-- A coupon of a word picture that meets the slab lies strictly between its ends. -/
theorem coupon_height_mem_of_isWordPicture {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} {a b : ℝ} (h : IsWordPicture P w s a b)
    {K : (Icc (0 : ℝ × ℝ) 1 → Space) × Canon.CouponLabel κ Coupon} (hK : K ∈ P.coupons)
    {p₀ : Icc (0 : ℝ × ℝ) 1} (hp₀ : K.1 p₀ 1 ∈ Icc a b) (p : Icc (0 : ℝ × ℝ) 1) :
    K.1 p 1 ∈ Ioo a b := by
  induction w generalizing s a with
  | nil => exact (h.1.le (show K ∈ (P.restrict {z | z 1 ∈ Icc a b}).coupons from
      ⟨hK, p₀, hp₀⟩)).elim
  | cons x w ih =>
    obtain ⟨m, hm, ⟨l, r, -, -, -, hwall, hl, he, hr⟩, hw⟩ := h
    by_cases hlow : K.1 p₀ 1 ≤ m
    swap
    · exact Ioo_subset_Ioo_left hm.1.le (ih hw ⟨(not_le.1 hlow).le, hp₀.2⟩)
    have hy : K.1 p₀ 1 ∈ Icc a m := ⟨hp₀.1, hlow⟩
    obtain ⟨h₁, h₂⟩ := hwall _ (.inr (mem_iUnion₂.2 ⟨K, hK, mem_range_self p₀⟩)) hy
    rcases h₁.lt_or_gt with h₁ | h₁
    · exact (hl.1.le (show K ∈ (P.restrict {v | v 1 ∈ Icc a m ∧ v 0 < l (v 1)}).coupons from
        ⟨hK, p₀, hy, h₁⟩)).elim
    rcases h₂.lt_or_gt with h₂ | h₂
    swap
    · exact (hr.1.le (show K ∈ (P.restrict {v | v 1 ∈ Icc a m ∧ r (v 1) < v 0}).coupons from
        ⟨hK, p₀, hy, h₂⟩)).elim
    have hmem : K ∈ (P.restrict
        {v | v 1 ∈ Icc a m ∧ l (v 1) < v 0 ∧ v 0 < r (v 1)}).coupons := ⟨hK, p₀, hy, h₁, h₂⟩
    cases hg : x.gen with
    | coupon box =>
      rw [hg] at he
      obtain ⟨c, rw', k, -, -, hk, hac, hcm, hQ, -⟩ := he
      obtain rfl := hQ.subset hmem
      obtain ⟨⟨-, hp1⟩, -, hp2⟩ := p.2
      simp only [Prod.snd_zero, Prod.snd_one] at hp1 hp2
      simp only [flatCoupon, mem_Ioo]
      simp
      constructor <;> nlinarith [mul_nonneg hk.le hp1, mul_le_mul_of_nonneg_left hp2 hk.le, hm.2]
    | _ => rw [hg] at he; exact (he.1.le hmem).elim

end Pictures

/-- A shear of a row does alike on a line along the depth, and keeps its order. -/
theorem rowShear_eq_of_eq {n : ℕ} (g : Fin n → ℝ → Space) (lo hi η : ℝ) {q q' : Space}
    (h0 : q 0 = q' 0) (h1 : q 1 = q' 1) :
    rowShear g lo hi η q 0 = rowShear g lo hi η q' 0 ∧
      (q 2 < q' 2 → rowShear g lo hi η q 2 < rowShear g lo hi η q' 2) := by
  cases n with
  | zero => exact ⟨h0, id⟩
  | succ n => simp [rowShear, shearMap, h0, h1]

section Moves

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
  {B C : Set Space}

/-- A positive embedding carries distinct decorated points to distinct ones. -/
theorem mapPoint_injective (hφ : IsPositiveEmbedding o φ) :
    Injective (mapPoint φ : RibbonPoint κ (𝓡 3) Space → RibbonPoint κ I M) := by
  have key : Injective (tangentMap (𝓡 3) I φ) := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    obtain rfl : x = y := hφ.1.injective (congrArg Bundle.TotalSpace.proj h)
    have := (hφ.bijective_mfderiv x).1 (congrArg (fun b : TangentBundle I M => (b.2 : E)) h)
    exact congrArg _ this
  rintro ⟨f, v, k⟩ ⟨f', v', k'⟩ h
  simp only [mapPoint, Prod.mk.injEq] at h
  obtain rfl : f = f' := key h.1
  obtain rfl : v = v' := key h.2.1
  exact congrArg _ (congrArg _ h.2.2)

omit [FiniteDimensional ℝ E] in
/-- Away from the region of a move the graph shows the same points with the same decorations. -/
theorem IsMovedIn.mem_ribbons_iff (h : IsMovedIn φ C T T') (hφ : Injective φ)
    {d : RibbonPoint κ (𝓡 3) Space} (hd : d.framed.proj ∉ C) :
    d ∈ (spacePicture φ T').ribbons ↔ d ∈ (spacePicture φ T).ribbons := by
  have hm : (mapPoint φ d : RibbonPoint κ I M).framed.proj ∈ (φ '' C)ᶜ :=
    fun ⟨q, hq, he⟩ => hd (hφ he ▸ hq)
  have := Set.ext_iff.1 (congrArg Prod.fst h.2) (mapPoint φ d)
  exact ⟨fun hd' => (this.1 ⟨hd', hm⟩).1, fun hd' => (this.2 ⟨hd', hm⟩).1⟩

omit [FiniteDimensional ℝ E] in
/-- A coupon outside the region of a move has not moved; when the moved graph shows no coupon in
the region all its coupons are old ones. -/
theorem IsMovedIn.exists_coupon_eq (h : IsMovedIn φ C T T')
    (hnone : ((spacePicture φ T').restrict C).coupons = ∅) (c : Fin T'.1.numCoupons) :
    ∃ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T'.1.coupon c p = T.1.coupon k p := by
  by_cases hp : ∃ p : Icc (0 : ℝ × ℝ) 1, T'.1.coupon c p ∉ φ '' C
  · obtain ⟨⟨k, hk⟩, -⟩ := (Set.ext_iff.1 (congrArg Prod.snd h.2)
      (fun r : Icc (0 : ℝ × ℝ) 1 => T'.1.coupon c r, T'.1.label c)).1 ⟨⟨c, rfl⟩, hp⟩
    exact ⟨k, fun p hp => (congrFun (congrArg Prod.fst hk) ⟨p, hp⟩).symm⟩
  · push Not at hp
    choose f hf hfe using hp
    exact absurd (show (f, T'.1.label c) ∈ ((spacePicture φ T').restrict C).coupons from
      ⟨⟨c, Prod.ext (funext fun r => (hfe r).symm) rfl⟩, ⟨0, le_rfl, zero_le_one⟩, hf _⟩)
      (hnone ▸ notMem_empty _)

/-- A row away from the region of a move is a row of the moved graph. -/
theorem IsGraphRow.of_moved {n : ℕ} {g : Fin n → ℝ → Space} {e : Fin n → TangleEnd κ}
    {lo hi : ℝ} (h : IsGraphRow φ T g e lo hi) (hm : IsMovedIn φ C T T')
    (hφ : IsPositiveEmbedding o φ) (hdisj : Disjoint (columnBox lo hi) C)
    (hnone : ((spacePicture φ T').restrict C).coupons = ∅) : IsGraphRow φ T' g e lo hi := by
  have hout : ∀ {q}, q ∈ columnBox lo hi → q ∉ C := fun hq => disjoint_left.1 hdisj hq
  refine ⟨h.contDiff, h.height, h.strictMono, h.inside, ?_, ?_, fun d hd k y hy he => ?_⟩
  · rw [← h.cover, ← ribbonSet_spacePicture hφ, ← ribbonSet_spacePicture hφ]
    ext q
    refine and_congr_left fun hq => ⟨?_, ?_⟩ <;> rintro ⟨d, hd, rfl⟩ <;> refine ⟨d, ?_, rfl⟩
    exacts [(hm.mem_ribbons_iff hφ.1.injective (hout hq)).1 hd,
      (hm.mem_ribbons_iff hφ.1.injective (hout hq)).2 hd]
  · refine disjoint_left.2 fun q hq hq' => disjoint_left.1 h.coupons ?_ hq'
    obtain ⟨c, p, hp, he⟩ := mem_iUnion.1 hq
    obtain ⟨k, hk⟩ := hm.exists_coupon_eq hnone c
    exact mem_iUnion.2 ⟨k, p, hp, (hk p hp).symm.trans he⟩
  · refine h.direction d ((hm.mem_ribbons_iff hφ.1.injective (hout ?_)).1 hd) k y hy he
    rw [he]
    exact (h.cover.superset (mem_iUnion.2 ⟨k, y, hy, rfl⟩)).2

/-- Graphs equal outside the image of a region and alike in its part outside a second region are
equal outside the image of the second. -/
theorem restrict_compl_congr (hφ : IsPositiveEmbedding o φ)
    (hout : (RibbonPicture.ofGraph T'.1).restrict (φ '' C)ᶜ =
      (RibbonPicture.ofGraph T.1).restrict (φ '' C)ᶜ)
    (hin : (spacePicture φ T').restrict (C \ B) = (spacePicture φ T).restrict (C \ B)) :
    (RibbonPicture.ofGraph T'.1).restrict (φ '' B)ᶜ =
      (RibbonPicture.ofGraph T.1).restrict (φ '' B)ᶜ := by
  have key : ∀ {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M},
      (RibbonPicture.ofGraph T'.1).restrict (φ '' C)ᶜ =
        (RibbonPicture.ofGraph T.1).restrict (φ '' C)ᶜ →
      (spacePicture φ T').restrict (C \ B) = (spacePicture φ T).restrict (C \ B) →
      ((RibbonPicture.ofGraph T'.1).restrict (φ '' B)ᶜ).ribbons ⊆
          ((RibbonPicture.ofGraph T.1).restrict (φ '' B)ᶜ).ribbons ∧
        ((RibbonPicture.ofGraph T'.1).restrict (φ '' B)ᶜ).coupons ⊆
          ((RibbonPicture.ofGraph T.1).restrict (φ '' B)ᶜ).coupons := by
    intro T T' hout hin
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · by_cases hdC : d.framed.proj ∈ φ '' C
      · obtain ⟨q, hq, he⟩ := hdC
        have hdir : d.direction.proj = d.framed.proj := RibbonPicture.direction_proj T'.1 d hd.1
        obtain ⟨n, hn⟩ := (hφ.bijective_mfderiv q).2 (d.framed.2 : E)
        obtain ⟨v, hv⟩ := (hφ.bijective_mfderiv q).2 (d.direction.2 : E)
        have e : (mapPoint φ (⟨q, n⟩, ⟨q, v⟩, d.colour) : RibbonPoint κ I M) = d :=
          Prod.ext (Bundle.TotalSpace.ext he (heq_of_eq hn))
            (Prod.ext (Bundle.TotalSpace.ext (he.trans hdir.symm) (heq_of_eq hv)) rfl)
        have hqB : q ∉ B := fun hB => hd.2 (he ▸ mem_image_of_mem φ hB)
        have := ((Set.ext_iff.1 (congrArg Prod.fst hin) (⟨q, n⟩, ⟨q, v⟩, d.colour)).1
          ⟨show _ ∈ (RibbonPicture.ofGraph T'.1).ribbons from e.symm ▸ hd.1, hq, hqB⟩).1
        exact ⟨e ▸ this, hd.2⟩
      · exact ⟨((Set.ext_iff.1 (congrArg Prod.fst hout) d).1 ⟨hd.1, hdC⟩).1, hd.2⟩
    · by_cases hcC : ∃ p, c.1 p ∉ φ '' C
      · exact ⟨((Set.ext_iff.1 (congrArg Prod.snd hout) c).1 ⟨hc.1, hcC⟩).1, hc.2⟩
      · push Not at hcC
        choose f hf hfe using hcC
        obtain ⟨p, hp⟩ := hc.2
        have e : (φ ∘ f, c.2) = c := Prod.ext (funext hfe) rfl
        have := ((Set.ext_iff.1 (congrArg Prod.snd hin) (f, c.2)).1
          ⟨show (φ ∘ f, c.2) ∈ (RibbonPicture.ofGraph T'.1).coupons from e.symm ▸ hc.1, p, hf p,
            fun hB => hp (hfe p ▸ mem_image_of_mem φ hB)⟩).1
        exact ⟨e ▸ this, hc.2⟩
  exact Prod.ext ((key hout hin).1.antisymm (key hout.symm hin.symm).1)
    ((key hout hin).2.antisymm (key hout.symm hin.symm).2)

omit [FiniteDimensional ℝ E] in
/-- The points of a row at one of its heights are those of the strands there in the column. -/
theorem IsGraphRow.range_eq {n : ℕ} {g : Fin n → ℝ → Space} {e : Fin n → TangleEnd κ}
    {lo hi y : ℝ} (h : IsGraphRow φ T g e lo hi) (hy : y ∈ Icc lo hi) :
    range (fun k => g k y) = strandSet φ T ∩ columnBox y y := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨h1, h2⟩ := h.cover.superset (mem_iUnion.2 ⟨k, y, hy, rfl⟩)
    exact ⟨h1, h2.1, h2.2.1, by simp [h.height k y]⟩
  · rintro ⟨hz, hz'⟩
    obtain rfl : z 1 = y := le_antisymm hz'.2.2.2 hz'.2.2.1
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 (h.cover.subset ⟨hz, hz'.1, hz'.2.1, hy⟩)
    exact ⟨k, by rw [h.height k u]⟩

omit [FiniteDimensional ℝ E] in
/-- Rows on the same points at a height are the same there. -/
theorem IsGraphRow.eq_of_level {n : ℕ} {g g' : Fin n → ℝ → Space} {e e' : Fin n → TangleEnd κ}
    {lo hi lo' hi' y : ℝ} (h : IsGraphRow φ T g e lo hi) (h' : IsGraphRow φ T' g' e' lo' hi')
    (hy : y ∈ Icc lo hi) (hy' : y ∈ Icc lo' hi')
    (hset : strandSet φ T ∩ columnBox y y = strandSet φ T' ∩ columnBox y y) (k : Fin n) :
    g k y = g' k y :=
  congrFun (eq_of_range_eq (h.strictMono y hy) (h'.strictMono y hy')
    (by rw [h.range_eq hy, hset, h'.range_eq hy'])) k

/-- **Straightening a row in a clear column.** The straightening keeps the heights and the order
in the column, so the slices and words shown there, and the graph is then straight where the row
is and in the column. -/
theorem IsGraphRow.exists_straightened_move [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {s : List (TangleEnd κ)} {g : Fin s.length → ℝ → Space} {lo hi η a b : ℝ}
    (hη : 0 < η) (h : IsGraphRow φ T g s.get lo hi)
    (hstrand : ∀ q ∈ strandSet φ T, q ∈ columnBox a b → |q 0| < 1 ∧ |q 2| < 1)
    (hcoupon : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b})
    (hleft : ∀ d ∈ (slabPicture φ T a b).ribbons, IsFramedLeft d) :
    ∃ T', IsMovedIn φ (columnBox lo hi) T T' ∧
      (∀ a' b', (spacePicture φ T').restrict (columnBox a' b') =
        (movePoint (rowShear g lo hi η) '' ((spacePicture φ T).restrict (columnBox a' b')).ribbons,
          ((spacePicture φ T).restrict (columnBox a' b')).coupons)) ∧
      ((spacePicture φ T').restrict (columnBox lo hi)).coupons = ∅ ∧
      (∀ a' b', b' < lo ∨ hi < a' → (spacePicture φ T').restrict (columnBox a' b') =
        (spacePicture φ T).restrict (columnBox a' b')) ∧
      IsOrderedMove (rowShear g lo hi η) (OrderIso.refl ℝ) (slabPicture φ T a b)
        (slabPicture φ T' a b) a b ∧
      (∀ q ∈ strandSet φ T', q ∈ columnBox a b → |q 0| < 1 ∧ |q 2| < 1) ∧
      (∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T'.1.coupon c p ∈ φ '' columnBox a b) →
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
          T'.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b}) ∧
      (∀ d ∈ (slabPicture φ T' a b).ribbons, IsFramedLeft d) ∧
      ∀ a' b', a ≤ a' → lo + 4 * η ≤ a' → a' < b' → b' ≤ hi - 4 * η → b' ≤ b →
        IsNestRow φ T' s a' b' := by
  obtain ⟨hF, hF1, hFout, hFmono, hFd, T', hmov, heq, hrow⟩ := h.exists_straightened hφ hη
  obtain ⟨hG, hGm, hGi, hGy, hend⟩ := h.straightTarget_spec hη
  obtain ⟨-, -, -, -, -, hFg, -⟩ := rowShear_spec hφ hη h hG hGm hGi hGy hend
  set F := rowShear g lo hi η
  have hnone₀ : ((spacePicture φ T).restrict (columnBox lo hi)).coupons = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro c ⟨⟨i, hi⟩, p, hp⟩
    exact disjoint_left.1 h.coupons (mem_iUnion.2 ⟨i, p.1, p.2,
      (congrFun (congrArg Prod.fst hi) p :)⟩) hp
  have hnone : ((spacePicture φ T').restrict (columnBox lo hi)).coupons = ∅ := by
    rw [heq]; exact hnone₀
  have hdir : ∀ d ∈ (spacePicture φ T).ribbons, d.direction.proj = d.framed.proj :=
    fun d hd => direction_proj_of_mem_ribbons hφ.1.injective hd
  have hpos : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj ∈ columnBox a b → 0 < planeDet d :=
    fun d hd hm => isFramedLeft_flattenPoint.1 (hleft _ ⟨d, ⟨hd, hm⟩, rfl⟩)
  have haway : ∀ a' b', b' < lo ∨ hi < a' → (spacePicture φ T').restrict (columnBox a' b') =
      (spacePicture φ T).restrict (columnBox a' b') := fun a' b' hab => by
    rw [heq]
    refine Prod.ext ((image_congr fun d hd => ?_).trans (image_id _)) rfl
    rw [movePoint_congr (g := id) ?_ (hdir d hd.1), movePoint_id]
    · rfl
    have hd1 : d.framed.proj 1 ∈ {y : ℝ | y < lo ∨ hi < y} :=
      hab.imp (fun h => hd.2.2.2.2.trans_lt h) fun h => h.trans_le hd.2.2.2.1
    filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto _).eventually
      (((isOpen_gt' lo).union (isOpen_lt' hi)).mem_nhds hd1)] with z hz
    exact hFout z fun hz' => hz.elim (fun h => (h.trans hz'.1).false)
      fun h => (hz'.2.trans h).false
  have hfix : ∀ c ∈ ((spacePicture φ T).restrict (columnBox a b)).coupons, ∀ p,
      F (c.1 p) = c.1 p := by
    rintro c ⟨hc, p₀, hp₀⟩ p
    obtain ⟨i, hi'⟩ := hc
    have hi'' : ∀ p : Icc (0 : ℝ × ℝ) 1, T.1.coupon i p = φ (c.1 p) := fun p =>
      congrFun (congrArg Prod.fst hi') p
    obtain ⟨z, hz, hze⟩ := hcoupon i ⟨p₀, p₀.2, hi'' p₀ ▸ ⟨_, hp₀, rfl⟩⟩ p p.2
    obtain rfl := hφ.1.injective (hze.trans (hi'' p))
    exact hFout _ fun hy => disjoint_left.1 h.coupons (mem_iUnion.2 ⟨i, p, p.2, hi'' p⟩)
      ⟨hz.1.le, hz.2.1.le, Ioo_subset_Icc_self hy⟩
  have hself : ∀ T₀ : ClosedEmbeddedRibbonGraph κ Coupon I M,
      (slabPicture φ T₀ a b).restrict {z | z 1 ∈ Icc a b} = slabPicture φ T₀ a b := fun T₀ =>
    Prod.ext (sep_eq_self_iff_mem_true.2 (by rintro _ ⟨d, hd, rfl⟩; exact hd.2.2.2))
      (sep_eq_self_iff_mem_true.2 fun c hc => hc.2.imp fun _ hp => hp.2.2)
  have hleft' : ∀ d ∈ (slabPicture φ T' a b).ribbons, IsFramedLeft d := by
    rintro _ ⟨d, hd, rfl⟩
    rw [heq] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    exact isFramedLeft_flattenPoint.2
      ((coord_one_planeDet_movePoint (hdir _ hd₀.1) (hFd _)).2.2 (hpos _ hd₀.1 hd₀.2))
  have hmove : IsOrderedMove F (OrderIso.refl ℝ) (slabPicture φ T a b) (slabPicture φ T' a b)
      a b := by
    refine ⟨hF.continuous, fun z _ => hF1 z, fun z _ z' _ => hFmono z z',
      fun z _ z' _ h1 h0 => rowShear_eq_of_eq g lo hi η h0 h1, ?_, ?_, ?_, ?_⟩ <;>
      simp only [OrderIso.refl_apply, hself]
    · rw [slabPicture, slabPicture, ribbonSet_flatten, ribbonSet_flatten, heq]
      simp only [RibbonPicture.ribbonSet, RibbonPicture.ribbons, image_image]
      rfl
    · intro d hd
      refine ⟨hleft' d hd, ?_⟩
      obtain ⟨d₁, hd₁, rfl⟩ := hd
      rw [heq] at hd₁
      obtain ⟨d₀, hd₀, rfl⟩ := hd₁
      have e := (coord_one_planeDet_movePoint (hdir _ hd₀.1) (hFd d₀.framed.proj)).1
      exact ⟨_, ⟨d₀, hd₀, rfl⟩, rfl, rfl, by
        constructor <;> intro hh <;> simpa [flattenPoint, e] using hh, by
        constructor <;> intro hh <;> simpa [flattenPoint, e] using hh⟩
    · show ((spacePicture φ T').restrict (columnBox a b)).coupons = _
      rw [heq]
      exact ((image_congr (g := id) (f := fun c : (Icc (0 : ℝ × ℝ) 1 → Space) ×
        Canon.CouponLabel κ Coupon => (F ∘ c.1, c.2)) fun c hc =>
        Prod.ext (funext (hfix c hc)) rfl).trans (image_id _)).symm
    · intro c r k l hr hk hc
      exact ⟨c, r, k, hr, hk, fun p => hfix _ hc p⟩
  refine ⟨T', hmov, heq, hnone, haway, hmove, fun q hq hm => ?_, fun c ⟨p, hp, hm⟩ => ?_, hleft',
    fun a' b' h1 h2 h3 h4 h5 => hrow a' b' (by linarith) h3 (by linarith)
      (fun k y hy => straightTarget_eq hη k (.inr ⟨h2.trans hy.1, hy.2.trans h4⟩))
      fun d hd hm => hpos d hd (columnBox_subset h1 h5 hm)⟩
  · rw [← ribbonSet_spacePicture hφ] at hq
    obtain ⟨d, hd, rfl⟩ := hq
    have hd' : d ∈ ((spacePicture φ T').restrict (columnBox a b)).ribbons := ⟨hd, hm⟩
    rw [heq] at hd'
    obtain ⟨d₀, ⟨hd₀, hm₀⟩, rfl⟩ := hd'
    have hz : d₀.framed.proj ∈ strandSet φ T :=
      (ribbonSet_spacePicture hφ).subset ⟨d₀, hd₀, rfl⟩
    show |F d₀.framed.proj 0| < 1 ∧ |F d₀.framed.proj 2| < 1
    by_cases hy : d₀.framed.proj 1 ∈ Ioo lo hi
    · obtain ⟨k, y, hy', he⟩ := mem_iUnion.1
        (h.cover.subset ⟨hz, hm₀.1, hm₀.2.1, Ioo_subset_Icc_self hy⟩)
      rw [← he, hFg k y hy']
      exact hGi k y hy'
    · rw [hFout _ hy]
      exact hstrand _ hz hm₀
  · obtain ⟨k, hk⟩ := hmov.exists_coupon_eq hnone c
    intro p' hp'
    rw [hk p' hp']
    exact hcoupon k ⟨p, hp, hk p hp ▸ hm⟩ p' hp'

end Moves

end RibbonSkein.OtherBridge
