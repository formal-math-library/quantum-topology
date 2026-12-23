import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.Split
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.HeightMove
import Canon.Bridge.Proofs.Skein.Ribbon.HeightMaps

/-!
# The first slice at its place

Once the graph is straight between the first slice and the rest, a change of the heights that is
affine on the two bands with coupons puts the slice between the middle height and three quarters of
the column, straight below it, with a clear column of the rest above it.

## Main results

* `RibbonSkein.OtherBridge.IsColumnWord.exists_placed`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle ManifoldOrientation)
open Canon.Skein (RibbonPicture IsPositiveEmbedding IsWordPicture columnBox columnBox_subset
  flatCoupon heightChange)
open Canon.Skein.RibbonExamples (Space)

universe u v w

/-- **Two bands to two bands.** An increasing change of the heights that is affine on two bands,
carries them to two given ones and is the identity near and beyond two faces. -/
theorem exists_two_band_height {a u₀ u₁ v₀ v₁ b p₀ p₁ q₀ q₁ : ℝ} (hu : a < u₀ ∧ u₀ < u₁)
    (huv : u₁ < v₀) (hv : v₀ < v₁ ∧ v₁ < b) (hp : a < p₀ ∧ p₀ < p₁) (hpq : p₁ < q₀)
    (hq : q₀ < q₁ ∧ q₁ < b) :
    ∃ (g : ℝ → ℝ) (η : ℝ), ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ 0 < η ∧ a + η < u₀ ∧
      v₁ < b - η ∧ (∀ t ≤ a + η, g t = t) ∧ (∀ t, b - η ≤ t → g t = t) ∧
      (∀ t ∈ Icc u₀ u₁, g t = p₀ + (p₁ - p₀) / (u₁ - u₀) * (t - u₀)) ∧
      ∀ t ∈ Icc v₀ v₁, g t = q₀ + (q₁ - q₀) / (v₁ - v₀) * (t - v₀) := by
  set η := min (min (u₀ - a) (p₀ - a)) (min (b - v₁) (b - q₁)) / 2 with hη
  have h0 : 0 < min (min (u₀ - a) (p₀ - a)) (min (b - v₁) (b - q₁)) :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have hmins := And.intro (min_le_left (min (u₀ - a) (p₀ - a)) (min (b - v₁) (b - q₁)))
    (min_le_right (min (u₀ - a) (p₀ - a)) (min (b - v₁) (b - q₁)))
  have h1 := And.intro (min_le_left (u₀ - a) (p₀ - a)) (min_le_right (u₀ - a) (p₀ - a))
  have h2 := And.intro (min_le_left (b - v₁) (b - q₁)) (min_le_right (b - v₁) (b - q₁))
  have hline : ∀ (c d β : ℝ), 0 < β → ContDiff ℝ ∞ (fun t : ℝ => d + β * (t - c)) ∧
      ∀ t, 0 < deriv (fun t : ℝ => d + β * (t - c)) t := fun c d β hβ => by
    refine ⟨by fun_prop, fun t => ?_⟩
    rw [(show HasDerivAt (fun t : ℝ => d + β * (t - c)) (β * 1) t from
      (((hasDerivAt_id t).sub_const c).const_mul β).const_add d).deriv, mul_one]
    exact hβ
  set β := (p₁ - p₀) / (u₁ - u₀)
  set β' := (q₁ - q₀) / (v₁ - v₀)
  obtain ⟨hl, hl'⟩ := hline u₀ p₀ β (div_pos (sub_pos.2 hp.2) (sub_pos.2 hu.2))
  obtain ⟨hm, hm'⟩ := hline v₀ q₀ β' (div_pos (sub_pos.2 hq.1) (sub_pos.2 hv.1))
  have hβu : p₀ + β * (u₁ - u₀) = p₁ := by
    rw [div_mul_cancel₀ _ (sub_pos.2 hu.2).ne']; ring
  have hβv : q₀ + β' * (v₁ - v₀) = q₁ := by
    rw [div_mul_cancel₀ _ (sub_pos.2 hv.1).ne']; ring
  obtain ⟨g₁, hg₁, hg₁', e₁, e₁'⟩ := exists_deriv_pos_glue (t₀ := a + η) (t₁ := u₀) (by linarith)
    contDiff_id (by simp) hl hl' (by simp; linarith)
  obtain ⟨g₂, hg₂, hg₂', e₂, e₂'⟩ := exists_deriv_pos_glue huv hg₁ hg₁' hm hm'
    (by rw [e₁' (mem_Ici.2 hu.2.le)]; simp; linarith)
  obtain ⟨g, hg, hg', e₃, e₃'⟩ := exists_deriv_pos_glue (t₀ := v₁) (t₁ := b - η) (by linarith)
    hg₂ hg₂' contDiff_id (by simp) (by rw [e₂' (mem_Ici.2 hv.1.le)]; simp; linarith)
  refine ⟨g, η, hg, hg', half_pos h0, by linarith, by linarith, fun t ht => ?_,
    fun t ht => e₃' (mem_Ici.2 ht), fun t ht => ?_, fun t ht => ?_⟩
  · rw [e₃ (mem_Iic.2 (by linarith)), e₂ (mem_Iic.2 (by linarith)), e₁ (mem_Iic.2 ht), id_eq]
  · rw [e₃ (mem_Iic.2 (by linarith [ht.2])), e₂ (mem_Iic.2 ht.2), e₁' (mem_Ici.2 ht.1)]
  · rw [e₃ (mem_Iic.2 ht.2), e₂' (mem_Ici.2 ht.1)]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- **Placing the first slice.** -/
theorem IsColumnWord.exists_placed [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {x : SlicedTangle.Slice κ Coupon} {w : List (SlicedTangle.Slice κ Coupon)}
    {s t : List (TangleEnd κ)} {a b : ℝ} (h : IsColumnWord φ T (x :: w) s t a b) :
    ∃ (T' : ClosedEmbeddedRibbonGraph κ Coupon I M) (η : ℝ), 0 < η ∧
      IsMovedIn φ (columnBox (a + η) (b - η)) T T' ∧ IsNestRow φ T' x.src a ((a + b) / 2) ∧
      IsStraightSlice φ T' x ((a + b) / 2) ((a + 3 * b) / 4) ∧
      IsColumnWord φ T' w x.tgt t ((a + 3 * b) / 4) b := by
  obtain ⟨hsrc, hpath⟩ := h.isPath
  obtain ⟨T₂, e, δ, hδ, hδ4, hae, heb, hmv₂, hstrand, hcoupon, hleft, hrs, hre, hrt, hx, hw⟩ :=
    h.exists_split hφ
  set mid := (a + b) / 2 with hmid
  set q3 := (a + 3 * b) / 4 with hq3
  obtain ⟨g, η, hg, hg', hη, hηu, hηv, hlow, hhigh, hb₁, hb₂⟩ :=
    exists_two_band_height (a := a) (u₀ := a + δ) (u₁ := e) (v₀ := e + δ) (v₁ := b - 2 * δ)
      (b := b) (p₀ := mid) (p₁ := q3) (q₀ := (2 * q3 + b) / 3) (q₁ := (q3 + 2 * b) / 3)
      ⟨by linarith, by linarith⟩ (by linarith) ⟨heb, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith) ⟨by linarith, by linarith⟩
  have hgu : g (a + δ) = mid := by rw [hb₁ _ ⟨le_rfl, by linarith⟩]; ring
  have hge : g e = q3 := by
    rw [hb₁ e ⟨by linarith, le_rfl⟩, div_mul_cancel₀ _ (sub_pos.2 (by linarith : a + δ < e)).ne']
    ring
  have hga : g a = a := hlow a (by linarith)
  have hgb : g b = b := hhigh b (by linarith)
  have hm : StrictMono g := strictMono_of_deriv_pos hg'
  -- coupons lie in the two bands
  have hflat : ∀ (c : Space) (r k : ℝ) (l : Canon.CouponLabel κ Coupon), 0 < r → 0 < k →
      ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r k p), l) ∈ (slabPicture φ T₂ a b).coupons →
      ∀ y ∈ Icc (c 1) (c 1 + k), g y = g (c 1) + (y - c 1) * ((g (c 1 + k) - g (c 1)) / k) := by
    rintro c r k l - hk ⟨hc, p₀, hp₀⟩
    obtain ⟨i, hi⟩ := id hc
    have hi' : ∀ p : Icc (0 : ℝ × ℝ) 1, T₂.1.coupon i p = φ (flatCoupon c r k p) := fun p =>
      congrFun (congrArg Prod.fst hi) p
    have hpts : ∀ p : Icc (0 : ℝ × ℝ) 1, flatCoupon c r k p ∈
        {z : Space | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b} := fun p => by
      obtain ⟨z, hz, he⟩ := hcoupon i ⟨p₀, p₀.2, hi' p₀ ▸ ⟨_, hp₀, rfl⟩⟩ p p.2
      rwa [← hφ.1.injective (he.trans (hi' p))]
    have hin := fun p => (And.intro (hpts p).1.le (hpts p).2.1.le)
    have hca : a < c 1 := by
      simpa [flatCoupon] using (hpts ⟨((0 : ℝ), (0 : ℝ)), le_rfl, zero_le_one⟩).2.2.1
    have hcb : c 1 + k < b := by
      simpa [flatCoupon] using (hpts ⟨((0 : ℝ), (1 : ℝ)), by simp [Prod.le_def]⟩).2.2.2
    have h₁ : a + 2 * δ < c 1 := (hrs.flatCoupon_side hk hc hin (by linarith)).resolve_left
      (by linarith)
    have h₂ : c 1 + k < b - 2 * δ := (hrt.flatCoupon_side hk hc hin (by linarith)).resolve_right
      (by linarith)
    intro y hy
    rcases hre.flatCoupon_side hk hc hin (by linarith) with h₃ | h₃
    · rw [hb₁ y ⟨by linarith [hy.1], by linarith [hy.2]⟩, hb₁ (c 1) ⟨by linarith, by linarith⟩,
        hb₁ (c 1 + k) ⟨by linarith, by linarith⟩]
      field_simp
      ring
    · rw [hb₂ y ⟨by linarith [hy.1], by linarith [hy.2]⟩, hb₂ (c 1) ⟨by linarith, by linarith⟩,
        hb₂ (c 1 + k) ⟨by linarith, by linarith⟩]
      field_simp
      ring
  obtain ⟨h', T₃, hh, hmv₃, hmove, hstrand₃, hcoupon₃, hkeep, hrows⟩ :=
    exists_height_move hφ T₂ (a₁ := a + η) (b₁ := b - η) (by linarith) (by linarith) hg hg' hlow
      hhigh hstrand hcoupon hleft hflat
  have hleft₃ : ∀ d ∈ (slabPicture φ T₃ a b).ribbons, Canon.Skein.IsFramedLeft d := fun d hd => by
    refine (hmove.agree d ⟨hd, ?_⟩).1
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    show d₀.framed.proj 1 ∈ Icc (h' a) (h' b)
    rw [hh, hga, hgb]
    exact hd₀.2.2.2
  -- the outer slabs keep their pictures
  set ζ := min (η / 2) δ
  have hζ : 0 < ζ ∧ ζ ≤ η / 2 ∧ ζ ≤ δ :=
    ⟨lt_min (half_pos hη) hδ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨hζ0, hζη, hζδ⟩ := hζ
  have hk₁ := hkeep a (a + ζ) le_rfl (by linarith) (.inl (by linarith)) fun c hc p =>
    (hrs.mono le_rfl (by linarith)).coupon_notMem hc p
  have hk₂ := hkeep (b - ζ) b (by linarith) le_rfl (.inr (by linarith)) fun c hc p =>
    (hrt.mono (by linarith) le_rfl).coupon_notMem hc p
  have hsides : ∀ z ∈ columnBox a b \ columnBox (a + ζ) (b - ζ),
      z ∈ columnBox a (a + ζ) ∨ z ∈ columnBox (b - ζ) b := fun z hz => by
    rcases not_and_or.1 fun hy => hz.2 ⟨hz.1.1, hz.1.2.1, hy⟩ with hy | hy
    · exact .inl ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, by linarith⟩
    · exact .inr ⟨hz.1.1, hz.1.2.1, by linarith, hz.1.2.2.2⟩
  have hmv : IsMovedIn φ (columnBox (a + ζ) (b - ζ)) T₂ T₃ := by
    refine ⟨hmv₃.1, restrict_compl_congr hφ hmv₃.2 (Prod.ext (Set.ext fun d => ?_)
      (Set.ext fun c => ?_))⟩
    · refine and_congr_left fun hd => ?_
      rcases hsides _ hd with hd' | hd'
      · exact ⟨fun h => ((Set.ext_iff.1 (congrArg Prod.fst hk₁) d).1 ⟨h, hd'⟩).1,
          fun h => ((Set.ext_iff.1 (congrArg Prod.fst hk₁) d).2 ⟨h, hd'⟩).1⟩
      · exact ⟨fun h => ((Set.ext_iff.1 (congrArg Prod.fst hk₂) d).1 ⟨h, hd'⟩).1,
          fun h => ((Set.ext_iff.1 (congrArg Prod.fst hk₂) d).2 ⟨h, hd'⟩).1⟩
    · refine and_congr_left fun ⟨p, hp⟩ => ?_
      rcases hsides _ hp with hp' | hp'
      · exact ⟨fun h => ((Set.ext_iff.1 (congrArg Prod.snd hk₁) c).1 ⟨h, p, hp'⟩).1,
          fun h => ((Set.ext_iff.1 (congrArg Prod.snd hk₁) c).2 ⟨h, p, hp'⟩).1⟩
      · exact ⟨fun h => ((Set.ext_iff.1 (congrArg Prod.snd hk₂) c).1 ⟨h, p, hp'⟩).1,
          fun h => ((Set.ext_iff.1 (congrArg Prod.snd hk₂) c).2 ⟨h, p, hp'⟩).1⟩
  have hrow : ∀ {u : List (TangleEnd κ)} {a' b' : ℝ}, IsNestRow φ T₂ u a' b' → a ≤ a' → a' ≤ b' →
      b' ≤ b → IsNestRow φ T₃ u (g a') (g b') := fun hu h1 h2 h3 => hrows _ _ _ h1 h2 h3 hu
  have hbot : IsNestRow φ T₃ x.src a mid := by
    simpa [hga, hgu] using hrow (hrs.mono le_rfl (by linarith : a + δ ≤ a + 2 * δ)) le_rfl
      (by linarith) (by linarith)
  have hslice : Canon.Skein.IsSlice (slabPicture φ T₃ a b) x mid q3 := by
    simpa [hh, hgu, hge] using (hmove.mono (a' := a + δ) (b' := e) (by linarith)
      (by linarith)).isSlice hx
  have hword : IsWordPicture (slabPicture φ T₃ a b) w x.tgt q3 b := by
    simpa [hh, hgb, hge] using (hmove.mono (a' := e) (b' := b) (by linarith)
      le_rfl).isWordPicture hw
  have hq3' : q3 < g (e + δ) ∧ g (b - 2 * δ) < b ∧ mid < g (a + 2 * δ) ∧ g (e - δ) < q3 := by
    refine ⟨hge ▸ hm (by linarith), hgb ▸ hm (by linarith), hgu ▸ hm (by linarith),
      hge ▸ hm (by linarith)⟩
  set η₁ := min (g (e + δ) - q3) (min (b - g (b - 2 * δ)) (min (g (a + 2 * δ) - mid)
    (min (q3 - g (e - δ)) ((b - a) / 16))))
  have hη₁ : 0 < η₁ ∧ η₁ ≤ g (e + δ) - q3 ∧ η₁ ≤ b - g (b - 2 * δ) ∧
      η₁ ≤ g (a + 2 * δ) - mid ∧ η₁ ≤ q3 - g (e - δ) ∧ η₁ ≤ (b - a) / 16 := by
    obtain ⟨q1, q2, q4, q5⟩ := hq3'
    simp only [η₁, lt_min_iff, min_le_iff, le_refl, or_true, true_or, and_true]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hη₁0, hη₁1, hη₁2, hη₁3, hη₁4, hη₁5⟩ := hη₁
  refine ⟨T₃, min ζ δ, lt_min hζ0 hδ, ?_, hbot, ⟨?_, ?_, η₁, hη₁0, by linarith, ?_, ?_⟩, ?_⟩
  · exact (hmv₂.mono (columnBox_subset (by linarith [min_le_right ζ δ])
      (by linarith [min_le_right ζ δ]))).trans
        (hmv.mono (columnBox_subset (by linarith [min_le_left ζ δ])
          (by linarith [min_le_left ζ δ])))
  · refine isSlice_of_restrict_eq hslice ?_
    rw [← slabPicture_restrict hφ hcoupon₃ (by linarith : a ≤ mid) (by linarith : q3 ≤ b),
      RibbonPicture.restrict_restrict _ subset_rfl]
  · rintro z (⟨_, ⟨d, ⟨hd, hd'⟩, rfl⟩, rfl⟩ | hz)
    · have := hstrand₃ _ ((ribbonSet_spacePicture hφ).subset ⟨d, hd, rfl⟩)
        (columnBox_subset (by linarith) (by linarith) hd')
      exact ⟨this.1, this.2, hd'.2.2⟩
    obtain ⟨c, ⟨hc, p₀, hp₀⟩, p, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨i, hi⟩ := id hc
    have hi' : ∀ p : Icc (0 : ℝ × ℝ) 1, T₃.1.coupon i p = φ (c.1 p) := fun p =>
      congrFun (congrArg Prod.fst hi) p
    obtain ⟨z, hz, he⟩ := hcoupon₃ i ⟨p₀, p₀.2, hi' p₀ ▸
      ⟨_, columnBox_subset (by linarith) (by linarith) hp₀, rfl⟩⟩ p p.2
    obtain rfl := hφ.1.injective (he.trans (hi' p))
    have hK : c ∈ (slabPicture φ T₃ a b).coupons :=
      ⟨hc, p₀, columnBox_subset (by linarith) (by linarith) hp₀⟩
    have h₁ := coupon_height_mem_of_isWordPicture (P := slabPicture φ T₃ a b) (w := x :: w)
      (s := x.src) (a := mid) (b := b) ⟨q3, ⟨by linarith, by linarith⟩, hslice, hword⟩ hK
      (p₀ := p₀) ⟨hp₀.2.2.1, by linarith [hp₀.2.2.2]⟩ p
    refine ⟨hz.1, hz.2.1, h₁.1.le, le_of_not_gt fun hp => ?_⟩
    have := coupon_height_mem_of_isWordPicture hword hK (p₀ := p) ⟨hp.le, h₁.2.le⟩ p₀
    linarith [this.1, hp₀.2.2.2]
  · refine IsNestRow.mono ?_ le_rfl (by linarith : mid + η₁ ≤ g (a + 2 * δ))
    simpa [hgu] using hrow (hrs.mono (by linarith : a ≤ a + δ) le_rfl) (by linarith) (by linarith)
      (by linarith)
  · refine IsNestRow.mono ?_ (by linarith : g (e - δ) ≤ q3 - η₁) le_rfl
    simpa [hge] using hrow (hre.mono le_rfl (by linarith : e ≤ e + δ)) (by linarith) (by linarith)
      (by linarith)
  · refine IsColumnWord.of_part hφ hstrand₃ hcoupon₃ hleft₃ (by linarith) le_rfl (by linarith)
      hpath hword hη₁0 (by linarith) ?_ ?_
    · refine IsNestRow.mono ?_ le_rfl (by linarith : q3 + η₁ ≤ g (e + δ))
      simpa [hge] using hrow (hre.mono (by linarith : e - δ ≤ e) le_rfl) (by linarith) (by linarith)
        (by linarith)
    · refine IsNestRow.mono ?_ (by linarith : g (b - 2 * δ) ≤ b - η₁) le_rfl
      simpa [hgb] using hrow hrt (by linarith) (by linarith) le_rfl

end RibbonSkein.OtherBridge
