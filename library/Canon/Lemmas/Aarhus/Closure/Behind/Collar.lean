/-
Tangles that differ by a change of height away from two collars.
-/
import Canon.Lemmas.Aarhus.Closure.Picture
import Canon.Lemmas.Aarhus.Closure.NormalForm
import Canon.Tangle.Morse

/-!
# Changes of height away from the collars

Let the heights of two string links over the same points fall near both faces, above `hi` and
below `lo` for the first and above `W hi` and below `W lo` for the second, the strands staying
near their end points there, and let the second be the first with the height changed by `W` in
between. Then they are fixed-end isotopic: the segment between them is a family of string links,
as the strands of the collars are told apart by their first coordinates and the middle by the
height of the first.

* `Aarhus.Closure.exists_marks`: the two collars of a function.
* `Aarhus.Closure.fixedEndIsotopic_of_collars`: the isotopy.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Aarhus.Closure

/-- A function that falls wherever it is at least `hi` is larger before such a time. -/
theorem lt_of_deriv_neg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {hi x y : ℝ}
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, hi ≤ f r → deriv f r < 0) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1)
    (hfy : hi ≤ f y) : f y < f x := by
  have key : ∀ q ∈ Icc x y, IsMaxOn f (Icc x y) q → q = x := by
    intro q hq hmax
    by_contra hne
    have hxq : x < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
    have hfq : hi ≤ f q := hfy.trans (hmax ⟨hxy.le, le_rfl⟩)
    have hev : ∀ᶠ r in 𝓝 q, deriv f r < 0 :=
      (hf.continuous_deriv (by simp)).continuousAt.eventually_lt_const
        (hd q ⟨hx.trans_lt hxq, hq.2.trans_lt hy⟩ hfq)
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set r := max x (q - e / 2) with hr
    have hrq : r < q := max_lt hxq (by linarith)
    have hanti : StrictAntiOn f (Icc r q) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
      hf.continuous.continuousOn fun z hz => hball (by
        rw [interior_Icc] at hz
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2, le_max_right x (q - e / 2)])
    exact (hanti ⟨le_rfl, hrq.le⟩ ⟨hrq.le, le_rfl⟩ hrq).not_ge
      (hmax ⟨le_max_left _ _, hrq.le.trans hq.2⟩)
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxy.le)
    hf.continuous.continuousOn
  obtain rfl := key q hq hmax
  refine lt_of_le_of_ne (hmax ⟨hxy.le, le_rfl⟩) fun he => hxy.ne' (key y ⟨hxy.le, le_rfl⟩ ?_)
  intro z hz
  exact (hmax hz).trans he.ge

/-- The collars of a function from `h` to `0` that falls wherever it is outside `(lo, hi)`. -/
theorem exists_marks {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h lo hi : ℝ} (hf0 : f 0 = h)
    (hf1 : f 1 = 0) (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < h)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, hi ≤ f r ∨ f r ≤ lo → deriv f r < 0) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 ∧ f r₁ = hi ∧ f r₂ = lo ∧
      (∀ r ∈ Ico 0 r₁, hi < f r) ∧ (∀ r ∈ Ioc r₂ 1, f r < lo) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, (hi ≤ f r → r ≤ r₁) ∧ (f r ≤ lo → r₂ ≤ r)) ∧
      MapsTo f (Icc r₁ r₂) (Icc lo hi) ∧
      StrictAntiOn f (Icc 0 r₁) ∧ StrictAntiOn f (Icc r₂ 1) := by
  have hA : ∀ {x y : ℝ}, 0 ≤ x → x < y → y < 1 → hi ≤ f y → f y < f x :=
    fun hx hxy hy hfy => lt_of_deriv_neg hf (fun r hr h' => hd r hr (Or.inl h')) hx hxy hy hfy
  have hg : ContDiff ℝ ∞ fun r => -f (1 - r) := (hf.comp (contDiff_const.sub contDiff_id)).neg
  have hB : ∀ {x y : ℝ}, 0 < x → x < y → y ≤ 1 → f x ≤ lo → f y < f x := by
    intro x y hx hxy hy hfx
    have key := lt_of_deriv_neg hg (hi := -lo) (x := 1 - y) (y := 1 - x) (fun r hr h' => ?_)
      (by linarith) (by linarith) (by linarith) (by simpa using hfx)
    · simpa using key
    · have e : HasDerivAt (fun r => -f (1 - r)) (-(deriv f (1 - r) * -1)) r :=
        (((hf.differentiable (by simp)) _).hasDerivAt.comp r
          ((hasDerivAt_id' r).const_sub 1)).neg
      rw [e.deriv]
      linarith [hd (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ (Or.inr (by linarith))]
  obtain ⟨r₁, hr₁, he₁⟩ := intermediate_value_Ioo' zero_le_one hf.continuous.continuousOn
    (show hi ∈ Ioo (f 1) (f 0) by rw [hf0, hf1]; exact ⟨hlo.trans hlh, hhi⟩)
  obtain ⟨r₂, hr₂, he₂⟩ := intermediate_value_Ioo' zero_le_one hf.continuous.continuousOn
    (show lo ∈ Ioo (f 1) (f 0) by rw [hf0, hf1]; exact ⟨hlo, hlh.trans hhi⟩)
  have hleft : ∀ r ∈ Ico 0 r₁, hi < f r := fun r hr => by
    simpa [he₁] using hA hr.1 hr.2 hr₁.2 he₁.ge
  have hright : ∀ r ∈ Ioc r₂ 1, f r < lo := fun r hr => by
    simpa [he₂] using hB hr₂.1 hr.1 hr.2 he₂.le
  have hafter : ∀ r ∈ Icc (0 : ℝ) 1, hi ≤ f r → r ≤ r₁ := fun r hr hfr => not_lt.1 fun h' => by
    rcases hr.2.eq_or_lt with rfl | hr'
    · linarith
    · linarith [hA hr₁.1.le h' hr' hfr]
  have hbefore : ∀ r ∈ Icc (0 : ℝ) 1, f r ≤ lo → r₂ ≤ r := fun r hr hfr => not_lt.1 fun h' => by
    rcases hr.1.eq_or_lt with rfl | hr'
    · linarith
    · linarith [hB hr' h' hr₂.2.le hfr]
  have h12 : r₁ < r₂ := not_le.1 fun h' => by
    rcases h'.eq_or_lt with h'' | h''
    · rw [h''] at he₂; linarith
    · linarith [hleft r₂ ⟨hr₂.1.le, h''⟩]
  refine ⟨r₁, r₂, hr₁.1, h12, hr₂.2, he₁, he₂, hleft, hright,
    fun r hr => ⟨hafter r hr, hbefore r hr⟩, fun r hr => ?_,
    fun x hx y hy hxy => hA hx.1 hxy (hy.2.trans_lt hr₁.2) ?_,
    fun x hx y hy hxy => hB (hr₂.1.trans_le hx.1) hxy hy.2 ?_⟩
  · have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr₁.1.le.trans hr.1, hr.2.trans hr₂.2.le⟩
    refine ⟨not_lt.1 fun h' => ?_, not_lt.1 fun h' => ?_⟩
    · obtain rfl := le_antisymm hr.2 (hbefore r hr' h'.le)
      linarith
    · obtain rfl := le_antisymm (hafter r hr' h'.le) hr.1
      linarith
  · rcases hy.2.eq_or_lt with rfl | h'
    · exact he₁.ge
    · exact (hleft y ⟨hy.1, h'⟩).le
  · rcases hx.1.eq_or_lt with rfl | h'
    · exact he₂.le
    · exact (hright x ⟨h', hx.2⟩).le

variable {n : ℕ}

/-- **Changes of height away from the collars give fixed-end isotopic tangles.** -/
theorem fixedEndIsotopic_of_collars {T T' : TangleB n 0} {p : Fin n → ℝ} {lo hi ρ : ℝ}
    {W : ℝ → ℝ} (hp : T.IsStringLink p) (hw : T'.width = T.width) (hh : T'.height = T.height)
    (h0 : ∀ i, T'.arc i 0 = T.arc i 0) (h1 : ∀ i, T'.arc i 1 = T.arc i 1)
    (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < T.height) (hW : TangleB.IsIncrDiffeo W)
    (hWlo : 0 < W lo) (hWhi : W hi < T.height)
    (hT : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, hi ≤ T.arcHeight i r ∨ T.arcHeight i r ≤ lo →
      deriv (T.arcHeight i) r < 0)
    (hT' : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, W hi ≤ T'.arcHeight i r ∨ T'.arcHeight i r ≤ W lo →
      deriv (T'.arcHeight i) r < 0)
    (hmid : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, T.arcHeight i r ∈ Icc lo hi →
      ((T.arc i r).1, (T.arc i r).2.1, W (T.arcHeight i r)) ∈ T'.arc i '' Icc 0 1)
    (hsep : ∀ i j, i ≠ j → 2 * ρ < |p i - p j|)
    (hnear : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, hi ≤ T.arcHeight i r ∨ T.arcHeight i r ≤ lo →
      |(T.arc i r).1 - p i| ≤ ρ)
    (hnear' : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, W hi ≤ T'.arcHeight i r ∨ T'.arcHeight i r ≤ W lo →
      |(T'.arc i r).1 - p i| ≤ ρ) :
    T.FixedEndIsotopic T' := by
  classical
  have hcd : ∀ (S : TangleB n 0) i, ContDiff ℝ ∞ (S.arcHeight i) := fun S i =>
    contDiff_snd.comp (contDiff_snd.comp (S.arc_contDiff i))
  have hz0 : ∀ i, T.arcHeight i 0 = T.height ∧ T.arcHeight i 1 = 0 := fun i =>
    ⟨by rw [TangleB.arcHeight, (hp.2 i).1], by rw [TangleB.arcHeight, (hp.2 i).2]⟩
  have hWm := hW.strictMono
  choose r₁ r₂ hr₁ h12 hr₂ hf₁ hf₂ htop hbot _ hmaps hA₁ hA₂ using fun i =>
    exists_marks (hcd T i) (hz0 i).1 (hz0 i).2 hlo hlh hhi (hT i)
  choose q₁ q₂ hq₁ q12 hq₂ hg₁ hg₂ gtop gbot gout gmaps hB₁ hB₂ using fun i =>
    exists_marks (hcd T' i) (h := T.height) (lo := W lo) (hi := W hi)
      (by rw [TangleB.arcHeight, h0]; exact (hz0 i).1)
      (by rw [TangleB.arcHeight, h1]; exact (hz0 i).2)
      hWlo (hWm hlh) hWhi fun r hr => hT' i r (Ioo_subset_Icc_self hr)
  -- the change of parameter
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.1, W q.2.2) with hG
  have hθex : ∀ i, ∃ θ : ℝ → ℝ, TangleB.IsIncrDiffeo θ ∧ θ 0 = 0 ∧ θ 1 = 1 ∧ θ (r₁ i) = q₁ i ∧
      θ (r₂ i) = q₂ i ∧ ∀ r ∈ Icc (r₁ i) (r₂ i), T'.arc i (θ r) = G (T.arc i r) := by
    intro i
    have hr : 0 < r₂ i - r₁ i := sub_pos.2 (h12 i)
    have hq : 0 < q₂ i - q₁ i := sub_pos.2 (q12 i)
    set α : ℝ → ℝ × ℝ × ℝ := fun s => T'.arc i (q₁ i + (q₂ i - q₁ i) * s) with hα
    set β : ℝ → ℝ × ℝ × ℝ := fun s => G (T.arc i (r₁ i + (r₂ i - r₁ i) * s)) with hβ
    have hline : ∀ a b : ℝ, ContDiff ℝ ∞ fun s : ℝ => a + b * s := fun a b =>
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hm : ∀ {a b : ℝ}, a < b → 0 ≤ a → b ≤ 1 → ∀ s ∈ Icc (0 : ℝ) 1,
        a + (b - a) * s ∈ Icc a b ∧ a + (b - a) * s ∈ Icc (0 : ℝ) 1 := by
      intro a b hab ha hb s hs
      have h1 : (b - a) * s ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left hs.2 (sub_pos.2 hab).le
      have h2 : 0 ≤ (b - a) * s := mul_nonneg (sub_pos.2 hab).le hs.1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hTm := hm (h12 i) (hr₁ i).le (hr₂ i).le
    have hT'm := hm (q12 i) (hq₁ i).le (hq₂ i).le
    have hin : ∀ r ∈ Icc (r₁ i) (r₂ i), ∃ q ∈ Icc (q₁ i) (q₂ i),
        T'.arc i q = G (T.arc i r) := by
      intro r hr'
      obtain ⟨q, hq', he⟩ := hmid i r ⟨(hr₁ i).le.trans hr'.1, hr'.2.trans (hr₂ i).le⟩
        (hmaps i hr')
      have hz : T'.arcHeight i q = W (T.arcHeight i r) := congrArg (fun q => q.2.2) he
      refine ⟨q, ⟨not_lt.1 fun h' => ?_, not_lt.1 fun h' => ?_⟩, he⟩
      · linarith [gtop i q ⟨hq'.1, h'⟩, hWm.monotone (hmaps i hr').2]
      · linarith [gbot i q ⟨h', hq'.2⟩, hWm.monotone (hmaps i hr').1]
    have hend : ∀ r ∈ Icc (r₁ i) (r₂ i),
        (T.arcHeight i r = hi → T'.arc i (q₁ i) = G (T.arc i r)) ∧
          (T.arcHeight i r = lo → T'.arc i (q₂ i) = G (T.arc i r)) := by
      intro r hr'
      obtain ⟨q, hq', he⟩ := hin r hr'
      have hz : T'.arcHeight i q = W (T.arcHeight i r) := congrArg (fun q => q.2.2) he
      have hq01 : q ∈ Icc (0 : ℝ) 1 := ⟨(hq₁ i).le.trans hq'.1, hq'.2.trans (hq₂ i).le⟩
      constructor <;> intro hzr <;> rw [hzr] at hz
      · rwa [le_antisymm ((gout i q hq01).1 hz.ge) hq'.1] at he
      · rwa [le_antisymm hq'.2 ((gout i q hq01).2 hz.le)] at he
    have hαd : ∀ s ∈ Icc (0 : ℝ) 1, deriv α s ≠ 0 := fun s hs => by
      have hd := (((T'.arc_contDiff i).differentiable (by simp)) _).hasDerivAt.scomp s
        ((((hasDerivAt_id' s).const_mul (q₂ i - q₁ i)).congr_deriv (mul_one _)).const_add (q₁ i))
      exact hd.deriv.trans_ne (smul_ne_zero hq.ne' (T'.arc_deriv_ne_zero i _ (hT'm s hs).2))
    have hβd : ∀ s ∈ Icc (0 : ℝ) 1, deriv β s ≠ 0 := fun s hs => by
      have hTd := (((T.arc_contDiff i).differentiable (by simp))
        (r₁ i + (r₂ i - r₁ i) * s)).hasDerivAt
      have hl := (((hasDerivAt_id' s).const_mul (r₂ i - r₁ i)).congr_deriv (mul_one _)).const_add
        (r₁ i)
      obtain ⟨hx, hy, hz⟩ := TangleB.hasDerivAt_coords hTd
      have hd : HasDerivAt β ((r₂ i - r₁ i) • _) s :=
        (hx.prodMk (hy.prodMk ((hW.hasDerivAt _).comp _ hz))).scomp s hl
      refine hd.deriv.trans_ne (smul_ne_zero hr.ne' fun h' => ?_)
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, (hW.deriv_pos _).ne',
        false_or] at h'
      exact T.arc_deriv_ne_zero i _ (hTm s hs).2 (Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2))
    have hαi : InjOn α (Icc 0 1) := fun s hs t ht he => by
      have := (T'.arc_injective i i _ (hT'm s hs).2 _ (hT'm t ht).2 he).2
      exact mul_left_cancel₀ hq.ne' (add_left_cancel this)
    have hβi : InjOn β (Icc 0 1) := fun s hs t ht he => by
      simp only [hβ, hG, Prod.mk.injEq, hWm.injective.eq_iff] at he
      have := (T.arc_injective i i _ (hTm s hs).2 _ (hTm t ht).2
        (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))).2
      exact mul_left_cancel₀ hr.ne' (add_left_cancel this)
    have hsub : β '' Icc 0 1 ⊆ α '' Icc 0 1 := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨q, hq', he⟩ := hin _ (hTm s hs).1
      refine ⟨(q - q₁ i) / (q₂ i - q₁ i), ⟨div_nonneg (sub_nonneg.2 hq'.1) hq.le,
        (div_le_one hq).2 (by linarith [hq'.2])⟩, ?_⟩
      show T'.arc i _ = _
      rw [mul_div_cancel₀ _ hq.ne', add_sub_cancel, he]
    have hβ0 : β 0 = α 0 := by
      show G _ = T'.arc i _
      rw [mul_zero, add_zero, mul_zero, add_zero]
      exact ((hend _ ⟨le_rfl, (h12 i).le⟩).1 (hf₁ i)).symm
    have hβ1 : β 1 = α 1 := by
      show G _ = T'.arc i _
      rw [mul_one, add_sub_cancel, mul_one, add_sub_cancel]
      exact ((hend _ ⟨(h12 i).le, le_rfl⟩).2 (hf₂ i)).symm
    obtain ⟨g, hg, hg0, hg1, hge⟩ := TangleB.exists_isIncrDiffeo_of_image_subset
      ((T'.arc_contDiff i).comp (hline _ _))
      ((contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (hW.contDiff.comp (contDiff_snd.comp contDiff_snd)))).comp
        ((T.arc_contDiff i).comp (hline _ _))) hαi hβi hαd hβd hsub hβ0 hβ1
    set ψ : ℝ → ℝ := fun r => q₁ i + (q₂ i - q₁ i) * g ((r - r₁ i) / (r₂ i - r₁ i)) with hψ
    have hψs : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_const.mul
      (hg.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
    have hψd : ∀ r, 0 < deriv ψ r := fun r => by
      have hd : HasDerivAt ψ
          ((q₂ i - q₁ i) * (deriv g ((r - r₁ i) / (r₂ i - r₁ i)) * (1 / (r₂ i - r₁ i)))) r :=
        (((hg.hasDerivAt _).comp r (((hasDerivAt_id' r).sub_const _).div_const _)).const_mul
          _).const_add _
      rw [hd.deriv]
      have := hg.deriv_pos ((r - r₁ i) / (r₂ i - r₁ i))
      positivity
    have hψ₁ : ψ (r₁ i) = q₁ i := by simp [hψ, hg0]
    have hψ₂ : ψ (r₂ i) = q₂ i := by simp [hψ, div_self hr.ne', hg1]
    obtain ⟨φ, d, hd0, hφs, hφd, hφl, hφr⟩ := exists_join contDiff_id (fun t => by simp)
      hψs hψd (hr₁ i) (by rw [hψ₁]; exact hq₁ i)
    obtain ⟨χ, d', hd0', hχs, hχd, hχl, hχr⟩ := exists_join hφs hφd contDiff_id (fun t => by simp)
      (hr₂ i) (by rw [hφr _ (by linarith [h12 i]), hψ₂]; exact hq₂ i)
    have hχψ : ∀ r ∈ Icc (r₁ i) (r₂ i), χ r = ψ r := fun r hr' => by
      rw [hχl r (by linarith [hr'.2]), hφr r (by linarith [hr'.1])]
    have hχ0 : χ 0 = 0 := by
      rw [hχl 0 (by linarith [hr₁ i, h12 i]), hφl 0 (by linarith)]
      rfl
    have hχ1 : χ 1 = 1 := hχr 1 (by linarith)
    refine ⟨χ, ⟨hχs, hχd, fun y => ?_⟩, hχ0, hχ1,
      (hχψ _ ⟨le_rfl, (h12 i).le⟩).trans hψ₁, (hχψ _ ⟨(h12 i).le, le_rfl⟩).trans hψ₂,
      fun r hr' => ?_⟩
    · rcases le_or_gt y (0 : ℝ) with hy | hy
      · exact ⟨y, by
          rw [hχl y (by linarith [hr₁ i, h12 i]), hφl y (by linarith)]; rfl⟩
      rcases le_or_gt 1 y with hy' | hy'
      · exact ⟨y, hχr y (by linarith)⟩
      · obtain ⟨r, -, hr'⟩ := intermediate_value_Icc zero_le_one hχs.continuous.continuousOn
          (show y ∈ Icc (χ 0) (χ 1) by rw [hχ0, hχ1]; exact ⟨hy.le, hy'.le⟩)
        exact ⟨r, hr'⟩
    · have hs : (r - r₁ i) / (r₂ i - r₁ i) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hr'.1) hr.le, (div_le_one hr).2 (by linarith [hr'.2])⟩
      have he : G (T.arc i (r₁ i + (r₂ i - r₁ i) * ((r - r₁ i) / (r₂ i - r₁ i)))) =
          T'.arc i (ψ r) := hge _ hs
      rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at he
      rw [hχψ r hr']
      exact he.symm
  choose θ hθ hθ0 hθ1 hθ₁ hθ₂ hθe using hθex
  -- the family
  set A : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun u i r =>
    (1 - u) • T.arc i r + u • T'.arc i (θ i r) with hA
  have hAz : ∀ u i r, (A u i r).2.2 = (1 - u) * T.arcHeight i r + u * T'.arcHeight i (θ i r) :=
    fun u i r => by simp [hA, TangleB.arcHeight]
  have hθm : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, θ i r ∈ Icc (0 : ℝ) 1 := fun i r hr =>
    (hθ i).mem_Icc (hθ0 i) (hθ1 i) hr
  have hzone : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1,
      (r < r₁ i ∧ hi < T.arcHeight i r ∧ W hi < T'.arcHeight i (θ i r)) ∨
      (r₂ i < r ∧ T.arcHeight i r < lo ∧ T'.arcHeight i (θ i r) < W lo) ∨
      (r ∈ Icc (r₁ i) (r₂ i) ∧ T.arcHeight i r ∈ Icc lo hi) := by
    intro i r hr
    rcases lt_or_ge r (r₁ i) with h' | h'
    · exact Or.inl ⟨h', htop i r ⟨hr.1, h'⟩, gtop i _ ⟨(hθm i r hr).1,
        hθ₁ i ▸ (hθ i).strictMono h'⟩⟩
    rcases le_or_gt r (r₂ i) with h'' | h''
    · exact Or.inr (Or.inr ⟨⟨h', h''⟩, hmaps i ⟨h', h''⟩⟩)
    · exact Or.inr (Or.inl ⟨h'', hbot i r ⟨h'', hr.2⟩, gbot i _ ⟨hθ₂ i ▸ (hθ i).strictMono h'',
        (hθm i r hr).2⟩⟩)
  have hAmid : ∀ u i, ∀ r ∈ Icc (r₁ i) (r₂ i), A u i r = ((T.arc i r).1, (T.arc i r).2.1,
      (1 - u) * T.arcHeight i r + u * W (T.arcHeight i r)) := fun u i r hr => by
    rw [hA]
    simp only [hθe i r hr, hG]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [TangleB.arcHeight] <;> ring
  have hclose : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ r ∈ Icc (0 : ℝ) 1,
      r ∉ Icc (r₁ i) (r₂ i) → |(A u i r).1 - p i| ≤ ρ := by
    intro u hu i r hr hn
    have hc := hnear i r hr
    have hc' := hnear' i _ (hθm i r hr)
    obtain ⟨e, e'⟩ : |(T.arc i r).1 - p i| ≤ ρ ∧ |(T'.arc i (θ i r)).1 - p i| ≤ ρ := by
      rcases hzone i r hr with ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨a, -⟩
      · exact ⟨hc (Or.inl a.le), hc' (Or.inl b.le)⟩
      · exact ⟨hc (Or.inr a.le), hc' (Or.inr b.le)⟩
      · exact absurd a hn
    rw [abs_le] at e e'
    simp only [hA, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left e.1 (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left e.2 (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left e'.1 hu.1, mul_le_mul_of_nonneg_left e'.2 hu.1]
  have hend0 : ∀ u i, A u i 0 = T.arc i 0 ∧ A u i 1 = T.arc i 1 := fun u i => by
    simp only [hA, hθ0, hθ1, h0, h1]
    exact ⟨by rw [← add_smul, sub_add_cancel, one_smul],
      by rw [← add_smul, sub_add_cancel, one_smul]⟩
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, deriv (A u i) r ≠ 0 := by
    intro u hu i r hr hd
    have hTd := (((T.arc_contDiff i).differentiable (by simp)) r).hasDerivAt
    have hT'd := ((((T'.arc_contDiff i).differentiable (by simp)) (θ i r)).hasDerivAt.scomp r
      ((hθ i).hasDerivAt r))
    have hAd : HasDerivAt (A u i)
        ((1 - u) • deriv (T.arc i) r + u • deriv (θ i) r • deriv (T'.arc i) (θ i r)) r :=
      (hTd.const_smul (1 - u)).add (hT'd.const_smul u)
    rw [hAd.deriv] at hd
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact T.arc_deriv_ne_zero i r hr (by simpa using hd)
    by_cases hrm : r ∈ Icc (r₁ i) (r₂ i)
    · obtain ⟨hx, hy, hz⟩ := TangleB.hasDerivAt_coords hTd
      have hG' := hx.prodMk (hy.prodMk ((hW.hasDerivAt _).comp r hz))
      have e : deriv (θ i) r • deriv (T'.arc i) (θ i r) = _ :=
        hT'd.deriv.symm.trans ((deriv_eq_of_eqOn_Icc (h12 i) hrm hT'd.differentiableAt
          hG'.differentiableAt (hθe i)).trans hG'.deriv)
      rw [e, Prod.ext_iff, Prod.ext_iff] at hd
      obtain ⟨e1, e2, e3⟩ := hd
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
      refine T.arc_deriv_ne_zero i r hr (Prod.ext (by simpa [← add_mul] using e1)
        (Prod.ext (by simpa [← add_mul] using e2) ?_))
      have hpos : 0 < (1 - u) + u * deriv W (T.arc i r).2.2 :=
        add_pos_of_nonneg_of_pos (sub_nonneg.2 hu.2) (mul_pos hu0 (hW.deriv_pos _))
      exact (mul_eq_zero.1 (show ((1 - u) + u * deriv W (T.arc i r).2.2) *
        (deriv (T.arc i) r).2.2 = 0 by linarith)).resolve_left hpos.ne'
    · have e := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hd
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at e
      rw [← (TangleB.hasDerivAt_coords hTd).2.2.deriv,
        ← (TangleB.hasDerivAt_coords
          (((T'.arc_contDiff i).differentiable (by simp)) (θ i r)).hasDerivAt).2.2.deriv] at e
      have hneg' : deriv (T'.arcHeight i) (θ i r) < 0 := by
        rcases hzone i r hr with ⟨-, -, b⟩ | ⟨-, -, b⟩ | ⟨a, -⟩
        · exact hT' i _ (hθm i r hr) (Or.inl b.le)
        · exact hT' i _ (hθm i r hr) (Or.inr b.le)
        · exact absurd a hrm
      have hneg : deriv (T.arcHeight i) r ≤ 0 := by
        rcases hzone i r hr with ⟨a, -, -⟩ | ⟨a, -, -⟩ | ⟨a, -⟩
        · have hcl : IsClosed {x | deriv (T.arcHeight i) x ≤ 0} :=
            isClosed_le ((hcd T i).continuous_deriv (by simp)) continuous_const
          have hsub : Ioo 0 (r₁ i) ⊆ {x | deriv (T.arcHeight i) x ≤ 0} := fun x hx =>
            (hT i x ⟨hx.1, by linarith [hx.2, h12 i, hr₂ i]⟩
              (Or.inl (htop i x ⟨hx.1.le, hx.2⟩).le)).le
          have := closure_minimal hsub hcl
          rw [closure_Ioo (hr₁ i).ne] at this
          exact this ⟨hr.1, a.le⟩
        · have hcl : IsClosed {x | deriv (T.arcHeight i) x ≤ 0} :=
            isClosed_le ((hcd T i).continuous_deriv (by simp)) continuous_const
          have hsub : Ioo (r₂ i) 1 ⊆ {x | deriv (T.arcHeight i) x ≤ 0} := fun x hx =>
            (hT i x ⟨by linarith [hx.1, h12 i, hr₁ i], hx.2⟩
              (Or.inr (hbot i x ⟨hx.1, hx.2.le⟩).le)).le
          have := closure_minimal hsub hcl
          rw [closure_Ioo (hr₂ i).ne] at this
          exact this ⟨a.le, hr.2⟩
        · exact absurd a hrm
      have h2 : u * (deriv (θ i) r * deriv (T'.arcHeight i) (θ i r)) < 0 :=
        mul_neg_of_pos_of_neg hu0 (mul_neg_of_pos_of_neg ((hθ i).deriv_pos r) hneg')
      have h3 : (1 - u) * deriv (T.arcHeight i) r ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) hneg
      change (1 - u) * deriv (T.arcHeight i) r +
        u * (deriv (θ i) r * deriv (T'.arcHeight i) (θ i r)) = 0 at e
      linarith
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      A u i r = A u j s → i = j ∧ r = s := by
    intro u hu i j r hr s hs he
    have ez := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) he
    simp only [hAz] at ez
    have hsame : ∀ {i j : Fin n} {r s : ℝ}, r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
        r ∉ Icc (r₁ i) (r₂ i) → s ∉ Icc (r₁ j) (r₂ j) → A u i r = A u j s → i = j := by
      intro i j r s hr hs hn hn' he
      by_contra hne
      have h' := hclose u hu i r hr hn
      have h'' := hclose u hu j s hs hn'
      rw [he, abs_le] at h'
      rw [abs_le] at h''
      have := hsep i j hne
      rcases le_total (p i) (p j) with hle | hle
      · rw [abs_of_nonpos (by linarith)] at this; linarith
      · rw [abs_of_nonneg (by linarith)] at this; linarith
    have hm : ∀ {x y X Y : ℝ}, x < y → X < Y → (1 - u) * x + u * X < (1 - u) * y + u * Y := by
      intro x y X Y hxy hXY
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using hxy
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 hu.2))
          (mul_lt_mul_of_pos_left hXY hu0)
    have hmz : ∀ i, ∀ r ∈ Icc (r₁ i) (r₂ i), T'.arcHeight i (θ i r) = W (T.arcHeight i r) :=
      fun i r hr => congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hθe i r hr)
    have hWi : ∀ {i : Fin n} {r : ℝ}, T.arcHeight i r ∈ Icc lo hi →
        W lo ≤ W (T.arcHeight i r) ∧ W (T.arcHeight i r) ≤ W hi := fun h' =>
      ⟨hWm.monotone h'.1, hWm.monotone h'.2⟩
    rcases hzone i r hr with ⟨a, a', a''⟩ | ⟨a, a', a''⟩ | ⟨a, a'⟩ <;>
      rcases hzone j s hs with ⟨b, b', b''⟩ | ⟨b, b', b''⟩ | ⟨b, b'⟩
    · obtain rfl := hsame hr hs (fun h' => a.not_ge h'.1) (fun h' => b.not_ge h'.1) he
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy r s with h' | h' | h'
      · exact absurd ez (hm (hA₁ i ⟨hr.1, a.le⟩ ⟨hs.1, b.le⟩ h') (hB₁ i
          ⟨(hθm i r hr).1, (hθ₁ i ▸ (hθ i).strictMono a).le⟩
          ⟨(hθm i s hs).1, (hθ₁ i ▸ (hθ i).strictMono b).le⟩ ((hθ i).strictMono h'))).ne'
      · exact h'
      · exact absurd ez (hm (hA₁ i ⟨hs.1, b.le⟩ ⟨hr.1, a.le⟩ h') (hB₁ i
          ⟨(hθm i s hs).1, (hθ₁ i ▸ (hθ i).strictMono b).le⟩
          ⟨(hθm i r hr).1, (hθ₁ i ▸ (hθ i).strictMono a).le⟩ ((hθ i).strictMono h'))).ne
    · exact absurd ez (hm (by linarith) (by linarith [hWm hlh])).ne'
    · exact absurd ez
        (hm (b'.2.trans_lt a') (by linarith [hmz j s b, (hWi b').2])).ne'
    · exact absurd ez (hm (by linarith) (by linarith [hWm hlh])).ne
    · obtain rfl := hsame hr hs (fun h' => a.not_ge h'.2) (fun h' => b.not_ge h'.2) he
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy r s with h' | h' | h'
      · exact absurd ez (hm (hA₂ i ⟨a.le, hr.2⟩ ⟨b.le, hs.2⟩ h') (hB₂ i
          ⟨(hθ₂ i ▸ (hθ i).strictMono a).le, (hθm i r hr).2⟩
          ⟨(hθ₂ i ▸ (hθ i).strictMono b).le, (hθm i s hs).2⟩ ((hθ i).strictMono h'))).ne'
      · exact h'
      · exact absurd ez (hm (hA₂ i ⟨b.le, hs.2⟩ ⟨a.le, hr.2⟩ h') (hB₂ i
          ⟨(hθ₂ i ▸ (hθ i).strictMono b).le, (hθm i s hs).2⟩
          ⟨(hθ₂ i ▸ (hθ i).strictMono a).le, (hθm i r hr).2⟩ ((hθ i).strictMono h'))).ne
    · exact absurd ez
        (hm (a'.trans_le b'.1) (by linarith [hmz j s b, (hWi b').1])).ne
    · exact absurd ez
        (hm (a'.2.trans_lt b') (by linarith [hmz i r a, (hWi a').2])).ne
    · exact absurd ez
        (hm (b'.trans_le a'.1) (by linarith [hmz i r a, (hWi a').1])).ne'
    · rw [hAmid u i r a, hAmid u j s b] at he
      simp only [Prod.mk.injEq] at he
      refine T.arc_injective i j r hr s hs (Prod.ext he.1 (Prod.ext he.2.1 ?_))
      rcases lt_trichotomy (T.arcHeight i r) (T.arcHeight j s) with h' | h' | h'
      · exact absurd he.2.2 (hm h' (hWm h')).ne
      · exact h'
      · exact absurd he.2.2 (hm h' (hWm h')).ne'
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1,
      A u i r ∈ TangleB.openBox T.width T.height := by
    intro u hu i r hr
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := T.arc_mem_openBox i r hr
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ :=
      T'.arc_mem_openBox i _ ((hθ i).mem_Ioo (hθ0 i) (hθ1 i) hr)
    rw [hw] at b2
    rw [hh] at b6
    have hu' := sub_nonneg.2 hu.2
    simp only [TangleB.openBox, mem_ofPred_eq, hA, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    exact ⟨convex_Ioi (0 : ℝ) a1 b1 hu' hu.1 (by ring), convex_Iio T.width a2 b2 hu' hu.1 (by ring),
      convex_Ioi (-1 : ℝ) a3 b3 hu' hu.1 (by ring), convex_Iio (1 : ℝ) a4 b4 hu' hu.1 (by ring),
      convex_Ioi (0 : ℝ) a5 b5 hu' hu.1 (by ring), convex_Iio T.height a6 b6 hu' hu.1 (by ring)⟩
  have hm : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hAc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 i q.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).smul ((T.arc_contDiff i).comp contDiff_snd)).add
      (contDiff_fst.smul ((T'.arc_contDiff i).comp ((hθ i).contDiff.comp contDiff_snd)))
  set F : ℝ → TangleB n 0 := fun u =>
    { width := T.width
      height := T.height
      width_pos := T.width_pos
      height_pos := T.height_pos
      arc := A (Real.smoothTransition u)
      circle := fun j => j.elim0
      arc_contDiff := fun i => (hAc i).comp (contDiff_const.prodMk contDiff_id)
      circle_contDiff := fun j => j.elim0
      circle_periodic := fun j => j.elim0
      arc_deriv_ne_zero := hderiv _ (hm u)
      circle_deriv_ne_zero := fun j => j.elim0
      arc_injective := hinj _ (hm u)
      circle_injective := fun j => j.elim0
      arc_ne_circle := fun _ j => j.elim0
      arc_mem_openBox := hbox _ (hm u)
      circle_mem_openBox := fun j => j.elim0
      arc_zero_mem := fun i => by rw [(hend0 _ i).1]; exact T.arc_zero_mem i
      arc_one_mem := fun i => by rw [(hend0 _ i).2]; exact T.arc_one_mem i } with hF
  refine ⟨F, ⟨fun _ => rfl, fun _ => rfl, fun i => (hAc i).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
      fun j => j.elim0⟩,
    fun u i => ⟨((hend0 _ i).1).trans ((hend0 _ i).1).symm,
      ((hend0 _ i).2).trans ((hend0 _ i).2).symm⟩,
    TangleB.isReparam_of_eqOn rfl rfl (fun i r _ => by simp [hF, hA]) fun j => j.elim0, ?_⟩
  refine isReparam_of_image_subset hw.symm hh.symm
    (fun i => (h0 i).trans (hend0 _ i).1.symm)
    (fun i => (h1 i).trans (hend0 _ i).2.symm) fun i => ?_
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨invFun (θ i) s, (hθ i).invFun.mem_Icc ?_ ?_ hs, ?_⟩
  · conv_lhs => rw [← hθ0 i]
    exact (hθ i).invFun_apply 0
  · conv_lhs => rw [← hθ1 i]
    exact (hθ i).invFun_apply 1
  · simp [hF, hA, (hθ i).apply_invFun]

end Aarhus.Closure

end
