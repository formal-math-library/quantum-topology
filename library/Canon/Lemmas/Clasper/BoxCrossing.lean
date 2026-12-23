/-
The parameters at which a closed curve runs along the vertical segments of an embedded box of
braids, and the map of space that raises these segments.
-/
import Canon.Lemmas.Braid.BoxTopology
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed curves crossing an embedded box

Let a map `i` of space be injective on the box of the braids and let a closed curve meet the image
of the box only in the images of the vertical segments, containing each of them wholly or not at
all. Then, in a period that starts outside, the curve is inside at finitely many disjoint closed
intervals of parameters, one for each segment that it contains, and the two ends of each go to
the two ends of the segment (`Clasper.BoxCrossing`). A second curve that is equal to the first
outside the image of the box and inside runs along curves with the same end points runs, on each
of these intervals, along the curve of the same slot (`Clasper.BoxCrossing.isDrawn`).

When `i` is smooth with bijective differentials, a smooth map of space is the identity outside
the image of the box and raises each vertical segment by a given profile
(`Clasper.exists_box_push`).
-/

open Set Function Filter Topology

open scoped ContDiff

noncomputable section

namespace Clasper

/-- The point over the point `z` of the plane at the depth `s` below the top of the box. -/
def boxPoint (z : ℂ) (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, 1 - s]

/-- The first coordinate of a point of the box. -/
@[simp] theorem boxPoint_zero (z : ℂ) (s : ℝ) : boxPoint z s 0 = z.re := rfl

/-- The second coordinate of a point of the box. -/
@[simp] theorem boxPoint_one (z : ℂ) (s : ℝ) : boxPoint z s 1 = z.im := rfl

/-- The third coordinate of a point of the box. -/
@[simp] theorem boxPoint_two (z : ℂ) (s : ℝ) : boxPoint z s 2 = 1 - s := rfl

/-- A point of the plane and a depth are determined by the point of the box. -/
theorem boxPoint_inj {z w : ℂ} {s t : ℝ} : boxPoint z s = boxPoint w t ↔ z = w ∧ s = t := by
  refine ⟨fun h => ⟨Complex.ext (congrArg (· 0) h) (congrArg (· 1) h), ?_⟩, by
    rintro ⟨rfl, rfl⟩; rfl⟩
  have h2 := congrArg (· 2) h
  simp only [boxPoint_two] at h2
  linarith

/-- The point of the box depends continuously on the point of the plane and the depth. -/
theorem continuous_boxPoint : Continuous fun x : ℂ × ℝ => boxPoint x.1 x.2 := by
  unfold boxPoint
  fun_prop

variable {n : ℕ}

/-- The points over the points of the cross section lie in the box. -/
theorem boxPoint_mem_braidBox {z : ℂ}
    (hz : -1 / 2 ≤ z.re ∧ z.re ≤ n - 1 / 2 ∧ |z.im| ≤ 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    boxPoint z s ∈ Braid.braidBox n :=
  ⟨hz.1, hz.2.1, (abs_le.1 hz.2.2).1, (abs_le.1 hz.2.2).2, by simp [hs.2], by simp [hs.1]⟩

/-- The slots lie in the cross section. -/
theorem slot_mem (k : Fin n) :
    -1 / 2 ≤ (k.val : ℂ).re ∧ (k.val : ℂ).re ≤ n - 1 / 2 ∧ |(k.val : ℂ).im| ≤ 1 := by
  have h1 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h0 : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
  refine ⟨?_, ?_, by simp⟩ <;> simp only [Complex.natCast_re] <;> linarith

/-- The inverse of a continuous map on a compact set on which it is injective is continuous. -/
theorem continuousOn_invFunOn_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {f : X → Y} {K : Set X} (hf : Continuous f) (hK : IsCompact K)
    (hinj : InjOn f K) : ContinuousOn (invFunOn f K) (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨f '' (C ∩ K), ((hK.inter_left hC).image hf).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hxC, hx⟩, rfl⟩, hy⟩
    exact ⟨by rwa [mem_preimage, hinj.leftInvOn_invFunOn hx], hy⟩

variable {i : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Raising the segments of an embedded box.** A smooth map of space that is the identity
outside the image of the box and raises each of its vertical segments by a given profile. -/
theorem exists_box_push (hi : ContDiff ℝ ∞ i) (hinj : InjOn i (Braid.braidBox n))
    (hbij : ∀ x, Bijective (fderiv ℝ i x)) (h : ℝ) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ s, s ∉ Ioo (0:ℝ) 1 → b s = 0) :
    ∃ G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ G ∧
      (∀ y, y ∉ i '' Braid.braidBox n → G y = y) ∧ ∀ k : Fin n, ∀ s ∈ Icc (0:ℝ) 1,
        G (i (boxPoint k.val s)) = i (boxPoint ((k.val : ℂ) + (h * b s : ℝ) * Complex.I) s) := by
  classical
  have hK : IsCompact (Braid.braidBox n) := Braid.isCompact_braidBox n
  obtain ⟨t, ht, hit⟩ := hinj.exists_mem_nhdsSet hK (fun x _ => hi.continuous.continuousAt)
    fun x _ => by
      let f' := (LinearEquiv.ofBijective
        (fderiv ℝ i x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (hbij x)).toContinuousLinearEquiv
      have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      have hf' : HasFDerivAt i (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x :=
        (hi.differentiable hn x).hasFDerivAt
      exact ⟨_, ((hi.contDiffAt (x := x)).toOpenPartialHomeomorph i hf' hn).open_source.mem_nhds
        (hi.contDiffAt.mem_toOpenPartialHomeomorph_source hf' hn),
        ((hi.contDiffAt (x := x)).toOpenPartialHomeomorph i hf' hn).injOn⟩
  obtain ⟨U, hU, hKU, hUt⟩ := mem_nhdsSet_iff_exists.1 ht
  have hiU : InjOn i U := hit.mono hUt
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hU hi.contDiffOn hiU
    fun x _ => hbij x
  -- the profile, extended to space
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => b (1 - x 2) *
    (Real.smoothTransition (2 * x 0 + 1) * Real.smoothTransition (2 * ((n:ℝ) - x 0) - 1)) *
    (Real.smoothTransition (1 + x 1) * Real.smoothTransition (1 - x 1))
  let lift : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    x + (h * ψ x) • !₂[(0:ℝ), 1, 0]
  have hlift : ContDiff ℝ ∞ lift := by
    have hproj : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have := hproj 0; have := hproj 1; have := hproj 2
    simp only [lift, ψ]
    fun_prop
  have hlift_out : ∀ x, x ∉ Braid.braidBox n → lift x = x := by
    intro x hx
    suffices ψ x = 0 by simp [lift, this]
    by_contra hne
    simp only [ψ, mul_eq_zero, not_or] at hne
    obtain ⟨⟨e2, e0, e0'⟩, e1, e1'⟩ := hne
    have hst : ∀ r : ℝ, Real.smoothTransition r ≠ 0 → 0 < r := fun r hr => by
      by_contra hle
      exact hr (Real.smoothTransition.zero_of_nonpos (not_lt.1 hle))
    have h2 : 1 - x 2 ∈ Ioo (0:ℝ) 1 := by_contra fun h2 => e2 (hb0 _ h2)
    exact hx ⟨by linarith [hst _ e0], by linarith [hst _ e0'], by linarith [hst _ e1],
      by linarith [hst _ e1'], by linarith [h2.2], by linarith [h2.1]⟩
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    if y ∈ i '' Braid.braidBox n then i (lift (invFunOn i U y)) else y
  have hG : ∀ x ∈ U, G (i x) = i (lift x) := fun x hx => by
    by_cases hxK : i x ∈ i '' Braid.braidBox n
    · simp only [G, if_pos hxK, hiU.leftInvOn_invFunOn hx]
    · simp only [G, if_neg hxK, hlift_out x fun hb => hxK ⟨x, hb, rfl⟩]
  refine ⟨G, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => if_neg hy, fun k s hs => ?_⟩
  · by_cases hy : y ∈ i '' U
    · refine ((hi.comp hlift).contDiffAt.comp y (hinv.contDiffAt (hopen.mem_nhds hy))
        ).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hy] with w ⟨x, hx, hxw⟩
      subst hxw
      simp only [Function.comp_apply, hiU.leftInvOn_invFunOn hx, hG x hx]
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [((hK.image hi.continuous).isClosed.isOpen_compl.mem_nhds
        fun hy' => hy (image_mono hKU hy'))] with w hw
      exact if_neg hw
  · rw [hG _ (hKU (boxPoint_mem_braidBox (slot_mem k) hs))]
    congr 1
    have h1 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h0 : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
    have hψ : ψ (boxPoint k.val s) = b s := by
      simp only [ψ, boxPoint_zero, boxPoint_one, boxPoint_two, Complex.natCast_re,
        Complex.natCast_im, sub_sub_cancel, add_zero, sub_zero,
        Real.smoothTransition.one, mul_one]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    simp only [lift, hψ]
    ext j
    fin_cases j <;> simp

/-- The parameters at which a closed curve runs along the vertical segments that it contains. -/
structure BoxCrossing (i : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin 3)) where
  /-- A parameter outside, where the period starts. -/
  start : ℝ
  /-- Where the curve enters a segment. -/
  a : {k : Fin n // i (boxPoint k.val 0) ∈ range A} → ℝ
  /-- Where the curve leaves a segment. -/
  b : {k : Fin n // i (boxPoint k.val 0) ∈ range A} → ℝ
  /-- The interval of a segment is not empty. -/
  le : ∀ p, a p ≤ b p
  /-- The intervals lie inside the period. -/
  window : ∀ p, start < a p ∧ b p < start + T
  /-- The period starts outside. -/
  start_notMem : A start ∉ i '' Braid.braidBox n
  /-- The intervals are disjoint. -/
  disjoint : Pairwise (Disjoint on fun p => Icc (a p) (b p))
  /-- The curve is in the image of the box exactly on the intervals. -/
  mem_iff : ∀ t ∈ Ioo start (start + T),
    A t ∈ i '' Braid.braidBox n ↔ ∃ p, t ∈ Icc (a p) (b p)
  /-- On its interval the curve runs on the segment. -/
  on_segment : ∀ p, ∀ t ∈ Icc (a p) (b p), ∃ s ∈ Icc (0:ℝ) 1, A t = i (boxPoint p.1.val s)
  /-- The ends of an interval go to the ends of the segment. -/
  ends : ∀ p, (A (a p) = i (boxPoint p.1.val 0) ∧ A (b p) = i (boxPoint p.1.val 1)) ∨
    (A (a p) = i (boxPoint p.1.val 1) ∧ A (b p) = i (boxPoint p.1.val 0))

/-- **Existence of the crossing.** A closed curve that meets the image of the box only in the
segments, contains each wholly or not at all, and has no double points crosses the box as in
`Clasper.BoxCrossing`, for every start outside. -/
theorem nonempty_boxCrossing (hi : Continuous i) (hinj : InjOn i (Braid.braidBox n)) {T : ℝ}
    (hT : 0 < T) {A : ℝ → EuclideanSpace ℝ (Fin 3)} (hA : Continuous A) (hp : Periodic A T)
    (hAinj : ∀ s t, A s = A t → ∃ m : ℤ, s = t + m * T)
    (hsub : ∀ t, A t ∈ i '' Braid.braidBox n →
      ∃ k : Fin n, ∃ s ∈ Icc (0:ℝ) 1, A t = i (boxPoint k.val s))
    (hseg : ∀ k : Fin n, ∀ s ∈ Icc (0:ℝ) 1,
      (i (boxPoint k.val s) ∈ range A ↔ i (boxPoint k.val 0) ∈ range A))
    {t₀ : ℝ} (ht₀ : A t₀ ∉ i '' Braid.braidBox n) : Nonempty (BoxCrossing i n T A) := by
  let ι := {k : Fin n // i (boxPoint k.val 0) ∈ range A}
  let σ : ℝ → ℝ := fun t => 1 - invFunOn i (Braid.braidBox n) (A t) 2
  have hmem : ∀ (k : Fin n), ∀ s ∈ Icc (0:ℝ) 1, boxPoint (k.val : ℂ) s ∈ Braid.braidBox n :=
    fun k s hs => boxPoint_mem_braidBox (slot_mem k) hs
  have hσ : ∀ (k : Fin n), ∀ s ∈ Icc (0:ℝ) 1, ∀ t, A t = i (boxPoint k.val s) → σ t = s :=
    fun k s hs t e => by simp [σ, e, hinj.leftInvOn_invFunOn (hmem k s hs)]
  have huniq : ∀ t ∈ Ioo t₀ (t₀ + T), ∀ t' ∈ Ioo t₀ (t₀ + T), A t = A t' → t = t' := by
    intro t ht t' ht' e
    obtain ⟨m, hm⟩ := hAinj t t' e
    have h1 : (m : ℝ) < 1 := by
      by_contra hle
      nlinarith [not_lt.1 hle, ht.2, ht'.1]
    have h2 : (-1 : ℝ) < m := by
      by_contra hle
      nlinarith [not_lt.1 hle, ht.1, ht'.2]
    obtain rfl : m = 0 := by
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    simpa using hm
  have key : ∀ p : ι, ∃ a b, a ≤ b ∧ t₀ < a ∧ b < t₀ + T ∧
      (∀ t, t ∈ Icc a b ↔ t ∈ Ioo t₀ (t₀ + T) ∧ ∃ s ∈ Icc (0:ℝ) 1, A t = i (boxPoint p.1.val s)) ∧
      ((A a = i (boxPoint p.1.val 0) ∧ A b = i (boxPoint p.1.val 1)) ∨
        (A a = i (boxPoint p.1.val 1) ∧ A b = i (boxPoint p.1.val 0))) := by
    intro p
    set σp := (fun s => i (boxPoint (p.1.val : ℂ) s)) '' Icc (0:ℝ) 1 with hσp
    have hσpc : IsCompact σp :=
      isCompact_Icc.image (hi.comp (continuous_boxPoint.comp (continuous_const.prodMk continuous_id)))
    have hσpK : σp ⊆ i '' Braid.braidBox n := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, hmem p.1 s hs, rfl⟩
    set J := Icc t₀ (t₀ + T) ∩ A ⁻¹' σp with hJ
    have hJc : IsCompact J := isCompact_Icc.inter_right (hσpc.isClosed.preimage hA)
    have hJw : J ⊆ Ioo t₀ (t₀ + T) := by
      rintro t ⟨⟨h1, h2⟩, h3⟩
      refine ⟨lt_of_le_of_ne h1 fun e => ht₀ (e ▸ hσpK h3), lt_of_le_of_ne h2 fun e => ht₀ ?_⟩
      rw [← hp t₀, ← e]
      exact hσpK h3
    have hσc : ContinuousOn σ J := by
      have h : ContinuousOn (fun y => 1 - invFunOn i (Braid.braidBox n) y 2)
          (i '' Braid.braidBox n) :=
        continuousOn_const.sub
          ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
            |>.comp_continuousOn (continuousOn_invFunOn_image hi (Braid.isCompact_braidBox n) hinj))
      exact h.comp hA.continuousOn fun t ht => hσpK ht.2
    have hσJ : ∀ t ∈ J, σ t ∈ Icc (0:ℝ) 1 ∧ A t = i (boxPoint p.1.val (σ t)) := by
      rintro t ⟨-, s, hs, e⟩
      rw [hσ p.1 s hs t e.symm]
      exact ⟨hs, e.symm⟩
    have hσinj : InjOn σ J := fun t ht t' ht' e =>
      huniq t (hJw ht) t' (hJw ht') (by rw [(hσJ t ht).2, (hσJ t' ht').2, e])
    have hsurj : ∀ s ∈ Icc (0:ℝ) 1, ∃ t ∈ J, σ t = s := by
      intro s hs
      obtain ⟨u, hu⟩ := (hseg p.1 s hs).2 p.2
      obtain ⟨t, ht, e⟩ := hp.exists_mem_Ico hT u t₀
      rw [hu] at e
      exact ⟨t, ⟨Ico_subset_Icc_self ht, s, hs, e⟩, hσ p.1 s hs t e.symm⟩
    have hJp : IsPreconnected J := by
      have : CompactSpace J := isCompact_iff_compactSpace.1 hJc
      have hr : Continuous (J.domRestrict σ) := hσc.domRestrict
      have h1 := isPreconnected_Icc.preimage_of_isClosedMap (f := J.domRestrict σ)
        (fun x y e => Subtype.ext (hσinj x.2 y.2 e)) hr.isClosedMap
        (fun s hs => let ⟨t, ht, e⟩ := hsurj s hs; ⟨⟨t, ht⟩, e⟩)
      have e : Subtype.val '' (J.domRestrict σ ⁻¹' Icc (0:ℝ) 1) = J := by
        ext t
        exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun ht => ⟨⟨t, ht⟩, (hσJ t ht).1, rfl⟩⟩
      exact e ▸ h1.image _ continuous_subtype_val.continuousOn
    obtain ⟨ta, hta, ea⟩ := hsurj 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨tb, htb, eb⟩ := hsurj 1 ⟨zero_le_one, le_rfl⟩
    have hIcc := eq_Icc_of_connected_compact ⟨⟨ta, hta⟩, hJp⟩ hJc
    set a := sInf J
    set b := sSup J
    have hab : a ≤ b := (hIcc ▸ hta : ta ∈ Icc a b).1.trans (hIcc ▸ hta : ta ∈ Icc a b).2
    have haJ : a ∈ J := hIcc ▸ left_mem_Icc.2 hab
    have hbJ : b ∈ J := hIcc ▸ right_mem_Icc.2 hab
    refine ⟨a, b, hab, (hJw haJ).1, (hJw hbJ).2, fun t => ?_, ?_⟩
    · rw [← hIcc]
      exact ⟨fun ht => ⟨hJw ht, ⟨σ t, hσJ t ht⟩⟩,
        fun ⟨ht, s, hs, e⟩ => ⟨Ioo_subset_Icc_self ht, s, hs, e.symm⟩⟩
    · rw [hIcc] at hσc hσinj hσJ hta htb haJ hbJ
      obtain ⟨⟨a0, a1⟩, ea'⟩ := hσJ a haJ
      obtain ⟨⟨b0, b1⟩, eb'⟩ := hσJ b hbJ
      rcases hσc.strictMonoOn_of_injOn_Icc' hab hσinj with hm | hm
      · have e0 : σ a = 0 :=
          le_antisymm (ea ▸ hm.monotoneOn haJ hta hta.1) a0
        have e1 : σ b = 1 :=
          le_antisymm b1 (eb ▸ hm.monotoneOn htb hbJ htb.2)
        exact .inl ⟨by rw [ea', e0], by rw [eb', e1]⟩
      · have e0 : σ b = 0 :=
          le_antisymm (ea ▸ hm.antitoneOn hta hbJ hta.2) b0
        have e1 : σ a = 1 :=
          le_antisymm a1 (eb ▸ hm.antitoneOn haJ htb htb.1)
        exact .inr ⟨by rw [ea', e1], by rw [eb', e0]⟩
  choose a b hab ha hb hmemI hends using key
  refine ⟨⟨t₀, a, b, hab, fun p => ⟨ha p, hb p⟩, ht₀, ?_, fun t ht => ⟨fun h => ?_, ?_⟩,
    fun p t ht => ((hmemI p t).1 ht).2, hends⟩⟩
  · intro p q hpq
    refine Set.disjoint_left.2 fun t htp htq => hpq ?_
    obtain ⟨-, s, hs, e⟩ := (hmemI p t).1 htp
    obtain ⟨-, s', hs', e'⟩ := (hmemI q t).1 htq
    have h := (boxPoint_inj.1 (hinj (hmem _ s hs) (hmem _ s' hs') (e.symm.trans e'))).1
    exact Subtype.ext (Fin.ext (by exact_mod_cast h))
  · obtain ⟨k, s, hs, e⟩ := hsub t h
    exact ⟨⟨k, (hseg k s hs).1 ⟨t, e⟩⟩, (hmemI _ t).2 ⟨ht, s, hs, e⟩⟩
  · rintro ⟨p, htp⟩
    obtain ⟨-, s, hs, e⟩ := (hmemI p t).1 htp
    exact ⟨_, hmem _ s hs, e.symm⟩

/-- The curve `X` runs along the curves `Z k` of the slots `k` of the crossing of `A` and is equal
to `A` outside. -/
structure BoxCrossing.IsDrawn {T : ℝ} {A : ℝ → EuclideanSpace ℝ (Fin 3)}
    (D : BoxCrossing i n T A) (Z : Fin n → ℝ → ℂ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- On each interval the curve runs along the curve of the same slot. -/
  on_strand : ∀ p, ∀ t ∈ Icc (D.a p) (D.b p),
    ∃ s ∈ Icc (0:ℝ) 1, X t = i (boxPoint (Z p.1 s) s)
  /-- It enters at the same point. -/
  left : ∀ p, X (D.a p) = A (D.a p)
  /-- It leaves at the same point. -/
  right : ∀ p, X (D.b p) = A (D.b p)
  /-- Off the intervals it is locally equal to `A`. -/
  eventuallyEq : ∀ t ∈ Ioo D.start (D.start + T), (∀ p, t ∉ Icc (D.a p) (D.b p)) → X =ᶠ[𝓝 t] A
  /-- Outside the box it is equal to `A`, which is outside too. -/
  of_notMem : ∀ t, X t ∉ i '' Braid.braidBox n → X t = A t ∧ A t ∉ i '' Braid.braidBox n
  /-- Inside the box it lies on the curves of the slots of the crossing. -/
  of_mem : ∀ t, X t ∈ i '' Braid.braidBox n → ∃ p : {k : Fin n // i (boxPoint k.val 0) ∈ range A},
    ∃ s ∈ Icc (0:ℝ) 1, X t = i (boxPoint (Z p.1 s) s)

/-- A curve equal to `A` outside the image of the box and drawn inside on curves with the slots
as end points runs, on each interval of the crossing of `A`, along the curve of the same slot. -/
theorem BoxCrossing.isDrawn (hi : Continuous i) (hinj : InjOn i (Braid.braidBox n)) {T : ℝ}
    (hT : 0 < T) {A X : ℝ → EuclideanSpace ℝ (Fin 3)} (D : BoxCrossing i n T A)
    (hA : Continuous A) (hX : Continuous X) (hp : Periodic A T) (hpX : Periodic X T)
    {Z : Fin n → ℝ → ℂ} (hZ : ∀ k, Continuous (Z k))
    (hZe : ∀ k, Z k 0 = (k.val : ℂ) ∧ Z k 1 = (k.val : ℂ))
    (hZb : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (Z k s) s ∈ Braid.braidBox n)
    (hZi : ∀ s ∈ Icc (0:ℝ) 1, Injective fun k => Z k s)
    (hXK : ∀ t, X t ∈ i '' Braid.braidBox n →
      ∃ k, ∃ s ∈ Icc (0:ℝ) 1, X t = i (boxPoint (Z k s) s))
    (hoff : ∀ t, A t ∉ i '' Braid.braidBox n ∨ X t ∉ i '' Braid.braidBox n → X t = A t) :
    D.IsDrawn Z X := by
  have hK : IsClosed (i '' Braid.braidBox n) :=
    ((Braid.isCompact_braidBox n).image hi).isClosed
  have heq : ∀ t, X t ∉ i '' Braid.braidBox n → X t = A t ∧ A t ∉ i '' Braid.braidBox n :=
    fun t ht => ⟨hoff t (.inr ht), hoff t (.inr ht) ▸ ht⟩
  have hev : ∀ t ∈ Ioo D.start (D.start + T), (∀ p, t ∉ Icc (D.a p) (D.b p)) → X =ᶠ[𝓝 t] A := by
    intro t ht h
    have hout : A t ∉ i '' Braid.braidBox n := fun h' =>
      let ⟨p, hp⟩ := (D.mem_iff t ht).1 h'; h p hp
    filter_upwards [(hK.isOpen_compl.preimage hA).mem_nhds hout] with w hw
    exact hoff w (.inl hw)
  -- the end points of the intervals
  have hfree : ∀ p e, e = D.a p ∨ e = D.b p → ∀ S : Set ℝ, S ∈ 𝓝 e →
      ∃ t ∈ S, t ∈ Ioo D.start (D.start + T) ∧ ∀ q, t ∉ Icc (D.a q) (D.b q) := by
    intro p e he S hS
    have hew : e ∈ Ioo D.start (D.start + T) := by
      rcases he with rfl | rfl
      exacts [⟨(D.window p).1, (D.le p).trans_lt (D.window p).2⟩,
        ⟨(D.window p).1.trans_le (D.le p), (D.window p).2⟩]
    have hep : e ∈ Icc (D.a p) (D.b p) := by
      rcases he with rfl | rfl
      exacts [left_mem_Icc.2 (D.le p), right_mem_Icc.2 (D.le p)]
    have hN : ∀ᶠ t in 𝓝 e, t ∈ S ∧ t ∈ Ioo D.start (D.start + T) ∧
        ∀ q, q ≠ p → t ∉ Icc (D.a q) (D.b q) := by
      refine (eventually_mem_set.2 hS).and ((isOpen_Ioo.eventually_mem hew).and
        (eventually_all.2 fun q => ?_))
      by_cases hq : q = p
      · exact Eventually.of_forall fun t h => (h hq).elim
      · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds
          (disjoint_left.1 (D.disjoint (Ne.symm hq)) hep)] with t ht _ using ht
    rcases he with rfl | rfl
    · obtain ⟨t, ⟨h1, h2, h3⟩, h4⟩ := ((hN.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] D.a p, t ∈ Iio (D.a p))).exists
      exact ⟨t, h1, h2, fun q => if hq : q = p then
        (hq ▸ fun h => (h.1.trans_lt h4).false) else h3 q hq⟩
    · obtain ⟨t, ⟨h1, h2, h3⟩, h4⟩ := ((hN.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] D.b p, t ∈ Ioi (D.b p))).exists
      exact ⟨t, h1, h2, fun q => if hq : q = p then
        (hq ▸ fun h => (lt_of_lt_of_le h4 h.2).false) else h3 q hq⟩
  have hend : ∀ p e, e = D.a p ∨ e = D.b p → X e = A e := by
    intro p e he
    by_contra hne
    obtain ⟨t, ht, h1, h2⟩ := hfree p e he _ ((isOpen_ne_fun hX hA).mem_nhds hne)
    exact ht (hev t h1 h2).eq_of_nhds
  have hstrand : ∀ p, ∀ t ∈ Icc (D.a p) (D.b p),
      ∃ s ∈ Icc (0:ℝ) 1, X t = i (boxPoint (Z p.1 s) s) := by
    intro p
    let C : Fin n → Set (EuclideanSpace ℝ (Fin 3)) := fun k =>
      (fun s => i (boxPoint (Z k s) s)) '' Icc (0:ℝ) 1
    have hC : ∀ k, IsClosed (C k) := fun k =>
      (isCompact_Icc.image (hi.comp (continuous_boxPoint.comp
        ((hZ k).prodMk continuous_id)))).isClosed
    have hin : ∀ t ∈ Icc (D.a p) (D.b p), ∃ k, X t ∈ C k := by
      intro t ht
      obtain ⟨s, hs, e⟩ := D.on_segment p t ht
      have hAt : A t ∈ i '' Braid.braidBox n :=
        ⟨_, boxPoint_mem_braidBox (slot_mem p.1) hs, e.symm⟩
      by_cases hXt : X t ∈ i '' Braid.braidBox n
      · obtain ⟨k, s', hs', e'⟩ := hXK t hXt
        exact ⟨k, s', hs', e'.symm⟩
      · exact ((heq t hXt).2 hAt).elim
    have hsep : ∀ k l, ∀ x, x ∈ C k → x ∈ C l → k = l := by
      rintro k l x ⟨s, hs, rfl⟩ ⟨s', hs', e⟩
      obtain ⟨h1, h2⟩ := boxPoint_inj.1 (hinj (hZb l s' hs') (hZb k s hs) e)
      subst h2
      exact (hZi _ hs' h1).symm
    have hXa : X (D.a p) ∈ C p.1 := by
      rcases D.ends p with ⟨e, -⟩ | ⟨e, -⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [(hZe p.1).1, hend p _ (.inl rfl), e]⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [(hZe p.1).2, hend p _ (.inl rfl), e]⟩
    intro t ht
    suffices hXt : X t ∈ C p.1 by
      obtain ⟨s, hs, e⟩ := hXt
      exact ⟨s, hs, e.symm⟩
    by_contra hne
    obtain ⟨k, hk⟩ := hin t ht
    obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc (X ⁻¹' C p.1)
      (⋃ l ∈ {l | l ≠ p.1}, X ⁻¹' C l) ((hC _).preimage hX)
      ((Set.toFinite _).isClosed_biUnion fun l _ => (hC l).preimage hX)
      (fun x hx => let ⟨l, hl⟩ := hin x hx; if h : l = p.1 then .inl (h ▸ hl)
        else .inr (mem_biUnion h hl))
      ⟨_, left_mem_Icc.2 (D.le p), hXa⟩
      ⟨t, ht, mem_biUnion (x := k) (fun h => hne (h ▸ hk)) hk⟩
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx2
    exact hl (hsep _ _ _ hxl hx1)
  refine ⟨hstrand, fun p => hend p _ (.inl rfl), fun p => hend p _ (.inr rfl), hev, heq,
    fun t ht => ?_⟩
  have hAt : A t ∈ i '' Braid.braidBox n := by
    by_contra h
    exact h (hoff t (.inl h) ▸ ht)
  obtain ⟨m, ⟨hm1, hm2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico hT t D.start
  have hAu : A (t + m • T) = A t := hp.zsmul m t
  have hlt : D.start < t + m • T := lt_of_le_of_ne hm1 fun e => D.start_notMem (by rwa [e, hAu])
  obtain ⟨p, hp'⟩ := (D.mem_iff _ ⟨hlt, hm2⟩).1 (hAu ▸ hAt)
  obtain ⟨s, hs, e⟩ := hstrand p _ hp'
  exact ⟨p, s, hs, (hpX.zsmul m t).symm.trans e⟩

end Clasper
