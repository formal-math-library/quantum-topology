/-
Charts at the ends of a strip in a page that are straight in the tubes.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Disc
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FloerApplications.Contact.StripStraightening

/-!
# The ends of a strip

A strip that crosses a bordered page from binding to binding has, at each of its two ends, a
change of coordinates that makes it straight in the tube there, and that is a shear to first
order once the two scales are chosen.

## Main results

* `FarFloer.Contact.exists_endChart`: the change of coordinates.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

open BandedDisc (stripBox)

/-- At the ends `1` and `0`, taken from inside, a half square is a rectangle. -/
theorem endBox_eq {s₀ σ : ℝ} (hs : s₀ = 1 ∧ σ = 1 ∨ s₀ = 0 ∧ σ = -1) (r : ℝ) :
    endBox s₀ σ r = (if σ = 1 then Icc (1 - r) 1 else Icc 0 r) ×ˢ Icc (-r) r := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ext p
    simp only [endBox, if_true, mem_ofPred_eq, mem_prod, mem_Icc, one_mul]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rw [if_neg (by norm_num)]
    ext p
    simp only [endBox, mem_ofPred_eq, mem_prod, mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- A half square at an end is convex with non-empty interior. -/
theorem convex_endBox {s₀ σ : ℝ} (hs : s₀ = 1 ∧ σ = 1 ∨ s₀ = 0 ∧ σ = -1) {r : ℝ} (hr : 0 < r) :
    Convex ℝ (endBox s₀ σ r) ∧ UniqueDiffOn ℝ (endBox s₀ σ r) := by
  rw [endBox_eq hs]
  constructor
  · split_ifs <;> exact (convex_Icc _ _).prod (convex_Icc _ _)
  · split_ifs <;>
      exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))

/-- A smooth map whose differential vanishes at the corner of a half square is as little
Lipschitz as desired on small half squares. -/
theorem exists_small_of_fderivWithin_eq_zero {s₀ σ r : ℝ}
    (hs : s₀ = 1 ∧ σ = 1 ∨ s₀ = 0 ∧ σ = -1) (hr : 0 < r) {R : ℝ × ℝ → ℝ × ℝ}
    (hR : ContDiffOn ℝ ∞ R (endBox s₀ σ r))
    (h0 : fderivWithin ℝ R (endBox s₀ σ r) (s₀, 0) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r' > 0, ∀ p ∈ endBox s₀ σ r', ∀ q ∈ endBox s₀ σ r', ‖R p - R q‖ ≤ η * ‖p - q‖ := by
  obtain ⟨-, hu⟩ := convex_endBox hs hr
  have hc : ((s₀, 0) : ℝ × ℝ) ∈ endBox s₀ σ r :=
    ⟨by simp [hr.le], by simp [hr.le]⟩
  have hf := hR.continuousOn_fderivWithin hu (by simp) _ hc
  rw [ContinuousWithinAt, h0] at hf
  obtain ⟨d, hd, hball⟩ := Metric.tendsto_nhdsWithin_nhds.1 hf η hη
  refine ⟨min r (d / 2), lt_min hr (half_pos hd), fun p hp q hq => ?_⟩
  have hsub : endBox s₀ σ (min r (d / 2)) ⊆ endBox s₀ σ r := fun z hz =>
    ⟨⟨hz.1.1, hz.1.2.trans (min_le_left _ _)⟩, by linarith [hz.2.1, min_le_left r (d / 2)],
      by linarith [hz.2.2, min_le_left r (d / 2)]⟩
  refine (convex_endBox hs (lt_min hr (half_pos hd))).1.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderivWithin ℝ R (endBox s₀ σ r))
    (fun z hz => ((hR.differentiableOn (by simp) z (hsub hz)).hasFDerivWithinAt).mono hsub)
    (fun z hz => ?_) hq hp
  have hdist : dist z ((s₀, 0) : ℝ × ℝ) < d := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine (max_le ?_ ?_).trans_lt (show min r (d / 2) < d by linarith [min_le_right r (d / 2)])
    · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact abs_le.2 ⟨by linarith [hz.1.1, hz.1.2], by linarith [hz.1.1, hz.1.2]⟩
    · simpa using abs_le.2 hz.2
  simpa [dist_zero_right] using (hball (hsub hz) hdist).le

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [IsManifold (𝓡∂ 2) ∞ P] {j : P → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tube is smooth over the product of the line and the plane. -/
theorem contMDiff_tube_self (T : Knot.Tube L) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
  have h := T.contMDiff i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tube is immersed over the product of the line and the plane. -/
theorem injective_mfderiv_tube_self (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) := by
  have h := T.mfderiv_injective i p
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 2) ∞ P] in
/-- **The chart of a strip at an end.**  In the closed page a strip with a smooth inverse has at
its end `s₀` coordinates in which it is straight in the tube, and which are a shear to first
order. -/
theorem exists_endChart (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hj : IsEmbedding j) (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j)
    (hrange : range j = (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hbd : (𝓡∂ 2).boundary P = j ⁻¹' ⋃ i, range (L i))
    (hlift : ∀ {g : ℝ × ℝ → P} {s : Set (ℝ × ℝ)},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g s)
    {G : ℝ × ℝ → P} {H : P → ℝ × ℝ}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G stripBox) (ho : IsOpen (G '' stripBox))
    (hH : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ H (G '' stripBox))
    (hHG : ∀ p ∈ stripBox, H (G p) = p)
    (hGb : ∀ p ∈ stripBox, (G p ∈ (𝓡∂ 2).boundary P ↔ p.1 = 0 ∨ p.1 = 1))
    {s₀ σ : ℝ} (hs : s₀ = 1 ∧ σ = 1 ∨ s₀ = 0 ∧ σ = -1) :
    ∃ (i : Fin n) (t c k β r : ℝ) (R : ℝ × ℝ → ℝ × ℝ), c ≠ 0 ∧ 0 < k ∧ 0 < r ∧ R (s₀, 0) = 0 ∧
      (∀ u ∈ Icc (-r) r, (R (s₀, u)).1 = 0) ∧ ContDiffOn ℝ ∞ R (endBox s₀ σ r) ∧
      (∀ η > 0, ∃ r' > 0, ∀ p ∈ endBox s₀ σ r', ∀ q ∈ endBox s₀ σ r',
        ‖R p - R q‖ ≤ η * ‖p - q‖) ∧
      ∀ p ∈ endBox s₀ σ r, endShear s₀ β (p + R p) ∈ stripBox ∧
        j (G (endShear s₀ β (p + R p))) =
          T i (t + σ * c * p.2, ((-(k * (σ * (s₀ - p.1))) : ℝ) : ℂ)) := by
  have hsb : ((s₀, 0) : ℝ × ℝ) ∈ stripBox := by
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨by norm_num, by norm_num⟩
  have hq₀ : G (s₀, 0) ∈ (𝓡∂ 2).boundary P :=
    (hGb _ hsb).2 (hs.elim (fun h => Or.inr h.1) fun h => Or.inl h.1)
  rw [hbd] at hq₀
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq₀
  have : Nonempty P := ⟨G (s₀, 0)⟩
  -- the collar
  let line : ℝ × ℝ → ℝ × ℂ := fun z => (z.1, ((-z.2 : ℝ) : ℂ))
  let lineL : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Complex.ofRealCLM.comp (-ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hlineL : ∀ z, HasFDerivAt line lineL z := fun z => lineL.hasFDerivAt
  let Γ : ℝ × ℝ → P := fun z => invFun j (T i (line z))
  have hΓj : ∀ z : ℝ × ℝ, 0 ≤ z.2 → j (Γ z) = T i (line z) := fun z hz => by
    refine invFun_eq (mem_range.1 ?_)
    rw [hrange]
    rcases hz.eq_or_lt with h | h
    · exact Or.inl (mem_iUnion.2 ⟨i, z.1, by simp [line, ← h, T.core]⟩)
    · refine Or.inr ?_
      have hne : ((-z.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_ne_zero.2 h.ne')
      show π (T i (z.1, ((-z.2 : ℝ) : ℂ))) = -1
      rw [hπ i _ _ hne, Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_neg,
        Complex.ofReal_neg, neg_div, div_self (by exact_mod_cast h.ne')]
  let half : Set (ℝ × ℝ) := univ ×ˢ Ici 0
  have hTl : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (T i ∘ line) :=
    (contMDiff_tube_self T i).comp lineL.contDiff.contMDiff
  have hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Γ half :=
    hlift (hTl.contMDiffOn.congr fun z hz => hΓj z hz.2)
  have hΓ0 : Γ (t, 0) = G (s₀, 0) :=
    hj.injective (by rw [hΓj _ le_rfl, ← ht]; simp [line, T.core])
  -- a square that the collar maps into the strip
  let K : ℝ × ℝ → ℝ × ℝ := fun z => H (Γ z)
  have hmem : ∀ y ∈ G '' stripBox, H y ∈ stripBox ∧ G (H y) = y := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hHG p hp]
    exact ⟨hp, rfl⟩
  have hK0 : K (t, 0) = (s₀, 0) := by simp only [K, hΓ0, hHG _ hsb]
  have hev : ∀ᶠ z in 𝓝[half] ((t, 0) : ℝ × ℝ),
      Γ z ∈ G '' stripBox ∧ |(K z).1 - s₀| < 1 / 2 := by
    have h1 : Tendsto Γ (𝓝[half] ((t, 0) : ℝ × ℝ)) (𝓝 (G (s₀, 0))) := hΓ0 ▸
      (hΓ.continuousOn (t, 0) ⟨mem_univ _, le_refl (0 : ℝ)⟩)
    have h2 : Tendsto K (𝓝[half] ((t, 0) : ℝ × ℝ)) (𝓝 (s₀, 0)) := by
      have := ((hH.continuousOn).continuousAt
        (ho.mem_nhds (mem_image_of_mem G hsb))).tendsto.comp h1
      rwa [hHG _ hsb] at this
    refine (h1.eventually (ho.mem_nhds (mem_image_of_mem G hsb))).and ?_
    exact ((continuous_fst.sub continuous_const).abs.tendsto' ((s₀, 0) : ℝ × ℝ) 0
      (by simp)).comp h2 |>.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set r₀ := d / 2 with hr₀def
  have hr₀ : 0 < r₀ := half_pos hd
  let Sq : Set (ℝ × ℝ) := Icc (t - r₀) (t + r₀) ×ˢ Icc 0 r₀
  have hSq : ∀ z ∈ Sq, z ∈ half ∧ Γ z ∈ G '' stripBox ∧ |(K z).1 - s₀| < 1 / 2 := by
    intro z hz
    have hzh : z ∈ half := ⟨mem_univ _, hz.2.1⟩
    refine ⟨hzh, hball ⟨?_, hzh⟩⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine (max_le ?_ ?_).trans_lt (show r₀ < d by linarith)
    · exact abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    · simpa [abs_of_nonneg hz.2.1] using hz.2.2
  have hKs : ContDiffOn ℝ ∞ K Sq :=
    (hH.comp (hΓ.mono fun z hz => (hSq z hz).1) fun z hz => (hSq z hz).2.1).contDiffOn
  have hKbox : ∀ z ∈ Sq, K z ∈ stripBox ∧ G (K z) = Γ z := fun z hz => hmem _ (hSq z hz).2.1
  have hside : ∀ z ∈ Sq, 0 ≤ σ * (s₀ - (K z).1) := fun z hz => by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [(hKbox z hz).1.1.2]
    · linarith [(hKbox z hz).1.1.1]
  have hedge : ∀ x ∈ Icc (t - r₀) (t + r₀), (K (x, 0)).1 = s₀ := fun x hx => by
    have hz : ((x, 0) : ℝ × ℝ) ∈ Sq := ⟨hx, le_rfl, hr₀.le⟩
    obtain ⟨hb, hGK⟩ := hKbox _ hz
    have hbdy : G (K (x, 0)) ∈ (𝓡∂ 2).boundary P := by
      rw [hGK, hbd, mem_preimage, hΓj _ le_rfl]
      exact mem_iUnion.2 ⟨i, x, by simp [line, T.core]⟩
    have habs := abs_lt.1 (hSq _ hz).2.2
    rcases (hGb _ hb).1 hbdy with h | h <;> rcases hs with ⟨h', -⟩ | ⟨h', -⟩ <;>
      linarith [habs.1, habs.2]
  -- the differential at the corner
  have h00 : ((t, 0) : ℝ × ℝ) ∈ Sq := ⟨⟨by linarith, by linarith⟩, le_rfl, hr₀.le⟩
  have hSqu : UniqueDiffOn ℝ Sq :=
    (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc hr₀)
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderivWithin ℝ K Sq (t, 0)
  have hA : HasFDerivWithinAt K A Sq (t, 0) :=
    (hKs.differentiableOn (by simp) _ h00).hasFDerivWithinAt
  have hAinj : Injective A := by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (T i ∘ line) Sq (t, 0)
        ((mfderiv (𝓘(ℝ, ℝ × ℂ)) (𝓡 3) (T i) (line (t, 0))).comp lineL) :=
      (((contMDiff_tube_self T i _).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp _ (hlineL _).hasMFDerivAt).hasMFDerivWithinAt
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (j ∘ G) stripBox (K (t, 0)) := by
      rw [hK0]
      exact ((hjs.comp_contMDiffOn hG) _ hsb).mdifferentiableWithinAt (by simp)
    have h3 := h2.hasMFDerivWithinAt.comp (t, 0) hA.hasMFDerivWithinAt fun z hz => (hKbox z hz).1
    have heq : ∀ z ∈ Sq, (T i ∘ line) z = ((j ∘ G) ∘ K) z := fun z hz => by
      simp only [comp_apply, (hKbox z hz).2, hΓj z (hSq z hz).1.2]
    have h4 := h3.congr_of_eventuallyEq (f₁ := T i ∘ line)
      (eventually_nhdsWithin_of_forall fun z hz => heq z hz) (heq _ h00)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) Sq ((t, 0) : ℝ × ℝ) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hSqu _ h00)
    have h5 := hu.eq h1 h4
    have hinjT : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (line (t, 0))) :=
      injective_mfderiv_tube_self T i _
    intro v v' hv
    have hl : lineL v = lineL v' := hinjT (by
      have e1 := congrArg (fun D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D v) h5
      have e2 := congrArg (fun D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D v') h5
      refine e1.trans (Eq.trans ?_ e2.symm)
      exact congrArg (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (j ∘ G) stripBox (K (t, 0))) hv)
    obtain ⟨a1, a2⟩ := Prod.ext_iff.1 hl
    exact Prod.ext a1 (neg_inj.1 (Complex.ofReal_injective a2))
  have hA10 : (A (1, 0)).1 = 0 := by
    have hγ : HasDerivWithinAt (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (1, 0) (Icc (t - r₀) (t + r₀)) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt
    have hmap : MapsTo (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (Icc (t - r₀) (t + r₀)) Sq :=
      fun x hx => ⟨hx, le_rfl, hr₀.le⟩
    have h := (hasFDerivAt_fst.comp_hasDerivWithinAt t
      (hA.comp_hasDerivWithinAt t hγ hmap))
    have hc : HasDerivWithinAt (Prod.fst ∘ K ∘ fun x : ℝ => ((x, 0) : ℝ × ℝ)) (0 : ℝ)
        (Icc (t - r₀) (t + r₀)) t :=
      (hasDerivWithinAt_const t _ s₀).congr (fun x hx => hedge x hx) (hedge t h00.1)
    exact (uniqueDiffOn_Icc (by linarith) t h00.1).eq_deriv _ h hc
  set a := (A (1, 0)).2 with hadef
  have ha : a ≠ 0 := fun h => one_ne_zero (α := ℝ) <|
    congrArg Prod.fst (hAinj (show A (1, 0) = A 0 by rw [map_zero]; exact Prod.ext hA10 h))
  set b := -(σ * (A (0, 1)).1) with hbdef
  have hb : 0 < b := by
    have hne : b ≠ 0 := fun h => by
      have h1 : (A (0, 1)).1 = 0 := by
        rcases hs with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [hbdef, e] at h <;> linarith
      have h2 : A (0, 1) = A (((A (0, 1)).2 / a) • ((1, 0) : ℝ × ℝ)) := by
        rw [map_smul]
        exact Prod.ext (by simp [h1, hA10]) (by simp [← hadef, ha])
      have h3 := congrArg Prod.snd (hAinj h2)
      simp at h3
    refine lt_of_le_of_ne ?_ hne.symm
    have hγ : HasDerivWithinAt (fun y : ℝ => ((t, y) : ℝ × ℝ)) (0, 1) (Icc 0 r₀) 0 :=
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id 0)).hasDerivWithinAt
    have hmap : MapsTo (fun y : ℝ => ((t, y) : ℝ × ℝ)) (Icc 0 r₀) Sq := fun y hy => ⟨h00.1, hy⟩
    have h : HasDerivWithinAt (fun y : ℝ => σ * (s₀ - (K (t, y)).1)) b (Icc 0 r₀) 0 := by
      rw [hbdef, ← mul_neg]
      exact ((hasFDerivAt_fst.comp_hasDerivWithinAt (0 : ℝ)
        (hA.comp_hasDerivWithinAt (0 : ℝ) hγ hmap)).const_sub s₀).const_mul σ
    have hne' : (𝓝[Icc (0 : ℝ) r₀ \ {0}] (0 : ℝ)).NeBot := by
      rw [Icc_sdiff_left]
      rw [nhdsWithin_Ioc_eq_nhdsGT hr₀]
      infer_instance
    refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 h) ?_
    have : (Icc (0 : ℝ) r₀ \ {0}) ∈ 𝓝[Icc 0 r₀ \ {0}] (0 : ℝ) := self_mem_nhdsWithin
    filter_upwards [this] with y hy
    rw [slope_def_field, hK0]
    have hy0 : 0 < y := lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)
    simp only [sub_self, mul_zero, sub_zero]
    exact div_nonneg (hside _ ⟨h00.1, hy.1⟩) hy0.le
  -- the scaled coordinates
  set k := 1 / b with hkdef
  set c := σ / a with hcdef
  set β := -(k * σ * (A (0, 1)).2) with hβdef
  have hσ : σ * σ = 1 := by rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  let m : ℝ × ℝ → ℝ × ℝ := fun p => (t + σ * c * p.2, k * (σ * (s₀ - p.1)))
  set r := min r₀ (min (r₀ * |a|) (r₀ * b)) with hrdef
  have hr : 0 < r := lt_min hr₀ (lt_min (by positivity) (by positivity))
  have hσc : σ * c = 1 / a := by rw [hcdef]; field_simp; linarith [hσ]
  have hmSq : ∀ p ∈ endBox s₀ σ r, m p ∈ Sq := by
    intro p hp
    refine ⟨?_, mul_nonneg (by positivity) hp.1.1, ?_⟩
    · have : |σ * c * p.2| ≤ r₀ := by
        rw [hσc, one_div, ← div_eq_inv_mul, abs_div, div_le_iff₀ (abs_pos.2 ha)]
        exact (abs_le.2 hp.2).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨by simp only [m]; linarith [(abs_le.1 this).1],
        by simp only [m]; linarith [(abs_le.1 this).2]⟩
    · show k * (σ * (s₀ - p.1)) ≤ r₀
      rw [hkdef, one_div, ← div_eq_inv_mul, div_le_iff₀ hb]
      exact hp.1.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  let mL : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((σ * c) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-(k * σ)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hm : ∀ p, HasFDerivAt m mL p := fun p => by
    refine HasFDerivAt.prodMk ((hasFDerivAt_snd.const_mul (σ * c)).const_add t) ?_
    have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub s₀).const_mul (k * σ)
    rw [smul_neg, ← neg_smul] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun q => by ring)
  let N : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ - β • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let R : ℝ × ℝ → ℝ × ℝ := fun p => N (K (m p) - (s₀, 0)) + (s₀, 0) - p
  have hc0 : ((s₀, 0) : ℝ × ℝ) ∈ endBox s₀ σ r := ⟨by simp [hr.le], by simp [hr.le]⟩
  have hm0 : m (s₀, 0) = (t, 0) := by simp [m]
  have hRs : ContDiffOn ℝ ∞ R (endBox s₀ σ r) :=
    ((N.contDiff.comp_contDiffOn ((hKs.comp (by fun_prop) hmSq).sub contDiffOn_const)).add
      contDiffOn_const).sub contDiffOn_id
  refine ⟨i, t, c, k, β, r, R, ?_, by positivity, hr, ?_, fun u hu => ?_, hRs, ?_, fun p hp => ?_⟩
  · rw [hcdef]
    exact div_ne_zero (by rintro rfl; simp at hσ) ha
  · simp [R, hm0, hK0]
  · have hz : ((s₀, u) : ℝ × ℝ) ∈ endBox s₀ σ r := ⟨by simp [hr.le], hu⟩
    have hmu : m (s₀, u) = (t + σ * c * u, 0) := by simp [m]
    simp only [R, hmu, N, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      Prod.fst_add, Prod.fst_sub]
    rw [hedge _ (hmu ▸ (hmSq _ hz)).1]
    ring
  · refine fun η hη => exists_small_of_fderivWithin_eq_zero hs hr hRs ?_ hη
    have hAm : HasFDerivWithinAt (fun p => K (m p)) (A.comp mL) (endBox s₀ σ r) (s₀, 0) :=
      (hm0.symm ▸ hA : HasFDerivWithinAt K A Sq (m (s₀, 0))).comp _ (hm _).hasFDerivWithinAt hmSq
    have h := ((N.hasFDerivAt.comp_hasFDerivWithinAt _ (hAm.sub_const (s₀, 0))).add_const
      (s₀, 0)).sub (hasFDerivWithinAt_id (s₀, 0) (endBox s₀ σ r))
    refine (h.fderivWithin ((convex_endBox hs hr).2 _ hc0)).trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : A (mL v) = (σ * c * v.2) • A (1, 0) + (-(k * σ) * v.1) • A (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp [mL]
    have hb' : (A (0, 1)).1 = -(σ * b) := by rw [hbdef, mul_neg, ← mul_assoc, hσ, one_mul, neg_neg]
    ext <;> simp [N, hv, hA10, ← hadef, hb', hσc, hβdef, hkdef] <;> field_simp
    · linear_combination v.1 * hσ
    · linear_combination σ * v.1 * (A (0, 1)).2 * hσ
  · have hbox : endShear s₀ β (p + R p) = K (m p) := by
      ext <;> simp [endShear, R, N]
    rw [hbox]
    obtain ⟨h1, h2⟩ := hKbox _ (hmSq p hp)
    exact ⟨h1, by rw [h2, hΓj _ (hSq _ (hmSq p hp)).1.2]⟩

end FarFloer.Contact
