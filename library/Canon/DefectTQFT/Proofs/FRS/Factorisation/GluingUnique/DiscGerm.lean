/-
The common straight model of the two sides of a glued disc.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.CouponChart
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.DiscPlane
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.DiscSides
import Canon.Lemmas.RibbonGraph.InManifold
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Straight models of glued discs

In the chart of a coupon each point of the disc has the velocity of the upper side.  Moving by it
forwards gives the upper side and backwards the lower one, up to changes of parameters of the half
spaces that fix the disc and carry the strips under the coupon to themselves.

## Main results

* `DefectTQFT.FRS.IsGluingParam.exists_discGerm`.
-/

open CategoryTheory DGGPR RibbonGraphB Set Filter Topology Function
open Metric (ball)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ : ℝ}

theorem side_true : side true = 1 := if_pos rfl

theorem side_false : side false = -1 := if_neg Bool.false_ne_true

namespace IsGluingParam

/-- A side over a coupon at the depth `s` runs in the coupon. -/
theorem capSide_meridianPt (h : IsGluingParam P glue N q δ) (i : Fin P.num) {b : Bool} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 4)) (a : unitSquare)
    (ha : (a : ℝ × ℝ).2 = 1 / 2 + 2 * side b * s) :
    P.capSide q i b (s, meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2))) = P.couponSquare q δ i a := by
  have hw : meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    discSegment_subset_ball h.width (mem_image_of_mem _ ⟨by nlinarith [a.2.1.1, h.width.1],
      by nlinarith [a.2.1.2, h.width.1]⟩)
  rw [ArcPairs.couponSquare_eq_capSide q δ i a]
  cases b
  · rw [side_false] at ha
    rw [if_pos (by linarith [hs.1]), show (1 : ℝ) / 4 - (a : ℝ × ℝ).2 / 2 = s by linarith]
  · rw [side_true] at ha
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [if_pos (by linarith), show (1 : ℝ) / 4 - (a : ℝ × ℝ).2 / 2 = 0 by linarith,
        h.capSide_zero hw]
    · rw [if_neg (by linarith), show ((a : ℝ × ℝ).2 - 1 / 2) / 2 = s by linarith]

/-- Every point of a coupon is on one of the sides. -/
theorem exists_capSide_eq (h : IsGluingParam P glue N q δ) (i : Fin P.num) (a : unitSquare) :
    ∃ b, ∃ s ∈ Icc (0 : ℝ) (1 / 4),
      P.capSide q i b (s, meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2))) = P.couponSquare q δ i a := by
  have h0 := a.2.2.1
  have h1 := a.2.2.2
  rcases le_total (a : ℝ × ℝ).2 (1 / 2) with hle | hle
  · exact ⟨false, 1 / 4 - (a : ℝ × ℝ).2 / 2, ⟨by linarith, by linarith⟩,
      h.capSide_meridianPt i ⟨by linarith, by linarith⟩ a (by rw [side_false]; ring)⟩
  · exact ⟨true, ((a : ℝ × ℝ).2 - 1 / 2) / 2, ⟨by linarith, by linarith⟩,
      h.capSide_meridianPt i ⟨by linarith, by linarith⟩ a (by rw [side_true]; ring)⟩

/-- **Where the two sides meet their velocities point to opposite sides.**  A vector that a side
carries to the signed velocity of the upper side points into the half space. -/
theorem fst_pos_of_fderiv_eq (h : IsGluingParam P glue N q δ) (i : Fin P.num)
    (Φ : PartialDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ((ℝ × ℝ) × ℝ) N.toBordismB.carrier ∞)
    {F : Bool → ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ}
    {O : Bool → Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hO : ∀ b, IsOpen (O b)) (hOs : ∀ b, O b ⊆ Ioo (-(1 / 4)) (1 / 4) ×ˢ ball 0 1)
    (hFf : ∀ b, ∀ z ∈ O b, 0 ≤ z.1 →
      P.capSide q i b z ∈ Φ.target ∧ F b z = Φ.toPartialEquiv.symm (P.capSide q i b z))
    {Θ : PartialDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (ℝ × EuclideanSpace ℝ (Fin 2)) ((ℝ × ℝ) × ℝ) ∞}
    (hΘ : (Θ : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ) = F true) (hΘO : Θ.source ⊆ O true)
    (hF : ∀ b, ContDiff ℝ ∞ (F b)) {w : EuclideanSpace ℝ (Fin 2)} (hwt : ((0 : ℝ), w) ∈ Θ.source)
    (hwf : ((0 : ℝ), w) ∈ O false) (hinj : Injective (fderiv ℝ (F true) (0, w)))
    (heq : ∀ᶠ u in 𝓝 w, F true (0, u) = F false (0, u)) (b : Bool)
    {v : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hv : fderiv ℝ (F b) (0, w) v = side b • fderiv ℝ (F true) (0, w) (1, 0)) : 0 < v.1 := by
  cases b
  swap
  · rw [side_true, one_smul] at hv
    rw [hinj hv]
    exact one_pos
  rw [side_false, neg_one_smul] at hv
  set M : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun z => Θ.toPartialEquiv.symm (F false z)
  have he : F false (0, w) = F true (0, w) := (heq.self_of_nhds).symm
  have ht : F false (0, w) ∈ Θ.target := by
    rw [he, ← hΘ]; exact Θ.map_source hwt
  have hM0 : M (0, w) = (0, w) := by
    simp only [M, he, ← hΘ]; exact Θ.left_inv hwt
  have hdM : DifferentiableAt ℝ M (0, w) :=
    ((Θ.contMDiffOn_invFun.contMDiffAt (Θ.open_target.mem_nhds ht)).mdifferentiableAt
      (by simp)).differentiableAt.comp _ ((hF false).differentiable (by simp) _)
  have hev : (fun z => F true (M z)) =ᶠ[𝓝 (0, w)] F false :=
    ((hF false).continuous.continuousAt.eventually (Θ.open_target.eventually_mem ht)).mono
      fun z hz => by
        have := Θ.right_inv hz
        rwa [show (Θ.toPartialEquiv : _ → (ℝ × ℝ) × ℝ) = F true from hΘ] at this
  have hchain : ∀ x, fderiv ℝ (F true) (0, w) (fderiv ℝ M (0, w) x) =
      fderiv ℝ (F false) (0, w) x := fun x => by
    rw [← hev.fderiv_eq, fderiv_fun_comp _ ((hF true).differentiable (by simp) _) hdM, hM0]
    rfl
  set a := (fderiv ℝ M (0, w) (1, 0)).1
  have ha : a ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hd : HasDerivAt (fun s : ℝ => (M (s, w)).1) a 0 :=
      hasDerivAt_apply_comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
        (c := fun s => (s, w)) hdM ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 w))
    have hline : Continuous fun s : ℝ => (s, w) := continuous_id.prodMk continuous_const
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (M (s, w)).1 ∧ (s, w) ∈ O false ∧
        F false (s, w) ∈ Θ.target := by
      refine Filter.Eventually.and ?_ (nhdsWithin_le_nhds
        ((hline.continuousAt.eventually ((hO false).eventually_mem hwf)).and
          (((hF false).continuous.comp hline).continuousAt.eventually
            (Θ.open_target.eventually_mem ht))))
      filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono 0 fun s (hs : 0 < s) => hs.ne')).eventually (lt_mem_nhds hpos),
        self_mem_nhdsWithin] with s hsl (hs : 0 < s)
      rw [slope_def_field, hM0, sub_zero, sub_zero] at hsl
      exact (div_pos_iff_of_pos_right hs).1 hsl
    obtain ⟨s, ⟨hMs, hsO, hsT⟩, hs⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨hf1, hf2⟩ := hFf false _ hsO (le_of_lt hs)
    have hMO := hΘO (Θ.map_target hsT)
    obtain ⟨ht1, ht2⟩ := hFf true _ hMO hMs.le
    have e := Φ.toPartialEquiv.symm.injOn ht1 hf1 (ht2.symm.trans ((by
      rw [← hΘ]; exact Θ.right_inv hsT : F true (M (s, w)) = F false (s, w)).trans hf2))
    have hbd := (hOs true hMO)
    have hbd' := (hOs false hsO)
    exact Bool.noConfusion ((h.capSide_eq ⟨hMs.le, by linarith [hbd.1.2]⟩ hbd.2
      ⟨le_of_lt hs, by linarith [hbd'.1.2]⟩ hbd'.2 e).2.2 hMs.ne')
  have hDv : fderiv ℝ M (0, w) v = -(1, 0) :=
    hinj (by rw [hchain, hv, map_neg])
  have hfix : ∀ u, fderiv ℝ M (0, w) (0, u) = (0, u) := fun u => by
    refine (fderiv_apply_inr_eq hdM differentiableAt_id ?_ u).trans (by simp)
    filter_upwards [heq, (continuous_const.prodMk continuous_id).continuousAt.eventually
      (Θ.open_source.eventually_mem hwt)] with x hx hxs
    show Θ.toPartialEquiv.symm (F false ((0 : ℝ), x)) = _
    rw [← hx, ← hΘ]
    exact Θ.left_inv hxs
  have hsplit : v = v.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) + (0, v.2) := by simp
  rw [hsplit, map_add, map_smul, hfix] at hDv
  have e1 : v.1 * a = -1 := by simpa using congrArg Prod.fst hDv
  nlinarith

/-- **The straight model of a glued disc.** -/
theorem exists_discGerm (h : IsGluingParam P glue N q δ) (i : Fin P.num) :
    ∃ (β : ℝ × EuclideanSpace ℝ (Fin 2) → N.toBordismB.carrier)
      (g : Bool → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2))
      (ε : ℝ) (W : Set (EuclideanSpace ℝ (Fin 2))),
      0 < ε ∧ IsOpen W ∧ discSegment δ ⊆ W ∧ W ⊆ ball 0 1 ∧
      InjOn β (Ioo (-ε) ε ×ˢ W) ∧
      (∀ z ∈ Ioo (-ε) ε ×ˢ W,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞ β z) ∧
      ∀ b, ContDiffOn ℝ ∞ (g b) (Ioo (-ε) ε ×ˢ W) ∧ (∀ w ∈ W, g b (0, w) = (0, w)) ∧
        (∀ w ∈ discSegment δ, 0 < (fderiv ℝ (g b) (0, w) (1, 0)).1) ∧
        ∀ s ∈ Ico 0 ε, ∀ w ∈ W, (g b (s, w)).1 ∈ Icc (0 : ℝ) 1 ∧ (g b (s, w)).2 ∈ ball 0 1 ∧
          P.capSide q i b (g b (s, w)) = β (side b * s, w) ∧
          (w ∈ discSegment δ → (g b (s, w)).2 ∈ discSegment δ) ∧
          ((w = meridianPt (-(δ / 2)) ∨ w = meridianPt (δ / 2)) → (g b (s, w)).2 = w) := by
  classical
  obtain ⟨hδ0, hδ1⟩ := h.width
  have hδ : δ ≠ 0 := hδ0.ne'
  obtain ⟨Φ, ρ, hsrc, hΦ, hbase⟩ := exists_couponChart N.graph
    (w := (P.couponSquare q δ i, Arrow.mk (P.coupon i)))
    (by rw [h.figure_snd]; exact ⟨i, rfl, IsSameCoupon.refl _⟩)
  replace hΦ : ∀ a, P.couponSquare q δ i a = Φ ((ρ a : ℝ × ℝ), 0) := hΦ
  -- the points over the middle of a side
  have hpt : ∀ b, ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ x ∈ Icc (-(δ / 2)) (δ / 2), ∃ a : unitSquare,
      (a : ℝ × ℝ) = (x / δ + 1 / 2, 1 / 2 + 2 * side b * s) ∧
      P.capSide q i b (s, meridianPt x) = Φ ((ρ a : ℝ × ℝ), 0) := by
    intro b s hs x hx
    have hb : side b = 1 ∨ side b = -1 := by cases b <;> simp [side]
    have hmem : (x / δ + 1 / 2, 1 / 2 + 2 * side b * s) ∈ unitSquare := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : -(1 / 2) ≤ x / δ := (le_div_iff₀ hδ0).2 (by linarith [hx.1])
        linarith
      · have : x / δ ≤ 1 / 2 := (div_le_iff₀ hδ0).2 (by linarith [hx.2])
        linarith
      · rcases hb with e | e <;> rw [e] <;> exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    refine ⟨⟨_, hmem⟩, rfl, ?_⟩
    have e := h.capSide_meridianPt i hs ⟨_, hmem⟩ rfl
    rw [show δ * (x / δ + 1 / 2 - 1 / 2) = x by field_simp; ring] at e
    rw [e, hΦ]
  have hK : ∀ b, ∀ w ∈ discSegment δ, P.capSide q i b ((0 : ℝ), w) ∈ Φ.target := by
    rintro b _ ⟨x, hx, rfl⟩
    obtain ⟨a, -, e⟩ := hpt b 0 ⟨le_rfl, by norm_num⟩ x hx
    rw [e]
    exact Φ.map_source (hsrc _ (ρ a).2)
  choose F O hO hKO hOs hF hFf hFd using fun b => h.exists_sideExtension i b Φ (hK b)
  have hplane : ∀ b, ∀ s x, 0 ≤ s → x ∈ Icc (-(δ / 2)) (δ / 2) → (s, meridianPt x) ∈ O b →
      ∃ a : unitSquare, (a : ℝ × ℝ) = (x / δ + 1 / 2, 1 / 2 + 2 * side b * s) ∧
        F b (s, meridianPt x) = ((ρ a : ℝ × ℝ), 0) := by
    intro b s x hs hx hO'
    obtain ⟨a, ha, e⟩ := hpt b s ⟨hs, by linarith [(hOs b hO').1.2]⟩ x hx
    refine ⟨a, ha, ?_⟩
    rw [(hFf b _ hO' hs).2, e]
    exact Φ.left_inv (hsrc _ (ρ a).2)
  -- inverses of the two continuations
  have hKc : IsCompact ((fun w : EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), w)) '' discSegment δ) :=
    (isCompact_discSegment δ).image (continuous_const.prodMk continuous_id)
  have hopenBij : ∀ {f : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ}, ContDiff ℝ ∞ f →
      ∀ z ∈ interior {z | Bijective (fderiv ℝ f z)},
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ f z := by
    intro f hf z hz
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hf.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact interior_subset (s := {z | Bijective (fderiv ℝ f z)}) hz
  have hbijNhd : ∀ {f : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ}, ContDiff ℝ ∞ f →
      ∀ z, Bijective (fderiv ℝ f z) → z ∈ interior {z | Bijective (fderiv ℝ f z)} := by
    intro f hf z hz
    refine mem_interior_iff_mem_nhds.2 ((Manifold.eventually_bijective_mfderiv
      ((hf.contMDiff.contMDiffAt (x := z)).of_le (by simp)) ?_).mono fun y hy => ?_)
    · rwa [mfderiv_eq_fderiv]
    · rwa [mfderiv_eq_fderiv] at hy
  have hΘ : ∀ b, ∃ Θ : PartialDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, (ℝ × ℝ) × ℝ) (ℝ × EuclideanSpace ℝ (Fin 2)) ((ℝ × ℝ) × ℝ) ∞,
      (∀ w ∈ discSegment δ, ((0 : ℝ), w) ∈ Θ.source) ∧ Θ.source ⊆ O b ∧
        (Θ : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ) = F b := by
    intro b
    obtain ⟨Θ, h1, h2, h3⟩ := exists_partialDiffeomorph_near_compact (f := F b) hKc (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ e
        obtain ⟨a, ha, ea⟩ := hplane b 0 x le_rfl hx (hKO b _ (mem_image_of_mem _ hx))
        obtain ⟨c, hc, ec⟩ := hplane b 0 y le_rfl hy (hKO b _ (mem_image_of_mem _ hy))
        rw [ea, ec] at e
        have e' := congrArg Subtype.val (ρ.injective (Subtype.ext (congrArg Prod.fst e :)))
        rw [ha, hc] at e'
        have e'' : x / δ = y / δ := by simpa using congrArg Prod.fst e'
        rw [(div_left_inj' hδ).1 e''])
      ((hO b).inter (isOpen_interior (s := {z | Bijective (fderiv ℝ (F b) z)})))
      (by rintro _ ⟨w, hw, rfl⟩
          exact ⟨hKO b w hw, hbijNhd (hF b) _ (hFd b w (hKO b w hw))⟩)
      (fun z hz => hopenBij (hF b) z hz.2)
    exact ⟨Θ, fun w hw => h1 ⟨w, hw, rfl⟩, h2.trans inter_subset_left, h3⟩
  choose Θ hΘK hΘO hΘF using hΘ
  have hsame : ∀ b w, ((0 : ℝ), w) ∈ O b → ((0 : ℝ), w) ∈ O true →
      F b (0, w) = F true (0, w) := fun b w hb ht => by
    rw [(hFf b _ hb le_rfl).2, (hFf true _ ht le_rfl).2, h.capSide_zero (hOs true ht).2]
  -- the straight model
  set V : EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ := fun w => fderiv ℝ (F true) (0, w) (1, 0)
  set B : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ :=
    fun z => F true (0, z.2) + z.1 • V z.2
  have hV : ContDiff ℝ ∞ V :=
    (((hF true).fderiv_right (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hB : ContDiff ℝ ∞ B :=
    ((hF true).comp (contDiff_const.prodMk contDiff_snd)).add
      (contDiff_fst.smul (hV.comp contDiff_snd))
  have hBd : ∀ w v, fderiv ℝ B (0, w) v = fderiv ℝ (F true) (0, w) v := by
    intro w v
    have h0 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), z.2))
        ((0 : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) (0, w) :=
      (hasFDerivAt_const (0 : ℝ) _).prodMk hasFDerivAt_snd
    have h1 := (((hF true).differentiable (by simp) _).hasFDerivAt.comp ((0 : ℝ), w) h0).add
      ((hasFDerivAt_fst (p := ((0 : ℝ), w))).smul
        (((hV.differentiable (by simp) w).hasFDerivAt).comp ((0 : ℝ), w) hasFDerivAt_snd))
    rw [show fderiv ℝ B (0, w) = _ from h1.fderiv]
    obtain ⟨s, u⟩ := v
    show fderiv ℝ (F true) (0, w) (0, u) + ((0 : ℝ) • fderiv ℝ V w u + s • V w) = _
    rw [zero_smul, zero_add, ← map_smul, ← map_add]
    simp
  have hBzero : ∀ w, B (0, w) = F true (0, w) := fun w => by simp [B]
  obtain ⟨Ξ, hΞK, hΞs, hΞB⟩ := exists_partialDiffeomorph_near_compact (f := B) hKc
    (fun z hz z' hz' e => by
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨w', hw', rfl⟩ := hz'
      simp only [hBzero] at e
      rw [← hΘF true] at e
      exact (Θ true).toPartialEquiv.injOn (hΘK true w hw) (hΘK true w' hw') e)
    ((hB.continuous.isOpen_preimage _ Φ.open_source).inter
      (isOpen_interior (s := {z | Bijective (fderiv ℝ B z)})))
    (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨a, -, ea⟩ := hplane true 0 x le_rfl hx (hKO true _ (mem_image_of_mem _ hx))
        refine ⟨?_, hbijNhd hB _ ?_⟩
        · show B _ ∈ Φ.source
          rw [hBzero, ea]
          exact hsrc _ (ρ a).2
        · rw [show (fderiv ℝ B (0, meridianPt x) : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ) =
            fderiv ℝ (F true) (0, meridianPt x) from funext (hBd _)]
          exact hFd true _ (hKO true _ (mem_image_of_mem _ hx)))
    (fun z hz => hopenBij hB z hz.2)
  set g : Bool → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun b z => (Θ b).toPartialEquiv.symm (B (side b * z.1, z.2)) with hg
  have hscale : ∀ b, ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (side b * z.1, z.2) :=
    fun b => (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  -- a first neighbourhood
  set U₁ : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {z | ∀ b, ((0 : ℝ), z.2) ∈ (Θ b).source ∧ (side b * z.1, z.2) ∈ Ξ.source ∧
      B (side b * z.1, z.2) ∈ (Θ b).target}
  have hU₁ : IsOpen U₁ := by
    rw [show U₁ = ⋂ b, {z : ℝ × EuclideanSpace ℝ (Fin 2) | ((0 : ℝ), z.2) ∈ (Θ b).source ∧
      (side b * z.1, z.2) ∈ Ξ.source ∧ B (side b * z.1, z.2) ∈ (Θ b).target} from
        (Set.ext fun z => by simp [U₁])]
    exact isOpen_iInter_of_finite fun b =>
      ((Θ b).open_source.preimage (continuous_const.prodMk continuous_snd)).inter
        ((Ξ.open_source.preimage (hscale b).continuous).inter
          ((Θ b).open_target.preimage (hB.continuous.comp (hscale b).continuous)))
  have hK₁ : ∀ w ∈ discSegment δ, ((0 : ℝ), w) ∈ U₁ := fun w hw b => by
    refine ⟨hΘK b w hw, by rw [mul_zero]; exact hΞK ⟨w, hw, rfl⟩, ?_⟩
    rw [mul_zero, hBzero, ← hsame b w (hKO b w hw) (hKO true w hw), ← hΘF b]
    exact (Θ b).map_source (hΘK b w hw)
  have hgs : ∀ b, ContDiffOn ℝ ∞ (g b) U₁ := fun b =>
    ((Θ b).contMDiffOn_invFun.comp (hB.comp (hscale b)).contMDiff.contMDiffOn
      fun z hz => (hz b).2.2).contDiffOn
  have hgd : ∀ b, ∀ z ∈ U₁, DifferentiableAt ℝ (g b) z := fun b z hz =>
    ((hgs b).contDiffAt (hU₁.mem_nhds hz)).differentiableAt (by simp)
  have hgF : ∀ b, ∀ z ∈ U₁, F b (g b z) = B (side b * z.1, z.2) := fun b z hz => by
    rw [← hΘF b]
    exact (Θ b).right_inv (hz b).2.2
  have hg0 : ∀ b w, ((0 : ℝ), w) ∈ U₁ → g b (0, w) = (0, w) := fun b w hw => by
    simp only [hg, mul_zero, hBzero]
    rw [← hsame b w (hΘO b (hw b).1) (hΘO true (hw true).1), ← hΘF b]
    exact (Θ b).left_inv (hw b).1
  have hgu : ∀ b w, ((0 : ℝ), w) ∈ U₁ → ∀ v, fderiv ℝ (g b) (0, w) (0, v) = (0, v) := fun b w hw v =>
    (fderiv_apply_inr_eq (hgd b _ hw) differentiableAt_id
      (((continuous_const.prodMk continuous_id).continuousAt.eventually
        (hU₁.eventually_mem hw)).mono fun u hu => hg0 b u hu) v).trans (by simp)
  have hgpos : ∀ b, ∀ w ∈ discSegment δ, 0 < (fderiv ℝ (g b) (0, w) (1, 0)).1 := by
    intro b w hw
    refine h.fst_pos_of_fderiv_eq i Φ hO hOs hFf (hΘF true)
      (hΘO true) hF (hΘK true w hw) (hKO false w hw) (hFd true w (hKO true w hw)).1 ?_ b ?_
    · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
        (((hO true).inter (hO false)).eventually_mem ⟨hKO true w hw, hKO false w hw⟩)] with u hu
      exact (hsame false u hu.2 hu.1).symm
    · have e : (fun z => F b (g b z)) =ᶠ[𝓝 ((0 : ℝ), w)] fun z => B (side b * z.1, z.2) :=
        (hU₁.eventually_mem (hK₁ w hw)).mono fun z hz => hgF b z hz
      have e2 := congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ) × ℝ => L (1, 0)) e.fderiv_eq
      rw [fderiv_fun_comp _ ((hF b).differentiable (by simp) _) (hgd b _ (hK₁ w hw)),
        hg0 b w (hK₁ w hw), fderiv_fun_comp _ (hB.differentiable (by simp) _)
          ((hscale b).differentiable (by simp) _)] at e2
      refine e2.trans ?_
      simp only [ContinuousLinearMap.comp_apply, mul_zero]
      rw [hBd, ← map_smul]
      refine congrArg (fderiv ℝ (F true) (0, w)) ?_
      have h1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (side b * z.1, z.2))
          ((side b • ContinuousLinearMap.fst ℝ ℝ _).prod
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) (0, w) :=
        (hasFDerivAt_fst.const_mul (side b)).prodMk hasFDerivAt_snd
      rw [h1.fderiv]
      simp
  -- the coupon in the model
  have hflat : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), ∀ σ, (B (σ, meridianPt x)).2 = 0 := by
    intro x hx σ
    have hxO := hKO true _ (mem_image_of_mem meridianPt hx)
    obtain ⟨a, -, ea⟩ := hplane true 0 x le_rfl hx hxO
    have hV0 : (V (meridianPt x)).2 = 0 := by
      refine fderiv_apply_one_zero_eq_zero ((hF true).differentiable (by simp) _)
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (c := 0) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((continuous_id.prodMk continuous_const).continuousAt.eventually
          ((hO true).eventually_mem hxO))] with s hs hsO
      obtain ⟨c, -, ec⟩ := hplane true s x hs hx hsO
      exact congrArg Prod.snd ec
    simp only [B, Prod.snd_add, Prod.smul_snd, hV0, smul_zero, add_zero, ea]
  have hedge : ∀ x, (x = -(δ / 2) ∨ x = δ / 2) →
      ((B (0, meridianPt x)).1.1 = 0 ∨ (B (0, meridianPt x)).1.1 = 1) ∧
      ∀ σ, (B (σ, meridianPt x)).1.1 = (B (0, meridianPt x)).1.1 := by
    intro x hx
    have hxI : x ∈ Icc (-(δ / 2)) (δ / 2) := by
      rcases hx with rfl | rfl <;> constructor <;> linarith
    have hx01 : x / δ + 1 / 2 = 0 ∨ x / δ + 1 / 2 = 1 := by
      rcases hx with rfl | rfl
      · left; field_simp; ring
      · right; field_simp; ring
    have hxO := hKO true _ (mem_image_of_mem meridianPt hxI)
    have hval : ∀ s, 0 ≤ s → (s, meridianPt x) ∈ O true →
        (F true (s, meridianPt x)).1.1 = 0 ∨ (F true (s, meridianPt x)).1.1 = 1 := by
      intro s hs hsO
      obtain ⟨a, ha, ea⟩ := hplane true s x hs hxI hsO
      rw [ea]
      have hs4 := (hOs true hsO).1.2
      have ha2 : (a : ℝ × ℝ).2 ∈ Ioo (0 : ℝ) 1 := by
        rw [ha, side_true]; constructor <;> dsimp only <;> linarith
      have hno : (a : ℝ × ℝ) ∉ openSquare := fun hm => by
        have hm1 := hm.1
        rw [ha] at hm1
        rcases hx01 with e | e <;> linarith [hm1.1, hm1.2]
      by_contra hcon
      rw [not_or] at hcon
      exact hno ((mem_openSquare_iff ρ a).1
        ⟨⟨lt_of_le_of_ne (ρ a).2.1.1 (Ne.symm hcon.1), lt_of_le_of_ne (ρ a).2.1.2 hcon.2⟩,
          lt_of_le_of_ne (ρ a).2.2.1 fun e => ha2.1.ne' ((hbase a).1.1 e.symm),
          lt_of_le_of_ne (ρ a).2.2.2 fun e => ha2.2.ne ((hbase a).2.1 e)⟩)
    have h00 := hval 0 le_rfl hxO
    have hV0 : (V (meridianPt x)).1.1 = 0 := by
      refine fderiv_apply_one_zero_eq_zero ((hF true).differentiable (by simp) _)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
        (c := (F true (0, meridianPt x)).1.1) ?_
      have hcont : ContinuousAt (fun s : ℝ => (F true (s, meridianPt x)).1.1) 0 :=
        (continuous_fst.comp (continuous_fst.comp ((hF true).continuous.comp
          (continuous_id.prodMk continuous_const)))).continuousAt
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((continuous_id.prodMk continuous_const).continuousAt.eventually
          ((hO true).eventually_mem hxO)),
        nhdsWithin_le_nhds (hcont.eventually (Metric.ball_mem_nhds _ one_pos))] with s hs hsO hd
      show (F true (s, meridianPt x)).1.1 = _
      rw [Real.dist_eq, abs_lt] at hd
      rcases hval s hs hsO with e | e <;> rcases h00 with e' | e' <;>
        rw [e] at hd ⊢ <;> rw [e'] at hd ⊢ <;> norm_num at hd
    simp [B, hV0, h00]
  -- the final tube
  set U₂ : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    U₁ ∩ ⋂ b, ({z ∈ U₁ | 0 < (fderiv ℝ (g b) z (1, 0)).1} ∩
      {z ∈ U₁ | 0 < (fderiv ℝ (g b) z (0, meridianPt 1)).2 0} ∩
      (fun z => (B (side b * z.1, z.2)).1.2) ⁻¹' Ioo (0 : ℝ) 1)
  have hU₂ : IsOpen U₂ := by
    refine hU₁.inter (isOpen_iInter_of_finite fun b => ?_)
    have hd : ∀ v, ContinuousOn (fun z => fderiv ℝ (g b) z v) U₁ := fun v =>
      ((hgs b).continuousOn_fderiv_of_isOpen hU₁ (by simp)).clm_apply continuousOn_const
    refine ((?_ : IsOpen _).inter ?_).inter (isOpen_Ioo.preimage
      ((continuous_snd.comp continuous_fst).comp (hB.continuous.comp (hscale b).continuous)))
    · exact (continuous_fst.comp_continuousOn (hd _)).isOpen_inter_preimage hU₁ isOpen_Ioi
    · exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).comp_continuousOn
        (hd _)).isOpen_inter_preimage hU₁ isOpen_Ioi
  have hK₂ : ({(0 : ℝ)} : Set ℝ) ×ˢ discSegment δ ⊆ U₂ := by
    rintro ⟨s, w⟩ ⟨rfl : s = 0, hw⟩
    refine ⟨hK₁ w hw, mem_iInter.2 fun b => ⟨⟨⟨hK₁ w hw, hgpos b w hw⟩, hK₁ w hw, ?_⟩, ?_⟩⟩
    · rw [hgu b w (hK₁ w hw)]
      show 0 < meridianPt 1 0
      rw [(meridianPt_apply 1).1]
      exact one_pos
    · obtain ⟨x, hx, rfl⟩ := hw
      obtain ⟨a, ha, ea⟩ := hplane true 0 x le_rfl hx (hKO true _ (mem_image_of_mem _ hx))
      rw [mem_preimage]
      rw [mul_zero, hBzero, ea]
      have ha2 : (a : ℝ × ℝ).2 = 1 / 2 := by rw [ha]; simp
      exact ⟨lt_of_le_of_ne (ρ a).2.2.1 fun e => by
          have := (hbase a).1.1 e.symm; rw [ha2] at this; norm_num at this,
        lt_of_le_of_ne (ρ a).2.2.2 fun e => by
          have := (hbase a).2.1 e; rw [ha2] at this; norm_num at this⟩
  obtain ⟨u, W, hu, hW, h0u, hKW, huW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_discSegment δ) hU₂ hK₂
  have hseg : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), meridianPt x ∈ W := fun x hx =>
    hKW (mem_image_of_mem _ hx)
  have hI0 : (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
  have hIl : -(δ / 2) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨le_rfl, by linarith⟩
  have hIr : δ / 2 ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, le_rfl⟩
  obtain ⟨ε, hε, hεu⟩ : ∃ ε > (0 : ℝ), ∀ s ∈ Ioo (-ε) ε, s ∈ u ∧ ∀ b,
      (B (side b * s, meridianPt 0)).1 ∈ openSquare ∧
      (g b (s, meridianPt (-(δ / 2)))).2 0 < 0 ∧ 0 < (g b (s, meridianPt (δ / 2))).2 0 := by
    have hcoord : ∀ b x, x ∈ Icc (-(δ / 2)) (δ / 2) →
        Tendsto (fun s : ℝ => (g b (s, meridianPt x)).2 0) (𝓝 0) (𝓝 x) := by
      intro b x hx
      have hm := hK₁ _ (mem_image_of_mem meridianPt hx)
      have := (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).continuousAt.comp
        (((hgd b _ hm).continuousAt).comp_of_eq
          ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))) rfl)).tendsto
      simpa [Function.comp_def, hg0 b _ hm, (meridianPt_apply x).1] using this
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ u ∧ ∀ b,
        (B (side b * s, meridianPt 0)).1 ∈ openSquare ∧
        (g b (s, meridianPt (-(δ / 2)))).2 0 < 0 ∧ 0 < (g b (s, meridianPt (δ / 2))).2 0 := by
      refine (hu.eventually_mem (h0u rfl)).and (eventually_all.2 fun b => ?_)
      refine Filter.Eventually.and ?_ (((hcoord b _ hIl).eventually (gt_mem_nhds (by linarith))).and
        ((hcoord b _ hIr).eventually (lt_mem_nhds (by linarith))))
      refine (continuous_fst.comp (hB.continuous.comp ((hscale b).continuous.comp
        (continuous_id.prodMk continuous_const)))).continuousAt.eventually
          ((isOpen_Ioo.prod isOpen_Ioo).eventually_mem ?_)
      obtain ⟨a, ha, ea⟩ := hplane true 0 0 le_rfl hI0 (hKO true _ (mem_image_of_mem _ hI0))
      show (B (side b * 0, meridianPt 0)).1 ∈ openSquare
      rw [mul_zero, hBzero, ea]
      exact (mem_openSquare_iff ρ a).2 (by rw [ha]; constructor <;> simp <;> norm_num)
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε, hε, fun s hs => hεs (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)⟩
  have htube : ∀ s ∈ Ioo (-ε) ε, ∀ w ∈ W, (s, w) ∈ U₂ := fun s hs w hw =>
    huW ⟨(hεu s hs).1, hw⟩
  have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hprod : Ioo (-ε) ε ×ˢ W ⊆ U₁ := fun z hz => (htube z.1 hz.1 z.2 hz.2).1
  have hpos' : ∀ b, ∀ z ∈ U₂, 0 < (fderiv ℝ (g b) z (1, 0)).1 ∧
      0 < (fderiv ℝ (g b) z (0, meridianPt 1)).2 0 ∧ (B (side b * z.1, z.2)).1.2 ∈ Ioo (0 : ℝ) 1 :=
    fun b z hz => ⟨((mem_iInter.1 hz.2 b).1.1).2, ((mem_iInter.1 hz.2 b).1.2).2,
      (mem_iInter.1 hz.2 b).2⟩
  have hΞ : Ioo (-ε) ε ×ˢ W ⊆ Ξ.source := fun z hz => by
    simpa [side_true] using ((hprod hz) true).2.1
  refine ⟨fun z => Φ (B z), g, ε, W, hε, hW, hKW,
    fun w hw => (hOs true (hΘO true ((hprod (mk_mem_prod h0ε hw)) true).1)).2, ?_, fun z hz => ?_,
    fun b => ⟨(hgs b).mono hprod, fun w hw => hg0 b w (hprod (mk_mem_prod h0ε hw)), hgpos b,
      fun s hs w hw => ?_⟩⟩
  · intro z hz z' hz' e
    have e' := Φ.toPartialEquiv.injOn (hΞs (hΞ hz)).1 (hΞs (hΞ hz')).1 e
    rw [← hΞB] at e'
    exact Ξ.toPartialEquiv.injOn (hΞ hz) (hΞ hz') e'
  · exact IsLocalDiffeomorphAt.comp _ _ (hopenBij hB z (hΞs (hΞ hz)).2)
      (Φ.isLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ∞ (hΞs (hΞ hz)).1)
  have hsε : s ∈ Ioo (-ε) ε := ⟨by linarith [hs.1], hs.2⟩
  have hline : ∀ t ∈ Icc 0 s, t ∈ Ioo (-ε) ε := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
  have hdepth : ∀ w ∈ W, 0 ≤ (g b (s, w)).1 := by
    intro w hw
    have hd : ∀ t ∈ Icc 0 s, HasDerivAt (fun t : ℝ => (g b (t, w)).1)
        (fderiv ℝ (g b) (t, w) (1, 0)).1 t := fun t ht =>
      hasDerivAt_apply_comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
        (c := fun t => (t, w)) (hgd b _ (hprod (mk_mem_prod (hline t ht) hw)))
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hpos' b _ (htube t (hline t (interior_subset ht)) w hw)).1.le)
      (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1) hs.1
    simpa [hg0 b w (hprod (mk_mem_prod h0ε hw))] using hm
  have hside : ∀ w ∈ W, (g b (s, w)).1 ∈ Icc (0 : ℝ) 1 ∧ (g b (s, w)).2 ∈ ball 0 1 ∧
      P.capSide q i b (g b (s, w)) = Φ (B (side b * s, w)) := by
    intro w hw
    have hz := hprod (mk_mem_prod hsε hw)
    have hzO := hΘO b ((Θ b).map_target (hz b).2.2)
    obtain ⟨ht, he⟩ := hFf b _ hzO (hdepth w hw)
    refine ⟨⟨hdepth w hw, by linarith [(hOs b hzO).1.2]⟩, (hOs b hzO).2, ?_⟩
    rw [← hgF b _ hz, he]
    exact (Φ.right_inv ht).symm
  obtain ⟨h1, h2, h3⟩ := hside w hw
  have hpull : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), ∀ a : unitSquare,
      (ρ a : ℝ × ℝ) = (B (side b * s, meridianPt x)).1 →
      (g b (s, meridianPt x)).2 = meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2)) := by
    intro x hx a ha
    obtain ⟨c, t, ht, e⟩ := h.exists_capSide_eq i a
    obtain ⟨g1, g2, g3⟩ := hside _ (hseg x hx)
    rw [hΦ, show ((ρ a : ℝ × ℝ), (0 : ℝ)) = B (side b * s, meridianPt x) from
      Prod.ext ha (hflat x hx _).symm, ← g3] at e
    exact (congrArg Prod.snd (h.capSide_eq (z' := (t, meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2))))
      g1 g2 ⟨ht.1, by linarith [ht.2]⟩
      (discSegment_subset_ball h.width (mem_image_of_mem meridianPt
        (show δ * ((a : ℝ × ℝ).1 - 1 / 2) ∈ Icc (-(δ / 2)) (δ / 2) from
          ⟨by nlinarith [a.2.1.1], by nlinarith [a.2.1.2]⟩))) e.symm).2.1 :)
  have hmain := mapsTo_coordinate ρ hbase hδ0
    (u := fun x => (B (side b * s, meridianPt x)).1) (K := fun x => (g b (s, meridianPt x)).2 0)
    ((continuous_fst.comp (hB.continuous.comp (continuous_const.prodMk
      contDiff_meridianPt.continuous))).continuousOn)
    (by
      have hd : ∀ x ∈ Icc (-(δ / 2)) (δ / 2),
          HasDerivAt (fun x => (g b (s, meridianPt x)).2 0)
            ((fderiv ℝ (g b) (s, meridianPt x) (0, meridianPt 1)).2 0) x := fun x hx => by
        refine hasDerivAt_apply_comp ((EuclideanSpace.proj (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) (c := fun x => (s, meridianPt x))
          (hgd b _ (hprod (mk_mem_prod hsε (hseg x hx)))) ?_
        refine (hasDerivAt_const x s).prodMk ?_
        show HasDerivAt (fun y : ℝ => y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (meridianPt 1) x
        exact (hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx => (hpos' b _ (htube s hsε _ (hseg x (interior_subset hx)))).2.1))
    (fun x hx => (hpos' b _ (htube s hsε _ (hseg x hx))).2.2)
    (fun x hx a ha => by
      show (g b (s, meridianPt x)).2 0 = _
      rw [hpull x hx a ha, (meridianPt_apply _).1])
    ((hεu s hsε).2 b).1
    (by rw [(hedge _ (Or.inl rfl)).2]; exact (hedge _ (Or.inl rfl)).1) ((hεu s hsε).2 b).2.1
    (by rw [(hedge _ (Or.inr rfl)).2]; exact (hedge _ (Or.inr rfl)).1) ((hεu s hsε).2 b).2.2
  obtain ⟨ml, mr, msq⟩ := hmain
  have hmer : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), (g b (s, meridianPt x)).2 ∈ discSegment δ := by
    intro x hx
    rw [hpull x hx (ρ.symm ⟨_, msq x hx⟩) (by rw [ρ.apply_symm_apply])]
    exact mem_image_of_mem _ ⟨by nlinarith [(ρ.symm ⟨_, msq x hx⟩).2.1.1],
      by nlinarith [(ρ.symm ⟨_, msq x hx⟩).2.1.2]⟩
  refine ⟨h1, h2, h3, fun hws => ?_, fun hwe => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hws
    exact hmer x hx
  · rcases hwe with rfl | rfl
    · exact (eq_meridianPt (mem_discSegment_iff.1 (hmer _ hIl)).1).trans (congrArg meridianPt ml)
    · exact (eq_meridianPt (mem_discSegment_iff.1 (hmer _ hIr)).1).trans (congrArg meridianPt mr)

end IsGluingParam

end DefectTQFT.FRS
