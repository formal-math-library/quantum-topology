/-
The lines of the strands between the two frames of a block.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RayMotion
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes

/-!
# The lines between the frames

A block is drawn in the frame at the end of the fan path, and in a band of heights in the ray
frame.  The motion from the one to the other first undoes the recentring and then changes the tilt
linearly, so at every height it shows a strand at a place between those of the two frames: within
`rayGap` of its place in the ray frame, with its residual framing still to the front.

## Main definitions

* `FurtherProofs.Orbifold.rayGap`: a width about the places of the strands.

## Main results

* `FurtherProofs.Orbifold.exists_levelledMotion`: the motion of a family of embeddings of the
  plane that shows one of its members at every height.
* `FurtherProofs.Orbifold.exists_levelledFanPath`: the fan path, whose second half keeps the
  strands at their fan coordinates.
* `FurtherProofs.Orbifold.exists_rayLines`: the motion between the frames with its lines.
-/

open Set Filter Function Topology RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath number isUpperIndex)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates
  (straightScale straightScale_pos openHexagon restPath_mem_openHexagon)
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {U : Set (ℝ × ℝ)} {F : ℝ → ℝ × ℝ → ℝ × ℝ}

/-! ### Motions of families -/

/-- **The motion of a family of embeddings**: it keeps the heights, rests outside a band of them,
carries the first member to the last on the middle of the band, near a compact set, and at every
height carries the first to some member. -/
theorem exists_levelledMotion (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (univ ×ˢ U))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (F t) U openSquare)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) U)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, 0 < (fderiv ℝ (F t) q).det)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    {lo lo' up' up : ℝ} (h₀ : 0 < lo) (h₁ : lo < lo') (h₂ : up' < up) (h₃ : up < 1) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact S ∧ S ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ S, G t x = x) ∧ (∀ t, Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x v, (G t x).2.2 = x.2.2 ∧ (fderiv ℝ (G t) x v).2.2 = v.2.2) ∧
      (∀ t (x : ℝ × ℝ × ℝ), x.2.2 ∉ Ioo lo up → G t x = x) ∧
      (∀ᶠ q in 𝓝ˢ K, ∀ T ∈ Icc lo' up',
        G 1 ((F 0 q).1, (F 0 q).2, T) = ((F 1 q).1, (F 1 q).2, T)) ∧
      ∀ T, ∃ s ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝ˢ K,
        G 1 ((F 0 q).1, (F 0 q).2, T) = ((F s q).1, (F s q).2, T) := by
  obtain ⟨Q, hQ, hQF⟩ := exists_pathOfFamily hU hF hmem hinj hdet
  have hF0 : ContinuousOn (F 0) U :=
    hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨mem_univ _, hx⟩
  have hK' : IsCompact (F 0 '' K) := hK.image_of_continuousOn (hF0.mono hKU)
  have hKD : F 0 '' K ⊆ F 0 '' U := image_mono hKU
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, hτI, hnear⟩ :=
    Manifold.exists_supportedFamily_extending hK' hQ.isOpen hKD (f := Q) hQ.smooth hQ.zero
      (O := openSquare) (isOpen_Ioo.prod isOpen_Ioo) (V := ∅) isOpen_empty
      (fun _ y hy => hy.1.elim) (fun s hs => (hQ.injOn s hs).mono hKD)
      (fun s hs y hy => by
        have hi : Injective (fderiv ℝ (Q s) y).toLinearMap := by
          rw [← LinearMap.ker_eq_bot]
          by_contra hne
          exact (hQ.det_pos s hs y (hKD hy)).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne)
        exact ⟨hi, LinearMap.surjective_of_injective hi⟩)
      (fun s hs y hy => Or.inl (hQ.mem s hs y (hKD hy)))
  obtain ⟨hΘs, hΘ0, -, C, hC, hCO, hCid⟩ := id hΘ
  obtain ⟨χ, hχ, -, hχ1, B, hB, hBI, hB0⟩ :=
    Manifold.exists_contDiff_eq_one_near (E := ℝ) (isCompact_Icc (a := lo') (b := up'))
      (U := Ioo lo up) isOpen_Ioo fun T hT => ⟨h₁.trans_le hT.1, hT.2.trans_lt h₂⟩
  have hG : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => planeLift (Θ (z.1 * χ z.2.2.2)) z.2) := by
    have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => Θ (z.1 * χ z.2.2.2) (z.2.1, z.2.2.1)) :=
      hΘs.comp ((contDiff_fst.mul (hχ.comp contDiff_snd.snd.snd)).prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))
    exact h.fst.prodMk (h.snd.prodMk contDiff_snd.snd.snd)
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x => planeLift (Θ (t * χ x.2.2)) x
  have hid : ∀ t, ∀ x ∉ (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.1.2, z.2)) '' (C ×ˢ B), G t x = x :=
    fun t x hx => by
    by_cases hxB : x.2.2 ∈ B
    · have hxC : (x.1, x.2.1) ∉ C := fun h => hx ⟨((x.1, x.2.1), x.2.2), ⟨h, hxB⟩, rfl⟩
      simp [G, planeLift, hCid _ _ hxC]
    · simp [G, planeLift, hB0 _ hxB, hΘ0]
  have hd : ∀ t, Differentiable ℝ (G t) := fun t =>
    (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hlev : ∀ t x, ∀ v : ℝ × ℝ × ℝ, (fderiv ℝ (G t) x v).2.2 = v.2.2 := fun t x v => by
    have hπ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      |>.hasFDerivAt (x := x)
    exact DFunLike.congr_fun (((hd t x).hasFDerivAt.snd.snd).unique hπ) v
  have hplane : ∀ t x (u : ℝ × ℝ), fderiv ℝ (G t) x (u.1, u.2, 0) =
      ((fderiv ℝ (Θ (t * χ x.2.2)) (x.1, x.2.1) u).1,
        (fderiv ℝ (Θ (t * χ x.2.2)) (x.1, x.2.1) u).2, 0) := fun t x u => by
    have hι : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2, x.2.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
        (x.1, x.2.1) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const x.2.2 _))
    have hΘd := ((hΘ.contDiff (t * χ x.2.2)).differentiable (by simp) (x.1, x.2.1)).hasFDerivAt
    have hl := hΘd.fst.prodMk (hΘd.snd.prodMk (hasFDerivAt_const x.2.2 (x.1, x.2.1)))
    have hc := HasFDerivAt.comp (g := G t) (x.1, x.2.1) (hd t x).hasFDerivAt hι
    exact DFunLike.congr_fun (hc.unique hl) u
  have hat : ∀ T, ∀ᶠ q in 𝓝ˢ K, G 1 ((F 0 q).1, (F 0 q).2, T) =
      ((F (τ (χ T)) q).1, (F (τ (χ T)) q).2, T) := fun T => by
    obtain ⟨V, hVo, hKV, hVn⟩ := mem_nhdsSet_iff_exists.1 hnear
    refine mem_of_superset ((hF0.isOpen_inter_preimage hU hVo).mem_nhdsSet.2
      fun q hq => ⟨hKU hq, hKV (mem_image_of_mem _ hq)⟩) fun q hq => ?_
    have e := hVn hq.2 (χ T)
    simp only [mem_ofPred_eq, G, planeLift, one_mul, e, (hQF _ q hq.1).1]
  refine ⟨G, _, hG, (hC.prod hB).image (by fun_prop), ?_, fun x => ?_, hid,
    fun t x y e => ?_, fun t x => ?_, fun t x v => ⟨rfl, hlev t x v⟩,
    fun t x hx => hid t x ?_, ?_, fun T => ⟨_, hτI _, hat T⟩⟩
  · rintro _ ⟨⟨p, T⟩, ⟨hp, hT⟩, rfl⟩
    exact ⟨hCO hp, h₀.trans (hBI hT).1, (hBI hT).2.trans h₃⟩
  · simp [G, planeLift, hΘ0]
  · simp only [G, planeLift, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    rw [← e₃] at e₁ e₂
    have e' := (hΘ.bijective (t * χ x.2.2)).1 (Prod.ext e₁ e₂)
    simp only [Prod.mk.injEq] at e'
    exact Prod.ext e'.1 (Prod.ext e'.2 e₃)
  · have h := hΘ.det_fderiv_pos (t * χ x.2.2) (x.1, x.2.1)
    rw [det_eq_det₂] at h
    rw [show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (((1, 0) : ℝ × ℝ).1, ((1, 0) : ℝ × ℝ).2, 0) from rfl,
      show ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (((0, 1) : ℝ × ℝ).1, ((0, 1) : ℝ × ℝ).2, 0) from rfl,
      hplane, hplane, det3, hlev]
    simp only [det₂] at h
    linarith
  · rintro ⟨⟨p, T⟩, ⟨-, hT⟩, rfl⟩
    exact hx (hBI hT)
  · obtain ⟨V, hVo, hKV, hVn⟩ := mem_nhdsSet_iff_exists.1 hnear
    refine mem_of_superset ((hF0.isOpen_inter_preimage hU hVo).mem_nhdsSet.2
      fun q hq => ⟨hKU hq, hKV (mem_image_of_mem _ hq)⟩) fun q hq T hT => ?_
    have e := hVn hq.2 1
    simp only [G, planeLift, one_mul, show χ T = 1 from hχ1.self_of_nhdsSet T hT, e, hτ1,
      (hQF _ q hq.1).1]

/-- The places at which every member of a family keeps within `e` of `p` across and has a framing
to the front form an open set. -/
theorem isOpen_forall_family (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (univ ×ˢ U)) (p e : ℝ) :
    IsOpen {x : (ℝ × ℝ) × (ℝ × ℝ) | x.1 ∈ U ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      |(F s x.1).2 - p| < e ∧ 0 < (fderiv ℝ (F s) x.1 x.2).1} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => inter_mem (hU.preimage continuous_fst |>.mem_nhds hx.1)
    (isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_)
  have hz : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (s, x.1) :=
    hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ s, hx.1⟩)
  have h₁ : ContinuousAt (fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (F y.2 y.1.1).2) (x, s) :=
    (hz.continuousAt.comp_of_eq (f := fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (y.2, y.1.1))
      (by fun_prop) rfl).snd
  have h₂ : ContinuousAt (fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (fderiv ℝ (F y.2) y.1.1 y.1.2).1)
      (x, s) := by
    have h : ContDiffAt ℝ ∞ (fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => fderiv ℝ (F y.2) y.1.1) (x, s) :=
      ContDiffAt.fderiv (f := fun (y : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) q => F y.2 q)
        (g := fun y => y.1.1) (n := ∞)
        (hz.comp ((x, s), x.1) (contDiff_fst.snd.prodMk contDiff_snd).contDiffAt)
        contDiff_fst.fst.contDiffAt (by simp)
    exact ((h.continuousAt.clm_apply (by fun_prop))).fst
  exact ((h₁.sub continuousAt_const).abs.eventually_lt continuousAt_const (hx.2 s hs).1).and
    (continuousAt_const.eventually_lt h₂ (hx.2 s hs).2)

/-! ### The two frames -/

/-- A path that keeps the depth grows across. -/
theorem exists_deriv_across {P : ℝ × ℝ → ℝ × ℝ} (hP : ContDiffOn ℝ ∞ P fanDomain)
    (hfst : ∀ q ∈ fanDomain, (P q).1 = q.1) (hdet : ∀ q ∈ fanDomain, 0 < (fderiv ℝ P q).det)
    {q : ℝ × ℝ} (hq : q ∈ fanDomain) :
    ∃ a > 0, HasDerivAt (fun y => (P (q.1, y)).2) a q.2 := by
  have hd : DifferentiableAt ℝ (fun r => (P r).2) q :=
    ((hP.contDiffAt (isOpen_fanDomain.mem_nhds hq)).differentiableAt (by simp)).snd
  have he : P =ᶠ[𝓝 q] fun r => (r.1, (P r).2) := by
    filter_upwards [isOpen_fanDomain.mem_nhds hq] with r hr
    exact Prod.ext (hfst r hr) rfl
  have h : HasDerivAt (fun y => (P (q.1, y)).2) (fderiv ℝ (fun r => (P r).2) q (0, 1)) q.2 :=
    hd.hasFDerivAt.comp_hasDerivAt (l := fun r : ℝ × ℝ => (P r).2) (f := fun y => (q.1, y)) q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  exact ⟨_, by simpa [he.fderiv_eq, det_fderiv_keep_fst hd h] using hdet q hq, h⟩

/-- **Two paths of the fan domain that keep the depth are joined linearly.** -/
theorem isFamily_between {P R : ℝ → ℝ × ℝ → ℝ × ℝ} (hP : IsPlanePath fanDomain P)
    (hR : IsPlanePath fanDomain R) (hP₁ : ∀ q ∈ fanDomain, (P 1 q).1 = q.1)
    (hR₁ : ∀ q ∈ fanDomain, (R 1 q).1 = q.1) :
    let F := fun (s : ℝ) (q : ℝ × ℝ) => (q.1, (1 - s) * (P 1 q).2 + s * (R 1 q).2)
    ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (univ ×ˢ fanDomain) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, MapsTo (F s) fanDomain openSquare) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, InjOn (F s) fanDomain) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ fanDomain, 0 < (fderiv ℝ (F s) q).det := by
  intro F
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcd : ∀ {Q : ℝ → ℝ × ℝ → ℝ × ℝ}, IsPlanePath fanDomain Q →
      ContDiffOn ℝ ∞ (Q 1) fanDomain := fun hQ =>
    hQ.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨mem_univ _, hq⟩
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ fanDomain,
      ∃ a > 0, HasDerivAt (fun y => (F s (q.1, y)).2) a q.2 := fun s hs q hq => by
    obtain ⟨a, ha, hda⟩ := exists_deriv_across (hcd hP) hP₁ (hP.det_pos 1 h1) hq
    obtain ⟨b, hb, hdb⟩ := exists_deriv_across (hcd hR) hR₁ (hR.det_pos 1 h1) hq
    refine ⟨(1 - s) * a + s * b, ?_, (hda.const_mul (1 - s)).add (hdb.const_mul s)⟩
    rcases hs.2.eq_or_lt with e | e
    · subst e; linarith
    · nlinarith [mul_pos (sub_pos.2 e) ha, mul_nonneg hs.1 hb.le]
  have hsm : ∀ z ∈ (univ : Set ℝ) ×ˢ fanDomain,
      ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) z := fun z hz => by
    have hat : ∀ {Q : ℝ → ℝ × ℝ → ℝ × ℝ}, IsPlanePath fanDomain Q →
        ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => (Q 1 z.2).2) z := fun hQ =>
      ((hQ.contDiffAt 1 hz.2).comp z contDiffAt_snd).snd
    exact contDiffAt_snd.fst.prodMk (((contDiffAt_const.sub contDiffAt_fst).mul (hat hP)).add
      (contDiffAt_fst.mul (hat hR)))
  refine ⟨fun z hz => (hsm z hz).contDiffWithinAt, fun s hs q hq => ?_,
    fun s hs q hq q' hq' e => ?_, fun s hs q hq => ?_⟩
  · exact ⟨hP₁ q hq ▸ (hP.mem 1 h1 q hq).1, (convex_Ioo 0 1) (hP.mem 1 h1 q hq).2
      (hR.mem 1 h1 q hq).2 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)⟩
  · obtain ⟨x, y⟩ := q
    obtain ⟨x', y'⟩ := q'
    obtain rfl : x = x' := congrArg Prod.fst e
    obtain ⟨hx, hy⟩ := hq
    have hconv : ∀ z ∈ uIcc y y', (x, z) ∈ fanDomain := fun z hz => by
      refine ⟨hx, ?_⟩
      have hz' := mem_uIcc.1 hz
      obtain ⟨a₁, a₂⟩ := abs_lt.1 hy
      obtain ⟨b₁, b₂⟩ := abs_lt.1 hq'.2
      simp only at a₁ a₂ b₁ b₂ ⊢
      rw [abs_lt]
      constructor <;> rcases hz' with h | h <;> linarith
    have hmono : StrictMonoOn (fun z => (F s (x, z)).2) (uIcc y y') :=
      strictMonoOn_of_deriv_pos (convex_uIcc y y') (fun z hz => by
        obtain ⟨a, -, ha⟩ := hder s hs _ (hconv z hz)
        exact ha.continuousAt.continuousWithinAt) fun z hz => by
        obtain ⟨a, hpos, ha⟩ := hder s hs _ (hconv z (interior_subset hz))
        exact ha.deriv ▸ hpos
    exact Prod.ext rfl (hmono.injOn left_mem_uIcc right_mem_uIcc (congrArg Prod.snd e))
  · obtain ⟨a, ha, hd⟩ := hder s hs q hq
    have hdiff : DifferentiableAt ℝ (fun r : ℝ × ℝ => (F s r).2) q :=
      (((hsm (s, q) ⟨mem_univ s, hq⟩).comp q
        (contDiff_const.prodMk contDiff_id).contDiffAt).snd).differentiableAt (by simp)
    rw [show F s = fun r => (r.1, (F s r).2) from rfl, det_fderiv_keep_fst hdiff hd]
    exact ha

/-- **The fan path**, as `exists_fanPath`, and from half way on the strands stay at their fan
coordinates across. -/
theorem exists_levelledFanPath (n : ℕ) (b : PageStrand n → ℝ) :
    ∃ P, IsPlanePath fanDomain P ∧ P (1 / 2) = fanMove n 1 ∧
      (∀ x, pagePlace n (restPath n x) ∈ fanDomain ∧
        (∀ t, (fderiv ℝ (P t) (pagePlace n (restPath n x)) (1, b x)).1 = 1) ∧
        P 1 (pagePlace n (restPath n x)) = (1 / 2, fanHeight n (fanAcross n (restPath n x))) ∧
        fderiv ℝ (P 1) (pagePlace n (restPath n x)) (1, b x) = (1, 0)) ∧
      (∀ x t, 1 / 2 ≤ t →
        (P t (pagePlace n (restPath n x))).2 = fanHeight n (fanAcross n (restPath n x))) ∧
      (∀ t x x', x ≠ x' →
        (P t (pagePlace n (restPath n x))).2 = (P t (pagePlace n (restPath n x'))).2 →
        segDepth n x ≠ segDepth n x' ∧ (segDepth n x < segDepth n x' →
          (P t (pagePlace n (restPath n x))).1 < (P t (pagePlace n (restPath n x'))).1)) ∧
      ∀ z ∈ openHexagon n, ∃ u, (P 1 (pagePlace n z)).2 = fanHeight n u ∧
        |u - fanAcross n z| ≤ 1 / 1000 := by
  set q : PageStrand n → ℝ × ℝ := fun x => pagePlace n (restPath n x)
  have hq : ∀ x, q x ∈ fanDomain := fun x =>
    pagePlace_mem_fanDomain (restPath_mem_openHexagon x)
  have hF := isPlanePath_fanMove n
  have hmaps := mapsTo_fanMove (n := n) (t := 1) ⟨zero_le_one, le_rfl⟩
  have hend : ∀ x, fanMove n 1 (q x) =
      ((q x).1, fanHeight n (fanAcross n (restPath n x))) := fun x => by
    simp [q, fanMove_pagePlace]
  have hinj : Injective fun x => (fanMove n 1 (q x)).2 := fun x x' e => by
    by_contra hne
    simp only [hend] at e
    rcases lt_or_gt_of_ne (fun h : segPlace n x = segPlace n x' => by
      have := segPlace_apart (n := n) hne
      rw [h, sub_self, abs_zero] at this
      linarith) with h | h <;>
      linarith [fanAcross_restPath_lt h, strictMono_fanHeight.injective e]
  have hfst : ∀ t x, (fderiv ℝ (fanMove n t) (q x) (1, b x)).1 = 1 := fun t x => by
    have hd := (hF.differentiableAt t (hq x)).hasFDerivAt.fst
    rw [show (fun p : ℝ × ℝ => (fanMove n t p).1) = Prod.fst from rfl] at hd
    simpa using DFunLike.congr_fun (hd.unique hasFDerivAt_fst) (1, b x)
  obtain ⟨R, hR, hnear, hpts⟩ := exists_recentring (fun x => fanMove n 1 (q x))
    (fun x => (fderiv ℝ (fanMove n 1) (q x) (1, b x)).2) hinj
    (fun x => hmaps (hq x)) (d := 4 / 3 * straightScale n / 1000)
    (div_pos (mul_pos (by norm_num) (straightScale_pos n)) (by norm_num))
  have hvec : ∀ x, fderiv ℝ (fanMove n 1) (q x) (1, b x) =
      (1, (fderiv ℝ (fanMove n 1) (q x) (1, b x)).2) := fun x => Prod.ext (hfst 1 x) rfl
  have hlate : ∀ x t, 1 / 2 ≤ t →
      (thenPath (fanMove n) R t (q x)).2 = fanHeight n (fanAcross n (restPath n x)) := by
    intro x t ht
    rcases ht.eq_or_lt with e | e
    · rw [thenPath_of_le e.ge, ← e, Real.smoothTransition.one_of_one_le (by norm_num), hend]
    · rw [thenPath_of_gt e, comp_apply, ((hpts x).1 _).1, hend]
  refine ⟨_, hF.then hR hmaps,
    by rw [thenPath_of_le le_rfl, Real.smoothTransition.one_of_one_le (by norm_num)],
    fun x => ⟨hq x, fun t => ?_, ?_, ?_⟩, hlate, fun t x x' hne e => ?_, fun z hz => ?_⟩
  · rcases hF.then_cases hR hmaps t (hq x) with ⟨s, hs, -, e'⟩ | ⟨s, hs, -, e'⟩
    · rw [e', hfst]
    · rw [e', hvec]
      exact ((hpts x).1 s).2.2
  · rw [thenPath_one, comp_apply, (hpts x).2.1, hend]
  · rw [hF.fderiv_then_one hR hmaps (hq x), hvec]
    exact (hpts x).2.2
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · have h : ∀ y, thenPath (fanMove n) R t (q y) =
          fanMove n (smoothTransition (3 * t)) (q y) := fun y => by rw [thenPath_of_le ht.le]
      simp only [q] at h
      rw [h, h, fanMove_pagePlace, fanMove_pagePlace] at e
      refine ⟨segDepth_ne_of_fanMove hne
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        (strictMono_fanHeight.injective e), fun hlt => ?_⟩
      rw [h, h, fanMove_pagePlace, fanMove_pagePlace]
      have := mul_lt_mul_of_pos_left (restPath_im_lt hlt) (straightScale_pos n)
      simp only [pagePlace]
      linarith
    · simp only [q] at hlate hend
      rw [hlate x t ht, hlate x' t ht] at e
      exact absurd (hinj (by simp only [q, hend, e])) hne
  · rw [thenPath_one, comp_apply]
    have hm := hnear _ (hmaps (pagePlace_mem_fanDomain hz))
    set y := (R 1 (fanMove n 1 (pagePlace n z))).2
    have hs := straightScale_pos n
    refine ⟨mid n + 3 / 4 * (y - 1 / 2) / straightScale n, ?_, ?_⟩
    · simp only [fanHeight]
      field_simp
      ring
    · rw [fanMove_pagePlace] at hm
      simp only [sub_self, zero_mul, zero_add, one_mul, fanHeight] at hm
      rw [show mid n + 3 / 4 * (y - 1 / 2) / straightScale n - fanAcross n z =
        3 / 4 * (y - (4 / 3 * (straightScale n * (fanAcross n z - mid n)) + 1 / 2)) /
          straightScale n by field_simp; ring, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul]
      norm_num
      linarith

/-- At the strands the two coordinates are close. -/
theorem abs_fanRay_sub_fanAcross_le {n : ℕ} (x : PageStrand n) :
    |fanRay n (restPath n x) - fanAcross n (restPath n x)| ≤ 1 / (21 * peak n) := by
  have hp : 1000 * ((n : ℝ) + 1) = peak n := rfl
  have hn := (n.cast_nonneg : (0 : ℝ) ≤ n)
  have hpk : 0 < peak n := by linarith
  rcases x with i | k
  swap
  · have e : (restPath n (.inr k : PageStrand n)).im = 0 := by
      simp [restPath, Stages.slots]
    have h0 : fanSide n 0 = 0 := by
      have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [fanSide, zero_div, zero_add, smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      field_simp
      ring
    simp only [fanRay, fanAcross, e, h0, zero_div, sub_self, abs_zero]
    positivity
  obtain ⟨y, rfl⟩ := (number n).surjective i
  obtain ⟨-, him⟩ := restPath_triangle y
  obtain ⟨b, hb⟩ : ∃ b, isUpperIndex y = b := ⟨_, rfl⟩
  rw [hb] at him
  obtain ⟨i₁, i₂⟩ := abs_le.1 him
  set z := restPath n (.inl (number n y))
  have hhigh : 300 * ((n : ℝ) + 1) ≤ outward b * z.im := by
    cases b <;> simp [outward] at i₁ i₂ ⊢ <;> linarith
  have htilt : |fanSide n z.im - z.im / (70 * peak n)| ≤ 1 / (105 * peak n) := by
    rw [fanSide_of_high b hhigh, show outward b / 210 - z.im / (70 * peak n) =
      (outward b * peak n - 3 * z.im) / (210 * peak n) by field_simp; ring, abs_div,
      abs_of_pos (show 0 < 210 * peak n by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
    have h : |outward b * peak n - 3 * z.im| ≤ 2 := by
      rw [abs_le]
      cases b <;> simp [outward] at i₁ i₂ ⊢ <;> constructor <;> linarith
    linarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 105 * peak n by linarith)]
  rw [fanRay, fanAcross, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  refine (mul_le_mul htilt (abs_sweepWeight_le n _) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- A width about the places of the strands. -/
def rayGap (g : ℕ) : ℝ :=
  straightScale (g + 2) / 22500

theorem rayGap_pos (g : ℕ) : 0 < rayGap g :=
  div_pos (straightScale_pos _) (by norm_num)

/-- **The places of the strands are three widths apart.** -/
theorem rayGap_sep {g : ℕ} {s s' : RegionStrand g} (h : s ≠ s') :
    3 * rayGap g < |rayPlace s - rayPlace s'| := by
  have hs := straightScale_pos (g + 2)
  have hne := (regionEmb_injective (reference_le g)).ne h
  have hap := segPlace_apart (n := g + 2) hne
  obtain ⟨a₁, a₂⟩ := abs_le.1 (abs_fanRay_restPath_le (regionEmb (reference_le g) s))
  obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_fanRay_restPath_le (regionEmb (reference_le g) s'))
  set u := fanRay (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s))
  set u' := fanRay (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s'))
  have hd : 3 / 20000 ≤ |u - u'| := by
    rcases le_abs.1 hap with h | h
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  rw [show rayPlace s - rayPlace s' = 4 / 3 * straightScale (g + 2) * (u - u') by
    simp only [rayPlace, fanHeight, u, u']; ring, abs_mul,
    abs_of_pos (show 0 < 4 / 3 * straightScale (g + 2) by positivity), rayGap]
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 / 3 * straightScale (g + 2) by positivity)]

/-- **The frames with the lines between them**: the fan path and the ray path, and near each
strand with its residual framing an open set over which the motion from the one to the other
stays within `rayGap` of the place of the strand and keeps the framing to the front. -/
theorem exists_rayLines (g : ℕ) :
    ∃ Pf R : ℝ → ℝ × ℝ → ℝ × ℝ,
      (IsPlanePath fanDomain Pf ∧
        (∀ x, pagePlace (g + 2) (restPath (g + 2) x) ∈ fanDomain ∧
          (∀ t, (fderiv ℝ (Pf t) (pagePlace (g + 2) (restPath (g + 2) x))
            (1, frameSlope (g + 2) x)).1 = 1) ∧
          Pf 1 (pagePlace (g + 2) (restPath (g + 2) x)) =
            (1 / 2, fanHeight (g + 2) (fanAcross (g + 2) (restPath (g + 2) x))) ∧
          fderiv ℝ (Pf 1) (pagePlace (g + 2) (restPath (g + 2) x))
            (1, frameSlope (g + 2) x) = (1, 0)) ∧
        (∀ t x x', x ≠ x' → (Pf t (pagePlace (g + 2) (restPath (g + 2) x))).2 =
            (Pf t (pagePlace (g + 2) (restPath (g + 2) x'))).2 →
          segDepth (g + 2) x ≠ segDepth (g + 2) x' ∧ (segDepth (g + 2) x < segDepth (g + 2) x' →
            (Pf t (pagePlace (g + 2) (restPath (g + 2) x))).1 <
              (Pf t (pagePlace (g + 2) (restPath (g + 2) x'))).1)) ∧
        ∀ z ∈ openHexagon (g + 2), ∃ u, (Pf 1 (pagePlace (g + 2) z)).2 = fanHeight (g + 2) u ∧
          |u - fanAcross (g + 2) z| ≤ 1 / 1000) ∧
      (IsPlanePath fanDomain R ∧ (∀ t, ∀ q ∈ fanDomain, (R t q).1 = q.1) ∧
        ∀ z ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) z) =
          ((pagePlace (g + 2) z).1, fanHeight (g + 2) (fanRay (g + 2) z))) ∧
      ∃ U : RegionStrand g → Set ((ℝ × ℝ) × (ℝ × ℝ)),
        (∀ s, IsOpen (U s) ∧
          (pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s)),
            ((1 : ℝ), frameSlope (g + 2) (regionEmb (reference_le g) s))) ∈ U s) ∧
        ∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ fanDomain → ∀ {lo lo' up' up : ℝ},
          0 < lo → lo < lo' → lo' ≤ up' → up' < up → up < 1 →
        ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)),
          ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact S ∧ S ⊆ openCube ∧
          (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ S, G t x = x) ∧ (∀ t, Injective (G t)) ∧
          (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
            (fderiv ℝ (G t) x (0, 0, 1))) ∧
          (∀ t x v, (G t x).2.2 = x.2.2 ∧ (fderiv ℝ (G t) x v).2.2 = v.2.2) ∧
          (∀ t (x : ℝ × ℝ × ℝ), x.2.2 ∉ Ioo lo up → G t x = x) ∧
          (∀ᶠ q in 𝓝ˢ K, ∀ T ∈ Icc lo' up',
            G 1 ((Pf 1 q).1, (Pf 1 q).2, T) = ((R 1 q).1, (R 1 q).2, T)) ∧
          ∀ s, ∀ qu ∈ U s, qu.1 ∈ K → ∀ T : ℝ,
            |(G 1 ((Pf 1 qu.1).1, (Pf 1 qu.1).2, T)).2.1 - rayPlace s| < rayGap g ∧
            0 < (fderiv ℝ (G 1) ((Pf 1 qu.1).1, (Pf 1 qu.1).2, T)
              ((fderiv ℝ (Pf 1) qu.1 qu.2).1, (fderiv ℝ (Pf 1) qu.1 qu.2).2, 0)).1 := by
  obtain ⟨Pf, hPf, hhalf, hpts, hlate, hmeet, hnear⟩ :=
    exists_levelledFanPath (g + 2) (frameSlope (g + 2))
  obtain ⟨R, hR, -, hRfst, hRend⟩ := exists_rayPath (g + 2)
  set F : ℝ → ℝ × ℝ → ℝ × ℝ := fun σ => Pf (1 - σ / 2) with hFdef
  set H : ℝ → ℝ × ℝ → ℝ × ℝ :=
    fun σ q => (q.1, (1 - σ) * (fanMove (g + 2) 1 q).2 + σ * (R 1 q).2) with hHdef
  obtain ⟨hHs, hHm, hHi, hHd⟩ :=
    isFamily_between (isPlanePath_fanMove (g + 2)) hR (fun q _ => rfl) (hRfst 1)
  have hFs : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (univ ×ˢ fanDomain) :=
    hPf.smooth.comp (f := fun z : ℝ × (ℝ × ℝ) => (1 - z.1 / 2, z.2))
      ((contDiff_const.sub (contDiff_fst.div_const _)).prodMk contDiff_snd).contDiffOn
      fun z hz => ⟨mem_univ _, hz.2⟩
  have hI : ∀ σ ∈ Icc (0 : ℝ) 1, 1 - σ / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hI' : ∀ σ ∈ Icc (0 : ℝ) 1, 1 - σ / 2 ∈ Icc (0 : ℝ) 1 := fun σ hσ =>
    ⟨by linarith [(hI σ hσ).1], (hI σ hσ).2⟩
  let U : RegionStrand g → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun s =>
    {x | x.1 ∈ fanDomain ∧ ∀ σ ∈ Icc (0 : ℝ) 1,
        |(F σ x.1).2 - rayPlace s| < rayGap g ∧ 0 < (fderiv ℝ (F σ) x.1 x.2).1} ∩
      {x | x.1 ∈ fanDomain ∧ ∀ σ ∈ Icc (0 : ℝ) 1,
        |(H σ x.1).2 - rayPlace s| < rayGap g ∧ 0 < (fderiv ℝ (H σ) x.1 x.2).1}
  refine ⟨Pf, R, ⟨hPf, hpts, hmeet, hnear⟩, ⟨hR, hRfst, hRend⟩, U, fun s => ⟨?_, ?_⟩, ?_⟩
  · exact (isOpen_forall_family isOpen_fanDomain hFs _ _).inter
      (isOpen_forall_family isOpen_fanDomain hHs _ _)
  · set y := regionEmb (reference_le g) s
    set z := restPath (g + 2) y
    have hq := (hpts y).1
    have hs := straightScale_pos (g + 2)
    have hclose : |fanHeight (g + 2) (fanAcross (g + 2) z) - rayPlace s| < rayGap g := by
      have hp : 3000 ≤ peak (g + 2) := by
        have : 1000 * (((g + 2 : ℕ) : ℝ) + 1) = peak (g + 2) := rfl
        push_cast at this
        linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
      have h := (abs_fanRay_sub_fanAcross_le (n := g + 2) y).trans
        (one_div_le_one_div_of_le (by norm_num) (show (63000 : ℝ) ≤ 21 * peak (g + 2) by linarith))
      rw [show fanHeight (g + 2) (fanAcross (g + 2) z) - rayPlace s =
        4 / 3 * straightScale (g + 2) * -(fanRay (g + 2) z - fanAcross (g + 2) z) by
          simp only [rayPlace, fanHeight, z, y]; ring, abs_mul, abs_neg,
        abs_of_pos (show 0 < 4 / 3 * straightScale (g + 2) by positivity), rayGap]
      linarith [mul_le_mul_of_nonneg_left h
        (show 0 ≤ 4 / 3 * straightScale (g + 2) by positivity)]
    refine ⟨⟨hq, fun σ hσ => ⟨?_, ?_⟩⟩, hq, fun σ hσ => ⟨?_, ?_⟩⟩
    · show |(Pf (1 - σ / 2) (pagePlace (g + 2) z)).2 - rayPlace s| < _
      rwa [hlate y _ (hI σ hσ).1]
    · rw [(hpts y).2.1]
      exact one_pos
    · have e₁ : (fanMove (g + 2) 1 (pagePlace (g + 2) z)).2 =
          fanHeight (g + 2) (fanAcross (g + 2) z) := by simp [fanMove_pagePlace]
      have e₂ : (R 1 (pagePlace (g + 2) z)).2 = rayPlace s := by
        rw [hRend z (restPath_mem_openHexagon y)]
        rfl
      show |(1 - σ) * _ + σ * _ - rayPlace s| < _
      rw [e₁, e₂, show (1 - σ) * fanHeight (g + 2) (fanAcross (g + 2) z) + σ * rayPlace s -
        rayPlace s = (1 - σ) * (fanHeight (g + 2) (fanAcross (g + 2) z) - rayPlace s) by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.2 hσ.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hσ.1])).trans_lt hclose
    · have hd : DifferentiableAt ℝ (fun r => (H σ r).2) (pagePlace (g + 2) z) :=
        (((hHs.contDiffAt ((isOpen_univ.prod isOpen_fanDomain).mem_nhds ⟨mem_univ σ, hq⟩)).comp
          (pagePlace (g + 2) z) (contDiff_const.prodMk contDiff_id).contDiffAt).snd
            ).differentiableAt (by simp)
      rw [show H σ = fun r => (r.1, (H σ r).2) from rfl, fderiv_keep_fst hd]
      exact one_pos
  intro K hK hKU lo lo' up' up h₀ h₁ h₁₂ h₂ h₃
  obtain ⟨l, hl₁, hl₂⟩ := exists_between h₁
  obtain ⟨u, hu₁, hu₂⟩ := exists_between h₂
  obtain ⟨G₁, S₁, s₁, c₁, u₁, z₁, i₁, j₁, d₁, l₁, o₁, e₁, m₁⟩ :=
    exists_levelledMotion isOpen_fanDomain hFs (fun t ht => hPf.mem _ (hI' t ht))
      (fun t ht => hPf.injOn _ (hI' t ht)) (fun t ht => hPf.det_pos _ (hI' t ht))
      hK hKU h₀ hl₁ hu₂ h₃
  obtain ⟨G₂, S₂, s₂, c₂, u₂, z₂, i₂, j₂, d₂, l₂, o₂, e₂, m₂⟩ :=
    exists_levelledMotion isOpen_fanDomain hHs hHm hHi hHd hK hKU (h₀.trans hl₁) hl₂ hu₁
      (hu₂.trans h₃)
  obtain ⟨G, S, hG, hSc, hS, hG0, hGid, hGi, hGd, hGe, hGf⟩ :=
    exists_motion_comp s₁ s₂ ⟨c₁, u₁⟩ ⟨c₂, u₂⟩ z₁ z₂ i₁ i₂ j₁ j₂ d₁ d₂
  have hF0 : F 0 = Pf 1 := by simp [hFdef]
  have hmid : ∀ q, ((F 1 q).1, (F 1 q).2) = ((H 0 q).1, (H 0 q).2) := fun q => by
    simp only [hFdef, hHdef, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf, sub_zero, one_mul,
      zero_mul, add_zero]
    rfl
  refine ⟨G, S, hG, hSc, hS, hG0, hGid, hGi, hGd, fun t x v => ?_, fun t x hx => ?_, ?_, ?_⟩
  · rw [hGe, hGf]
    exact ⟨((l₂ t _ v).1).trans (l₁ t x v).1, ((l₂ t _ _).2).trans (l₁ t x v).2⟩
  · rw [hGe, o₁ t x hx, o₂ t x fun h => hx ⟨hl₁.trans h.1, h.2.trans hu₂⟩]
  · filter_upwards [e₁, e₂, hKU |> (isOpen_fanDomain.mem_nhdsSet).2] with q hq₁ hq₂ hqU T hT
    rw [← hF0, hGe, hq₁ T ⟨hl₂.le.trans hT.1, hT.2.trans hu₁.le⟩]
    obtain ⟨a, b⟩ := Prod.mk.injEq _ _ _ _ ▸ hmid q
    rw [a, b, hq₂ T hT]
    simp [hRfst 1 q hqU]
  · intro s qu hqu hquK T
    obtain ⟨M, hM, hMnear⟩ : ∃ M : ℝ × ℝ → ℝ × ℝ,
        (|(M qu.1).2 - rayPlace s| < rayGap g ∧ 0 < (fderiv ℝ M qu.1 qu.2).1 ∧
          DifferentiableAt ℝ M qu.1) ∧
        ∀ᶠ q in 𝓝 qu.1, G 1 ((Pf 1 q).1, (Pf 1 q).2, T) = ((M q).1, (M q).2, T) := by
      have hdiff : ∀ {E : ℝ → ℝ × ℝ → ℝ × ℝ},
          ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => E z.1 z.2) (univ ×ˢ fanDomain) → ∀ σ,
          DifferentiableAt ℝ (E σ) qu.1 := fun hE σ =>
        ((hE.contDiffAt ((isOpen_univ.prod isOpen_fanDomain).mem_nhds ⟨mem_univ σ, hKU hquK⟩)).comp
          qu.1 (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
      have hle : 𝓝 qu.1 ≤ 𝓝ˢ K := nhds_le_nhdsSet hquK
      by_cases hT : T ∈ Ioo l u
      · obtain ⟨σ, hσ, hev⟩ := m₂ T
        refine ⟨H σ, ⟨(hqu.2.2 σ hσ).1, (hqu.2.2 σ hσ).2, hdiff hHs σ⟩, ?_⟩
        filter_upwards [e₁.filter_mono hle, hev.filter_mono hle] with q hq₁ hq
        rw [← hF0, hGe, hq₁ T (Ioo_subset_Icc_self hT)]
        obtain ⟨a, b⟩ := Prod.mk.injEq _ _ _ _ ▸ hmid q
        rw [a, b, hq]
      · obtain ⟨σ, hσ, hev⟩ := m₁ T
        refine ⟨F σ, ⟨(hqu.1.2 σ hσ).1, (hqu.1.2 σ hσ).2, hdiff hFs σ⟩, ?_⟩
        filter_upwards [hev.filter_mono hle] with q hq
        rw [← hF0, hGe, hq, o₂ 1 _ hT]
    refine ⟨by rw [hMnear.self_of_nhds]; exact hM.1, ?_⟩
    have hP := (hPf.differentiableAt 1 (hKU hquK)).hasFDerivAt
    have hin := hP.fst.prodMk (hP.snd.prodMk (hasFDerivAt_const T qu.1))
    have hGat : HasFDerivAt (G 1)
        (fderiv ℝ (G 1) ((Pf 1 qu.1).1, (Pf 1 qu.1).2, T))
        ((Pf 1 qu.1).1, (Pf 1 qu.1).2, T) :=
      ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
    have hout := (hM.2.2.hasFDerivAt.fst.prodMk (hM.2.2.hasFDerivAt.snd.prodMk
      (hasFDerivAt_const T qu.1))).congr_of_eventuallyEq hMnear
    have e := DFunLike.congr_fun ((hGat.comp qu.1 hin).unique hout) qu.2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply]
      at e
    rw [e]
    exact hM.2.1

end FurtherProofs.Orbifold

end
