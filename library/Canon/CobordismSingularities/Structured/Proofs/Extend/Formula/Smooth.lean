import Canon.CobordismSingularities.Reduction.Proofs.Move
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Vectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Band
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls

/-!
# The new link vectors are continuous and smooth along the links

The labels of the strata are locally constant on the coordinates that the new link vectors depend
on, so one smooth map of finitely many coordinates gives the new link vectors at all labels, with
its derivative on the vectors.  So they are continuous in the band and smooth families along the
links of the walls at and beyond the band.

## Main results

* `CobordismSingularities.Extend.exists_contDiffOn_glue`: gluing along a locally constant index.
* `CobordismSingularities.Extend.IsStage.exists_reLinkFormula`: the smooth map.
* `CobordismSingularities.Extend.IsStage.continuousOn_reLink`: continuity.
* `CobordismSingularities.Extend.IsStage.smooth_reLink`: smoothness along the links.
-/

open Bundle Filter HigherBord Set Topology Canon.Bordism
open scoped ContDiff Manifold

noncomputable section

namespace CobordismSingularities.Extend

/-- Smooth maps indexed by a locally constant function on a set glue to one near the set. -/
theorem exists_contDiffOn_glue {E V B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set E} {c : S → B} (hc : IsLocallyConstant c)
    {U : B → Set E} (hU : ∀ x, IsOpen (U x)) {f : B → E → V}
    (hf : ∀ x, ContDiffOn ℝ ∞ (f x) (U x)) (hcU : ∀ y : S, (y : E) ∈ U (c y)) :
    ∃ (O : Set E) (F : E → V), IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧
      ∀ y : S, (y : E) ∈ O ∧ F =ᶠ[𝓝 (y : E)] f (c y) := by
  classical
  have hball : ∀ y : S, ∃ r > (0 : ℝ), Metric.ball (y : E) r ⊆ U (c y) ∧
      ∀ y' : S, (y' : E) ∈ Metric.ball (y : E) r → c y' = c y := fun y => by
    obtain ⟨U', hU', he⟩ := isOpen_induced_iff.1 (hc.isOpen_fiber (c y))
    have hyU : (y : E) ∈ U' := (Set.ext_iff.1 he y).2 rfl
    obtain ⟨r, hr, hsub⟩ :=
      Metric.isOpen_iff.1 (hU'.inter (hU (c y))) (y : E) ⟨hyU, hcU y⟩
    exact ⟨r, hr, hsub.trans inter_subset_right,
      fun y' hy' => (Set.ext_iff.1 he y').1 (hsub hy').1⟩
  choose r hr hrU hrc using hball
  let F : E → V := fun z =>
    if h : ∃ y : S, z ∈ Metric.ball (y : E) (r y / 2) then f (c h.choose) z else 0
  have hF : ∀ (y : S), ∀ z ∈ Metric.ball (y : E) (r y / 2), F z = f (c y) z := fun y z hz => by
    have h : ∃ y : S, z ∈ Metric.ball (y : E) (r y / 2) := ⟨y, hz⟩
    have hd : dist (h.choose : E) y < r y / 2 + r h.choose / 2 :=
      lt_of_le_of_lt (dist_triangle_left _ _ z) (by
        have h1 := Metric.mem_ball.1 hz
        have h2 := Metric.mem_ball.1 h.choose_spec
        linarith)
    have hcc : c h.choose = c y := by
      rcases le_total (r h.choose) (r y) with hle | hle
      · exact hrc y h.choose (Metric.mem_ball.2 (by linarith))
      · exact (hrc h.choose y (Metric.mem_ball.2 (by rw [dist_comm]; linarith))).symm
    exact (dif_pos h).trans (congrArg (fun x => f x z) hcc)
  refine ⟨⋃ y : S, Metric.ball (y : E) (r y / 2), F, isOpen_iUnion fun _ => Metric.isOpen_ball,
    fun z hz => ?_, fun y => ⟨mem_iUnion.2 ⟨y, Metric.mem_ball_self (half_pos (hr y))⟩,
      eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos (hr y))))
        (hF y)⟩⟩
  obtain ⟨y, hy⟩ := mem_iUnion.1 hz
  exact (((hf (c y)).contDiffAt ((hU _).mem_nhds
    (hrU y (Metric.ball_subset_ball (half_le_self (hr y).le) hy)))).congr_of_eventuallyEq
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) (hF y))).contDiffWithinAt

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l}

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

include h hX hk in
/-- **The new link vectors are given by one smooth map** of finitely many coordinates. -/
theorem IsStage.exists_reLinkFormula (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∃ (N : ℕ) (O : Set (Ambient N n l × (Fin N → ℝ)))
      (F : Ambient N n l × (Fin N → ℝ) → Fin N → ℝ),
      IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧
      ∀ q ∈ wallSource p i j β, ∀ a b : ℝ,
        reArg k i N (bandVector p i j β q a b) q.2 ∈ O ∧
        reLink X i R W τ G p j β (bandVector p i j β q a b) =
          (linkProj k i (extendZero N (F (reArg k i N (bandVector p i j β q a b) q.2))),
            linkProj k i (extendZero N (fderiv ℝ F (reArg k i N (bandVector p i j β q a b) q.2)
              (reDir k i N (bandVector p i j β q a b) q.2)))) := by
  obtain ⟨N₁, U₁, Θ, -, hU₁, hΘ, hform⟩ := h.exists_segFormula hX hk j β
  obtain ⟨N₂, hN₂⟩ := exists_isWallRoom (X := X) (p := p) (i := i) (β := β) (R := R) hX hk
  let N := max N₁ N₂
  have hN : N₁ ≤ N := le_max_left _ _
  have hroom := hN₂ N (le_max_right _ _)
  have hwidth : ∀ zS ∈ p.strata i.succ β, (R zS.2.proj).N ≤ N := hroom.width
  let cut : Ambient N n l × (Fin N → ℝ) →L[ℝ] Ambient N₁ n l × (Fin N₁ → ℝ) :=
    ((Reduction.pad N N₁).prodMap (ContinuousLinearMap.id ℝ _)).prodMap (Reduction.pad N N₁)
  have hcut : ∀ z e, cut (reArg k i N z e) = reArg k i N₁ z e ∧
      cut (reDir k i N (l := l) (n := n) z e) = reDir k i N₁ z e := fun z e => by
    constructor <;>
    · refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) (funext fun c => ?_) <;>
      simp [cut, reArg, reDir, restrictSeq, Reduction.pad, c.isLt.trans_le hN]
  let Ux : (X.toStructured.bundle i.succ).Base → Set (Ambient N n l × (Fin N → ℝ)) := fun x =>
    cut ⁻¹' (U₁ ∩ Θ x ⁻¹' {e | ((e, 0) : (Fin (R x).N → ℝ) × (Fin 0 → ℝ)) ∈ (R x).O j})
  let f : (X.toStructured.bundle i.succ).Base → Ambient N n l × (Fin N → ℝ) → Fin N → ℝ :=
    fun x y => Reduction.pad (R x).N N ((R x).R j (Θ x (cut y), 0))
  have hUx : ∀ x, IsOpen (Ux x) := fun x =>
    ((hΘ x).continuousOn.isOpen_inter_preimage hU₁
      (((R x).isBandedRetraction.isOpen j).preimage
        (continuous_id.prodMk continuous_const))).preimage cut.continuous
  have hfx : ∀ x, ContDiffOn ℝ ∞ (f x) (Ux x) := fun x => by
    refine (Reduction.pad (R x).N N).contDiff.comp_contDiffOn ?_
    exact ((R x).isBandedRetraction.contDiffOn j).comp
      (((hΘ x).comp cut.contDiff.contDiffOn fun y hy => hy.1).prodMk contDiffOn_const)
      fun y hy => hy.2
  -- the label is locally constant
  let S : Set (Ambient N n l × (Fin N → ℝ)) := {y | ∃ q ∈ wallSource p i j β, ∃ a b : ℝ,
    y = reArg k i N (bandVector p i j β q a b) q.2}
  let stp : S → TotalInf n l := fun y =>
    (extendZero N (keepCoords N (stratumCoords k ((i : ℕ) + 1)) y.1.1.1),
      y.1.1.2.1, ⟨y.1.1.2.2, by
        obtain ⟨q, -, a, b, he⟩ := y.2
        rw [he]
        exact (bandVector p i j β q a b).1.2.2.2⟩)
  have hstpc : Continuous stp := by
    have h1 : Continuous fun y : S => y.1.1 := continuous_fst.comp continuous_subtype_val
    have hx : Continuous fun v : Fin N → ℝ =>
        extendZero N (keepCoords N (stratumCoords k ((i : ℕ) + 1)) v) := by
      refine continuous_pi fun c => ?_
      unfold extendZero
      split_ifs with hc
      · exact (continuous_apply _).comp (keepCoords N _).continuous
      · exact continuous_const
    exact (hx.comp (continuous_fst.comp h1)).prodMk
      ((continuous_fst.comp (continuous_snd.comp h1)).prodMk
        ((continuous_snd.comp (continuous_snd.comp h1)).subtype_mk _))
  have hstp : ∀ y : S, ∀ q ∈ wallSource p i j β, ∀ a b : ℝ,
      y.1 = reArg k i N (bandVector p i j β q a b) q.2 → stp y = q.1.1 := by
    intro y q hq a b he
    have z1 : ∀ c, N ≤ c → (wallFun p i j β q).1 c = 0 := fun c hc =>
      (hroom.zero j q hq c hc).1
    have hv : y.1.1 = (restrictSeq N (bandVector p i j β q a b).1.1,
        (bandVector p i j β q a b).1.2.1, (bandVector p i j β q a b).1.2.2.1) :=
      congrArg Prod.fst he
    refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
    · show extendZero N (keepCoords N _ y.1.1.1) = _
      have hind := congrArg (fun w : TotalInf n l => w.1)
        (stratumPoint_bandVector (p := p) hq a b)
      rw [congrArg Prod.fst hv, keepCoords_restrictSeq]
      refine (extendZero_restrictSeq fun c hc => ?_).trans hind
      refine indicator_apply_eq_zero.2 fun hcm => ?_
      have hne : c ≠ radialCoord k i := fun e =>
        radialCoord_notMem_stratumCoords i.isLt (e ▸ hcm)
      exact (Function.update_of_ne hne _ _).trans (z1 c hc)
    · exact congrArg (fun v : Ambient N n l => v.2.1) hv
    · exact congrArg (fun v : Ambient N n l => v.2.2) hv
  have hlab : ∀ y : S, ∃ x : (X.toStructured.bundle i.succ).Base,
      ∀ zS ∈ p.strata i.succ β, zS.1.1 = stp y → zS.2.proj = x := fun y => by
    obtain ⟨q, hq, a, b, he⟩ := y.2
    obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
    refine ⟨zS.2.proj, fun zS' hS' he' => proj_eq (p.2.1 i.succ) β hS' hS ?_⟩
    rw [he', hstp y q hq a b he, hzS]
  choose c hc using hlab
  have hloc : IsLocallyConstant c := (IsLocallyConstant.iff_exists_open c).2 fun y => by
    obtain ⟨q, hq, a, b, he⟩ := y.2
    obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
    obtain ⟨U, hU, hzU, hconst⟩ := (isBundleStratum_iff.1 (p.2.1 i.succ)).exists_isOpen_label hS
    have hy : zS.1.1 = stp y := by rw [hstp y q hq a b he, hzS]
    refine ⟨stp ⁻¹' U, hU.preimage hstpc, show stp y ∈ U from hy ▸ hzU, fun y' hy' => ?_⟩
    obtain ⟨q', hq', a', b', he'⟩ := y'.2
    obtain ⟨zS', hS', hzS', -⟩ := mem_wallSource_iff.1 hq'
    have hy₁ : zS'.1.1 = stp y' := by rw [hstp y' q' hq' a' b' he', hzS']
    rw [← hc y' zS' hS' hy₁, ← hc y zS hS hy]
    exact hconst zS' hS' (hy₁ ▸ hy')
  -- the values
  have hval : ∀ q ∈ wallSource p i j β, ∀ a b : ℝ, ∀ zS ∈ p.strata i.succ β, zS.1 = q.1 →
      reArg k i N (bandVector p i j β q a b) q.2 ∈ Ux zS.2.proj ∧
      reLink X i R W τ G p j β (bandVector p i j β q a b) =
        (linkProj k i (extendZero N (f zS.2.proj (reArg k i N (bandVector p i j β q a b) q.2))),
          linkProj k i (extendZero N (fderiv ℝ (f zS.2.proj)
            (reArg k i N (bandVector p i j β q a b) q.2)
            (reDir k i N (bandVector p i j β q a b) q.2)))) := by
    intro q hq a b zS hS hzS
    obtain ⟨hz, -, hev⟩ := hform q hq a b
    obtain ⟨e1, e2⟩ := hcut (bandVector p i j β q a b) q.2
    have h0 : segPoint R W G p j β zS.2.proj q (segTime τ W q a) =
        Θ zS.2.proj (reArg k i N₁ (bandVector p i j β q a b) q.2) := by
      rw [← segCurve_zero (R := R) (W := W) (τ := τ) (G := G) hq zS.2.proj a b,
        (hev zS.2.proj).self_of_nhds]
      simp only [zero_smul, add_zero]
    have hO := (h.segPoint_mem hq hS hzS (h.segTime_mem q a)).1
    rw [h0] at hO
    have hmem : reArg k i N (bandVector p i j β q a b) q.2 ∈ Ux zS.2.proj := by
      show cut _ ∈ U₁ ∩ _
      rw [e1]
      exact ⟨hz, hO⟩
    refine ⟨hmem, ?_⟩
    obtain ⟨d, hd, hre⟩ := h.exists_hasDerivAt_segCurve hX hk hq hS hzS a b
    obtain rfl := hd.unique (hasDerivAt_segCurve_formula hU₁ (hΘ zS.2.proj) hz (hev zS.2.proj))
    have hRd : DifferentiableAt ℝ (fun e => (R zS.2.proj).R j (e, 0))
        (Θ zS.2.proj (reArg k i N₁ (bandVector p i j β q a b) q.2)) :=
      DifferentiableAt.comp (g := (R zS.2.proj).R j) _
        ((((R zS.2.proj).isBandedRetraction.contDiffOn j).contDiffAt
          (((R zS.2.proj).isBandedRetraction.isOpen j).mem_nhds hO)).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hΘd : HasFDerivAt (fun y => Θ zS.2.proj (cut y))
        ((fderiv ℝ (Θ zS.2.proj) (cut (reArg k i N (bandVector p i j β q a b) q.2))).comp cut)
        (reArg k i N (bandVector p i j β q a b) q.2) :=
      HasFDerivAt.comp (g := Θ zS.2.proj) _
        (((hΘ zS.2.proj).contDiffAt (hU₁.mem_nhds (e1.symm ▸ hz)))
        |>.differentiableAt (by simp)).hasFDerivAt cut.hasFDerivAt
    have hfd : HasFDerivAt (f zS.2.proj) ((Reduction.pad (R zS.2.proj).N N).comp
        ((fderiv ℝ (fun e => (R zS.2.proj).R j (e, 0))
          (Θ zS.2.proj (cut (reArg k i N (bandVector p i j β q a b) q.2)))).comp
          ((fderiv ℝ (Θ zS.2.proj) (cut (reArg k i N (bandVector p i j β q a b) q.2))).comp cut)))
        (reArg k i N (bandVector p i j β q a b) q.2) :=
      (Reduction.pad (R zS.2.proj).N N).hasFDerivAt.comp _
        (HasFDerivAt.comp (g := fun e => (R zS.2.proj).R j (e, 0)) _
          (show DifferentiableAt ℝ (fun e => (R zS.2.proj).R j (e, 0)) _ from
            e1.symm ▸ hRd).hasFDerivAt
          hΘd)
    have hw := hwidth zS hS
    rw [hre, hfd.fderiv]
    simp only [f, ContinuousLinearMap.comp_apply, e1, e2, h0, Reduction.extendZero_pad hw]
  obtain ⟨O, F, hO, hF, hFy⟩ := exists_contDiffOn_glue hloc hUx hfx fun y => by
    obtain ⟨q, hq, a, b, he⟩ := y.2
    obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
    rw [← hc y zS hS (by rw [hstp y q hq a b he, hzS]), he]
    exact (hval q hq a b zS hS hzS).1
  refine ⟨N, O, F, hO, hF, fun q hq a b => ?_⟩
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  set y : S := ⟨_, q, hq, a, b, rfl⟩
  obtain ⟨hyO, heq⟩ := hFy y
  rw [← hc y zS hS (by rw [hstp y q hq a b rfl, hzS])] at heq
  refine ⟨hyO, (hval q hq a b zS hS hzS).2.trans ?_⟩
  rw [show F (reArg k i N (bandVector p i j β q a b) q.2) = _ from heq.self_of_nhds,
    show fderiv ℝ F (reArg k i N (bandVector p i j β q a b) q.2) = _ from heq.fderiv_eq]

include h hX hk in
/-- **The new link vectors are continuous in the band.** -/
theorem IsStage.continuousOn_reLink (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ContinuousOn (reLink X i R W τ G p j β)
      ((fun x : (FamilyVector n l × PointVector) × (ℝ × ℝ) =>
        bandVector p i j β x.1 x.2.1 x.2.2) '' (wallSource p i j β ×ˢ (Ico 0 W ×ˢ univ))) := by
  obtain ⟨N, O, F, hO, hF, hform⟩ := h.exists_reLinkFormula hX hk j β
  have := discreteTopology_label (X := X) i
  obtain ⟨g, hg, hgi⟩ := exists_continuousOn_leftInverse (p := p) (β := β)
    (isRegularLink_toStructured hk hX i j)
  set D := (fun x : (FamilyVector n l × PointVector) × (ℝ × ℝ) =>
    bandVector p i j β x.1 x.2.1 x.2.2) '' (wallSource p i j β ×ˢ (Ico 0 W ×ˢ univ))
  let s0 : FamilyVector n l → FamilyVector n l := setCoord (radialCoord k i) 0 0
  have hold : ∀ z ∈ D, ∃ q ∈ wallSource p i j β, ∃ a b : ℝ,
      z = bandVector p i j β q a b ∧ (g (s0 z)).2 = q.2 := by
    rintro _ ⟨⟨q, a, b⟩, ⟨hq, -⟩, rfl⟩
    refine ⟨q, hq, a, b, rfl, congrArg Prod.snd ?_⟩
    show g (setCoord _ 0 0 (bandVector p i j β q a b)) = q
    rw [setCoord_bandVector, bandVector_zero hq, hgi q hq]
  have hs0 : Continuous s0 := by unfold s0 setCoord; fun_prop
  have hmaps : MapsTo s0 D (wallVectors p i j β) := by
    rintro _ ⟨⟨q, a, b⟩, ⟨hq, -⟩, rfl⟩
    show setCoord _ 0 0 (bandVector p i j β q a b) ∈ _
    rw [setCoord_bandVector, bandVector_zero hq, ← wallImage_image
      (isRegularLink_toStructured hk hX i j)]
    exact mem_image_of_mem _ hq
  have he : ContinuousOn (fun z => (g (s0 z)).2) D :=
    continuous_snd.comp_continuousOn (hg.comp hs0.continuousOn hmaps)
  have hemb : Continuous (linkEmb k i) := CobordismSingularities.continuous_linkEmb i.isLt.le
  have hres : Continuous (restrictSeq N) := continuous_restrictSeq N
  have hA : ContinuousOn (fun z => reArg k i N z (g (s0 z)).2) D :=
    (((hres.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst))))).continuousOn).prodMk
      ((hres.comp hemb).comp_continuousOn (continuous_fst.comp_continuousOn he))
  have hD : ContinuousOn (fun z => reDir k i N z (g (s0 z)).2) D :=
    (((hres.comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_const)).continuousOn).prodMk
      ((hres.comp hemb).comp_continuousOn (continuous_snd.comp_continuousOn he))
  have hAO : MapsTo (fun z => reArg k i N z (g (s0 z)).2) D O := fun z hz => by
    obtain ⟨q, hq, a, b, rfl, he⟩ := hold z hz
    show reArg k i N _ _ ∈ O
    rw [he]
    exact (hform q hq a b).1
  have hext : Continuous fun v : Fin N → ℝ => linkProj k i (extendZero N v) := by
    refine continuous_pi fun c => ?_
    unfold linkProj extendZero
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  refine ((hext.comp_continuousOn (hF.continuousOn.comp hA hAO)).prodMk
    (hext.comp_continuousOn (((hF.continuousOn_fderiv_of_isOpen hO (by simp)).comp hA hAO).clm_apply
      hD))).congr fun z hz => ?_
  obtain ⟨q, hq, a, b, rfl, he⟩ := hold z hz
  rw [(hform q hq a b).2]
  simp only [Function.comp_def, he]

include h hX hk in
/-- **The new link vectors are smooth along the links** of the walls at and beyond the band. -/
theorem IsStage.smooth_reLink (i' : Fin k) (hi : i ≤ i') (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∀ q₀ ∈ wallSource p i' (j.castLE (Nat.succ_le_succ hi)) β,
      ∃ U : Set (TotalInf n l), IsOpen U ∧ q₀.1.1 ∈ U ∧
        ∃ (r r' : ℕ) (Ψ : TotalInf n l → (Fin r → ℝ) → (Fin r' → ℝ)), IsSmoothFamily U Ψ ∧
          ∀ q ∈ wallSource p i' (j.castLE (Nat.succ_le_succ hi)) β, q.1.1 ∈ U → q.1.2 = 0 →
            (wallFun p i' (j.castLE (Nat.succ_le_succ hi)) β q).1 (radialCoord k i) < W →
              ∃ e u : Fin r → ℝ, q.2 = (extendZero r e, extendZero r u) ∧
                reLink X i R W τ G p j β
                    (wallImage p i' (j.castLE (Nat.succ_le_succ hi)) β q) =
                  (extendZero r' (Ψ q.1.1 e), extendZero r' (fderiv ℝ (Ψ q.1.1) e u)) := by
  intro q₀ hq₀
  obtain ⟨N, O, F, hO, hF, hform⟩ := h.exists_reLinkFormula hX hk j β
  obtain ⟨U, hU, hqU, r, r', Ψ, hΨ, hrep⟩ :=
    (p.2.2.2.1 i' (j.castLE (Nat.succ_le_succ hi)) β).choose_spec.2.2.2.2.2.2 q₀ hq₀
  -- the band vectors over a compact neighbourhood of the times
  have hreg := isRegularLink_toStructured hk hX i j
  have := discreteTopology_label (X := X) i
  have hbox : q₀.1.1.2 ∈ boxFamily p.intervals := by
    obtain ⟨zS, hS, e, -⟩ := mem_wallSource_iff.1 hq₀
    rw [← e]
    exact p.subset_box i'.succ β hS
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨T, hT, hTsub, hTc⟩ := local_compact_nhds ((isOpen_boxes p.intervals).mem_nhds hbox)
  let P := (fun q : FamilyVector n l × PointVector => (q.1.1, q.2.1)) ''
    (wallSource p i j β ∩ {q | q.1.1.2 ∈ T})
  let arg : (TotalInf n l × (ℕ → ℝ)) × ℝ → Ambient N n l × (Fin N → ℝ) := fun y =>
    reArg k i N (bandVector p i j β ((y.1.1, 0), (y.1.2, 0)) y.2 0) (y.1.2, 0)
  have hargc : ContinuousOn arg (P ×ˢ Icc 0 W) := by
    have h0 : MapsTo (fun y : (TotalInf n l × (ℕ → ℝ)) × ℝ =>
        (((y.1.1, 0), (y.1.2, 0)) : FamilyVector n l × PointVector)) (P ×ˢ Icc 0 W)
        (wallSource p i j β) := by
      rintro ⟨⟨s, e⟩, a⟩ ⟨⟨q, ⟨hq, -⟩, he⟩, -⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact zero_mem_wallSource hreg hq
    have hw := (continuousOn_wallFun (p := p) (i := i) (j := j) (β := β)).comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_const)).continuousOn h0
    have hup : Continuous fun y : (ℕ → ℝ) × ℝ => Function.update y.1 (radialCoord k i) y.2 :=
      continuous_fst.update _ continuous_snd
    have hres : Continuous (restrictSeq N) := continuous_restrictSeq N
    refine ((hres.comp hup).comp_continuousOn
      ((continuous_fst.comp_continuousOn hw).prodMk continuousOn_snd)).prodMk ?_ |>.prodMk
      ((hres.comp ((CobordismSingularities.continuous_linkEmb i.isLt.le).comp
        (continuous_snd.comp continuous_fst))).continuousOn)
    exact ((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_fst.comp continuous_fst))))).continuousOn
  let B := arg '' (P ×ˢ Icc 0 W)
  have hB : IsCompact B :=
    ((isCompact_wallPoints hreg hTsub hTc).prod isCompact_Icc).image_of_continuousOn hargc
  have hband : ∀ q ∈ wallSource p i j β, q.1.1.2 ∈ T → ∀ a b : ℝ, a ∈ Icc 0 W →
      reArg k i N (bandVector p i j β q a b) q.2 ∈ B := fun q hq hqT a b ha =>
    ⟨((q.1.1, q.2.1), a), ⟨⟨q, ⟨hq, hqT⟩, rfl⟩, ha⟩,
      reArg_bandVector_eq (zero_mem_wallSource hreg hq) hq rfl rfl N a 0 b⟩
  have hBO : B ⊆ O := by
    rintro _ ⟨⟨_, a⟩, ⟨⟨q, ⟨hq, -⟩, rfl⟩, -⟩, rfl⟩
    exact (hform _ (zero_mem_wallSource hreg hq) a 0).1
  -- the map extended to all coordinates
  obtain ⟨B', hB', hBB', hB'O⟩ := exists_compact_between hB hO hBO
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ((⊤ : ℕ∞))) 𝓘(ℝ, Ambient N n l × (Fin N → ℝ)) hB.isClosed hBB'
  let H : Ambient N n l × (Fin N → ℝ) → Fin N → ℝ := fun y => θ y • F y
  have hH : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ O
    · exact θ.contMDiff.contDiff.contDiffAt.smul (hF.contDiffAt (hO.mem_nhds hy))
    · exact (contDiffAt_const (c := (0 : Fin N → ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hB'.isClosed.isOpen_compl.mem_nhds fun h => hy (hB'O h))
          fun z hz => by simp [H, hθ0 z hz])
  obtain ⟨V, hV, hBV, hV1⟩ := eventually_nhdsSet_iff_exists.1 hθ1
  have hHF : ∀ y ∈ B, H =ᶠ[𝓝 y] F := fun y hy =>
    eventually_of_mem (hV.mem_nhds (hBV hy)) fun z hz => by simp [H, hV1 z hz]
  -- the linear maps of coordinates
  let lam : (ℕ → ℝ) → ℕ → ℝ := fun v => if (i' : ℕ) = i then v else linkProj i' i v
  let M : ((Fin r' → ℝ) × (Fin r → ℝ)) × ((Fin n → ℝ) × (Fin (l + 1) → ℝ)) →ₗ[ℝ]
      Ambient N n l × (Fin N → ℝ) :=
    { toFun := fun x => ((restrictSeq N (extendZero r' x.1.1), x.2),
        restrictSeq N (linkEmb k i (lam (extendZero r x.1.2))))
      map_add' := fun x y => by
        refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) ?_
        · simp only [restrictSeq, extendZero, Prod.fst_add, Pi.add_apply]
          split_ifs <;> simp
        · simp only [Prod.snd_add]
          rw [← restrictSeq_add, ← linkEmb_add i.isLt.le]
          refine congrArg (fun v => restrictSeq N (linkEmb k i v)) (funext fun c => ?_)
          simp only [lam, Prod.fst_add, Prod.snd_add, Pi.add_apply]
          split_ifs <;> simp [linkProj, extendZero, *] <;> split_ifs <;> simp
      map_smul' := fun a x => by
        refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) ?_
        · simp only [restrictSeq, extendZero, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
          split_ifs <;> simp
        · simp only [Prod.smul_snd, RingHom.id_apply]
          rw [← restrictSeq_smul, ← linkEmb_smul i.isLt.le]
          refine congrArg (fun v => restrictSeq N (linkEmb k i v)) (funext fun c => ?_)
          simp only [lam, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
          split_ifs <;> simp [linkProj, extendZero, *] }
  let Λ := LinearMap.toContinuousLinearMap M
  have hΛ : ∀ v, Λ v = ((restrictSeq N (extendZero r' v.1.1), v.2),
      restrictSeq N (linkEmb k i (lam (extendZero r v.1.2)))) := fun v => rfl
  obtain ⟨R', hR'⟩ : ∃ R', ∀ c, R' ≤ c → N ≤ linkCoord k i c := by
    obtain ⟨R', hR'⟩ :=
      ((finite_Iio N).preimage (linkCoord_injective (k := k) i.isLt.le).injOn).bddAbove
    exact ⟨R' + 1, fun c hc => not_lt.1 fun hlt => absurd (hR' hlt) (Nat.not_le.2 hc)⟩
  let L : (Fin N → ℝ) →L[ℝ] (Fin R' → ℝ) := ContinuousLinearMap.pi fun c =>
    if hc : linkCoord k i c < N then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) ⟨_, hc⟩
    else 0
  have hL : ∀ v, extendZero R' (L v) = linkProj k i (extendZero N v) := fun v => funext fun c => by
    by_cases hc : c < R'
    · by_cases hcN : linkCoord k i c < N <;> simp [L, linkProj, extendZero, hc, hcN]
    · simp [linkProj, extendZero, hc, (hR' c (not_lt.1 hc)).not_gt]
  -- the family
  let t : TotalInf n l → (Fin n → ℝ) × (Fin (l + 1) → ℝ) := fun s => (s.2.1, s.2.2.1)
  have htc : Continuous t :=
    continuous_snd.fst.prodMk (continuous_subtype_val.comp continuous_snd.snd)
  let Φ : TotalInf n l → (Fin r → ℝ) → (Fin R' → ℝ) :=
    fun s e => L (H (Λ ((Ψ s e, e), t s)))
  let U' : Set (TotalInf n l) := U ∩ Prod.snd ⁻¹' interior T
  have hΦ : IsSmoothFamily U' Φ := by
    refine isSmoothFamily_iff_subtype.2 ?_
    have h1 : IsSmoothAlongFibres (fun y : (Fin r → ℝ) × U' => (Ψ y.2 y.1, y.1)) univ :=
      isSmoothAlongFibres_iff_forall.2 fun d =>
        ((isSmoothFamily_iff_subtype.1 (hΨ.mono inter_subset_left)).contDiffAlongFibres d).prodMk
          ((IsSmoothAlongFibres.of_contDiff contDiff_id).contDiffAlongFibres d)
    exact (IsSmoothAlongFibres.of_contDiff_param (P := U')
      (g := fun x : ((Fin r' → ℝ) × (Fin r → ℝ)) × ((Fin n → ℝ) × (Fin (l + 1) → ℝ)) =>
        L (H (Λ x))) (L.contDiff.comp (hH.comp Λ.contDiff))
      (htc.comp continuous_subtype_val) univ).comp h1 isOpen_univ isOpen_univ (mapsTo_univ _ _)
  refine ⟨U', hU.inter (isOpen_interior.preimage continuous_snd),
    ⟨hqU, mem_interior_iff_mem_nhds.2 hT⟩, r, R', Φ, hΦ, fun q hq hqU' h0 hlt => ?_⟩
  obtain ⟨e, u, he, hval⟩ := hrep q hq hqU'.1 h0
  change q.2 = _ at he
  change wallFun p i' (j.castLE (Nat.succ_le_succ hi)) β q = _ at hval
  refine ⟨e, u, he, ?_⟩
  obtain ⟨qi, hqi, a, b, ha, hy, h1, h2⟩ : ∃ qi ∈ wallSource p i j β, ∃ a b : ℝ, a ∈ Icc 0 W ∧
      wallImage p i' (j.castLE (Nat.succ_le_succ hi)) β q = bandVector p i j β qi a b ∧
        qi.2.1 = lam q.2.1 ∧ qi.2.2 = lam q.2.2 := by
    rcases hi.eq_or_lt with rfl | hlt'
    · exact ⟨q, hq, 0, 0, ⟨le_rfl, h.pos.le⟩, (bandVector_zero hq).symm, (if_pos rfl).symm,
        (if_pos rfl).symm⟩
    · obtain ⟨qi, hqi, a, b, ha, ha', hy, e1, e2⟩ :=
        exists_band_of_wall hk hX h.flat h.pos hlt' hq hlt
      have hne : (i' : ℕ) ≠ i := fun e => hlt'.ne' (Fin.ext e)
      exact ⟨qi, hqi, a, b, ⟨ha, ha'.le⟩, hy, by simp [lam, hne, e1], by simp [lam, hne, e2]⟩
  have hqT : qi.1.1.2 ∈ T := by
    rw [show qi.1.1.2 = q.1.1.2 from (congrArg (fun z : FamilyVector n l => z.1.2) hy).symm]
    exact interior_subset hqU'.2
  have hA : reArg k i N (bandVector p i j β qi a b) qi.2 = Λ ((Ψ q.1.1 e, e), t q.1.1) := by
    rw [← hy, hΛ]
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · exact congrArg (fun v : PointVector => restrictSeq N v.1) hval
    · exact congrArg (fun v => restrictSeq N (linkEmb k i v))
        (h1.trans (congrArg (fun v : PointVector => lam v.1) he))
  have hD : reDir k i N (bandVector p i j β qi a b) qi.2 =
      Λ ((fderiv ℝ (Ψ q.1.1) e u, u), (0, 0)) := by
    rw [← hy, hΛ]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_
    · exact congrArg (fun v : PointVector => restrictSeq N v.2) hval
    · exact congrArg Prod.snd h0
    · exact congrArg (fun v => restrictSeq N (linkEmb k i v))
        (h2.trans (congrArg (fun v : PointVector => lam v.2) he))
  rw [hy, (hform qi hqi a b).2, ← hL, ← hL]
  have hBmem := hband qi hqi hqT a b ha
  rw [hA] at hBmem
  have hd : HasFDerivAt (Φ q.1.1) (L.comp ((fderiv ℝ H (Λ ((Ψ q.1.1 e, e), t q.1.1))).comp
      (Λ.comp (((fderiv ℝ (Ψ q.1.1) e).prod (ContinuousLinearMap.id ℝ _)).prod 0)))) e :=
    L.hasFDerivAt.comp e (HasFDerivAt.comp (g := H) e
      ((hH.differentiable (by simp) _).hasFDerivAt)
      (Λ.hasFDerivAt.comp e
        ((((hΨ.1 _ hqU'.1).differentiable (by simp) e).hasFDerivAt.prodMk
          (hasFDerivAt_id e)).prodMk (hasFDerivAt_const _ e))))
  rw [hd.fderiv, hA, hD]
  simp only [Φ, ContinuousLinearMap.comp_apply, (hHF _ hBmem).fderiv_eq,
    (hHF _ hBmem).self_of_nhds, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.id_apply, Prod.mk_zero_zero]

end CobordismSingularities.Extend
