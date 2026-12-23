/-
The change of a parametrisation of a gluing cobordism at one marked point of an end.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.ChartPush
import Canon.Lemmas.DefectTQFT.Manifold.EndGerm
import Canon.Lemmas.DefectTQFT.Manifold.HalfGermExtend

/-!
# One marked point of an end

Near a marked point of an end a parametrisation of a gluing cobordism is changed to the collar.
The germ that does this keeps the line over the point with its framing, as the graph is straight
in the collar and vertical in the parametrisation; so does its extension with small support.

## Main results

* `DefectTQFT.FRS.IsGluingParam.exists_line_germ`: the germ keeps the line with its framing.
* `DefectTQFT.FRS.IsGluingParam.exists_end_push`: the change at one marked point.
-/

open CategoryTheory BordismB DGGPR RibbonGraphB Set Filter
  Topology Manifold Function
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ : ℝ}

namespace IsGluingParam

variable (h : IsGluingParam P glue N q δ)

include h in
/-- The lift has injective differential at the interior heights. -/
theorem injective_mfderiv_lift {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (y : S.surface.carrier) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (cylinderLift q) (v, y)) := by
  let pr : ℝ × S.surface.carrier → Icc (0 : ℝ) 1 × S.surface.carrier :=
    fun z => (projIcc (0 : ℝ) 1 zero_le_one z.1, z.2)
  let emb : Icc (0 : ℝ) 1 × S.surface.carrier → ℝ × S.surface.carrier := fun a => (a.1, a.2)
  have hseam : pr (v, y) ∉ P.seam := fun h' => hv.2.ne (by
    have h1 : ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = 1 := h'.1
    rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv)] at h1)
  have hpr : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) pr (v, y) :=
    (CGP.contMDiffAt_projIcc_prodMk hv y).mdifferentiableAt (by simp)
  have hemb : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) emb (pr (v, y)) :=
    (((contMDiff_subtypeVal_Icc (n := ∞)).comp contMDiff_fst).prodMk contMDiff_snd
      |>.mdifferentiable (by simp)) _
  have hid : emb ∘ pr =ᶠ[𝓝 (v, y)] id := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (x := ((v, y) : ℝ × _)) (Icc_mem_nhds hv.1 hv.2)] with z hz
    exact Prod.ext
      (by simp [emb, pr, projIcc_of_mem zero_le_one (show z.1 ∈ Icc (0 : ℝ) 1 from hz)])
      rfl
  have hi : Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) pr (v, y)) := by
    intro a b hab
    have e : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) (emb ∘ pr) (v, y) a =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) (emb ∘ pr) (v, y) b := by
      rw [mfderiv_comp (v, y) hemb hpr]
      exact congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) emb (pr (v, y))) hab
    rw [hid.mfderiv_eq, mfderiv_id] at e
    exact e
  rw [show cylinderLift q = q ∘ pr from rfl,
    mfderiv_comp (v, y) ((h.smooth _ hseam).1.mdifferentiableAt (by simp)) hpr]
  exact (h.smooth _ hseam).2.bijective_mfderiv.injective.comp hi

include h in
/-- A map of the surface which agrees with the parametrisation in changed parameters turns a
vector as its differential turns it. -/
theorem snd_fderiv_of_eq {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {m : S.surface.carrier}
    {G : EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}
    {R : S.surface.carrier → N.toBordismB.carrier}
    (hG : DifferentiableAt ℝ G (extChartAt (𝓡 2) m m))
    (hG₀ : G (extChartAt (𝓡 2) m m) = (v, extChartAt (𝓡 2) m m))
    (hR : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) R m)
    (hrel : (fun w => cylinderLift q ((G w).1, (extChartAt (𝓡 2) m).symm (G w).2))
      =ᶠ[𝓝 (extChartAt (𝓡 2) m m)] R ∘ (extChartAt (𝓡 2) m).symm)
    {u : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hu : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) R m u : EuclideanSpace ℝ (Fin (2 + 1))) =
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => cylinderLift q (t, m)) v 1 +
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift q (v, y)) m u) :
    (fderiv ℝ G (extChartAt (𝓡 2) m m) u).2 = b • u := by
  set w₀ := extChartAt (𝓡 2) m m with hw₀
  set c := (extChartAt (𝓡 2) m).symm with hc
  have hcw₀ : c w₀ = m := extChartAt_to_inv m
  have hcd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) c w₀ :=
    ((contMDiffOn_extChartAt_symm (n := ∞) m).contMDiffAt
      ((isOpen_extChartAt_target m).mem_nhds (mem_extChartAt_target m))).mdifferentiableAt (by simp)
  let Pr : EuclideanSpace ℝ (Fin 2) → ℝ × S.surface.carrier := fun w => ((G w).1, c (G w).2)
  have hPr₀ : Pr w₀ = (v, m) := by simp only [Pr, hG₀, hcw₀]
  have h2d : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) c (G w₀).2 := by
    rw [hG₀]; exact hcd
  have hPd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) Pr w₀ :=
    hG.fst.mdifferentiableAt.prodMk
      (MDifferentiableAt.comp (g := c) w₀ h2d hG.snd.mdifferentiableAt)
  set z : ℝ × EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) Pr w₀ u with hz
  have hz2 : z.2 = (fderiv ℝ G w₀ u).2 := by
    have h1 := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A u)
      ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) _).comp w₀ hPd.hasMFDerivAt).mfderiv
    refine h1.symm.trans ((mfderiv_comp_apply (g := c) w₀ h2d
      hG.snd.mdifferentiableAt u).trans ?_)
    rw [hG₀, mfderiv_eq_fderiv, fderiv.snd hG]
    exact mfderiv_chart_symm_self m _
  have hlift := h.mdifferentiableAt_lift hv m
  set D : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => cylinderLift q (t, m)) v 1
  set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift q (v, y)) m
  have hQ : ∀ w : ℝ × EuclideanSpace ℝ (Fin 2),
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (cylinderLift q) (v, m) w :
        EuclideanSpace ℝ (Fin (2 + 1))) = w.1 • D + A w.2 := fun w => by
    refine (mfderiv_prod_eq_add_apply (p := (v, m)) (v := w) hlift).trans
      (congrArg₂ (· + ·) ?_ rfl)
    set A' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => cylinderLift q (t, m)) v
    show A' w.1 = w.1 • A' 1
    rw [← map_smul, smul_eq_mul, mul_one]
  have hleft : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) (cylinderLift q ∘ Pr) w₀
      u : EuclideanSpace ℝ (Fin (2 + 1))) = z.1 • D + A z.2 := by
    refine (mfderiv_comp_apply w₀ (by rw [hPr₀]; exact hlift) hPd u).trans ?_
    rw [hPr₀]
    exact hQ z
  have hright : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) (R ∘ c) w₀
      u : EuclideanSpace ℝ (Fin (2 + 1))) = a • D + A (b • u) := by
    refine (mfderiv_comp_apply w₀ (by rw [hcw₀]; exact hR) hcd u).trans ?_
    rw [hcw₀]
    exact (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) R m) (mfderiv_chart_symm_self m u)).trans
      (hu.trans (congrArg (a • D + ·) (A.map_smul b u).symm))
  have key : z.1 • D + A z.2 = a • D + A (b • u) :=
    hleft.symm.trans ((congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) => M u) hrel.mfderiv_eq).trans hright)
  rw [← hz2]
  exact congrArg Prod.snd (h.injective_mfderiv_lift hv m
    ((hQ z).trans (key.trans (hQ (a, b • u)).symm)))

section Push

variable {top : Bool} {Y : ClosedOrientedManifold 2}
  {K : EuclideanHalfSpace 1 × Y.carrier → N.toBordismB.carrier}
  {γ : S.surface.carrier → Y.carrier} {m : MarkedPoint C S.surface} {p : MarkedPoint C Y}

include h

/-- Near an end the germ to the collar keeps the line over a marked point with its framing. -/
theorem exists_line_germ (hK : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K)
    (hγ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ γ m.pt) (hm : m ∈ S.marks) (hp : γ m.pt = p.pt)
    (hvec : ∃ k > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) γ m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
      k • (p.vec : EuclideanSpace ℝ (Fin 2)))
    (hu : ∀ a, q a = K (halfLineMk 0, γ m.pt) →
      a = (projIcc (0 : ℝ) 1 zero_le_one (level top), m.pt))
    (hfig : ∃ ε > (0 : ℝ), ∀ v, -outward top * v ∈ Ioo 0 ε →
      coreFigure (collarLine K top) p v ⊆ N.graph.figure.1)
    {W : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hW₀ : ((0 : ℝ), extChartAt (𝓡 2) m.pt m.pt) ∈ W)
    {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)} (hg : ContDiffOn ℝ ∞ g W)
    (hmem : ∀ x ∈ W, x.2 ∈ (extChartAt (𝓡 2) m.pt).target ∧
      (g x).2 ∈ (extChartAt (𝓡 2) m.pt).target ∧ |(g x).1| < 1)
    (heq : ∀ x ∈ W, 0 ≤ x.1 → 0 ≤ (g x).1 →
      q (projIcc (0 : ℝ) 1 zero_le_one (level top + -outward top * (g x).1),
        (extChartAt (𝓡 2) m.pt).symm (g x).2) =
          K (halfLineMk x.1, γ ((extChartAt (𝓡 2) m.pt).symm x.2)))
    (huniq : ∀ᶠ y in 𝓝 ((0 : ℝ), extChartAt (𝓡 2) m.pt m.pt), 0 ≤ y.1 → ∀ x ∈ W, 0 ≤ x.1 →
      q (projIcc (0 : ℝ) 1 zero_le_one (level top + -outward top * y.1),
        (extChartAt (𝓡 2) m.pt).symm y.2) =
          K (halfLineMk x.1, γ ((extChartAt (𝓡 2) m.pt).symm x.2)) → g x = y) :
    ∃ s₁ > (0 : ℝ), ∀ s ∈ Ioo 0 s₁, (s, extChartAt (𝓡 2) m.pt m.pt) ∈ W ∧
      (g (s, extChartAt (𝓡 2) m.pt m.pt)).2 = extChartAt (𝓡 2) m.pt m.pt ∧
      ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (b : ℝ), 0 < b ∧
        HasFDerivAt (fun w => (g (s, w)).2) L (extChartAt (𝓡 2) m.pt m.pt) ∧
        L m.vec = b • (m.vec : EuclideanSpace ℝ (Fin 2)) := by
  set e := extChartAt (𝓡 2) m.pt with he
  set w₀ := e m.pt with hw₀
  set t₀ := level top with ht₀
  set σ := -outward top with hσ
  have ht : t₀ = 0 ∧ σ = 1 ∨ t₀ = 1 ∧ σ = -1 := by cases top <;> simp [ht₀, hσ, level, outward]
  have hcw₀ : e.symm w₀ = m.pt := extChartAt_to_inv m.pt
  have hw₀t : w₀ ∈ e.target := mem_extChartAt_target m.pt
  have hetgt : IsOpen e.target := isOpen_extChartAt_target m.pt
  obtain ⟨k, hk, hkv⟩ := hvec
  obtain ⟨ε, hε, hfig⟩ := hfig
  obtain ⟨Nu, hNu, hNuo, hNu₀⟩ := eventually_nhds_iff.1 huniq
  -- a neighbourhood of the point of the cylinder
  let ι : Icc (0 : ℝ) 1 × S.surface.carrier → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun a => (σ * ((a.1 : ℝ) - t₀), e a.2)
  set a₀ : Icc (0 : ℝ) 1 × S.surface.carrier := (projIcc (0 : ℝ) 1 zero_le_one t₀, m.pt)
  have hι₀ : ι a₀ = (0, w₀) := by
    rcases ht with ⟨e1, -⟩ | ⟨e1, -⟩ <;> simp [ι, a₀, w₀, e1]
  have hιc : ContinuousAt ι a₀ :=
    ((continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub
      continuous_const)).continuousAt).prodMk
      (ContinuousAt.comp (g := e) (x := a₀) (continuousAt_extChartAt m.pt)
        continuous_snd.continuousAt)
  obtain ⟨Wa, hWa, hWao, ha₀⟩ := mem_nhds_iff.1 (inter_mem
    (hιc.preimage_mem_nhds (hNuo.mem_nhds (hι₀.symm ▸ hNu₀)))
    (continuous_snd.continuousAt.preimage_mem_nhds (x := a₀)
      (((S.finite_marks.sdiff (t := {m})).image MarkedPoint.pt).isClosed.isOpen_compl.mem_nhds
        fun ⟨m', ⟨hm', hne⟩, e'⟩ => hne (S.injOn_pt hm' hm e'))))
  have hbad : IsClosed (q '' Waᶜ) := (hWao.isClosed_compl.isCompact.image h.continuous).isClosed
  have hK0 : K (halfLineMk 0, γ m.pt) ∉ q '' Waᶜ := fun ⟨a, ha, e'⟩ => ha (hu a e' ▸ ha₀)
  have hcont : Continuous fun s : ℝ => K (halfLineMk s, γ m.pt) :=
    hK.contMDiff.continuous.comp (continuous_halfLineMk.prodMk continuous_const)
  obtain ⟨s₁, hs₁, hs⟩ := Metric.eventually_nhds_iff.1 ((hcont.tendsto 0).eventually
    (hbad.isOpen_compl.mem_nhds hK0) |>.and ((continuous_id.prodMk continuous_const).tendsto
      (0 : ℝ) |>.eventually (hW.mem_nhds hW₀)))
  refine ⟨min s₁ ε, lt_min hs₁ hε, fun s hs' => ?_⟩
  obtain ⟨hsbad, hsW⟩ := hs (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs'.1]; exact hs'.2.trans_le (min_le_left _ _))
  replace hsW : (s, w₀) ∈ W := hsW
  -- the point of the collar is on the line over the marked point
  have hσs : σ * (σ * s) = s := outward_mul_self top s
  have hline0 : ∀ y, collarLine K top (σ * s, y) = K (halfLineMk s, y) := fun y => by
    show K (halfLineMk (σ * (σ * s)), y) = _
    rw [hσs]
  have hz := hfig (σ * s) (by rw [hσs]; exact ⟨hs'.1, hs'.2.trans_le (min_le_right _ _)⟩)
    ⟨1, one_pos, 1, one_pos, 0, rfl⟩
  rw [h.figure_fst_eq] at hz
  simp only [mem_iUnion, exists_prop] at hz
  obtain ⟨m', hm', v, hv, α, -, β, hβ, c, hzeq⟩ := hz
  have hpt : K (halfLineMk s, p.pt) = q (projIcc (0 : ℝ) 1 zero_le_one v, m'.pt) :=
    (hline0 _).symm.trans (congrArg Sigma.fst hzeq)
  have hva : (projIcc (0 : ℝ) 1 zero_le_one v, m'.pt) ∈ Wa := by
    by_contra hc
    exact hsbad ⟨_, hc, by rw [hp]; exact hpt.symm⟩
  obtain rfl : m' = m := by
    by_contra hne
    exact (hWa hva).2 ⟨m', ⟨hm', hne⟩, rfl⟩
  have hvI : ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = v := by
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv.1)]
  have hy0 : 0 < σ * (v - t₀) := by
    rcases ht with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> linarith [hv.1.1, hv.1.2]
  have hback : t₀ + σ * (σ * (v - t₀)) = v := by
    rw [← mul_assoc, show σ * σ = 1 by rcases ht with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] <;> norm_num]
    ring
  have hgs : g (s, w₀) = (σ * (v - t₀), w₀) := by
    have hmemNu : (σ * (v - t₀), w₀) ∈ Nu := by
      have := (hWa hva).1
      rwa [mem_preimage, show ι (projIcc (0 : ℝ) 1 zero_le_one v, m'.pt) = (σ * (v - t₀), w₀) by
        simp only [ι, hvI, w₀]] at this
    refine hNu _ hmemNu hy0.le (s, w₀) hsW hs'.1.le ?_
    show q (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * (σ * (v - t₀))), e.symm w₀) =
      K (halfLineMk s, γ (e.symm w₀))
    rw [hback, hcw₀, hp, hpt]
  refine ⟨hsW, congrArg Prod.snd hgs, ?_⟩
  -- the framing
  have hgd : DifferentiableAt ℝ g (s, w₀) :=
    (hg.contDiffAt (hW.mem_nhds hsW)).differentiableAt (by simp)
  have hin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => (s, w))
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) w₀ :=
    (hasFDerivAt_const s w₀).prodMk (hasFDerivAt_id w₀)
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp ((fderiv ℝ g (s, w₀)).comp
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)))
  have hL : HasFDerivAt (fun w => (g (s, w)).2) L w₀ :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp w₀
      (hgd.hasFDerivAt.comp w₀ hin)
  refine ⟨L, k * β, mul_pos hk hβ, hL, ?_⟩
  have hKd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine K top (σ * s, y))
      (γ m'.pt) :=
    (mdifferentiableAt_collarLine hK (by rw [← hσ, hσs]; exact hs'.1) _).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hG1 : DifferentiableAt ℝ (fun w => t₀ + σ * (g (s, w)).1) w₀ :=
    ((hgd.comp w₀ hin.differentiableAt).fst.const_mul σ).const_add t₀
  have hG := hG1.prodMk hL.differentiableAt
  have hlast := h.snd_fderiv_of_eq hv.1
    (G := fun w => (t₀ + σ * (g (s, w)).1, (g (s, w)).2))
    (R := (fun y => collarLine K top (σ * s, y)) ∘ γ) hG
    (by show (t₀ + σ * (g (s, w₀)).1, (g (s, w₀)).2) = (v, w₀); rw [hgs, hback])
    (hKd.comp _ (hγ.mdifferentiableAt (by simp))) ?_ (u := m'.vec) (a := k * c) (b := k * β) ?_
  · rw [← he, ← hw₀, DifferentiableAt.fderiv_prodMk hG1 hL.differentiableAt, hL.fderiv] at hlast
    exact hlast
  · filter_upwards [hin.continuousAt.preimage_mem_nhds (hW.mem_nhds hsW),
      ((continuous_fst.continuousAt.comp hgd.continuousAt).comp hin.continuousAt).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show (g (s, w₀)).1 ∈ Ioi (0 : ℝ) by rw [hgs]; exact hy0))]
      with w hwW hw0
    show q (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * (g (s, w)).1), e.symm (g (s, w)).2) =
      collarLine K top (σ * s, γ (e.symm w))
    rw [hline0, heq (s, w) hwW hs'.1.le (le_of_lt hw0)]
  · have h1 := congrArg (fun z : Σ z : N.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) z ×
      TangentSpace (𝓡∂ (2 + 1)) z × C => (z.2.2.1 : EuclideanSpace ℝ (Fin (2 + 1)))) hzeq
    refine (mfderiv_comp_apply (g := fun y => collarLine K top (σ * s, y)) m'.pt hKd
      (hγ.mdifferentiableAt (by simp)) m'.vec).trans ?_
    rw [hp]
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine K top (σ * s, y)) p.pt
    let D : EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => cylinderLift q (t, m'.pt)) v 1
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift q (v, y)) m'.pt
    have hB : B p.vec = β • A m'.vec + c • D := by simpa [A, B, D] using! h1
    refine ((congrArg B hkv).trans (B.map_smul k p.vec)).trans ?_
    rw [hB, smul_add, smul_smul, smul_smul]
    exact add_comm _ _

/-- **One marked point of an end.**  A parametrisation changes near a marked point of an end to
one given there by the collar, without change away from there. -/
theorem exists_end_push (hK : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K)
    (hγ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ γ m.pt) (hm : m ∈ S.marks)
    (hmc : top = true → m.pt ∉ P.closedCaps) (hp : γ m.pt = p.pt)
    (hvec : ∃ k > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) γ m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
      k • (p.vec : EuclideanSpace ℝ (Fin 2)))
    (h0 : ∀ᶠ y in 𝓝 m.pt,
      q (projIcc (0 : ℝ) 1 zero_le_one (level top), y) = K (halfLineMk 0, γ y))
    (hu : ∀ a, q a = K (halfLineMk 0, γ m.pt) →
      a = (projIcc (0 : ℝ) 1 zero_le_one (level top), m.pt))
    (hfig : ∃ ε > (0 : ℝ), ∀ v, -outward top * v ∈ Ioo 0 ε →
      coreFigure (collarLine K top) p v ⊆ N.graph.figure.1) :
    ∃ q', IsGluingParam P glue N q' δ ∧
      (∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 m.pt, ∀ s : ℝ, 0 ≤ s → s < r →
        q' (projIcc (0 : ℝ) 1 zero_le_one (level top + -outward top * s), y) =
          K (halfLineMk s, γ y)) ∧
      (∀ m' ∈ S.marks, m' ≠ m → ∀ᶠ y in 𝓝 m'.pt, ∀ t, q' (t, y) = q (t, y)) ∧
      ∀ a : Icc (0 : ℝ) 1 × S.surface.carrier,
        1 / 4 ≤ |(a.1 : ℝ) - level top| → q' a = q a := by
  set t₀ := level top with ht₀
  set σ := -outward top with hσ
  have ht : t₀ = 0 ∧ σ = 1 ∨ t₀ = 1 ∧ σ = -1 := by cases top <;> simp [ht₀, hσ, level, outward]
  have htop : t₀ = 1 → top = true := by cases top <;> simp [ht₀, level]
  have hσ2 : σ * σ = 1 := by rcases ht with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] <;> norm_num
  have hrev : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (t - t₀) := fun t h => by
    rcases ht with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> linarith [h.1, h.2]
  have htback : ∀ t : ℝ, t₀ + σ * (σ * (t - t₀)) = t := fun t => by
    linear_combination (t - t₀) * hσ2
  set a₀ : Icc (0 : ℝ) 1 × S.surface.carrier := (projIcc (0 : ℝ) 1 zero_le_one t₀, m.pt) with ha₀
  have hseam : a₀ ∉ P.seam := fun h' => by
    rcases ht with ⟨e1, -⟩ | ⟨e1, -⟩
    · have h1 : ((projIcc (0 : ℝ) 1 zero_le_one t₀ : Icc (0 : ℝ) 1) : ℝ) = 1 := h'.1
      simp [e1] at h1
    · obtain ⟨i, b, z, hz, e'⟩ : ∃ i b z, z ∈ {z ∈ hemisphere b | z.2.2 = 0} ∧
          P.cap i b z = m.pt := by simpa [ArcPairs.rims, a₀] using h'.2
      exact hmc (htop e1) (mem_iUnion₂.2 ⟨i, b, z, hz.1, e'⟩)
  -- the germ and the part of it that keeps the line
  obtain ⟨W, g, hW, hW₀, hg, hgfix, hgpos, hmem, heq, huniq⟩ := exists_end_germ ht
    (hK (halfLineMk 0, γ m.pt)) hγ h.continuous
    ((P.isClosed_seam.isOpen_compl.eventually_mem hseam).mono fun a ha => (h.smooth a ha).1)
    (h.smooth a₀ hseam).2.bijective_mfderiv.injective h0
  obtain ⟨s₁, hs₁, hline⟩ :=
    h.exists_line_germ hK hγ hm hp hvec hu hfig hW hW₀ hg hmem heq huniq
  set e := extChartAt (𝓡 2) m.pt with he
  set w₀ := e m.pt with hw₀
  have hw₀t : w₀ ∈ e.target := mem_extChartAt_target m.pt
  have hetgt : IsOpen e.target := isOpen_extChartAt_target m.pt
  have hcw₀ : e.symm w₀ = m.pt := extChartAt_to_inv m.pt
  set W₁ : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := W ∩ {x | |x.1| < s₁}
  have hW₁ : IsOpen W₁ := hW.inter (isOpen_lt continuous_fst.abs continuous_const)
  -- the region of the surface
  set Us : Set S.surface.carrier :=
    (MarkedPoint.pt '' (S.marks \ {m}))ᶜ ∩ {y | top = true → y ∉ P.closedCaps}
  have hUs : IsOpen Us := (((S.finite_marks.sdiff).image _).isClosed.isOpen_compl).inter (by
    by_cases ht' : top = true
    · simpa [ht', ← compl_ofPred] using P.isClosed_closedCaps.isOpen_compl
    · simp [ht'])
  set O : Set (EuclideanSpace ℝ (Fin 2)) := e.target ∩ e.symm ⁻¹' Us
  have hO : IsOpen O :=
    (continuousOn_extChartAt_symm m.pt).isOpen_inter_preimage hetgt hUs
  have hw₀O : w₀ ∈ O := ⟨hw₀t, by
    rw [mem_preimage, hcw₀]
    exact ⟨fun ⟨m', ⟨hm', hne⟩, e'⟩ => hne (S.injOn_pt hm' hm e'), hmc⟩⟩
  obtain ⟨Γ, ζ, W', ε, hε, hW'o, hW', -, hΓg, ⟨C', hC', hC'O, hfar⟩, hΓ0, hsign, -, hζ, hΓ2⟩ :=
    exists_diffeomorph_eq_germ_half (K := {w₀}) isCompact_singleton hO
      (singleton_subset_iff.2 hw₀O) hW₁
      (fun w hw => by rw [mem_singleton_iff.1 hw]; exact ⟨hW₀, by simpa using hs₁⟩)
      (hg.mono inter_subset_left) (fun w hw => hgfix w hw.1)
      (fun w hw => by rw [mem_singleton_iff.1 hw]; exact hgpos) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hw₀W' : w₀ ∈ W' := hW' rfl
  obtain ⟨Φ, Ψ, Lc, hΨ, hor, hΦ, hLc, hLcO, hΦfix⟩ :=
    exists_chart_push ht hO inter_subset_left Γ hC' hC'O hfar hΓ0 hsign
  have hLcUs : Lc ⊆ Us := hLcO.trans (by rintro _ ⟨w, hw, rfl⟩; exact hw.2)
  have hΨfix : ∀ a : Icc (0 : ℝ) 1 × S.surface.carrier,
      (1 / 4 ≤ |(a.1 : ℝ) - t₀| ∨ (a.1 : ℝ) = 0 ∨ (a.1 : ℝ) = 1 ∨ a.2 ∉ Lc) → Ψ a = a := by
    intro a ha
    obtain ⟨e1, e2⟩ := hΨ a
    rw [hΦfix ((a.1 : ℝ), a.2) ha] at e1 e2
    exact Prod.ext (Subtype.ext e1) e2
  have hΨ1 : ∀ a, (a.1 : ℝ) = 1 → Ψ a = a := fun a ha => hΨfix a (Or.inr (Or.inr (Or.inl ha)))
  have hoff : ∀ m' ∈ S.marks, m' ≠ m → ∀ᶠ y in 𝓝 m'.pt, y ∉ Lc := fun m' hm' hne =>
    hLc.isOpen_compl.mem_nhds fun hc => (hLcUs hc).1 ⟨m', ⟨hm', hne⟩, rfl⟩
  -- the line over the marked point
  have hmix : ∀ s, 0 < s → (Γ (s, w₀)).2 = w₀ ∧
      ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (b : ℝ), 0 < b ∧
        HasFDerivAt (fun w => (Γ (s, w)).2) A w₀ ∧
          A m.vec = b • (m.vec : EuclideanSpace ℝ (Fin 2)) := fun s hs =>
    exists_pos_hasFDerivAt_mix (G := fun w => (Γ (s, w)).2) (g := fun w => (g (s, w)).2) (hζ s)
      (eventually_of_mem (hW'o.mem_nhds hw₀W') fun w hw => (hΓ2 s w hw).2)
      ((hΓ2 s w₀ hw₀W').1.elim
        (fun hc => Or.inr (hline s ⟨hs, (le_abs_self s).trans_lt hc.2⟩).2) Or.inl)
  -- the change of parametrisation
  refine ⟨q ∘ Ψ, h.comp Ψ Φ hΨ (fun z => Φ.mdifferentiable (by simp) z) (hor _)
    (fun a ha => hΨfix a (Or.inr (Or.inl ha)))
    (fun a => ⟨fun ha => (congrArg (fun b => (b.1 : ℝ)) (Ψ.injective (hΨ1 _ ha)).symm).trans ha,
      fun ha => (congrArg (fun b => (b.1 : ℝ)) (hΨ1 a ha)).trans ha⟩)
    (fun s _ => hΨ1 _ rfl) (fun s s' => by rw [hΨ1 _ rfl, hΨ1 _ rfl]) (fun m' hm' => ?_) h.width
    fun i => ?_, ?_, fun m' hm' hne => (hoff m' hm' hne).mono fun y hy t =>
      congrArg q (hΨfix (t, y) (Or.inr (Or.inr (Or.inr hy)))),
    fun a ha => congrArg q (hΨfix a (Or.inl ha))⟩
  · by_cases hne : m' = m
    · subst hne
      exact P.exists_line_motion ht hO hw₀O (by rw [hΓ0]) hmix Φ hΦ
        (hΦfix _ (Or.inr (Or.inl rfl))) (hΦfix _ (Or.inr (Or.inr (Or.inl rfl)))) fun hc => by
          rcases ht with ⟨e1, -⟩ | ⟨e1, -⟩
          · exact hΦfix _ (Or.inl (by rw [e1]; norm_num))
          · exact absurd (P.centres_subset_closedCaps hc) (hmc (htop e1))
    · refine ⟨id, bijOn_id _, fun v _ => ?_⟩
      have hev := hoff m' hm' hne
      refine ⟨Eventually.of_forall fun t =>
        hΦfix (t, m'.pt) (Or.inr (Or.inr (Or.inr hev.self_of_nhds))),
        ⟨1, one_pos, hasDerivAt_id v⟩, 1, one_pos, ?_⟩
      have hid : (fun y => (Φ (v, y)).2) =ᶠ[𝓝 m'.pt] id :=
        hev.mono fun y hy => congrArg Prod.snd (hΦfix (v, y) (Or.inr (Or.inr (Or.inr hy))))
      rw [hid.mfderiv_eq, mfderiv_id]
      exact (one_smul ℝ _).symm
  · have hcoupon : P.couponSquare (q ∘ Ψ) δ i = P.couponSquare q δ i :=
      P.couponSquare_congr h.width i fun t y ht'' hy => congrArg q (hΨfix _ (by
        rcases ht with ⟨e1, -⟩ | ⟨e1, -⟩
        · exact Or.inl (by
            rw [e1, sub_zero]
            exact (show (1 / 4 : ℝ) ≤ t by linarith).trans (le_abs_self _))
        · exact Or.inr (Or.inr (Or.inr fun hc =>
            (hLcUs hc).2 (htop e1) hy))))
    rw [hcoupon]
    exact IsSameCoupon.refl _
  · -- the normalised germ
    have hnb : ∀ᶠ x in 𝓝 ((0 : ℝ), w₀), (x ∈ W ∧ |x.1| < ε) ∧ x.2 ∈ W' ∧ x.2 ∈ O :=
      inter_mem (inter_mem (hW.mem_nhds hW₀)
        ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds
          (show |((0 : ℝ), w₀).1| < ε by simpa using hε)))
        (continuous_snd.continuousAt.preimage_mem_nhds ((hW'o.inter hO).mem_nhds ⟨hw₀W', hw₀O⟩))
    rw [nhds_prod_eq] at hnb
    obtain ⟨pa, hpa, pb, hpb, hbox⟩ := eventually_prod_iff.1 hnb
    obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff.1 hpa
    refine ⟨min r 1, lt_min hr one_pos, ?_⟩
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) m.pt,
      (continuousAt_extChartAt m.pt).eventually hpb] with y hy hyb s hs0 hs
    obtain ⟨⟨hsW, hsε⟩, hsW', hsO⟩ := hbox (hrball (y := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs.trans_le (min_le_left _ _))) hyb
    have hg0 : 0 ≤ (g (s, e y)).1 := by
      rw [← hΓg s (e y) hsε hsW', ← sign_nonneg_iff, hsign, sign_nonneg_iff]
      exact hs0
    have hts : t₀ + σ * s ∈ Icc (0 : ℝ) 1 := by
      have h1 : s ≤ 1 := hs.le.trans (min_le_right _ _)
      rcases ht with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> constructor <;> linarith
    have h2 := heq (s, e y) hsW hs0 hg0
    rw [e.left_inv hy] at h2
    exact (congrArg q (push_apply hΨ hy hts
      ((hΦ (s, e y) hsO).trans (congrArg (slabParam t₀ σ e.symm) (hΓg s (e y) hsε hsW'))))).trans h2

end Push

end IsGluingParam

end DefectTQFT.FRS

end
