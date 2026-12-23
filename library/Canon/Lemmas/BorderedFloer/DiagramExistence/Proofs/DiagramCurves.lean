/-
The curves of the diagram on the middle surface.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CoreLoop
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.MiddleSurface
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.SurfaceType
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopProduct
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Curves on the middle surface

Circles of the manifold on the middle level are circles of the middle surface.  The cores closed
up through the centre land on the middle level as the arcs: smooth loops, regular off the centre,
straight in the chart there, and off the circles that come from the saddles below.  With those
circles they leave a connected part of the surface, as the radii and the finitely many feet do in
the surface of the pointed matched circle.

## Main definitions

* `BorderedFloer.IsLanded.arcCurve`: the arcs.

## Main results

* `BorderedFloer.IsMiddleSurface.exists_lift_circle`.
* `BorderedFloer.IsMiddleSurface.contMDiff_arcCurve`, `velocity_arcCurve_ne_zero`,
  `symm_mem_range_arcCurve_iff`.
* `BorderedFloer.IsMiddleSurface.isConnected_compl_lower`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

namespace PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- Every pair has a point. -/
theorem exists_matching_eq (i : Fin (2 * k)) : ∃ p, Z.matching p = i := by
  have h : (Finset.univ.filter fun q => Z.matching q = i).Nonempty :=
    Finset.card_pos.1 (by rw [Z.card_fiber i]; exact two_pos)
  obtain ⟨p, hp⟩ := h
  exact ⟨p, (Finset.mem_filter.1 hp).2⟩

/-- The angle of the middle of a side is strictly between zero and a full turn. -/
theorem midAngle_mem (p : Fin (4 * k)) : midAngle p ∈ Ioo 0 (2 * Real.pi) := by
  have hp : (p : ℝ) + 1 ≤ ((4 * k : ℕ) : ℝ) := by exact_mod_cast (p.2 : (p : ℕ) + 1 ≤ 4 * k)
  push_cast at hp
  have hk : (0 : ℝ) < 4 * k := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℕ))]
  refine ⟨by unfold midAngle; positivity, ?_⟩
  rw [midAngle, div_lt_iff₀ hk]
  exact mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos

/-- The angles of the middles increase with the side. -/
theorem strictMono_midAngle : StrictMono (midAngle (k := k)) := fun p q h => by
  have hk : (0 : ℝ) < 4 * k := by
    have := q.2
    exact_mod_cast show 0 < 4 * k by omega
  have : (p : ℝ) < (q : ℝ) := by exact_mod_cast h
  unfold midAngle
  exact (div_lt_div_iff_of_pos_right hk).2 (mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos)

/-- The radii are the centre and the loops of the cores. -/
theorem mem_radii_zero_iff {x : Z.Surface} :
    x ∈ Z.radii 0 ↔ x = Z.planePoint 0 ∨ ∃ p, x ∈ range (Z.coreLoop p) := by
  have hray : ∀ (q : Fin (4 * k)) {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k)) =
        Z.planePoint ((r : ℂ) * Complex.exp ((midAngle q : ℂ) * Complex.I)) := fun q r hr => by
    rw [Z.polar_eq_planePoint hr, midAngle, mul_div_assoc]
  simp only [radii, closedBall_zero, image_singleton, mem_union, mem_singleton_iff, mem_ofPred_eq,
    mem_range_coreLoop]
  constructor
  · rintro (h | ⟨q, r, hr, rfl⟩)
    · exact .inl h
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact .inl (by rw [hray q hr]; simp)
    · exact .inr ⟨q, .inr ⟨q, r, rfl, ⟨hr0, hr.2⟩, hray q hr⟩⟩
  · rintro (h | ⟨p, h | ⟨q, r, -, hr, rfl⟩⟩)
    · exact .inl h
    · exact .inl h
    · exact .inr ⟨q, r, Ioc_subset_Icc_self hr, (hray q (Ioc_subset_Icc_self hr)).symm⟩

end PointedMatchedCircle

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {k : ℕ} {Z : PointedMatchedCircle k}
  {ψ : Z.Surface ≃ₜ M.carrier}

namespace IsLanded

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (h : IsLanded W f v δ low high c Θ ψ)

include h

omit [IsEmpty N.carrier] in
/-- The loops of the cores miss the feet. -/
theorem coreLoop_notMem (p : Fin (4 * k)) (u : Circle) :
    ψ (Z.coreLoop p u) ∉ columnFeet W f δ low Θ := by
  by_cases hu : u = 1
  · rw [PointedMatchedCircle.coreLoop, if_pos hu]
    exact h.disc_notMem 0 (by norm_num)
  rw [PointedMatchedCircle.coreLoop, if_neg hu]
  set t := PointedMatchedCircle.coreTime u
  by_cases ht : |t| ≤ Real.log 2
  · exact h.core_notMem p t ht
  rw [PointedMatchedCircle.sideMap]
  have he : Real.exp (-|t|) ≤ 3 / 4 := by
    have h2 : Real.exp (-|t|) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.2 (by linarith [not_le.1 ht])
    rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos] at h2
    linarith
  split_ifs with hs
  · refine h.disc_notMem _ ?_
    rw [PointedMatchedCircle.norm_sectorPoint, Complex.ofReal_re]
    rwa [abs_of_nonpos (show t ≤ 0 by simpa using hs), neg_neg] at he
  · refine h.disc_notMem _ ?_
    rw [PointedMatchedCircle.norm_sectorPoint, Complex.neg_re, Complex.ofReal_re]
    rwa [abs_of_pos (show 0 < t by simpa using hs)] at he

/-- **The arcs**: the loops of the cores landed on the middle level. -/
def arcCurve (p : Fin (4 * k)) (u : Circle) : middleLevel W f c :=
  ⟨column W f δ c Θ c (ψ (Z.coreLoop p u)),
    F.middle_mem_interior (F.f_column_middle (h.coreLoop_notMem p u)),
    F.f_column_middle (h.coreLoop_notMem p u)⟩

omit [IsEmpty N.carrier] in
/-- The axis of a strip is parametrised regularly. -/
theorem regular_sideLine (p : Fin (4 * k)) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => ψ (Z.sideMap p t)) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => ψ (Z.sideMap p t)) t (1 : ℝ) ≠ 0 := by
  have key : ∀ (g : ℂ → M.carrier) (h' : ℝ → ℂ) (d : ℂ), ContDiff ℝ ∞ h' → HasDerivAt h' d t →
      d ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g (h' t) →
      (fun t : ℝ => ψ (Z.sideMap p t)) =ᶠ[𝓝 t] g ∘ h' →
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => ψ (Z.sideMap p t)) t ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => ψ (Z.sideMap p t)) t (1 : ℝ) ≠ 0 := by
    intro g h' d hs hd hne hg he
    refine ⟨(hg.contMDiffAt.comp t hs.contMDiff.contMDiffAt).congr_of_eventuallyEq he, ?_⟩
    rw [he.mfderiv_eq, mfderiv_comp t (hg.mdifferentiableAt (by simp))
      (hs.contMDiff.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      hd.hasFDerivAt.fderiv]
    intro h0
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g (h' t) d = 0 :=
      (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g (h' t)) (one_smul ℝ d).symm).trans h0
    exact hne ((hg.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 h1)
  by_cases ht : |t| ≤ Real.log 2
  · exact key _ ((↑) : ℝ → ℂ) 1 Complex.ofRealCLM.contDiff Complex.ofRealCLM.hasDerivAt one_ne_zero
      (h.core p t ht) (Eventually.of_forall fun _ => rfl)
  -- beyond the box the axis is a radius of the disc
  have ht0 : t ≠ 0 := fun h0 => ht (by simp [h0, Real.log_nonneg])
  obtain ⟨q, ε, hε, hneg, hev⟩ : ∃ (q : Fin (4 * k)) (ε : ℝ), ε ≠ 0 ∧ ε * t = -|t| ∧
      ∀ᶠ s : ℝ in 𝓝 t,
        Z.sideMap p s = Z.planePoint (PointedMatchedCircle.sectorPoint q (ε * s : ℝ)) := by
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · refine ⟨p, 1, one_ne_zero, by rw [abs_of_neg hlt]; ring, ?_⟩
      filter_upwards [eventually_lt_nhds hlt] with s hs
      rw [PointedMatchedCircle.sideMap, if_pos (by simpa using hs.le), one_mul]
    · refine ⟨Z.partner p, -1, by norm_num, by rw [abs_of_pos hgt]; ring, ?_⟩
      filter_upwards [eventually_gt_nhds hgt] with s hs
      rw [PointedMatchedCircle.sideMap, if_neg (by simpa using hs), neg_one_mul, Complex.ofReal_neg]
  set e := Complex.exp ((PointedMatchedCircle.midAngle q : ℂ) * Complex.I)
  refine key (fun z => ψ (Z.planePoint z)) (fun s => (Real.exp (ε * s) : ℂ) * e)
    ((Real.exp (ε * t) * (ε * 1) : ℝ) * e) ?_ ?_ ?_ (h.disc _ ?_) ?_
  · exact (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul contDiff_const
  · exact ((((hasDerivAt_id t).const_mul ε).exp).ofReal_comp).mul_const e
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2
      (mul_ne_zero (Real.exp_ne_zero _) (by simpa using hε))) (Complex.exp_ne_zero _)
  · show ‖(Real.exp (ε * t) : ℂ) * e‖ ≤ 3 / 4
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (Real.exp_nonneg _), hneg]
    have h2 : Real.exp (-|t|) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.2 (by linarith [not_le.1 ht])
    rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos] at h2
    linarith
  · filter_upwards [hev] with s hs
    rw [hs]
    simp only [comp_apply, PointedMatchedCircle.sectorPoint_ofReal, e]

/-- The arcs have no double points. -/
theorem injective_arcCurve (p : Fin (4 * k)) : Injective (h.arcCurve F p) := fun u u' e => by
  have h1 := F.injOn_column
    (F.middle_mem_domain (h.coreLoop_notMem p u) ⟨F.middle_pos.le, le_rfl⟩)
    (F.middle_mem_domain (h.coreLoop_notMem p u') ⟨F.middle_pos.le, le_rfl⟩)
    (congrArg Subtype.val e :)
  exact Z.coreLoop_injective p (ψ.injective (congrArg Prod.snd h1))

/-- The arcs are off the points that come from saddles below. -/
theorem not_tendsto_arcCurve (p : Fin (4 * k)) (u : Circle) {q : W.carrier} (hq : f q = low) :
    ¬Tendsto (fun t => Θ t (h.arcCurve F p u : W.carrier)) atBot (𝓝 q) :=
  F.not_tendsto_column (h.coreLoop_notMem p u) ⟨F.middle_pos, le_rfl⟩ hq

end IsLanded

namespace IsMiddleSurface

variable [IsEmpty N.carrier] [ChartedSpace ℂ (middleLevel W f c)]
  [RiemannSurface (middleLevel W f c)] {E : OpenPartialHomeomorph (middleLevel W f c) ℂ}
  (S : IsMiddleSurface W f v δ c Θ ψ E)

include S

omit [IsEmpty N.carrier] [RiemannSurface (middleLevel W f c)] in
/-- A map into the surface is smooth when it is smooth into the manifold. -/
theorem contMDiffAt_lift {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
    [ChartedSpace HX X] {g : X → middleLevel W f c} {x : X}
    (hg : ContMDiffAt IX (𝓡∂ 3) ∞ (fun x => (g x : W.carrier)) x) :
    ContMDiffAt IX 𝓘(ℝ, ℂ) ∞ g x := by
  have hc : ContinuousAt g x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2 hg.continuousAt
  obtain ⟨ρ, hρ, he⟩ := S.coordinate (g x)
  refine contMDiffAt_iff_target.2 ⟨hc, (hρ.comp x hg).congr_of_eventuallyEq ?_⟩
  filter_upwards [hc.eventually he] with y hy
  simp only [comp_apply, extChartAt, modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe,
    id]
  exact hy.symm

omit [IsEmpty N.carrier] [RiemannSurface (middleLevel W f c)] in
/-- Circles of the manifold on the middle level are circles of the surface. -/
theorem exists_lift_circle [T2Space (middleLevel W f c)] [IsManifold 𝓘(ℝ, ℂ) ∞ (middleLevel W f c)]
    {b : Circle → W.carrier} (hb : ContMDiff (𝓡 1) (𝓡∂ 3) ∞ b) (hi : Injective b)
    (hd : ∀ s, Injective (mfderiv (𝓡 1) (𝓡∂ 3) b s)) (hL : ∀ s, b s ∈ middleLevel W f c) :
    ∃ a : Circle → middleLevel W f c, (∀ s, (a s : W.carrier) = b s) ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a := by
  refine ⟨fun s => ⟨b s, hL s⟩, fun _ => rfl,
    (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨fun s => S.contMDiffAt_lift (hb s), fun s t e => hi (congrArg Subtype.val e), fun s => ?_⟩⟩
  have h1 := hd s
  rw [show b = Subtype.val ∘ fun s => (⟨b s, hL s⟩ : middleLevel W f c) from rfl,
    mfderiv_comp s (S.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((S.contMDiffAt_lift (g := fun s => (⟨b s, hL s⟩ : middleLevel W f c)) (hb s)).mdifferentiableAt
        (by simp))] at h1
  rw [ContinuousLinearMap.coe_comp] at h1
  exact h1.of_comp

variable (F : IsMiddleFlow W f v δ low high top c v' Θ) (h : IsLanded W f v δ low high c Θ ψ)

include F h

omit [RiemannSurface (middleLevel W f c)] in
/-- **The arcs are smooth.** -/
theorem contMDiff_arcCurve (p : Fin (4 * k)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (h.arcCurve F p) := fun u => by
  refine S.contMDiffAt_lift ?_
  set q : M.carrier → W.carrier := fun x => column W f δ c Θ c x
  have hq : ∀ x, x ∉ columnFeet W f δ low Θ → ContMDiffAt (𝓡 2) (𝓡∂ 3) ∞ q x := fun x hx =>
    (F.contMDiffAt_column (a := (c, x)) (F.middle_mem_domain hx ⟨F.middle_pos.le, le_rfl⟩)
      F.middle_pos).comp x (f := fun x => ((c, x) : ℝ × M.carrier))
        (contMDiffAt_const.prodMk contMDiffAt_id)
  by_cases hu : u = 1
  · subst hu
    have h0 : Z.coreFlat p 1 = 0 := by
      simp [PointedMatchedCircle.coreFlat, expNegInvGlue.zero]
    have hre : -1 < ((1 : Circle) : ℂ).re := by simp
    have hd : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) (Z.coreFlat p 1) :=
      (h.disc _ (by rw [h0, norm_zero]; norm_num)).contMDiffAt
    have hfeet : ψ (Z.planePoint (Z.coreFlat p 1)) ∉ columnFeet W f δ low Θ :=
      h.disc_notMem _ (by rw [h0, norm_zero]; norm_num)
    refine ((hq _ hfeet).comp (1 : Circle) (f := fun u => ψ (Z.planePoint (Z.coreFlat p u)))
      (hd.comp (1 : Circle) (Z.contMDiffAt_coreFlat p hre))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const
      (Complex.continuous_re.comp continuous_subtype_val)).mem_nhds hre] with u hu
    simp only [IsLanded.arcCurve, comp_apply, q, Z.coreLoop_eq_coreFlat p hu]
  · have hT : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ PointedMatchedCircle.coreTime u := by
      have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      have hg : ContDiffAt ℝ ∞ (fun w : ℂ => w.im / (1 - w.re)) (u : ℂ) :=
        Complex.imCLM.contDiff.contDiffAt.div
          (contDiffAt_const.sub Complex.reCLM.contDiff.contDiffAt) (by
            show (1 : ℝ) - (u : ℂ).re ≠ 0
            linarith [PointedMatchedCircle.re_lt_one hu])
      exact hg.contMDiffAt.comp u (contMDiff_coe_sphere u)
    have hfeet : ψ (Z.sideMap p (PointedMatchedCircle.coreTime u)) ∉ columnFeet W f δ low Θ := by
      have h1 := h.coreLoop_notMem p u
      rwa [PointedMatchedCircle.coreLoop, if_neg hu] at h1
    refine ((hq _ hfeet).comp u
      (f := fun u => ψ (Z.sideMap p (PointedMatchedCircle.coreTime u)))
      ((h.regular_sideLine p _).1.comp u hT)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hu] with x hx
    simp only [IsLanded.arcCurve, comp_apply, q, PointedMatchedCircle.coreLoop,
      if_neg (show x ≠ 1 from hx)]

omit [RiemannSurface (middleLevel W f c)] in
/-- **Off the centre the arcs are regular.** -/
theorem velocity_arcCurve_ne_zero (p : Fin (4 * k)) {u : Circle} (hu : u ≠ 1) :
    HeegaardFloer.velocity (h.arcCurve F p) u ≠ 0 := by
  obtain ⟨d, hd, hT⟩ := PointedMatchedCircle.hasDerivAt_coreTime hu
  have hda := FloerAnalysis.MOV.mdifferentiableAt_angle (S.contMDiff_arcCurve F h p) u 0
  rw [FloerAnalysis.MOV.velocity_eq_mfderiv hda]
  intro h0
  -- the composite into the manifold
  set τ : ℝ → ℝ := fun θ => PointedMatchedCircle.coreTime (u * Circle.exp θ)
  set g : ℝ → M.carrier := fun t => ψ (Z.sideMap p t)
  set P : ℝ × M.carrier → W.carrier := fun b => column W f δ c Θ b.1 b.2
  have hfeet : g (τ 0) ∉ columnFeet W f δ low Θ := by
    have h1 := h.coreLoop_notMem p u
    rwa [PointedMatchedCircle.coreLoop, if_neg hu,
      show PointedMatchedCircle.coreTime u = τ 0 by simp [τ]] at h1
  have hdom := F.middle_mem_domain hfeet (a := c) ⟨F.middle_pos.le, le_rfl⟩
  obtain ⟨hgs, hg0⟩ := h.regular_sideLine p (τ 0)
  have hgτ := (hgs.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
    hT.hasFDerivAt.hasMFDerivAt
  have hPd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) P (c, g (τ 0)) :=
    (F.contMDiffAt_column hdom F.middle_pos).mdifferentiableAt (by simp)
  have hall := hPd.hasMFDerivAt.comp (0 : ℝ) ((hasMFDerivAt_const c (0 : ℝ)).prodMk hgτ)
  have he : (fun θ => ((h.arcCurve F p (u * Circle.exp θ) : middleLevel W f c) : W.carrier))
      =ᶠ[𝓝 0] P ∘ fun θ => (c, (g ∘ τ) θ) := by
    have hev : ∀ᶠ θ : ℝ in 𝓝 0, u * Circle.exp θ ≠ 1 := by
      refine ((continuous_const.mul Circle.exp.continuous).tendsto 0).eventually
        (isOpen_compl_singleton.mem_nhds ?_)
      simpa using hu
    filter_upwards [hev] with θ hθ
    simp only [IsLanded.arcCurve, comp_apply, P, g, τ, PointedMatchedCircle.coreLoop, if_neg hθ]
  have hzero : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun θ => ((h.arcCurve F p (u * Circle.exp θ) : middleLevel W f c) : W.carrier)) 0 (1 : ℝ) =
        0 := by
    rw [show (fun θ => ((h.arcCurve F p (u * Circle.exp θ) : middleLevel W f c) : W.carrier)) =
        Subtype.val ∘ fun θ => h.arcCurve F p (u * Circle.exp θ) from rfl,
      mfderiv_comp (0 : ℝ) (S.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hda]
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (Subtype.val : middleLevel W f c → W.carrier) _)
      h0).trans (map_zero _)
  rw [he.mfderiv_eq, hall.mfderiv] at hzero
  have h2 := congrArg Prod.snd ((F.bijective_mfderiv_column hdom F.middle_pos).1
    (hzero.trans (map_zero _).symm))
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) g (τ 0)
    (ContinuousLinearMap.toSpanSingleton ℝ d (1 : ℝ)) = 0 at h2
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, show d = d • (1 : ℝ) by simp] at h2
  exact (smul_eq_zero.1 (((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) g (τ 0)).map_smul d (1 : ℝ)).symm.trans h2)).elim
    hd.ne hg0

omit [RiemannSurface (middleLevel W f c)] in
/-- At the parameter one the arcs are at the centre. -/
theorem arcCurve_one (p : Fin (4 * k)) : h.arcCurve F p 1 = E.symm 0 := by
  refine Subtype.ext ?_
  rw [S.eq_levelDisc 0 (mem_ball_self one_pos), smul_zero]
  simp [IsLanded.arcCurve, PointedMatchedCircle.coreLoop, levelDisc, landedPoint]

omit [RiemannSurface (middleLevel W f c)] in
/-- The arcs of different pairs meet only at the centre. -/
theorem range_arcCurve_inter {p p' : Fin (4 * k)} (hp : Z.matching p ≠ Z.matching p') :
    range (h.arcCurve F p) ∩ range (h.arcCurve F p') = {E.symm 0} := by
  refine Subset.antisymm ?_ fun x hx => ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · rintro _ ⟨⟨u, rfl⟩, u', hu'⟩
    by_cases h1 : u = 1
    · exact h1 ▸ S.arcCurve_one F h p
    by_cases h1' : u' = 1
    · rw [mem_singleton_iff, ← hu', h1', S.arcCurve_one F h p']
    have h2 := F.injOn_column
      (F.middle_mem_domain (h.coreLoop_notMem p u) ⟨F.middle_pos.le, le_rfl⟩)
      (F.middle_mem_domain (h.coreLoop_notMem p' u') ⟨F.middle_pos.le, le_rfl⟩)
      (congrArg Subtype.val hu'.symm :)
    exact absurd (Z.matching_eq_of_coreLoop_eq h1 h1' (ψ.injective (congrArg Prod.snd h2))) hp
  · rw [S.arcCurve_one F h p, hx]
  · rw [S.arcCurve_one F h p', hx]

omit [RiemannSurface (middleLevel W f c)] in
/-- **In the chart at the centre an arc is the two rays of its pair.** -/
theorem symm_mem_range_arcCurve_iff (p : Fin (4 * k)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    E.symm z ∈ range (h.arcCurve F p) ↔ z = 0 ∨ ∃ q, Z.matching q = Z.matching p ∧
      z = (‖z‖ : ℂ) *
        Complex.exp (((-PointedMatchedCircle.midAngle q : ℝ) : ℂ) * Complex.I) := by
  set K : ℝ := 11 / 16 * (31 / 32)
  have hK : 0 < K := by norm_num [K]
  have hK1 : K < 1 := by norm_num [K]
  have hK34 : K ≤ 3 / 4 := by norm_num [K]
  have hz1 := mem_ball_zero_iff.1 hz
  set w : ℂ := conj ((11 / 16 : ℝ) • (31 / 32 : ℝ) • z)
  have hwz : w = (K : ℂ) * conj z := by
    simp only [w, K, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hw : ‖w‖ = K * ‖z‖ := by
    rw [hwz, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hK.le]
  have hwdef : w = conj ((11 / 16 : ℝ) • (31 / 32 : ℝ) • z) := rfl
  clear_value K w
  have hw1 : ‖w‖ < 1 := by rw [hw]; nlinarith [norm_nonneg z]
  have hwfeet : ψ (Z.planePoint w) ∉ columnFeet W f δ low Θ :=
    h.disc_notMem w (by rw [hw]; nlinarith [norm_nonneg z, hK34])
  have hsymm : (E.symm z : W.carrier) = column W f δ c Θ c (ψ (Z.planePoint w)) := by
    rw [S.eq_levelDisc z hz, hwdef]
    rfl
  have hiff : E.symm z ∈ range (h.arcCurve F p) ↔ Z.planePoint w ∈ range (Z.coreLoop p) := by
    constructor
    · rintro ⟨u, hu⟩
      have h1 := F.injOn_column
        (F.middle_mem_domain (h.coreLoop_notMem p u) ⟨F.middle_pos.le, le_rfl⟩)
        (F.middle_mem_domain hwfeet ⟨F.middle_pos.le, le_rfl⟩)
        ((congrArg Subtype.val hu).trans hsymm)
      exact ⟨u, ψ.injective (congrArg Prod.snd h1)⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, Subtype.ext (by rw [hsymm, ← hu]; rfl)⟩
  have hconj : ∀ θ : ℝ, conj (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((θ : ℂ) * Complex.I) := fun θ => by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  rw [hiff, Z.mem_range_coreLoop]
  constructor
  · rintro (h0 | ⟨q, r, hq, hr, hwq⟩)
    · left
      have := Z.eq_of_planePoint_eq hw1 (by simp) h0
      simpa [hwz, hK.ne'] using this
    · refine .inr ⟨q, hq, ?_⟩
      have he := Z.eq_of_planePoint_eq hw1 (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.1.le]
        exact hr.2) hwq
      have hn : K * ‖z‖ = r := by
        rw [← hw, he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg hr.1.le]
      rw [hwz, ← hn, Complex.ofReal_mul, mul_assoc,
        mul_right_inj' (Complex.ofReal_ne_zero.2 hK.ne'), ← hconj] at he
      have := congrArg (starRingEnd ℂ) he
      rwa [map_mul, Complex.conj_conj, Complex.conj_conj, Complex.conj_ofReal] at this
  · rintro (rfl | ⟨q, hq, hzq⟩)
    · exact .inl (by simp [hwz])
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact .inl (by simp [hwz])
      refine .inr ⟨q, K * ‖z‖, hq, ⟨mul_pos hK (norm_pos_iff.2 hz0), hw ▸ hw1.le⟩, ?_⟩
      conv_lhs => rw [hwz, hzq, map_mul, Complex.conj_ofReal, hconj]
      rw [Complex.ofReal_mul, mul_assoc]

omit [RiemannSurface (middleLevel W f c)] in
/-- On the source of the chart nothing comes from a saddle below. -/
theorem not_tendsto_of_mem_source {z : middleLevel W f c} (hz : z ∈ E.source) {q : W.carrier}
    (hq : f q = low) : ¬Tendsto (fun t => Θ t (z : W.carrier)) atBot (𝓝 q) := by
  obtain ⟨u, hu, he⟩ := S.mem_source_iff.1 hz
  rw [← he]
  refine F.not_tendsto_column (x := ψ (Z.planePoint (conj ((11 / 16 : ℝ) • u))))
    (h.disc_notMem _ ?_) ⟨F.middle_pos, le_rfl⟩ hq
  rw [Complex.norm_conj, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [mem_ball_zero_iff.1 hu]

omit [RiemannSurface (middleLevel W f c)] [IsEmpty N.carrier] F in
/-- On the source of the chart nothing runs into a saddle above. -/
theorem not_tendsto_high_of_mem_source {z : middleLevel W f c} (hz : z ∈ E.source)
    {q : W.carrier} (hc : Canon.IsCriticalPoint (𝓡∂ 3) f q) (hq : f q = high) :
    ¬Tendsto (fun t => Θ t (z : W.carrier)) atTop (𝓝 q) := by
  obtain ⟨u, hu, he⟩ := S.mem_source_iff.1 hz
  rw [← he]
  refine h.disc_high (conj ((11 / 16 : ℝ) • u)) ?_ q hc hq
  rw [Complex.norm_conj, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [mem_ball_zero_iff.1 hu]

omit [RiemannSurface (middleLevel W f c)] in
/-- **What the circles from below and the arcs leave is connected.** -/
theorem isConnected_compl_lower {ι : Type*} {A : ι → Circle → middleLevel W f c}
    (hA : ∀ z, z ∈ (⋃ i, range (A i)) ↔ ∃ q, Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = low ∧
      Tendsto (fun t => Θ t (z : W.carrier)) atBot (𝓝 q)) :
    IsConnected ({E.symm 0} ∪ (⋃ i, range (A i)) ∪ ⋃ p, range (h.arcCurve F p))ᶜ := by
  set G : Set Z.Surface := (Z.radii 0 ∪ ψ ⁻¹' columnFeet W f δ low Θ)ᶜ
  have hfin : (ψ ⁻¹' columnFeet W f δ low Θ).Finite :=
    F.finite_columnFeet.preimage ψ.injective.injOn
  have hG : IsPreconnected G := Z.isPreconnected_compl_radii_union ⟨le_rfl, one_pos⟩ hfin
  have hne : G.Nonempty := by
    have hbad : ((fun r : ℝ => ψ (Z.planePoint r)) ⁻¹' columnFeet W f δ low Θ ∩
        Ioo (0 : ℝ) (1 / 2)).Finite :=
      Set.Finite.of_finite_image (f := fun r : ℝ => ψ (Z.planePoint r))
        (F.finite_columnFeet.subset (image_subset_iff.2 inter_subset_left))
        fun a ha b hb e => Complex.ofReal_inj.1 (Z.eq_of_planePoint_eq
          (by rw [Complex.norm_of_nonneg ha.2.1.le]; linarith [ha.2.2])
          (by rw [Complex.norm_of_nonneg hb.2.1.le]; linarith [hb.2.2]) (ψ.injective e))
    obtain ⟨r, hr, hrb⟩ := ((Ioo_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).sdiff hbad).nonempty
    refine ⟨Z.planePoint r, fun hG => ?_⟩
    rcases hG with hG | hG
    · rcases Z.mem_radii_zero_iff.1 hG with h0 | ⟨p, hp⟩
      · exact hr.1.ne' (Complex.ofReal_eq_zero.1 (Z.eq_of_planePoint_eq
          (by rw [Complex.norm_of_nonneg hr.1.le]; linarith [hr.2]) (by simp) h0))
      rcases (Z.mem_range_coreLoop p _).1 hp with h0 | ⟨q, s, -, hs, he⟩
      · exact hr.1.ne' (Complex.ofReal_eq_zero.1 (Z.eq_of_planePoint_eq
          (by rw [Complex.norm_of_nonneg hr.1.le]; linarith [hr.2]) (by simp) h0))
      have h1 := Z.eq_of_planePoint_eq (z' := (s : ℂ) *
          Complex.exp ((PointedMatchedCircle.midAngle q : ℂ) * Complex.I))
        (by rw [Complex.norm_of_nonneg hr.1.le]; linarith [hr.2]) (by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hs.1.le]
          exact hs.2) he
      have hm := PointedMatchedCircle.midAngle_mem q
      rw [← Circle.coe_exp] at h1
      have hs' : r = s := by
        simpa [abs_of_pos hr.1, abs_of_pos hs.1, Circle.norm_coe]
          using congrArg norm h1
      rw [hs'] at h1
      have h2 : Circle.exp (PointedMatchedCircle.midAngle q) = Circle.exp 0 := by
        rw [Circle.exp_zero]
        refine Circle.ext ?_
        have := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.1.ne')
          ((mul_one (s : ℂ)).trans h1)
        simpa using this.symm
      obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 h2
      rw [zero_add] at hm'
      rw [hm', mem_Ioo] at hm
      have h3 : 0 < m := by exact_mod_cast pos_of_mul_pos_left hm.1 Real.two_pi_pos.le
      have h4 : m < 1 := by exact_mod_cast (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hm.2
      omega
    · exact hrb ⟨hG, hr⟩
  set U := ({E.symm 0} ∪ (⋃ i, range (A i)) ∪ ⋃ p, range (h.arcCurve F p))ᶜ
  have hval : Subtype.val '' U = (fun x => column W f δ c Θ c (ψ x)) '' G := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [U, mem_compl_iff, mem_union, not_or] at hz
      obtain ⟨x, hx, hxz⟩ := F.exists_column_eq z.2.2 fun q' hc hq hlim =>
        hz.1.2 ((hA z).2 ⟨q', hc, hq, hlim⟩)
      refine ⟨ψ.symm x, ?_, by rw [← hxz]; simp⟩
      simp only [G, mem_compl_iff, mem_union, mem_preimage, ψ.apply_symm_apply, not_or]
      refine ⟨fun hrad => ?_, hx⟩
      rcases Z.mem_radii_zero_iff.1 hrad with h0 | ⟨p, u, hu⟩
      · refine hz.1.1 (mem_singleton_iff.2 (Subtype.ext ?_))
        rw [← hxz, S.eq_levelDisc 0 (mem_ball_self one_pos), smul_zero]
        simp [levelDisc, landedPoint, ← h0]
      · exact hz.2 (mem_iUnion.2 ⟨p, u, Subtype.ext (by simp [IsLanded.arcCurve, hu, hxz])⟩)
    · rintro ⟨x, hx, rfl⟩
      simp only [G, mem_compl_iff, mem_union, mem_preimage, not_or] at hx
      refine ⟨⟨_, F.middle_mem_interior (F.f_column_middle hx.2), F.f_column_middle hx.2⟩, ?_,
        rfl⟩
      have hinj : ∀ {y}, ψ y ∉ columnFeet W f δ low Θ →
          column W f δ c Θ c (ψ x) = column W f δ c Θ c (ψ y) → x = y := fun hy e =>
        ψ.injective (congrArg Prod.snd (F.injOn_column
          (F.middle_mem_domain hx.2 ⟨F.middle_pos.le, le_rfl⟩)
          (F.middle_mem_domain hy ⟨F.middle_pos.le, le_rfl⟩) e))
      simp only [U, mem_compl_iff, mem_union, not_or, mem_singleton_iff]
      refine ⟨⟨fun h0 => hx.1 (Z.mem_radii_zero_iff.2 (.inl ?_)), fun hmem => ?_⟩, fun hmem => ?_⟩
      · refine hinj (h.disc_notMem 0 (by norm_num)) ?_
        have h1 := congrArg Subtype.val h0
        rw [S.eq_levelDisc 0 (mem_ball_self one_pos), smul_zero] at h1
        simpa [levelDisc, landedPoint] using h1
      · obtain ⟨q', -, hq', hlim⟩ := (hA _).1 hmem
        exact F.not_tendsto_column hx.2 ⟨F.middle_pos, le_rfl⟩ hq' hlim
      · obtain ⟨p, u, hu⟩ := mem_iUnion.1 hmem
        exact hx.1 (Z.mem_radii_zero_iff.2
          (.inr ⟨p, u, (hinj (h.coreLoop_notMem p u) (congrArg Subtype.val hu).symm).symm⟩))
  have hcont : ContinuousOn (fun x => column W f δ c Θ c (ψ x)) G :=
    F.continuousOn_column.comp
      (g := fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) (f := fun x => ((c : ℝ), ψ x))
      (continuous_const.prodMk ψ.continuous).continuousOn fun x hx =>
        F.middle_mem_domain (fun hf => hx (.inr hf)) ⟨F.middle_pos.le, le_rfl⟩
  refine ⟨(image_nonempty (f := Subtype.val)).1 (hval ▸ hne.image _),
    Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_⟩
  rw [hval]
  exact hG.image _ hcont

end IsMiddleSurface

end BorderedFloer
