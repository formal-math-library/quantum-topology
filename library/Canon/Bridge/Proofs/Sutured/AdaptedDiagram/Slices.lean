/-
Product neighbourhoods with vertical slices in the collars.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.BoundarySlices
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.VerticalArcs
import Canon.Lemmas.Manifold.BoundaryExtension
import Canon.Lemmas.Sutured.Decomposition.FibreGerm

/-!
# Vertical slices

Let the arcs of a decomposing surface in the collars be vertical.  Up to height two in a collar
the fibre coordinate can be replaced, near the surface, by its value on the suture below the point:
both vanish to first order on the same vertical segments, with derivatives of one sign.  The
change is an increasing change of coordinate along the fibres, so it does not move the surface.

## Main results

* `Sutured.DecomposingSurface.exists_hasVerticalSlices`: the new product neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- Over the edge of the surface a fibre starts along a direction of the plane over a collar. -/
private theorem exists_fibreDirection {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface)
    {i : Fin γ.numAnnuli} {w : ℂ} (hw : γ.collarCover i w = S.tube (x, 0)) :
    ∃ v : ℂ, ∀ h : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h →
      deriv (fun s => h (S.tube (x, s))) 0 = fderiv ℝ (fun z => h (γ.collarCover i z)) w v := by
  obtain ⟨hts, -, -, htb, -, -, -⟩ := S.isDecomposingTube
  have hq : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (γ.collarCover i) w :=
    (γ.contMDiff_collarCover i w).mdifferentiableAt (by simp)
  have hcs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => S.tube (x, s)) 0 :=
    ((hts.comp (contMDiff_const.prodMk contMDiff_id)) 0).mdifferentiableAt (by simp)
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (γ.collarCover i) w
  let C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => S.tube (x, s)) 0
  have hA0 : ∀ v, A v 0 = 0 := fun v => Manifold.mfderiv_apply_zero_eq_zero hq
    BoundarylessManifold.isInteriorPoint (γ.collarCover_mem_boundary i w) v
  have hC0 : C 1 0 = 0 := Manifold.mfderiv_apply_zero_eq_zero hcs
    BoundarylessManifold.isInteriorPoint ((htb (x, 0)).2 hx) (1 : ℝ)
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2)
  have hP : ∀ a b : EuclideanSpace ℝ (Fin 3), a 0 = 0 → b 0 = 0 → P a = P b → a = b := by
    intro a b ha hb h
    have h1 : a 1 = b 1 ∧ a 2 = b 2 := by simpa [P] using h
    refine PiLp.ext fun k => ?_
    fin_cases k
    exacts [ha.trans hb.symm, h1.1, h1.2]
  have hinj : Injective (P.comp A).toLinearMap := fun a b h =>
    (γ.injective_mfderiv_collarCover i w).1 (hP _ _ (hA0 a) (hA0 b) h)
  obtain ⟨v, hv⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex])).1 hinj) (P (C 1))
  have hAv : A v = C 1 := hP _ _ (hA0 v) hC0 hv
  refine ⟨v, fun h hh => ?_⟩
  have h1 := mfderiv_comp_apply (g := h) w ((hh _).mdifferentiableAt (by simp)) hq v
  have h2 := mfderiv_comp_apply (g := h) (0 : ℝ) ((hh _).mdifferentiableAt (by simp)) hcs (1 : ℝ)
  have h1' : fderiv ℝ (fun z => h (γ.collarCover i z)) w v =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h (γ.collarCover i w) (A v) := by
    rw [← mfderiv_eq_fderiv]
    exact h1
  have h2' : deriv (fun s => h (S.tube (x, s))) 0 =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h (S.tube (x, 0)) (C 1) := by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact h2
  refine h2'.trans (Eq.trans ?_ h1'.symm)
  show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h (S.tube (x, 0)) (C 1) =
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h (γ.collarCover i w) (A v)
  rw [hw, hAv]

variable {S}

/-- Let `f` be a fibre coordinate of a surface with vertical arcs.  At a point of an arc below
height three the direction of the fibre gives `f` the derivative one, and this derivative is the
derivative across the arc times the component of the direction across it. -/
private theorem HasVerticalArcs.fderiv_cross (hv : S.HasVerticalArcs) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hfT : ∀ p : S.Surface × ℝ, |p.2| ≤ 1 / 2 →
      f (S.tube p) = p.2) {x : S.Surface}
    {i : Fin γ.numAnnuli} {w : ℂ} (hw : γ.collarCover i w = S.tube (x, 0)) (hwb : |w.im| < 3)
    {v : ℂ} (hdir : ∀ h : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h →
      deriv (fun s => h (S.tube (x, s))) 0 = fderiv ℝ (fun z => h (γ.collarCover i z)) w v) :
    fderiv ℝ (fun z => f (γ.collarCover i z)) w v = 1 ∧
      v.re * fderiv ℝ (fun z => f (γ.collarCover i z)) w 1 = 1 := by
  set F := fun z => f (γ.collarCover i z)
  have hF : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.1 (hf.comp (γ.contMDiff_collarCover i))
  have hFd := (hF.differentiable (by simp) w).hasFDerivAt
  have hI : fderiv ℝ F w Complex.I = 0 := by
    have hline : HasDerivAt (fun s : ℝ => (w.re : ℂ) + s * Complex.I) Complex.I w.im := by
      simpa using ((hasDerivAt_id w.im).ofReal_comp.mul_const Complex.I).const_add (w.re : ℂ)
    have h1 := hFd.comp_hasDerivAt_of_eq w.im hline (Complex.re_add_im w).symm
    refine h1.unique ((hasDerivAt_const w.im (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hwb] with s hs
    obtain ⟨⟨y, r⟩, hr, hy⟩ := hv i (Circle.exp w.re) w.im (abs_le.1 hwb.le)
      ⟨(x, 0), rfl, hw.symm⟩ s (abs_le.1 (le_of_lt (show |s| < 3 from hs)))
    have : F ((w.re : ℂ) + s * Complex.I) = f (S.tube (y, r)) := by
      rw [hy]
      simp [F, SuturedManifold.collarCover]
    simp only [comp_apply, this]
    rw [hfT _ (by simp [show r = 0 from hr])]
    exact hr
  have h2 : fderiv ℝ F w v = 1 := by
    rw [← hdir f hf]
    have he : (fun s => f (S.tube (x, s))) =ᶠ[𝓝 0] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |(0 : ℝ)| < 1 / 2 by norm_num)] with s hs
      exact hfT (x, s) (le_of_lt hs)
    rw [he.deriv_eq, deriv_id]
  refine ⟨h2, ?_⟩
  rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp, map_add, map_smul, map_smul, hI,
    smul_zero, add_zero, smul_eq_mul] at h2
  exact h2

/-- For vertical arcs there is a function on the product neighbourhood that vanishes on the
surface, increases along the fibres there and, up to height two in the collars, depends only on
the position along the suture. -/
private theorem HasVerticalArcs.exists_sliceGerm (hv : S.HasVerticalArcs) :
    ∃ (η : S.Surface × ℝ → ℝ) (F : Fin γ.numAnnuli → Circle → ℝ) (ε : ℝ),
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ η ∧ (∀ x, η (x, 0) = 0) ∧
      (∀ x, 0 < deriv (fun s => η (x, s)) 0) ∧ 0 < ε ∧
      ∀ i z, ∀ t ∈ Icc (-2 : ℝ) 2, ∀ p, |p.2| < ε → S.tube p = γ.collar i (z, t) →
        η p = F i z := by
  obtain ⟨hts, hte, -, htb, -, -, -⟩ := S.isDecomposingTube
  have : T2Space S.Surface :=
    T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
      (fun a b e => congrArg Prod.fst (hte.injective e))
      (hts.continuous.comp (continuous_id.prodMk continuous_const))
  -- the fibre coordinate, cut off
  let χb : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : M → ℝ := extend S.tube (fun p => χb p.2 * p.2) 0
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f :=
    Manifold.contMDiff_extend_zero S.isLocalDiffeomorph_tube hte.injective
      ((χb.contDiff.contMDiff.comp contMDiff_snd).mul contMDiff_snd)
      (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun p hp => by
        rw [χb.zero_of_le_dist (by
          simpa using le_of_lt (not_le.1 fun h => hp ⟨mem_univ _, abs_le.1 h⟩)), zero_mul]
  have hfT : ∀ p : S.Surface × ℝ, |p.2| ≤ 1 / 2 → f (S.tube p) = p.2 := fun p hp => by
    simp only [f, hte.injective.extend_apply]
    rw [χb.one_of_mem_closedBall (show p.2 ∈ Metric.closedBall (0 : ℝ) (1 / 2) by
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]), one_mul]
  have hfS : ∀ q ∈ S.carrier, f q = 0 := by
    rintro _ ⟨⟨x, r⟩, rfl, rfl⟩
    exact hfT (x, 0) (by norm_num)
  -- the difference of the value below and the value, cut off above height two
  let μb : ContDiffBump (0 : ℝ) := ⟨2, 5 / 2, by norm_num, by norm_num⟩
  let μ : ℝ → ℝ := μb
  have hμ : ContDiff ℝ ∞ μ := μb.contDiff
  have hμ0 : ∀ t, 5 / 2 ≤ |t| → μ t = 0 := fun t ht => μb.zero_of_le_dist (by simpa using ht)
  have hμ1 : ∀ t, |t| ≤ 2 → μ t = 1 := fun t ht =>
    μb.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using ht)
  let term : Fin γ.numAnnuli → Circle × ℝ → ℝ := fun i p =>
    μ p.2 * (f (γ.collar i (p.1, 0)) - f (γ.collar i p))
  have hterm : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (term i) := fun i =>
    (hμ.contMDiff.comp contMDiff_snd).mul
      ((hf.comp ((γ.collar i).contMDiff.comp (contMDiff_fst.prodMk contMDiff_const))).sub
        (hf.comp (γ.collar i).contMDiff))
  let g : (𝓡∂ 3).boundary M → ℝ := fun y => ∑ i, extend (γ.collarToBoundary i) (term i) 0 y
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g :=
    contMDiff_finsetSum fun i _ => Manifold.contMDiff_extend_zero
      (γ.isLocalDiffeomorph_collarToBoundary i) (γ.injective_collarToBoundary i) (hterm i)
      (isCompact_univ.prod (isCompact_Icc (a := -(5 / 2 : ℝ)) (b := 5 / 2))) fun p hp =>
        mul_eq_zero_of_left (hμ0 _ (le_of_lt (not_le.1 fun h => hp ⟨mem_univ _, abs_le.1 h⟩))) _
  have hgc : ∀ i p, g (γ.collarToBoundary i p) = term i p := fun i p => by
    refine (Finset.sum_eq_single (f := fun j => extend (γ.collarToBoundary j) (term j) 0
      (γ.collarToBoundary i p)) i (fun j _ hj => extend_apply' _ _ _ ?_)
      (fun h => absurd (Finset.mem_univ i) h)).trans
        ((γ.injective_collarToBoundary i).extend_apply _ _ _)
    rintro ⟨q, hq⟩
    exact hj (γ.eq_of_collarToBoundary_eq hq).1
  have hg0 : ∀ y ∉ γ.collarCore, g y = 0 := fun y hy => Finset.sum_eq_zero fun i _ => by
    by_cases h : y ∈ range (γ.collarToBoundary i)
    · obtain ⟨p, rfl⟩ := h
      rw [(γ.injective_collarToBoundary i).extend_apply]
      exact mul_eq_zero_of_left (hμ0 _ (le_of_lt (not_le.1 fun h =>
        hy (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩)))) _
    · exact extend_apply' _ _ _ h
  obtain ⟨G, hG, hGg⟩ := Manifold.exists_contMDiff_boundary_extension hg
  have hGc : ∀ i p, G (γ.collar i p) = term i p := fun i p =>
    (hGg (γ.collarToBoundary i p)).trans (hgc i p)
  have hGS : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, G (S.tube (x, 0)) = 0 := fun x hx => by
    let y : (𝓡∂ 3).boundary M := ⟨S.tube (x, 0), (htb (x, 0)).2 hx⟩
    refine (hGg y).trans ?_
    by_cases hy : y ∈ γ.collarCore
    · obtain ⟨i, p, ⟨-, hp⟩, hpy⟩ := mem_iUnion.1 hy
      have hmem : γ.collar i p ∈ S.carrier := ⟨(x, 0), rfl, (congrArg Subtype.val hpy).symm⟩
      have h0 := hv i p.1 p.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩ hmem 0 (by norm_num)
      rw [← hpy, hgc]
      show μ p.2 * _ = 0
      rw [hfS _ hmem, hfS _ h0, sub_zero, mul_zero]
    · exact hg0 y hy
  -- the change of speed along the fibres over the edge
  let D : S.Surface → ℝ := fun x => deriv (fun s => G (S.tube (x, s))) 0
  have hD : Continuous D :=
    (continuous_deriv_fibre (hG.comp hts)).comp (continuous_id.prodMk continuous_const)
  have hpos : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, 0 < 1 + D x := by
    intro x hx
    let y : ℝ → (𝓡∂ 3).boundary M := fun s => ⟨S.tube (x, s), (htb (x, s)).2 hx⟩
    by_cases hy : y 0 ∈ γ.collarCore
    swap
    · have he : (fun s => G (S.tube (x, s))) =ᶠ[𝓝 0] fun _ => 0 := by
        have hc : Continuous y :=
          (hts.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
        filter_upwards [hc.continuousAt.eventually (γ.isClosed_collarCore.isOpen_compl.mem_nhds hy)]
          with s hs
        exact (hGg (y s)).trans (hg0 _ hs)
      simp [D, he.deriv_eq]
    obtain ⟨i, p, ⟨-, hp⟩, hpy⟩ := mem_iUnion.1 hy
    obtain ⟨w, hwim, hwp⟩ := γ.exists_collarCover_eq i p
    have hw : γ.collarCover i w = S.tube (x, 0) := hwp.trans (congrArg Subtype.val hpy)
    have hwb : |w.im| ≤ 5 / 2 := hwim ▸ abs_le.2 hp
    have hwm : γ.collar i (Circle.exp w.re, w.im) ∈ S.carrier := ⟨(x, 0), rfl, hw.symm⟩
    set F := fun z => f (γ.collarCover i z)
    have hF : ContDiff ℝ ∞ F :=
      contMDiff_iff_contDiff.1 (hf.comp (γ.contMDiff_collarCover i))
    -- the sign of the derivative across the arc
    let L : ℝ → ℝ := fun b => fderiv ℝ F ⟨w.re, b⟩ 1
    have hLc : Continuous L :=
      ((hF.continuous_fderiv (by simp)).comp (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id))).clm_apply continuous_const
    have hL : ∀ b ∈ Icc (-(5 / 2) : ℝ) (5 / 2), ∃ a : ℝ, a * L b = 1 := by
      intro b hb
      obtain ⟨⟨x', r⟩, rfl, hx'⟩ := hv i _ w.im ⟨by linarith [(abs_le.1 hwb).1],
        by linarith [(abs_le.1 hwb).2]⟩ hwm b ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hx'b : x' ∈ (𝓡∂ 2).boundary S.Surface :=
        (htb (x', 0)).1 (hx' ▸ γ.collar_subset i (mem_range_self _))
      have hw' : γ.collarCover i ⟨w.re, b⟩ = S.tube (x', 0) := hx'.symm
      obtain ⟨v, hdir⟩ := S.exists_fibreDirection hx'b hw'
      exact ⟨v.re, (hv.fderiv_cross hf hfT hw'
        (lt_of_le_of_lt (abs_le.2 hb) (by norm_num)) hdir).2⟩
    obtain ⟨v, hdir⟩ := S.exists_fibreDirection hx hw
    obtain ⟨h2, hvL⟩ : fderiv ℝ F w v = 1 ∧ v.re * L w.im = 1 :=
      hv.fderiv_cross hf hfT hw (lt_of_le_of_lt hwb (by norm_num)) hdir
    have hsign : 0 < v.re * L 0 := by
      by_contra hn
      obtain ⟨b, hb, hb0⟩ := isPreconnected_Icc.intermediate_value₂
        (show (0 : ℝ) ∈ Icc (-(5 / 2) : ℝ) (5 / 2) by norm_num) (abs_le.1 hwb)
        (continuous_const.mul hLc).continuousOn continuousOn_const (not_lt.1 hn)
        (show (0 : ℝ) ≤ v.re * L w.im by rw [hvL]; exact zero_le_one)
      obtain ⟨a, ha⟩ := hL b hb
      rcases mul_eq_zero.1 (show v.re * L b = 0 from hb0) with h | h
      · rw [h, zero_mul] at hvL
        exact zero_ne_one hvL
      · rw [h, mul_zero] at ha
        exact zero_ne_one ha
    -- the derivative of the difference
    have hDv : D x = μ w.im * (v.re * L 0 - 1) := by
      show deriv _ 0 = _
      rw [hdir G hG, show (fun z => G (γ.collarCover i z)) =
        fun z : ℂ => μ z.im * (F (z.re : ℂ) - F z) from funext fun z =>
          (hGc i _).trans (by simp [term, F, SuturedManifold.collarCover])]
      have hμd : HasFDerivAt (fun z : ℂ => μ z.im) _ w :=
        (hμ.differentiable (by simp) _).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt
      have hre : HasFDerivAt (fun z : ℂ => F (z.re : ℂ)) _ w :=
        (hF.differentiable (by simp) _).hasFDerivAt.comp w
          (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt
      have h : HasFDerivAt (fun z : ℂ => μ z.im * (F (z.re : ℂ) - F z)) _ w :=
        hμd.mul (hre.sub (hF.differentiable (by simp) w).hasFDerivAt)
      rw [h.fderiv]
      have h0 : F (w.re : ℂ) = 0 := hfS _ (by
        rw [show γ.collarCover i (w.re : ℂ) = γ.collar i (Circle.exp w.re, 0) by
          simp [SuturedManifold.collarCover]]
        exact hv i _ w.im ⟨by linarith [(abs_le.1 hwb).1], by linarith [(abs_le.1 hwb).2]⟩ hwm
          0 (by norm_num))
      have h1 : F w = 0 := hfS _ hwm
      have h3 : fderiv ℝ F (w.re : ℂ) ((v.re : ℂ)) = v.re * L 0 := by
        rw [show ((v.re : ℂ)) = v.re • (1 : ℂ) by simp, map_smul, smul_eq_mul]
        rfl
      simp [h0, h1, h2, h3]
    have hb : 0 ≤ μ w.im ∧ μ w.im ≤ 1 := ⟨μb.nonneg, μb.le_one⟩
    rw [hDv]
    rcases eq_or_lt_of_le hb.1 with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h hsign, hb.2]
  -- the germ
  obtain ⟨κ, hκ0, hκ1, hκm⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2) (n := ⊤)
    (isClosed_le (continuous_const.add hD) continuous_const : IsClosed {x | 1 + D x ≤ 0})
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S.Surface) (n := ∞) (by simp))
    (disjoint_right.2 fun x hx h => not_lt.2 h (hpos x hx))
  let η : S.Surface × ℝ → ℝ := fun p => p.2 + κ p.1 * (G (S.tube p) - G (S.tube (p.1, 0)))
  have hη : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ η :=
    contMDiff_snd.add ((κ.contMDiff.comp contMDiff_fst).mul
      ((hG.comp hts).sub (hG.comp (hts.comp (contMDiff_fst.prodMk contMDiff_const)))))
  refine ⟨η, fun i z => f (γ.collar i (z, 0)), 1 / 2, hη, fun x => by simp [η], fun x => ?_,
    by norm_num, fun i z t ht p hp hpe => ?_⟩
  · have hG1 : HasDerivAt (fun s => G (S.tube (x, s))) (D x) 0 :=
      ((((hG.comp hts).comp (contMDiff_const.prodMk contMDiff_id)).contDiff).differentiable
        (by simp) 0).hasDerivAt
    have hd : HasDerivAt (fun s => η (x, s)) (1 + κ x * D x) 0 :=
      (hasDerivAt_id (0 : ℝ)).add ((hG1.sub_const (G (S.tube (x, 0)))).const_mul (κ x))
    rw [hd.deriv]
    by_cases hA : 1 + D x ≤ 0
    · rw [show κ x = 0 from hκ0 hA]
      simp
    · obtain ⟨h0, h1⟩ := hκm x
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]
        simp
      · nlinarith [mul_pos h (not_le.1 hA)]
  · obtain ⟨x, s⟩ := p
    have hx : x ∈ (𝓡∂ 2).boundary S.Surface :=
      (htb (x, s)).1 (hpe ▸ γ.collar_subset i (mem_range_self _))
    show s + κ x * (G (S.tube (x, s)) - G (S.tube (x, 0))) = _
    rw [show κ x = 1 from hκ1 hx, hGS x hx, hpe, hGc, sub_zero, one_mul]
    show s + μ t * (f (γ.collar i (z, 0)) - f (γ.collar i (z, t))) = _
    rw [hμ1 t (abs_le.2 ht), ← hpe, hfT (x, s) (le_of_lt hp)]
    ring

/-- Without tori, the product neighbourhood of a good surface with vertical arcs can be changed
along its fibres to one with vertical slices up to height two, without changing the surface, its
decompositions and its outer `Spin^c` structures. -/
theorem exists_hasVerticalSlices (hT : γ.tori = ∅) {S : DecomposingSurface γ} (hS : S.IsGood)
    (hv : S.HasVerticalArcs) (h : S.IsDecomposition γ') :
    ∃ (S' : DecomposingSurface γ) (c₀ : ℝ), 0 < c₀ ∧ S'.HasVerticalSlices c₀ ∧ S'.IsGood ∧
      S'.HasVerticalArcs ∧ S'.IsDecomposition γ' ∧ ∀ s, S'.IsOuter s ↔ S.IsOuter s := by
  have : T2Space S.Surface :=
    T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
      (fun a b e => congrArg Prod.fst (S.isDecomposingTube.2.1.injective e))
      (S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨η, F, ε, hη, hη0, hηd, hε, hηF⟩ := hv.exists_sliceGerm
  obtain ⟨φ, hφ, hφ0, K, c, hc, hφη⟩ := IsFibreMotion.exists_of_germ hη hη0 hηd hε
  obtain ⟨hTube, hout, hdec⟩ := S.exists_shift hT hφ fun x _ _ _ _ => hφ0 x
  have hcar : (S.withTube _ hTube).carrier = S.carrier := by
    refine image_congr fun p hp => ?_
    show S.tube (p.1, φ 1 p) = S.tube p
    obtain ⟨x, r⟩ := p
    obtain rfl : r = 0 := hp
    exact congrArg (fun r => S.tube (x, r)) (hφ0 x)
  refine ⟨S.withTube _ hTube, c, hc, ?_, ⟨hS.nonempty_boundary, fun x hx => ?_, fun x hx => ?_⟩,
    fun i z t ht hm t' ht' => ?_, hdec.2 h, hout⟩
  · rintro i z t ht ⟨x, r⟩ hr hpe t' ht' ⟨x', r'⟩ hr' hpe'
    obtain ⟨h1, h2⟩ := hφη x r hr
    obtain ⟨h1', h2'⟩ := hφη x' r' hr'
    have e1 : η (x, φ 1 (x, r)) = F i z := hηF i z t ht (x, φ 1 (x, r)) h1 hpe
    have e2 : η (x', φ 1 (x', r')) = F i z := hηF i z t' ht' (x', φ 1 (x', r')) h1' hpe'
    show r = r'
    exact h2.symm.trans ((congrArg (K * ·) (e1.trans e2.symm)).trans h2')
  · obtain ⟨y, hy, hR⟩ := hS.meets_rPlus x hx
    refine ⟨y, hy, ?_⟩
    show S.tube (y, φ 1 (y, 0)) ∈ γ.rPlus
    rw [hφ0]
    exact hR
  · obtain ⟨y, hy, hR⟩ := hS.meets_rMinus x hx
    refine ⟨y, hy, ?_⟩
    show S.tube (y, φ 1 (y, 0)) ∈ γ.rMinus
    rw [hφ0]
    exact hR
  · rw [hcar] at hm ⊢
    exact hv i z t ht hm t' ht'

end DecomposingSurface

end Sutured
