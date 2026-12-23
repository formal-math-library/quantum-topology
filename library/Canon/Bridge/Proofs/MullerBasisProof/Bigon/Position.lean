/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.CornerArcs
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.Systems
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Ideal
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Vertical
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Topology.FiniteUnionComponents
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Simple diagrams of the bigon

The bigon is simply connected, so a simple diagram of it has no loop, and each of its arcs joins
the two edges and is a corner arc at the origin.  A positively ordered tangle that stands
vertically over such a diagram is isotopic to the positively ordered parallel arcs of the strip,
with the states of its ends.

## Main statements

* `Skein.MullerBigon.isCornerCurveAt_component`: the components are corner arcs.
* `Skein.MullerBigon.exists_mk_eq_standard`: the parallel arcs.
-/

open scoped Manifold ContDiff Topology
open Set Complex Canon Canon.PlaneCurves Skein.KRel

noncomputable section

namespace Skein.MullerBigon

/-- The ends of a tangle are points of its bands. -/
theorem mem_bands_of_mem_ends {T : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane} {l : ℤˣ}
    {p : puncturedHalfPlane × ℝ} (hp : p ∈ T.1.2 l) : p ∈ T.1.1 := by
  obtain ⟨n, m, c, a, σ, -, hB, he⟩ := T.2
  rw [he] at hp
  obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
  rw [hB]
  exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)

/-- A closed curve contracts to the point `i`. -/
theorem loopHomotopic_point_I {c : ℝ → puncturedHalfPlane} (hc : Continuous c)
    (hper : Function.Periodic c 1) : Surface.LoopHomotopic c fun _ => point I := by
  let β : ℝ → ℝ := fun u => max 0 (min 1 u)
  let w : ℝ × ℝ → ℂ := fun q => ((1 - β q.1 : ℝ) : ℂ) * coord (c q.2) + (β q.1 : ℂ) * I
  have hdom : ∀ q, 0 ≤ (w q).im ∧ w q ≠ 0 := by
    intro q
    have h0 : 0 ≤ β q.1 := le_max_left _ _
    have h1 : β q.1 ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have him := coord_im_nonneg (c q.2)
    refine ⟨?_, fun hw => ?_⟩
    · simp [w]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) him]
    · have hi : (1 - β q.1) * (coord (c q.2)).im + β q.1 = 0 := by
        simpa [w] using congrArg Complex.im hw
      have hβ : β q.1 = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) him]
      exact coord_ne_zero (c q.2) (by simpa [w, hβ] using hw)
  refine ⟨fun q => point (w q), continuousOn_point.comp_continuous ?_ hdom, fun t => ?_,
    fun t => ?_, fun u t => ?_⟩
  · have hβ : Continuous β := by fun_prop
    exact ((continuous_ofReal.comp (continuous_const.sub (hβ.comp continuous_fst))).mul
      (continuous_coord.comp (hc.comp continuous_snd))).add
        ((continuous_ofReal.comp (hβ.comp continuous_fst)).mul continuous_const)
  · simp [w, β, point_coord]
  · simp [w, β]
  · simp only [w, hper t]

/-- **The arcs of a simple diagram of the bigon.**  There is no loop, every arc joins the two
edges and is a component of the diagram. -/
theorem exists_arcs (T : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1))
    (hf : ∀ z : puncturedHalfPlane, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) :
    ∃ (m : ℕ) (cb : Fin 0 → ℝ × ℝ → puncturedHalfPlane × ℝ)
      (γ : Fin m → ℝ → puncturedHalfPlane) (η : Fin m → ℝ → ℝ) (ρ : ℝ) (σ : Fin m → Bool → ℤˣ)
      (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb
        fun k => verticalBand (γ k) (η k) ρ),
      0 < ρ ∧ MullerSmoothing.IsArcFamily (𝓡∂ 2) (∅ : Set puncturedHalfPlane) γ ∧
      (∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) ∧
      (∀ k, ¬((coord (γ k 0)).re < 0 ↔ (coord (γ k 1)).re < 0)) ∧
      (⋃ k, γ k '' Icc 0 1) = Prod.fst '' T.1.1 ∧
      (∀ k, ∀ x ∈ γ k '' Icc 0 1,
        connectedComponentIn (Prod.fst '' T.1.1) x = γ k '' Icc 0 1) ∧
      Quot.mk StatedTangle.IsotopicB T =
        Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h σ) ∧
      ∀ l, (StatedTangle.ofParam h σ).1.2 l ⊆ T.1.2 l := by
  have := t2Space_halfPlane
  have := secondCountableTopology_halfPlane
  obtain ⟨n, m, c, γ, ζ, η, ρ, σ, h, hρ, hc, hγ, hγ', hγb, hγeq, hne, -, hη, hU, hq, hends⟩ :=
    MullerSmoothing.exists_vertical_of_ordConnected T hD hf
  let K : Fin n ⊕ Fin m → Set puncturedHalfPlane :=
    Sum.elim (fun i => range (c i)) fun k => γ k '' Icc 0 1
  have hK : ∀ i, IsConnected (K i) ∧ IsClosed (K i) := by
    rintro (i | k)
    · exact ⟨isConnected_range (hc.contMDiff i).continuous,
        ((hc.periodic i).compact_of_continuous one_ne_zero
          (hc.contMDiff i).continuous).isClosed⟩
    · exact ⟨(isConnected_Icc zero_le_one).image _ (hγ k).continuousOn,
        (isCompact_Icc.image_of_continuousOn (hγ k).continuousOn).isClosed⟩
  have hKd : Pairwise (Function.onFun Disjoint K) := by
    rintro (i | k) (i' | k') hij <;> refine disjoint_left.2 fun z hz hz' => ?_ <;>
      obtain ⟨x, hx⟩ := hz <;> obtain ⟨x', hx'⟩ := hz'
    · exact hij (congrArg Sum.inl (hc.eq_imp i i' x x' (hx.trans hx'.symm)).1)
    · exact hne k' i x x' hx'.1 (hx'.2.trans hx.symm)
    · exact hne k i' x' x hx.1 (hx.2.trans hx'.symm)
    · exact hij (congrArg Sum.inr (hγeq k k' x hx.1 x' hx'.1 (hx.2.trans hx'.2.symm)).1)
  have hKU : ⋃ i, K i = Prod.fst '' T.1.1 := by rw [← hU, iUnion_sum]; rfl
  have hcomp : ∀ i, ∀ x ∈ K i, connectedComponentIn (Prod.fst '' T.1.1) x = K i := fun i x hx => by
    rw [← hKU]
    exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint (fun i => (hK i).1)
      (fun i => (hK i).2) hKd hx
  have hside : ∀ k, ¬((coord (γ k 0)).re < 0 ↔ (coord (γ k 1)).re < 0) := fun k hk => by
    refine hD.2 (γ k 0) ?_
    rw [hcomp (Sum.inr k) _ (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))]
    exact isTrivialArc_of_re_neg_iff (hγ k).continuousOn
      (fun x hx x' hx' e => (hγeq k k x hx x' hx' e).2) (hγb k) hk
  have hloop : ∀ i : Fin n, False := by
    intro i
    have hbd : Surface.BoundsDisk (range (c i)) :=
      Surface.boundsDisk_range_of_loopHomotopic_const (fun t t' e => (hc.eq_imp i i t t' e).2)
        (loopHomotopic_point_I (hc.contMDiff i).continuous (hc.periodic i))
    obtain ⟨n', m', C, A, hC, hA, hCd, hAd, hCA, hU', -⟩ := hD.1
    let K' : Fin n' ⊕ Fin m' → Set puncturedHalfPlane := Sum.elim C fun j => range (A j)
    have hK' : ∀ j, IsConnected (K' j) ∧ IsClosed (K' j) := by
      rintro (j | j)
      · obtain ⟨g, hg, hgr⟩ := (hC j).1
        change IsConnected (C j) ∧ IsClosed (C j)
        rw [← hgr]
        exact ⟨isConnected_range hg.continuous, (isCompact_range hg.continuous).isClosed⟩
      · exact ⟨isConnected_range (hA j).1.continuous,
          (isCompact_range (hA j).1.continuous).isClosed⟩
    have hK'd : Pairwise (Function.onFun Disjoint K') := by
      rintro (j | j) (j' | j') hjj
      exacts [hCd fun e' => hjj (congrArg Sum.inl e'), hCA j j', (hCA j' j).symm,
        hAd fun e' => hjj (congrArg Sum.inr e')]
    have hK'U : ⋃ j, K' j = Prod.fst '' T.1.1 := by rw [hU', iUnion_sum]; rfl
    have hmem : c i 0 ∈ ⋃ j, K' j := by
      rw [hK'U, ← hKU]
      exact mem_iUnion.2 ⟨Sum.inl i, mem_range_self 0⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    have heq : range (c i) = K' j := by
      rw [show range (c i) = K (Sum.inl i) from rfl,
        ← hcomp (Sum.inl i) (c i 0) (mem_range_self 0), ← hK'U]
      exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint (fun j => (hK' j).1)
        (fun j => (hK' j).2) hK'd hj
    rcases j with j | j
    · exact (hC j).2.1 ((show range (c i) = C j from heq) ▸ hbd)
    · obtain ⟨t, ht⟩ :=
        (show range (c i) = range (A j) from heq).ge (mem_range_self (0 : unitInterval))
      exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
        (hc.isInteriorPoint i t) (ht ▸ ((hA j).2 0).2 (Or.inl rfl))
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn => hloop ⟨0, hn⟩
  refine ⟨m, _, γ, η, ρ, σ, h, hρ,
    ⟨hγ, hγ', hγb, hγeq, fun k x _ => notMem_empty _⟩, hη, hside, ?_,
    fun k x hx => hcomp (Sum.inr k) x hx, hq, hends⟩
  rw [← hU, iUnion_of_empty (fun i => range (c i)), empty_union]

/-- The components of a simple diagram of the bigon are corner arcs at the origin. -/
theorem isCornerCurveAt_component (T : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1))
    (hf : ∀ z : puncturedHalfPlane, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected)
    {x : puncturedHalfPlane} (hx : x ∈ Prod.fst '' T.1.1) :
    IsCornerCurveAt (𝓡∂ 2) PuncturedHalfPlane.incl
      (connectedComponentIn (Prod.fst '' T.1.1) x) := by
  obtain ⟨m, cb, γ, η, ρ, σ, h, -, hA, -, hside, hU, hcomp, -, -⟩ := exists_arcs T hD hf
  rw [← hU] at hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  rw [hcomp k x hk]
  exact isCornerCurveAt_incl (hA.contMDiffOn k).continuousOn
    (fun s hs t ht e => (hA.eq_imp k k s hs t ht e).2) (hA.mem_boundary_iff k) (hside k)

/-- A transverse end of an arc leaves the real line with nonzero vertical speed. -/
theorem deriv_im_ne_zero {m : ℕ} {γ : Fin m → ℝ → puncturedHalfPlane} {u : ℝ → ℂ}
    {k : Fin m} {b : Bool} (hu : Differentiable ℝ u)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, coord (γ k t) = u t)
    (ht : MullerSmoothing.IsTransverseEnd (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      γ (k, b)) :
    (deriv u (endParam b)).im ≠ 0 := by
  obtain ⟨ψ, w, X, Y, hψ, hw, hX, hY, hX0, hX', heq⟩ := ht
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val ∘ ψ) := contMDiff_subtype_val.comp hψ.1
  have hbd : ∀ x, (Subtype.val ∘ ψ) x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0 :=
    fun x => by
      rw [Manifold.mem_boundary_euclideanHalfSpace_iff, ← hψ.2.2.2 x,
        PuncturedHalfPlane.mem_boundary_iff]
      rfl
  have hpres : halfPlaneOrientation.Preserves halfPlaneOrientation (Subtype.val ∘ ψ) := fun z =>
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.restrictOpens_preserves halfPlaneOrientation puncturedHalfPlane _)
      (hψ.2.1 z) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hψ.1.mdifferentiableAt (by simp))
  set y := Y 0
  set D := fderivWithin ℝ ((𝓡∂ 2) ∘ (Subtype.val ∘ ψ) ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2))
    ((𝓡∂ 2) (HalfPlaneBoundary.bpt y)) with hD
  have h10 : D (EuclideanSpace.single 1 1) 0 = 0 :=
    (HalfPlaneBoundary.fderivWithin_boundary_fst hsm hbd y).1
  have hdet : 0 < LinearMap.det
      (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (Manifold.Orientation.preserves_ofModel_iff_det_fderivWithin _
      (hsm.mdifferentiable (by simp))).1 hpres (HalfPlaneBoundary.bpt y)
  rw [HalfPlaneBoundary.det_eq, h10, zero_mul, sub_zero] at hdet
  have h00 : D (EuclideanSpace.single 0 1) 0 ≠ 0 := left_ne_zero_of_mul hdet.ne'
  set w' := min w 1
  have hw' : 0 < w' := lt_min hw one_pos
  have huq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) w') 0 :=
    uniqueDiffOn_Icc hw' 0 (left_mem_Icc.2 hw'.le)
  have hκ : HasDerivAt (fun τ => (!₂[X τ, Y τ] : EuclideanSpace ℝ (Fin 2)))
      !₂[deriv X 0, deriv Y 0] 0 :=
    HalfPlaneStraightening.hasDerivAt_pair ((hX.differentiable (by simp)) 0).hasDerivAt
      ((hY.differentiable (by simp)) 0).hasDerivAt
  have hXnn : ∀ τ ∈ Icc (0 : ℝ) w', 0 ≤ X τ := fun τ hτ =>
    (heq τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩).1
  have hcomp := (HalfPlaneBoundary.hasFDerivWithinAt_model hsm
    (HalfPlaneBoundary.bpt y)).comp_hasDerivWithinAt_of_eq (0 : ℝ) hκ.hasDerivWithinAt
      (s := Icc (0 : ℝ) w')
      (fun τ hτ => (Surface.HalfSpace.mem_range_model_iff _).2 (by simpa using hXnn τ hτ))
      (by
        change (HalfPlaneBoundary.bpt y).1 = _
        ext i
        fin_cases i <;> simp [HalfPlaneBoundary.bpt, hX0, y])
  have hL := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    ).comp_hasDerivWithinAt (0 : ℝ) hcomp
  have hv : HasDerivAt (fun τ => (u (fromEnd b τ)).im)
      ((cond b (-1 : ℝ) 1) * (deriv u (endParam b)).im) 0 := by
    have hf : HasDerivAt (fromEnd b) (cond b (-1 : ℝ) 1) 0 := by
      cases b
      · exact (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun τ => fromEnd_false τ)
      · exact ((hasDerivAt_id' (0 : ℝ)).const_sub 1).congr_of_eventuallyEq
          (.of_forall fun τ => rfl)
    have hpt : fromEnd b 0 = endParam b := by cases b <;> simp [fromEnd, endParam]
    have := (imCLM.hasFDerivAt.comp_hasDerivAt (fromEnd b 0) (hu _).hasDerivAt).comp 0 hf
    rw [hpt] at this
    exact this.congr_deriv (by simp [mul_comm])
  have heq' : ∀ τ ∈ Icc (0 : ℝ) w', (u (fromEnd b τ)).im =
      ((𝓡∂ 2) ((Subtype.val ∘ ψ) ((𝓡∂ 2).symm !₂[X τ, Y τ]))) 0 := by
    intro τ hτ
    have hmem : fromEnd b τ ∈ Icc (0 : ℝ) 1 := by
      have := hτ.1
      have := hτ.2.trans (min_le_right _ _)
      cases b <;> simp [fromEnd] <;> constructor <;> linarith
    obtain ⟨hXτ, hγτ⟩ := heq τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    rw [← he _ hmem, show γ k (fromEnd b τ) = ψ (halfPlanePt (X τ) (Y τ)) from hγτ, coord_im]
    have hr : (halfPlanePt (X τ) (Y τ)).1 = !₂[X τ, Y τ] := by
      ext i
      fin_cases i
      · simpa [halfPlanePt_val_zero] using max_eq_left hXτ
      · simp [halfPlanePt_val_one]
    rw [← hr]
    exact congrArg (fun z => (ψ z).1.1 0) ((𝓡∂ 2).left_inv (halfPlanePt (X τ) (Y τ))).symm
  have key := huq.eq_deriv _ hv.hasDerivWithinAt
    (hL.congr heq' (heq' 0 (left_mem_Icc.2 hw'.le)))
  intro h0
  rw [h0, mul_zero] at key
  have hdec : (!₂[deriv X 0, deriv Y 0] : EuclideanSpace ℝ (Fin 2)) =
      deriv X 0 • EuclideanSpace.single 0 1 + deriv Y 0 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have key' : (0 : ℝ) = D !₂[deriv X 0, deriv Y 0] 0 := key
  rw [hdec, map_add, map_smul, map_smul] at key'
  simp only [PiLp.add_apply, PiLp.smul_apply, h10, smul_eq_mul, mul_zero, add_zero] at key'
  exact mul_ne_zero hX' h00 key'.symm

/-- Transverse arcs of the bigon are a system of arcs of the upper half-plane. -/
theorem exists_isArcSystem {m : ℕ} {γ : Fin m → ℝ → puncturedHalfPlane}
    (hγ : MullerSmoothing.IsArcFamily (𝓡∂ 2) (∅ : Set puncturedHalfPlane) γ)
    (ht : ∀ q, MullerSmoothing.IsTransverseEnd
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) γ q) :
    ∃ u : Fin m → ℝ → ℂ, PlaneCurves.IsArcSystem u ∧
      ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, coord (γ k t) = u k t := by
  have hex : ∀ k, ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ ∀ t ∈ Icc (0 : ℝ) 1, coord (γ k t) = u t := by
    intro k
    have h1 : ContDiffOn ℝ ∞ (fun t => coord (γ k t)) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_coord.comp_contMDiffOn (hγ.contMDiffOn k))
    obtain ⟨W, hW, hWeq⟩ := SeeleyExtension.exists_contDiff_extension_strip (P := Unit) (V := ℂ)
      (fun p : Unit × ℝ => coord (γ k ((p.2 + 1) / 2)))
      (h1.comp ((contDiff_snd.add contDiff_const).div_const 2).contDiffOn fun p hp =>
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    refine ⟨fun t => W ((), 2 * t - 1),
      hW.comp (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).sub contDiff_const)),
      fun t ht => ?_⟩
    change coord (γ k t) = W ((), 2 * t - 1)
    rw [hWeq () (2 * t - 1) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    norm_num
  choose u hu he using hex
  have hdom : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u k t).im ∧ u k t ≠ 0 := fun k t ht => by
    rw [← he k t ht]
    exact ⟨coord_im_nonneg _, coord_ne_zero _⟩
  have hpt : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, γ k t = point (u k t) := fun k t ht => by
    rw [← he k t ht, point_coord]
  refine ⟨u, ⟨fun k => ⟨⟨univ, isOpen_univ, subset_univ _, (hu k).contDiffOn⟩,
    fun t ht' h0 => ?_, fun s hs t ht' e => ?_, fun t ht' => ?_, ?_, ?_,
    deriv_im_ne_zero (b := false) ((hu k).differentiable (by simp)) (he k) (ht (k, false)),
    deriv_im_ne_zero (b := true) ((hu k).differentiable (by simp)) (he k) (ht (k, true))⟩,
    fun i j hij => ?_⟩, he⟩
  · refine hγ.mfderivWithin_ne_zero k t ht' ?_
    have hud : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (u k) (Icc 0 1) t (0 : ℝ →L[ℝ] ℂ) := by
      have := (((hu k).differentiable (by simp)) t).hasDerivAt
      rw [h0] at this
      simpa using this.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
    have hp := (contMDiffOn_point.mdifferentiableOn (by simp) _
      (hdom k t ht')).hasMFDerivWithinAt
    have hc := (hp.comp t hud fun s hs => hdom k s hs).congr_of_eventuallyEq
      (f₁ := γ k) (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => hpt k s hs)
      (hpt k t ht')
    rw [hc.mfderivWithin (uniqueDiffOn_Icc zero_lt_one t ht').uniqueMDiffWithinAt]
    exact ContinuousLinearMap.comp_zero _
  · exact (hγ.eq_imp k k s hs t ht' (by rw [hpt k s hs, hpt k t ht', e])).2
  · have hmem := Ioo_subset_Icc_self ht'
    refine lt_of_le_of_ne (hdom k t hmem).1 fun h => ?_
    rw [← he k t hmem, eq_comm, ← mem_boundary_iff] at h
    rcases (hγ.mem_boundary_iff k t hmem).1 h with rfl | rfl
    exacts [lt_irrefl _ ht'.1, lt_irrefl _ ht'.2]
  · rw [← he k 0 (left_mem_Icc.2 zero_le_one), ← mem_boundary_iff]
    exact (hγ.mem_boundary_iff k 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
  · rw [← he k 1 (right_mem_Icc.2 zero_le_one), ← mem_boundary_iff]
    exact (hγ.mem_boundary_iff k 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht', e⟩
    exact hij (hγ.eq_imp i j s hs t ht' (by rw [hpt i s hs, hpt j t ht', e])).1

/-- A horizontal segment of the strip is a semicircle. -/
theorem toPunctured_path (y : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bigon.toPunctured (Bigon.path y t) = point (semicircleArc (-Real.exp y) (Real.exp y) t) := by
  have e : coord (Bigon.toPunctured (Bigon.path y t)) =
      semicircleArc (-Real.exp y) (Real.exp y) t := by
    rw [coord_toPunctured, Bigon.path_fst_coe y ht]
    apply Complex.ext
    · show -(Real.exp y * Real.cos (Real.pi * t)) = _
      simp only [semicircleArc]
      ring
    · show Real.exp y * Real.sin (Real.pi * t) = _
      simp only [semicircleArc]
      rw [show -Real.exp y - Real.exp y = -(2 * Real.exp y) by ring, abs_neg,
        abs_of_pos (by positivity)]
      ring
  rw [← e, point_coord]

/-- **The parallel arcs.**  A positively ordered tangle that stands vertically over a simple
diagram of the bigon is isotopic to positively ordered parallel arcs of the strip whose states
on each side are states of its ends on that edge; for a connected diagram there is one arc. -/
theorem exists_mk_eq_standard (T : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1))
    (hf : ∀ z : puncturedHalfPlane, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected)
    (hpos : T.IsPositivelyOrdered (halfPlaneOrientation.restrictOpens puncturedHalfPlane)) :
    ∃ (n : ℕ) (ηs μs : Fin n → ℤˣ),
      Quot.mk StatedTangle.IsotopicB T = Quot.mk StatedTangle.IsotopicB
        ((Bigon.arcs.tangle (-1) ηs μs).mapEmbedding isMarkedEmbedding_toPunctured) ∧
      (∀ j, ∃ p ∈ T.1.2 (ηs j), (coord p.1).re < 0) ∧
      (∀ j, ∃ p ∈ T.1.2 (μs j), 0 < (coord p.1).re) ∧
      (IsConnected (Prod.fst '' T.1.1) → n = 1) := by
  have := t2Space_halfPlane
  obtain ⟨m, cb, γ₀, η, ρ, σ, h₀, hρ, hA₀, hη, hside, hU, hcomp, hq₀, hends⟩ :=
    exists_arcs T hD hf
  obtain ⟨γ, h, hA, htr, hfix, -, hq₁⟩ := hA₀.exists_mk_eq_transverse
    (o := halfPlaneOrientation.restrictOpens puncturedHalfPlane)
    (fun p hp => by
      obtain ⟨ψ, hψ, h0⟩ := exists_isOrientedHalfDisc hp
      have e : halfPlanePt 0 0 = (0 : EuclideanHalfSpace 2) := PuncturedHalfPlane.ext_val
        ((halfPlanePt_val_zero 0 0).trans (max_self _)) (halfPlanePt_val_one 0 0)
      exact ⟨ψ, hψ, (congrArg ψ e).trans h0⟩)
    isClosed_empty (by simp [bandSet_fin_zero]) hρ hη h₀
  obtain ⟨u, hu, hue⟩ := exists_isArcSystem hA htr
  have hend : ∀ p : Fin m × Bool, coord (γ₀ p.1 (endParam p.2)) = u p.1 (endParam p.2) := by
    rintro ⟨k, b⟩
    rw [← hue k _ (endParam_mem_Icc b)]
    cases b
    · exact congrArg coord (hfix k).1.symm
    · exact congrArg coord (hfix k).2.symm
  have hb₀ : ∀ p : Fin m × Bool, γ₀ p.1 (endParam p.2) ∈ (𝓡∂ 2).boundary puncturedHalfPlane :=
    fun p => (hA₀.mem_boundary_iff p.1 _ (endParam_mem_Icc p.2)).2
      (by cases p.2 <;> simp [endParam])
  have hne : ∀ p, endPlace u p ≠ 0 := fun p => by
    rw [endPlace, ← hend p]
    exact re_ne_zero (hb₀ p)
  -- points of the ends of `T`
  have hTend : ∀ (p : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      (γ₀ p.1 (endParam p.2), η p.1 (endParam p.2) + ρ * s) ∈ T.1.2 (σ p.1 p.2) :=
    fun p s hs => hends _ (mem_bandEnds_iff.2 ⟨p, rfl, s, hs, rfl⟩)
  have hIsPos : IsPositive (endPlace u) (arcEndHeight η) ρ := by
    intro p q hiff hlt
    have h1 := hpos _ (mem_bands_of_mem_ends (hTend p 1 ⟨by norm_num, le_rfl⟩)) _
      (mem_bands_of_mem_ends (hTend q (-1) ⟨le_rfl, by norm_num⟩))
      ((boundaryPrecedes_iff (hb₀ p) (hb₀ q)).2 ⟨by rw [hend, hend]; exact hiff,
        by rw [hend, hend]; exact hlt⟩)
    simp only [arcEndHeight]
    linarith
  have hneside : ∀ k, ¬(endPlace u (k, false) < 0 ↔ endPlace u (k, true) < 0) := fun k => by
    have := hside k
    rwa [show γ₀ k 0 = γ₀ k (endParam false) from rfl,
      show γ₀ k 1 = γ₀ k (endParam true) from rfl, hend (k, false), hend (k, true)] at this
  have hplane : ∀ k, EqOn (verticalBand (γ k) (η k) ρ) (planeBands u η ρ k) bandRect :=
    fun k p hp => Prod.ext (by
      show γ k p.1 = point (u k p.1)
      rw [← hue k p.1 hp.1, point_coord]) rfl
  have h' := isTangleParam_of_isArcSystem hu hne hη hρ hIsPos cb
  -- the order of the arcs
  let neg : Fin m → Bool := fun k => if endPlace u (k, false) < 0 then false else true
  have hneg : ∀ k, endPlace u (k, neg k) < 0 ∧ 0 < endPlace u (k, !neg k) := by
    intro k
    have h0 := hne (k, false)
    have h1 := hne (k, true)
    have := hneside k
    by_cases hc : endPlace u (k, false) < 0
    · simp only [neg, if_pos hc, Bool.not_false]
      exact ⟨hc, lt_of_le_of_ne (not_lt.1 fun h => this (iff_of_true hc h)) h1.symm⟩
    · simp only [neg, if_neg hc, Bool.not_true]
      exact ⟨not_le.1 fun h => this (iff_of_false hc (not_lt.2 h)),
        lt_of_le_of_ne (not_lt.1 hc) h0.symm⟩
  have hnegiff : ∀ k b, endPlace u (k, b) < 0 ↔ b = neg k := by
    intro k b
    refine ⟨fun hb => by_contra fun hne' => ?_, fun hb => hb ▸ (hneg k).1⟩
    rw [show b = !neg k by revert hne'; cases b <;> cases neg k <;> simp] at hb
    linarith [(hneg k).2]
  let R : Fin m → ℝ := fun k => endPlace u (k, !neg k)
  have hinj : Function.Injective (endPlace u) := by
    intro p q e
    refine hu.re_end_injective ?_
    obtain ⟨k, b⟩ := p
    obtain ⟨k', b'⟩ := q
    cases b <;> cases b' <;> exact e
  have hRinj : Function.Injective R := fun k k' e => congrArg Prod.fst (hinj e)
  let π := Tuple.sort R
  have hπ : StrictMono (R ∘ π) :=
    (Tuple.monotone_sort R).strictMono_of_injective (hRinj.comp π.injective)
  have hrank : ∀ k k', R k < R k' → π.symm k < π.symm k' := fun k k' hlt =>
    not_le.1 fun hle => hlt.not_ge (by simpa using hπ.monotone hle)
  have hnest : ∀ k k', endPlace u (k, neg k) < endPlace u (k', neg k') → R k' < R k := by
    intro k k' hlt
    have hkk : k ≠ k' := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    rcases lt_trichotomy (R k') (R k) with e | e | e
    · exact e
    · exact absurd (hRinj e).symm hkk
    exfalso
    have h01 := hu.mem_uIoo_iff hkk
    have hk := hneg k
    have hk' := hneg k'
    have haux : ∀ (k : Fin m) (c : ℝ), c ∈ uIoo (u k 0).re (u k 1).re ↔
        endPlace u (k, neg k) < c ∧ c < R k := by
      intro k c
      obtain ⟨h1, h2⟩ := hneg k
      simp only [R]
      cases hn : neg k <;> simp only [hn, Bool.not_false, Bool.not_true] at h1 h2 ⊢ <;>
        simp only [endPlace, endParam, cond_false, cond_true, uIoo, mem_Ioo] at h1 h2 ⊢
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [haux, haux] at h01
    have hin : endPlace u (k, neg k) < endPlace u (k', neg k') ∧
        endPlace u (k', neg k') < R k := ⟨hlt, by linarith [hk'.1, hk.2]⟩
    cases hn : neg k' <;> simp only [R, hn, Bool.not_false, Bool.not_true, endPlace, endParam,
      cond_false, cond_true] at hin e hk' h01 ⊢
    · linarith [(h01.1 hin).2]
    · linarith [(h01.2 hin).2]
  let rk : Fin m → ℕ := fun k => (π.symm k : ℕ)
  let x : Fin m × Bool → ℝ := fun p =>
    if p.2 = neg p.1 then -Real.exp (rk p.1) else Real.exp (rk p.1)
  let H : Fin m × Bool → ℝ := fun p => if p.2 = neg p.1 then -(rk p.1 : ℝ) else rk p.1
  have hxneg : ∀ p, x p ≠ 0 ∧ (x p < 0 ↔ endPlace u p < 0) := by
    rintro ⟨k, b⟩
    rw [hnegiff k b]
    by_cases hb : b = neg k <;>
      simp [x, hb, Real.exp_pos, (Real.exp_pos _).le, (Real.exp_pos _).ne']
  have hord : ∀ p q, endPlace u p < endPlace u q → x p < x q ∧
      ((x p < 0 ↔ x q < 0) → H p + 1 ≤ H q) := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ hlt
    by_cases hb : b = neg k <;> by_cases hb' : b' = neg k'
    · subst hb hb'
      have := hrank _ _ (hnest k k' hlt)
      simp only [x, H, if_true, rk]
      have hlt' : ((π.symm k' : ℕ) : ℝ) + 1 ≤ ((π.symm k : ℕ) : ℝ) := by exact_mod_cast this
      exact ⟨neg_lt_neg (Real.exp_lt_exp.2 (by linarith)), fun _ => by linarith⟩
    · simp only [x, H, if_pos hb, if_neg hb']
      refine ⟨by linarith [Real.exp_pos (rk k : ℝ), Real.exp_pos (rk k' : ℝ)], fun h => ?_⟩
      linarith [h.1 (by linarith [Real.exp_pos (rk k : ℝ)]), Real.exp_pos (rk k' : ℝ)]
    · exfalso
      rw [hb', show b = !neg k by revert hb; cases b <;> cases neg k <;> simp] at hlt
      linarith [(hneg k).2, (hneg k').1]
    · have hbk : b = !neg k := by revert hb; cases b <;> cases neg k <;> simp
      have hbk' : b' = !neg k' := by revert hb'; cases b' <;> cases neg k' <;> simp
      rw [hbk, hbk'] at hlt
      have := hrank _ _ hlt
      simp only [x, H, if_neg hb, if_neg hb', rk]
      have hlt' : ((π.symm k : ℕ) : ℝ) + 1 ≤ ((π.symm k' : ℕ) : ℝ) := by exact_mod_cast this
      exact ⟨Real.exp_lt_exp.2 (by linarith), fun _ => hlt'⟩
  obtain ⟨hstd, hq₂⟩ := exists_mk_eq_of_order hu hne hη hρ hIsPos (x := x) (H := H)
    (r := 1 / 4) (by norm_num) hxneg (fun p q hpq => (hord p q hpq).1) (fun p q hiff hlt => by
      have hpq : endPlace u p < endPlace u q := by
        rcases lt_trichotomy (endPlace u p) (endPlace u q) with e | e | e
        · exact e
        · rw [hinj e] at hlt; exact absurd hlt (lt_irrefl _)
        · exact absurd (hord q p e).1 hlt.le.not_gt
      linarith [(hord p q hpq).2 hiff]) σ h'
  -- the bands over the strip
  let ηs : Fin m → ℤˣ := fun j => σ (π j) (neg (π j))
  let μs : Fin m → ℤˣ := fun j => σ (π j) (!neg (π j))
  refine ⟨m, ηs, μs, ?_, fun j => ?_, fun j => ?_, fun hconn => ?_⟩
  · rw [hq₀, hq₁ σ, ofParam_congr h h' hplane σ, hq₂]
    refine congrArg _ (Subtype.ext ?_)
    let a := planeBands (fun k => semicircleArc (x (k, false)) (x (k, true))) (linearHeight H)
      (1 / 4)
    let φ : Fin m → ℝ × ℝ → ℝ × ℝ := fun k p => (cond (neg k) (1 - p.1) p.1, p.2)
    have hφ : ∀ k, ∀ p ∈ bandRect, φ k p ∈ bandRect ∧ φ k (φ k p) = p := fun k p hp => by
      cases hn : neg k <;> simp only [φ, hn, cond_false, cond_true]
      · exact ⟨hp, trivial⟩
      · exact ⟨bandRect_reverse_mem hp, by simp⟩
    let hl : Fin m → ℝ := fun j => (((-1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)
    let hr : Fin m → ℝ := fun j => ((j : ℕ) : ℝ)
    have key : ∀ j, ∀ p ∈ bandRect,
        Prod.map Bigon.toPunctured id (Bigon.band hl hr j p) = a (π j) (φ (π j) p) := by
      intro j p hp
      have hrk : rk (π j) = (j : ℕ) := by simp [rk]
      refine Prod.ext ?_ ?_
      · show Bigon.toPunctured (Bigon.path _ p.1) = point _
        rw [toPunctured_path _ hp.1]
        cases hn : neg (π j) <;> simp only [φ, hn, cond_false, cond_true, x, hrk,
          Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
        rw [semicircleArc_swap (-Real.exp _) (Real.exp _), sub_sub_cancel]
      · show hl j + (hr j - hl j) * p.1 + 1 / 4 * p.2 = linearHeight H (π j) _ + 1 / 4 * _
        cases hn : neg (π j) <;> simp only [φ, hn, cond_false, cond_true, linearHeight, H, hrk,
          Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, hl, hr] <;> push_cast <;>
          ring
    rw [StatedTangle.ofParam_val]
    refine Prod.ext ?_ (funext fun l => Set.ext fun z => ?_)
    · rw [StatedTangle.mapEmbedding_fst]
      show bandSystemSet cb a = Prod.map Bigon.toPunctured id ''
        bandSystemSet (fun i : Fin 0 => i.elim0) (Bigon.band hl hr)
      simp only [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, image_iUnion,
        image_image]
      refine Subset.antisymm (iUnion_subset fun k => ?_) (iUnion_subset fun j => ?_)
      · rintro _ ⟨p, hp, rfl⟩
        refine mem_iUnion.2 ⟨π.symm k, φ k p, (hφ k p hp).1, ?_⟩
        dsimp only
        rw [key _ _ (hφ k p hp).1, Equiv.apply_symm_apply, (hφ k p hp).2]
      · rintro _ ⟨p, hp, rfl⟩
        exact mem_iUnion.2 ⟨π j, φ (π j) p, (hφ _ p hp).1, (key j p hp).symm⟩
    · rw [StatedTangle.mapEmbedding_snd]
      show z ∈ bandEnds a σ l ↔ z ∈ Prod.map Bigon.toPunctured id ''
        bandEnds (Bigon.band hl hr) (fun j e => bif e then μs j else ηs j) l
      have hφe : ∀ k b s, φ k (endParam b, s) = (endParam (b != neg k), s) := fun k b s => by
        cases hn : neg k <;> cases b <;> simp [φ, hn, endParam]
      simp only [mem_image, mem_bandEnds_iff]
      constructor
      · rintro ⟨⟨k, b⟩, hl', s, hs, rfl⟩
        refine ⟨_, ⟨(π.symm k, b != neg k), ?_, s, hs, rfl⟩, ?_⟩
        · simp only [ηs, μs, Equiv.apply_symm_apply]
          cases hn : neg k <;> cases b <;> simp at hl' ⊢ <;> exact hl'
        · rw [key _ _ (endParam_mem_bandRect _ hs), Equiv.apply_symm_apply, hφe]
          cases neg k <;> cases b <;> rfl
      · rintro ⟨_, ⟨⟨j, b⟩, hl', s, hs, rfl⟩, rfl⟩
        refine ⟨(π j, b != neg (π j)), ?_, s, hs, ?_⟩
        · simp only [ηs, μs] at hl'
          cases hn : neg (π j) <;> cases b <;> simp [hn] at hl' ⊢ <;> exact hl'
        · rw [key _ _ (endParam_mem_bandRect _ hs), hφe]
  · refine ⟨_, hTend (π j, neg (π j)) 0 ⟨by norm_num, by norm_num⟩, ?_⟩
    show (coord (γ₀ _ _)).re < 0
    rw [hend (π j, neg (π j))]
    exact (hneg (π j)).1
  · refine ⟨_, hTend (π j, !neg (π j)) 0 ⟨by norm_num, by norm_num⟩, ?_⟩
    show 0 < (coord (γ₀ _ _)).re
    rw [hend (π j, !neg (π j))]
    exact (hneg (π j)).2
  · obtain ⟨y, hy⟩ := hconn.nonempty
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 (hU.symm.subset hy)
    have hall : Prod.fst '' T.1.1 = γ₀ k₀ '' Icc 0 1 := by
      rw [← hcomp k₀ y hk₀]
      exact Subset.antisymm (hconn.isPreconnected.subset_connectedComponentIn hy subset_rfl)
        (connectedComponentIn_subset _ _)
    have huniq : ∀ k, k = k₀ := fun k => by
      have hmem : γ₀ k 0 ∈ γ₀ k₀ '' Icc 0 1 := hall ▸ hU.subset
        (mem_iUnion.2 ⟨k, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)⟩)
      obtain ⟨t, ht, e⟩ := hmem
      exact (hA₀.eq_imp k₀ k t ht 0 (left_mem_Icc.2 zero_le_one) e).1.symm
    by_contra hm
    have hpos' := k₀.2
    exact absurd ((huniq ⟨0, by omega⟩).trans (huniq ⟨1, by omega⟩).symm)
      (by simp [Fin.ext_iff])

end Skein.MullerBigon
