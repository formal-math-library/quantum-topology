/-
Sutured manifolds on the compact sides of functions.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.Bordism.CircleParam
import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.Sutured.CollarOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide

/-!
# The sutured manifold on a side

Let `h` have a compact side `0 ≤ h` in an oriented manifold without boundary and let `s` be
transverse to the edge at its zeros there.  The side is a manifold with boundary, the zeros of
`s` on the edge are finitely many circles, and the tubes about these in the edge are annuli of a
sutured manifold without tori, which is a copy of the side.

## Main results

* `Sutured.exists_sideCopy`: the sutured manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module BordismB

noncomputable section

namespace Sutured

/-- An increasing smooth embedding of the line in `(-2, 2)` that rests on `[-1, 1]`. -/
theorem exists_shortenedLine :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ StrictMono r ∧ Topology.IsEmbedding r ∧
      (∀ t, deriv r t ≠ 0) ∧ (∀ t, |r t| < 2) ∧ ∀ t, |t| ≤ 1 → r t = t := by
  obtain ⟨r, hr, hri, hrb, hr1⟩ :=
    BordismPresentation.Handle.exists_squash ℝ (show (1 : ℝ) < 4 by norm_num)
  have hrid : ∀ t : ℝ, |t| ≤ 1 → r t = t := fun t ht => hr1 t (by rwa [Real.norm_eq_abs])
  have hrs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ r := IsLocalDiffeomorph.contMDiff hr
  refine ⟨r, hrs.contDiff, (hrs.continuous.strictMono_of_inj hri).resolve_right fun h => ?_,
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hrs.continuous hri
      (IsLocalDiffeomorph.isOpenMap hr)).isEmbedding, fun t h0 => ?_, fun t => ?_, hrid⟩
  · have h' := h (show (0 : ℝ) < 1 by norm_num)
    rw [hrid 0 (by norm_num), hrid 1 (by norm_num)] at h'
    linarith
  · have h := ((hr t).mfderivToContinuousLinearEquiv (by simp)).injective
    have h1 : fderiv ℝ r t (1 : ℝ) = 0 := by rw [fderiv_apply_one_eq_deriv]; exact h0
    refine one_ne_zero (α := ℝ) (h ?_)
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r t (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r t (0 : ℝ)
    rw [mfderiv_eq_fderiv]
    exact h1.trans (map_zero _).symm
  · have h := hrb t
    rw [Real.norm_eq_abs, sq_abs] at h
    exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h s : N → ℝ}

/-- A height with compact side agrees near the side with one whose levels between `-1` and `1`
are compact and which is negative off the side. -/
theorem exists_properHeight (hh : Canon.Chartwise.IsCompactSide h) :
    ∃ h' : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' ∧ IsCompact {y | |h' y| ≤ 1} ∧
      (∀ y, 0 ≤ h y → h' =ᶠ[𝓝 y] h) ∧ ∀ y, h y < 0 → h' y < 0 := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨L, hL, hLint⟩ := exists_compact_superset hh.isCompact
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 3) hh.isCompact.isClosed hLint
  refine ⟨fun y => χ y * h y + (1 - χ y) * (-2), ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact (χ.contMDiff.mul hh.contMDiff).add
      ((contMDiff_const.sub χ.contMDiff).mul contMDiff_const)
  · refine hL.of_isClosed_subset (isClosed_le (((χ.contMDiff.continuous.mul
      hh.contMDiff.continuous).add ((continuous_const.sub χ.contMDiff.continuous).mul
        continuous_const)).abs) continuous_const) fun y hy => by_contra fun hn => ?_
    have hy' : |χ y * h y + (1 - χ y) * (-2)| ≤ 1 := hy
    rw [hχ0 y hn] at hy'
    norm_num at hy'
  · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet (show y ∈ {x | 0 ≤ h x} from hy))] with w hw
    rw [hw]
    ring
  · obtain ⟨h0, h1⟩ := hχI y
    rcases h0.eq_or_lt with h' | h'
    · show χ y * h y + (1 - χ y) * (-2) < 0
      rw [← h']
      norm_num
    · nlinarith [mul_neg_of_pos_of_neg h' hy]

variable (o₀ : Manifold.Orientation (𝓡 3) N)

set_option maxHeartbeats 800000 in
-- one manifold and all fields of its sutured structure are built in this proof
/-- **The sutured manifold on a side.**  A compact side in an oriented manifold without boundary,
with a sign transverse to its edge where it is at most one in absolute value, has a copy that is
a sutured manifold without tori. -/
theorem exists_sideCopy (hh : Canon.Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (ht : ∀ y, h y = 0 → |s y| ≤ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, s x)) y)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (e : M → N),
      γ.IsSideCopy o₀ h s e := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  -- the side as a manifold
  let K : Set N := {y | 0 ≤ h y}
  have hregular : ∀ y, h y = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y) := fun y hy => by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y
    exact LinearMap.surjective (f := (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ))
      fun e => hh.regular y hy (ContinuousLinearMap.coe_injective e)
  have hint : ∀ y, 0 < h y → y ∈ interior K := fun y hy =>
    mem_interior.2 ⟨{x | 0 < h x}, fun x (hx : 0 < h x) => (le_of_lt hx : 0 ≤ h x),
      isOpen_lt continuous_const hh.contMDiff.continuous, hy⟩
  have hchart : ∀ x : K, ∃ c : Manifold.SubdomainChart 3 K, (x : N) ∈ c.toFlat.source := fun x => by
    rcases (show 0 ≤ h x from x.2).lt_or_eq with h' | h'
    · exact Manifold.SubdomainChart.exists_of_mem_interior (hint _ h')
    · exact (Manifold.exists_subdomainChart_superlevel (m := 2) hh.contMDiff (fun _ => Iff.rfl)
        hregular h'.symm).imp fun c hc => hc.1
  let _ := Manifold.SubdomainChart.chartedSpace hchart
  have := Manifold.SubdomainChart.isManifold hchart
  have : CompactSpace K := isCompact_iff_compactSpace.1 hh.isCompact
  let val : K → N := Subtype.val
  have hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ val := Manifold.SubdomainChart.contMDiff_val hchart
  have hvalb : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) val x) :=
    Manifold.SubdomainChart.bijective_mfderiv_val hchart
  have hbdry : ∀ x : K, x ∈ (𝓡∂ 3).boundary K ↔ h x = 0 := fun x => by
    show (𝓡∂ 3).IsBoundaryPoint x ↔ _
    rcases (show 0 ≤ h x from x.2).lt_or_eq with h' | h'
    · exact iff_of_false (fun hb => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
        (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior hchart (hint _ h')) hb) h'.ne'
    · obtain ⟨c, hcx, hc⟩ := Manifold.exists_subdomainChart_superlevel (m := 2) hh.contMDiff
        (fun _ => Iff.rfl) hregular h'.symm
      rw [Manifold.SubdomainChart.isBoundaryPoint_iff hchart c x hcx, hc _ hcx]
  let o : Manifold.Orientation (𝓡∂ 3) K := o₀.comap val (hval.of_le (by simp)) hvalb
  -- the tube about the zeros of the sign on the edge
  obtain ⟨h', hh's, hh'K, hh'e, hh'n⟩ := exists_properHeight hh
  have hzero : ∀ y, h' y = 0 ↔ h y = 0 := fun y => by
    rcases le_or_gt 0 (h y) with hy | hy
    · rw [(hh'e y hy).eq_of_nhds]
    · exact iff_of_false (hh'n y hy).ne hy.ne
  let f : Fin 2 → N → ℝ := ![h', s]
  have hf : Manifold.IsRegularZeroSet (𝓡 3) 1 f :=
    { contMDiff := fun l => by fin_cases l <;> assumption
      isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint
      finrank_eq := by simp
      surjective := fun y hy w => by
        have hy0 : h y = 0 := (hzero y).1 (hy 0)
        obtain ⟨v, hv⟩ := ht y hy0 (by rw [show s y = 0 from hy 1, abs_zero]; exact zero_le_one)
          (w 0, w 1)
        have hpart : ∀ L : ℝ × ℝ →L[ℝ] ℝ,
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => L (h x, s x)) y v = L (w 0, w 1) := fun L => by
          have hc := mfderiv_comp_apply y L.differentiableAt.mdifferentiableAt
            (((hh.contMDiff.prodMk_space hs) y).mdifferentiableAt (by simp)) v
          rw [mfderiv_eq_fderiv, L.fderiv, hv] at hc
          exact hc
        refine ⟨v, fun l => ?_⟩
        fin_cases l
        · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' y v = w 0
          rw [(hh'e y hy0.ge).mfderiv_eq]
          exact hpart (ContinuousLinearMap.fst ℝ ℝ ℝ)
        · exact hpart (ContinuousLinearMap.snd ℝ ℝ ℝ) }
  have hfK : IsCompact {y | ∀ l, |f l y| ≤ 1} := by
    refine hh'K.of_isClosed_subset ?_ fun y hy => hy 0
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le (hf.contMDiff l).continuous.abs continuous_const
  let _ := hf.chartedSpace
  have := hf.isManifold
  obtain ⟨η, T, hη, hη1, hT, hT0, hTd, hTi, hTim, hTf⟩ :=
    hf.exists_tube one_pos hfK fun x _ => BoundarylessManifold.isInteriorPoint
  have hZc : IsCompact (Manifold.zeroSet f) :=
    hfK.of_isClosed_subset hf.isClosed fun x hx l => by rw [hx l, abs_zero]; exact zero_le_one
  have : CompactSpace (Manifold.zeroSet f) := isCompact_iff_compactSpace.1 hZc
  have : LocallyConnectedSpace (Manifold.zeroSet f) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) (Manifold.zeroSet f)
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨R, -⟩ := Manifold.Orientation.exists_preservesAt_cube_prod o₀
    (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 2 → ℝ) (finBasis ℝ (Fin 2 → ℝ)).orientation) hη hTd
  let Z : ClosedOrientedManifold 1 := { carrier := Manifold.zeroSet f, orientation := R }
  have : Finite (ConnectedComponents Z.carrier) :=
    finite_of_compact_of_discrete (X := ConnectedComponents (Manifold.zeroSet f))
  obtain ⟨n, ⟨eC⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents Z.carrier)
  choose φ hφ using fun k : Fin n => ClosedOrientedManifold.exists_isParam Z (eC.symm k)
  -- the collars
  obtain ⟨r, hr, hrm, hre, hrd, hrb, hr1⟩ := exists_shortenedLine
  let δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  let u : ℝ → Fin 2 → ℝ := fun t => ![0, δ * r t]
  have hu : ∀ t l, |u t l| < η := fun t l => by
    fin_cases l
    · show |(0 : ℝ)| < η
      rw [abs_zero]
      exact hη
    · show |δ * r t| < η
      rw [abs_mul, abs_of_pos hδ]
      calc δ * |r t| < δ * 2 := mul_lt_mul_of_pos_left (hrb t) hδ
        _ = η := by ring
  let G : Fin n → Circle × ℝ → N := fun k p => T (u p.2, φ k p.1)
  have hGh : ∀ k p, h (G k p) = 0 := fun k p => (hzero _).1 (hTf (u p.2, φ k p.1) (hu p.2) 0)
  have hGs : ∀ k p, s (G k p) = δ * r p.2 := fun k p => hTf (u p.2, φ k p.1) (hu p.2) 1
  let c : Fin n → Circle × ℝ → K := fun k p => ⟨G k p, (hGh k p).ge⟩
  have hu_smooth : ContDiff ℝ ∞ u := contDiff_pi.2 fun l => by
    fin_cases l
    exacts [contDiff_const, contDiff_const.mul hr]
  have hφs : ∀ k, ContMDiff (𝓡 1) (𝓡 1) ∞ (φ k) := fun k => (hφ k).isLocalDiffeomorph.contMDiff
  have hG : ∀ k, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (G k) := fun k =>
    hT.comp ((hu_smooth.contMDiff.comp contMDiff_snd).prodMk ((hφs k).comp contMDiff_fst))
  have hc : ∀ k, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (c k) := fun k p =>
    Manifold.SubdomainChart.contMDiffWithinAt_of_comp_val hchart (hG k p)
  have hcb : ∀ k p, c k p ∈ (𝓡∂ 3).boundary K := fun k p => (hbdry _).2 (hGh k p)
  have hcurve : ∀ k (L : ℝ → Circle × ℝ) (a : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) L a →
      mfderiv (𝓡∂ 3) (𝓡 3) val (c k (L a)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (c k ∘ L) a (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (G k ∘ L) a (1 : ℝ) := fun k L a hL => by
    have hcL : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (c k ∘ L) a :=
      ((hc k _).mdifferentiableAt (by simp)).comp a hL
    exact (mfderiv_comp_apply a ((hval (c k (L a))).mdifferentiableAt (by simp)) hcL
      (1 : ℝ)).symm
  have hli : ∀ k (z : Circle) (t a b : ℝ),
      a • (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun x : ℝ => c k (z * Circle.exp x, t)) 0 (1 : ℝ)) +
        b • (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun x : ℝ => c k (z, x)) t (1 : ℝ)) = 0 →
      a = 0 ∧ b = 0 := by
    intro k z t a b hab
    let A : Circle × ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun p =>
      mfderiv (𝓡∂ 3) (𝓡 3) val (c k p)
    let D : (Fin 2 → ℝ) × Manifold.zeroSet f →
        (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun q =>
      mfderiv (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) (𝓡 3) T q
    let Vz : EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun x : ℝ => c k (z * Circle.exp x, t)) 0 (1 : ℝ)
    let Vt : EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun x : ℝ => c k (z, x)) t (1 : ℝ)
    let ξ : EuclideanSpace ℝ (Fin 1) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun x : ℝ => φ k (z * Circle.exp x)) 0 (1 : ℝ)
    have hzc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun x : ℝ => z * Circle.exp x) 0 :=
      ((contMDiff_const.mul (contMDiff_circleExp (m := ∞))) 0).mdifferentiableAt (by simp)
    have hξ : ξ ≠ 0 := by
      intro h0
      have hd := mfderiv_comp_apply (0 : ℝ) ((hφs k _).mdifferentiableAt (by simp)) hzc (1 : ℝ)
      have hw : (show EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun x : ℝ => z * Circle.exp x) 0 (1 : ℝ)) ≠ 0 := by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        rw [show (fun x : ℝ => Circle.exp θ * Circle.exp x) =
          fun x : ℝ => Circle.exp θ * Circle.exp (1 * x) from funext fun x => by rw [one_mul]]
        exact (Manifold.mfderiv_circleExp_mul_circleExp θ 1).trans_ne
          (by rw [one_smul]; exact Manifold.circleExpVelocity_ne_zero θ)
      exact hw (((hφ k).isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (n := ∞) (by simp)
        |>.injective ((hd.symm.trans h0).trans (map_zero _).symm))
    have hphi : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun x : ℝ => φ k (z * Circle.exp x)) 0 :=
      ((hφs k _).mdifferentiableAt (by simp)).comp (0 : ℝ) hzc
    have hTm : ∀ q, MDifferentiableAt (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) (𝓡 3) T q := fun q =>
      (hT q).mdifferentiableAt (by simp)
    have hVz : A (z, t) Vz = D (u t, φ k z) (0, ξ) := by
      have h1 := hcurve k (fun x : ℝ => (z * Circle.exp x, t)) 0
        (hzc.prodMk mdifferentiableAt_const)
      have h2 := mfderiv_comp_apply (0 : ℝ) (g := T)
        (f := fun x : ℝ => (u t, φ k (z * Circle.exp x)))
        (hTm _) (mdifferentiableAt_const.prodMk hphi) (1 : ℝ)
      rw [mfderiv_prodMk mdifferentiableAt_const hphi, mfderiv_const] at h2
      have hp : z * Circle.exp 0 = z := by rw [Circle.exp_zero, mul_one]
      have h3 : A (z * Circle.exp 0, t) Vz = D (u t, φ k (z * Circle.exp 0)) (0, ξ) := h1.trans h2
      rwa [hp] at h3
    have hut : HasDerivAt u ![0, δ * deriv r t] t := hasDerivAt_pi.2 fun l => by
      fin_cases l
      exacts [hasDerivAt_const _ _,
        (((hr.differentiable (by simp)) t).hasDerivAt).const_mul δ]
    have hVt : A (z, t) Vt = D (u t, φ k z) (![0, δ * deriv r t], 0) := by
      have h1 := hcurve k (fun x : ℝ => (z, x)) t
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      have hud : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) u t :=
        hut.differentiableAt.mdifferentiableAt
      have h2 := mfderiv_comp_apply t (g := T) (f := fun x : ℝ => (u x, φ k z))
        (hTm _) (hud.prodMk mdifferentiableAt_const) (1 : ℝ)
      rw [mfderiv_prodMk hud mdifferentiableAt_const, mfderiv_const, mfderiv_eq_fderiv,
        hut.hasFDerivAt.fderiv] at h2
      refine h1.trans (h2.trans (congrArg (D (u t, φ k z)) (Prod.ext ?_ rfl)))
      exact one_smul ℝ _
    have hDi : Injective (D (u t, φ k z)) :=
      ((hTd (u t, φ k z) (hu t)).mfderivToContinuousLinearEquiv (by simp)).injective
    have key : a • A (z, t) Vz + b • A (z, t) Vt = 0 := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact (congrArg (A (z, t)) hab).trans (map_zero _)
    rw [hVz, hVt, ← map_smul, ← map_smul, ← map_add, ← map_zero (D (u t, φ k z))] at key
    obtain ⟨k1, k2⟩ := Prod.ext_iff.1 (hDi key)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, zero_add,
      add_zero, Prod.fst_zero, Prod.snd_zero] at k1 k2
    refine ⟨(smul_eq_zero.1 k2).resolve_right hξ,
      (smul_eq_zero.1 (congrFun k1 1)).resolve_right ?_⟩
    show δ * deriv r t ≠ 0
    exact mul_ne_zero hδ.ne' (hrd t)
  have hsense : ∀ k, ∃ σ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle, ∀ (z : Circle) (t : ℝ)
      (ν : TangentSpace (𝓡∂ 3) (c k (σ z, t))),
      Manifold.IsOutwardPointing (𝓡∂ 3) (c k (σ z, t)) ν → IsPositiveFrame o (c k (σ z, t))
        ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun x : ℝ => c k (σ (z * Circle.exp x), t)) 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun x : ℝ => c k (σ z, x)) t (1 : ℝ)] := fun k => by
    rcases forall_isPositiveFrame_collar_or_inv o (hc k) (hcb k) (hli k) with h1 | h1
    · exact ⟨Diffeomorph.refl (𝓡 1) Circle ∞, h1⟩
    · exact ⟨⟨Equiv.inv Circle, contMDiff_inv (𝓡 1) ∞, contMDiff_inv (𝓡 1) ∞⟩, h1⟩
  choose σ hσ using hsense
  have hbox : IsOpen {q : (Fin 2 → ℝ) × Manifold.zeroSet f | ∀ l, |q.1 l| < η} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt ((continuous_apply l).comp continuous_fst).abs continuous_const
  have hTe : Topology.IsOpenEmbedding
      (fun q : {q : (Fin 2 → ℝ) × Manifold.zeroSet f | ∀ l, |q.1 l| < η} => T q) := by
    refine .of_continuous_injective_isOpenMap (hT.continuous.comp continuous_subtype_val)
      hTi.injective fun U hU => ?_
    rw [show (fun q : {q : (Fin 2 → ℝ) × Manifold.zeroSet f | ∀ l, |q.1 l| < η} => T q) '' U =
      T '' (Subtype.val '' U) from (image_image T Subtype.val U).symm]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨Φ, hΦq, hΦ⟩ := hTd q q.2
    have heq : T =ᶠ[𝓝 (q : (Fin 2 → ℝ) × Manifold.zeroSet f)] Φ :=
      eventually_of_mem (Φ.open_source.mem_nhds hΦq) hΦ
    have hmap : map T (𝓝 (q : (Fin 2 → ℝ) × Manifold.zeroSet f)) = 𝓝 (T q) := by
      rw [map_congr heq, heq.eq_of_nhds]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦq
    rw [← hmap]
    exact image_mem_map ((hbox.isOpenMap_subtype_val U hU).mem_nhds ⟨q, hq, rfl⟩)
  let coll : Fin n → Circle × ℝ → K := fun k p => c k (σ k p.1, p.2)
  have hemb : ∀ k, Topology.IsEmbedding (coll k) := fun k => by
    have hue : Topology.IsEmbedding u :=
      Topology.IsEmbedding.of_comp hu_smooth.continuous (continuous_apply (1 : Fin 2))
        (((Homeomorph.mulLeft₀ δ hδ.ne').isEmbedding).comp hre)
    have hφe : Topology.IsEmbedding fun z => φ k (σ k z) :=
      ((φ k).continuous.isClosedEmbedding (hφ k).injective).isEmbedding.comp
        (σ k).toHomeomorph.isEmbedding
    have hj : Topology.IsEmbedding fun p : Circle × ℝ =>
        (⟨(u p.2, φ k (σ k p.1)), hu p.2⟩ :
          {q : (Fin 2 → ℝ) × Manifold.zeroSet f | ∀ l, |q.1 l| < η}) :=
      ((hue.prodMap hφe).comp (Homeomorph.prodComm Circle ℝ).isEmbedding).codRestrict
        {q : (Fin 2 → ℝ) × Manifold.zeroSet f | ∀ l, |q.1 l| < η} fun p => hu p.2
    exact Topology.IsEmbedding.of_comp
      ((hc k).continuous.comp ((σ k).continuous.prodMap continuous_id)) continuous_subtype_val
      (hTe.isEmbedding.comp hj)
  have hdisj : Pairwise fun k k' => Disjoint (range (coll k)) (range (coll k')) :=
      fun k k' hne => by
    refine Set.disjoint_iff_forall_ne.2 ?_
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ he
    have h1 := hTi (x₁ := (u p.2, φ k (σ k p.1))) (hu p.2)
      (x₂ := (u p'.2, φ k' (σ k' p'.1))) (hu p'.2) (congrArg Subtype.val he)
    have h2 : φ k (σ k p.1) = φ k' (σ k' p'.1) := (Prod.mk.inj h1).2
    exact hne (eC.symm.injective (((hφ k).eq_mk _).trans ((congrArg _ h2).trans
      ((hφ k').eq_mk _).symm)))
  let γ : SuturedManifold o :=
    { numAnnuli := n
      collar := fun k => ⟨coll k, (hc k).comp
        (((σ k).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)⟩
      collar_isEmbedding := hemb
      collar_subset := fun k => range_subset_iff.2 fun p => hcb k _
      collar_disjoint := hdisj
      tori := ∅
      rPlus := {x | h x = 0 ∧ δ ≤ s x}
      rMinus := {x | h x = 0 ∧ s x ≤ -δ}
      isClosed_tori := isClosed_empty
      isClosed_rPlus := (isClosed_eq (hh.contMDiff.continuous.comp continuous_subtype_val)
        continuous_const).inter (isClosed_le continuous_const
          (hs.continuous.comp continuous_subtype_val))
      isClosed_rMinus := (isClosed_eq (hh.contMDiff.continuous.comp continuous_subtype_val)
        continuous_const).inter (isClosed_le (hs.continuous.comp continuous_subtype_val)
          continuous_const)
      disjoint_rPlus_rMinus := disjoint_left.2 fun x hp hm => by linarith [hp.2, hm.2]
      disjoint_tori := disjoint_empty _ |>.symm
      disjoint_tori_collar := fun k => disjoint_empty _ |>.symm
      tori_torus := fun x hx => hx.elim
      boundary_eq := ?_
      mem_rPlus_iff := fun k p => ?_
      mem_rMinus_iff := fun k p => ?_
      positive := fun k z t ν hν => hσ k z t ν hν }
  case refine_1 =>
    ext x
    simp only [union_empty]
    refine ⟨fun hx => ?_, ?_⟩
    · have hx0 := (hbdry x).1 hx
      rcases le_or_gt δ (s x) with h1 | h1
      · exact Or.inl (Or.inl ⟨hx0, h1⟩)
      rcases le_or_gt (s x) (-δ) with h2 | h2
      · exact Or.inl (Or.inr ⟨hx0, h2⟩)
      have hxη : ∀ l, |f l x| < η := fun l => by
        fin_cases l
        · show |h' x| < η
          rw [(hzero _).2 hx0, abs_zero]
          exact hη
        · show |s x| < η
          exact (abs_lt.2 ⟨h2, h1⟩).trans (half_lt_self hη)
      obtain ⟨⟨v, w⟩, hq, hqx⟩ := hTim.superset (show (x : N) ∈ {y | ∀ l, |f l y| < η} from hxη)
      obtain ⟨θ, hθ⟩ : w ∈ range (φ (eC (ConnectedComponents.mk w))) := by
        rw [(hφ _).range_eq]
        exact (eC.symm_apply_apply _).symm
      refine Or.inr (mem_iUnion.2 ⟨eC (ConnectedComponents.mk w),
        ((σ (eC (ConnectedComponents.mk w))).symm θ, s x / δ), ⟨?_, ?_⟩, Subtype.ext ?_⟩)
      · rw [lt_div_iff₀ hδ]
        linarith
      · rw [div_lt_one hδ]
        exact h1
      show T (u (s x / δ), φ (eC (ConnectedComponents.mk w))
        (σ (eC (ConnectedComponents.mk w)) ((σ (eC (ConnectedComponents.mk w))).symm θ))) = x
      rw [(σ _).apply_symm_apply, hθ]
      refine (congrArg (fun v' => T (v', w)) ?_).trans hqx
      have hv0 : h' x = v 0 := hqx ▸ hTf (v, w) hq 0
      have hv1 : s x = v 1 := hqx ▸ hTf (v, w) hq 1
      funext l
      fin_cases l
      · show (0 : ℝ) = v 0
        rw [← hv0, (hzero _).2 hx0]
      · show δ * r (s x / δ) = v 1
        rw [hr1 _ (by rw [abs_div, abs_of_pos hδ, div_le_one hδ]; exact (abs_lt.2 ⟨h2, h1⟩).le),
          mul_div_cancel₀ _ hδ.ne', hv1]
    · rintro ((hx | hx) | hx)
      · exact (hbdry x).2 hx.1
      · exact (hbdry x).2 hx.1
      · obtain ⟨k, p, -, rfl⟩ := mem_iUnion.1 hx
        exact hcb k _
  case refine_2 =>
    show h (G k (σ k p.1, p.2)) = 0 ∧ δ ≤ s (G k (σ k p.1, p.2)) ↔ _
    rw [and_iff_right (hGh _ _), hGs, le_mul_iff_one_le_right hδ]
    conv_lhs => rw [← hr1 1 (by norm_num)]
    exact hrm.le_iff_le
  case refine_3 =>
    show h (G k (σ k p.1, p.2)) = 0 ∧ s (G k (σ k p.1, p.2)) ≤ -δ ↔ _
    rw [and_iff_right (hGh _ _), hGs, ← mul_neg_one δ, mul_le_mul_iff_right₀ hδ]
    conv_lhs => rw [← hr1 (-1) (by norm_num)]
    exact hrm.le_iff_le
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, γ, val,
    { contMDiff := hval
      injective_mfderiv := fun x => (hvalb x).1
      isEmbedding := Topology.IsEmbedding.subtypeVal
      range_eq := Subtype.range_val
      image_boundary := by
        ext y
        exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hbdry x).1 hx,
          fun hy => ⟨⟨y, (show h y = 0 from hy).ge⟩, (hbdry _).2 hy, rfl⟩⟩
      preservesAt := fun x _ => Manifold.Orientation.preserves_comap o₀ val _ hvalb x
      tori_eq := rfl
      exists_width := ⟨δ, ⟨hδ, by show η / 2 ≤ 1; linarith⟩,
        fun k z t ht' => by
          show s (G k (σ k z, t)) = δ * t
          rw [hGs, hr1 t (abs_le.2 ht')],
        fun x hx => hx.2, fun x hx => hx.2⟩ }⟩

end Sutured

end
