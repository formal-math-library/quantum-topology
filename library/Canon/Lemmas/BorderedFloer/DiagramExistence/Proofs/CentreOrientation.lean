/-
A parametrisation of the start which preserves orientation is positive at the centre.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.BoundarySign
import Canon.Lemmas.BorderedFloer.DiagramExistence.IsotopySign
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.LandedDisc
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer
import Canon.Lemmas.Manifold.OutwardOfNegative

/-!
# The orientation at the centre

Through the collar a parametrisation of the start of a bordism with empty end parametrises the
boundary.  Whether it preserves the boundary orientation is not changed by an isotopy of the
start; and when it does and is regular at the centre, the conjugated coordinates at the centre,
pushed up the collar, follow the field to a positive frame.

## Main results

* `BordismB.exists_homeomorph_boundary`: the start is the boundary.
* `BorderedFloer.preservesBoundaryOrientation_isotopy_iff`: an isotopy keeps orientation.
* `BorderedFloer.isPositiveFrame_inCollar_iff`: positivity does not depend on the height.
* `BorderedFloer.IsMiddleFlow.isPositiveFrame_centre`: positivity at the centre.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric Module

noncomputable section

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace BordismB

variable {M N : BordismB.ClosedOrientedManifold 2} (W : BordismB M N)

/-- The start of a bordism with empty end is its boundary. -/
theorem exists_homeomorph_boundary [IsEmpty N.carrier] :
    ∃ β : M.carrier ≃ₜ (𝓡∂ 3).boundary W.carrier,
      ∀ x, (β x : W.carrier) = W.inCollar (Manifold.halfLineMk 0, x) := by
  have hr : range (fun x => W.inCollar (Manifold.halfLineMk 0, x)) =
      (𝓡∂ 3).boundary W.carrier := by
    rw [show (𝓡∂ 3).boundary W.carrier = _ from W.boundary_eq]
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact .inl ⟨(Manifold.halfLineMk 0, x), by simp [Manifold.halfLineMk], rfl⟩
    · rintro (⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, x⟩, -⟩)
      · refine ⟨x, congrArg (fun u => W.inCollar (u, x)) ?_⟩
        refine Subtype.ext (PiLp.ext fun i => ?_)
        rw [Subsingleton.elim i 0]
        simpa [Manifold.halfLineMk] using (show t.1 0 = 0 from ht).symm
      · exact isEmptyElim x
  have hi : Injective (fun x => W.inCollar (Manifold.halfLineMk 0, x)) := fun x y h =>
    (Prod.ext_iff.1 (W.injective_inCollar h)).2
  have hc : Continuous (fun x => W.inCollar (Manifold.halfLineMk 0, x)) :=
    W.continuous_inCollar.comp (continuous_const.prodMk continuous_id)
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr),
    fun x => rfl⟩

end BordismB

namespace BorderedFloer

open Canon

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N}

/-- **An isotopy of the start keeps the orientation of a parametrisation.** -/
theorem preservesBoundaryOrientation_isotopy_iff [IsEmpty N.carrier]
    (ψ : Z.Surface ≃ₜ M.carrier) (G : unitInterval → M.carrier ≃ₜ M.carrier)
    (hG : Continuous fun p : unitInterval × M.carrier => G p.1 p.2) (s t : unitInterval) :
    PreservesBoundaryOrientation Z W.orientation
        (fun x => W.inCollar (Manifold.halfLineMk 0, G s (ψ x))) ↔
      PreservesBoundaryOrientation Z W.orientation
        (fun x => W.inCollar (Manifold.halfLineMk 0, G t (ψ x))) := by
  let cs : ChartedSpace E2 ((𝓡∂ 3).boundary W.carrier) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 W.carrier
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 W.carrier
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary W.carrier) :=
    Manifold.BoundaryChart.isManifold_boundary 3 W.carrier
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs W.orientation
  obtain ⟨β, hβ⟩ := W.exists_homeomorph_boundary
  set T : unitInterval → (𝓡∂ 3).boundary W.carrier ≃ₜ (𝓡∂ 3).boundary W.carrier :=
    fun u => β.symm.trans ((G u).trans β)
  set φ : ℂ → (𝓡∂ 3).boundary W.carrier := fun w => β (ψ (Z.planePoint w))
  have hiff : ∀ u, PreservesBoundaryOrientation Z W.orientation
      (fun x => W.inCollar (Manifold.halfLineMk 0, G u (ψ x))) ↔
      Surface.PreservesOrientationAt oB (T u ∘ φ) 0 := fun u => by
    have h := preservesBoundaryOrientation_iff hcs hoB ((ψ.trans (G u)).trans β)
    simp only [Homeomorph.trans_apply, hβ] at h
    rw [h]
    simp [T, φ, comp_def]
  rw [hiff, hiff]
  refine Surface.preservesOrientationAt_comp_isotopy_iff finrank_euclideanSpace_fin isOpen_ball
    (β.continuous.comp_continuousOn (ψ.continuous.comp_continuousOn
      (Z.continuousOn_planePoint.mono ball_subset_closedBall)))
    (fun a ha b hb e => Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 ha) (mem_ball_zero_iff.1 hb).le
      (ψ.injective (β.injective e)))
    (mem_ball_self one_pos) ?_ s t
  exact β.continuous.comp (hG.comp (continuous_fst.prodMk (β.symm.continuous.comp continuous_snd)))

/-- The differential of the collar on the inward direction and on a vector of the start. -/
private abbrev collarDiff (W : BordismB M N) (p : EuclideanHalfSpace 1 × M.carrier) :
    E1 × E2 →L[ℝ] E3 :=
  mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar p

/-- Whether the inward direction and two vectors of the start give a positive frame does not
depend on the height in the collar. -/
theorem isPositiveFrame_inCollar_iff (t t' : EuclideanHalfSpace 1) (x : M.carrier) (a a' : E2) :
    Sutured.IsPositiveFrame W.orientation (W.inCollar (t, x))
        (![collarDiff W (t, x) (EuclideanSpace.single 0 1, 0), collarDiff W (t, x) (0, a),
          collarDiff W (t, x) (0, a')] : Fin 3 → E3) ↔
      Sutured.IsPositiveFrame W.orientation (W.inCollar (t', x))
        (![collarDiff W (t', x) (EuclideanSpace.single 0 1, 0), collarDiff W (t', x) (0, a),
          collarDiff W (t', x) (0, a')] : Fin 3 → E3) := by
  have : Nonempty (Fin (finrank ℝ E2)) := ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
  set b : Basis (Fin (finrank ℝ E2)) ℝ E2 :=
    (finBasis ℝ E2).adjustToOrientation (M.orientation.toFun x)
  have hb : b.orientation = M.orientation.toFun x := Basis.orientation_adjustToOrientation _ _
  set i₀ : Fin (finrank ℝ E2) := ⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩
  set i₁ : Fin (finrank ℝ E2) := ⟨1, by rw [finrank_euclideanSpace_fin]; norm_num⟩
  have hexp : ∀ c : E2, c = b.repr c i₀ • b i₀ + b.repr c i₁ • b i₁ := fun c => by
    conv_lhs => rw [← b.sum_repr c]
    rw [← (finCongr finrank_euclideanSpace_fin.symm).sum_comp, Fin.sum_univ_two]
    rfl
  have hpos : ∀ u, Sutured.IsPositiveFrame W.orientation (W.inCollar (u, x))
      (![collarDiff W (u, x) (EuclideanSpace.single 0 1, 0), collarDiff W (u, x) (0, b i₀),
        collarDiff W (u, x) (0, b i₁)] : Fin 3 → E3) := fun u => by
    obtain ⟨B, hn, hB, hB0, hBs⟩ :=
      Manifold.Orientation.exists_basis_halfLine_prod M.orientation u x b hb
    obtain ⟨A, hA, hAo⟩ := W.preserves_inCollar (u, x)
    refine ⟨(B.map A).reindex (finCongr A.finrank_eq), fun i => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast finrank_euclideanSpace_fin.symm j = i :=
        ⟨Fin.cast finrank_euclideanSpace_fin i, Fin.ext rfl⟩
      rw [Basis.reindex_apply, Basis.map_apply, hA]
      fin_cases j
      · exact congrArg (collarDiff W (u, x)) ((congrArg B (Fin.ext rfl)).trans hB0)
      · exact congrArg (collarDiff W (u, x)) ((congrArg B (Fin.ext rfl)).trans (hBs i₀))
      · exact congrArg (collarDiff W (u, x)) ((congrArg B (Fin.ext rfl)).trans (hBs i₁))
    · rw [← hAo, ← hB, Basis.orientation_reindex, Basis.orientation_map]
      rfl
  have hcomb : ∀ u, Sutured.IsPositiveFrame W.orientation (W.inCollar (u, x))
      (![collarDiff W (u, x) (EuclideanSpace.single 0 1, 0), collarDiff W (u, x) (0, a),
        collarDiff W (u, x) (0, a')] : Fin 3 → E3) ↔
      0 < b.repr a i₀ * b.repr a' i₁ - b.repr a i₁ * b.repr a' i₀ := fun u => by
    have hlin : ∀ c, collarDiff W (u, x) (0, c) = b.repr c i₀ • collarDiff W (u, x) (0, b i₀) +
        b.repr c i₁ • collarDiff W (u, x) (0, b i₁) := fun c => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, ← hexp]
    rw [hlin a, hlin a']
    exact Sutured.isPositiveFrame_combine_iff (hpos u)
  rw [hcomb t, hcomb t']

variable [IsEmpty N.carrier] {f : W.carrier → ℝ}
  {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ} {top : W.carrier}
  {Θ : ℝ → W.carrier → W.carrier}

/-- **Positivity at the centre**: over an orientation preserving parametrisation which is regular
at the centre, the field and the conjugated coordinates are a positive frame in the collar. -/
theorem IsMiddleFlow.isPositiveFrame_centre (F : IsMiddleFlow W f v δ low high top c v' Θ)
    (ψ : Z.Surface ≃ₜ M.carrier)
    (hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) 0)
    (hor : PreservesBoundaryOrientation Z W.orientation
      (fun x => W.inCollar (Manifold.halfLineMk 0, ψ x))) :
    Sutured.IsPositiveFrame W.orientation (landedPoint W f δ c Θ ψ (δ / 2, 0))
      ![v (landedPoint W f δ c Θ ψ (δ / 2, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (δ / 2, 0) ((0 : ℝ), (1 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (δ / 2, 0)
          ((0 : ℝ), Complex.I)] := by
  have hδ := F.height.pos
  let cs : ChartedSpace E2 ((𝓡∂ 3).boundary W.carrier) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 W.carrier
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 W.carrier
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary W.carrier) :=
    Manifold.BoundaryChart.isManifold_boundary 3 W.carrier
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs W.orientation
  obtain ⟨β, hβ⟩ := W.exists_homeomorph_boundary
  set q : ℂ → M.carrier := fun z => ψ (Z.planePoint z)
  set g : ℂ → (𝓡∂ 3).boundary W.carrier := fun z => β (q z)
  have hsign : Surface.PreservesOrientationAt oB g 0 := by
    refine (preservesBoundaryOrientation_iff hcs hoB (ψ.trans β)).1 ?_
    simpa only [Homeomorph.trans_apply, hβ] using hor
  set x := q 0
  set D : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) q 0
  have hDb : Bijective D := (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hC : ∀ p, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar p := fun p =>
    (W.isLocalDiffeomorph_inCollar.contMDiff p).mdifferentiableAt (by simp)
  have hslice : ∀ t, HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z => W.inCollar (t, q z)) 0
      ((collarDiff W (t, x)).comp ((0 : ℂ →L[ℝ] E1).prod D)) := fun t =>
    (hC (t, x)).hasMFDerivAt.comp 0 ((hasMFDerivAt_const (I' := 𝓡∂ 1) t 0).prodMk
      (hd.mdifferentiableAt (by simp)).hasMFDerivAt)
  -- at the bottom
  have hgs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g 0 := by
    refine (Manifold.contMDiffWithinAt_boundary_iff (m := 2) hcs).2 ?_
    simp only [g, hβ]
    exact (W.isLocalDiffeomorph_inCollar.contMDiff _).comp 0
      (contMDiffAt_const.prodMk hd.contMDiffAt)
  have hgd : ∀ w, (Manifold.BoundaryStatement.insertZero 3 (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g 0 w :
      E2) : E3) =
      collarDiff W (Manifold.halfLineMk 0, x) (0, D w) := fun w => by
    refine (Manifold.BoundaryChart.mfderiv_subtypeVal (n := 3) cs hcs (g 0) _).symm.trans ?_
    have hval : MDifferentiableAt (𝓡 2) (𝓡∂ 3)
        (Subtype.val : (𝓡∂ 3).boundary W.carrier → W.carrier) (g 0) :=
      ((Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs) _).mdifferentiableAt (by simp)
    have h1 := hval.hasMFDerivAt.comp 0 (hgs.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : (Subtype.val ∘ g) = fun z => W.inCollar (Manifold.halfLineMk 0, q z) :=
      funext fun z => hβ _
    rw [h2] at h1
    exact DFunLike.congr_fun (h1.mfderiv.symm.trans (hslice _).mfderiv) w
  have hCi : Injective (collarDiff W (Manifold.halfLineMk 0, x)) :=
    ((W.isLocalDiffeomorph_inCollar _).mfderivToContinuousLinearEquiv (by simp)).injective
  have hgb : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g 0) := by
    let G : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g 0
    have hi : Injective G := fun w w' e => hDb.1
      (congrArg Prod.snd (hCi ((hgd w).symm.trans
        ((congrArg (fun r : E2 => (Manifold.BoundaryStatement.insertZero 3 r : E3)) e).trans
          (hgd w')))))
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (G : ℂ →ₗ[ℝ] E2)) (by simp [Complex.finrank_real_complex])).1 hi⟩
  have hpt : ∀ t : EuclideanHalfSpace 1, t.1 0 < δ → f (W.inCollar (t, x)) = t.1 0 := fun t ht =>
    F.height.inCollar _ ht
  set u : E3 := collarDiff W (Manifold.halfLineMk 0, x) (EuclideanSpace.single 0 1, 0)
  have h00 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hu : 0 < u 0 := by
    set p := W.inCollar (Manifold.halfLineMk 0, x)
    have hfp : f p = 0 := (hpt _ (h00.trans_lt hδ)).trans h00
    have hb : (𝓡∂ 3).IsBoundaryPoint p := (F.height.isBoundaryPoint_iff p).2 hfp
    have hfd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f p :=
      F.height.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hmin : ∀ y, f p ≤ f y := fun y => by
      rw [hfp]
      rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint y with hy | hy
      · exact ((F.height.isInteriorPoint_iff y).1 hy).le
      · exact ((F.height.isBoundaryPoint_iff y).1 hy).ge
    have hone : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p u) = 1 := by
      refine Manifold.mfderiv_apply_mfderiv_collar (J := 𝓡 2) (κ := 0) (hC _) hfd ?_
      filter_upwards [(isOpen_Iio.preimage
        (f := fun r : EuclideanHalfSpace 1 × M.carrier => r.1.1 0) (by fun_prop)).mem_nhds
          (show (Manifold.halfLineMk 0).1 0 < δ from h00.trans_lt hδ)] with r hr
      rw [zero_add, one_mul, F.height.inCollar r hr]
      rfl
    have hout : Manifold.IsOutwardPointing (𝓡∂ 3) p (-u) := by
      let L : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p
      have hL : L u = 1 := hone
      refine (Manifold.isOutwardPointing_iff_mfderiv_neg hb hfd hmin (fun h0 => ?_) (-u)).2 ?_
      · have : L = 0 := h0
        rw [this] at hL
        simp at hL
      · show L (-u) < 0
        rw [map_neg, hL]
        norm_num
    have h3 := ((Manifold.isOutwardPointing_iff_apply_zero_neg p (-u)).1 hout).2
    simpa using h3
  have hbottom : Sutured.IsPositiveFrame W.orientation (W.inCollar (Manifold.halfLineMk 0, x))
      (![u, collarDiff W (Manifold.halfLineMk 0, x) (0, D Complex.I),
        collarDiff W (Manifold.halfLineMk 0, x) (0, D 1)] : Fin 3 → E3) := by
    have h := isPositiveFrame_of_preservesOrientationAt hcs hoB hsign
      (hgs.mdifferentiableAt (by simp)) hgb hu
    rw [← hβ x]
    exact (congrArg₂ (fun r r' : E3 => Sutured.IsPositiveFrame W.orientation _
      (![u, r, r'] : Fin 3 → E3)) (hgd Complex.I) (hgd (1 : ℂ))).mp h
  -- up the collar
  set t := Manifold.halfLineMk (δ / 2)
  have ht : t.1 0 = δ / 2 := Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  have h2 := (isPositiveFrame_inCollar_iff (Manifold.halfLineMk 0) t x _ _).1 hbottom
  have hflip : Sutured.IsPositiveFrame W.orientation (W.inCollar (t, x))
      (![collarDiff W (t, x) (EuclideanSpace.single 0 1, 0), collarDiff W (t, x) (0, D 1),
        collarDiff W (t, x) (0, D (-Complex.I))] : Fin 3 → E3) := by
    have hswap : ∀ (p : W.carrier) (u X Y : E3),
        Sutured.IsPositiveFrame W.orientation p (![u, X, Y] : Fin 3 → E3) →
          Sutured.IsPositiveFrame W.orientation p (![u, Y, -X] : Fin 3 → E3) := fun p u X Y h => by
      have e : Sutured.spaceDet ![u, Y, -X] = Sutured.spaceDet ![u, X, Y] := by
        simp [Sutured.spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
        ring
      exact (Sutured.isPositiveFrame_iff_det _ _).2
        (lt_of_lt_of_eq ((Sutured.isPositiveFrame_iff_det _ _).1 h) (congrArg _ e.symm))
    rw [map_neg, show ((0 : E1), -D Complex.I) = -((0 : E1), D Complex.I) by simp, map_neg]
    exact hswap _ _ _ _ h2

  -- the differential of the conjugated coordinates
  set P := landedPoint W f δ c Θ ψ
  have hpoint : ∀ z, P (δ / 2, z) = W.inCollar (t, q (conj z)) := fun z => by
    simp only [P, landedPoint, column, if_pos (show δ / 2 < δ by linarith), q, t]
  have hPd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0) := by
    have hdom : (δ / 2, q (conj (0 : ℂ))) ∈ columnDomain W f δ low high Θ :=
      .inl ⟨by linarith, by linarith [F.height.lt_low]⟩
    have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ Prod.fst ((δ / 2, 0) : ℝ × ℂ) :=
      contDiff_fst.contMDiff _
    have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℝ × ℂ => conj y.2) (δ / 2, 0) :=
      (Complex.conjCLE.contDiff.comp contDiff_snd).contMDiff _
    have hqs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ q (conj (0 : ℂ)) := by
      rw [map_zero]
      exact hd.contMDiffAt
    exact ((F.contMDiffAt_column hdom (show 0 < δ / 2 by linarith)).comp
      (f := fun y : ℝ × ℂ => (y.1, q (conj y.2))) ((δ / 2, 0) : ℝ × ℂ)
      (hfst.prodMk (hqs.comp (f := fun y : ℝ × ℂ => conj y.2) ((δ / 2, 0) : ℝ × ℂ)
        hsnd))).mdifferentiableAt
        (by simp)
  have hPw : ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0) ((0 : ℝ), w) : E3) =
      collarDiff W (t, x) (0, D (conj w)) := fun w => by
    have hi : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun z : ℂ => ((δ / 2 : ℝ), z)) 0
        (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have hconj : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => conj z) 0
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 Complex.conjCLE.hasFDerivAt
    have hs0 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z => W.inCollar (t, q z)) (conj (0 : ℂ))
        ((collarDiff W (t, x)).comp ((0 : ℂ →L[ℝ] E1).prod D)) := by
      rw [map_zero]
      exact hslice t
    have h1 := hPd.hasMFDerivAt.comp 0 hi
    rw [show P ∘ (fun z : ℂ => ((δ / 2 : ℝ), z)) = (fun z => W.inCollar (t, q z)) ∘ conj from
      funext hpoint] at h1
    exact DFunLike.congr_fun (h1.mfderiv.symm.trans (hs0.comp 0 hconj).mfderiv) w
  have hP0 : P (δ / 2, 0) = W.inCollar (t, x) := by rw [hpoint, map_zero]
  have hv : (v (P (δ / 2, 0)) : E3) = collarDiff W (t, x) (EuclideanSpace.single 0 1, 0) := by
    rw [hP0]
    exact F.height.field_inCollar (t, x) (ht.trans_lt (by linarith))
  show Sutured.IsPositiveFrame W.orientation (P (δ / 2, 0)) (![(v (P (δ / 2, 0)) : E3),
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0) ((0 : ℝ), (1 : ℂ)) : E3),
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0) ((0 : ℝ), Complex.I) : E3)] : Fin 3 → E3)
  rw [hv, hPw, hPw, map_one, Complex.conj_I, hP0]
  exact hflip

end BorderedFloer
