/-
Pants of the first construction sent onto the round pants.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.Class
import Canon.Bridge.Proofs.CGP.State.Pants.RowTurn
import Canon.Bridge.Proofs.CGP.State.Pants.Shape
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Lemmas.CGP.Pants.Points
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.RangeDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsFaces

/-!
# The map of the pants of the first construction

The map to space of pants of the first construction, followed by the move of the pants and the
mirror `y ↦ -y`, is a diffeomorphism of a reading onto the round pants that reverses the
orientation and is the map of the spheres on the faces. The tree below, through the three base
points, is fixed by both maps, so the class of the reading vanishes along it.

## Main results

* `CGP.PantsMoves.IsPantsMove.exists_sourceMap`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff
open AlgebraicTopology (relativeCohomology)
open Canon (collarModel IsOrientationPreserving PreservesOrientationAt standardOrientation)
open Canon.RoundPants (domain bordism region leftCentre rightCentre)
open Skein (ofCoords3 ofCoords3_apply)

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The mirror reverses space. -/
private theorem preservesOrientationAt_secondMirror (p : E3) :
    PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) secondMirror p := by
  have hd : HasFDerivAt secondMirror
      secondMirrorIsometry.toContinuousLinearEquiv.toContinuousLinearMap p :=
    coe_secondMirrorIsometry ▸ secondMirrorIsometry.toContinuousLinearEquiv.hasFDerivAt
  have hb : Bijective (Canon.differential (𝓡 3) (𝓡 3) secondMirror p) := by
    rw [Canon.Skein.Closure.differential_eq_fderiv, hd.fderiv]
    exact secondMirrorIsometry.bijective
  refine (Canon.preservesOrientationAt_or_neg hb).resolve_left fun h ↦ ?_
  rw [Canon.GraphSplitting.preservesOrientationAt_iff_det_pos,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at h
  simp [LinearMap.toMatrix_apply, hd.fderiv, coe_secondMirrorIsometry, secondMirror] at h
  linarith

/-- The coordinates take the region of the first construction to the round pants. -/
private theorem image_pantsRegion : ofCoords3 '' pantsRegion = region := by
  have hsq : ∀ p : E3, ∀ a : ℝ,
      ‖p - !₂[a, 0, 0]‖ ^ 2 = (p 0 - a) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := fun p a ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp
  have h0 : ∀ p : E3, ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := fun p ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have key : ∀ q : ℝ × ℝ × ℝ, q ∈ pantsRegion ↔ ofCoords3 q ∈ region := fun q ↦ by
    rw [Canon.RoundPants.mem_region, leftCentre, rightCentre,
      ← pow_le_pow_iff_left₀ (norm_nonneg (ofCoords3 q)) (by norm_num : (0 : ℝ) ≤ 4) two_ne_zero,
      ← one_le_sq_iff₀ (norm_nonneg _), ← one_le_sq_iff₀ (norm_nonneg _), h0, hsq, hsq,
      ofCoords3_apply]
    simp [pantsRegion]
  refine Subset.antisymm (image_subset_iff.2 fun q hq ↦ (key q).1 hq) fun p hp ↦ ?_
  exact ⟨Knot.coords3 p, (key _).2 (by rwa [Skein.ofCoords3_coords3]), Skein.ofCoords3_coords3 p⟩

/-- The mirror keeps the round pants. -/
private theorem image_secondMirror_region : secondMirror '' region = region := by
  have hc : ∀ p : E3, ∀ a : ℝ,
      ‖secondMirror p - !₂[a, 0, 0]‖ = ‖p - !₂[a, 0, 0]‖ := fun p a ↦ by
    rw [show secondMirror p - !₂[a, 0, 0] = secondMirror (p - !₂[a, 0, 0]) by
      ext i; fin_cases i <;> simp [secondMirror], norm_secondMirror]
  have key : ∀ p, secondMirror p ∈ region ↔ p ∈ region := fun p ↦ by
    simp only [Canon.RoundPants.mem_region, leftCentre, rightCentre, norm_secondMirror, hc]
  exact Subset.antisymm (image_subset_iff.2 fun p hp ↦ (key p).2 hp) fun p hp ↦
    ⟨secondMirror p, (key p).2 hp, secondMirror_secondMirror p⟩

variable {F : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}

/-- Points below that the move and the mirror fix. -/
private def fixedBelow (F : E3 → E3) : Set E3 :=
  {p | p ∈ region ∧ p 2 < 0 ∧ secondMirror (F p) = p}

/-- The three south poles are joined below by points that are fixed. -/
private theorem IsPantsMove.joinedIn_fixedBelow (hF : IsPantsMove F) {p : E3}
    (hp : p = !₂[-2, 0, -1] ∨ p = !₂[2, 0, -1] ∨ p = !₂[0, 0, -4]) :
    JoinedIn (fixedBelow F) p !₂[0, 0, -2] := by
  have hflat : ∀ q : E3, q 1 = 0 → secondMirror q = q := fun q hq ↦ by
    ext i
    fin_cases i <;> simp [secondMirror, hq]
  have mem : ∀ q : E3, q 1 = 0 → q 2 < 0 → q ∈ region → F q = q → q ∈ fixedBelow F :=
    fun q h1 h2 hq hfix ↦ ⟨hq, h2, by rw [hfix, hflat q h1]⟩
  have hsq : ∀ q : E3, ∀ a : ℝ,
      ‖q - !₂[a, 0, 0]‖ ^ 2 = (q 0 - a) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := fun q a ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp
  have hreg : ∀ x z : ℝ, x ^ 2 + z ^ 2 ≤ 16 → 1 ≤ (x + 2) ^ 2 + z ^ 2 → 1 ≤ (x - 2) ^ 2 + z ^ 2 →
      (!₂[x, 0, z] : E3) ∈ region := fun x z h₀ h₁ h₂ ↦ by
    refine Canon.RoundPants.mem_region.2
      ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_,
        (one_le_sq_iff₀ (norm_nonneg _)).1 ?_, (one_le_sq_iff₀ (norm_nonneg _)).1 ?_⟩
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp
      linarith
    · rw [leftCentre, hsq]
      simp
      linarith
    · rw [rightCentre, hsq]
      simp
      linarith
  have hcont : ∀ a b c d : ℝ, Continuous fun t : ℝ ↦ (!₂[a + b * t, 0, c + d * t] : E3) :=
    fun a b c d ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> simp <;> fun_prop)
  have line : ∀ a b c d : ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, (!₂[a + b * t, 0, c + d * t] : E3) ∈ fixedBelow F) →
      JoinedIn (fixedBelow F) !₂[a, 0, c] !₂[a + b, 0, c + d] := fun a b c d h ↦
    JoinedIn.ofLine (hcont a b c d).continuousOn (by simp) (by simp) (image_subset_iff.2 h)
  have small : ∀ a : ℝ, a = -2 ∨ a = 2 → JoinedIn (fixedBelow F) !₂[a, 0, -1] !₂[0, 0, -2] := by
    intro a ha
    have hmid := line a (-a) (-2) 0 fun t ht ↦ by
      refine mem _ (by simp) (by simp) (hreg _ _ ?_ ?_ ?_) ?_
      · rcases ha with rfl | rfl <;> nlinarith [ht.1, ht.2]
      · nlinarith [sq_nonneg (a + -a * t + 2)]
      · nlinarith [sq_nonneg (a + -a * t - 2)]
      · rw [show (-2 : ℝ) + 0 * t = -2 by ring]
        exact hF.below_middle _
          (by rcases ha with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2])
    have hdown := line a 0 (-1) (-1) fun t ht ↦ by
      refine mem _ (by simp) (by simp; linarith [ht.1]) (hreg _ _ ?_ ?_ ?_) ?_
      · rcases ha with rfl | rfl <;> nlinarith [ht.1, ht.2]
      · nlinarith [sq_nonneg (a + 0 * t + 2), ht.1]
      · nlinarith [sq_nonneg (a + 0 * t - 2), ht.1]
      · have e : (!₂[a + 0 * t, 0, -1 + -1 * t] : E3) =
            !₂[a, 0, 0] + (1 + t) • !₂[0, 0, -1] := by
          ext i
          fin_cases i <;> simp
          ring
        rw [e]
        refine hF.below _ ?_ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rcases ha with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
    norm_num at hdown hmid
    exact hdown.trans hmid
  rcases hp with rfl | rfl | rfl
  · exact small _ (Or.inl rfl)
  · exact small _ (Or.inr rfl)
  · have h := line 0 0 (-4) 2 fun t ht ↦ by
      refine mem _ (by simp) (by simp; linarith [ht.2]) (hreg _ _ ?_ ?_ ?_) ?_
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
      · have e : (!₂[0 + 0 * t, 0, -4 + 2 * t] : E3) = (4 - 2 * t) • !₂[0, 0, -1] := by
          ext i
          fin_cases i <;> simp
          ring
        rw [e]
        exact hF.below_large _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    norm_num at h
    exact h

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {k l : ℤ}
  {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r (k + l))}

omit [r.AtLeastTwo] in
/-- In space the base points are the three south poles. -/
private theorem ofCoords3_basePoint {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (BordismB.ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    {y : ↥(M.graph.support)ᶜ} (hy : y ∈ M.graph.basePoints) :
    ofCoords3 (ι y.1) = !₂[-2, 0, -1] ∨ ofCoords3 (ι y.1) = !₂[2, 0, -1] ∨
      ofCoords3 (ι y.1) = !₂[0, 0, -4] := by
  have hends := DecoratedCobordism.ι_ends_of_pants hε hcol
  rcases hy with ⟨x, hx, hxy⟩ | ⟨x, ⟨i, rfl⟩, hxy⟩
  · rcases x with x | x
    · obtain ⟨i, rfl⟩ := ((sphere r k).inl_mem_range_sumBase (sphere r l) x).1 hx
      refine Or.inl ?_
      rw [← hxy]
      change ofCoords3 (ι (M.toBordismB.inEnd (Sum.inl bottomPole))) = _
      rw [(hends _).1, ofCoords3_apply]
      simp [spherePoint, bottomPole]
    · obtain ⟨i, rfl⟩ := ((sphere r k).inr_mem_range_sumBase (sphere r l) x).1 hx
      refine Or.inr (Or.inl ?_)
      rw [← hxy]
      change ofCoords3 (ι (M.toBordismB.inEnd (Sum.inr bottomPole))) = _
      rw [(hends _).2.1, ofCoords3_apply]
      simp [spherePoint, bottomPole]
  · refine Or.inr (Or.inr ?_)
    rw [← hxy]
    change ofCoords3 (ι (M.toBordismB.outEnd bottomPole)) = _
    rw [(hends _).2.2, ofCoords3_apply]
    simp [spherePoint, bottomPole]

/-- **The map of the pants onto the round pants**: the map to space, the move
and the mirror. -/
theorem IsPantsMove.exists_sourceMap (hF : IsPantsMove F)
    {W : Canon.DecoratedCobordism ((sphere r k).sum (sphere r l)).toOther
      (sphere r (k + l)).toOther}
    {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ W.Carrier}
    (hW : M.IsReading W J) {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ}
    (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (BordismB.ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hzero : ∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
      (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      (∀ t, (ι (γ t : M.toBordismB.carrier)).2.2 < 0) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁
          γ M.cohomologyClass = 0) :
    ∃ φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ domain.Space,
      (∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x)))) ∧
      IsOrientationPreserving W.bordism.orientation (-bordism.orientation) φ ∧
      (∀ x, φ (W.bordism.inFace x) = bordism.inFace (Sum.map rowTurn rowTurn x)) ∧
      (∀ y, φ (W.bordism.outFace y) = bordism.outFace (rowTurn y)) ∧
      ∀ (p q : W.Complement) (hp : p.1 ∈ W.basePoints) (hq : q.1 ∈ W.basePoints),
        ∃ γ : Path p q, (∀ t, domain.val (φ (γ t).1) 2 ≤ 0) ∧
          Canon.RelativeCohomologyOne.pathValue γ hp hq W.omega = 0 := by
  obtain ⟨ε, hε, hcol⟩ := hcol
  obtain ⟨hs, hinj, hrange, hor⟩ := id hι
  have hsupp := DecoratedCobordism.mem_support_iff_of_pants hι hε hcol hfig
  -- the map of `W` to space
  set g : W.Carrier → E3 := fun x ↦ secondMirror (F (ofCoords3 (ι (J.symm x)))) with hg
  have hM : ContMDiff (𝓡 3) (𝓡 3) ∞ secondMirror := by
    rw [← coe_secondMirrorIsometry]
    exact secondMirrorIsometry.toContinuousLinearEquiv.contDiff.contMDiff
  have hgs : ContMDiff (collarModel 2) (𝓡 3) ∞ g :=
    hM.comp (F.contMDiff.comp (ofCoords3.contMDiff.comp (hs.comp J.symm.contMDiff)))
  have hgi : Injective g := fun a b e ↦ by
    have e' := congrArg secondMirror e
    simp only [hg, secondMirror_secondMirror] at e'
    exact J.symm.injective (hinj (RibbonGraphB.injective_ofCoords3 (F.injective e')))
  have hgo : IsOrientationPreserving W.bordism.orientation (-standardOrientation 3) g := by
    have hJ : IsOrientationPreserving M.toBordismB.orientation.toOther W.bordism.orientation J := by
      have hid : IsOrientationPreserving M.toBordismB.orientation.toOther
          M.toBordismB.toOther.orientation M.toBordismB.toOtherDiffeomorph :=
        (Manifold.Orientation.preserves_toOther_iff _ _ _).2
          (Manifold.ModelChange.preserves_equiv _ _ M.toBordismB.orientation)
      have := hW.preserves.comp hid
        (Diffeomorph.mdifferentiable _ (by simp)) (Diffeomorph.mdifferentiable _ (by simp))
      exact (show ⇑(M.toBordismB.toOtherDiffeomorph.symm.trans J) ∘
          ⇑M.toBordismB.toOtherDiffeomorph = J from funext fun x ↦ congrArg J
            (M.toBordismB.toOtherDiffeomorph.symm_apply_apply x)) ▸ this
    have hι' : IsOrientationPreserving M.toBordismB.orientation.toOther
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).toOther ι :=
      (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hor
    have hc : IsOrientationPreserving
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).toOther
        (standardOrientation 3) ofCoords3 := by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 RibbonGraphB.preserves_ofCoords3
    have h1 := hι'.comp hJ.symm_diffeomorph (hs.mdifferentiable (by simp))
      (J.symm.mdifferentiable (by simp))
    have h2 := hc.comp h1 (ofCoords3.contMDiff.mdifferentiable (n := ∞) (by simp))
      ((hs.comp J.symm.contMDiff).mdifferentiable (by simp))
    have h3 := hF.positive.comp h2 (F.mdifferentiable (by simp))
      ((ofCoords3.contMDiff.comp (hs.comp J.symm.contMDiff)).mdifferentiable (n := ∞) (by simp))
    exact IsOrientationPreserving.comp (g := secondMirror) preservesOrientationAt_secondMirror h3
      (hM.mdifferentiable (by simp)) ((F.contMDiff.comp
        (ofCoords3.contMDiff.comp (hs.comp J.symm.contMDiff))).mdifferentiable (by simp))
  have hgb : ∀ x, Bijective (mfderiv (collarModel 2) (𝓡 3) g x) := fun x ↦
    (Canon.PreservesOrientation.bijective
      (A := (Canon.differential (collarModel 2) (𝓡 3) g x).toLinearMap) (hgo x) :)
  have hgrange : range g = range domain.val := by
    rw [domain.range_val, show g = secondMirror ∘ F ∘ ofCoords3 ∘ ι ∘ J.symm from rfl, range_comp,
      range_comp, range_comp, range_comp,
      show range (J.symm : W.Carrier → M.toBordismB.carrier) = univ from
        J.symm.surjective.range_eq, image_univ, hrange, image_pantsRegion,
      hF.image_region, image_secondMirror_region]
    rfl
  obtain ⟨φ, hφ⟩ := Canon.exists_diffeomorph_of_range_eq_of_bijective_mfderiv hgs hgi hgb
    domain.contMDiff_val domain.val_injective domain.bijective_differential_val hgrange
  have hφJ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x))) := fun x ↦ by
    rw [hφ, hg]
    simp
  have hJin : ∀ x, J.symm (W.bordism.inFace x) = M.toBordismB.inEnd x := fun x ↦ by
    rw [← hW.inFace, M.toOther_inFace, M.toBordismB.toOtherDiffeomorph.symm_apply_apply,
      J.symm_apply_apply]
  have hJout : ∀ y, J.symm (W.bordism.outFace y) = M.toBordismB.outEnd y := fun y ↦ by
    rw [← hW.outFace, M.toOther_outFace, M.toBordismB.toOtherDiffeomorph.symm_apply_apply,
      J.symm_apply_apply]
  -- on a small face the maps are the map of the spheres about its centre
  have hsmall : ∀ a : ℝ, a = -2 ∨ a = 2 → ∀ u : Canon.UnitSphere 2,
      secondMirror (F (ofCoords3 (spherePoint a 1 u))) = !₂[a, 0, 0] + (rowTurn u : E3) := by
    intro a ha u
    have e : ofCoords3 (spherePoint a 1 u) = !₂[a, 0, 0] + (1 : ℝ) • (u : E3) := by
      rw [ofCoords3_apply]
      ext i
      fin_cases i <;> simp [spherePoint]
    rw [e, hF.apply_small _ (by rcases ha with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]) 1
      (by norm_num) _ (norm_eq_of_mem_sphere u), coe_rowTurn]
    ext i
    fin_cases i <;> simp [secondMirror]
  have hlarge : ∀ u : Canon.UnitSphere 2,
      secondMirror (F (ofCoords3 (spherePoint 0 4 u))) = (4 : ℝ) • (rowTurn u : E3) := by
    intro u
    have e : ofCoords3 (spherePoint 0 4 u) = (4 : ℝ) • (u : E3) := by
      rw [ofCoords3_apply]
      ext i
      fin_cases i <;> simp [spherePoint]
    rw [e, hF.apply_large 4 (by norm_num) _ (norm_eq_of_mem_sphere u), coe_rowTurn]
    ext i
    fin_cases i <;> simp [secondMirror]
  refine ⟨φ, hφJ, fun x ↦ ?_, ?_, fun y ↦ ?_, fun p q hp hq ↦ ?_⟩
  · refine PreservesOrientationAt.of_comp_left (g := domain.val) (o'' := -standardOrientation 3)
      (Canon.isOrientationPreserving_neg_neg_iff.2 domain.isOrientationPreserving_val _) ?_
      ((domain.contMDiff_val _).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) x)
    rw [show domain.val ∘ φ = g from funext hφ]
    exact hgo x
  · rintro (x | x) <;> apply domain.val_injective
    · rw [hφ]
      simp only [hg]
      erw [hJin, (DecoratedCobordism.ι_ends_of_pants hε hcol _).1, hsmall _ (Or.inl rfl)]
      exact (Canon.RoundPants.val_inFace_inl _).symm
    · rw [hφ]
      simp only [hg]
      erw [hJin, (DecoratedCobordism.ι_ends_of_pants hε hcol _).2.1, hsmall _ (Or.inr rfl)]
      exact (Canon.RoundPants.val_inFace_inr _).symm
  · apply domain.val_injective
    rw [hφ]
    simp only [hg, hJout]
    erw [(DecoratedCobordism.ι_ends_of_pants hε hcol _).2.2, hlarge]
    exact (Canon.RoundPants.val_outFace _).symm
  · -- the tree below
    let j : C(W.Complement, ↥(M.graph.support)ᶜ) :=
      ⟨fun w ↦ ⟨J.symm w.1, fun h ↦ w.2 (hW.image.symm.subset ⟨_, h, J.apply_symm_apply w.1⟩)⟩,
        (J.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hj : MapsTo j (Subtype.val ⁻¹' W.basePoints) M.graph.basePoints := by
      rintro w (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
      · exact Or.inl ⟨x, hx, (hJin x).symm.trans (congrArg J.symm e)⟩
      · exact Or.inr ⟨x, hx, (hJout x).symm.trans (congrArg J.symm e)⟩
    have hback : ∀ x p, p ∈ fixedBelow F → g x = p → ofCoords3 (ι (J.symm x)) = p := by
      rintro x p ⟨-, -, hp⟩ e
      have e' := congrArg secondMirror (e.trans hp.symm)
      simp only [hg, secondMirror_secondMirror] at e'
      exact F.injective e'
    have hbase : ∀ w : W.Complement, w.1 ∈ W.basePoints →
        JoinedIn (fixedBelow F) (g w.1) !₂[0, 0, -2] := fun w hw ↦ by
      have h3 := hF.joinedIn_fixedBelow (ofCoords3_basePoint hε hcol (hj hw))
      have : g w.1 = ofCoords3 (ι (j w).1) := h3.source_mem.2.2
      rw [this]
      exact h3
    obtain hjoin := (hbase p hp).trans (hbase q hq).symm
    have hmem : ∀ t, hjoin.somePath t ∈ region := fun t ↦ (hjoin.somePath_mem t).1
    let c : C(unitInterval, W.Carrier) :=
      ⟨fun t ↦ φ.symm (domain.retract (hjoin.somePath t)),
        φ.symm.continuous.comp (domain.contMDiffOn_retract.continuousOn.comp_continuous
          hjoin.somePath.continuous hmem)⟩
    have hgc : ∀ t, g (c t) = hjoin.somePath t := fun t ↦ by
      rw [← hφ]
      show domain.val (φ (φ.symm _)) = _
      rw [φ.apply_symm_apply, domain.val_retract (hmem t)]
    have hlow : ∀ t, (ι (J.symm (c t))).2.2 < 0 := fun t ↦ by
      have h := (hjoin.somePath_mem t).2.1
      rw [← hback _ _ (hjoin.somePath_mem t) (hgc t), ofCoords3_apply] at h
      simpa using h
    have hoff : ∀ t, c t ∉ W.graph.image := fun t h ↦ by
      rw [hW.image] at h
      obtain ⟨x, hx, e⟩ := h
      have hlt := hlow t
      rw [← e, J.symm_apply_apply] at hlt
      rcases ((hsupp x).1 hx).2 with ⟨hz, -⟩ | ⟨-, hz, -⟩ | ⟨-, hz, -⟩ | ⟨-, -, hz⟩ | ⟨-, hz⟩
      · linarith
      all_goals linarith [hz.1]
    refine ⟨{ toFun := fun t ↦ ⟨c t, hoff t⟩
              continuous_toFun := c.continuous.subtype_mk _
              source' := Subtype.ext (hgi ((hgc 0).trans hjoin.somePath.source))
              target' := Subtype.ext (hgi ((hgc 1).trans hjoin.somePath.target)) }, fun t ↦ ?_, ?_⟩
    · show domain.val (φ (c t)) 2 ≤ 0
      rw [hφ, hgc]
      exact (hjoin.somePath_mem t).2.1.le
    · rw [hW.omega j hj fun w ↦ J.apply_symm_apply w.1, map_neg,
        Canon.RelativeCohomologyOne.pathValue_map, relativeCohomology.pathValue_equivOther,
        neg_eq_zero]
      exact hzero _ _ _ _ _ hlow

end CGP.PantsMoves

end
