/-
The end of a bordism in space as an oriented level.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SeamComparison
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.FusionFieldTheory.Closed.LevelSurface
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.PlaneToHalfCylinder

/-!
# The end of a bordism in space as a level

Let a bordism out of the empty surface lie in space onto the points below a regular level,
preserving orientation. Then the images of a positive basis of its end, followed by the gradient,
are positive: the out-collar reverses orientation and runs against the gradient. So the end is
diffeomorphic to any surface that is this level positive with the gradient, by a diffeomorphism
that preserves orientation and commutes with the maps to space.

## Main results

* `FusionFieldTheory.Handles.Tower.det_end_pos`: **the end is positive with the gradient.**
* `FusionFieldTheory.Handles.Tower.exists_endLevelDiffeo`: **the end is the level surface.**
-/

open Module Set Function BordismB
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The determinant of two images and a vector is that of the images of a basis scaled by the
coordinates. -/
theorem det_map_eq_det_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (b : Basis (Fin 2) ℝ V) (w : Fin 2 → V)
    (N : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun i j : Fin 3 => (![D (w 0), D (w 1), N] :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det =
      b.det w * (Matrix.of fun i j : Fin 3 => (![D (b 0), D (b 1), N] :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := by
  have e : ∀ i, D (w i) = b.repr (w i) 0 • D (b 0) + b.repr (w i) 1 • D (b 1) := fun i => by
    have h := congrArg D (b.sum_repr (w i))
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul] at h
    exact h.symm
  rw [e, e, Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  ring

variable {L : ClosedOrientedManifold 2} {W : BordismB (ClosedOrientedManifold.empty 2) L}
  {T : EuclideanSpace ℝ (Fin 3) → ℝ} {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)}

/-- The derivative of a function along a map at the end of the out-collar, below its value at
the end, is not positive in the direction of the collar. -/
theorem fderiv_outCollar_nonpos (hT : ContDiff ℝ ∞ T)
    (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ) (hle : ∀ w, T (Φ w) ≤ 0)
    (hend : ∀ y, T (Φ (W.outEnd y)) = 0) (y : L.carrier) :
    fderiv ℝ T (Φ (W.outEnd y))
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) (Φ ∘ W.outCollar) (Manifold.halfLineMk 0, y)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) ≤ 0 := by
  have hc := W.isLocalDiffeomorph_outCollar.contMDiff
  have hi : MDifferentiableAt (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 2))
      (fun z : EuclideanHalfSpace 1 => (z, y)) (Manifold.halfLineMk 0) :=
    (contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (n := ∞) (by simp)
  have hG := (((hT.differentiable (by simp)) (Φ (W.outEnd y))).hasFDerivAt.hasMFDerivAt).comp
    (Manifold.halfLineMk 0)
    (((hΦ.comp hc).mdifferentiableAt (by simp)).hasMFDerivAt.comp (Manifold.halfLineMk 0)
      hi.hasMFDerivAt)
  have hg := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (hG.comp_hasMFDerivWithinAt (0 : ℝ) (Manifold.hasMFDerivWithinAt_halfLineMk le_rfl))
  have hmax : IsLocalMaxOn
      ((T ∘ (Φ ∘ W.outCollar) ∘ fun z : EuclideanHalfSpace 1 => (z, y)) ∘ Manifold.halfLineMk)
      (Ici 0) 0 :=
    IsMaxOn.localize fun t _ => (hle _).trans_eq (hend y).symm
  have h1 := hmax.hasFDerivWithinAt_nonpos hg (y := 1) (mem_posTangentConeAt_of_segment_subset
    ((convex_Ici 0).segment_subset self_mem_Ici (by simp)))
  refine le_of_eq_of_le ?_ h1
  refine congrArg (fderiv ℝ T (Φ (W.outEnd y))) (congrArg
    (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) (Φ ∘ W.outCollar) (Manifold.halfLineMk 0, y)) ?_)
  rw [mfderiv_prod_left]
  exact Prod.ext (one_smul ℝ _).symm rfl

/-- **The end is positive with the gradient.** -/
theorem det_end_pos (hT : ContDiff ℝ ∞ T)
    (hreg : ∀ x, T x = 0 → fderiv ℝ T x ≠ 0) (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ)
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hle : ∀ w, T (Φ w) ≤ 0) (hend : ∀ y, T (Φ (W.outEnd y)) = 0) (y : L.carrier)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y))
    (hb : b.orientation = L.orientation.toFun y) :
    0 < (Matrix.of fun i j : Fin 3 => (![
      mfderiv (𝓡 2) (𝓡 3) (Φ ∘ W.outEnd) y (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
      mfderiv (𝓡 2) (𝓡 3) (Φ ∘ W.outEnd) y (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
      ∇ T (Φ (W.outEnd y))] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := by
  let p : EuclideanHalfSpace 1 × L.carrier := (Manifold.halfLineMk 0, y)
  have hc := W.isLocalDiffeomorph_outCollar.contMDiff
  -- the positive basis of the product
  let b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  let b₂ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 := by simp
  let e := _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2))
  let P : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
    ((b₁.prod b₂).reindex e).reindex (finCongr hE)
  have hP : (P.reindex (finCongr hE.symm)).orientation =
      (halfLine.prod L.orientation).toFun p := by
    rw [show P.reindex (finCongr hE.symm) = (b₁.prod b₂).reindex e by ext i <;> simp [P],
      ← _root_.Orientation.prod_basis_orientation]
    exact congrArg (_root_.Orientation.prod _) hb
  -- its images
  obtain ⟨A, hA, hAo⟩ := W.reverses_outCollar p
  obtain ⟨B, hB, hBo⟩ := hΦo (W.outCollar p)
  let c : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (W.outCollar p)) :=
    (P : Basis (Fin 3) ℝ (TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p)).map A
  let v : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := c.map B
  have hv : ∀ i, v i = mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) (Φ ∘ W.outCollar) p (P i) := fun i => by
    exact ((hB _).trans (congrArg _ (hA _))).trans (mfderiv_comp_apply p
      (hΦ.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) _).symm
  have hc' : -W.orientation.toFun (W.outCollar p) =
      (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
    refine (hAo.symm.trans ?_)
    rw [← hP]
    exact (Manifold.reindex_map_orientation_eq_iff hE finrank_euclideanSpace_fin A.finrank_eq
      (P : Basis (Fin 3) ℝ (TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p)) c A).2
      (lt_of_lt_of_eq one_pos ((Basis.det_self c).symm.trans
        (congrArg c.det (funext fun i => Basis.map_apply _ _ _))))
  have hneg : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      -((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation := by
    have h := (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin B.finrank_eq c
      (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (Φ (W.outCollar p)))) B).2
      (lt_of_lt_of_eq one_pos ((Basis.det_self v).symm.trans
        (congrArg v.det (funext fun i => Basis.map_apply _ _ _))))
    rw [← hc', finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply] at h
    refine h.symm.trans ((_root_.Orientation.map_neg _ _).trans (congrArg Neg.neg
      (((DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ _) _).symm.trans hBo).trans ?_)))
    exact (Basis.orientation_reindex _ _).symm
  have hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_)
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det v).ne_zero
    have h' : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
        (v.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation := by
      rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
      simpa [Function.comp_def] using h
    rw [hneg] at h'
    exact Module.Ray.ne_neg_self _ h'
  -- the last two are tangent to the level
  let j := Φ ∘ W.outEnd
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ j := hΦ.comp W.contMDiff_outEnd
  have hslice : ∀ u : EuclideanSpace ℝ (Fin 2),
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) (Φ ∘ W.outCollar) p (0, u) =
        mfderiv (𝓡 2) (𝓡 3) j y u := fun u => by
    have hι : MDifferentiableAt (𝓡 2) ((𝓡∂ 1).prod (𝓡 2))
        (fun z : L.carrier => (Manifold.halfLineMk 0, z)) y :=
      (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
    refine Eq.trans (congrArg _ ?_) (mfderiv_comp_apply y
      ((hΦ.comp hc).mdifferentiableAt (by simp)) hι u).symm
    rw [mfderiv_prod_right]
    rfl
  have hker : ∀ u, fderiv ℝ T (j y) (mfderiv (𝓡 2) (𝓡 3) j y u) = 0 := fun u => by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ) (T ∘ j) y u = fderiv ℝ T (j y) (mfderiv (𝓡 2) (𝓡 3) j y u) := by
      rw [mfderiv_comp_apply y ((hT.differentiable (by simp)) _).mdifferentiableAt
        (hj.mdifferentiableAt (by simp)) u, mfderiv_eq_fderiv]
      rfl
    rw [← h1, show T ∘ j = fun _ => (0 : ℝ) from funext hend, mfderiv_const]
    rfl
  have hP0 : P 0 = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin 2))) := by
    have he : e.symm (Fin.cast hE.symm 0) =
        Sum.inl (Fin.cast finrank_euclideanSpace_fin.symm 0) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (by
        simp [e, _root_.Orientation.finSumFinrankEquiv]))
    simp only [P, Basis.reindex_apply, finCongr_symm, finCongr_apply]
    rw [show _ = Sum.inl _ from he]
    simp [b₁]
  have hPs : ∀ i : Fin 2,
      P i.succ = (0, b₂ (Fin.cast finrank_euclideanSpace_fin.symm i)) := fun i => by
    have he : e.symm (Fin.cast hE.symm i.succ) =
        Sum.inr (Fin.cast finrank_euclideanSpace_fin.symm i) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (by
        simp [e, _root_.Orientation.finSumFinrankEquiv]; omega))
    simp only [P, Basis.reindex_apply, finCongr_symm, finCongr_apply]
    rw [show _ = Sum.inr _ from he]
    simp
  have hv' : ∀ i : Fin 2, v i.succ =
      mfderiv (𝓡 2) (𝓡 3) j y (b (Fin.cast finrank_euclideanSpace_fin.symm i)) := fun i => by
    rw [hv, hPs]
    exact hslice _
  set N := ∇ T (j y)
  have hN : fderiv ℝ T (j y) N = inner ℝ N N := InnerProductSpace.toDual_symm_apply.symm
  have hN0 : N ≠ 0 := fun h => hreg _ (hend y) (by
    refine (InnerProductSpace.toDual ℝ _).symm.injective ?_
    exact h.trans (map_zero _).symm)
  have hv1 : fderiv ℝ T (j y) (v 1) = 0 := (congrArg _ (hv' 0)).trans (hker _)
  have hv2 : fderiv ℝ T (j y) (v 2) = 0 := (congrArg _ (hv' 1)).trans (hker _)
  have hsum := congrArg (fderiv ℝ T (j y)) (v.sum_repr N).symm
  rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, hv1, hv2, smul_zero,
    smul_zero, add_zero, add_zero, smul_eq_mul, hN] at hsum
  have h0 : fderiv ℝ T (j y) (v 0) ≤ 0 := by
    rw [hv, hP0]
    exact fderiv_outCollar_nonpos hT hΦ hle hend y
  have ha : v.repr N 0 < 0 := by
    have hpos : 0 < inner ℝ N N := real_inner_self_pos.2 hN0
    nlinarith
  -- the determinant
  have hdetN : (Matrix.of fun i j : Fin 3 => (![v 1, v 2, N] :
      Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det =
      v.repr N 0 * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v := by
    have hN' : N = v.repr N 0 • v 0 + v.repr N 1 • v 1 + v.repr N 2 • v 2 := by
      conv_lhs => rw [← v.sum_repr N]
      rw [Fin.sum_univ_three]
    conv_lhs => rw [hN']
    rw [Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply]
    ring
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    hv', hv'] at hdetN
  exact lt_of_lt_of_eq (mul_pos_of_neg_of_neg ha hdet) hdetN.symm

/-- **The end is the level surface.** See the module's doc. -/
theorem exists_endLevelDiffeo (hT : ContDiff ℝ ∞ T) (hreg : ∀ x, T x = 0 → fderiv ℝ T x ≠ 0)
    (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ) (hΦi : Injective Φ)
    (hΦd : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hrange : range Φ = {z | T z ≤ 0}) (hend : ∀ y, T (Φ (W.outEnd y)) = 0)
    {L' : ClosedOrientedManifold 2} {Ψ : L'.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (hΨd : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ z)) (hΨr : range Ψ = {z | T z = 0})
    (hor : ∀ z (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
      b.orientation = L'.orientation.toFun z → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ z)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    ∃ f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier,
      L.orientation.Preserves L'.orientation f ∧ ∀ y, Ψ (f y) = Φ (W.outEnd y) := by
  let j := Φ ∘ W.outEnd
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ j := hΦ.comp W.contMDiff_outEnd
  have hji : Injective j := fun y y' h => (Prod.ext_iff.1 (W.injective_outCollar (hΦi h))).2
  have hjd : ∀ y, Injective (mfderiv (𝓡 2) (𝓡 3) j y) := fun y => by
    rw [mfderiv_comp y (hΦ.mdifferentiableAt (by simp))
      (W.contMDiff_outEnd.mdifferentiableAt (by simp))]
    exact (hΦd _).1.comp (W.injective_mfderiv_outEnd y)
  have hex : ∀ y, ∃ z, Ψ z = j y := fun y => hΨr.ge (hend y)
  choose f hf using hex
  have hex' : ∀ z, ∃ y, j y = Ψ z := fun z =>
    exists_eq_outEnd hreg hΦ hΦd hrange (hΨr.le (mem_range_self z))
  choose f' hf' using hex'
  let F : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier :=
    { toFun := f
      invFun := f'
      left_inv := fun y => hji ((hf' _).trans (hf y))
      right_inv := fun z => hΨi ((hf _).trans (hf' z))
      contMDiff_toFun := Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hΨ hΨi hΨd hj hf
      contMDiff_invFun := Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hj hji hjd hΨ hf' }
  refine ⟨F, fun y => ?_, hf⟩
  have hdf : ∀ u, mfderiv (𝓡 2) (𝓡 3) Ψ (F y) (mfderiv (𝓡 2) (𝓡 2) F y u) =
      mfderiv (𝓡 2) (𝓡 3) j y u := fun u => by
    rw [← mfderiv_comp_apply y (hΨ.mdifferentiableAt (by simp))
      (F.contMDiff.mdifferentiableAt (by simp)), show Ψ ∘ F = j from funext hf]
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 0⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) y) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) (F y)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y) :=
    Orientation.someBasis (L.orientation.toFun y) (Fintype.card_fin _)
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) (F y)) :=
    Orientation.someBasis (L'.orientation.toFun (F y)) (Fintype.card_fin _)
  have hb : b.orientation = L.orientation.toFun y := Orientation.someBasis_orientation _ _
  have hb' : b'.orientation = L'.orientation.toFun (F y) := Orientation.someBasis_orientation _ _
  have h1 := det_end_pos hT hreg hΦ hΦo (fun w => hrange.le (mem_range_self w)) hend y b hb
  have h2 := hor (F y) b' hb'
  let B := b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
  let B' := b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin B B' ?_ ?_ ?_
  · exact hb.symm.trans (congrArg _ (by ext i; simp [B]))
  · exact hb'.symm.trans (congrArg _ (by ext i; simp [B']))
  · have key := det_map_eq_det_mul
      (show TangentSpace (𝓡 2) (F y) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
        (mfderiv (𝓡 2) (𝓡 3) Ψ (F y)).toLinearMap)
      B' (fun i => mfderiv (𝓡 2) (𝓡 2) F y (B i)) (∇ T (j y))
    have hB : ∀ i, B i = b (Fin.cast finrank_euclideanSpace_fin.symm i) := fun i => by simp [B]
    have hB' : ∀ i, B' i = b' (Fin.cast finrank_euclideanSpace_fin.symm i) := fun i => by simp [B']
    have h3 : 0 < B'.det (fun i => mfderiv (𝓡 2) (𝓡 2) F y (B i)) *
        (Matrix.of fun i j : Fin 3 => (![
          mfderiv (𝓡 2) (𝓡 3) Ψ (F y) (b' (Fin.cast finrank_euclideanSpace_fin.symm 0)),
          mfderiv (𝓡 2) (𝓡 3) Ψ (F y) (b' (Fin.cast finrank_euclideanSpace_fin.symm 1)),
          ∇ T (Ψ (F y))] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := by
      rw [show Ψ (F y) = j y from hf y]
      refine lt_of_lt_of_eq h1 (Eq.trans ?_ (key.trans ?_))
      · rw [← hB, ← hB, ← hdf, ← hdf]
        rfl
      · rw [← hB', ← hB']
        rfl
    exact (pos_iff_pos_of_mul_pos h3).2 h2

end FusionFieldTheory.Handles.Tower
