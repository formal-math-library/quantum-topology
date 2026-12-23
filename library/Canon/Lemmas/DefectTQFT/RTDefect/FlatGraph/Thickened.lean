/-
Curves and squares on a thickened surface.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis

/-!
# Curves and squares on a thickened surface

A map `Φ` of a thickened oriented surface carries regular curves of the surface to regular curves
framed by the direction of the thickening, and positively placed squares to squares whose sides
followed by that direction are positive.

## Main results

* `FieldTheoryResults.RTDefect.bijective_mfderiv_thickening`, `FieldTheoryResults.RTDefect.thickening_mem_interior`
* `FieldTheoryResults.RTDefect.linearIndependent_thickened`
* `FieldTheoryResults.RTDefect.exists_thickenedBox`: a thickened square near one of its points.
-/

open Set Filter Topology Module DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

section Thickening

variable {F : BordismB.ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {Φ : F.carrier × ℝ → X}

/-- A thickening has bijective differentials along its surface. -/
theorem bijective_mfderiv_thickening (hΦ : IsThickening o Φ) (x : F.carrier) :
    Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) Φ (x, 0)) := by
  obtain ⟨A, hA, -⟩ := hΦ.2.2 x
  exact ⟨fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm)),
    fun v => ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩⟩

/-- A thickened surface lies in the inside of the manifold. -/
theorem thickening_mem_interior (hΦ : IsThickening o Φ) (x : F.carrier) :
    Φ (x, 0) ∈ (𝓡∂ (2 + 1)).interior X :=
  (hΦ.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (bijective_mfderiv_thickening hΦ x).2 BoundarylessManifold.isInteriorPoint

end Thickening

/-- The product of the standard orientations of the plane and the line. -/
theorem planeLine_toFun (z : (ℝ × ℝ) × ℝ) (h : 2 + 1 = finrank ℝ ((ℝ × ℝ) × ℝ)) :
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)).toFun z =
      ((((Basis.finTwoProd ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex
        finSumFinEquiv).reindex (finCongr h)).orientation :=
  Orientation.prod_reindex_orientation (by simp [finrank_prod]) (finrank_self ℝ)
    (Basis.finTwoProd ℝ) (Basis.singleton (Fin 1) ℝ) h

/-- Space is the plane followed by the line. -/
theorem preservesAt_shiftedAssoc (q : ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).prod
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation))
      (fun u : ℝ × ℝ × ℝ => (q + (u.1, u.2.1), u.2.2)) 0 ∧
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (fun u : ℝ × ℝ × ℝ => (q + (u.1, u.2.1), u.2.2)) 0
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) := by
  set Q := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hQ
  set H := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hH
  have hd := (Q.hasFDerivAt.const_add q (x := (0 : ℝ × ℝ × ℝ))).hasMFDerivAt.prodMk
    (H.hasFDerivAt (x := (0 : ℝ × ℝ × ℝ))).hasMFDerivAt
  refine ⟨?_, hd⟩
  have h3 : 2 + 1 = finrank ℝ ((ℝ × ℝ) × ℝ) := by simp [finrank_prod]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2 + 1) RibbonGraphB.finrank_space
    h3.symm (Basis.ofEquivFun RibbonGraphB.spaceCoord)
    (((Basis.finTwoProd ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv) rfl
    (planeLine_toFun _ h3) ?_
  have h0 : finSumFinEquiv.symm (0 : Fin (2 + 1)) = (Sum.inl 0 : Fin 2 ⊕ Fin 1) := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (2 + 1)) = (Sum.inl 1 : Fin 2 ⊕ Fin 1) := by decide
  have h2 : finSumFinEquiv.symm (2 : Fin (2 + 1)) = (Sum.inr 0 : Fin 2 ⊕ Fin 1) := by decide
  have key : 0 < (((Basis.finTwoProd ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv).det fun i => Q.prod H (Basis.ofEquivFun RibbonGraphB.spaceCoord i) := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, Q, H, h0, h1, h2,
      RibbonGraphB.spaceCoord, Basis.coe_ofEquivFun]
  exact key.trans_eq (congrArg _ (funext fun i => (DFunLike.congr_fun hd.mfderiv _).symm))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Φ : M × ℝ → X}

/-- The thickening along a curve, at height zero. -/
theorem mfderiv_thickened_curve {γ : ℝ → M} {s : ℝ}
    (hΦ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) J Φ (γ s, 0))
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ s) :
    mfderiv 𝓘(ℝ) J (fun r => Φ (γ r, 0)) s (1 : ℝ) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) J Φ (γ s, 0) (mfderiv 𝓘(ℝ) (𝓡 2) γ s (1 : ℝ), (0 : ℝ)) := by
  have h := hΦ.hasMFDerivAt.comp s
    (hγ.hasMFDerivAt.prodMk (hasMFDerivAt_const (I' := 𝓘(ℝ)) (0 : ℝ) s))
  exact DFunLike.congr_fun h.mfderiv (1 : ℝ)

/-- The thickening across the surface. -/
theorem mfderiv_thickened_fibre {x : M}
    (hΦ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) J Φ (x, 0)) :
    mfderiv 𝓘(ℝ) J (fun t => Φ (x, t)) (0 : ℝ) (1 : ℝ) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) J Φ (x, 0) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by
  have h := hΦ.hasMFDerivAt.comp (0 : ℝ)
    ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡 2) x (0 : ℝ)).prodMk
      (hasMFDerivAt_id (I := 𝓘(ℝ)) (0 : ℝ)))
  exact DFunLike.congr_fun h.mfderiv (1 : ℝ)

/-- The thickening along a square, at height zero. -/
theorem mfderiv_thickened_square {κ : ℝ × ℝ → M} {q : ℝ × ℝ}
    (hΦ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) J Φ (κ q, 0))
    (hκ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun z => Φ (κ z, 0)) q v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) J Φ (κ q, 0) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q v, (0 : ℝ)) := by
  have h := hΦ.hasMFDerivAt.comp q
    (hκ.hasMFDerivAt.prodMk (hasMFDerivAt_const (I' := 𝓘(ℝ)) (0 : ℝ) q))
  exact DFunLike.congr_fun h.mfderiv v

/-- The velocity of a regular thickened curve and the fibre direction are independent. -/
theorem linearIndependent_thickened {γ : ℝ → M} {s : ℝ}
    (hΦ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) J Φ (γ s, 0))
    (hi : Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) J Φ (γ s, 0)))
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ s) (hne : mfderiv 𝓘(ℝ) (𝓡 2) γ s (1 : ℝ) ≠ 0) :
    LinearIndependent ℝ ![(mfderiv 𝓘(ℝ) J (fun r => Φ (γ r, 0)) s (1 : ℝ) : E),
      (mfderiv 𝓘(ℝ) J (fun t => Φ (γ s, t)) (0 : ℝ) (1 : ℝ) : E)] := by
  rw [mfderiv_thickened_curve hΦ hγ, mfderiv_thickened_fibre hΦ]
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] E := mfderiv ((𝓡 2).prod 𝓘(ℝ)) J Φ (γ s, 0)
  let v : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡 2) γ s (1 : ℝ)
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  change a • L (v, 0) + b • L (0, 1) = 0 at h
  rw [← map_smul, ← map_smul, ← map_add, ← map_zero L] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi h)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact ⟨(smul_eq_zero.1 h1).resolve_right hne, by linarith⟩

/-- **A thickened square near one of its points** is a positive box whose last axis is the
direction of the thickening. -/
theorem exists_thickenedBox [IsManifold (𝓡 2) 1 M] [IsManifold J 1 X]
    {oM : Manifold.Orientation (𝓡 2) M} {o : Manifold.Orientation J X} {κ : ℝ × ℝ → M} {q : ℝ × ℝ}
    (hΦ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) J Φ (κ q, 0))
    (hΦo : (oM.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)).PreservesAt o Φ
      (κ q, 0)) (hκ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q)
    (hκo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt oM κ q) :
    ∃ φ : ℝ × ℝ × ℝ → X, φ 0 = Φ (κ q, 0) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
        o φ 0 ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun z => Φ (κ z, 0)) q ((1 : ℝ), (0 : ℝ)) ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun z => Φ (κ z, 0)) q ((0 : ℝ), (1 : ℝ)) ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
        mfderiv 𝓘(ℝ) J (fun t => Φ (κ q, t)) (0 : ℝ) (1 : ℝ) := by
  obtain ⟨hσ, hσd⟩ := preservesAt_shiftedAssoc q
  set σ : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun u => (q + (u.1, u.2.1), u.2.2) with hσdef
  have hσ0 : σ 0 = (q, 0) := by simp [hσdef]
  have hm : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map κ id) (σ 0) := by
    rw [hσ0]; exact hκ.prodMap mdifferentiableAt_id
  have hM : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map κ id ∘ σ) 0 :=
    hm.comp 0 hσd.mdifferentiableAt
  have he : (Prod.map κ id ∘ σ) 0 = (κ q, 0) := by
    rw [Function.comp_apply, hσ0]; rfl
  have hPd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) J Φ ((Prod.map κ id ∘ σ) 0) := he ▸ hΦ
  have ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      o (Φ ∘ (Prod.map κ id ∘ σ)) 0 := by
    refine Manifold.Orientation.PreservesAt.comp (o' := oM.prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)) (he ▸ hΦo) ?_ hPd hM
    refine Manifold.Orientation.PreservesAt.comp ?_ hσ hm hσd.mdifferentiableAt
    rw [hσ0]
    exact hκo.prodMap (Manifold.Orientation.preservesAt_id _ _) hκ mdifferentiableAt_id
  have hsq : ∀ a b : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J (Φ ∘ (Prod.map κ id ∘ σ)) 0 (a, b, 0) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun z => Φ (κ z, 0)) q (a, b) := fun a b => by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ)) (0 : ℝ × ℝ × ℝ) hPd hM
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (0 : ℝ × ℝ × ℝ) hm hσd.mdifferentiableAt
    refine ((DFunLike.congr_fun h1 _).trans (congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ)) J Φ
      ((Prod.map κ id ∘ σ) 0)) (DFunLike.congr_fun h2 (a, b, (0 : ℝ))))).trans
      (Eq.trans ?_ (mfderiv_thickened_square hΦ hκ _).symm)
    rw [hσd.mfderiv, he, hσ0, mfderiv_prodMap hκ mdifferentiableAt_id]
    refine congrArg _ (Prod.ext ?_ ?_)
    · rfl
    · change mfderiv 𝓘(ℝ) 𝓘(ℝ) id (0 : ℝ) (0 : ℝ) = (0 : ℝ)
      exact map_zero _
  refine ⟨Φ ∘ (Prod.map κ id ∘ σ), congrArg Φ he, ho, hsq 1 0, hsq 0 1, ?_⟩
  have hl := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)))).hasMFDerivAt
  have h2 := HasMFDerivAt.comp (g := Φ ∘ (Prod.map κ id ∘ σ)) (0 : ℝ)
    (f := fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) (hPd.comp 0 hM).hasMFDerivAt hl
  have hcurve : (Φ ∘ (Prod.map κ id ∘ σ)) ∘ (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) =
      fun t => Φ (κ q, t) := funext fun t => by simp [σ, Prod.mk_zero_zero]
  rw [hcurve] at h2
  exact (DFunLike.congr_fun h2.mfderiv (1 : ℝ)).symm

end FieldTheoryResults.RTDefect

end
