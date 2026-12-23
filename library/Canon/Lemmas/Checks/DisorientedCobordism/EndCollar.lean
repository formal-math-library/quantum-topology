/-
Collars of the ends of a disoriented surface in the surface cut open.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.EndCurve
import Canon.Lemmas.Manifold.CollarSubset
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Collars of the ends

The intervals and circles of the ends of a smooth disoriented surface have collars in the surface
cut open.  Those of the source preserve orientation and those of the target reverse it.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.exists_endCollars`: the collars.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T}

/-- **The orientation of a collar of an end.**  A map of a half-open strip, whose bottom runs along
the boundary, preserves orientation if the bottom is directed against the boundary of the region,
and reverses it otherwise. -/
theorem preservesAt_of_directedAlong {G : EuclideanHalfSpace 1 × ℝ → Cover (𝓡∂ 2) M.carrier} {t : ℝ}
    (hG : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) G (halfLineMk 0, t))
    (hbij : Bijective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) G (halfLineMk 0, t)))
    (hK : G (halfLineMk 0, t) ∈ M.piece.carrier)
    (hb : ∀ᶠ s in 𝓝 t, (𝓡∂ 2).IsBoundaryPoint (G (halfLineMk 0, s))) {x : M.carrier} {b : Bool}
    {v : EuclideanSpace ℝ (Fin 2)} (hx : Cover.proj (G (halfLineMk 0, t)) = x)
    (hv : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => G (halfLineMk 0, s)) t (1 : ℝ) = v)
    (h : DirectedAlong M.disorientation x v b) :
    (BordismB.halfLine.prod lineOrientation).PreservesAt
      (if b then -Cover.orientation else Cover.orientation) G (halfLineMk 0, t) := by
  subst hx
  obtain ⟨hs, e, he0, he1, hb'⟩ := h
  have hdim : finrank ℝ ℝ + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_self, finrank_euclideanSpace_fin]
  let o : Manifold.Orientation (𝓡∂ 2) (Cover (𝓡∂ 2) M.carrier) := Cover.orientation
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let B : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let C : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    e.reindex (finCongr finrank_euclideanSpace_fin.symm)
  let ξ := G (halfLineMk 0, t)
  have hs' := (chartAt (EuclideanHalfSpace 2) ξ).open_source.mem_nhds (mem_chart_source _ ξ)
  have hf : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun η => ℓ (extChartAt (𝓡∂ 2) ξ η)) ξ ℓ := by
    have h1 := ((contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := ξ) (n := 1)).contMDiffAt
      hs').mdifferentiableAt one_ne_zero |>.hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h1
    exact ℓ.hasFDerivAt.hasMFDerivAt.comp ξ h1
  have hℓ := mfderiv_bottom_eq_zero_and_pos hG hbij.2 hf.mdifferentiableAt hf.mfderiv.symm
    (fun h => one_ne_zero (α := ℝ) (by
      simpa [ℓ] using DFunLike.congr_fun h (EuclideanSpace.single 0 1)))
    (by
      have hc : ContinuousAt (fun s => G (halfLineMk 0, s)) t :=
        hG.continuousAt.comp (Continuous.prodMk_right _).continuousAt
      filter_upwards [hb, hc.eventually hs'] with s h1 h2
      exact (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero h2).1 h1)
    (Eventually.of_forall fun p => (chartAt (EuclideanHalfSpace 2) ξ (G p)).2)
  have hCe : ∀ k, C k = e ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).symm k) :=
    fun k => Basis.reindex_apply e _ k
  have hC0 : ℓ (C (Fin.cast hdim 0)) < 0 := by
    rw [hCe]
    exact ((isOutwardPointing_iff_apply_zero_neg _ _).1 he0).2
  have hC : ∀ i : Fin (finrank ℝ ℝ), C (Fin.cast hdim i.succ) =
      mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) G (halfLineMk 0, t)
        ((0, B i) : EuclideanSpace ℝ (Fin 1) × ℝ) := fun i => by
    have hi : (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).symm
        (Fin.cast hdim i.succ) = 1 := by
      ext
      simp
    have hB : B i = 1 := by simp [B]
    rw [hCe, hi, hB]
    exact he1.trans (hv.symm.trans (mfderiv_bottom hG 1).symm)
  have key := preservesAt_neg_iff_of_covector (oP := lineOrientation) (o := o) hbij ℓ hℓ.1 hℓ.2 hdim
    B C hC0 hC
  have h1 : C.orientation = o.toFun ξ ↔ b = true := by
    refine Iff.trans (Eq.congr_right ?_) hb'
    exact (mem_piece_iff hs).1 hK
  rw [iff_true_left (show B.orientation = lineOrientation.toFun t from rfl), h1] at key
  cases b
  · exact (Manifold.Orientation.preservesAt_or_neg _ _ hbij).resolve_right
      fun h => Bool.false_ne_true (key.1 h)
  · exact key.2 rfl

/-- **The orientation of a collar of an end**: it preserves orientation if the end is directed
against the boundary of the region, and reverses it otherwise. -/
theorem preserves_of_directedAlong {Y : CompactOrientedCurve} [PreconnectedSpace Y.carrier]
    {H : EuclideanHalfSpace 1 × Y.carrier → M.piece.Surface}
    (hH : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ H)
    (hb : ∀ y, H (halfLineMk 0, y) ∈ M.piece.boundaryFace) {p : ℝ → Y.carrier} {t : ℝ}
    (hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) p t)
    (hpo : lineOrientation.PreservesAt Y.orientation p t) {γ : ℝ → M.carrier}
    (hγ : (fun s => Cover.proj (M.piece.val (H (halfLineMk 0, p s)))) =ᶠ[𝓝 t] γ) {b : Bool}
    (h : DirectedAlong M.disorientation (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) b) :
    (BordismB.halfLine.prod Y.orientation).Preserves
      (if b then -M.piece.orientation Cover.orientation
        else M.piece.orientation Cover.orientation) H := by
  have hHd : MDifferentiable quarterPlane (𝓠 2) H := hH.mdifferentiable (by simp)
  have hvd : MDifferentiable (𝓠 2) (𝓡∂ 2) M.piece.val :=
    NeatPiece.contMDiff_val.mdifferentiable (by simp)
  have hq : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) quarterPlane
      (Prod.map (id : EuclideanHalfSpace 1 → _) p) (halfLineMk 0, t) :=
    mdifferentiableAt_id.prodMap hp
  have hqo : (BordismB.halfLine.prod lineOrientation).PreservesAt
      (BordismB.halfLine.prod Y.orientation) (Prod.map id p) (halfLineMk 0, t) :=
    (Manifold.Orientation.preservesAt_id _ _).prodMap hpo mdifferentiableAt_id hp
  let G : EuclideanHalfSpace 1 × ℝ → Cover (𝓡∂ 2) M.carrier := M.piece.val ∘ H ∘ Prod.map id p
  have hGd : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) G (halfLineMk 0, t) :=
    (hvd _).comp _ ((hHd _).comp _ hq)
  have hGb : Bijective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) G (halfLineMk 0, t)) := by
    obtain ⟨A, hA, -⟩ := hqo
    rw [mfderiv_comp _ (hvd _) ((hHd _).comp _ hq), mfderiv_comp _ (hHd _) hq]
    exact (NeatPiece.bijective_mfderiv_val _).comp
      ((hH.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp ((funext hA) ▸ A.bijective))
  have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => G (halfLineMk 0, s)) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) := by
    let g : ℝ → Cover (𝓡∂ 2) M.carrier := fun s => G (halfLineMk 0, s)
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g t :=
      hGd.comp t (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have h1 := mfderiv_comp t ((Cover.contMDiff_proj (n := 1) _).mdifferentiableAt one_ne_zero) hg
    have h2 := DFunLike.congr_fun (h1.symm.trans hγ.mfderiv_eq) 1
    exact (DFunLike.congr_fun (Cover.mfderiv_proj (g t)) _).symm.trans h2
  have key := preservesAt_of_directedAlong hGd hGb (NeatPiece.val_mem _)
    (Eventually.of_forall fun s => hb _) hγ.self_of_nhds hv h
  rintro ⟨s, y⟩
  refine (?_ : (BordismB.halfLine.prod Y.orientation).PreservesAt _ H (halfLineMk 0, p t))
    |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun p _ => hH p) (mem_univ _) (mem_univ _)
  have hvo : (if b then -M.piece.orientation Cover.orientation else
      M.piece.orientation Cover.orientation).PreservesAt
      (if b then -Cover.orientation else Cover.orientation) M.piece.val
        (H (halfLineMk 0, p t)) := by
    cases b
    exacts [M.piece.preserves_val _ _,
      Manifold.Orientation.preservesAt_neg_neg_iff.2 (M.piece.preserves_val _ _)]
  refine hvo.of_comp_left ?_ (hvd _) (hHd _)
  exact hqo.of_comp_right (ψ := M.piece.val ∘ H) key ((hvd _).comp _ (hHd _)) hq

end ClarkMorrisonWalker.SmoothCobordism
