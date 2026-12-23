/-
The frames of the two ends at the seam of a composite.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.EndFrames
import Canon.Lemmas.SpinTQFT.Rigid.Transport
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.GluingInclusions

/-!
# End frames at a seam

The two inclusions into a composite carry the frame of the outgoing end of the first bordism and
the frame of the incoming end of the second, made from one frame of the middle surface, to one
frame.

## Main results

* `Canon.Bordism.push_gluing_outFrame`
-/

open scoped Manifold ContDiff
open Module Set Function Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.Bordism

theorem negHalfLineBasis_apply (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    BordismB.negHalfLineBasis i = -BordismB.halfLineBasis i := by
  rw [BordismB.negHalfLineBasis, Basis.unitsSMul_apply,
    show i = ⟨0, by simp⟩ from Fin.ext (by have := i.2; simp at this ⊢; omega), update_self]
  simp

variable {S T U : BordismB.ClosedOrientedManifold 2}

/-- The inclusion of the first bordism preserves orientation, also at the seam. -/
theorem preserves_gluing_inl {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y)
    (W' : Bordism Y Z) :
    W.orientationB.Preserves (W.comp W').orientationB (W.gluing W').inl :=
  (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    (W.isOrientationPreserving_gluing_inl W')

/-- The inclusion of the second bordism preserves orientation, also at the seam. -/
theorem preserves_gluing_inr {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y)
    (W' : Bordism Y Z) :
    W'.orientationB.Preserves (W.comp W').orientationB (W.gluing W').inr :=
  (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    (W.isOrientationPreserving_gluing_inr W')

theorem contMDiff_one_gluing_inl {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y)
    (W' : Bordism Y Z) :
    ContMDiff (collarModel 2) (collarModel 2) 1 (W.gluing W').inl :=
  (W.contMDiff_gluing_inl W').of_le (by simp)

theorem contMDiff_one_gluing_inr {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y)
    (W' : Bordism Y Z) :
    ContMDiff (collarModel 2) (collarModel 2) 1 (W.gluing W').inr :=
  (W.contMDiff_gluing_inr W').of_le (by simp)

variable (W : Bordism S.toOther T.toOther) (W' : Bordism T.toOther U.toOther)

/-- At the seam the two normals go to one vector and tangent vectors of the surface go to one. -/
theorem tangentMap_gluing_collar (y : T.carrier) (a : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    tangentMap ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) ((W.gluing W').inl ∘ W.outCollar ∘ Prod.swap)
        ⟨(0, y), (-a, w)⟩ =
      tangentMap ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) ((W.gluing W').inr ∘ W'.inCollar ∘ Prod.swap)
        ⟨(0, y), (a, w)⟩ := by
  let G := W.gluing W'
  let h : EuclideanHalfSpace 1 → ℝ := Canon.Manifold.halfLineCoord
  let σ₁ : EuclideanHalfSpace 1 × T.carrier → T.carrier × ℝ := fun z => (z.2, -h z.1)
  let σ₂ : EuclideanHalfSpace 1 × T.carrier → T.carrier × ℝ := fun z => (z.2, h z.1)
  have e₁ : G.inl ∘ W.outCollar ∘ Prod.swap = G.seam ∘ σ₁ :=
    funext fun z => G.inl_collar₁ z.2 z.1
  have e₂ : G.inr ∘ W'.inCollar ∘ Prod.swap = G.seam ∘ σ₂ :=
    funext fun z => G.inr_collar₂ z.2 z.1
  rw [e₁, e₂]
  have hh : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun z : EuclideanHalfSpace 1 × T.carrier => h z.1) (0, y) :=
    ((Canon.Manifold.contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero).comp _
      mdifferentiableAt_fst
  have hs : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2)
      (fun z : EuclideanHalfSpace 1 × T.carrier => z.2) (0, y) := mdifferentiableAt_snd
  have hσ₁ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) σ₁ (0, y) :=
    hs.prodMk hh.neg
  have hσ₂ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) σ₂ (0, y) :=
    hs.prodMk hh
  have hseam : ∀ x, MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (collarModel 2) G.seam x := fun x =>
    (G.isLocalDiffeomorph_seam x).mdifferentiableAt (by simp)
  rw [tangentMap_comp_at _ (hseam _) hσ₁, tangentMap_comp_at _ (hseam _) hσ₂]
  refine congrArg _ (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · show ((y, -h 0) : T.carrier × ℝ) = (y, h 0)
    simp [h]
  · show mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) σ₁ (0, y) (-a, w) =
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) σ₂ (0, y) (a, w)
    have hn : mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
        (fun z : EuclideanHalfSpace 1 × T.carrier => -h z.1) (0, y) =
        -mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
          (fun z : EuclideanHalfSpace 1 × T.carrier => h z.1) (0, y) := mfderiv_neg
    let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) h 0
    have hD : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2),
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
          (fun z : EuclideanHalfSpace 1 × T.carrier => h z.1) (0, y) v = D v.1 := fun v =>
      (DFunLike.congr_fun (mfderiv_comp (0, y) ((Canon.Manifold.contMDiff_halfLineCoord
        (n := 1)).mdifferentiableAt one_ne_zero) mdifferentiableAt_fst) v).trans
        (congrArg D (DFunLike.congr_fun (mfderiv_fst (x := ((0 : EuclideanHalfSpace 1), y))) v))
    have h₁ := DFunLike.congr_fun (hs.mfderiv_prod hh.neg) (-a, w)
    have h₂ := DFunLike.congr_fun (hs.mfderiv_prod hh) (a, w)
    refine h₁.trans ?_
    refine Eq.trans ?_ h₂.symm
    have hw : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2),
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) (fun z : EuclideanHalfSpace 1 × T.carrier => z.2)
          (0, y) v = v.2 := fun v =>
      DFunLike.congr_fun (mfderiv_snd (x := ((0 : EuclideanHalfSpace 1), y))) v
    refine Prod.ext ((hw (-a, w)).trans (hw (a, w)).symm) ?_
    refine ((DFunLike.congr_fun hn (-a, w)).trans (congrArg Neg.neg (hD (-a, w)))).trans ?_
    refine Eq.trans ?_ (hD (a, w)).symm
    show -D (-a) = D a
    rw [map_neg, neg_neg]

/-- **The two inclusions carry the two end frames of one frame of the middle surface to one
frame.** -/
theorem push_gluing_outFrame (p : _root_.Manifold.OrientedFrameBundle T.orientation) :
    push (W.preserves_gluing_inl W') (W.contMDiff_one_gluing_inl W') (W.outFrame p) =
      push (W.preserves_gluing_inr W') (W.contMDiff_one_gluing_inr W') (W'.inFrame p) := by
  have hd₁ : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) (W.outCollar ∘ Prod.swap) :=
    (isLocalDiffeomorph_comp_swap W.isLocalDiffeomorph_outCollar).mdifferentiable (by simp)
  have hd₂ : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) (W'.inCollar ∘ Prod.swap) :=
    (isLocalDiffeomorph_comp_swap W'.isLocalDiffeomorph_inCollar).mdifferentiable (by simp)
  refine Subtype.ext (Prod.ext ((W.gluing W').inl_collar_zero p.1.1) (funext fun k => ?_))
  show tangentMap (collarModel 2) (collarModel 2) (W.gluing W').inl
      (tangentMap ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) (W.outCollar ∘ Prod.swap)
        ((slice T.orientation 0 BordismB.negHalfLineBasis
          BordismB.orientation_negHalfLineBasis p).1.2 (Fin.cast finrank_collar_eq.symm k))) =
    tangentMap (collarModel 2) (collarModel 2) (W.gluing W').inr
      (tangentMap ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) (W'.inCollar ∘ Prod.swap)
        ((slice T.orientation 0 BordismB.halfLineBasis
          BordismB.orientation_halfLineBasis p).1.2 (Fin.cast finrank_collar_eq.symm k)))
  rw [← tangentMap_comp_at _ ((W.contMDiff_one_gluing_inl W').mdifferentiable one_ne_zero _)
      (hd₁ _), ← tangentMap_comp_at _
      ((W.contMDiff_one_gluing_inr W').mdifferentiable one_ne_zero _) (hd₂ _)]
  obtain ⟨l, hl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2))).surjective (Fin.cast finrank_collar_eq.symm k)
  rw [← hl]
  cases l with
  | inl i =>
    rw [slice_inl, slice_inl, negHalfLineBasis_apply]
    exact W.tangentMap_gluing_collar W' _ _ _
  | inr i =>
    rw [slice_inr, slice_inr]
    have h := W.tangentMap_gluing_collar W' p.1.1 0 (vec p i)
    rw [neg_zero] at h
    exact h

end Canon.Bordism

end
