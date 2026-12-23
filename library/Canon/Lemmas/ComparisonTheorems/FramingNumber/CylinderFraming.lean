/-
Framings of the two ends of a cylinder over a framed three-manifold.
-/
import Canon.Lemmas.Manifold.CylinderBounding
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.FramingNumber
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Framings of the ends of a cylinder

The cylinder `[0, 1] × X` over a closed oriented three-manifold `X` is bounded by `X` reversed and
`X`.  A framing `F` of `X`, and `-F` on the reversed copy, form a framing of the boundary.  Another
one is its product with a positive function.
-/

open Module Set Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]

/-- The framing `-F` on one copy of a manifold and `F` on another. -/
def endsFrame (F : (p : X) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    (p : X ⊕ X) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p
  | .inl x => (LinearEquiv.neg ℝ).trans (F x)
  | .inr x => F x

variable {o : Manifold.Orientation (𝓡 3) X}
  {F : (p : X) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The two framings are positive and continuous, for the opposite orientation of the first copy. -/
theorem isFraming_endsFrame (hF : IsFraming o F) : IsFraming ((-o).sum o) (endsFrame F) := by
  refine ⟨?_, ?_⟩
  · have hl : Continuous fun q : X × EuclideanSpace ℝ (Fin 3) =>
        (⟨Sum.inl q.1, F q.1 (-q.2)⟩ : TangentBundle (𝓡 3) (X ⊕ X)) := by
      refine (((ContMDiff.inl (n := ∞) (I := 𝓡 3) (M := X) (M' := X)).continuous_tangentMap
        (by simp)).comp (hF.1.comp (continuous_fst.prodMk continuous_snd.neg))).congr fun q => ?_
      exact congrArg (TotalSpace.mk _) (DFunLike.congr_fun (mfderiv_sumInl (p := Sum.inl q.1)) _)
    have hr : Continuous fun q : X × EuclideanSpace ℝ (Fin 3) =>
        (⟨Sum.inr q.1, F q.1 q.2⟩ : TangentBundle (𝓡 3) (X ⊕ X)) := by
      refine (((ContMDiff.inr (n := ∞) (I := 𝓡 3) (M := X) (M' := X)).continuous_tangentMap
        (by simp)).comp hF.1).congr fun q => ?_
      exact congrArg (TotalSpace.mk _) (DFunLike.congr_fun mfderiv_sumInr _)
    refine ((hl.sumElim hr).comp Homeomorph.sumProdDistrib.continuous).congr ?_
    rintro ⟨x | x, v⟩ <;> rfl
  · rintro (x | x)
    · have hdet : LinearMap.det ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
        have h : ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
              (-1 : ℝ) • LinearMap.id := LinearMap.ext fun v => by simp
        rw [h, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
        norm_num
      refine (_root_.Manifold.Orientation.map_trans_apply _ (F x) _).trans ?_
      refine (congrArg _ ((_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).2
        hdet)).trans ((_root_.Orientation.map_neg _ _).trans ?_)
      exact congrArg Neg.neg (hF.2 x)
    · exact hF.2 x

/-- The two framings are smooth. -/
theorem isLocalFrameOn_endsFrame (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => F q (EuclideanSpace.single i 1)) univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => endsFrame F q (EuclideanSpace.single i 1)) univ := by
  have hb : ∀ p, (fun i => endsFrame F p (EuclideanSpace.single i 1)) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (endsFrame F p) : Fin 3 → _) :=
    fun p => funext fun i => by simp
  refine ⟨fun {p} _ => ?_, fun {p} _ => ?_, fun i => ?_⟩
  · rw [hb]
    exact Basis.linearIndependent _
  · rw [hb]
    exact (Basis.span_eq _).symm.le
  · have hi : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x : X =>
        (⟨x, F x (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) X) :=
      contMDiffOn_univ.1 (hF.contMDiffOn i)
    have hl := ((ContMDiff.inl (n := ∞) (I := 𝓡 3) (M := X) (M' := X)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp hi.neg_section
    have hr := ((ContMDiff.inr (n := ∞) (I := 𝓡 3) (M := X) (M' := X)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp hi
    refine ((hl.sumElim hr).congr ?_).contMDiffOn
    rintro (x | x)
    · refine congrArg (TotalSpace.mk _) (Eq.trans ?_
        (DFunLike.congr_fun (mfderiv_sumInl (p := Sum.inl x)) _).symm)
      exact map_neg (F x) _
    · refine congrArg (TotalSpace.mk _) (Eq.trans ?_
        (DFunLike.congr_fun (mfderiv_sumInr (q' := x)) _).symm)
      rfl

/-- A framing multiplied by a positive function. -/
def scaledFrame {c : X → ℝ} (hc : ∀ x, 0 < c x)
    (F : (p : X) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : X) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (LinearEquiv.smulOfNeZero ℝ _ (c p) (hc p).ne').trans (F p)

/-- A framing multiplied by a positive continuous function is a framing. -/
theorem isFraming_scaledFrame {c : X → ℝ} (hc : ∀ x, 0 < c x) (hc' : Continuous c)
    (hF : IsFraming o F) : IsFraming o (scaledFrame hc F) := by
  refine ⟨hF.1.comp (continuous_fst.prodMk ((hc'.comp continuous_fst).smul continuous_snd)),
    fun p => ?_⟩
  refine (_root_.Manifold.Orientation.map_trans_apply _ (F p) _).trans
    ((congrArg _ ((_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 ?_)).trans
      (hF.2 p))
  have h : ((LinearEquiv.smulOfNeZero ℝ _ (c p) (hc p).ne' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = c p • LinearMap.id := rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos (hc p) _

/-- A smooth framing multiplied by a positive smooth function is smooth. -/
theorem isLocalFrameOn_scaledFrame {c : X → ℝ} (hc : ∀ x, 0 < c x)
    (hc' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c)
    (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => F q (EuclideanSpace.single i 1)) univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => scaledFrame hc F q (EuclideanSpace.single i 1)) univ := by
  have hb : ∀ p, (fun i => scaledFrame hc F p (EuclideanSpace.single i 1)) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (scaledFrame hc F p) : Fin 3 → _) :=
    fun p => funext fun i => by simp
  refine ⟨fun {p} _ => ?_, fun {p} _ => ?_, fun i => ?_⟩
  · rw [hb]
    exact Basis.linearIndependent _
  · rw [hb]
    exact (Basis.span_eq _).symm.le
  · exact (hc'.contMDiffOn.smul_section (hF.contMDiffOn i)).congr fun p _ =>
      congrArg (TotalSpace.mk _) (map_smul (F p) _ _)

/-- The first vector of a framing does not vanish in a bounding manifold. -/
theorem mfderiv_collarFrame_ne_zero (W : BordismB.Bounding (𝓡 3) X o)
    (F : (p : X) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : X) :
    mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (halfLineMk 0, p)
      (collarFrame F (halfLineMk 0, p) 1) ≠ 0 := fun h => by
  have h₁ : collarFrame F (halfLineMk 0, p) 1 = 0 :=
    ((W.isLocalDiffeomorph_collar _).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1
      ((DFunLike.congr_fun
        ((W.isLocalDiffeomorph_collar _).mfderivToContinuousLinearEquiv_coe (by simp)) _).trans h)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
    ((F p).map_eq_zero_iff.1 (congrArg Prod.snd h₁))

/-- The first vector of a framing multiplied by a positive function, in a bounding manifold. -/
theorem mfderiv_collarFrame_scaledFrame (W : BordismB.Bounding (𝓡 3) X o)
    (F : (p : X) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) {c : X → ℝ}
    (hc : ∀ x, 0 < c x) (p : X) :
    mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (halfLineMk 0, p)
        (collarFrame (scaledFrame hc F) (halfLineMk 0, p) 1) =
      c p • mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (halfLineMk 0, p)
        (collarFrame F (halfLineMk 0, p) 1) := by
  have h : collarFrame (scaledFrame hc F) (halfLineMk 0, p) 1 =
      c p • collarFrame F (halfLineMk 0, p) 1 :=
    Prod.ext (smul_zero _).symm (map_smul (F p) _ _)
  exact (congrArg _ h).trans (map_smul _ _ _)

end ComparisonTheorems.FramingNumber
