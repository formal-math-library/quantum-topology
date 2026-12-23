import Canon.HigherFusion.Ribbon.Proofs.FrameLabels
import Canon.TangleGeneral.Generation.Proofs.Boxmove

/-!
# Moving tangles labelled by frames along the box coordinates

A move of the box coordinates carries tangles labelled by frames of their normal planes along: a
frame, a linear map that kills exactly the tangent space, is composed with the diagonal derivative
of the move.

## Main definitions

* `HigherFusion.moveLabelled`: the family moved.

## Main results

* `HigherFusion.moveLabelled_spatial`, `HigherFusion.moveLabelled_of_forall_eq`.
-/

open HigherBord HigherTangle TangleGeneral.Generation TangleGeneral.Labels

noncomputable section

namespace HigherFusion

variable {k n l m : ℕ} {K K' : Fin (k + n) → ℕ} (φ : BoxMove (k + n) l)

/-- The derivative of a move at a point, as a map of space to itself. -/
def stretchMap (s : ExtSimplex l) (v : TangleSpace k n) : TangleSpace k n →L[ℝ] TangleSpace k n :=
  (diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v) :
    TangleSpace k n →L[ℝ] TangleSpace k n)

/-- A family of labelled tangles moved along the box coordinates. -/
def moveLabelled (σ : LabelledSimplex (normalPlane k n) K l) :
    LabelledSimplex (normalPlane k n) K l where
  toPBordSimplex := φ.moveFamily σ.toPBordSimplex
  isSubmanifold s v hv := by
    obtain ⟨F, hF⟩ := σ.isSubmanifold s (φ.mapV s v) hv
    exact ⟨_, isLocalEquationAt_self_iff.2
      (φ.exists_isLocalEquation_preimage_mapV s (isLocalEquationAt_self_iff.1 hF))⟩
  label := ⟨fun q => ⟨(σ.label ⟨(φ.mapV q.1.2 q.1.1, q.1.2), q.2⟩).1.comp
      (stretchMap φ q.1.2 q.1.1), injective_adjoint_of_surjective
        ((surjective_frame _).comp (diagEquiv _ (φ.stretch_ne_zero q.1.2 q.1.1)).surjective)⟩, by
    refine Continuous.subtype_mk (Continuous.clm_comp ?_ ?_) _
    · exact continuous_subtype_val.comp (σ.label.continuous.comp
        (((φ.continuous_mapV (continuous_snd.comp continuous_subtype_val)
          (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    · exact φ.continuous_stretch (continuous_snd.comp continuous_subtype_val)
        (continuous_fst.comp continuous_subtype_val)⟩
  toSubmodule_label q := by
    obtain ⟨F, hF⟩ := σ.isSubmanifold q.1.2 (φ.mapV q.1.2 q.1.1) q.2
    rw [toSubmodule_normalPlane, StableFraming.gaussPlane_self]
    change _ = (tangentSpace (φ.mapV q.1.2 ⁻¹' fibre σ.M q.1.2) q.1.1)ᗮ
    rw [φ.tangentSpace_preimage_mapV q.1.2 q.2 (isLocalEquationAt_self_iff.1 hF),
      ← ker_label σ ⟨(φ.mapV q.1.2 q.1.1, q.1.2), q.2⟩]
    rfl

/-- Moves of labelled tangles commute with restriction of the parameter. -/
theorem moveLabelled_spatial (f : Fin (m + 1) → Fin (l + 1))
    (σ : LabelledSimplex (normalPlane k n) K l) :
    (moveLabelled φ σ).spatial f = moveLabelled (φ.spatial f) (σ.spatial f) :=
  LabelledSimplex.ext_label (φ.moveFamily_spatial f σ.toPBordSimplex) fun _ _ _ => rfl

/-- A move that changes no coordinate changes no labelled family. -/
theorem moveLabelled_of_forall_eq (h : ∀ i s t, φ.toFun i s t = t)
    (σ : LabelledSimplex (normalPlane k n) K l) : moveLabelled φ σ = σ := by
  have hinv : ∀ i s u, φ.inv i s u = u := fun i s u => (h i s _).symm.trans (φ.toFun_inv i s u)
  refine LabelledSimplex.ext_label (PBordSimplex.ext (funext fun i => IntSimplex.ext
    (funext fun j => funext fun s => hinv i s _) (funext fun j => funext fun s => hinv i s _))
      (Set.ext fun x => ?_)) fun q hq hq' => Subtype.ext ?_
  · change φ.pullback x ∈ σ.M ↔ x ∈ σ.M
    simp [BoxMove.pullback, h]
  · have hfun : ∀ i s, φ.toFun i s = fun t => t := fun i s => funext (h i s)
    have h0 : φ.mapV q.2 q.1 = q.1 := by
      ext i
      rcases i with i | j
      · rfl
      · exact h j q.2 _
    have hl : σ.label ⟨(φ.mapV q.2 q.1, q.2), hq⟩ = σ.label ⟨q, hq'⟩ :=
      σ.label_congr (Prod.ext h0 rfl)
    change (σ.label ⟨(φ.mapV q.2 q.1, q.2), hq⟩).1.comp (stretchMap φ q.2 q.1) = _
    rw [hl]
    refine ContinuousLinearMap.ext fun u => congrArg (σ.label ⟨q, hq'⟩).1 ?_
    ext i
    rcases i with i | j <;> simp [stretchMap, BoxMove.stretch, hfun]

end HigherFusion

end
