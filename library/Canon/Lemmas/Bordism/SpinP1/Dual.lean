/-
The reversed spin surface with p₁-structure and the bent cylinders.
-/
import Canon.Lemmas.Bordism.P1.Bend
import Canon.Lemmas.Bordism.SpinP1.Sum
import Canon.Lemmas.SpinTQFT.Rigid.BentFrames

/-!
# Reversed surfaces and bent cylinders

The reversed surface carries the `p₁`-structure with the stabilising line turned round, and the
reversed spin structure.  The cylinder over a surface with both ends incoming, or both outgoing,
pairs the reversed surface with the surface.

## Main definitions

* `BordismB.SpinP1Surface.reverse S`: the reversed surface.
* `BordismB.SpinP1Bordism.evaluation h`, `BordismB.SpinP1Bordism.coevaluation h`: the bent
  cylinders.

## Main results

* `BordismB.SpinP1Surface.carries_reverse_reverse`: reversing twice gives the surface back.
-/

open Set Module Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

/-- Negating the `k`-th vector twice gives the frame back. -/
theorem Manifold.OrientedFrameBundle.push_id_eq_negSingle_negSingle {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {o o' o'' : Orientation I M} (ho : ∀ x, o'.toFun x = -o.toFun x)
    (ho' : ∀ x, o''.toFun x = -o'.toFun x) (k : Fin (finrank ℝ E)) (hf : o.Preserves o'' id)
    (hc : ContMDiff I I 1 (id : M → M)) (p : OrientedFrameBundle o) :
    push hf hc p = negSingle ho' k (negSingle ho k p) := by
  refine (isImageFrame_push hf hc p).eq ⟨rfl, fun i => ?_⟩
  rw [negSingle_entry, negSingle_entry, tangentMap_id]
  by_cases h : i = k
  · rw [if_pos h, if_pos h]
    exact congrArg (Bundle.TotalSpace.mk (p.1.2 i).1) (neg_neg (p.1.2 i).2)
  · rw [if_neg h, if_neg h]
    rfl

namespace BordismB

/-- The bordism `W` from `M` to `N` as a bordism from the empty surface to `N ⊔ M̄`. -/
def P1Cobordism.bendIn {M N : P1Surface} (W : P1Cobordism M N) :
    P1Cobordism P1Surface.empty (N.sum M.reverse) where
  bordism := W.bordism.bendIn
  p1Structure := W.p1Structure
  restrict_inCollar y := isEmptyElim y
  restrict_outCollar
    | Sum.inl y, u => (congrArg (fun v => W.p1Structure.toFun _ (0, v)) (stableEndMap_elimCollar_inl
        W.bordism.bendIn.isLocalDiffeomorph_outCollar (-1) y u)).trans (W.restrict_outCollar y u)
    | Sum.inr y, u => by
      refine (congrArg (fun v => W.p1Structure.toFun _ (0, v)) ((stableEndMap_elimCollar_inr
        W.bordism.bendIn.isLocalDiffeomorph_outCollar (-1) y u).trans
          ?_)).trans (W.restrict_inCollar (show M.manifold.carrier from y) (-u.1, u.2))
      exact congrArg (fun a : ℝ => mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.bordism.inCollar
        (halfLineMk 0, y) (EuclideanSpace.single (0 : Fin 1) a, u.2)) (by simp)

namespace SpinP1Surface

/-- The **reversed surface**: the line of the `p₁`-structure is turned round, and a frame of the
spin structure has its first vector negated. -/
abbrev reverse (S : SpinP1Surface) : SpinP1Surface :=
  ⟨S.manifold.reverse, S.p1Structure.reverse, reverseSpin S.spin⟩

/-- Reversing twice gives the surface back. -/
theorem carries_reverse_reverse (S : SpinP1Surface) :
    S.reverse.reverse.Carries S (Diffeomorph.refl (𝓡 2) S.manifold.carrier ∞) := by
  have hf : S.manifold.reverse.reverse.orientation.Preserves S.manifold.orientation
      (Diffeomorph.refl (𝓡 2) S.manifold.carrier ∞) :=
    (congrArg (fun o => Manifold.Orientation.Preserves o S.manifold.orientation id)
      (Manifold.Orientation.neg_neg S.manifold.orientation)).mpr (.id _)
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 (Diffeomorph.refl (𝓡 2) S.manifold.carrier ∞) := contMDiff_id
  have e : RigidSpinStructure.comap hf hc S.spin = reverseSpin (reverseSpin S.spin) :=
    RigidSpinStructure.transport_injective (PathTransport.ext' fun γ =>
      S.spin.transport.toFun_congr _ _ fun t => push_id_eq_negSingle_negSingle
        (o := - -S.manifold.orientation) (o' := -S.manifold.orientation)
        (o'' := S.manifold.orientation)
        (fun x => (neg_neg ((-S.manifold.orientation).toFun x)).symm)
        (fun x => (neg_neg (S.manifold.orientation.toFun x)).symm) _ hf hc (γ t))
  exact ⟨⟨hf, fun y u => congrArg (S.p1Structure.toFun y) (Prod.ext (neg_neg u.1).symm
    (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := y)) u.2))⟩,
    (congrArg (fun τ : RigidSpinStructure S.manifold.reverse.reverse.orientation => τ.IsPullback
      (Diffeomorph.refl (𝓡 2) S.manifold.carrier ∞) S.spin univ) e).mp
        (RigidSpinStructure.isPullback_comap hf hc S.spin)⟩

end SpinP1Surface

namespace SpinP1Bordism

variable {S : SpinP1Surface} {q : RigidSpinStructure (BordismB.cylinder S.manifold).orientation}

/-- The **evaluation**: the cylinder with both ends incoming. -/
def evaluation (h : IsBentProduct S.spin q) : SpinP1Bordism (S.reverse.sum S) SpinP1Surface.empty :=
  ofP1Cobordism (P1Cobordism.cylinder S.toP1Surface).bendOut q
    (IsSpinRestriction.elimCollar
      ((BordismB.cylinder S.manifold).bendOut.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
      (congrArg RigidSpinStructure.transport (RigidSpinStructure.IsPullback.comap_eq _ _
        (S.reverse.isSum_sum S).1.1))
      (congrArg RigidSpinStructure.transport (RigidSpinStructure.IsPullback.comap_eq _ _
        (S.reverse.isSum_sum S).1.2))
      h.isSpinRestriction_outCollar h.1.isSpinRestriction_inCollar)
    (fun p _ _ => ExtendedSurface.isEmpty_surface_empty.elim p.1.1)

/-- The **coevaluation**: the cylinder with both ends outgoing. -/
def coevaluation (h : IsBentProduct S.spin q) :
    SpinP1Bordism SpinP1Surface.empty (S.sum S.reverse) :=
  ofP1Cobordism (P1Cobordism.cylinder S.toP1Surface).bendIn q
    (fun p _ _ => ExtendedSurface.isEmpty_surface_empty.elim p.1.1)
    (IsSpinRestriction.elimCollar
      ((BordismB.cylinder S.manifold).bendIn.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
      (congrArg RigidSpinStructure.transport (RigidSpinStructure.IsPullback.comap_eq _ _
        (S.isSum_sum S.reverse).1.1))
      (congrArg RigidSpinStructure.transport (RigidSpinStructure.IsPullback.comap_eq _ _
        (S.isSum_sum S.reverse).1.2))
      h.1.isSpinRestriction_outCollar h.isSpinRestriction_inCollar)

theorem isEvaluation_evaluation (h : IsBentProduct S.spin q) : S.IsEvaluation (evaluation h) :=
  ⟨_, q, _, _, _, _, fun _ _ => rfl, h.1, rfl⟩

end SpinP1Bordism

end BordismB
