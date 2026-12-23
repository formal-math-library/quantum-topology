/-
The banded graph knot of a coloured trace as a framed knot in a standard setting.
-/
import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Bridge.Proofs.WRT.LinkTraceValue
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# A model of a banded graph knot for computing its traces

A banded knot of an element of the fundamental group of a closed surface, in an oriented product
of the surface and the circle, is a framed graph knot in `X × Circle` for a copy `X` of the
surface in `Type`, and the values of its normalised trace at the complex roots are the values of
the functional of the product on that knot threaded by the colour, over the value on the empty
link.

## Main results

* `Knot.Tube.IsGraphOf.exists_isGraphKnot_model`: the model.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Knot.Tube.IsGraphOf

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A banded knot of an element, coloured by `n ≥ 1`, has a model in `X × Circle`: a framed graph
knot, whose threaded values are the values of the normalised trace times the empty value. -/
theorem exists_isGraphKnot_model {g : ℕ} (Sg : Surface.ClosedOriented S g) {x₀ : S}
    {γ : FundamentalGroup S x₀} {o : Manifold.Orientation (𝓡 3) M} {φ : M → S × Circle}
    (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K} (hK : TK.IsGraphOf (𝓡 2) φ γ) {n : ℕ}
    (hn : 0 < n) :
    ∃ (X : Canon.ClosedOrientedManifold 2) (_ : ConnectedSpace X.carrier)
      (N : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace N.carrier)
      (e : (X.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
      (x₁ : X.carrier) (γ₁ : FundamentalGroup X.carrier x₁)
      (L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle)),
      Canon.IsSurfaceOfType g 0 X.carrier ∧
      Canon.IsOrientationPreserving (X.orientation.prod Canon.TQFT.circleOrientation)
        N.orientation e ∧
      Canon.IsGraphKnot x₁ γ₁ L ∧
      ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ) (t : F),
        WRT.IsColouredLinkTrace A r o TK (fun _ => n) t →
        ∀ (f : F →+* ℂ) (a : ℂˣ), a = Units.map (f : F →* ℂ) A →
        IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) →
        ∀ (Φ : Canon.SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ),
          (∀ (K' : Canon.FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) a K' v →
            v = Φ (Canon.SkeinModule.mk N.orientation ℂ a K')) →
          f t * Φ (Canon.SkeinModule.mk N.orientation ℂ a (Canon.FramedLink.emptyLink _ _)) =
            Φ (Canon.SkeinModule.threadEach N.orientation a (L.map e.contMDiff e.injective
                fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)
              fun _ => Chebyshev.S ℂ ((n - 1 : ℕ) : ℤ)) := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨⟨ψ, rfl⟩, hor⟩ := hφ
  obtain ⟨-, c, -, hc⟩ := hK
  have : T2Space M := ψ.toHomeomorph.symm.t2Space
  have : CompactSpace M := ψ.toHomeomorph.symm.compactSpace
  obtain ⟨N, Φ, hΦ⟩ := o.exists_closedOrientedManifold
  obtain ⟨X, Ψ, hΨ⟩ := Sg.orientation.exists_closedOrientedManifold_other
    (m := 2) finrank_euclideanSpace_fin
  have : ConnectedSpace X.carrier := Ψ.toHomeomorph.surjective.connectedSpace Ψ.continuous
  let e : (X.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier :=
    (Ψ.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).trans (ψ.symm.trans Φ)
  have : ConnectedSpace N.carrier := e.toHomeomorph.surjective.connectedSpace e.continuous
  have he : Canon.IsOrientationPreserving (X.orientation.prod Canon.TQFT.circleOrientation)
      N.orientation e := by
    have h₁ : ((Manifold.Orientation.ofOther X.orientation).prod
        Surface.circleOrientation).Preserves (Sg.orientation.prod Surface.circleOrientation)
        (Ψ.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)) :=
      hΨ.diffeomorph_symm.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _)
        (Ψ.symm.mdifferentiable (by simp)) mdifferentiable_id
    have h := (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (h₁.diffeomorph_trans ((hor.diffeomorph_symm (f := ψ)).diffeomorph_trans hΦ))
    rwa [Manifold.Orientation.toOther_prod, Surface.toOther_circleOrientation,
      Manifold.Orientation.toOther_ofOther, Manifold.Orientation.toOther_ofOther] at h
  let TN := TK.map Φ Φ.contMDiff Φ.injective
    fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  let L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle) :=
    TN.radiusLink.map e.symm.contMDiff e.symm.injective
      fun x => (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hLe : L.map e.contMDiff e.injective
      (fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective) = TN.radiusLink := by
    have key : ∀ (i : Fin TN.radiusLink.numComponents) (t : ℝ),
        tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) e
          (tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 1)) e.symm (TN.radiusLink.band i t)) =
        TN.radiusLink.band i t := fun i t => by
      rw [← tangentMap_comp_at _ (e.mdifferentiable (by simp) _)
        (e.symm.mdifferentiable (by simp) _), show ⇑e ∘ ⇑e.symm = id from
          funext e.apply_symm_apply, tangentMap_id, id_eq]
    simp only [L, Canon.FramedLink.map]
    congr 1
    funext i t
    exact key i t
  let c' : C(Circle, X.carrier) := ⟨fun z => Ψ (c z), Ψ.continuous.comp c.continuous⟩
  refine ⟨X, ‹_›, N, ‹_›, e, c' 1, _, L,
    (Sg.isOfType.of_homeomorph Ψ.toHomeomorph).isSurfaceOfType, he,
    ⟨rfl, fun t => c' (Circle.exp (2 * Real.pi * t)), FundamentalGroup.circleLoop c',
      fun i t => ?_, fun _ => rfl, rfl⟩, fun F _ A r t ht f a hfa ha Z hZ => ?_⟩
  · obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    show Prod.map Ψ id (ψ (Φ.symm (Φ (TK 0 (2 * Real.pi * t, 0))))) = _
    rw [Φ.symm_apply_apply, TK.core, hc]
    rfl
  · rw [hLe]
    have h := (ht.map Φ hΦ).map_mul_apply_emptyLink f hfa ha Z hZ
    rwa [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega] at h

end Knot.Tube.IsGraphOf
