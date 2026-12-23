import Canon.Bridge.Proofs.CyclicExpansion.TracePolynomial
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.WRT.TraceTransport
import Canon.Knot.LoopGraph
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold.Orientation.IsProduct
import Canon.Other.Proofs.Skein.GraphKnot
import Canon.Other.Proofs.TQFT.Circle
import Canon.Surface.ClosedOriented

/-!
# Banded graph knots in the two parts of the library

A banded knot of an element `γ` of the fundamental group of a closed surface `S`, in an oriented
product of `S` and the circle, gives a framed graph knot in `S × Circle` of a conjugate of `γ`
along a path, and a polynomial of the banded knot is the trace polynomial of that framed knot in
a copy of the product in `Type`.

## Main results

* `Surface.toOther_circleOrientation`: the counterclockwise orientations of the circle agree.
* `Knot.Tube.IsGraphOf.exists_isGraphKnot_isTracePolynomial`: the comparison.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

/-- The counterclockwise orientation of the circle is the same in both parts of the library. -/
theorem Surface.toOther_circleOrientation :
    Surface.circleOrientation.toOther = Canon.TQFT.circleOrientation := by
  have h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves
      (Manifold.Orientation.ofOther Canon.TQFT.circleOrientation) Circle.exp := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_ofModel, Manifold.Orientation.toOther_ofOther]
    exact Canon.TQFT.isOrientationPreserving_circleExp
  exact (congrArg Manifold.Orientation.toOther
    (Surface.eq_circleOrientation_of_preserves_circleExp h)).symm

namespace Knot.Tube.IsGraphOf

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A banded knot of `γ` in an oriented product of a closed surface and the circle is, in a copy of
the product in `Type`, the image of a framed graph knot of a conjugate of `γ` along a path. -/
theorem exists_isGraphKnot {g : ℕ} (Sg : Surface.ClosedOriented S g) {x₀ : S}
    {γ : FundamentalGroup S x₀} {o : Manifold.Orientation (𝓡 3) M} {φ : M → S × Circle}
    (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K} (hK : TK.IsGraphOf (𝓡 2) φ γ) :
    ∃ (x₁ : S) (q : Path x₀ x₁) (N : Canon.ClosedOrientedManifold 3)
      (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier)
      (e : (S × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
      (L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (S × Circle)),
      o.Preserves (Manifold.Orientation.ofOther N.orientation) Φ ∧
      Canon.IsOrientationPreserving (Sg.orientation.toOther.prod Canon.TQFT.circleOrientation)
        N.orientation e ∧
      Canon.IsGraphKnot x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ) L ∧
      L.map e.contMDiff e.injective
        (fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective) =
        (TK.map Φ Φ.contMDiff Φ.injective
          fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective).radiusLink := by
  have := Sg.isOfType.compactSpace
  obtain ⟨⟨ψ, rfl⟩, hor⟩ := hφ
  obtain ⟨-, c, ⟨q, hq⟩, hc⟩ := hK
  have : T2Space M := ψ.toHomeomorph.symm.t2Space
  have : CompactSpace M := ψ.toHomeomorph.symm.compactSpace
  obtain ⟨N, Φ, hΦ⟩ := o.exists_closedOrientedManifold
  let e : (S × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier := ψ.symm.trans Φ
  let TN := TK.map Φ Φ.contMDiff Φ.injective
    fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  let L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (S × Circle) :=
    TN.radiusLink.map e.symm.contMDiff e.symm.injective
      fun x => (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨c 1, q, N, Φ, e, L, hΦ, ?_, ⟨rfl, fun t => c (Circle.exp (2 * Real.pi * t)),
    FundamentalGroup.circleLoop c, fun i t => ?_, fun t => rfl, hq.symm⟩, ?_⟩
  · have h := (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      ((hor.diffeomorph_symm (f := ψ)).diffeomorph_trans hΦ)
    rwa [Manifold.Orientation.toOther_prod, Surface.toOther_circleOrientation,
      Manifold.Orientation.toOther_ofOther] at h
  · obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    show ψ (Φ.symm (Φ (TK 0 (2 * Real.pi * t, 0)))) = _
    rw [Φ.symm_apply_apply, TK.core, hc]
  · have key : ∀ (i : Fin TN.radiusLink.numComponents) (t : ℝ),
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

/-- A banded knot of `γ` in an oriented product of a closed surface and the circle gives a framed
graph knot of a conjugate of `γ` along a path, whose trace polynomials at the colour `n ≥ 1` include
the polynomial of every cyclic expansion of traces of the banded knot with the colour `n`. -/
theorem exists_isGraphKnot_isTracePolynomial {g : ℕ} (Sg : Surface.ClosedOriented S g) {x₀ : S}
    {γ : FundamentalGroup S x₀} {o : Manifold.Orientation (𝓡 3) M} {φ : M → S × Circle}
    (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K} (hK : TK.IsGraphOf (𝓡 2) φ γ) {n : ℕ}
    (hn : 0 < n) :
    ∃ (x₁ : S) (q : Path x₀ x₁) (N : Canon.ClosedOrientedManifold 3)
      (e : (S × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
      (L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (S × Circle)),
      Canon.IsOrientationPreserving (Sg.orientation.toOther.prod Canon.TQFT.circleOrientation)
        N.orientation e ∧
      Canon.IsGraphKnot x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ) L ∧
      ∀ (P : LaurentPolynomial ℤ)
        (tr : (p : ℕ) → AdjoinRoot (Polynomial.cyclotomic (2 * p) ℚ)),
        CyclicExpansion.HasCyclicExpansionWith tr P →
        (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ))ˣ,
          (A : AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
          WRT.IsColouredLinkTrace A r o TK (fun _ => n) (tr (2 * r))) →
        ∃ (D : Canon.LinkDiagram) (S' : Finset D.Component),
          N.IsTracePolynomial (L.map e.contMDiff e.injective
            fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective) D S' n P := by
  have := Sg.isOfType.connectedSpace
  obtain ⟨x₁, q, N, Φ, e, L, hΦ, he, hL, hLe⟩ := hK.exists_isGraphKnot Sg hφ
  have : ConnectedSpace N.carrier := e.toHomeomorph.surjective.connectedSpace e.continuous
  refine ⟨x₁, q, N, e, L, he, hL, fun P tr hP htr => ?_⟩
  obtain ⟨D, S', hD⟩ := N.exists_isLinkPresentedBy _
  exact ⟨D, S', hD, hP.isTracePolynomial hn (fun r hr A hA => (htr r hr A hA).map Φ hΦ) (hLe ▸ hD)⟩

end Knot.Tube.IsGraphOf
