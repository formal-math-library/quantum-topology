import Canon.Lemmas.HigherFusion.Ribbon.IdempotentTransport
import Canon.TangleGeneral.Labels.Proofs.Invariance
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Labels on the normal planes and labels at the ends of paths

An oriented framed tangle carries a frame of its normal plane itself, while the excision of
labelled tangles is about labels at the end of a path of planes that starts at the normal plane.
When the units of the operators act on the labels compatibly with conjugation of planes, as they
do on frames, the transport along paths of projections carries a label back to the start of its
path, so the two kinds of labelled tangles are levelwise weakly equivalent.

## Main definitions

* `HigherFusion.constPath π`: a label with the constant path at its plane.

## Main results

* `HigherFusion.isWeakEquivalence_constPath`: adding constant paths is a weak equivalence.
-/

open CategoryTheory Opposite unitInterval
open TangleGeneral.Labels HigherTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

/-- A label with the constant path at its image. -/
def constPath {G X : Type} [TopologicalSpace G] [TopologicalSpace X] (π : C(X, G)) :
    C(X, PathSpace π) where
  toFun x := ⟨(x, ContinuousMap.const I (π x)), rfl⟩
  continuous_toFun :=
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp π.continuous)).subtype_mk _

variable {r e n : ℕ} {X : Type} [TopologicalSpace X]

/-- The operators on the space of the planes. -/
abbrev Operators (r e n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))

/-- **Labels on the planes are labels at the ends of paths**, when units of operators move the
labels compatibly with the conjugation of the planes. -/
theorem isWeakEquivalence_constPath
    (π : C(X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (move : C({u : Operators r e n // IsUnit u} × X, X))
    (hone : ∀ x, move (⟨1, isUnit_one⟩, x) = x)
    (hmove : ∀ u x P, u.1 * (π x).1 = P.1 * u.1 → π (move (u, x)) = P)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      ((Labelled.map (a := π) (a' := pathStart π) (constPath π) fun _ => rfl).app K) := by
  -- the path of projections of a point of the path space, read backwards
  let back : C(PathSpace π, IdemPath (Operators r e n)) :=
    ⟨fun z => ⟨⟨fun t => (z.1.2 (σ t)).1, continuous_subtype_val.comp
        (z.1.2.continuous.comp continuous_symm)⟩, fun t => (z.1.2 (σ t)).2.1.isIdempotentElem⟩,
      Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry
        (fun z : PathSpace π => (⟨fun t => (z.1.2 (σ t)).1, continuous_subtype_val.comp
          (z.1.2.continuous.comp continuous_symm)⟩ : C(I, Operators r e n)))
        (continuous_subtype_val.comp
          (continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp
            continuous_fst).prodMk (continuous_symm.comp continuous_snd))))) _⟩
  have hb : ∀ z : PathSpace π, (back z).1 0 = (π z.1.1).1 := fun z => by
    show (z.1.2 (σ 0)).1 = _
    rw [symm_zero, z.2]
  -- the label carried to a time of the path
  let carried : C(I × PathSpace π, X) :=
    ⟨fun w => move (⟨transport (back w.2) (σ w.1), isUnit_transport _ _⟩, w.2.1.1),
      move.continuous.comp (((continuous_transport.comp
        ((back.continuous.comp continuous_snd).prodMk
        (continuous_symm.comp continuous_fst))).subtype_mk _).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have hc : ∀ w : I × PathSpace π, π (carried w) = w.2.1.2 w.1 := fun w => by
    refine hmove _ _ _ ?_
    show transport (back w.2) (σ w.1) * _ = _ * transport (back w.2) (σ w.1)
    rw [← hb w.2, transport_mul]
    show (w.2.1.2 (σ (σ w.1))).1 * _ = _
    rw [symm_symm]
  have hc₁ : ∀ z, carried (1, z) = z.1.1 := fun z => by
    have h : (⟨transport (back z) (σ 1), isUnit_transport _ _⟩ : {u : Operators r e n // IsUnit u})
        =
        ⟨1, isUnit_one⟩ :=
      Subtype.ext (show transport (back z) (σ 1) = 1 by rw [symm_one, transport_zero])
    show move (⟨transport (back z) (σ 1), isUnit_transport _ _⟩, z.1.1) = _
    rw [h, hone]
  let g : C(PathSpace π, X) := carried.comp ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩
  let H' : C(I × PathSpace π, PathSpace π) :=
    ⟨fun w => ⟨(carried w, w.2.1.2.comp ⟨fun s => s * w.1, continuous_id.mul continuous_const⟩), by
        show w.2.1.2 (1 * w.1) = _
        rw [one_mul, hc]⟩,
      continuous_induced_rng.2 (carried.continuous.prodMk
        (ContinuousMap.continuous_of_continuous_uncurry
          (fun w : I × PathSpace π =>
            w.2.1.2.comp ⟨fun s => s * w.1, continuous_id.mul continuous_const⟩)
          (continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp
            (continuous_snd.comp continuous_fst)).prodMk
              (continuous_snd.mul (continuous_fst.comp continuous_fst))))))⟩
  refine Labelled.isWeakEquivalence_map_app (constPath π) (fun _ => rfl) g (fun z => ?_)
    ⟨Prod.snd, continuous_snd⟩ (fun _ _ => rfl) (fun x => ?_) (fun _ => rfl) H' (fun u z => ?_)
    (fun z => ?_) (fun z => ?_) K
  · show π (carried (0, z)) = z.1.2 0
    exact hc _
  · have h : (⟨transport (back (constPath π x)) (σ 0), isUnit_transport _ _⟩ :
        {u : Operators r e n // IsUnit u}) = ⟨1, isUnit_one⟩ :=
      Subtype.ext (transport_of_const _ (fun _ => rfl) _)
    show x = move (⟨transport (back (constPath π x)) (σ 0), isUnit_transport _ _⟩, x)
    rw [h, hone]
  · show z.1.2 (0 * u) = z.1.2 0
    rw [zero_mul]
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    show z.1.2 (s * 0) = π (carried (0, z))
    rw [mul_zero, hc]
  · refine Subtype.ext (Prod.ext (hc₁ z) (ContinuousMap.ext fun s => ?_))
    show z.1.2 (s * 1) = z.1.2 s
    rw [mul_one]

end HigherFusion

end
