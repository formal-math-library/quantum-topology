/-
Maps on the bordisms of a class with given values on the four faces.
-/
import Canon.Lemmas.BordismPresentation.Model.BubbleShape

/-!
# Values on the faces

A continuous map on a shape of a class gives one on every bordism in the class, with the same
values on the four faces.  A map of the surface of a cofold which is constant on the outgoing end
gives a map of the cofold which is that map on the two halves of the source and constant on the
three other faces.

## Main results

* `BordismPresentation.Model.exists_map_of_hasShape`.
* `BordismPresentation.Model.exists_map_of_cofold`.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)
open BordismPresentation.Fold (IsCofoldMap left right lowArm bottomArm highArm)

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N : ClosedOrientedManifold m} {Y : Type*} [TopologicalSpace Y]

/-- A map on a shape of a class gives one on every bordism of the class, with the same values on
the faces. -/
theorem exists_map_of_hasShape {S T : BordismB M N} {C : Class S T} {Q : CellShape S T}
    (h : HasShape C Q) {X : TwoBordism S T} (hX : Class.mk X = C) (w : C(Q.carrier, Y)) :
    ∃ u : C(X.carrier, Y), (∀ p, u (X.sourceCollar (halfLineMk 0, p)) = w (Q.src p)) ∧
      (∀ p, u (X.targetCollar (halfLineMk 0, p)) = w (Q.tgt p)) ∧
      (∀ c, u (X.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm c)) = w (Q.inSide c)) ∧
      ∀ c, u (X.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm c)) = w (Q.outSide c) := by
  obtain ⟨W, hW, g, g₁, g₂, g₃, g₄⟩ := h
  obtain ⟨ψ, -, ε, hε, h₁, h₂, h₃, h₄⟩ := Class.mk_eq_mk_iff.1 (hX.trans hW.symm)
  have hlt : ∀ {Z : Type} (q : Z), ((halfLineMk 0, q) : EuclideanHalfSpace 1 × Z).1.1 0 < ε :=
    fun q => Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε q
  exact ⟨w.comp ⟨fun x => g (ψ x), g.continuous.comp ψ.continuous⟩,
    fun p => congrArg w ((congrArg g (h₁ _ (hlt p))).trans (g₁ p)),
    fun p => congrArg w ((congrArg g (h₂ _ (hlt p))).trans (g₂ p)),
    fun c => congrArg w ((congrArg g (h₃ _ (hlt _))).trans (g₃ c)),
    fun c => congrArg w ((congrArg g (h₄ _ (hlt _))).trans (g₄ c))⟩

/-- **The map of a cofold**: a map of its surface which is constant on the outgoing end, read on
the two halves of the source, is constant on the target and on the sides. -/
theorem exists_map_of_cofold {S : BordismB M N} {S' : BordismB N M}
    {r : S.carrier → S'.carrier} {W : TwoBordism (glue S' S) (BordismB.cylinder N)}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : IsCofoldMap r W q) (f : C(S.carrier, Y))
    {c : Y} (hf : ∀ y, f (S.outCollar (halfLineMk 0, y)) = c) :
    ∃ w : C((shapeOf W).carrier, Y),
      (∀ p, w ((shapeOf W).src (glueL S' S (r p))) = f p) ∧
      (∀ p, w ((shapeOf W).src (glueR S' S p)) = f p) ∧ (∀ p, w ((shapeOf W).tgt p) = c) ∧
      (∀ p, w ((shapeOf W).inSide p) = c) ∧ ∀ p, w ((shapeOf W).outSide p) = c := by
  obtain ⟨j, hj, hjq⟩ := exists_factor_cofold hq (fun a => f a.2)
    (f.continuous.comp continuous_snd) fun _ _ _ => rfl
  refine ⟨⟨j, hj⟩, fun p => (congrArg j (hq.source_left p).symm).trans (hjq _),
    fun p => (congrArg j (hq.source_right p).symm).trans (hjq _), fun p => ?_,
    fun p => (congrArg j (hq.inSide p.1 p.2).symm).trans ((hjq _).trans (hf _)),
    fun p => (congrArg j (hq.outSide p.1 p.2).symm).trans ((hjq _).trans (hf _))⟩
  obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective p
  exact (congrArg j (hq.target u y).symm).trans ((hjq _).trans (hf _))

end BordismPresentation.Model
