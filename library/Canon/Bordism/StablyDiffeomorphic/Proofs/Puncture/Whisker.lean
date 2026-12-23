/-
Complements of tubes whiskered in the bordism bicategory.
-/
import Canon.Bordism.BordismBicat
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Split
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.TubeGluing
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus

/-!
# Complements of tubes whiskered in the bordism bicategory

The complement of a tube in the cylinder over a piece, whiskered with the other piece and read
through the associator, is the complement of the tube in the cylinder over the whole.

## Main results

* `BordismB.TwoBordism.HandleCalculus.Tube.whiskerRight_eq`, `whiskerLeft_eq`.
-/

open Set Function Manifold CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

namespace HandleCalculus.Tube

variable {m : ℕ} {b : ClosedOrientedManifold m}
  {y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
  {f : BordismB (ClosedOrientedManifold.empty m) b}
  {g : BordismB b (ClosedOrientedManifold.empty m)}

/-- The source of the whole, split, bracketed to the left. -/
def leftSplit (y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
    (f : BordismB (ClosedOrientedManifold.empty m) b)
    (g : BordismB b (ClosedOrientedManifold.empty m)) :
    HandleCalculus.SourceSplit y (glue f g) (glue (glue y f) g) :=
  (HandleCalculus.SourceSplit.left y (glue f g)).closed (assocDiffeo y f g).symm.toDiffeomorph
    (assocDiffeo y f g).symm.preserves

/-- The source of the whole, split, bracketed to the right. -/
def rightSplit (y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
    (f : BordismB (ClosedOrientedManifold.empty m) b)
    (g : BordismB b (ClosedOrientedManifold.empty m)) :
    HandleCalculus.SourceSplit y (glue f g) (glue f (glue g y)) :=
  (HandleCalculus.SourceSplit.right y (glue f g)).closed (assocDiffeo f g y).toDiffeomorph
    (assocDiffeo f g y).preserves

/-- The complement in the cylinder over the whole, with source the closed bordism and the
whole. -/
def wholeLeft (D' : HandleCalculus.Tube (cylinder (glue f g)) y) : TwoBordism (glue y (glue f g))
    (glue f g) :=
  (D'.bordism (leftSplit y f g)).relabelSource (assocDiffeo y f g).symm.toDiffeomorph
    (assocDiffeo y f g).symm.preserves (assocDiffeo y f g).symm.inCollar
    (assocDiffeo y f g).symm.outCollar

/-- The complement in the cylinder over the whole, with source the whole and the closed
bordism. -/
def wholeRight (D' : HandleCalculus.Tube (cylinder (glue f g)) y) : TwoBordism (glue (glue f g) y)
    (glue f g) :=
  (D'.bordism (rightSplit y f g)).relabelSource (assocDiffeo f g y).toDiffeomorph
    (assocDiffeo f g y).preserves (assocDiffeo f g y).inCollar (assocDiffeo f g y).outCollar

/-- **A tube in the first piece, whiskered with the second, is the tube in the whole.** -/
theorem whiskerRight_eq (D : HandleCalculus.Tube (cylinder f) y) (D' : HandleCalculus.Tube
    (cylinder (glue f g)) y)
    (hband : D'.band = Prod.map id (glueL f g) ∘ D.band)
    (hinside : D'.inside = Prod.map id (glueL f g) '' D.inside) :
    Class.vcomp (Class.ofDiffeo (assocDiffeo y f g).symm)
        (Class.hcomp (isGluing_glueL_glueR (glue y f) g) (isGluing_glueL_glueR f g)
          (Class.mk (D.bordism (HandleCalculus.SourceSplit.left y f))) (Class.id g)) =
      Class.mk D'.wholeLeft := by
  have hl : ∀ l, glueL (glue y f) g ((HandleCalculus.SourceSplit.left y f).toDiffeomorph (Sum.inl
      l)) =
      (leftSplit y f g).toDiffeomorph (Sum.inl l) := fun l => by
    show glueL (glue y f) g (glueL y f l) = (assocDiffeo y f g).symm (glueL y (glue f g) l)
    rw [← assocDiffeo_left y f g l]
    exact ((assocDiffeo y f g).toDiffeomorph.symm_apply_apply _).symm
  have hr : ∀ s, glueL (glue y f) g ((HandleCalculus.SourceSplit.left y f).toDiffeomorph (Sum.inr
      s)) =
      (leftSplit y f g).toDiffeomorph (Sum.inr (glueL f g s)) := fun s => by
    show glueL (glue y f) g (glueR y f s) =
      (assocDiffeo y f g).symm (glueR y (glue f g) (glueL f g s))
    rw [← assocDiffeo_middle y f g s]
    exact ((assocDiffeo y f g).toDiffeomorph.symm_apply_apply _).symm
  have hr' : ∀ q, glueR (glue y f) g q =
      (leftSplit y f g).toDiffeomorph (Sum.inr (glueR f g q)) := fun q => by
    show glueR (glue y f) g q = (assocDiffeo y f g).symm (glueR y (glue f g) (glueR f g q))
    rw [← assocDiffeo_right y f g q]
    exact ((assocDiffeo y f g).toDiffeomorph.symm_apply_apply _).symm
  obtain ⟨k, k', hk⟩ := D.isHorizontalGluing_bordism D'
    (isHorizontalGluing_cylinder (isGluing_glueL_glueR f g)) hband hinside
    (HandleCalculus.SourceSplit.left y f) (leftSplit y f g) (isGluing_glueL_glueR (glue y f) g) hl
        hr hr'
  exact (congrArg (Class.vcomp _) (Class.IsHComp.eq_hcomp
    (h := ⟨_, _, _, k, k', rfl, rfl, rfl, hk⟩)
    (isGluing_glueL_glueR (glue y f) g) (isGluing_glueL_glueR f g)).symm).trans
    (Class.mk_relabelSource _ _).symm

/-- **A tube in the second piece, whiskered with the first, is the tube in the whole.** -/
theorem whiskerLeft_eq (D : HandleCalculus.Tube (cylinder g) y) (D' : HandleCalculus.Tube (cylinder
    (glue f g)) y)
    (hband : D'.band = Prod.map id (glueR f g) ∘ D.band)
    (hinside : D'.inside = Prod.map id (glueR f g) '' D.inside) :
    Class.vcomp (Class.ofDiffeo (assocDiffeo f g y))
        (Class.hcomp (isGluing_glueL_glueR f (glue g y)) (isGluing_glueL_glueR f g)
          (Class.id f) (Class.mk (D.bordism (HandleCalculus.SourceSplit.right y g)))) =
      Class.mk D'.wholeRight := by
  have hl : ∀ l, glueR f (glue g y) ((HandleCalculus.SourceSplit.right y g).toDiffeomorph (Sum.inl
      l)) =
      (rightSplit y f g).toDiffeomorph (Sum.inl l) := fun l =>
    (assocDiffeo_right f g y l).symm
  have hr : ∀ s, glueR f (glue g y) ((HandleCalculus.SourceSplit.right y g).toDiffeomorph (Sum.inr
      s)) =
      (rightSplit y f g).toDiffeomorph (Sum.inr (glueR f g s)) := fun s =>
    (assocDiffeo_middle f g y s).symm
  have hr' : ∀ q, glueL f (glue g y) q =
      (rightSplit y f g).toDiffeomorph (Sum.inr (glueL f g q)) := fun q =>
    (assocDiffeo_left f g y q).symm
  obtain ⟨k', k, hk⟩ := D.isHorizontalGluing_bordism_right D'
    (isHorizontalGluing_cylinder (isGluing_glueL_glueR f g)) hband hinside
    (HandleCalculus.SourceSplit.right y g) (rightSplit y f g) (isGluing_glueL_glueR f (glue g y))
        hl hr hr'
  exact (congrArg (Class.vcomp _) (Class.IsHComp.eq_hcomp
    (h := ⟨_, _, _, k', k, rfl, rfl, rfl, hk⟩)
    (isGluing_glueL_glueR f (glue g y)) (isGluing_glueL_glueR f g)).symm).trans
    (Class.mk_relabelSource _ _).symm

end HandleCalculus.Tube

end TwoBordism

end BordismB
