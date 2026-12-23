import Canon.HigherFusion.Ribbon.Proofs.FramedComparison

/-!
# Paths of frames that end at one

A framed tangle whose rotations are all one is labelled by paths of frames that end at the unit
matrix.

## Main definitions

* `HigherFusion.OneFramePath`, `HigherFusion.onePlane`: the paths of frames ending at one.
* `HigherFusion.FramedLabelled.oneLabel`: their labels on a tangle.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (Labelled LabelledSimplex)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

/-- The paths of matrices of positive determinant that end at one. -/
abbrev OneFramePath : Type :=
  {z : FrameTrack // frameRot z = 1}

/-- The starting plane of such a path. -/
def onePlane : C(OneFramePath, Plane 2 1) :=
  framePlane.comp ⟨Subtype.val, continuous_subtype_val⟩

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- Equal labelled tangles have equal labels. -/
theorem label_eq_of_eq {P : Type} [TopologicalSpace P] {a : C(P, Plane 2 1)}
    {σ τ : LabelledSimplex (r := 0) (e := 2) (n := 1) a k l} (h : σ = τ)
    {q : TangleSpace 2 1 × ExtSimplex l} (hq : q.1 ∈ fibre σ.M q.2) (hq' : q.1 ∈ fibre τ.M q.2) :
    σ.label ⟨q, hq⟩ = τ.label ⟨q, hq'⟩ := by
  subst h
  rfl

/-- A framed tangle with rotation one, labelled by its paths. -/
def FramedLabelled.oneLabel (a : FramedLabelled k l) (h : a.rot = ContinuousMap.const _ 1) :
    LabelledSimplex (r := 0) (e := 2) (n := 1) onePlane k l where
  toPBordSimplex := a.framesLabel.toPBordSimplex
  isSubmanifold := a.framesLabel.isSubmanifold
  label := ⟨fun q => ⟨a.framesLabel.label q,
      (a.hasEnds_framesLabel q).trans (DFunLike.congr_fun h _)⟩,
    a.framesLabel.label.continuous.subtype_mk _⟩
  toSubmodule_label := a.framesLabel.toSubmodule_label

end HigherFusion

end
