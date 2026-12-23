import Canon.FurtherTheorems.NormalTangle
import Canon.FurtherTheorems.NormalTangles.Proofs.NotFree

/-!
# Trivialised normal bundles as labels

The tangles with trivialised normal bundles of `FurtherTheorems.NormalTangles.normallyFramed` have a
label at every point, a frame of the normal space.  This file shows that these labels are the
framings of `FurtherTheorems.NormalFraming`.

## Main definitions

* `FurtherTheorems.NormalFraming.ofLabels`: the framing of a fibre that the labels give.
* `FurtherTheorems.NormalFraming.equivLabels`: a simplex with labels, of dimension `0`, is a tangle
  with a framing.
-/

open HigherBord HigherTangle TangleGeneral.Labels

noncomputable section

namespace FurtherTheorems.NormalFraming

open NormalTangles

variable {k n l : ℕ} {K : Fin (k + n) → ℕ}

/-- The labels of a family of tangles with trivialised normal bundles are trivialisations of the
normal bundles of its fibres. -/
def ofLabels
    (σ : LabelledSimplex (framePlane (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (0 + k)) K l)
    (s : ExtSimplex l) : NormalFraming (0 + k) (fibre σ.M s) where
  isSubmanifold x hx := (σ.isSubmanifold s x hx).imp fun _ => isLocalEquationAt_self_iff.1
  frame x := (σ.label ⟨(x, s), x.2⟩).1
  continuous_frame := continuous_subtype_val.comp (σ.label.continuous.comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  linearIndependent_frame x := (σ.label ⟨(x, s), x.2⟩).2
  span_frame x := (span_label_eq σ ⟨(x, s), x.2⟩).trans (StableFraming.gaussPlane_self _ _)

/-- A simplex of dimension `0` of the tangles with trivialised normal bundles is a tangle with a
trivialisation of its normal bundle. -/
def equivLabels :
    LabelledSimplex (framePlane (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (0 + k)) K 0 ≃
      (σ : PBordSimplex 0 n (k + n) K 0) × NormalFraming (0 + k) (fibre σ.M (.vertex 0)) where
  toFun σ := ⟨σ.toPBordSimplex, ofLabels σ _⟩
  invFun p :=
    { toPBordSimplex := p.1
      isSubmanifold := fun s x hx => by
        obtain rfl : ExtSimplex.vertex 0 = s := Subsingleton.elim _ _
        exact (p.2.isSubmanifold x hx).imp fun _ => isLocalEquationAt_self_iff.2
      label :=
        { toFun := fun q => ⟨p.2.frame ⟨q.1.1, (congrArg (fun s => q.1.1 ∈ fibre p.1.M s)
            (Subsingleton.elim q.1.2 _)).mp q.2⟩, p.2.linearIndependent_frame _⟩
          continuous_toFun := (p.2.continuous_frame.comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
      toSubmodule_label := by
        rintro ⟨⟨x, s⟩, hx⟩
        obtain rfl : ExtSimplex.vertex 0 = s := Subsingleton.elim _ _
        exact (Submodule.range_starProjection _).trans
          ((p.2.span_frame ⟨x, hx⟩).trans (StableFraming.gaussPlane_self _ _).symm) }
  left_inv σ := by
    refine LabelledSimplex.ext_label rfl ?_
    rintro ⟨x, s⟩ hq hq'
    obtain rfl : ExtSimplex.vertex 0 = s := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

end FurtherTheorems.NormalFraming
