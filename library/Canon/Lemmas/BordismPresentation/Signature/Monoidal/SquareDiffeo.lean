/-
The diffeomorphism of composites whose mapping cylinder is the 2-morphism of a square.
-/
import Canon.Lemmas.Bordism.Oriented.LineMarks
import Canon.Lemmas.Bordism.Oriented.TensorCompanions
import Canon.Lemmas.BordismPresentation.Signature.Bicat.LawsUnit

/-!
# The diffeomorphism of a square

The 2-morphism of a map of bordisms over diffeomorphisms of the ends is the mapping cylinder of
one diffeomorphism of composites: push the companion into the outgoing collar, apply the map and
pull the companion out of the incoming collar.  It moves every point of the first bordism within
the component of its image.

## Main definitions

* `BordismPresentation.Signature.cellDiffeo h`, from `outUnitDiffeo` and `inUnitDiffeo`.

## Main results

* `BordismPresentation.Signature.cell_hom_eq_ofDiffeo`.
* `BordismPresentation.Signature.cellDiffeo_glueL_mem`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB BordismB.CSig BordismB.TwoBordism
open Oriented (CobBicat)

noncomputable section

namespace BordismPresentation.Signature

variable {m : ℕ} {X X' Y Y' : CobBicat m}

/-- The cylinder of a diffeomorphism pushed into the outgoing collar. -/
def outUnitDiffeo (ψ : CobBicat.Tight Y Y') (f : X ⟶ Y) :
    CollarDiffeo (glue f (CobBicat.companion ψ)) (BordismB.readOut f ψ) :=
  (rightUnitDiffeo f 1 one_pos).relabelOut ψ

/-- The cylinder of a diffeomorphism pushed into the incoming collar. -/
def inUnitDiffeo (φ : CobBicat.Tight X X') (g : X' ⟶ Y') :
    CollarDiffeo (glue (CobBicat.companion φ) g) (BordismB.readIn g φ) :=
  (glueDiffeo (CobBicat.companionDiffeo φ) (CollarDiffeo.refl g)).trans
    ((leftUnitDiffeo g 1 one_pos).relabelIn φ)

variable {φ : CobBicat.Tight X X'} {ψ : CobBicat.Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {p : BordismB.carrier f → BordismB.carrier g}

/-- The diffeomorphism of composites of a map over two diffeomorphisms. -/
def cellDiffeo (h : CobBicat.IsCellMap φ ψ p) :
    CollarDiffeo (glue f (CobBicat.companion ψ)) (glue (CobBicat.companion φ) g) :=
  (outUnitDiffeo ψ f).trans ((CobBicat.squareDiffeo h).trans (inUnitDiffeo φ g).symm)

/-- The 2-morphism of a square is the mapping cylinder of its diffeomorphism. -/
theorem cell_hom_eq_ofDiffeo (h : CobBicat.IsCellMap φ ψ p) :
    (CobBicat.cell φ ψ (CobBicat.squareDiffeo h)).hom = Class.ofDiffeo (cellDiffeo h) := by
  have hinv : (CobBicat.inUnit φ g).inv = Class.ofDiffeo (inUnitDiffeo φ g).symm :=
    CobBicat.inv_eq_ofDiffeo (X := X) (Y := Y') _ (inUnitDiffeo φ g)
      (CobBicat.inUnit_hom_eq_mapCyl φ g)
  change (CobBicat.outUnit ψ f).hom ≫
    (CobBicat.mapCyl (X := X) (Y := Y') (CobBicat.squareDiffeo h)).hom ≫
      (CobBicat.inUnit φ g).inv = _
  rw [hinv]
  exact (congrArg (Class.vcomp (Class.ofDiffeo (outUnitDiffeo ψ f)))
    (Class.vcomp_ofDiffeo _ _)).trans (Class.vcomp_ofDiffeo _ _)

/-- The diffeomorphism of a square moves a point of the first bordism to the component of its
image. -/
theorem cellDiffeo_glueL_mem (h : CobBicat.IsCellMap φ ψ p) (s : BordismB.carrier f) :
    cellDiffeo h (glueL f (CobBicat.companion ψ) s) ∈
      connectedComponent (glueR (CobBicat.companion φ) g (p s)) := by
  have h₁ : outUnitDiffeo ψ f (glueL f (CobBicat.companion ψ) s) ∈ connectedComponent s :=
    rightUnitDiffeo_glueL_mem f s
  have h₂ : inUnitDiffeo φ g (glueR (CobBicat.companion φ) g (p s)) ∈ connectedComponent (p s) := by
    have e : inUnitDiffeo φ g (glueR (CobBicat.companion φ) g (p s)) =
        leftUnitDiffeo g 1 one_pos (glueR (BordismB.cylinder X'.as) g (p s)) :=
      congrArg (leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).toDiffeomorph
        (glueDiffeo_glueR (CobBicat.companionDiffeo φ) (CollarDiffeo.refl g) (p s))
    exact e ▸ leftUnitDiffeo_glueR_mem g (p s)
  have h₃ := mem_connectedComponent_map (CobBicat.squareDiffeo h).toDiffeomorph.continuous h₁
  rw [show (CobBicat.squareDiffeo h).toDiffeomorph s = p s from
    CobBicat.squareDiffeo_apply h s] at h₃
  have h₄ := mem_connectedComponent_map (inUnitDiffeo φ g).symm.toDiffeomorph.continuous
    ((connectedComponent_eq h₂).symm ▸ h₃)
  rw [show (inUnitDiffeo φ g).symm.toDiffeomorph (inUnitDiffeo φ g
    (glueR (CobBicat.companion φ) g (p s))) = _ from
    (inUnitDiffeo φ g).toDiffeomorph.symm_apply_apply _] at h₄
  exact h₄

end BordismPresentation.Signature

end
