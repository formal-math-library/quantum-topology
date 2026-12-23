/-
The collar of a seam of a gluing on the side of the first piece.
-/
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Manifold.CircleExp

/-!
# The collar of a seam

For bordisms `f` into a closed 1-manifold `N` and `g` out of it, and a circle `j` of `N`, the
part over `j` of the outgoing collar of `f`, taken into the gluing, is injective and, at positive
heights, a local diffeomorphism.

## Main results

* `BordismPresentation.injective_seamCollar`: it is injective.
* `BordismPresentation.isLocalDiffeomorphAt_seamCollar`: it is a local diffeomorphism at positive
  heights.
-/

open Set
open scoped Manifold ContDiff Topology
open Manifold (halfLineCoord halfLineMk)

noncomputable section

namespace BordismPresentation

open BordismB

variable {M N P : ClosedOrientedManifold 1} (f : BordismB M N) (g : BordismB N P)
  {j : Circle → N.carrier}

/-- The part over an injective circle of the collar of a seam on the side of the first piece is
injective. -/
theorem injective_seamCollar (hj : Function.Injective j) : Function.Injective
    (glueL f g ∘ fun q : EuclideanHalfSpace 1 × Circle => f.outCollar (q.1, j q.2)) :=
  (isGluing_glueL_glueR f g).injective_left.comp fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (f.injective_outCollar h)
    exact Prod.ext h1 (hj h2)

/-- At positive heights the part over a circle of the collar of a seam is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_seamCollar (hj : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j)
    {q : EuclideanHalfSpace 1 × Circle} (hq : 0 < halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
      (glueL f g ∘ fun q : EuclideanHalfSpace 1 × Circle => f.outCollar (q.1, j q.2)) q := by
  have hn : f.outCollar (q.1, j q.2) ∉ f.outCollar '' {p | p.1.1 0 = 0} := fun ⟨p, hp, hpq⟩ => by
    rw [f.injective_outCollar hpq] at hp
    exact hq.ne' hp
  have hJ : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → _) j) q :=
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1).prodMap (hj q.2)
  exact IsLocalDiffeomorphAt.comp (hg := (isGluing_glueL_glueR f g).isLocalDiffeomorphAt_left _ hn)
    (hf := IsLocalDiffeomorphAt.comp (hg := f.isLocalDiffeomorph_outCollar _) (hf := hJ))

end BordismPresentation
