/-
The linking matrices of frames.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms

/-!
# The linking matrices of frames

In a frame the arcs of the product link as in the identity, and each leaf links the arc or the
leaf round which it goes by its sign, a free leaf itself by its framing.

## Main definitions

* `CylinderLie.frameArc`: the arcs of a frame as arcs of the product and leaves.
* `CylinderLie.frameLinking`: the linking matrix of a frame.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Matrix

variable {g m : ℕ}

/-- The arcs of the product and the leaves as the arcs of a frame, the leaf `a` being the bottom
arc `g + a`. -/
def frameArc (g m : ℕ) : ArcIndex g g ⊕ Fin m ≃ ArcIndex g (g + m) :=
  (Equiv.sumAssoc (Fin g) (Fin g) (Fin m)).trans
    (Equiv.sumCongr (Equiv.refl (Fin g)) finSumFinEquiv)

/-- The linking numbers of the leaf `a` at a place, for `true` positive ones. -/
def siteLinking (a : Fin m) : LeafSite g m → ArcIndex g g ⊕ Fin m → ℤ
  | .bottom i σ => Pi.single (.inl (.inr i)) (if σ then 1 else -1)
  | .top i σ => Pi.single (.inl (.inl i)) (if σ then 1 else -1)
  | .pair b σ => Pi.single (.inr b) (if σ then 1 else -1)
  | .free t => Pi.single (.inr a) t

/-- The linking matrix of the arcs and leaves of the frame with the leaves at `col`. -/
def siteMatrix (col : Fin m → LeafSite g m) :
    Matrix (ArcIndex g g ⊕ Fin m) (ArcIndex g g ⊕ Fin m) ℤ :=
  fromBlocks (fromBlocks 0 1 1 0) (Matrix.of fun x a => siteLinking a (col a) (.inl x))
    (Matrix.of fun a x => siteLinking a (col a) (.inl x))
    (Matrix.of fun a b => siteLinking a (col a) (.inr b))

/-- The linking matrix of the frame with the leaves at `col`, on its arcs. -/
def frameLinking (col : Fin m → LeafSite g m) :
    Matrix (ArcIndex g (g + m)) (ArcIndex g (g + m)) ℤ :=
  (siteMatrix col).submatrix (frameArc g m).symm (frameArc g m).symm

end FiniteTypeFoundations.CylinderLie

end
