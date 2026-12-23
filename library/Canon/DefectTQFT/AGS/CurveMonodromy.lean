import Canon.AGS.Monodromy
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Monodromies of loops on a fat graph with one vertex

The loop algebra of a fat graph with one vertex has a monodromy for every element of the free
group on its loops, after Alekseev and Schomerus: along a reduced word it is the product of the
monodromies of the letters, corrected by a power of the twist.  At every passage from one letter
to the next the sign of the correction says whether one arrives at the vertex before or after one
leaves it again, the half-edges being counted from the cilium.

## Main definitions

* `DefectTQFT.AGS.framingExponent P w`: the exponent of the correction along the word of `w`.
* `DefectTQFT.AGS.IsCurveMonodromy θ P F w M`: `M` is the monodromy of the element `w`.
* `DefectTQFT.AGS.standardPattern g m`: the pattern of genus `g` with `m` annuli; for `m = 0`
  that of the standard graph of genus `g`.
* `DefectTQFT.AGS.boundaryWord g`: the loop around the cilium of the standard graph of genus `g`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace DefectTQFT.AGS

variable {n : ℕ}

/-- The half-edge by which a letter leaves the vertex: the first foot of its handle, and the
second for an inverse letter. -/
def letterSource (P : GluingPattern n) (x : Fin n × Bool) : Fin (2 * n) :=
  if x.2 then P.foot (.inl x.1) else P.foot (.inr x.1)

/-- The half-edge by which a letter arrives at the vertex. -/
def letterTarget (P : GluingPattern n) (x : Fin n × Bool) : Fin (2 * n) :=
  letterSource P (x.1, !x.2)

/-- The weight of the passage from the letter `x` to the letter `y`: `1` when the arrival by `x`
comes before the departure by `y`, counted from the cilium, and `-1` otherwise. -/
def turnWeight (P : GluingPattern n) (x y : Fin n × Bool) : ℤ :=
  if letterTarget P x < letterSource P y then 1 else -1

/-- The sum of the weights of the passages along a word. -/
def turnSum (P : GluingPattern n) (l : List (Fin n × Bool)) : ℤ :=
  (List.zipWith (turnWeight P) l l.tail).sum

/-- The weight of the ends of the loop of `w` at the vertex: twice the sum along `w` minus the
sum along `w * w`.  For a cyclically reduced word it is `1` when the loop leaves the vertex
before the half-edge by which it comes back and `-1` otherwise; in general it compares the two
ends in the same way where they part. -/
def endWeight (P : GluingPattern n) (w : FreeGroup (Fin n)) : ℤ :=
  2 * turnSum P w.toWord - turnSum P (w * w).toWord

/-- The exponent `N` of the framing correction `θ^(-N)` of the loop of `w`: half of the weight of
its ends, plus the weights of its passages, minus the number of its letters counted with sign.
It is `0` for the trivial loop. -/
def framingExponent (P : GluingPattern n) (w : FreeGroup (Fin n)) : ℤ :=
  (endWeight P w + turnSum P w.toWord -
    (w.toWord.map fun y => if y.2 then (1 : ℤ) else -1).sum) / 2

/-- The element of the free group on the loops of the standard graph of genus `g` that runs
around the cilium: the product over the handles, the first handle leftmost, of `a b⁻¹ a⁻¹ b`. -/
def boundaryWord (g : ℕ) : FreeGroup (Fin (2 * g)) :=
  ((List.finRange g).map fun i : Fin g =>
    FreeGroup.of (⟨2 * i, by omega⟩ : Fin (2 * g)) * (FreeGroup.of ⟨2 * i + 1, by omega⟩)⁻¹ *
      (FreeGroup.of ⟨2 * i, by omega⟩)⁻¹ * FreeGroup.of ⟨2 * i + 1, by omega⟩).prod

/-- The pattern `P` with `m` copies of the pattern of the annulus adjoined, one after the
other. -/
@[reducible]
def addAnnuli {n : ℕ} (P : GluingPattern n) : (m : ℕ) → GluingPattern (n + m)
  | 0 => P
  | m + 1 => (addAnnuli P m).sum GluingPattern.annulus

/-- The standard gluing pattern of the surface of genus `g` with `m + 1` boundary circles: `g`
patterns of the punctured torus one after the other, counted from the cilium, then `m` patterns
of the annulus.  For `m = 0`, the default, it presents the surface of genus `g` without a disc:
it is the standard fat graph with one vertex and the loops `a_i`, `b_i`.  It is equal to
`GluingPattern.ofGenus g m`, restated so that for `m = 0` it is `rep g` by definition.

See more: bzbj-integrating-quantum-groups p.48
See more: alekseev-schomerus-representation-theory-chern p.38
Convention: `m = r - 1`; half-edges count from `0`: loops of the `i`-th handle, from `0`, leave at `4 i`, `4 i + 1`, return at `4 i + 2`, `4 i + 3`, for `m = 0` the `b_(i+1)`, `a_(i+1)` of AS p.38, whose `s`, `t` count from `1`; annuli follow the handles, as in BBJ. -/
abbrev standardPattern (g : ℕ) (m : ℕ := 0) : GluingPattern (2 * g + m) :=
  addAnnuli (GluingPattern.puncturedTorus.rep g) m

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- `M` is the quantum monodromy of the element `w` of the fundamental group of the surface of
a fat graph with one vertex: the product along the reduced word of `w` of the monodromies of the
loops and of their inverse matrices, corrected at `V` by `θ_V^(-N)` for the framing exponent `N`
of the word.

See more: alekseev-schomerus-representation-theory-chern p.38
Convention: loops leave at the first foot of their handle, half-edges count from the cilium, `κ² = v = θ⁻¹`; the source's `κ`-normalised matrix is multiplied by `κ^(±1)`, `+` when the loop leaves before it returns (compared where its ends part), so only powers of `v` remain; the trivial element has the unit. -/
def IsCurveMonodromy (θ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (w : FreeGroup (Fin n))
    (M : _root_.AGS.Monodromy (GluingPattern.algebra P F).X) : Prop :=
  ∃ u : Fin n → (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ,
    (∀ i, (u i).1 = _root_.AGS.generator P F i) ∧
    ∀ V : C, M V = (Vᘁ : C) ◁ ((show Aut V from θ.app V) ^ (-framingExponent P w)).hom ≫
      (FreeGroup.lift u w).1 V

end DefectTQFT.AGS
