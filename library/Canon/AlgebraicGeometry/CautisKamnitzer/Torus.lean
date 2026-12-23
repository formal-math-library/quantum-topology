/-
The actions of the multiplicative group on the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Scaling
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Torus actions on the chains

Give the basis vectors of the two blocks weights that grow by the same integer `d` from each
vector to the next.  The torus then multiplies `z` by a character, so it moves chains to chains.

## Main definitions

* `CautisKamnitzer.Chain.torusSMul`: the image of a chain under an invertible element.
* `CautisKamnitzer.IsTorusAction`: a morphism `𝔾ₘ × Y → Y` acting so on points.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace CautisKamnitzer

variable {A : Type} [CommRing A] {N n : ℕ}

/-- The weight of the basis vector with index `(b, j)`: the first one of the block `b` has weight
`w b`, and each next one `d` more. -/
def torusWeight (d : ℤ) (w : Fin 2 → ℤ) (p : Fin 2 × Fin N) : ℤ :=
  w p.1 + d * (p.2 : ℕ)

/-- The powers of a unit with these weights commute with `z` up to the power `d`. -/
theorem isShiftCompatible_torusWeight (d : ℤ) (w : Fin 2 → ℤ) (t : Aˣ) :
    IsShiftCompatible (fun p : Fin 2 × Fin N => t ^ torusWeight d w p) (t ^ d) := fun b j h => by
  simp only [torusWeight, ← zpow_add]
  congr 1
  push_cast
  ring

/-- The **torus action on chains**: the invertible element `t` multiplies the coordinate of
`e_{j+1}` by `t ^ (w 0 + d j)` and that of `f_{j+1}` by `t ^ (w 1 + d j)`, and moves each member
of a chain by this automorphism.  It turns `z` into `t ^ (-d) z`, so the image is again a chain.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: any weights growing by the same step along both blocks are allowed. The page's action `t e_j = t^{-2j} e_j`, `t f_j = t^{-2j} f_j` is `d = -2`, `w = ![-2, -2]`; the action `t e_j = t^{2j} e_j`, `t f_j = t^{2j-2} f_j` is `d = 2`, `w = ![2, 0]`. -/
def Chain.torusSMul (d : ℤ) (w : Fin 2 → ℤ) (t : Aˣ) (L : Chain A N n) : Chain A N n :=
  L.scale (isShiftCompatible_torusWeight d w t)

variable {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)}

/-- The morphism `act : 𝔾ₘ ×_ℂ Y → Y` is the **torus action** with weights `d` and `w` on the
scheme `Y` of chains: it is over `ℂ`, and on points it sends the pair of an invertible element
`t` and a chain to the chain moved by `t`.  Here `𝔾ₘ` is the spectrum of `ℂ[T, T⁻¹]` and the
point `t` sends `T` to `t`.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: the weights are as for the action on chains; the morphism is determined by its values on points in all algebras. -/
def IsTorusAction (P : PointsModel N n p) (d : ℤ) (w : Fin 2 → ℤ)
    (act : pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ)))) p ⟶ Y) :
    Prop :=
  act ≫ p = pullback.snd _ p ≫ p ∧
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (t : Aˣ) (s : Spec (.of A) ⟶ pullback _ p)
      (y y' : complexAlgebraPoints p A),
        s ≫ pullback.fst _ p =
            Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℂ A) t)) →
          s ≫ pullback.snd _ p = y.1 → s ≫ act = y'.1 →
            P.pointsEquiv A y' = (P.pointsEquiv A y).torusSMul d w t

end CautisKamnitzer

end
