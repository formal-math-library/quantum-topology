/-
The line bundles of successive quotients on the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Torus
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.LineBundles

/-!
# The line bundles `E_k`

The members of a chain are the bundles `L_k` on `Y_n`, and the quotients of neighbouring members
are the line bundles `E_k = L_k / L_{k-1}`.  They are given by their sections over every point in
an algebra, and the torus moves them along with the chains.

## Main definitions

* `CautisKamnitzer.Chain.lineQuotient`: the bundle `E_{k+1}` at a point.
* `CautisKamnitzer.Chain.torusLineQuotientEquiv`: its equivariant structure.
-/

noncomputable section

namespace CautisKamnitzer.Chain

open Submodule

variable {A : Type} [CommRing A] {N n : ℕ}

/-- The **line bundle `E`** at a point: the quotient of the member `i + 1` of the chain by the
member `i`.

See more: cautis-kamnitzer-knot-homology-derived p.5
Convention: `i : Fin n` is counted from zero, so it stands for the source's `E_{i+1}`; over an algebra it is the module of sections of the pull-back along the point. -/
abbrev lineQuotient (L : Chain A N n) (i : Fin n) : Type :=
  L.successiveQuotient i

/-- The **equivariant structure** of the line bundle: an invertible element `t` carries the fibre
at a chain to the fibre at the moved chain, sending the class of a vector to that of its image.

See more: cautis-kamnitzer-knot-homology-derived p.5
Convention: the structure is the one induced from the action on the ambient free module, without a twist by a character; over an algebra the elements `t` are its units. -/
def torusLineQuotientEquiv (d : ℤ) (w : Fin 2 → ℤ) (t : Aˣ) (L : Chain A N n) (i : Fin n) :
    L.lineQuotient i ≃ₗ[A] (L.torusSMul d w t).lineQuotient i :=
  Quotient.equiv _ _
    ((scaleEquiv fun p : Fin 2 × Fin N => t ^ torusWeight d w p).submoduleMap
      (L.member (i + 1))) <| by
    ext ⟨x, hx⟩
    obtain ⟨v, hv, rfl⟩ := hx
    constructor
    · rintro ⟨⟨u, hu⟩, hu', he⟩
      exact ⟨u, hu', congrArg Subtype.val he⟩
    · rintro ⟨u, hu, he⟩
      obtain rfl : u = v := LinearEquiv.injective _ he
      exact ⟨⟨u, hv⟩, hu, rfl⟩

end CautisKamnitzer.Chain

end
