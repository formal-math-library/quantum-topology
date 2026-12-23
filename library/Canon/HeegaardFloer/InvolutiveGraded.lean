/-
The involutive homology as a rationally graded module over `F[U, Q] / (Q²)`.
-/
import Canon.HeegaardFloer.Involutive

/-!
# Graded isomorphisms of involutive homology

The cone of a graded complex with an endomorphism is graded with `Q` of degree minus one, and a
rational shift makes the grading rational.  Its homology is then compared as a rationally graded
module over `F[U, Q] / (Q²)`.

## Main definition

* `HeegaardFloer.Involutive.AreGradedIsomorphic`: two involutive homologies are isomorphic as
  rationally graded modules over `F[U, Q] / (Q²)`.
-/

namespace HeegaardFloer.Involutive

open scoped Polynomial

variable {B B' : Type*}

/-- The part of rational degree `q` of the involutive homology of the complex graded by `gr`
shifted by `c`: that of the integral degree `k` with `k + c = q`, and zero if there is none. -/
noncomputable def degreePiece (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ) (c q : ℚ) :
    AddSubgroup (homology U δ ι) :=
  ⨆ (k : ℤ) (_ : (k : ℚ) + c = q), homologyPiece (coneU U) (differential δ ι) (grading gr) k

/-- The involutive homologies of two complexes with endomorphisms `ι`, `ι'`, graded by `gr` and
`gr'` shifted by `c` and `c'`, are *isomorphic as graded modules over* `F[U, Q] / (Q²)`: a
bijection that is linear over `F[U]` and commutes with `Q` carries the part of every rational
degree onto the part of that degree.

See more: hendricks-manolescu-involutive-heegaard-floer p.4 ; hendricks-manolescu-involutive-heegaard-floer p.13
Convention: a linear map over `F[U, Q] / (Q²)` is given as one over `F[U]` that commutes with multiplication by `Q`; the degrees are rational, `Q` of degree `-1`. -/
def AreGradedIsomorphic (U δ : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ) (c : ℚ)
    (ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (U' δ' : Module.End (ZMod 2) (B' →₀ ZMod 2))
    (gr' : B' → ℤ) (c' : ℚ) (ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)) : Prop :=
  ∃ φ : homology U δ ι ≃ₗ[(ZMod 2)[X]] homology U' δ' ι',
    (∀ v, φ (qMap U δ ι v) = qMap U' δ' ι' (φ v)) ∧
      ∀ q v, v ∈ degreePiece U δ ι gr c q ↔ φ v ∈ degreePiece U' δ' ι' gr' c' q

end HeegaardFloer.Involutive
