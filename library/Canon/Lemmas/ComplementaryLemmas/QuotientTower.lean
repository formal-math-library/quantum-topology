/-
The quotients of an affine group scheme by itself and by the trivial subgroup.
-/
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The quotients of an affine group scheme by itself and by the trivial subgroup

An affine group scheme `G = Spec A` over a field `k` is the limit of the tower `1 ← G = G = …` of
its quotients by `G, 1, 1, …`.

## Main definitions

* `ComplementaryLemmas.QuotientTower.functions`: the functions on the quotients.
* `ComplementaryLemmas.QuotientTower.res`: the maps of functions between them.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.QuotientTower

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

/-- The functions on the quotients of `G = Spec A` by `G, 1, 1, …`. -/
def functions : ℕ → Type u
  | 0 => k
  | _ + 1 => A

instance commRing : ∀ i, CommRing (functions k A i)
  | 0 => inferInstanceAs (CommRing k)
  | _ + 1 => inferInstanceAs (CommRing A)

instance hopfAlgebra : ∀ i, HopfAlgebra k (functions k A i)
  | 0 => inferInstanceAs (HopfAlgebra k k)
  | _ + 1 => inferInstanceAs (HopfAlgebra k A)

/-- The maps of functions of the tower `1 ← G = G = …`. -/
def res : ∀ i, functions k A i →ₐc[k] functions k A (i + 1)
  | 0 => Bialgebra.unitBialgHom k A
  | _ + 1 => BialgHom.id k A

end ComplementaryLemmas.QuotientTower
