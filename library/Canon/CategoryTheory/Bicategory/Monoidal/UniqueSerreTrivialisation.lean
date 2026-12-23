/-
Objects whose Serre automorphism has exactly one trivialisation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject

/-!
# Objects with a unique trivialisation of the Serre automorphism

A fully dualizable object `X` of a symmetric monoidal bicategory carries a trivialisation of its
Serre automorphism without a further choice when, for all duality data of `X`, there is exactly
one invertible 2-cell from the Serre automorphism to the identity.  The positive point of the
oriented bordism bicategory of dimensions zero, one and two is such an object.

* `SymMonBicat.HasUniqueSerreTrivialisation`: the Serre automorphism of an object has exactly
  one trivialisation.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

/-- The object `X` of a symmetric monoidal bicategory has a *unique trivialisation of its Serre
automorphism* when it is fully dualizable and, for all duality data of `X` (a dual pair with left
object `X` and a right adjoint of its evaluation), there is exactly one invertible 2-cell from
the Serre automorphism formed with these data to the identity of `X`.  Then `X` with any duality
data and that 2-cell is a Calabi–Yau object, and it is the only one with these data.  The
trivialisations for given data are a torsor under the automorphisms of `𝟙 X`, so this asks for a
Calabi–Yau object on `X` and no other automorphism of `𝟙 X`: it selects those objects, like the
positive point of oriented bordism, at which the structure is no choice.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.1
Convention: an auxiliary property of the object, stronger than carrying the source's structure of a trivialised Serre automorphism (symmetric Frobenius algebras in general carry several); uniqueness is asked for each choice of duality data, and one choice has it exactly when all have. -/
def HasUniqueSerreTrivialisation (C : SymMonBicat.{w, v, u}) (x : C.carrier) : Prop :=
  C.monoidal.IsFullyDualizableObject x ∧
    ∀ D : C.AdjointDualPair, D.pair.left = x → Nonempty (Unique (D.serre ≅ 𝟙 D.pair.left))

end CategoryTheory.Bicategory.SymMonBicat
