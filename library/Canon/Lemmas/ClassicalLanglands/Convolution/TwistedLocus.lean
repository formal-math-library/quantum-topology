import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.ClassicalLanglands.TwistedProduct
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action

/-!
# The part of the twisted product over two sets of points

The strata of the twisted product `Gr ×̃ Gr` are the classes `[g, x]` whose entries lie in two given
orbits of the arc group (`AlgebraicGeometry.twistedPoints`).  Here the two sets are any sets of
points of `Gr`, for instance the closures of two orbits.

## Main definitions and results

* `AlgebraicGeometry.twistedLocus`: the classes `[g, x]` with `g L⁺G` in `s` and `x L⁺G` in `t`.
* `HopfAlgebra.BorelTorus.twistedPoints_arcOrbit`: for two orbits these are the stratum.
-/

universe u

open AlgebraicGeometry

namespace AlgebraicGeometry

/-- The classes `[g, x]` in the twisted product with `g L⁺G` in `s` and `x L⁺G` in `t`. -/
def twistedLocus (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (s t : Set ((loopQuotient k H).obj (CommAlgCat.of k k))) :
    Set ((twistedSquare k H).obj (CommAlgCat.of k k)) :=
  {p | ∃ g x : LoopGroup k H k, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s ∧
    loopQuotientPoint k H (CommAlgCat.of k k) x ∈ t ∧
    p = twistedSquarePoint k H (CommAlgCat.of k k) g x}

end AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The loops with the relative position of the orbit `Gr^l` are those with a class in it. -/
theorem modificationPosition_eq_arcOrbit_iff {l : X →+ ℤ} {g : LoopGroup k H k} :
    modificationPosition k H g = P.arcOrbit l ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l := by
  refine ⟨fun h => h ▸ ⟨1, by simp only [map_one, one_mul]⟩, ?_⟩
  rintro ⟨b, hb⟩
  have key (a : ArcGroup k H k) : loopQuotientPoint k H (CommAlgCat.of k k)
      (ArcGroup.toLoopGroup k H k a * g) = loopQuotientPoint k H (CommAlgCat.of k k)
        (ArcGroup.toLoopGroup k H k (a * b) * P.loopPoint l) := by
    rw [map_mul, mul_assoc]
    exact (loopSMul_point _ _).symm.trans ((congrArg _ hb.symm).trans (loopSMul_point _ _))
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * b, (key a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a * b⁻¹, (key _).trans (by rw [inv_mul_cancel_right])⟩

/-- **The stratum of the twisted product over two orbits** consists of the classes `[g, x]` over
these orbits. -/
theorem twistedPoints_arcOrbit (l m : X →+ ℤ) :
    twistedPoints k H (P.arcOrbit l) (P.arcOrbit m) =
      twistedLocus k H (P.arcOrbit l) (P.arcOrbit m) := by
  simp only [twistedPoints, twistedLocus, P.modificationPosition_eq_arcOrbit_iff]

end HopfAlgebra.BorelTorus
