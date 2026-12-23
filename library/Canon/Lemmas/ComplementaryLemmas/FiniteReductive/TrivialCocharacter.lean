import Canon.AlgebraicGeometry.Group.Reductive.Representation

/-!
# The trivial cocharacter

Its centraliser is the whole group.
-/

noncomputable section

universe u

namespace ComplementaryLemmas

open HopfAlgebra

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The trivial cocharacter `t ↦ 1`. -/
def trivialCocharacter : H →ₐc[k] LaurentPolynomial k :=
  (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)

theorem dynamicLevi_trivialCocharacter (R : Type*) [CommRing R] [Algebra k R] :
    dynamicLevi (trivialCocharacter k H) R = ⊤ := by
  have h : Points.ofAlgHom k H (trivialCocharacter k H : H →ₐ[k] LaurentPolynomial k) = 1 :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  refine top_unique fun g _ => ⟨g, ?_⟩
  rw [conjByCocharacter, h, map_one, map_one]
  rfl

end ComplementaryLemmas

end
