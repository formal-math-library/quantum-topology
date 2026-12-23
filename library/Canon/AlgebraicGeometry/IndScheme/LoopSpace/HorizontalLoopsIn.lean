import Canon.AlgebraicGeometry.IndScheme.LoopSpace


noncomputable section

universe u

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k]

def horizontalLoopsIn (A : Type*) [CommRing A] [Algebra k A] (I : Ideal A) (R : Type*)
    [CommRing R] [Algebra k R] : Set (A →ₐ[k] LaurentSeries R) :=
  {φ | φ ∈ horizontalLoops k A R ∧ Ideal.map φ I = ⊤}

end AlgebraicGeometry
