import Canon.Lemmas.DerivedGeometry.AffineZariskiOpens
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras

/-!
# Basic opens of discrete affine opens

If the algebra of an affine open is discrete, so are the algebras of its basic opens, as these are
flat over it.

## Main result

* `DerivedGeometry.exists_isStronglyInitial_basicPoints_isTruncated`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The points of an affine open at which a function is invertible have an initial one, and its
algebra is discrete if that of the affine open is. -/
theorem exists_isStronglyInitial_basicPoints_isTruncated {X : SSet.{u + 1}}
    {p : X ⟶ animatedAlgebras k} (hp : SSet.leftFibrations p) {P : Set (X _⦋0⦌)}
    (hP : IsZariskiOpen (piZero k) p P) {y : X _⦋0⦌}
    {hy : y ∈ (InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1})) ⟨y, hy⟩)
    (ht : IsTruncated 0 (p.app _ y)) (f : pointRing (piZero k) p y) :
    ∃ (z : X _⦋0⦌)
      (hz : z ∈ (InfinityCat.fullSubcomplex X (basicPoints (piZero k) p y f)).obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex X (basicPoints (piZero k) p y f) :
        SSet.{u + 1})) ⟨z, hz⟩ ∧ IsTruncated 0 (p.app _ z) := by
  obtain ⟨t, e₀, he₀, hl⟩ := exists_isEtale_isLocalisationAt (p.app _ y) f
  obtain ⟨e₁, hy₁, hpe⟩ := hp.exists_lift_edge y e₀.edge e₀.src_eq
  let e : SSet.Edge y (X.δ 0 e₁) := SSet.Edge.mk e₁ hy₁ rfl
  obtain rfl : p.app _ (X.δ 0 e₁) = t :=
    (SSet.δ_naturality_apply p 0 e₁).trans ((congrArg _ hpe).trans e₀.tgt_eq)
  obtain rfl : e.map p = e₀ := SSet.Edge.ext hpe
  obtain ⟨hz, hz'⟩ := isStronglyInitial_basicPoints hP hinit hp e hl.isCoCartesian hl.isUnit
    hl.existsUnique
  exact ⟨_, hz, hz', isTruncated_of_isFlat (e.map p) he₀.1 ht⟩

end DerivedGeometry
