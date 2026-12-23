import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.DerivedGeometry.HomotopyAlgebra
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Flat, étale and smooth maps of animated algebras

A map `A → B` of animated algebras, that is, an edge, is flat when `π₀` of it is flat and every
homotopy group of `B` is the base change of that of `A`; it is étale, smooth or faithfully flat
when it is flat and `π₀` of it is so.

## Main definitions

* `DerivedGeometry.animatedAlgebras.IsFlat`, `IsFaithfullyFlat`, `IsEtale`, `IsSmooth`.
* `DerivedGeometry.animatedAlgebras.IsPiZeroFinitePresentation`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The map of rings `π₀ A → π₀ B` of an edge `A → B` of animated algebras. -/
abbrev piZeroMap (e : (animatedAlgebras k) _⦋1⦌) :
    (piZeroChain e).obj (0 : Fin 2) →+* (piZeroChain e).obj (1 : Fin 2) :=
  ((piZeroChain e).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom

/-- A map `A → B` of animated algebras is flat if `π₀ B` is flat over `π₀ A` and, for every `n`,
the map `π_n A ⊗ π₀ B → π_n B` over `π₀ A` is bijective.

See more: gaitsgory-rozenblyum-vol1 p.147
See more: lurie-ha p.1240
Convention: a map A → B is an edge of the ∞-category of animated k-algebras, the opposite of the map Spec B → Spec A of affine schemes; k may be any commutative ring; π_n is the cohomology of degree −n, and n runs over natural numbers, animated algebras being connective. -/
def IsFlat (e : (animatedAlgebras k) _⦋1⦌) : Prop :=
  (piZeroMap e).Flat ∧
    ∀ n : ℕ, (homotopyGroupMap n e (Fin.zero_le (1 : Fin 2))).IsSemilinearBaseChange

/-- A map `A → B` of animated algebras is faithfully flat if it is flat and `π₀ B` is faithfully
flat over `π₀ A`.

See more: gaitsgory-rozenblyum-vol1 p.148
Convention: these are the coverings of the flat topology, a flat map of commutative rings being surjective on spectra exactly when it is faithfully flat. -/
def IsFaithfullyFlat (e : (animatedAlgebras k) _⦋1⦌) : Prop :=
  IsFlat e ∧ (piZeroMap e).FaithfullyFlat

/-- A map `A → B` of animated algebras is étale if it is flat and `π₀ A → π₀ B` is an étale map
of commutative rings.

See more: gaitsgory-rozenblyum-vol1 p.147
Convention: the map A → B of algebras is the opposite of the map of affine schemes, and the source's condition on classical affine schemes is read on π₀ with Mathlib's étale ring maps; any ground ring k is allowed. -/
def IsEtale (e : (animatedAlgebras k) _⦋1⦌) : Prop :=
  IsFlat e ∧ (piZeroMap e).Etale

/-- A map `A → B` of animated algebras is smooth if it is flat and `π₀ A → π₀ B` is a smooth map
of commutative rings.

See more: gaitsgory-rozenblyum-vol1 p.147 -/
def IsSmooth (e : (animatedAlgebras k) _⦋1⦌) : Prop :=
  IsFlat e ∧ (piZeroMap e).Smooth

/-- For a map `A → B` of animated algebras, `π₀ B` is a finitely presented commutative algebra
over `π₀ A`.

See more: standard textbooks -/
def IsPiZeroFinitePresentation (e : (animatedAlgebras k) _⦋1⦌) : Prop :=
  (piZeroMap e).FinitePresentation

end DerivedGeometry.animatedAlgebras

end
