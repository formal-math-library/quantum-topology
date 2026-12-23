import Canon.FurtherTheory.StolzTeichner.HomotopyRing
import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Graded.Sanity
import Canon.Lemmas.ComplementaryLemmas.LinearSphereRing.Functor
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereLoops

/-!
# Tests for the homotopy ring in degree zero

The ring `π₀A` is the part of degree zero of the homotopy ring. The sphere and the Eilenberg–MacLane
ring spectra are the examples: there `π₀S = ℤ` and `π₀HR = R`. Equivalences of ring spectra induce
isomorphisms, and between ring spectra whose other homotopy groups vanish there are no other maps
that do.
-/

namespace FurtherTheory

open ComplementaryLemmas CategoryTheory DirectSum FurtherNotions

namespace HomotopyRing

/-- Example: the ring `π₀S` of the sphere is the ring of integers. -/
theorem nonempty_sphere_ringEquiv_int : Nonempty (homotopyRing.obj sphereRing ≃+* ℤ) :=
  HomotopyPiece.nonempty_ringEquiv_int
    ((homotopyGroupEquiv sphereRing 0).trans sphereZeroEquiv.symm)

/-- Example: the ring `π₀` of the Eilenberg–MacLane ring spectrum of a commutative ring `R` is
`R`. -/
theorem nonempty_linearSphereRing_ringEquiv (R : Type) [CommRing R] :
    Nonempty (homotopyRing.obj (linearSphereRing R) ≃+* R) :=
  ⟨(RingEquiv.ofBijective _ LinearSphereRing.bijective_toHomotopyRing).symm⟩

/-- These isomorphisms are natural: on the Eilenberg–MacLane ring spectra the functor is a left
inverse of the one that makes them from commutative rings. -/
theorem nonempty_functor_iso :
    Nonempty (LinearSphereRing.functor ⋙ homotopyRing ≅ 𝟭 CommRingCat.{0}) :=
  ⟨LinearSphereRing.functorIso⟩

variable {A B : CommutativeRingSpectrum} {x y : homotopyRing.obj A} {m n : ℕ}
  (hm : 2 ≤ m) (hn : 2 ≤ n)

variable (A) in
/-- The ring `π₀A` is the part of degree zero of the homotopy ring. -/
theorem exists_ringHom : ∃ f : homotopyRing.obj A →+* ⨁ k, HomotopyPiece A.obj k,
    Function.Injective f ∧ Set.range f = Set.range (of (HomotopyPiece A.obj) 0) :=
  ⟨{ __ := incl, map_one' := incl_one, map_mul' := incl_mul }, incl_injective,
    EquivLike.range_comp (of (HomotopyPiece A.obj) 0) (homotopyGroupEquiv A 0)⟩

/-- The product of the classes of any two loops is the class of their product. -/
theorem mul_eq (p : GenLoop (Fin m) (A.obj.X m) (A.obj.base m))
    (q : GenLoop (Fin n) (A.obj.X n) (A.obj.base n)) (hx : x = ofLoop rfl hm p)
    (hy : y = ofLoop rfl hn q) :
    x * y = ofLoop rfl (hm.trans (m.le_add_right n)) (A.obj.mulLoop p q) := by
  subst hx hy
  exact mk_mul ⟨⟨m, hm⟩, p⟩ ⟨⟨n, hn⟩, q⟩

/-- A map of ring spectra sends the class of a loop to the class of its image. -/
theorem map_eq (φ : A ⟶ B) (p : GenLoop (Fin n) (A.obj.X n) (A.obj.base n))
    (hx : x = ofLoop rfl hn p) :
    homotopyRing.map φ x = ofLoop rfl hn ((underlyingSpectrum.map φ).mapLoop n p) := by
  subst hx
  exact mapHom_mk φ ⟨⟨n, hn⟩, p⟩

/-- An equivalence of ring spectra induces an isomorphism on `π₀`. -/
theorem bijective_map {φ : A ⟶ B}
    (h : SequentialSpectrum.weakEquivalences (underlyingSpectrum.map φ)) :
    Function.Bijective (homotopyRing.map φ) :=
  h 0

/-- If the homotopy groups of two ring spectra outside the degree zero are trivial, then a map
between them is an equivalence if and only if it induces an isomorphism on `π₀`. -/
theorem weakEquivalences_iff_bijective {φ : A ⟶ B}
    (hA : ∀ k ≠ 0, Subsingleton ((underlyingSpectrum.obj A).homotopyGroup k))
    (hB : ∀ k ≠ 0, Subsingleton ((underlyingSpectrum.obj B).homotopyGroup k)) :
    SequentialSpectrum.weakEquivalences (underlyingSpectrum.map φ) ↔
      Function.Bijective (homotopyRing.map φ) := by
  refine ⟨bijective_map, fun h k => ?_⟩
  obtain rfl | hk := eq_or_ne k 0
  · exact h
  · have := hA k hk
    have := hB k hk
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨1, Subsingleton.elim _ _⟩⟩

end HomotopyRing

end FurtherTheory
