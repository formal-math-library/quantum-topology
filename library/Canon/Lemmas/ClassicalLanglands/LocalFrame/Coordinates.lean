/-
Etale coordinates on smooth algebras and their coordinate derivations.
-/
import Canon.DerivedGeometry.CoordinateSystem
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Local coordinates on smooth algebras

The derivations dual to a coordinate system commute, and a smooth algebra has coordinates on the
members of a cover by principal open sets.

## Main results

* `DerivedGeometry.CoordinateSystem.deriv_commute`: coordinate derivations commute.
* `DerivedGeometry.CoordinateSystem.localization`: coordinates restrict to localisations.
* `DerivedGeometry.exists_coordinateSystem_away`: a smooth algebra has coordinates near each prime.
-/

noncomputable section

namespace DerivedGeometry

open KaehlerDifferential

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

namespace CoordinateSystem

variable {ι : Type*} (c : CoordinateSystem k A ι)

/-- The derivation `∂/∂xᵢ` dual to the differential of the `i`-th coordinate. -/
def deriv (i : ι) : Derivation k A A :=
  (c.basis.coord i).compDer (D k A)

theorem deriv_apply (i : ι) (a : A) : c.deriv i a = c.basis.repr (D k A a) i :=
  rfl

@[simp]
theorem deriv_coord (i j : ι) [Decidable (i = j)] :
    c.deriv i (c.coord j) = if i = j then 1 else 0 := by
  classical
  rw [deriv_apply, ← c.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

/-- Two derivations that agree on the coordinates are equal. -/
theorem derivation_ext {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] {d e : Derivation k A M} (h : ∀ i, d (c.coord i) = e (c.coord i)) :
    d = e := by
  have hl : d.liftKaehlerDifferential = e.liftKaehlerDifferential :=
    c.basis.ext fun i => by
      rw [c.basis_apply, Derivation.liftKaehlerDifferential_comp_D,
        Derivation.liftKaehlerDifferential_comp_D, h]
  rw [← d.liftKaehlerDifferential_comp, hl, e.liftKaehlerDifferential_comp]

/-- A derivation is the combination of the coordinate derivations with its values on the
coordinates as coefficients. -/
theorem derivation_eq_sum [Fintype ι] (d : Derivation k A A) :
    d = ∑ i, d (c.coord i) • c.deriv i := by
  classical
  refine c.derivation_ext fun j => ?_
  change _ = Derivation.coeFnAddMonoidHom (∑ i, d (c.coord i) • c.deriv i) (c.coord j)
  simp [Derivation.coeFnAddMonoidHom]

/-- The coordinate derivations commute. -/
theorem deriv_commute (i j : ι) (a : A) : c.deriv i (c.deriv j a) = c.deriv j (c.deriv i a) := by
  classical
  let e : Derivation k A A := ⁅c.deriv i, c.deriv j⁆
  have he : e = 0 := c.derivation_ext fun l => by
    simp [e, Derivation.commutator_apply, apply_ite (c.deriv i), apply_ite (c.deriv j)]
  have h : e a = 0 := by rw [he]; rfl
  simpa [e, Derivation.commutator_apply, sub_eq_zero] using h

/-- Coordinates of an algebra give coordinates of each of its localisations. -/
def localization (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [IsLocalization S B] : CoordinateSystem k B ι where
  coord i := algebraMap A B (c.coord i)
  basis := c.basis.ofIsLocalizedModule B S (map k k A B)
  basis_apply i := by
    rw [Module.Basis.ofIsLocalizedModule_apply, c.basis_apply, map_D]

/-- The coordinate derivations of a localisation extend those of the algebra. -/
theorem deriv_localization (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [IsLocalization S B] (i : ι) (a : A) :
    (c.localization S B).deriv i (algebraMap A B a) = algebraMap A B (c.deriv i a) := by
  classical
  let d : Derivation k A B := ((c.localization S B).deriv i).compAlgebraMap A
  let e : Derivation k A B := (Algebra.linearMap A B).compDer (c.deriv i)
  have h : d = e := c.derivation_ext fun j => by
    change (c.localization S B).deriv i ((c.localization S B).coord j) =
      algebraMap A B (c.deriv i (c.coord j))
    simp [apply_ite (algebraMap A B)]
  exact Derivation.congr_fun h a

end CoordinateSystem

/-- A smooth algebra has coordinates on a basic open neighbourhood of each prime. -/
theorem exists_coordinateSystem_away [Algebra.Smooth k A] (p : Ideal A) [p.IsPrime] :
    ∃ f ∉ p, ∀ (B : Type _) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
      [IsLocalization.Away f B], ∃ n : ℕ, Nonempty (CoordinateSystem k B (Fin n)) := by
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k p
  refine ⟨f, hf, fun B _ _ _ _ _ => ?_⟩
  have hB : Algebra.IsStandardSmooth k B :=
    .of_algEquiv ((Localization.algEquiv (Submonoid.powers f) B).restrictScalars k)
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hB.out
  have : Finite ι := inferInstance
  let e := Finite.equivFin ((Set.range P.map)ᶜ : Set ι)
  refine ⟨_, ⟨⟨fun i => P.val (e.symm i), P.basisKaehler.reindex e, fun i => ?_⟩⟩⟩
  rw [Module.Basis.reindex_apply, Algebra.SubmersivePresentation.basisKaehler_apply]

end DerivedGeometry
