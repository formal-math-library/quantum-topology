import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExactShift

/-!
# Resolutions of Koszul duals

Along a map `ρ : R ⟶ Λ` to the exterior algebra on `n` generators over `C`, a semifree module is
Koszul resolved with respect to a set `Z` of polynomials when it resolves the restriction of the
Koszul dual of a finitely generated graded module killed by `Z`.  These modules are what the
coherent modules with support on the zeros of `Z` are built from.

## Main results

* `DerivedGeometry.SupportConditions.IsKoszulResolved`: the class;
* `DerivedGeometry.SupportConditions.IsKoszulResolved.shift`: it is closed under shifts.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
  {R : DGAlgCat.{u} k}

/-- The module resolves the restricted Koszul dual of a finitely generated graded module killed
by `Z`. -/
def IsKoszulResolved (ρ : R ⟶ (exteriorDG k C (Fin n → C)).obj)
    (Z : Set (MvPolynomial (Fin n) C)) (X : SemifreeModule R) : Prop :=
  ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module C N) (_ : Module (MvPolynomial (Fin n) C) N)
    (_ : IsScalarTower C (MvPolynomial (Fin n) C) N) (G : PolyGrading C n N)
    (q : X.toDGModule ⟶ (G.koszulDual k).restrictScalars ρ),
    Module.Finite (MvPolynomial (Fin n) C) N ∧ (∀ g ∈ Z, ∀ v : N, g • v = 0) ∧
      DGModule.quasiIsomorphisms R q

namespace IsKoszulResolved

variable {ρ : R ⟶ (exteriorDG k C (Fin n → C)).obj} {Z Z' : Set (MvPolynomial (Fin n) C)}
  {X : SemifreeModule R}

/-- Fewer conditions. -/
theorem mono (hX : IsKoszulResolved ρ Z X) (h : Z' ⊆ Z) : IsKoszulResolved ρ Z' X :=
  let ⟨N, i, j, l, m, G, q, hN, hZ, hq⟩ := hX
  ⟨N, i, j, l, m, G, q, hN, fun g hg => hZ g (h hg), hq⟩

/-- A shift resolves the Koszul dual of the shifted grading. -/
theorem shift (hX : IsKoszulResolved ρ Z X) (a : ℤ) : IsKoszulResolved ρ Z (X.shift a) := by
  obtain ⟨N, i, j, l, m, G, q, hN, hZ, hq⟩ := hX
  obtain ⟨q', hq'⟩ := G.exists_quasiIso_koszulDual_shift ρ a hq
  exact ⟨N, i, j, l, m, G.shift a, q', hN, hZ, hq'⟩

end IsKoszulResolved

end DerivedGeometry.SupportConditions
