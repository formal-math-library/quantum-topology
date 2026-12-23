/-
The torsion of an Euler structure when the maximal abelian covering is contractible.
-/
import Canon.Lemmas.Covering.FlatTorusMaximalAbelian
import Canon.Lemmas.CWComplex.ContractibleCovering
import Canon.Lemmas.EulerStructure.TorsionHomology

/-!
# The torsion of an Euler structure with a contractible maximal abelian covering

Let the maximal abelian covering of the finite CW complex `X` be contractible, and let
`φ = ι ∘ ψ` factor through a domain `Λ` in which `ψ(g) - 1` is a unit for some class `g`.  The
twisted complex over `Λ` has no homology, so its torsion is the image of a unit of `Λ`.  This
applies to every finite CW structure on the torus `ℝᵈ / ℤᵈ`.

## Main results

* `Topology.CWComplex.IsEulerTorsion.exists_unit_eq_of_contractibleSpace`: the general statement.
* `Manifold.FlatTorus.exists_unit_eq_of_isEulerTorsion`: the case of the torus.
-/

open AlgebraicTopology CategoryTheory

namespace Topology.CWComplex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)] {F : Type} [Field F] {Λ : Type} [CommRing Λ] [IsDomain Λ]
  {E : Type} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- **The torsion of an Euler structure with a contractible maximal abelian covering.**  If
`ψ(g) - 1` is a unit for some class `g`, every value of `τ^(ι ∘ ψ)(X, e, ω)` is non-zero and is
the image of a unit of `Λ`. -/
theorem IsEulerTorsion.exists_unit_eq_of_contractibleSpace [ContractibleSpace E]
    (hp : IsMaximalAbelianCovering p)
    {ψ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))) →+* Λ} {ι : Λ →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion (ι.comp ψ) e ω t)
    (g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))
    (hg : IsUnit (ψ (MonoidAlgebra.of ℤ _ g) - 1)) :
    t ≠ 0 ∧ ∃ u : Λˣ, t = ι u := by
  obtain ⟨f, -⟩ := (IsEulerTorsion.iff_ofCovering hp _ e ω t).1 h
  have hs := subsingleton_homology_extendScalars_of_contractibleSpace hp.1.toMultiplicative f ψ g hg
  have : Subsingleton (Λ ⧸ Ideal.span {(1 : Λ)}) := by
    rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_one]
  have := hs 0
  have := hs 1
  obtain ⟨hne, u, hu⟩ := h.exists_unit_eq_det_div_of_homology hp 1
    (by rw [map_one]; exact one_ne_zero) (0 : Matrix (Fin 0) (Fin 0) Λ)
    (by rw [Matrix.det_isEmpty, map_one]; exact one_ne_zero)
    ⟨LinearEquiv.ofSubsingleton _ _⟩ ⟨LinearEquiv.ofSubsingleton _ _⟩ fun i _ => hs i
  exact ⟨hne, u, by rw [hu, Matrix.det_isEmpty, map_one, mul_one, div_one]⟩

end Topology.CWComplex

/-- **The torsion of the torus.**  For every finite CW structure on `ℝᵈ / ℤᵈ`, if `ψ(g) - 1` is a
unit of `Λ` for some class `g`, every value of the torsion twisted by `ι ∘ ψ` is non-zero and is
the image of a unit of `Λ`. -/
theorem Manifold.FlatTorus.exists_unit_eq_of_isEulerTorsion {d : ℕ}
    [Topology.CWComplex (Set.univ : Set (Manifold.FlatTorus d))]
    [Topology.RelCWComplex.Finite (Set.univ : Set (Manifold.FlatTorus d))]
    {F : Type} [Field F] {Λ : Type} [CommRing Λ] [IsDomain Λ]
    {ψ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus d)))) →+* Λ}
    {ι : Λ →+* F} {e : Topology.CWComplex.EulerStructure (Manifold.FlatTorus d)}
    {ω : HomologyOrientation (Manifold.FlatTorus d)} {t : F}
    (h : Topology.CWComplex.IsEulerTorsion (ι.comp ψ) e ω t)
    (g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus d))))
    (hg : IsUnit (ψ (MonoidAlgebra.of ℤ _ g) - 1)) :
    t ≠ 0 ∧ ∃ u : Λˣ, t = ι u := by
  obtain ⟨E, _, _, p, hp, -⟩ := id h
  have := hp.contractibleSpace_flatTorus
  exact h.exists_unit_eq_of_contractibleSpace hp g hg
