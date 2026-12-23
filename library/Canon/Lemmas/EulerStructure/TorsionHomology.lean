/-
The torsion of an Euler structure from the homology of the maximal abelian covering.
-/
import Canon.Lemmas.CWComplex.TorsionHomology
import Canon.Lemmas.EulerStructure.TorsionUnique
import Canon.Lemmas.Torsion.Unique

/-!
# The torsion of an Euler structure from the homology of the maximal abelian covering

Let `X` be a finite CW complex with an Euler structure `e` and a homology orientation `ω`, and
`p : E → X` a maximal abelian covering.

* `Topology.CWComplex.IsEulerTorsion.OfCovering.exists_isReidemeisterTorsion`: a value of the
  torsion `τ^φ(X, e, ω)` is, up to sign, a Reidemeister torsion of `X` with respect to `φ`,
  computed in `p`.
* `Topology.CWComplex.IsEulerTorsion.exists_unit_eq_det_div_of_homology`: let `φ = ι ∘ ψ`
  factor through a domain `Λ`.  If the homology of `Λ ⊗_ψ C_*(E)` is `Λ / (a)` in degree `0`,
  the cokernel of a square matrix `P` in degree `1` and zero in the degrees at least `2`, with
  `ι a ≠ 0` and `ι (det P) ≠ 0`, then every value of `τ^φ(X, e, ω)` is non-zero and equal to
  `ι (det P) / ι a` times the image of a unit of `Λ`.
-/

open AlgebraicTopology CategoryTheory

namespace Topology.CWComplex

universe u v

section Sign

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)] {F : Type v} [Field F] {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- A value of the torsion of an Euler structure computed in a covering with group `H₁(X)` is,
up to sign, a Reidemeister torsion of `X` computed in that covering. -/
theorem IsEulerTorsion.OfCovering.exists_isReidemeisterTorsion
    {hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))}
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion.OfCovering p hp φ e ω t) :
    ∃ (s : ℤˣ) (t₀ : F), IsReidemeisterTorsion hp.toMultiplicative φ t₀ ∧
      t = ((s : ℤ) : F) * t₀ := by
  obtain ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, -, htor, -, -, -, hm, rfl⟩ := h
  have hm' : ∀ i, m < i → N i = 0 := fun i hi => by
    by_contra hne
    exact absurd (Finset.mem_Iic.1 (hm i hne)) (not_le.2 hi)
  have hne : Torsion.signRefinedTorsion m _ cR hR ≠ 0 := by
    unfold Torsion.signRefinedTorsion
    rw [if_pos hm']
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Torsion.torsion_ne_zero _ cR hR m hm')
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨-1, t₀, ⟨f, ε, N, ord, htor⟩, by rw [sign_neg hlt]; simp⟩
  · exact ⟨1, t₀, ⟨f, ε, N, ord, htor⟩, by rw [sign_pos hgt]; simp⟩

end Sign

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)] {F : Type} [Field F] {E : Type} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

variable {Λ : Type} [CommRing Λ] [IsDomain Λ]

/-- **The torsion of an Euler structure from the homology of the maximal abelian covering.**
Let `p : E → X` be a maximal abelian covering of the finite CW complex `X` and let
`φ = ι ∘ ψ : ℤ[H₁(X)] → Λ → F` factor through a domain `Λ`.  If the homology of
`Λ ⊗_ψ C_*(E)` is `Λ / (a)` in degree `0`, the cokernel of a square matrix `P` over `Λ` in
degree `1` and zero in the degrees at least `2`, and if `ι a ≠ 0` and `ι (det P) ≠ 0`, then
every value `t` of the torsion `τ^φ(X, e, ω)` is non-zero and `t = ι u * ι (det P) / ι a` for a
unit `u` of `Λ`. -/
theorem IsEulerTorsion.exists_unit_eq_det_div_of_homology (hp : IsMaximalAbelianCovering p)
    {ψ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))) →+* Λ} {ι : Λ →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion (ι.comp ψ) e ω t) (a : Λ) (ha : ι a ≠ 0) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) Λ) (hP : ι P.det ≠ 0)
    (h0 : Nonempty ((ExtendScalars.complex ψ
      (coveringCellularChainComplex hp.1.toMultiplicative)).homology 0 ≃ₗ[Λ]
        Λ ⧸ Ideal.span {a}))
    (h1 : Nonempty ((ExtendScalars.complex ψ
      (coveringCellularChainComplex hp.1.toMultiplicative)).homology 1 ≃ₗ[Λ]
        (Fin n → Λ) ⧸ LinearMap.range P.mulVecLin))
    (h2 : ∀ i, 2 ≤ i → Subsingleton ((ExtendScalars.complex ψ
      (coveringCellularChainComplex hp.1.toMultiplicative)).homology i)) :
    t ≠ 0 ∧ ∃ u : Λˣ, t = ι u * ι P.det / ι a := by
  obtain ⟨s, t₀, ht₀, rfl⟩ :=
    ((IsEulerTorsion.iff_ofCovering hp _ e ω t).1 h).exists_isReidemeisterTorsion
  obtain ⟨-, u, rfl⟩ := ht₀.exists_unit_eq_det_div_of_homology a ha P hP h0 h1 h2
  have hu : ι u ≠ 0 := (u.isUnit.map ι).ne_zero
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨by simpa using div_ne_zero (mul_ne_zero hu hP) ha, u, by simp⟩
  · refine ⟨?_, -u, ?_⟩
    · simpa using div_ne_zero (mul_ne_zero hu hP) ha
    · have hneg : ι ((-u : Λˣ) : Λ) = -ι (u : Λ) := by rw [Units.val_neg, map_neg]
      rw [hneg]
      push_cast
      ring

end Topology.CWComplex
