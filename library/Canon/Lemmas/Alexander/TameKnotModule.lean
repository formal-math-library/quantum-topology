/-
The Alexander modules of tame knots: square presentations, type K, symmetry of the order.
-/
import Canon.Knot.TameKnot
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.SquarePresentation
import Canon.Lemmas.Alexander.ValueAtOne
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.KnotGroupPresentation
import Canon.Lemmas.Knot.PolygonRounding
import Mathlib.RingTheory.OrzechProperty

/-!
# The Alexander modules of tame knots

The complement of a tame knot is homeomorphic to the complement of a smooth knot
(`Knot.IsTameKnot.exists_link_homeomorph`), so what is known for smooth knots passes to tame
knots: the Alexander module has a square presentation matrix, it is finitely generated, `1 - T`
acts bijectively on it (a surjective endomorphism of a finitely generated module is injective),
and the Alexander polynomials, the generators of the ideal of the determinant of a square
presentation matrix, are symmetric up to units and take the value `± 1` at `1`.

## Main results

* `Knot.IsTameKnot.exists_link_homeomorph`
* `Alexander.Module.bijective_one_sub_T_smul`
* `Alexander.Module.exists_square_presentation_of_isTameKnot`
* `Alexander.IsAlexanderPolynomial.associated_invert_of_isTameKnot`
* `Alexander.IsAlexanderPolynomial.eval₂_one_of_isTameKnot`
-/

open scoped Manifold
open LaurentPolynomial Metric

/-- The complement of a tame knot is homeomorphic to the complement of a smooth knot. -/
theorem Knot.IsTameKnot.exists_link_homeomorph
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : Knot.IsTameKnot C) :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Nonempty (↥K.complement ≃ₜ ↥Cᶜ) := by
  obtain ⟨P, hP, hCP⟩ := hC
  obtain ⟨K₀, hK₀⟩ := hP.exists_link_ambientIsotopic
  obtain ⟨K, hK⟩ : ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.AmbientIsotopic K.carrier C := ⟨K₀.toSphere, (hCP.trans hK₀).symm⟩
  obtain ⟨h, rfl⟩ := hK.coarseEquivalent
  exact ⟨K, ⟨(Homeomorph.setCongr rfl).trans
    (Knot.complHomeomorph h (rfl : h '' K.carrier = h '' K.carrier))⟩⟩

namespace Alexander

variable {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- `1 - T` acts bijectively on a finitely generated Alexander module of a group whose
abelianisation is infinite cyclic. -/
theorem Module.bijective_one_sub_T_smul {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (hker : φ.ker = commutator G)
    [_root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ)] :
    Function.Bijective fun x : Alexander.Module φ hφ => (1 - T 1 : ℤ[T;T⁻¹]) • x := by
  have hs : Function.Surjective
      (LinearMap.lsmul ℤ[T;T⁻¹] (Alexander.Module φ hφ) (1 - T 1)) := by
    intro y
    obtain ⟨x, hx⟩ := Module.surjective_T_smul_sub φ hφ hker (-y)
    refine ⟨x, ?_⟩
    replace hx : (T 1 : ℤ[T;T⁻¹]) • x - x = -y := hx
    rw [LinearMap.lsmul_apply, sub_smul, one_smul, ← neg_sub, hx, neg_neg]
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism
    (LinearMap.lsmul ℤ[T;T⁻¹] (Alexander.Module φ hφ) (1 - T 1)) hs, hs⟩

/-- The Alexander module of a tame knot has a square presentation matrix, whose determinant is an
order of the module and an Alexander polynomial of the knot; the kernel of the surjection is the
commutator subgroup. -/
theorem Module.exists_square_presentation_of_isTameKnot (hC : Knot.IsTameKnot C) (x : ↥Cᶜ)
    (φ : FundamentalGroup ↥Cᶜ x →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    φ.ker = commutator (FundamentalGroup ↥Cᶜ x) ∧
      ∃ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]),
        Nonempty (Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]]
          (Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) ∧
        _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) P.det ∧
        IsAlexanderPolynomial ↥Cᶜ P.det := by
  obtain ⟨K, ⟨h⟩⟩ := hC.exists_link_homeomorph
  obtain ⟨y, rfl⟩ := h.surjective x
  let e : FundamentalGroup ↥K.complement y ≃* FundamentalGroup ↥Cᶜ (h y) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv h.toHomotopyEquiv y
  have hcyc := K.isCyclic_abelianization_fundamentalGroup_complement y
  have : IsCyclic (Abelianization (FundamentalGroup ↥Cᶜ (h y))) :=
    isCyclic_of_surjective (MulEquiv.abelianizationCongr e)
      (MulEquiv.abelianizationCongr e).surjective
  obtain ⟨n, P, hP, hdet⟩ :=
    Module.exists_square_presentation_of_knot K y e.symm φ hφ
  exact ⟨φ.ker_eq_commutator_of_isCyclic_abelianization hφ, n, P, hP, hdet,
    (isAlexanderPolynomial_complement_of_isOrder_of_mulEquiv K y e.symm φ hφ hdet).of_homeomorph
      h⟩

/-- The Alexander module of a tame knot is finitely generated. -/
theorem Module.finite_of_isTameKnot (hC : Knot.IsTameKnot C) (x : ↥Cᶜ)
    (φ : FundamentalGroup ↥Cᶜ x →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ) := by
  obtain ⟨-, n, P, ⟨E⟩, -⟩ := Module.exists_square_presentation_of_isTameKnot hC x φ hφ
  exact _root_.Module.Finite.equiv E.symm

/-- The Alexander polynomials of a tame knot are symmetric up to units. -/
theorem IsAlexanderPolynomial.associated_invert_of_isTameKnot (hC : Knot.IsTameKnot C)
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsAlexanderPolynomial ↥Cᶜ Δ) :
    Associated (LaurentPolynomial.invert Δ) Δ := by
  obtain ⟨K, ⟨h⟩⟩ := hC.exists_link_homeomorph
  exact (hΔ.of_homeomorph h.symm).associated_invert_of_knot

/-- The Alexander polynomials of a tame knot take the values `± 1` at `1`. -/
theorem IsAlexanderPolynomial.eval₂_one_of_isTameKnot (hC : Knot.IsTameKnot C)
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsAlexanderPolynomial ↥Cᶜ Δ) :
    eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1 := by
  obtain ⟨K, ⟨h⟩⟩ := hC.exists_link_homeomorph
  exact (hΔ.of_homeomorph h.symm).eval₂_one_of_knot

/-- The Alexander polynomials of a tame knot are the associates of any one of them. -/
theorem IsAlexanderPolynomial.iff_associated_of_isTameKnot (hC : Knot.IsTameKnot C)
    {Δ₀ : ℤ[T;T⁻¹]} (h₀ : IsAlexanderPolynomial ↥Cᶜ Δ₀) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥Cᶜ Δ ↔ Associated Δ Δ₀ := by
  refine ⟨fun h => ?_, fun h => h₀.of_associated h.symm⟩
  rcases h.associated_or h₀ with ha | ha
  · exact ha
  · exact ha.trans (h₀.associated_invert_of_isTameKnot hC)

end Alexander
