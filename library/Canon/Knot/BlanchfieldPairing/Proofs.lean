/-
The Blanchfield pairing of a knot: proofs.
-/
import Canon.Knot.BlanchfieldPairing.Statements
import Canon.Lemmas.Knot.Blanchfield.BlanchfieldValue
import Canon.Lemmas.Alexander.Blanchfield.Nonsingular
import Canon.Lemmas.Knot.Blanchfield.Covering
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Canon.Lemmas.Knot.Blanchfield.SurfaceIsometry

/-!
# The Blanchfield pairing

The value on cycles is an equivariant intersection number, which gives independence of the
choices, sesquilinearity and the Hermitian symmetry; nonsingularity follows from the values on a
Seifert matrix, which presents the pairing.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace Knot

/-- The Blanchfield pairing of a knot is a nonsingular Hermitian form.

Route: general position is `Knot.exists_generalPosition`; independence of the choices is
`Knot.pairingFraction_eq_of_cycleClass_eq`, the intersection number being the index of a product
chain at the diagonal. Friedl and Powell read both properties off a Hermitian matrix made from a
Seifert matrix; here `Knot.exists_isSphereSeifertMatrix_of_knot` and
`Knot.IsLinkingNumberCovering.exists_seifertModule_equiv_isBlanchfieldValue` give the values by a
Seifert matrix. Departures: the Hermitian symmetry is proved on chains
(`Knot.exists_cross_mul_eq`), and `Alexander.bijective_of_eq_blanchfieldValue` checks the
nonsingularity on the matrix, in place of Ranicki's equivalence of linking forms with symmetric
complexes. -/
theorem exists_blanchfieldPairing_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (E : Type) (_ : TopologicalSpace E) (p : E → K.complement) (t : E ≃ₜ E),
      IsLinkingNumberCovering K p t) ∧
    ∀ {E : Type} [TopologicalSpace E] (p : E → K.complement) (t : E ≃ₜ E),
      ∀ h : IsLinkingNumberCovering K p t,
    Module.Finite ℤ[T;T⁻¹] (t.DeckHomology h.1) ∧
      Module.IsTorsion ℤ[T;T⁻¹] (t.DeckHomology h.1) ∧
      ∃ Bl : t.DeckHomology h.1 →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
          (t.DeckHomology h.1 →ₗ[ℤ[T;T⁻¹]] FractionRing ℤ[T;T⁻¹] ⧸
            LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))),
        (∀ a b (f g : ℤ[T;T⁻¹]), g ≠ 0 →
          (IsBlanchfieldValue h a b (Submodule.Quotient.mk
              (algebraMap _ (FractionRing ℤ[T;T⁻¹]) (invert f) / algebraMap _ _ (invert g))) ↔
            Bl a b = Submodule.Quotient.mk
              (algebraMap _ (FractionRing ℤ[T;T⁻¹]) f / algebraMap _ _ g))) ∧
        (∀ a b (f g : ℤ[T;T⁻¹]), g ≠ 0 →
          Bl a b = Submodule.Quotient.mk
            (algebraMap _ (FractionRing ℤ[T;T⁻¹]) f / algebraMap _ _ g) →
          Bl b a = Submodule.Quotient.mk
            (algebraMap _ (FractionRing ℤ[T;T⁻¹]) (invert f) / algebraMap _ _ (invert g))) ∧
        Function.Bijective Bl := by
  refine ⟨exists_isLinkingNumberCovering K, fun {E} _ p t h => ?_⟩
  have htor := h.isTorsion_deckHomology
  obtain ⟨Bl, hBl⟩ := exists_sesquilinear_blanchfieldValue h htor
  have key : ∀ P Δ : ℤ[T;T⁻¹], pairingFraction P (invert Δ) = Submodule.Quotient.mk
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) P / algebraMap _ _ Δ) := fun P Δ => by
    rw [pairingFraction, involutive_invert]
  refine ⟨h.finite_deckHomology, htor, Bl, fun a b f g hg => ?_, fun a b f g hg hab => ?_, ?_⟩
  · have hg' : invert g ≠ 0 := (map_ne_zero_iff _ invert.injective).2 hg
    show IsBlanchfieldValue h a b (pairingFraction (invert f) g) ↔ _
    rw [← key f g]
    constructor
    · intro hv
      have := IsBlanchfieldValue.swap h htor hg hv
      rw [involutive_invert] at this
      exact ((hBl a b _).1 this).symm
    · intro hv
      have := IsBlanchfieldValue.swap h htor hg' ((hBl a b _).2 hv.symm)
      rwa [involutive_invert] at this
  · have hg' : invert g ≠ 0 := (map_ne_zero_iff _ invert.injective).2 hg
    rw [← key f g] at hab
    have := IsBlanchfieldValue.swap h htor hg' ((hBl a b _).2 hab.symm)
    rw [involutive_invert] at this
    exact ((hBl b a _).1 this).symm
  · obtain ⟨n, V, hV⟩ := exists_isSphereSeifertMatrix_of_knot K
    obtain ⟨φ, hφ⟩ := h.exists_seifertModule_equiv_isBlanchfieldValue hV
    have hval : ∀ x y, Bl (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) =
        V.blanchfieldValue y x := fun x y => (hφ y x _).1 ((hBl _ _ _).2 rfl)
    exact Alexander.bijective_of_eq_blanchfieldValue hV.isUnit_det_sub_transpose φ Bl hval

/-- A Seifert matrix presents the Blanchfield pairing.

Route: the covering is cut along a Seifert surface.  The presentation by `T V - Vᵀ` is
`Knot.IsLinkingNumberCovering.isPresentationMatrix_of_isSphereSeifertMatrix`.  The curves dual to
a basis of the surface lift to a sheet, the collar to 2-chains
(`Knot.IsLinkingNumberCovering.exists_lifted_chains_index`); intersection numbers in the chart
are linking numbers (`Knot.crossingIndex_loopChain_eq_curveLinkingNumber`), so the values are
those of `Knot.exists_values_of_lifted_chains`.  That the dual curves give the isomorphism
follows from these values (`Alexander.exists_presentation_of_pairing_values`), and a change of
basis is `Matrix.exists_linearEquiv_seifertModule_congr`.  Departure: Friedl and Powell read the
presentation off a Mayer–Vietoris sequence and the values off their formula for the pairing on a
dual surface, with its intersection form (Rolfsen, Chapter 8) and the surjectivity of `ι₊`; the
lifted 2-chains take the place of all three. -/
theorem exists_blanchfieldIsometry_seifertModule_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (hV : IsSphereSeifertMatrix K V) :
    (∃ (E : Type) (_ : TopologicalSpace E) (p : E → K.complement) (t : E ≃ₜ E),
      IsLinkingNumberCovering K p t) ∧
    ∀ {E : Type} [TopologicalSpace E] (p : E → K.complement) (t : E ≃ₜ E),
      ∀ h : IsLinkingNumberCovering K p t,
    Module.Finite ℤ[T;T⁻¹] (t.DeckHomology h.1) ∧
      Module.IsTorsion ℤ[T;T⁻¹] (t.DeckHomology h.1) ∧
      (V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).det ≠ 0 ∧
      (∀ x x' y y' : Fin n → ℤ[T;T⁻¹],
        (Submodule.Quotient.mk x : V.seifertModule) = Submodule.Quotient.mk x' →
        (Submodule.Quotient.mk y : V.seifertModule) = Submodule.Quotient.mk y' →
          V.blanchfieldValue x y = V.blanchfieldValue x' y') ∧
      ∃ φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] t.DeckHomology h.1, ∀ x y q,
        IsBlanchfieldValue h (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) q ↔
          q = V.blanchfieldValue x y := by
  refine ⟨exists_isLinkingNumberCovering K, fun {E} _ p t h => ⟨h.finite_deckHomology,
    h.isTorsion_deckHomology,
    Matrix.det_map_C_sub_T_smul_transpose_ne_zero V hV.isUnit_det_sub_transpose,
    fun x x' y y' hx hy => Matrix.blanchfieldValue_congr hV.isUnit_det_sub_transpose hx hy,
    h.exists_seifertModule_equiv_isBlanchfieldValue hV⟩⟩

end Knot
