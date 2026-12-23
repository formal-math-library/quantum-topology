/-
The Alexander polynomials of a space are the orders of the first homology of its infinite cyclic
covering.
-/
import Canon.Lemmas.Alexander.HomologyOne
import Canon.Lemmas.FoxMilnor.AlexanderBridge
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Links3.Covering.TorusCover
import Canon.Published3.Topology.InfiniteCyclicCoverHomology

/-!
# Alexander polynomials and the infinite cyclic covering

The Alexander polynomials of a space are defined by the abelianised commutator subgroup of its
fundamental group.  This is the first homology of the infinite cyclic covering, so the Alexander
polynomials of a space with infinite cyclic first homology are the orders of `H₁(E; ℤ)`, for the
infinite cyclic covering `E`.

## Main result

* `Alexander.isAlexanderPolynomial_iff_infiniteCyclicCover`.
-/

open AlgebraicTopology LaurentPolynomial

namespace Alexander

/-- **Alexander polynomials by the infinite cyclic covering.**  Let `p : E → C` be an infinite
cyclic covering with generating covering transformation `t`.  The Laurent polynomial `Δ` is an
Alexander polynomial of `C` exactly when `H₁(C; ℤ)` is infinite cyclic and `Δ(T)` or `Δ(T⁻¹)` is an
order of `H₁(E; ℤ)`, the module over `ℤ[T;T⁻¹]` on which `T` acts as `t`. -/
theorem isAlexanderPolynomial_iff_infiniteCyclicCover {C E : Type} [TopologicalSpace C]
    [TopologicalSpace E] {p : E → C} {t : E ≃ₜ E} (h : IsInfiniteCyclicCovering p t)
    (Δ : ℤ[T;T⁻¹]) : IsAlexanderPolynomial C Δ ↔
      Nonempty ((singularChainComplexB ℤ C).homology 1 ≃+ ℤ) ∧
        (_root_.Module.IsOrderB ℤ[T;T⁻¹] t.homologyModule Δ ∨
          _root_.Module.IsOrderB ℤ[T;T⁻¹] t.homologyModule (invert Δ)) := by
  have := h.2.2.1
  have hC : PathConnectedSpace C := h.2.1.pathConnectedSpace h.1.continuous
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨φ, hφ, -, hm⟩ := Published3.exists_deckCharacter h e
  let Φ := Published3.infiniteCyclicCoverHomologyEquiv h hφ hm
  have key (Δ : ℤ[T;T⁻¹]) : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ ↔
      _root_.Module.IsOrderB ℤ[T;T⁻¹] t.homologyModule Δ :=
    ⟨fun h => h.map_linearEquiv Φ, fun h => h.map_linearEquiv Φ.symm⟩
  let η := Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) (p e)
  refine ⟨fun hΔ => ?_, fun ⟨⟨i⟩, hΔ⟩ => ?_⟩
  · obtain ⟨-, x, hx⟩ := (isAlexanderPolynomial_iff_exists C Δ).1 hΔ
    have hG := hx.congr (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (p e))
    obtain ⟨hker, hord⟩ := hG.ker_eq_and_isOrder_or_isOrder_invert φ hφ
    refine ⟨⟨η.symm.trans ((MulEquiv.toAdditive
      ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ))).trans
          (AddEquiv.additiveMultiplicative ℤ))⟩, ?_⟩
    rwa [key, key] at hord
  · have : IsCyclic (Abelianization (FundamentalGroup C (p e))) :=
      isAddCyclic_additive_iff.1
        (isAddCyclic_of_surjective (η.trans i).symm (η.trans i).symm.surjective)
    have hker := φ.ker_eq_commutator_of_isCyclic_abelianization hφ
    rcases hΔ with hΔ | hΔ
    · exact ⟨hC, p e, φ, hφ, hker, (key Δ).2 hΔ⟩
    · have h1 : IsAlexanderPolynomialOfGroup (FundamentalGroup C (p e)) (invert Δ) :=
        ⟨φ, hφ, hker, (key _).2 hΔ⟩
      have h2 := h1.invert
      rw [involutive_invert Δ] at h2
      exact ⟨hC, p e, h2⟩

end Alexander
