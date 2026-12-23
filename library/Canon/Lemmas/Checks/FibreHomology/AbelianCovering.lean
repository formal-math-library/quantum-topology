/-
The multivariable Alexander polynomials of a link are the orders of the first homology of its
universal abelian covering.
-/
import Canon.Lemmas.Checks.FibreHomology.LinkPolynomial

/-!
# Multivariable Alexander polynomials and the universal abelian covering

The multivariable Alexander polynomials of a link are defined by the abelianised commutator subgroup
of its group, `Knot.Link.IsMultivariableAlexanderPolynomial`.  This is the first homology of the
universal abelian covering `E` of the complement, on which the `i`-th variable acts as the covering
transformation over the meridians of the `i`-th component.

## Main results

* `Checks.FibreHomology.exists_addEquiv_multiModule`: the first homology of a covering with a
  commutative group is an Alexander module.
* `Checks.FibreHomology.isMultivariableAlexanderPolynomial_iff_isOrder`: the multivariable Alexander
  polynomials are the orders of `H₁(E; ℤ)`.
-/

open scoped Manifold TensorProduct
open Metric Alexander AddMonoidAlgebra Function

noncomputable section

namespace Checks.FibreHomology

section Covering

variable {A X E : Type} [AddCommGroup A] [TopologicalSpace X] [TopologicalSpace E] [AddAction A E]
  {p : E → X} (hp : IsAddQuotientCoveringMap p A)

/-- **The first homology of a covering with a commutative group as an Alexander module.**  The basis
elements of the group ring act as the covering transformations. -/
theorem exists_addEquiv_multiModule [PathConnectedSpace E] (e : E) :
    ∃ Φ : MultiModule (deckChar hp e) (deckChar_surjective hp) ≃+
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
      ∀ (a : A) (m), Φ ((single a (1 : ℤ) : AddMonoidAlgebra ℤ A) • m) =
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨fun y : E => a +ᵥ y, hp.continuous_const_vadd a⟩)).hom (Φ m) := by
  have hker : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = (deckChar hp e).ker := by
    rw [Hurewicz.range_map_eq_ker hp.toMultiplicative e]
    ext γ
    simp [deckChar, MonoidHom.mem_ker]
  let Ψ := Hurewicz.coveringHomologyEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    hp.toMultiplicative e _ hker
  let Φ : Additive (Abelianization (deckChar hp e).ker) ≃+
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) :=
    (TensorProduct.lid ℤ (Additive (Abelianization (deckChar hp e).ker))).symm.toAddEquiv.trans
      Ψ.symm.toAddEquiv
  have hΦ (k : (deckChar hp e).ker) : Ψ (Φ (Additive.ofMul (Abelianization.of k))) =
      (1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of k) := Ψ.apply_symm_apply _
  refine ⟨Φ, fun a m => ?_⟩
  induction m using MultiModule.induction_on with
  | h k =>
    obtain ⟨γ, hγ⟩ := hp.toMultiplicative.fundamentalGroupToMulOpposite_surjective ⟨e, rfl⟩
      (MulOpposite.op (Multiplicative.ofAdd a))
    have hγ' : deckChar hp e γ⁻¹ = Multiplicative.ofAdd a := by
      rw [map_inv, deckChar, MonoidHom.comp_apply, hγ]
      exact inv_inv (Multiplicative.ofAdd a)
    have h0 := single_smul_mk (deckChar hp e) (deckChar_surjective hp) γ⁻¹ k
    rw [hγ'] at h0
    have h1 : Ψ _ = LinearMap.baseChange ℤ _ (Ψ (Φ (Additive.ofMul (Abelianization.of k)))) :=
      Hurewicz.coveringHomologyEquiv_vadd (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) hp e _
        hker a γ hγ _
    rw [hΦ, LinearMap.baseChange_tmul] at h1
    exact Ψ.injective (((congrArg (Ψ ∘ Φ) h0).trans (hΦ _)).trans h1.symm)

end Covering

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {E : Type} [TopologicalSpace E] [AddAction (Fin n → ℤ) E] [PathConnectedSpace E]
  {p : E → L.complement} (hp : IsAddQuotientCoveringMap p (Fin n → ℤ)) {e : E}

/-- **The multivariable Alexander polynomials are read from the universal abelian covering.**  Let
`p : E → X` be the universal abelian covering of the complement `X` of a link with `n ≥ 1`
components, on which `ℤⁿ` acts so that a path over a meridian of the `i`-th component ends at the
translate of its start by the `i`-th basis vector.  The multivariable Alexander polynomials of the
link are the orders of `H₁(E; ℤ)`, the module over `ℤ[t₁^{±1}, …, tₙ^{±1}]` on which monomials act
as covering transformations. -/
theorem isMultivariableAlexanderPolynomial_iff_isOrder (hn : 0 < n)
    (hmer : ∀ i a (Γ : Path e (a +ᵥ e)), L.IsMeridian i (loopOver hp Γ) → a = Pi.single i 1)
    {N : Type*} [AddCommGroup N] [Module (AddMonoidAlgebra ℤ (Fin n → ℤ)) N]
    (Φ : N ≃+ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)))
    (hΦ : ∀ (a : Fin n → ℤ) (m), Φ ((single a (1 : ℤ) : AddMonoidAlgebra ℤ (Fin n → ℤ)) • m) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => a +ᵥ y, hp.continuous_const_vadd a⟩)).hom (Φ m))
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔
      Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) N Δ := by
  obtain ⟨Ψ, hΨ⟩ := exists_addEquiv_multiModule hp e
  have hχ := deckChar_surjective hp (e := e)
  let ψ := (MulEquiv.inv (Multiplicative (Fin n → ℤ))).toMonoidHom.comp (deckChar hp e)
  have hψ : Surjective ψ := (MulEquiv.inv (Multiplicative (Fin n → ℤ))).surjective.comp hχ
  have key (Δ) : L.IsMultivariableAlexanderPolynomial Δ ↔
      Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (MultiModule ψ hψ) Δ := by
    have := L.pathConnectedSpace_complement_sphere
    have := isGCDMonoid_int_pi n
    obtain ⟨a⟩ := L.nonempty_abelianization_addEquiv_sphere (p e)
    have h {Δ} (h : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (MultiModule ψ hψ) Δ) :
        L.IsMultivariableAlexanderPolynomial Δ := by
      refine ⟨p e, ψ, hψ, Abelianization.ker_eq_commutator_of_surjective a ψ hψ,
        fun i g hg => ?_, h⟩
      obtain ⟨a, Γ, rfl⟩ := exists_loopOver_eq hp g
      change (deckChar hp e (loopOver hp Γ))⁻¹ = _
      rw [deckChar_loopOver, hmer i a Γ hg, ofAdd_neg, inv_inv]
    obtain ⟨Δ₁, h₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
      (M := MultiModule ψ hψ)
    exact ⟨fun h' => h₁.of_associated ((h h₁).associated h'), h⟩
  have hinv {Δ} (h : L.IsMultivariableAlexanderPolynomial Δ) :
      L.IsMultivariableAlexanderPolynomial (invert n Δ) :=
    h.of_associated (associated_invert hn h).symm
  have h1 : L.IsMultivariableAlexanderPolynomial Δ ↔
      L.IsMultivariableAlexanderPolynomial (invert n Δ) :=
    ⟨hinv, fun h => invert_invert Δ ▸ hinv h⟩
  have h2 := isOrder_multiModule_congr _ hχ ψ hψ (.refl _) (AddEquiv.neg _) (fun _ => rfl) Δ
  refine h1.trans ((key _).trans (h2.trans (Module.isOrder_ringEquiv_iff (.refl _)
    (Ψ.trans Φ.symm) (MultiModule.map_smul_of_single _ hχ (RingHom.id _)
      (Ψ.trans Φ.symm).toAddMonoidHom fun a k => Φ.injective ?_)).symm))
  simp [hΨ, hΦ]

end Checks.FibreHomology
