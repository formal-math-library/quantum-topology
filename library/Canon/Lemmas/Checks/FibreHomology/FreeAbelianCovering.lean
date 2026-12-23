/-
The Alexander polynomial of a 3-manifold from the homology of its free abelian covering.
-/
import Canon.Lemmas.Alexander.FoxPolynomialCyclic
import Canon.Lemmas.Alexander.McMullen.RationalSplitting
import Canon.Lemmas.Checks.FibreHomology.Exterior
import Canon.Lemmas.Lescop.CycleRowsLine
import Canon.Lemmas.Manifold3.FreeFirstHomology

/-!
# The Alexander polynomial and the universal free abelian covering

Let `M` be a compact connected 3-manifold, possibly with boundary, with first Betti number at least
one, `H` its first homology modulo torsion and `p : E → M` the covering with group `H` that belongs
to the kernel of `π₁(M) → H`.  The homology of `E` relative to the fibre of a point is a module over
`ℤ[H]`.  The Alexander polynomials `Manifold3.IsAlexanderPolynomial`, orders of the first homology
of the covering, are the greatest common divisors of the first elementary ideal of this module.

## Main results

* `Manifold3.isAlexanderPolynomial_iff_isIdealGCD`: this agreement.
* `Manifold3.exists_freeAbelianCovering`: the covering and finite presentations of the module exist.
-/

open scoped Manifold
open Set Function Alexander Checks.FibreHomology

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

section Covering

variable {E : Type} [TopologicalSpace E] {p : E → M} {e : E}
  [AddAction (FreeFirstHomology M (p e)) E]
  (hp : IsAddQuotientCoveringMap p (FreeFirstHomology M (p e)))
  (he : ∀ h (Γ : Path e (h +ᵥ e)),
    freeClass (Additive.ofMul (Abelianization.of (loopOver hp Γ))) = h)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
include he in
/-- The character of the universal free abelian covering is the map to the deck group. -/
theorem deckChar_eq_deckClass : deckChar hp e = deckClass M (p e) := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨h, Γ, rfl⟩ := exists_loopOver_eq hp g
  refine Multiplicative.toAdd.injective ?_
  rw [deckChar_loopOver, deckClass_apply, he, toAdd_ofAdd]

include he in
/-- **The Alexander polynomial of a 3-manifold is read from the relative homology of its universal
free abelian covering.**  Let `M` be a compact connected 3-manifold, possibly with boundary, with
first Betti number at least one, `H` its first homology modulo torsion and `p : E → M` the covering
with group `H`, on which `H` acts so that a path from `e` over a loop of class `h` ends at `h +ᵥ e`.
Let the matrix `R` present the homology of `E` relative to the fibre of the base point, as a module
over `ℤ[H]`: `f` is onto and the rows of `R` span its kernel.  The Alexander polynomials of `M` are
the greatest common divisors of the minors of `R` whose size is one less than the number of
columns. -/
theorem isAlexanderPolynomial_iff_isIdealGCD [PathConnectedSpace E]
    (hb : 1 ≤ AlgebraicTopology.bettiNumber 1 M) {ι κ : Type*} [Fintype κ]
    (R : Matrix ι κ (AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))))
    (f : (κ → AddMonoidAlgebra ℤ (FreeFirstHomology M (p e)))
      →ₗ[AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))] FibreModule hp (p e)) (hf : Surjective f)
    (hR : LinearMap.ker f =
      Submodule.span (AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))) (range R))
    (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))) :
    IsAlexanderPolynomial (p e) Δ ↔ IsIdealGCD (R.elementaryIdeal 1) Δ := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := FurtherProofs.isFinitelyPresented_fundamentalGroup_of_chartedSpace (𝓡∂ 3) M (p e)
  obtain ⟨k, m, r, π, hπ, hker⟩ :=
    exists_presentation_of_isFinitelyPresented (FundamentalGroup M (p e))
  have : Group.FG (FundamentalGroup M (p e)) := Group.fg_of_surjective hπ
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := M) (x₀ := p e)
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℤ (FreeFirstHomology M (p e)) = n := ⟨_, rfl⟩
  rw [bettiNumber_one_eq_finrank (x₀ := p e), hn, Nat.one_le_cast] at hb
  obtain ⟨f₀, hf₀, hker₀⟩ := exists_presentation hp hπ hker
  rw [Matrix.elementaryIdeal_eq_of_surjective R _ f f₀ hf hf₀ hR hker₀ 1,
    deckChar_eq_deckClass hp he]
  let φ : PresentedGroup (range r) ≃* FundamentalGroup M (p e) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ)
  have hφ : φ.toMonoidHom.comp (PresentedGroup.mk (range r)) = π := MonoidHom.ext fun _ => rfl
  let α : FreeFirstHomology M (p e) ≃+ (Fin n → ℤ) :=
    (Module.finBasisOfFinrankEq ℤ (FreeFirstHomology M (p e)) hn).equivFun.toAddEquiv
  let ψ : FundamentalGroup M (p e) →* Multiplicative (Fin n → ℤ) :=
    (AddMonoidHom.toMultiplicative α.toAddMonoidHom).comp (deckClass M (p e))
  have hψ : Surjective ψ := α.surjective.comp deckClass_surjective
  let σ := AddMonoidAlgebra.mapDomainRingEquiv ℤ α
  have hσ : (multiMatrix r ((deckClass M (p e)).comp π)).map (σ : _ →+* _) =
      multiMatrix r (ψ.comp π) := map_multiMatrix_mapDomain α.toAddMonoidHom r _
  have key : IsAlexanderPolynomial (p e) Δ ↔
      IsIdealGCD ((multiMatrix r (ψ.comp π)).elementaryIdeal 1) (σ Δ) := by
    refine (isOrder_multiModule_congr (deckClass M (p e)) deckClass_surjective ψ hψ
      (MulEquiv.refl _) α (fun _ => rfl) Δ).symm.trans ?_
    rw [← hφ, ← MonoidHom.comp_assoc, ← matrix_map_lift]
    rcases (show n = 1 ∨ 2 ≤ n by lia) with rfl | hn'
    · exact isOrder_multiModule_iff_matrix_one ψ hψ r φ (σ Δ)
    · exact isOrder_multiModule_iff_matrix hn' ψ hψ r φ (σ Δ)
  rw [key, ← hσ, McMullen.elementaryIdeal_map]
  refine ⟨fun h => ?_, fun h => h.map σ⟩
  have h1 := h.map σ.symm
  rwa [Ideal.map_map, RingEquiv.symm_apply_apply, RingEquiv.symm_comp, Ideal.map_id] at h1

end Covering

/-- **The universal free abelian covering exists**, and its homology relative to the fibre of the
base point has a finite presentation. -/
theorem exists_freeAbelianCovering (x₀ : M) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → M) (e : E)
      (_ : AddAction (FreeFirstHomology M (p e)) E)
      (hp : IsAddQuotientCoveringMap p (FreeFirstHomology M (p e))), PathConnectedSpace E ∧
        p e = x₀ ∧ (∀ h (Γ : Path e (h +ᵥ e)),
          freeClass (Additive.ofMul (Abelianization.of (loopOver hp Γ))) = h) ∧
        ∃ (m k : ℕ) (R : Matrix (Fin m) (Fin k) (AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))))
          (f : (Fin k → AddMonoidAlgebra ℤ (FreeFirstHomology M (p e)))
            →ₗ[AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))] FibreModule hp (p e)),
          Surjective f ∧ LinearMap.ker f =
            Submodule.span (AddMonoidAlgebra ℤ (FreeFirstHomology M (p e))) (range R) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  let ψ : FundamentalGroup M x₀ →* Multiplicative (FreeFirstHomology M x₀) :=
    (MulEquiv.inv _).toMonoidHom.comp (deckClass M x₀)
  have hψ : Surjective ψ := (MulEquiv.inv _).surjective.comp deckClass_surjective
  obtain ⟨E, _, _, p, hp, ⟨e, rfl⟩, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := Multiplicative (FreeFirstHomology M x₀))
      ((MulOpposite.opMulEquiv (M := Multiplicative (FreeFirstHomology M x₀))).toMonoidHom.comp ψ)
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)
  let act : AddAction (FreeFirstHomology M (p e)) E :=
    inferInstanceAs (AddAction (Additive (Multiplicative (FreeFirstHomology M (p e)))) E)
  have hpa : IsAddQuotientCoveringMap p (FreeFirstHomology M (p e)) := hp.toAdditive _
  have hE : PathConnectedSpace E := by
    refine hp.pathConnectedSpace_of_surjective ⟨e, rfl⟩ ?_
    rw [he]
    exact (MulOpposite.opMulEquiv (M := Multiplicative (FreeFirstHomology M (p e)))).surjective.comp
      hψ
  refine ⟨E, inferInstance, p, e, act, hpa, hE, rfl, fun h Γ => ?_, ?_⟩
  · have h1 : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ (loopOver hpa Γ) =
        MulOpposite.op (ψ (loopOver hpa Γ)) := by
      rw [he]
      rfl
    have h2 := hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩)
      (ey := ⟨h +ᵥ e, hpa.map_vadd h⟩) (γ := loopOver hpa Γ) (Γ := Path.Homotopic.Quotient.mk Γ) rfl
    have h3 : h +ᵥ e = (ψ (loopOver hpa Γ)).toAdd +ᵥ e := (congrArg Subtype.val h2).symm.trans
      (hp.fundamentalGroupToMulOpposite_apply_eq_Iff.1 h1).symm
    have := hpa.isCancelVAdd
    exact (neg_eq_iff_eq_neg.2 (deckClass_apply (loopOver hpa Γ))).symm.trans
      (IsCancelVAdd.right_cancel h _ e h3).symm
  · have := FurtherProofs.isFinitelyPresented_fundamentalGroup_of_chartedSpace (𝓡∂ 3) M (p e)
    obtain ⟨k, m, r, π, hπ, hker⟩ :=
      exists_presentation_of_isFinitelyPresented (FundamentalGroup M (p e))
    exact ⟨m, k, _, exists_presentation hpa hπ hker⟩

end Manifold3

end
