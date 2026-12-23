import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.ContractibleKan

/-!
# Kan complexes over discrete simplicial sets

A map from a Kan complex to a discrete simplicial set is a trivial fibration, so a weak
equivalence, when in each fibre every map from a finite simplicial set is null homotopic: a sphere
in a fibre is homotopic to a constant one and so bounds.

## Main results

* `CobordismProgram.isWeakEquivalence_of_nullhomotopic_fibres`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra

namespace CobordismProgram

open SSet

/-- **A map from a Kan complex to a discrete set with null homotopic finite families in its fibres
is a weak equivalence.** -/
theorem isWeakEquivalence_of_nullhomotopic_fibres {I : Type u} {A : SSet.{u}} [KanComplex A]
    (f : A ⟶ HigherCat.discrete.obj I)
    (hA : ∀ (i : I) (S : SSet.{u}) [S.Finite] (s : S ⟶ A),
      (∀ z : S _⦋0⦌, f.app _ (s.app _ z) = i) → ∃ (v : A _⦋0⦌) (H : S ⊗ Δ[1] ⟶ A),
        f.app _ v = i ∧ ι₀ ≫ H = s ∧ ι₁ ≫ H = const v) :
    IsWeakEquivalence f := by
  refine isWeakEquivalence_of_trivialFibrations ?_
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {s g} sq ↦ ?_⟩
  have hconst : ∀ (g : (Δ[n] : SSet.{u}) ⟶ HigherCat.discrete.obj I) {L : SimplexCategoryᵒᵖ}
      (x : (Δ[n] : SSet.{u}).obj L), g.app L x = g.app _ (stdSimplex.const n 0 (op ⦋0⦌)) := by
    intro g L x
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    rw [← Category.comp_id φ, stdSimplex.objEquiv_symm_comp]
    exact (HigherCat.discrete_app_map g φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).trans
      (HigherCat.discrete_app_map g (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).symm
  obtain ⟨v, H, hv, h₀, h₁⟩ := hA (g.app _ (stdSimplex.const n 0 (op ⦋0⦌))) (∂Δ[n] : SSet.{u}) s
    fun z ↦ (congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⟶ _ ↦ φ.app _ z) sq.w).trans (hconst g z.1)
  cases n with
  | zero =>
    refine ⟨⟨{ l := const v, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext
    · ext L x
      exact ((HigherCat.discrete_app_map f (SimplexCategory.const L.unop ⦋0⦌ 0).op v).trans
        hv).trans (hconst g x).symm
  | succ n =>
    obtain ⟨τ, hτ⟩ := (exists_extension_iff_of_homotopy
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (RelativeMorphism.Homotopy.mk H h₀ h₁
        (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx))).2 ⟨const v, rfl⟩
    refine ⟨⟨{ l := τ, fac_left := hτ, fac_right := ?_ }⟩⟩
    ext L x
    refine (hconst (τ ≫ f) x).trans (Eq.trans ?_ (hconst g x).symm)
    have hmem : stdSimplex.const (n + 1) 0 (op ⦋0⦌) ∈
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := by
      rw [boundary_obj_eq_univ 0 (n + 1)]
      trivial
    exact (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ A ↦ f.app _ (φ.app _ ⟨_, hmem⟩)) hτ).trans
      (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ _ ↦ φ.app _ ⟨_, hmem⟩) sq.w)

end CobordismProgram
