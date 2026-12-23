/-
Part (2) of Webster's theorem on canonical bases from evaluations in positive algebras.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Gamma
import Canon.Bridge.Proofs.KacMoody.Canonical.Independence
import Canon.Lemmas.KacMoody.Canonical.Form.OrientedPairing
import Canon.Lemmas.KacMoody.Canonical.Gamma.HalfBasis
import Canon.Lemmas.KacMoody.Canonical.Triangular.Assembly
import Canon.Lemmas.KacMoody.Canonical.Triangular.Monomials
import Canon.Lemmas.KLR.Positivity.OrientedParameters
import Canon.KacMoody.IdempotentCompletion
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The canonical basis of `U̇` and indecomposable 1-morphisms, from evaluations

For an orientation of a Dynkin graph over a field of characteristic zero, suppose that between
any two weights evaluations in positive algebras with the reflection as symmetry control the
2-morphisms. Then `γ̇` sends the canonical basis onto the classes of the indecomposable
1-morphisms up to shifts.

* `KacMoody.canonicalBasis_classes_indecomposable_of_evaluations`: the statement.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents CategoryTheory.Limits
open scoped DirectSum

namespace KacMoody

set_option maxHeartbeats 400000 in
open KLRAlgebra QuantumGroup in
/-- Part (2) of the theorem of Webster, from evaluations in positive algebras. -/
theorem canonicalBasis_classes_indecomposable_of_evaluations {I : Type u} [Fintype I]
    [DecidableEq I] (D : Digraph I) [Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType)
    (k : Type w) [Field k] [CharZero k] {X : Type v} [AddCommGroup X] (α : I → X)
    (h : I → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = (graphCartanDatum D.toSimpleGraphInclusive).cartan i j)
    (c : X → I → kˣ)
    (hc : ∀ lam i j, i ≠ j → D.Adj i j → c (lam + α j) i = -c lam i)
    (hc' : ∀ lam i j, ¬ (i ≠ j ∧ D.Adj i j) → c (lam + α j) i = c lam i)
    [hF : Fact (IsBubbleCompatible α h
      (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c)]
    {κ : X → X → Type*} {l : ∀ lam mu, Filter (κ lam mu)} [∀ lam mu, (l lam mu).NeBot]
    {A : ∀ lam mu, κ lam mu → Type*} [∀ lam mu m, Ring (A lam mu m)]
    [∀ lam mu m, Algebra k (A lam mu m)] {𝒜 : ∀ lam mu m, ℤ → Submodule k (A lam mu m)}
    (E : ∀ lam mu, GradedPieces.Evaluations k
      (C := U.obj k α h (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c lam ⟶
        U.obj k α h _ c mu)
      (fun f g => U.degreeSubmodule (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out
        Fact.out f g) (κ lam mu) (l lam mu) (A lam mu) (𝒜 lam mu))
    (hdual : ∀ (lam mu : X)
      {f g : U.obj k α h (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c lam ⟶
        U.obj k α h _ c mu} (x : f ⟶ g), (E lam mu).dual x = U.reflect x) :
    (haveI : Fact (IsBubbleCompatible α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c) :=
      ⟨fun mu i => hc' mu i i fun e => e.1 rfl, fun mu i j hij => by
        classical
        rw [hα, coeff_single_orientedDatum_oriented D Fact.out hij, card_plift_prop]
        split <;> simp_all⟩
    letI := U.grading k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
      (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out
    ∃ γ' : ∀ lam mu : X,
        AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c lam)) :
          SplitGrothendieck (Shifted (U k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c))) ⟶
            SplitGrothendieck.mk (Shifted.mk (U.obj k α h _ c mu))),
      (∀ lam : X, γ' lam lam (AUdot.one (graphCartanDatum D.toSimpleGraphInclusive) α h lam) =
        𝟙 _) ∧
      (∀ (lam mu nu : X) (x : AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h mu nu)
          (y : AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu),
        γ' lam nu (AUdot.comp (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu nu x y) =
          γ' lam mu y ≫ γ' mu nu x) ∧
      (∀ (ε : ℤˣ) (i : I) (a : ℕ) (lam mu : X) (hw : lam + Udot.wtDiv α [(ε, i, a)] = mu),
        γ' lam mu (AUdot.divWord (graphCartanDatum D.toSimpleGraphInclusive) α h [(ε, i, a)]
            lam mu hw) =
          U.divClass k α h _ c (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out
            [(ε, i, a)] lam mu hw) ∧
      (∀ lam mu : X, Function.Bijective (γ' lam mu)) ∧
      (∀ (lam mu : X) (P : U.completedHom k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
            (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out lam mu),
        Indecomposable P →
        ∃! s : ℤ, ∃ b ∈ AUdot.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive) α h
            lam mu,
          γ' lam mu ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • b) = KTheory.SplitK0.of P) ∧
      ∀ (lam mu : X),
        ∀ b ∈ AUdot.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu,
        ∃ P : U.completedHom k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
            (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out lam mu,
          Indecomposable P ∧ γ' lam mu b = KTheory.SplitK0.of P ∧
          ∀ P' : U.completedHom k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
            (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out lam mu,
              Indecomposable P' → γ' lam mu b = KTheory.SplitK0.of P' →
            Nonempty (P ≅ P')) := by
  obtain ⟨γ', h1, hcomp, hdiv, hbij⟩ :=
    exists_bijective_linearMap_AUdot_oriented D hfin k hα c
  obtain ⟨γ, g1, g2, g3, giff, gex⟩ := exists_gamma_canonicalBasis D hfin k
  have hmon := fun w => divMonomial_mem_positiveSpan D k γ g1 g2 g3 giff gex w
  have hhalf := fun lam mu w w' hw hw' n => U.finrank_hBar_negWord_eq_coeff_form (c := c) D hfin hα
    Fact.out Fact.out (orientedDatum_swap _) (fun i j hij => isUnit_coeff_oriented D k hij)
    (fun a b f g u v hf hg m t ht hdiv => U.eq_zero_of_downLift_mem_divisible hα Fact.out
      Fact.out (orientedDatum_swap _) hfin
      (isParameterPolynomials_orientedDatum D) f g hf hg ht hdiv) lam mu w w' hw hw' n
  have key := fun lam mu => U.canonicalBasis_eq_selfDual_classes
    (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out
    (fun i j => orientedDatum_swap _ j i) (fun i j hij => isUnit_coeff_oriented D k hij)
      hfin hmon γ' hcomp
    hdiv hhalf (E lam mu) (hbij lam mu) (hdual lam mu)
  exact ⟨γ', h1, hcomp, fun ε i a lam mu hw => hdiv _ lam mu hw, hbij,
    fun lam mu P hP => (key lam mu).1 P hP, fun lam mu b hb => (key lam mu).2 b hb⟩

end KacMoody
