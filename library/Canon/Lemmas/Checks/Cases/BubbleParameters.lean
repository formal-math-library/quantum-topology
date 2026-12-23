/-
Bubble parameters exist for every oriented Dynkin graph and all weights.
-/
import Canon.KLR.GraphCartanDatum
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.RootSystem.SimplyLaced
import Mathlib.Combinatorics.Digraph.Orientation

/-!
# Bubble parameters of an oriented Dynkin graph

Webster's theorem on canonical bases (`KacMoody.canonicalBasis_classes_indecomposable`) takes an
orientation of a Dynkin graph, weights with simple roots and coroots, and units `c λ i` which
change sign with `λ ↦ λ + α_j` exactly when there is an arrow from `i` to `j`.  Such units exist for
all weights, since the simple roots are independent, and all its hypotheses hold at once for the
linear quivers.

## Main statements

* `Checks.BubbleParameters.exists_units`: the units, for every orientation and all weights;
* `Checks.BubbleParameters.exists_case`: the linear quiver with `n` vertices and its weight lattice.
-/

open KLRAlgebra QuantumGroup

namespace Checks.BubbleParameters

/-- A function on an abelian group can be multiplied by prescribed factors when independent elements
are added. -/
theorem exists_forall_add_eq_mul {I X G : Type*} [AddCommGroup X] [CommGroup G] {α : I → X}
    (hα : LinearIndependent ℤ α) (g : I → G) :
    ∃ c : X → G, ∀ lam j, c (lam + α j) = g j * c lam := by
  set N := Submodule.span ℤ (Set.range α)
  have hN (j : I) : α j ∈ N := Submodule.subset_span ⟨j, rfl⟩
  -- one element of every class modulo the span
  obtain ⟨r, hr, hr'⟩ : ∃ r : X → X, (∀ lam, lam - r lam ∈ N) ∧
      ∀ lam j, r (lam + α j) = r lam :=
    ⟨fun lam => (N.mkQ lam).out, fun lam => (Submodule.Quotient.eq N).1 (Quotient.out_eq' _).symm,
      fun lam j => congrArg Quotient.out
        ((Submodule.Quotient.eq N).2 (by rw [add_sub_cancel_left]; exact hN j))⟩
  let φ : (I →₀ ℤ) →+ Additive G :=
    Finsupp.liftAddHom fun j => zmultiplesHom (Additive G) (Additive.ofMul (g j))
  refine ⟨fun lam => (φ (hα.repr ⟨_, hr lam⟩)).toMul, fun lam j => ?_⟩
  have h : (⟨_, hr (lam + α j)⟩ : N) = ⟨α j, hN j⟩ + ⟨_, hr lam⟩ := Subtype.ext (by
    change lam + α j - r (lam + α j) = α j + (lam - r lam)
    rw [hr']
    abel)
  dsimp only
  rw [h, map_add, map_add, toMul_add, hα.repr_eq_single j _ rfl, Finsupp.liftAddHom_apply_single]
  simp

/-- **Bubble parameters for all weights.**  For an orientation `D` of a graph of finite type and any
weights, simple roots and coroots there are units `c λ i` that change sign with `λ ↦ λ + α_j`
exactly when there is an arrow from `i` to `j`. -/
theorem exists_units {I : Type*} [Fintype I] {D : Digraph I}
    (hD : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type*) [Field k]
    {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
    (hα : ∀ i j, h i (α j) = (graphCartanDatum D.toSimpleGraphInclusive).cartan i j) :
    ∃ c : X → I → kˣ, (∀ lam i j, i ≠ j → D.Adj i j → c (lam + α j) i = -c lam i) ∧
      ∀ lam i j, ¬ (i ≠ j ∧ D.Adj i j) → c (lam + α j) i = c lam i := by
  classical
  have hα' : LinearIndependent ℤ α := by
    refine Fintype.linearIndependent_iff.2 fun g hg => congrFun (hD.toWeight_injective ?_)
    funext i
    have h0 := congrArg (h i) hg
    simp only [map_sum, map_zsmul, hα, smul_eq_mul, map_zero] at h0
    rw [show (fun _ : I => (0 : ℤ)) = 0 from rfl, CartanDatum.toWeight_zero, Pi.zero_apply,
      CartanDatum.toWeight_apply, ← h0]
  choose c hc using fun i =>
    exists_forall_add_eq_mul hα' fun j => if i ≠ j ∧ D.Adj i j then (-1 : kˣ) else 1
  refine ⟨fun lam i => c i lam, fun lam i j hij ha => ?_, fun lam i j hij => ?_⟩
  · exact (hc i lam j).trans (by rw [if_pos ⟨hij, ha⟩, neg_one_mul])
  · exact (hc i lam j).trans (by rw [if_neg hij, one_mul])

/-- **All hypotheses at once**, for the linear quiver `0 → 1 → ⋯ → n - 1` of type `A_n` and its
weight lattice. -/
theorem exists_case (n : ℕ) (k : Type*) [Field k] :
    ∃ D : Digraph (Fin n), (∀ i j, D.Adj i j ↔ (i : ℕ) + 1 = j) ∧ D.toSimpleGraphStrict = ⊥ ∧
      (graphCartanDatum D.toSimpleGraphInclusive).IsADE ∧
      ∃ (α : Fin n → Fin n → ℤ) (h : Fin n → (Fin n → ℤ) →+ ℤ) (c : (Fin n → ℤ) → Fin n → kˣ),
        (∀ i j, h i (α j) = (graphCartanDatum D.toSimpleGraphInclusive).cartan i j) ∧
        (∀ lam i j, i ≠ j → D.Adj i j → c (lam + α j) i = -c lam i) ∧
          ∀ lam i j, ¬ (i ≠ j ∧ D.Adj i j) → c (lam + α j) i = c lam i := by
  set D : Digraph (Fin n) := ⟨fun i j => (i : ℕ) + 1 = j⟩ with hDdef
  have hG : Matrix.of (graphForm D.toSimpleGraphInclusive) = CartanMatrix.A n := by
    ext i j
    have h : D.toSimpleGraphInclusive.Adj i j ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hDdef]
      exact and_iff_right_of_imp fun h e => by omega
    simp only [Matrix.of_apply, graphForm, CartanMatrix.A, h]
  have hC : graphCartanDatum D.toSimpleGraphInclusive = CartanDatum.typeA n := by
    unfold graphCartanDatum CartanDatum.typeA CartanDatum.ofSymm
    congr 1
  have hA : (graphCartanDatum D.toSimpleGraphInclusive).IsADE := by
    rw [hC]
    exact ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_A n⟩, CartanDatum.isFiniteType_typeA n⟩
  obtain ⟨c, hc⟩ := exists_units hA.2 k (X := Fin n → ℤ)
    (α := fun j i => (graphCartanDatum D.toSimpleGraphInclusive).cartan i j)
    (h := fun i => Pi.evalAddMonoidHom (fun _ => ℤ) i) fun _ _ => rfl
  refine ⟨D, fun _ _ => Iff.rfl, ?_, hA, _, fun i => Pi.evalAddMonoidHom (fun _ => ℤ) i, c,
    fun _ _ => rfl, hc⟩
  ext i j
  simp only [Digraph.toSimpleGraphStrict, SimpleGraph.bot_adj, iff_false]
  rintro ⟨-, h1, h2⟩
  omega

end Checks.BubbleParameters
