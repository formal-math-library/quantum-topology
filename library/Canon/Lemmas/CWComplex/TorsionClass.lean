/-
The Reidemeister torsions of a finite CW complex form one class up to units of the covering group.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.TorsionChoices
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift

/-!
# The class of the Reidemeister torsion

The torsion of the twisted cellular chains depends on lifted cells with orientations and an order.
Every regular covering of a finite CW complex admits such a choice, and the values of all choices
are the multiples of one of them by the units `± φ(g)`.

* `Topology.CWComplex.exists_isReidemeisterTorsion_iff`
-/

open Set Filter

universe u v w

namespace Topology.CWComplex

/-- `Topology.CWComplex.IsReidemeisterTorsion` holds for the elements of one class modulo the units
`± φ(g)`, `g ∈ G`: for every regular covering of a finite CW complex with a vertex and every `φ` the
torsions exist and are the multiples of one element by these units. -/
theorem exists_isReidemeisterTorsion_iff {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
    {F : Type v} [Field F] [Finite (univ : Set X)] (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (i₀ : cell (univ : Set X) 0) :
    ∃ τ₀ : F, ∀ τ, IsReidemeisterTorsion hp φ τ ↔
      ∃ (ε : ℤˣ) (g : G), τ = ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) * τ₀ := by
  have := hp.toContinuousConstSMul
  have hfin : ∀ n, _root_.Finite (cell (univ : Set X) n) := fun n => FiniteType.finite_cell n
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  choose k hk using fun n => Finite.exists_equiv_fin (cell (univ : Set X) n)
  have ord n := (hk n).some.symm
  let o : ∀ n, cell (univ : Set X) n → ℤˣ := fun _ _ => 1
  obtain ⟨c, hc⟩ := RelCWComplex.exists_basis_extendScalars hp φ f o ord
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅))
  have hk0 : ∀ i, m < i → k i = 0 := fun i hi => by
    have := hm i hi.le
    have := (ord i).isEmpty
    exact Nat.eq_zero_of_not_pos fun h => isEmptyElim (⟨0, h⟩ : Fin (k i))
  refine ⟨Torsion.acyclicTorsion _ c, fun τ => ⟨?_, ?_⟩⟩
  · rintro ⟨f', o', k', ord', c', hc', h⟩
    obtain rfl : k' = k := funext fun n => Fin.equiv_iff_eq.1 ⟨(ord' n).trans (ord n).symm⟩
    obtain ⟨ε, g, e⟩ := RelCWComplex.exists_acyclicTorsion_extendScalars_eq_mul hp φ f f' o o' ord
      ord' c c' hc hc' m hk0
    exact ⟨ε, g, h.trans e⟩
  · rintro ⟨ε, g, rfl⟩
    obtain ⟨f', o', c', hc', h⟩ := RelCWComplex.exists_basis_acyclicTorsion_extendScalars_eq_mul
      hp φ f o ord c hc m hk0 i₀ ε g
    exact ⟨f', o', k, ord, c', hc', h.symm⟩

end Topology.CWComplex
