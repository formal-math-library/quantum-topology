import Canon.Bridge.Proofs.IntegralTransform.Surface.ChainDiagrams
import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainIterated
import Canon.Lemmas.IntegralTransform.Surface.TupleAdmissible

/-!
# The diagrams of mapping stacks of chains of bordisms are admissible

Let `F` be entrywise on tuples of perfect stacks over `S`, with right adjoints at all maps, and
suppose that families of maps which are iterated fibre products keep universal arrows.  Then the
diagrams of mapping stacks of all chains of simplices of the diagonal bordisms are admissible.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `DerivedGeometry.SurfaceTFT.isAdmissible_perfectStacks`
* `DerivedGeometry.SurfaceTFT.isAdmissible_elementsDiagram`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.PointedTuple Bundle HigherBord
open IntegralTransform.Surface CobordismGeneral.FirstVertex DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.SurfaceTFT

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)
  (hX : IsPerfectQC X) (hS : IsPerfectQC S)
  {F : PointedTuple (PerfectOver S) ⥤ SSet.{u + 1}} (hF : IsEntrywise F)
  (hadj : ∀ {A' A : PerfectOver S} (g : A' ⟶ A), hF.EntryHasRightAdjoint g)
  (hiter : ∀ {m : ℕ} {A A' : Fin m → PerfectOver S} (b : ∀ a, A' a ⟶ A a) {W W' : PerfectOver S}
    (q : W' ⟶ W) (g : ∀ a, W ⟶ A a) (g' : ∀ a, W' ⟶ A' a),
    (∀ a, g' a ≫ b a = q ≫ g a) →
    IsIteratedFibreProduct (fun a => (PerfectOver.forget S).map (b a))
      ((PerfectOver.forget S).map q) (fun a => (PerfectOver.forget S).map (g a))
      (fun a => (PerfectOver.forget S).map (g' a)) →
    KeepsHomUniversal (F.map (entries b)) (entryMap F q) (F.map (collapse g))
      (F.map (collapse g')))

include hadj hiter

/-- **The diagram of perfect stacks of a chain is admissible.** -/
theorem isAdmissible_perfectStacks {n N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{u + 2}}
    (C : BordChain n V) :
    SpanShape.IsAdmissible F (tupleDiagram (perfectStacks f hX hS C)) := by
  refine isAdmissible_tupleDiagram _ hF hadj
    fun {l' l b b'} h h₁ h₂ j {m} σ hσ hσj hall hl hq hf hf' =>
      hiter _ _ _ _ (fun a => ?_) (C.isIteratedFibreProduct_chainStacks f h h₁ h₂ j σ hσ hσj hall)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (perfectStacks f hX hS C).map (Subsingleton.elim _ _)

variable {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- **The diagrams of the chains of the diagonal bordisms are admissible.** -/
theorem isAdmissible_elementsDiagram (n : SimplexCategoryᵒᵖ)
    (c : (nerve (diagonalBordisms.{u} E).Elements).obj n) :
    SpanShape.IsAdmissible F (elementsDiagram f hX hS E c) :=
  isAdmissible_perfectStacks f hX hS hF hadj hiter _

end DerivedGeometry.SurfaceTFT
