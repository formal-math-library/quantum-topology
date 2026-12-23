/-
A group with a root decomposition is split reductive.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.BigCellOpen

/-!
# Split structures from root decompositions

Over an algebraically closed field of characteristic zero a connected group of finite type with a
root decomposition for a closed torus is split reductive with that torus and root datum.

## Main results

* `HopfAlgebra.RootDecomposition.exists_splitReductiveGroup`: the statement.
-/

noncomputable section

universe u

namespace HopfAlgebra.RootDecomposition

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [Finite ι] [AddCommGroup Y]
  [Module.Finite ℤ Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F in
/-- **A root decomposition gives a split reductive group.** -/
theorem exists_splitReductiveGroup (b : R.Base) :
    ∃ G : SplitReductiveGroup k H ι X Y, G.rootDatum = R ∧ G.torus = φ := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨⟨R, φ, F.surjective, F.rootCurve, F.isRootHom_rootCurve, F.rootCurve_relation, b,
    (Finset.univ.filter fun i ↦ ¬ b.IsPos i).toList, (Finset.univ.filter b.IsPos).toList,
    Finset.nodup_toList _, Finset.nodup_toList _, fun i ↦ by simp, fun i ↦ by simp,
    F.isDenseBasicOpenImmersion_bigCellMap b _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
      (fun i ↦ by simp) fun i ↦ by simp⟩, rfl, rfl⟩

end HopfAlgebra.RootDecomposition
