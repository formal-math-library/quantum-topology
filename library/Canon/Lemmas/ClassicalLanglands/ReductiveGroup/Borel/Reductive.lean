/-
A root decomposition makes the group reductive and its torus maximal.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.RootDatum.HighestWeight.CompleteReducibility
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Reductivity from a root decomposition

A connected group with a triangular frame has completely reducible representations, hence is
reductive.  A torus with a root decomposition is its own centraliser on the Lie algebra, hence a
maximal torus.

## Main results

* `HopfAlgebra.TriangularFrame.isReductive`, `HopfAlgebra.RootDecomposition.isReductive`.
* `HopfAlgebra.RootDecomposition.minimal_isTorus_ker`: the torus is maximal.
-/

noncomputable section

open RootPairing Set

universe u v

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y}

/-- A connected group with a triangular frame is reductive. -/
theorem TriangularFrame.isReductive [ConnectedSpace (PrimeSpectrum H)] [R.IsReduced]
    {b : R.Base} (T : TriangularFrame φ b) : IsReductive k H :=
  SatakeCategory.isReductive_of_isActSemisimple fun M W hW => by
    have := Fintype.ofFinite ι
    obtain ⟨W', hW', hc⟩ := (T.weightRep M).exists_isCompl_isStable
      ((TriangularFrame.isStable_iff (F := T)).2 hW)
    exact ⟨W', hc, (TriangularFrame.isStable_iff (F := T)).1 hW'⟩

namespace RootDecomposition

variable (F : RootDecomposition φ R)

include F in
/-- A connected group with a root decomposition for a based root datum is reductive. -/
theorem isReductive [ConnectedSpace (PrimeSpectrum H)] [R.IsReduced] (b : R.Base) :
    IsReductive k H :=
  let ⟨T, _⟩ := F.exists_triangularFrame b (fun i => F.rootVec i) (fun i l => F.lie_torus l i)
    fun i => F.rootVec_ne_zero i
  T.isReductive

variable [Module.Finite ℤ X]

include F in
/-- The torus of a root decomposition is a maximal torus. -/
theorem minimal_isTorus_ker :
    Minimal (IsOppositeBorelPair.IsTorus k)
      (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)) := by
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
  refine ⟨SatakeCategory.isTorus_ker φ F.surjective, fun J hJ hle => ?_⟩
  have := hJ.1.1
  have := hJ.1.2.2
  have ht : ∀ l : X →+ k, torusLie φ l ∈ idealLie k J := fun l a ha => by
    rw [toForm_torusLie, show φ a = 0 from hle ha, map_zero]
  have hsub : (idealLie k J).toSubmodule ≤
      LinearMap.range (PointDerivation.map φ).toLinearMap := fun ξ hξ =>
    range_torusLieHom φ ▸ F.mem_range_of_forall_lie_eq_zero fun l =>
      (isToral_idealLie hJ).lie_eq_zero _ (ht l) _ hξ
  exact (ker_le_generatedIdeal φ hsub).trans (eq_generatedIdeal_idealLie (k := k) J).ge

end RootDecomposition

end HopfAlgebra
