/-
Skeins of the radical are null in the other part of the library.
-/
import Canon.Bridge.Proofs.QuantumRep.NullSkein
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Lemmas.QuantumRep.Radical

/-!
# The radical consists of null skeins

The radical of the skein algebra of a surface is made of the skeins that vanish in every embedding
of the thickened surface into `ℝ³`.  They act by zero on the state spaces of all the standard
handlebodies into whose boundary the surface embeds.

## Main results

* `QuantumRep.mem_nullSkeinIdeal_of_mem_radical`: the radical consists of null skeins.
-/

open Function Module Set
open scoped Manifold ContDiff
open Skein Skein.OtherBridge

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [hE : Fact (finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [BoundarylessManifold I F]
  (o : Manifold.Orientation I F) (A : ℂˣ)

/-- **The radical consists of null skeins**: they act by zero on the state spaces. -/
theorem mem_nullSkeinIdeal_of_mem_radical {x : Canon.SkeinAlgebra o.toOther ℂ A}
    (hx : skeinAlgebraEquiv ℂ A o hE.out x ∈ radical (thickenedOrientation o) A) :
    x ∈ Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A := by
  refine mem_nullSkeinIdeal_of_forall_unionMap_eq_zero o A
    fun j hj hji hjo K hK U hU hKU hjU => ?_
  let Ψ := skeinModuleEquiv (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin ℂ A
  have hΨ := skeinModuleEquiv_mk (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin ℂ A
  obtain ⟨W, hW, hWeq⟩ := exists_unionRight_eq_of_hom
    (skeinModuleEquiv (thickenedOrientation o) (finrank_thickening hE.out) ℂ A).toLinearMap
    (skeinModuleEquiv_mk _ _ ℂ A) Ψ.toLinearMap hΨ hj hji hjo K hK hU hKU hjU
  exact Ψ.injective ((hWeq _).trans ((mem_radical_iff.1 hx j W hj hji
    ((Manifold.Orientation.preserves_toOther_iff _ _ j).1 hjo) hW).trans Ψ.map_zero.symm))

end QuantumRep
