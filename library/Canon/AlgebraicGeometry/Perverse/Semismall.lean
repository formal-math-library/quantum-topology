import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.Rank
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.KrullDimension


universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def IsSemismall : Prop :=
  IsProper f ∧ Surjective f ∧
    topologicalKrullDim ↥(pullback f f : Scheme.{u}) ≤ topologicalKrullDim X

noncomputable def semismallDefect : ℕ∞ :=
  (topologicalKrullDim ↥(pullback f f : Scheme.{u})).unbotD 0 - (topologicalKrullDim X).unbotD 0

def IsRelevantStratum (S : Set Y) : Prop :=
  IsLocallyClosed S ∧ S.Nonempty ∧ ∃ d : ℕ, (∀ y ∈ S, topologicalKrullDim (f ⁻¹' {y}) = d) ∧
    topologicalKrullDim S + ((2 * d : ℕ) : WithBot ℕ∞) = topologicalKrullDim X

end AlgebraicGeometry.Scheme.Hom

structure TransversalSlice {Y : Type*} [TopologicalSpace Y] (S : Set Y) {y : Y} (hy : y ∈ S) where
  nbhd : Set Y
  isOpen_nbhd : IsOpen nbhd
  mem_nbhd : y ∈ nbhd
  slice : Set Y
  mem_slice : y ∈ slice
  slice_subset : slice ⊆ nbhd
  slice_inter : slice ∩ S = {y}
  contractible : ContractibleSpace slice
  chart : nbhd ≃ₜ (S ∩ nbhd : Set Y) × slice
  chart_symm_stratum : ∀ s : (S ∩ nbhd : Set Y), (chart.symm (s, ⟨y, mem_slice⟩) : Y) = s
  chart_symm_slice : ∀ z : slice, (chart.symm (⟨y, hy, mem_nbhd⟩, z) : Y) = z

namespace TopCat

variable (k : Type u) [Field k] {E X : TopCat.{u}}

noncomputable def relevantStratumLocalSystem (f : E ⟶ X) (S : Set X) (d : ℕ) :
    (TopCat.of S).Sheaf (ModuleCat.{u} k) :=
  (fiberCohomology k f (2 * d)).restrictSubset S

end TopCat

namespace LieAlgebra

variable (L : Type u) [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℚ L] [Module.Finite ℂ L]

def adjointGroup : Subgroup (L ≃ₗ[ℂ] L) :=
  Subgroup.closure {e | ∃ (x : L) (h : IsNilpotent (LieDerivation.ad ℂ L x).toLinearMap),
    e = (LieDerivation.exp (LieDerivation.ad ℂ L x) h).toLinearEquiv}

def regularSemisimpleLocus : Set L :=
  {x | IsRegular ℂ x ∧ (ad ℂ L x).IsSemisimple}

def AdjointQuotient : Type u :=
  Quot fun x y : regularSemisimpleLocus L => ∃ g ∈ adjointGroup L, g x.1 = y.1

variable [TopologicalSpace L]

instance : TopologicalSpace (AdjointQuotient L) :=
  inferInstanceAs (TopologicalSpace (Quot _))

def adjointQuotientMap :
    TopCat.of (regularSemisimpleLocus L) ⟶ TopCat.of (AdjointQuotient L) :=
  TopCat.ofHom ⟨Quot.mk _, continuous_quot_mk⟩

noncomputable def adjointQuotientMonodromy (k : Type u) [Field k] (j : ℕ)
    (T : (TopCat.fiberCohomology k (adjointQuotientMap L) j).Transport) (b : AdjointQuotient L) :
    Representation k (FundamentalGroup (AdjointQuotient L) b)
      ((TopCat.fiberCohomology k (adjointQuotientMap L) j).presheaf.stalk b) :=
  T.monodromy b

end LieAlgebra
