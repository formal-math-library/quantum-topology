/-
Shortcuts to the normed spaces of products, functions and linear maps.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Shortcuts to normed spaces

Instance search finds the normed spaces of products, of functions and of linear maps over seminormed
groups.  Lemmas about normed spaces ask for them over normed groups.  The definitions of this file are
the same structures, stated over normed groups, so that both agree at sight.  Files that use many of
these spaces take them as local instances.
-/

noncomputable section

namespace NormedShortcuts

open scoped BoundedContinuousFunction

section Scalars

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Addition in a normed group is continuous. -/
theorem continuousAddNormed {E : Type*} [NormedAddCommGroup E] : ContinuousAdd E :=
  IsTopologicalAddGroup.toContinuousAdd

/-- The identity of a normed field keeps norms. -/
theorem isometric : RingHomIsometric (RingHom.id 𝕜) :=
  inferInstance

/-- The scalars of a normed space commute. -/
theorem smulComm : SMulCommClass 𝕜 𝕜 E :=
  inferInstance

end Scalars

section Products

variable {𝕜 E F : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The product of two normed spaces. -/
@[reducible] def prod :
    @NormedSpace 𝕜 (E × F) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  Prod.normedSpace

/-- The product of two normed spaces with the norm of a power. -/
@[reducible] def withLp (p : ENNReal) [Fact (1 ≤ p)] :
    @NormedSpace 𝕜 (WithLp p (E × F)) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace 𝕜 (G i)]

/-- The product of finitely many normed spaces. -/
@[reducible] def pi :
    @NormedSpace 𝕜 (∀ i, G i) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  Pi.normedSpace

/-- The product of finitely many normed spaces with the norm of a power. -/
@[reducible] def piLp (p : ENNReal) [Fact (1 ≤ p)] :
    @NormedSpace 𝕜 (PiLp p G) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  PiLp.normedSpace p 𝕜 G

end Products

section Subspaces

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The normed group of a subspace. -/
@[reducible] def submoduleGroup (S : Submodule 𝕜 E) : NormedAddCommGroup S :=
  inferInstance

/-- A subspace of a normed space. -/
@[reducible] def submodule (S : Submodule 𝕜 E) :
    @NormedSpace 𝕜 S _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The completion of a normed space. -/
@[reducible] def completion :
    @NormedSpace 𝕜 (UniformSpace.Completion E) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The bounded continuous functions with values in a normed space. -/
@[reducible] def bounded {X : Type*} [TopologicalSpace X] :
    @NormedSpace 𝕜 (X →ᵇ E) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The summable families in normed spaces. -/
@[reducible] def lp {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace 𝕜 (G i)] (p : ENNReal) [Fact (1 ≤ p)] :
    @NormedSpace 𝕜 (_root_.lp G p) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

end Subspaces

section Maps

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜 →+* 𝕜₂} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' F]

/-- The normed group of continuous linear maps. -/
@[reducible] def linearGroup [RingHomIsometric σ] : NormedAddCommGroup (E →SL[σ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Continuous linear maps between normed spaces. -/
@[reducible] def linear [RingHomIsometric σ]
    [SMulCommClass 𝕜₂ 𝕜' F] :
    @NormedSpace 𝕜' (E →SL[σ] F) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  ContinuousLinearMap.toNormedSpace

/-- Addition of continuous linear maps is continuous. -/
theorem continuousAdd : ContinuousAdd (E →SL[σ] F) :=
  IsTopologicalAddGroup.toContinuousAdd

end Maps

section Multilinear

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] {𝕜' : Type*} [NormedField 𝕜']
  [NormedSpace 𝕜' F] [SMulCommClass 𝕜 𝕜' F]

/-- The normed group of continuous alternating maps. -/
@[reducible] def alternatingGroup : NormedAddCommGroup (E [⋀^ι]→L[𝕜] F) :=
  ContinuousAlternatingMap.instNormedAddCommGroup

/-- Continuous alternating maps between normed spaces. -/
@[reducible] def alternating :
    @NormedSpace 𝕜' (E [⋀^ι]→L[𝕜] F) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  ContinuousAlternatingMap.instNormedSpace

variable {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]

/-- The normed group of continuous multilinear maps. -/
@[reducible] def multilinearGroup : NormedAddCommGroup (ContinuousMultilinearMap 𝕜 G F) :=
  ContinuousMultilinearMap.normedAddCommGroup

/-- Continuous multilinear maps between normed spaces. -/
@[reducible] def multilinear :
    @NormedSpace 𝕜' (ContinuousMultilinearMap 𝕜 G F) _
      NormedAddCommGroup.toSeminormedAddCommGroup :=
  ContinuousMultilinearMap.normedSpace

end Multilinear

/-- The real numbers. -/
@[reducible] def real :
    @NormedSpace ℝ ℝ _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The complex numbers over themselves. -/
@[reducible] def complex :
    @NormedSpace ℂ ℂ _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The complex numbers over the real ones. -/
@[reducible] def realComplex :
    @NormedSpace ℝ ℂ _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The quaternions over the real numbers. -/
@[reducible] def quaternion :
    @NormedSpace ℝ (Quaternion ℝ) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The inner product of the real numbers. -/
@[reducible] def innerReal :
    @InnerProductSpace ℝ ℝ _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The real inner product of the complex numbers. -/
@[reducible] def innerRealComplex :
    @InnerProductSpace ℝ ℂ _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The inner product of the quaternions. -/
@[reducible] def innerQuaternion :
    @InnerProductSpace ℝ (Quaternion ℝ) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The complex numbers have finite dimension over the real ones. -/
theorem finiteComplex : FiniteDimensional ℝ ℂ :=
  inferInstance

/-- The measure of the complex plane. -/
@[reducible] def measureComplex : MeasureTheory.MeasureSpace ℂ :=
  inferInstance

/-- The quaternions are a division ring. -/
@[reducible] def divisionQuaternion : DivisionRing (Quaternion ℝ) :=
  inferInstance

section Inner

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]

/-- The product of two inner product spaces. -/
@[reducible] def innerProd :
    @InnerProductSpace 𝕜 (WithLp 2 (E × F)) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-- The product of finitely many inner product spaces. -/
@[reducible] def innerPi :
    @InnerProductSpace 𝕜 (PiLp 2 G) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

end Inner

end NormedShortcuts
