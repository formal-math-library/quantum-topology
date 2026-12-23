import Canon.FurtherTheorems.PerfectStacks.Kernels
import Canon.DerivedGeometry.FibreProductMap
import Canon.Lemmas.FurtherTheory.IntegralKernel.PointKernels
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.PathFibreProductComparison

/-!
# Tests of integral kernels

* `nonempty_iso_qc`: the kernels are the infinity-category of sheaves on the fibre product.
* `exists_isEmpty_iso`: where the two maps agree at a point there are inequivalent kernels over a
  nonzero ring, the structure sheaf and the zero sheaf.
* `nonempty_isTerminal_disjoint`: for two disjoint points of the base there is one kernel, so the
  product is taken over the base.
-/

namespace FurtherTheorems.PerfectStacks.KernelsSanity

universe u

open CategoryTheory Simplicial SSet Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.SimplicialModuleTuple FurtherTheory.IntegralKernel

variable {k : Type u} [CommRing k] {X X' Y : Prestack k}

/-- The integral kernels are the quasi-coherent sheaves on the fibre product. -/
theorem nonempty_iso_qc (f : X ⟶ Y) (g : X' ⟶ Y) :
    Nonempty (integralKernels f g ≅ (QC (fibreProduct f g) : SSet.{u + 1})) :=
  have := isIso_associativeUnderlying (qcProj (fibreProduct f g))
  ⟨asIso (associativeUnderlying (qcProj (fibreProduct f g)))⟩

/-- Where the two maps agree at a point, there are inequivalent kernels over a nonzero ring: the
structure sheaf of the fibre product and the zero sheaf. -/
theorem exists_isEmpty_iso [Nontrivial k] {f : X ⟶ Y} {g : X' ⟶ Y} {x : point k ⟶ X}
    {x' : point k ⟶ X'} (h : x ≫ f = x' ≫ g) :
    ∃ a b : (integralKernels f g) _⦋0⦌, IsEmpty (hoObj a ≅ hoObj b) := by
  obtain ⟨a, ha⟩ := exists_freeKernel PEmpty.{u + 1} (fibreProduct f g)
  obtain ⟨b, hb⟩ := exists_freeKernel PUnit.{u + 1} (fibreProduct f g)
  refine ⟨a, b, ⟨fun i => not_isUnitVertex_zero_point (k := k) ?_⟩⟩
  have hi := ha ▸ isUnitVertex_of_iso i (hb ▸ isUnitVertex_freeSheaves _)
  have := IsUnitVertex.map (isSymMonFunctor_qcPullback
    (isCoCartesianFamily_simplicialModuleFamilyProj k) (fibreProduct.lift x x' h)) hi
  rwa [qcPullback_freeSheaf] at this

/-- Edges between two discrete values are constant. -/
theorem bitOf_app (c : (Δ[1] : SSet.{u + 1}) ⟶ bits.{u}) (i : Fin 2) :
    bitOf (c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = bitOf (SSet.yonedaEquiv c) := by
  refine Eq.trans (congrArg bitOf ?_) (bitOf_map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op _)
  exact Eq.trans (congrArg (c.app (op ⦋0⦌)) (SSet.stdSimplex.ext _ _ fun _ => rfl))
    (NatTrans.naturality_apply c (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

/-- Two disjoint points have an empty fibre product. -/
theorem isEmpty_fibreProduct_atPoint :
    IsEmpty ((fibreProduct (atPoint k false) (atPoint k true)).points _⦋0⦌) := by
  refine ⟨fun z => Bool.false_ne_true ?_⟩
  let H := pathFibreProduct.homotopy (atPoint k false).hom (atPoint k true).hom
  let π : (twoPoints k).points ⟶ bits.{u} := CartesianMonoidalCategory.snd _ _
  have h₀ : ι₀ ≫ H ≫ π = SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up false))) := by
    rw [← Category.assoc, pathFibreProduct.ι₀_homotopy, Category.assoc]
    exact (congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans (SSet.comp_const _ _)
  have h₁ : ι₁ ≫ H ≫ π = SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up true))) := by
    rw [← Category.assoc, pathFibreProduct.ι₁_homotopy, Category.assoc]
    exact (congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans (SSet.comp_const _ _)
  let c : (Δ[1] : SSet.{u + 1}) ⟶ bits.{u} :=
    CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ H ≫ π
  have e₀ : bitOf (c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = false :=
    (congrArg (fun t => bitOf ((H ≫ π).app (op ⦋0⦌) (t, stdSimplex.obj₀Equiv.symm 0)))
      (SSet.const_app_vertex z (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).trans
        (congrArg (fun t => bitOf (t.app (op ⦋0⦌) z)) h₀)
  have e₁ : bitOf (c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = true :=
    (congrArg (fun t => bitOf ((H ≫ π).app (op ⦋0⦌) (t, stdSimplex.obj₀Equiv.symm 1)))
      (SSet.const_app_vertex z (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).trans
        (congrArg (fun t => bitOf (t.app (op ⦋0⦌) z)) h₁)
  exact (e₀.symm.trans ((bitOf_app c 0).trans (bitOf_app c 1).symm)).trans e₁

/-- For two disjoint points of the base there is one kernel, as their fibre product is empty. -/
theorem nonempty_isTerminal_disjoint (k : Type u) [CommRing k] :
    Nonempty (Limits.IsTerminal (integralKernels (atPoint k false) (atPoint k true))) :=
  ⟨isTerminalKernels fun n => ⟨fun z => isEmpty_fibreProduct_atPoint.false
    ((fibreProduct (atPoint k false) (atPoint k true)).points.map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z)⟩⟩

end FurtherTheorems.PerfectStacks.KernelsSanity
