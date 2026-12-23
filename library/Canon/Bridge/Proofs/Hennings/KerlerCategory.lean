/-
The modular category of a semisimple factorizable ribbon Hopf algebra: the two parts of the library.
-/
import Canon.Bridge.Proofs.Hopf.FDRepRibbon
import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Bridge.Proofs.ReshetikhinTuraev.Transfer
import Canon.Other.Proofs.Lemmas.HopfAlgebra.KirbyColour

/-!
# The modular category of a semisimple factorizable ribbon Hopf algebra

For such an algebra over an algebraically closed field the ribbon category
`Hopf.FDRep.ribbonCategory` is modular, its simple objects have only scalar endomorphisms, and
its dimension and its Reshetikhin–Turaev values of closed braids are those of the category of
modules of the other part of the library.

## Main results

* `Hopf.FDRep.isModular_ribbonCategory`, `Hopf.FDRep.isSimpleObject_of_simple_of_quasitriangular`.
* `Hopf.FDRep.premodularDim_ribbonCategory`.
* `Hopf.FDRep.braidClosureValue_eq_otherValue`.
-/

universe u v

noncomputable section

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct Manifold ContDiff

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement k R v) (hR : Canon.IsFactorizable R)

include hR in
/-- The modules of a semisimple factorizable ribbon Hopf algebra, with the twist of the ribbon
element, form a modular category. -/
theorem isModular_moduleTwist :
    letI := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    TensorCat.IsModular k (moduleTwist hv) := by
  let _ := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  let _ := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
  let _ := Canon.FinDimModule.ribbonCategory hv.toOther
  have := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
  have : Finite (Canon.SimpleClass (Canon.FinDimModule k H)) :=
    Canon.FinDimModule.finite_simpleClass
  have hmod : Canon.IsModularCategory k (Canon.FinDimModule k H) :=
    hR.isModularCategory hv.toOther
  have : Finite (TensorCat.SimpleClass (Canon.FinDimModule k H)) :=
    Finite.of_equiv _ TensorCat.otherSimpleClassEquiv
  refine ⟨⟨TensorCat.IsFusion.of_otherFusionCategory k _, isRibbon_moduleTwist hv⟩, this, ?_⟩
  classical
  have := Fintype.ofFinite (TensorCat.SimpleClass (Canon.FinDimModule k H))
  have hS : TensorCat.sMatrix k (moduleTwist hv) =
      (Canon.sMatrix k (Canon.FinDimModule k H)).submatrix
        TensorCat.otherSimpleClassEquiv.symm TensorCat.otherSimpleClassEquiv.symm := by
    ext a b
    exact (TensorCat.otherHopfLinkScalar_eq k (isRibbon_moduleTwist hv) a.out b.out).symm
  rw [Matrix.nondegenerate_iff_det_ne_zero, hS, Matrix.det_submatrix_equiv_self]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hmod.isUnit_sMatrix).ne_zero

include hR in
/-- The representations of a semisimple factorizable ribbon Hopf algebra form a modular
category. -/
theorem isModular_ribbonCategory :
    letI : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
    TensorCat.IsModular k (ribbonCategory hv).1.2 := by
  let _ : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
  let _ := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  let _ := toModuleBraided hv
  exact (TensorCat.isModular_iff_of_preservesTwist k (toModule k H)
    (preservesTwist_toModule hv)).2 (isModular_moduleTwist hv hR)

include hv in
/-- A simple representation of a semisimple ribbon Hopf algebra has only scalar endomorphisms. -/
theorem isSimpleObject_of_simple_of_quasitriangular (X : FDRep k H) (hX : Simple X) :
    IsSimpleObject k X := by
  let _ := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
  have := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
  have := simple_obj (toModule k H) X
  obtain ⟨hb⟩ : Canon.HasScalarEnd_o k ((toModule k H).obj X) := inferInstance
  refine ⟨fun a b hab => hb.1 ?_, fun f => ?_⟩
  · simpa [TensorCat.algebraMap_end_apply] using
      congrArg ((toModule k H).map : (X ⟶ X) → _) hab
  · obtain ⟨c, hc⟩ := hb.2 ((toModule k H).map f)
    exact ⟨c, (toModule k H).map_injective
      (by simpa [TensorCat.algebraMap_end_apply] using hc)⟩

include hR in
/-- The dimension of the category of representations is that of the category of modules. -/
theorem premodularDim_ribbonCategory :
    letI := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    letI := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
    letI := Canon.FinDimModule.ribbonCategory hv.toOther
    haveI := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
    haveI : Finite (Canon.SimpleClass (Canon.FinDimModule k H)) :=
      Canon.FinDimModule.finite_simpleClass
    letI : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
    Canon.sphericalDim k (Canon.FinDimModule k H) =
      TensorCat.premodularDim k (ribbonCategory hv).1.2 := by
  let _ := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  let _ := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
  let _ := Canon.FinDimModule.ribbonCategory hv.toOther
  have := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
  have : Finite (Canon.SimpleClass (Canon.FinDimModule k H)) :=
    Canon.FinDimModule.finite_simpleClass
  let _ : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
  let _ := toModuleBraided hv
  rw [← TensorCat.premodularDim_map k (toModule k H) (preservesTwist_toModule hv)]
  exact TensorCat.otherSphericalDim_eq k (isRibbon_moduleTwist hv)
    (isModular_moduleTwist hv hR).1

include hR in
/-- The value of a closed braid for the category of representations is the Reshetikhin–Turaev
value, in the other part of the library, of every manifold obtained by surgery along it. -/
theorem braidClosureValue_eq_otherValue {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (h : Braid.IsClosureSurgery w M o) {D x : k} [Fintype (TensorCat.SimpleClass (FDRep k H))]
    [HasBiproduct fun a : TensorCat.SimpleClass (FDRep k H) => a.out] :
    letI := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    letI := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
    letI := Canon.FinDimModule.ribbonCategory hv.toOther
    haveI := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
    haveI : Finite (Canon.SimpleClass (Canon.FinDimModule k H)) :=
      Canon.FinDimModule.finite_simpleClass
    haveI : Canon.IsModularCategory k (Canon.FinDimModule k H) :=
      hR.isModularCategory hv.toOther
    letI : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
    Canon.IsReshetikhinTuraevValue k (Canon.FinDimModule k H) D o.toOther x →
      ReshetikhinTuraev.braidClosureValue k (ribbonCategory hv).1.2 D w = x := by
  let _ := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  let _ := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
  let _ := Canon.FinDimModule.ribbonCategory hv.toOther
  have := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
  have : Finite (Canon.SimpleClass (Canon.FinDimModule k H)) :=
    Canon.FinDimModule.finite_simpleClass
  have : Canon.IsModularCategory k (Canon.FinDimModule k H) := hR.isModularCategory hv.toOther
  let _ : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
  let _ := toModuleBraided hv
  intro hx
  let _ := Fintype.ofFinite (Canon.SimpleClass (Canon.FinDimModule k H))
  have hpres := preservesTwist_toModule hv
  let V : TensorCat.SimpleClass (FDRep k H) → FDRep k H := fun a => a.out
  have := ReshetikhinTuraev.preservesBiproduct_of_additive (toModule k H) V
  have : HasFiniteBiproducts (Canon.FinDimModule k H) := Abelian.hasFiniteBiproducts
  have htr : ∀ {X : Canon.FinDimModule k H} (f : X ⟶ X),
      Canon.catTrace f = TensorCat.ribbonTrace (moduleTwist hv) f := fun f =>
    TensorCat.catTrace_toOtherRibbonCategory (isRibbon_moduleTwist hv) f
  refine Eq.trans ?_ (ReshetikhinTuraev.ofFamily_eq_of_isClosureSurgery (θ := moduleTwist hv)
    (V := fun a => (toModule k H).obj (V a))
    htr (fun _ => rfl)
    ((TensorCat.SimpleClass.equivOfEquivalence (toModule k H).asEquivalence).trans
      TensorCat.otherSimpleClassEquiv.symm)
    (fun a => (TensorCat.SimpleClass.nonempty_out_map_iso (toModule k H) a).map Iso.symm)
    hx.1 h hx)
  rw [ReshetikhinTuraev.braidClosureValue, ReshetikhinTuraev.braidClosureValue.ofFamily,
    ReshetikhinTuraev.braidClosureValue.ofFamily,
    ReshetikhinTuraev.gaussSumInv_map k (toModule k H) hpres,
    ReshetikhinTuraev.kirbySum_map k (toModule k H) hpres]

end Hopf.FDRep

end
