import Canon.DerivedGeometry.DG.SingularityLocus
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting

/-!
# Hochschild cohomology of an affine dg scheme

Let `Z` be the affine dg scheme of a commutative dg algebra `R` over `k`.  Its Hochschild cochains
are the derived endomorphisms of the structure sheaf of the diagonal, that is of `R` as a dg module
over `R ⊗ R`, and are computed with a semifree resolution.  A dg module over `R ⊗ R` is the kernel
of a functor on `R`-modules, and the structure sheaf of the diagonal is the kernel of the identity.
So a class of Hochschild cohomology acts on every `R`-module.  The first neighbourhood of the
diagonal is an extension of its structure sheaf by the conormal sheaf, the differentials of `R`, and
so every class of maps from the differentials to `R` gives a class of Hochschild cohomology.

## Main definitions

* `DerivedGeometry.DG.diagonalModule R`: the structure sheaf of the diagonal.
* `DerivedGeometry.DG.kernelTransform F N`: the value on `F` of the functor with kernel `N`, with
  `DerivedGeometry.DG.kernelClass F`, the functor on maps of kernels.
* `DerivedGeometry.DG.DiagonalResolution R`: the semifree resolutions of the diagonal.
* `DerivedGeometry.DG.DiagonalResolution.Hochschild P n`: Hochschild cohomology.
* `DerivedGeometry.DG.DiagonalResolution.tangentClass P`: the map from the cohomology of the tangent
  complex to Hochschild cohomology.
-/

universe u

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k]

section Kernels

variable (R : CommDGAlgCat.{u} k)

/-- The *structure sheaf of the diagonal* of `Z × Z`, for the affine dg scheme `Z` of `R`: the
algebra `R` as a dg module over `R ⊗ R`, through the multiplication.

See more: arinkin-gaitsgory-singular-support p.143 -/
noncomputable def diagonalModule : DGModule (CommDGAlgCat.tensor R R).obj :=
  (DGModule.self R.obj).restrictScalars (multiplication R).hom

variable {R} (F : SemifreeModule R.obj)

/-- The value `N ⊗_R F` on a semifree module `F` of the functor whose kernel is a dg module `N`
over `R ⊗ R`, a quasi-coherent sheaf on `Z × Z` that acts on those on `Z` by convolution: the right
factor is contracted with `F`, and the left one acts on the result.

See more: arinkin-gaitsgory-singular-support p.144 -/
noncomputable def kernelTransform (N : DGModule (CommDGAlgCat.tensor R R).obj) : DGModule R.obj :=
  (N.tensorSemifree (F.baseChange (CommDGAlgCat.tensorRight R R).hom)).restrictScalars
    (CommDGAlgCat.tensorLeft R R).hom

/-- A class of maps of kernels gives one of maps of the values on `F`, `b ↦ b ⊗ F`. -/
noncomputable def kernelClass {N N' : DGModule (CommDGAlgCat.tensor R R).obj} {n : ℤ} :
    homHomology N N' n →+ homHomology (kernelTransform F N) (kernelTransform F N') n :=
  (restrictClass (CommDGAlgCat.tensorLeft R R)).comp
    (tensorHom (F.baseChange (CommDGAlgCat.tensorRight R R).hom) n)

/-- The functor with the structure sheaf of the diagonal as kernel is the identity: the map
`R ⊗_R F → F`, the identity on each generator. -/
noncomputable def diagonalTransform :
    homCycles (kernelTransform F (diagonalModule R)) F.toDGModule 0 :=
  ⟨AddMonoidHom.id (F.basis →₀ R.obj.carrier),
    ⟨fun hx => by rw [add_zero]; exact hx, fun {e a} _ (x : F.basis →₀ R.obj.carrier) => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact Finsupp.ext fun i => congrArg (· * x i) (mul_one a)⟩, by
    let L : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
      homD (kernelTransform F (diagonalModule R)) F.toDGModule 0
        (AddMonoidHom.id (F.basis →₀ R.obj.carrier))
    suffices H : ∀ x, L x = 0 from AddMonoidHom.ext H
    intro x
    induction x using tensor_induction_on (N := DGModule.self R.obj) with
    | zero => exact map_zero L
    | add x y hx hy => exact (map_add L x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
    | single i m c hc =>
      let r : R.obj.carrier := c
      have hr : r ∈ R.obj.deg m := hc
      let D : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
        (diagonalModule R).tensorDiff (F.baseChange (CommDGAlgCat.tensorRight R R).hom)
      change SemifreeModule.extendD R.obj F.differential (Finsupp.single i r) -
        ((0 : ℤ).negOnePow : ℤ) • D (Finsupp.single i r) = 0
      have hD : D (Finsupp.single i r) = _ := tensorDiff_single (N := diagonalModule R)
        (F := F.baseChange (CommDGAlgCat.tensorRight R R).hom) i hc
      rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero, SemifreeModule.extendD_single,
        hD]
      refine congrArg (Finsupp.single i (R.obj.d r) + ·) (Finsupp.ext fun j => ?_)
      change Twist.twist R.obj r * F.differential i j =
        (m.negOnePow : ℤ) • ((multiplication R).hom.toAlgHom
          (Twist.twistPow (CommDGAlgCat.tensor R R).obj m
            ((CommDGAlgCat.tensorRight R R).hom.toAlgHom (F.differential i j))) * r)
      rw [SemifreeModule.twistPow_map, show (multiplication R).hom.toAlgHom
          ((CommDGAlgCat.tensorRight R R).hom.toAlgHom (F.differential i j)) = F.differential i j
        from one_mul _, Twist.twist_apply hr, smul_mul_assoc, Twist.mul_eq_twistPow_mul hr]⟩

end Kernels

section Extension

variable (R : CommDGAlgCat.{u} k)

/-- The structure sheaf of the first neighbourhood of the diagonal, over `R ⊗ R`. -/
noncomputable def neighbourhoodSheaf : DGModule (CommDGAlgCat.tensor R R).obj :=
  (DGModule.self (firstNeighbourhood R).obj).restrictScalars (toNeighbourhood R).hom

/-- The *conormal sheaf* of the diagonal: the differentials of `R`, over `R ⊗ R`. -/
noncomputable def conormalSheaf : DGModule (CommDGAlgCat.tensor R R).obj :=
  (differentials R).restrictScalars (multiplication R).hom

variable {R}

/-- On the conormal sheaf `R ⊗ R` acts through the multiplication. -/
theorem toNeighbourhood_mul (a : (CommDGAlgCat.tensor R R).obj.carrier)
    {w : (firstNeighbourhood R).obj.carrier} (hw : (augmentation R).hom.toAlgHom w = 0) :
    (toNeighbourhood R).hom.toAlgHom a * w =
      (zeroSection R).hom.toAlgHom ((multiplication R).hom.toAlgHom a) * w := by
  rw [← sub_eq_zero, ← sub_mul]
  obtain ⟨t, rfl⟩ := DGQuotient.mk_surjective (I := diagonalSquare R) w
  refine (map_mul (DGQuotient.mk (CommDGAlgCat.tensor R R).obj (diagonalSquare R))
    (a - (CommDGAlgCat.tensorLeft R R).hom.toAlgHom ((multiplication R).hom.toAlgHom a))
      t).symm.trans (DGQuotient.mk_eq_zero.2 (mul_mem_diagonalSquare R ?_ hw))
  rw [map_sub, sub_eq_zero]
  exact (mul_one _).symm

/-- The inclusion of the conormal sheaf in the structure sheaf of the first neighbourhood. -/
noncomputable def conormalInclusion : homCycles (conormalSheaf R) (neighbourhoodSheaf R) 0 :=
  ⟨(DGModule.kernelSubmodule (augmentationCycle R)).subtype.toAddMonoidHom,
    ⟨fun {m x} hx => by rw [add_zero]; exact hx, fun {e a} _ (w : (differentials R).carrier) => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact (toNeighbourhood_mul a w.2).symm⟩, AddMonoidHom.ext fun w => by
      refine (homD_apply (conormalSheaf R) (neighbourhoodSheaf R) 0 _ w).trans ?_
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
      exact sub_self _⟩

/-- The projection of the structure sheaf of the first neighbourhood to that of the diagonal. -/
noncomputable def neighbourhoodProjection :
    homCycles (neighbourhoodSheaf R) (diagonalModule R) 0 :=
  ⟨(augmentation R).hom.toAlgHom.toLinearMap.toAddMonoidHom,
    ⟨fun {m x} hx => by rw [add_zero]; exact (augmentation R).hom.map_mem hx,
      fun {e a} _ (x : (firstNeighbourhood R).obj.carrier) => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact map_mul (augmentation R).hom.toAlgHom ((toNeighbourhood R).hom.toAlgHom a) x⟩,
    AddMonoidHom.ext fun (x : (firstNeighbourhood R).obj.carrier) => by
      refine (homD_apply (neighbourhoodSheaf R) (diagonalModule R) 0 _ x).trans ?_
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
      exact sub_eq_zero.2 ((augmentation R).hom.map_d x).symm⟩

end Extension

/-- A *resolution of the diagonal*: a semifree dg module over `R ⊗ R` with a quasi-isomorphism to
the structure sheaf of the diagonal. -/
structure DiagonalResolution (R : CommDGAlgCat.{u} k) where
  /-- The semifree module. -/
  module : SemifreeModule (CommDGAlgCat.tensor R R).obj
  /-- Its map to the structure sheaf of the diagonal. -/
  map : homCycles module.toDGModule (diagonalModule R) 0
  isQuasiIsoMap : IsQuasiIsoMap map

namespace DiagonalResolution

variable {R : CommDGAlgCat.{u} k} (P : DiagonalResolution R)

/-- The *Hochschild cohomology* of the affine dg scheme of `R`: the homotopy classes of maps from
a resolution of the diagonal to itself, which are the derived endomorphisms of the structure sheaf
of the diagonal.  The product is the composition `homComp`.

See more: arinkin-gaitsgory-singular-support p.143
Convention: homological degree n, which is the cohomological degree -n. -/
abbrev Hochschild (n : ℤ) : Type u :=
  homHomology P.module.toDGModule P.module.toDGModule n

/-- A graded lift of the map to the diagonal to the first neighbourhood, on each generator the zero
section of its value. -/
noncomputable def lift : P.module.toDGModule.carrier →+ (neighbourhoodSheaf R).carrier :=
  P.module.extendDeg 0 fun i => (zeroSection R).hom.toAlgHom (P.map.1 (P.module.gen i).val)

theorem lift_mem : P.lift ∈ gradedHom P.module.toDGModule (neighbourhoodSheaf R) 0 :=
  SemifreeModule.extendDeg_mem 0 fun i =>
    (zeroSection R).hom.map_mem (P.map.2.1.1 (P.module.gen i).mem)

theorem neighbourhoodProjection_comp_lift : neighbourhoodProjection.1.comp P.lift = P.map.1 := by
  refine P.module.gradedHom_ext (n := 0) ?_ P.map.2.1 fun i => ?_
  · simpa using comp_mem_gradedHom neighbourhoodProjection.2.1 P.lift_mem
  · exact (congrArg neighbourhoodProjection.1 (SemifreeModule.extendDeg_gen 0 _ i)).trans
      (augmentation_zeroSection_apply _)

/-- The differential of the graded lift, with values in the conormal sheaf. -/
noncomputable def conormalBoundary : P.module.toDGModule.carrier →+ (conormalSheaf R).carrier :=
  (retraction (R := R)).comp (homD P.module.toDGModule (neighbourhoodSheaf R) 0 P.lift)

theorem conormalInclusion_comp_conormalBoundary : conormalInclusion.1.comp P.conormalBoundary =
    homD P.module.toDGModule (neighbourhoodSheaf R) 0 P.lift := by
  have h : neighbourhoodProjection.1.comp
      (homD P.module.toDGModule (neighbourhoodSheaf R) 0 P.lift) = 0 := by
    have h1 := homD_comp (M := P.module.toDGModule) (P := diagonalModule R) 0 0
      neighbourhoodProjection.1 P.lift
    rw [show homD _ _ 0 neighbourhoodProjection.1 = 0 from neighbourhoodProjection.2.2,
      neighbourhoodProjection_comp_lift, add_zero, AddMonoidHom.zero_comp, Int.negOnePow_zero,
      Units.val_one, one_smul, zero_add, show homD _ _ 0 P.map.1 = 0 from P.map.2.2] at h1
    exact h1.symm
  refine AddMonoidHom.ext fun x => ?_
  let y : (firstNeighbourhood R).obj.carrier :=
    homD P.module.toDGModule (neighbourhoodSheaf R) 0 P.lift x
  have hy : (augmentation R).hom.toAlgHom y = 0 := DFunLike.congr_fun h x
  change y - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom y) = y
  rw [hy, map_zero, sub_zero]

theorem conormalBoundary_mem :
    P.conormalBoundary ∈ homCycles P.module.toDGModule (conormalSheaf R) (-1) := by
  have hinj : Function.Injective (conormalInclusion (R := R)).1 := Subtype.val_injective
  have hD := homD_mem _ _ P.lift_mem
  have e x : conormalInclusion.1 (P.conormalBoundary x) =
      homD P.module.toDGModule (neighbourhoodSheaf R) 0 P.lift x :=
    DFunLike.congr_fun P.conormalInclusion_comp_conormalBoundary x
  refine ⟨⟨fun {m x} hx => ?_, fun {n a} ha x => hinj ?_⟩, ?_⟩
  · have h := hD.1 hx
    rw [← e x, zero_sub] at h
    exact h
  · rw [e, map_zsmul, conormalInclusion.2.1.2 ha, zero_mul, Int.negOnePow_zero, Units.val_one,
      one_smul, e, hD.2 ha, zero_sub]
  · refine AddMonoidHom.ext fun x => hinj ?_
    have h1 := homD_comp (M := P.module.toDGModule) (P := neighbourhoodSheaf R) 0 (-1)
      conormalInclusion.1 P.conormalBoundary
    rw [show homD _ _ 0 conormalInclusion.1 = 0 from conormalInclusion.2.2,
      conormalInclusion_comp_conormalBoundary, add_zero, AddMonoidHom.zero_comp, Int.negOnePow_zero,
      Units.val_one, one_smul, zero_add, ← zero_sub (1 : ℤ), homD_homD] at h1
    rw [AddMonoidHom.zero_apply, map_zero]
    exact (DFunLike.congr_fun h1 x).symm

/-- The class of the extension of the structure sheaf of the diagonal by the conormal sheaf that the
first neighbourhood is: the differential of a graded lift to it. -/
noncomputable def conormalClass : homHomology P.module.toDGModule (conormalSheaf R) (-1) :=
  homClass ⟨P.conormalBoundary, P.conormalBoundary_mem⟩

/-- The map from the cohomology of the tangent complex of `Z` to its Hochschild cohomology, one
degree higher: a class `ξ` of maps from the differentials to `R`, which is a normal vector field of
the diagonal, is composed with the extension of the structure sheaf of the diagonal by the conormal
sheaf that the first neighbourhood of the diagonal is.

See more: arinkin-gaitsgory-singular-support p.151; arinkin-gaitsgory-singular-support p.33
Convention: a vector field is normal to the diagonal as one along the second factor, which is the tangent direction of the first projection, as in the source; along the first factor it is the opposite. -/
noncomputable def tangentClass {n l : ℤ} (h : -1 + n = l) :
    homHomology (differentials R) (DGModule.self R.obj) n →+ P.Hochschild l :=
  (AddEquiv.ofBijective _
      (SemifreeModule.homComp_bijective P.isQuasiIsoMap l)).symm.toAddMonoidHom.comp
    (((homComp h).flip P.conormalClass).comp (restrictClass (multiplication R)))

/-- The value on `F` of the functor with kernel the resolution, `P ⊗_R F → F`. -/
noncomputable def transform (F : SemifreeModule R.obj) :
    homCycles (kernelTransform F P.module.toDGModule) F.toDGModule 0 :=
  ⟨_, comp_mem_homCycles (zero_add 0) (diagonalTransform F).2
    (⟨⟨(tensorMap_mem_gradedHom (F.baseChange (CommDGAlgCat.tensorRight R R).hom) P.map.2.1).1,
      fun ha => (tensorMap_mem_gradedHom (F.baseChange (CommDGAlgCat.tensorRight R R).hom)
        P.map.2.1).2 ((CommDGAlgCat.tensorLeft R R).hom.map_mem ha)⟩,
      (homD_tensorMap (F.baseChange (CommDGAlgCat.tensorRight R R).hom) P.map.2.1).trans (by
        rw [show homD _ _ 0 P.map.1 = 0 from P.map.2.2]
        exact AddMonoidHom.ext fun x => Finsupp.ext fun i => rfl)⟩ :
      tensorMap (F.baseChange (CommDGAlgCat.tensorRight R R).hom) P.map.1 ∈
        homCycles (kernelTransform F P.module.toDGModule) (kernelTransform F (diagonalModule R)) 0)⟩

end DiagonalResolution

end DerivedGeometry.DG
