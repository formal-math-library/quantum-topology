/-
Fusions and tensor products of the line over the trivial net.
-/
import Canon.ConformalNet.SectorTensor
import Canon.FieldTheoryResults.ConformalNets.Fused
import Canon.FieldTheoryResults.ConformalNets.Units
import Canon.Lemmas.ConformalNet.LineTensor
import Canon.Lemmas.ConformalNet.ZeroDefect
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality

/-!
# Fusions and tensor products of the line

The smallest instances of the operations of the 3-category of conformal nets: the line as a sector
of the identity defect of the trivial net, its fusion with itself over scalars, and its tensor
product with itself.

## Main definitions

* `FieldTheoryResults.ConformalNets.Line.sector`, `zero`: the line and the zero sector.
* `FieldTheoryResults.ConformalNets.Line.fusion`: the identity defect fused with itself.
* `FieldTheoryResults.ConformalNets.Line.vertical`: the line fused vertically with itself.
* `FieldTheoryResults.ConformalNets.Line.tensor`: the identity defect tensored with itself.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.Line

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule ConformalNet ConformalNet.ZeroDefect
  ConformalNet.LineTensor ConformalNet.TensorUnit
open scoped InnerProductSpace

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The identity defect of the trivial net. -/
abbrev defect : Defect FiniteNet.trivial FiniteNet.trivial := Defect.identity FiniteNet.trivial

/-- The line as a sector of the identity defect of the trivial net. -/
def sector : DefectSector defect defect :=
  ⟨lineSector₀, inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)⟩

/-- The zero sector of that defect. -/
def zero : DefectSector defect defect :=
  ⟨zeroSector _ _, inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Fin 0)))⟩

/-- The line is not the zero sector. -/
theorem sector_ne_zero : sector ≠ zero := fun h => by
  have e : Subsingleton sector.sector.space :=
    h ▸ (inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0))))
  exact one_ne_zero (α := ℂ) (e.elim _ _)

/-- The zero defect between any two finite nets. -/
def zeroDefectOf (A B : FiniteNet) : Defect A B where
  net :=
    { alg := fun _ => zeroAlgebra
      map := fun _ => 0
      white := fun _ => 0
      black := fun _ => 0
      map_oriented := fun _ => isOrientedHom_zero _
      white_oriented := fun _ => isOrientedHom_zero _
      black_oriented := fun _ => isOrientedHom_zero _
      map_injective := fun _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
      map_id := fun _ _ => subsingleton_zeroAlgebra.elim _ _
      map_comp := fun _ _ _ => subsingleton_zeroAlgebra.elim _ _
      white_comp := fun _ _ _ => rfl
      black_comp := fun _ _ _ => rfl
      map_white := fun _ _ _ => subsingleton_zeroAlgebra.elim _ _
      map_black := fun _ _ _ => subsingleton_zeroAlgebra.elim _ _ }
  isDefect :=
    { locality_white := fun _ _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
      locality_black := fun _ _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
      locality_white_white := fun _ _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
      locality_black_black := fun _ _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
      locality_white_black := fun _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
      additivity := fun _ _ _ => isGeneratedBy_zero ⟨0, Or.inl ⟨0, rfl⟩⟩
      additivity_white := fun _ _ _ => isGeneratedBy_zero ⟨0, Or.inl ⟨0, rfl⟩⟩
      additivity_black := fun _ _ _ => isGeneratedBy_zero ⟨0, Or.inl ⟨0, rfl⟩⟩
      vacuumSectorLo := fun _ _ _ _ _ => ⟨zeroStandard, zeroRep _, isNormalMap_zeroRep _,
        fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _,
        fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _⟩
      vacuumSectorHi := fun _ _ _ _ _ => ⟨zeroStandard, zeroRep _, isNormalMap_zeroRep _,
        fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _,
        fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _⟩ }
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Fin 0)))

/-- The zero sector between any two parallel defects. -/
def zeroSectorOf {A B : FiniteNet} (D E : Defect A B) : DefectSector D E :=
  ⟨zeroSector _ _, inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Fin 0)))⟩

/-- The zero intertwiner. -/
def zeroHom {A B : Net} {D E : BicolouredNet A B} (H K : Sector D E) : Sector.Hom H K where
  toCLM := 0
  comm_white _ _ _ := by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  comm_black _ _ _ := by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  comm_upper _ _ _ := by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  comm_lower _ _ _ := by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- The fusion of two lines over scalars is the line. -/
def product : RelativeTensorProduct standard (ofSpace ℂ) (ofSpace ℂ) where
  toBimodule := ofSpace ℂ
  tmul ξ η := (show ℂ from η) * (show ℂ from ξ.1 (1 : ℂ))
  inner_tmul ξ ξ' η η' := by
    have e : ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 =
        ⟪(show ℂ from ξ.1 (1 : ℂ)), (show ℂ from ξ'.1 (1 : ℂ))⟫_ℂ := by
      have h := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) (StandardForm.rep_innerN ξ ξ')
      refine Eq.trans ?_ (ContinuousLinearMap.adjoint_inner_right
        (show ℂ →L[ℂ] ℂ from ξ.1) (1 : ℂ) (show ℂ from ξ'.1 (1 : ℂ)))
      refine Eq.trans ?_ (congrArg (fun z : ℂ => ⟪(1 : ℂ), z⟫_ℂ) h)
      show _ = ⟪(1 : ℂ),
        ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 • (1 : ℂ)⟫_ℂ
      simp
    show ⟪(show ℂ from η) * (show ℂ from ξ.1 (1 : ℂ)),
        (show ℂ from η') * (show ℂ from ξ'.1 (1 : ℂ))⟫_ℂ =
      ⟪(show ℂ from η), ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 •
        (show ℂ from η')⟫_ℂ
    rw [e, inner_smul_right, RCLike.inner_apply', RCLike.inner_apply', RCLike.inner_apply', map_mul]
    ring
  dense_span := by
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun x => subset_closure ?_)
    refine Submodule.subset_span
      ⟨(isScalar.vector standard (ofSpace ℂ) (1 : ℂ) (1 : ℂ), x), ?_⟩
    show (show ℂ from x) * (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ • (1 : ℂ)) = (show ℂ from x)
    rw [RCLike.inner_apply', map_one, one_mul, one_smul, mul_one]
  left_tmul z ξ ξ' η h := by
    have h' := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h
    show (z : ℂ →L[ℂ] ℂ) 1 * ((show ℂ from η) * (show ℂ from ξ.1 (1 : ℂ))) =
      (show ℂ from η) * (show ℂ from ξ'.1 (1 : ℂ))
    rw [show (show ℂ from ξ'.1 (1 : ℂ)) = (z : ℂ →L[ℂ] ℂ) 1 * (show ℂ from ξ.1 (1 : ℂ)) from h']
    ring
  tmul_right z ξ η := by
    show (z : ℂ →L[ℂ] ℂ) 1 * ((show ℂ from η) * (show ℂ from ξ.1 (1 : ℂ))) =
      ((z : ℂ →L[ℂ] ℂ) 1 * (show ℂ from η)) * (show ℂ from ξ.1 (1 : ℂ))
    ring

/-- The identity of `ℂ` identifies the line with the standard space. -/
theorem isBimoduleUnitary : IsBimoduleUnitary standard.toBimodule sector.sector.toBimodule
    (LinearIsometryEquiv.refl ℂ _) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- So the line is a vacuum sector. -/
theorem isVacuum : sector.sector.IsVacuum :=
  ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The line fused vertically with itself is the line, by the identity. -/
def vertical : VerticalFusion standard sector.sector sector.sector sector.sector :=
  ⟨product, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The identity defect of the trivial net fused with itself. -/
def fusion : BicolouredNet.Fusion defect.net defect.net defect.net where
  left _ := NormalStarAlgHom.id _
  right _ := NormalStarAlgHom.id _
  left_natural _ _ _ _ := rfl
  right_natural _ _ _ _ := rfl
  left_white _ _ _ _ := rfl
  right_black _ _ _ _ := rfl
  generate _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact x.2
  realised :=
    ⟨lineSector₀, lineSector₀,
      ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨standard, product⟩, act ℂ, standard.rep_injective, isNormalMap_act ℂ,
      fun x ξ ξ' η h => product.left_tmul x ξ ξ' η h,
      fun y ξ η => product.tmul_right y ξ η⟩

/-- The identity defect of the trivial net is its tensor product with itself. -/
def tensor : BicolouredNet.TensorProduct (unitRight Net.trivial) (unitRight Net.trivial)
    defect.net defect.net defect.net :=
  defectUnitRight defect.net

/-- The line is the tensor product of two lines. -/
theorem isTensor : Sector.IsTensor tensor tensor sector.sector sector.sector sector.sector
    (lineIso sector.sector.space) :=
  ⟨fun J h _ v => lineIso_rep (sector.sector.white J h) v,
    fun J h _ v => lineIso_rep (sector.sector.black J h) v,
    fun I h _ v => lineIso_rep (sector.sector.upper I h) v,
    fun I h _ v => lineIso_rep (sector.sector.lower I h) v⟩

end FieldTheoryResults.ConformalNets.Line

end
