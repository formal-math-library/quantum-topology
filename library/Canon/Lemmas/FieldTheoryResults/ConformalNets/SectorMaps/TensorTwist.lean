/-
Tensor products of twisted standard spaces.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Twisting

/-!
# Tensor products of twisted standard spaces

The tensor product of two spaces identified with standard spaces of defects is identified with
the standard space of the tensor product of the defects. Tensor products of twists are twists,
and the maps of twisted standard spaces are closed under tensor products and contain the
exchanges, reassociations and removals of the line.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.tensorTwist`,
  `FieldTheoryResults.ConformalNets.Operations.unitTwist`: the identifications.
* `FieldTheoryResults.ConformalNets.Operations.IsTwistHom`: morphisms of sectors over given morphisms of
  defects that are maps of twisted standard spaces.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsUpperTwist.tensor`,
  `FieldTheoryResults.ConformalNets.Operations.IsLowerTwist.tensor`: tensor products of twists.
* `FieldTheoryResults.ConformalNets.Operations.IsTwistHom.tensor`,
  `FieldTheoryResults.ConformalNets.Operations.isTwistHom_exchange`,
  `FieldTheoryResults.ConformalNets.Operations.isTwistHom_reassociation`,
  `FieldTheoryResults.ConformalNets.Operations.isTwistHom_removal`: the constraints.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  ConformalNet.TensorUnit.nontrivial_scalarAlgebra instHomCoe ConformalNet.instElementsCoe
  ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable {O : Operations}

section Identification

variable {A B A' B' : FiniteNet} {D : Defect A B} {D' : Defect A' B'} {H K : SectorObj}

/-- Identifications of two spaces with standard spaces give one of their tensor product. -/
theorem exists_tensorTwist (u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.sector.space)
    (v : (O.standard D').space ≃ₗᵢ[ℂ] K.sector.sector.space) :
    ∃ U : (O.standard (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).space ≃ₗᵢ[ℂ]
        (SectorObj.tensor H K).sector.sector.space,
      ∀ t, SectorObj.space H K (U t) =
        map (u.toContinuousLinearEquiv : (O.standard D).space →L[ℂ] H.sector.sector.space)
          (v.toContinuousLinearEquiv : (O.standard D').space →L[ℂ] K.sector.sector.space)
          (O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩ t) := by
  obtain ⟨m, hm⟩ := exists_unitary_eq_map u v
  exact ⟨((O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩).trans m).trans (SectorObj.space H K).symm,
    fun t => ((SectorObj.space H K).apply_symm_apply _).trans (hm _)⟩

/-- The identification of a tensor product with the standard space of a tensor product. -/
def tensorTwist (u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.sector.space)
    (v : (O.standard D').space ≃ₗᵢ[ℂ] K.sector.sector.space) :
    (O.standard (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).space ≃ₗᵢ[ℂ]
      (SectorObj.tensor H K).sector.sector.space :=
  (exists_tensorTwist u v).choose

variable (u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.sector.space)
  (v : (O.standard D').space ≃ₗᵢ[ℂ] K.sector.sector.space)

/-- It is the tensor product of the two identifications. -/
theorem space_tensorTwist
    (t : (O.standard (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).space) :
    SectorObj.space H K (tensorTwist u v t) =
      map (u.toContinuousLinearEquiv : (O.standard D).space →L[ℂ] H.sector.sector.space)
        (v.toContinuousLinearEquiv : (O.standard D').space →L[ℂ] K.sector.sector.space)
        (O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩ t) :=
  (exists_tensorTwist u v).choose_spec t

/-- It reads products of vectors as products of vectors. -/
theorem tensorTwist_apply (a : (O.standard D).space) (b : (O.standard D').space) :
    tensorTwist u v ((O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩).symm (tensorVector a b)) =
      (SectorObj.space H K).symm (tensorVector (u a) (v b)) := by
  refine (SectorObj.space H K).injective ((space_tensorTwist u v _).trans ?_)
  rw [LinearIsometryEquiv.apply_symm_apply, map_tensorVector,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

end Identification

section Twists

variable {A B A' B' : FiniteNet} {X D : Defect A B} {X' D' : Defect A' B'}
  {α : NormalStarAlgHom (X.net.alg BiInterval.standard).alg (D.net.alg BiInterval.standard).alg}
  {α' : NormalStarAlgHom (X'.net.alg BiInterval.standard).alg (D'.net.alg BiInterval.standard).alg}
  {γ : NormalStarAlgHom
    ((DefectObj.tensor ⟨A, B, X⟩ ⟨A', B', X'⟩).defect.net.alg BiInterval.standard).alg
    ((DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect.net.alg BiInterval.standard).alg}

/-- **A tensor product of spaces twisted above is twisted above** by the tensor product of the
isomorphisms. -/
theorem IsUpperTwist.tensor {H : DefectSector X D} {H' : DefectSector X' D'}
    {u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.space}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] H'.sector.space}
    (hu : O.IsUpperTwist α H u) (hu' : O.IsUpperTwist α' H' u')
    (hγ : IsTensorMap
      ((DefectObj.tensorProduct ⟨A, B, X⟩ ⟨A', B', X'⟩).iso BiInterval.standard)
      ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).iso BiInterval.standard) α α' γ) :
    O.IsUpperTwist γ (SectorObj.tensor ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩).sector
      (tensorTwist (H := ⟨A, B, X, D, H⟩) (K := ⟨A', B', X', D', H'⟩) u u') := by
  let χ := DefectObj.tensorProduct ⟨A, B, X⟩ ⟨A', B', X'⟩
  let ψ := DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩
  obtain ⟨ι, hι, hι'⟩ := (χ.iso BiInterval.standard).exists_inverse (χ.bijective _)
  obtain ⟨ι', hη, hη'⟩ := (ψ.iso BiInterval.standard).exists_inverse (ψ.bijective _)
  have hX : ∀ z, χ.iso BiInterval.standard (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hD : ∀ z, ψ.iso BiInterval.standard (ι' z) = z := fun z => congrArg (fun f => f z) hη'
  have hw := O.isTensorStandard_tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩
  have hT := SectorObj.isTensor (⟨A, B, X, D, H⟩ : SectorObj) ⟨A', B', X', D', H'⟩
  let U := tensorTwist (H := ⟨A, B, X, D, H⟩) (K := ⟨A', B', X', D', H'⟩) u u'
  let L := (SectorObj.tensor ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩).sector.sector
  let S := (O.standard (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).toBimodule
  have hU := space_tensorTwist (H := ⟨A, B, X, D, H⟩) (K := ⟨A', B', X', D', H'⟩) u u'
  obtain ⟨hl, hr⟩ := (S.restrict (γ.comp ι) ι').intertwines_of_factors
    (L.toBimodule.restrict ι ι') U
    (fun x t => (SectorObj.space _ _).injective <| (hU _).trans <|
      (congrArg _ ((hw.1 _ _ (hγ.1 _ x (hX _))).1 t)).trans <|
        (DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (hu.1 x))) _).trans <|
          (congrArg _ (hU t).symm).trans (hT.left_leftFactor (hX _) (U t)).symm)
    (fun x t => (SectorObj.space _ _).injective <| (hU _).trans <|
      (congrArg _ ((hw.2.1 _ _ (hγ.2 _ x (hX _))).1 t)).trans <|
        (DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (hu'.1 x))) _).trans <|
          (congrArg _ (hU t).symm).trans (hT.left_rightFactor (hX _) (U t)).symm)
    (fun y t => (SectorObj.space _ _).injective <| (hU _).trans <|
      (congrArg _ ((hw.1 _ y (hD _)).2 t)).trans <|
        (DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (hu.2 y))) _).trans <|
          (congrArg _ (hU t).symm).trans (hT.right_leftFactor (hD _) (U t)).symm)
    (fun y t => (SectorObj.space _ _).injective <| (hU _).trans <|
      (congrArg _ ((hw.2.1 _ y (hD _)).2 t)).trans <|
        (DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (hu'.2 y))) _).trans <|
          (congrArg _ (hU t).symm).trans (hT.right_rightFactor (hD _) (U t)).symm)
  have hbX : ∀ z, ι (χ.iso BiInterval.standard z) = z := fun z => congrArg (fun f => f z) hι
  have hbD : ∀ z, ι' (ψ.iso BiInterval.standard z) = z := fun z => congrArg (fun f => f z) hη
  refine ⟨fun x t => ?_, fun y t => ?_⟩
  · have h := hl (χ.iso BiInterval.standard x) t
    change U (S.left (γ (ι (χ.iso BiInterval.standard x))) t) =
      L.toBimodule.left (ι (χ.iso BiInterval.standard x)) (U t) at h
    rwa [hbX] at h
  · have h := hr (ψ.iso BiInterval.standard y) t
    change U ((S.right (ι' (ψ.iso BiInterval.standard y))).unop t) =
      (L.toBimodule.right (ι' (ψ.iso BiInterval.standard y))).unop (U t) at h
    rwa [hbD] at h

/-- **A tensor product of spaces twisted below is twisted below** by the tensor product of the
isomorphisms. -/
theorem IsLowerTwist.tensor {K : DefectSector D X} {K' : DefectSector D' X'}
    {u : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] K'.sector.space}
    (hu : O.IsLowerTwist α K u) (hu' : O.IsLowerTwist α' K' u')
    (hγ : IsTensorMap
      ((DefectObj.tensorProduct ⟨A, B, X⟩ ⟨A', B', X'⟩).iso BiInterval.standard)
      ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).iso BiInterval.standard) α α' γ) :
    O.IsLowerTwist γ (SectorObj.tensor ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩).sector
      (tensorTwist (H := ⟨A, B, D, X, K⟩) (K := ⟨A', B', D', X', K'⟩) u u') := by
  let χ := DefectObj.tensorProduct ⟨A, B, X⟩ ⟨A', B', X'⟩
  let ψ := DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩
  obtain ⟨ι, hι, hι'⟩ := (χ.iso BiInterval.standard).exists_inverse (χ.bijective _)
  obtain ⟨ι', hη, hη'⟩ := (ψ.iso BiInterval.standard).exists_inverse (ψ.bijective _)
  have hX : ∀ z, χ.iso BiInterval.standard (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hD : ∀ z, ψ.iso BiInterval.standard (ι' z) = z := fun z => congrArg (fun f => f z) hη'
  have hw := O.isTensorStandard_tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩
  have hT := SectorObj.isTensor (⟨A, B, D, X, K⟩ : SectorObj) ⟨A', B', D', X', K'⟩
  let U := tensorTwist (H := ⟨A, B, D, X, K⟩) (K := ⟨A', B', D', X', K'⟩) u u'
  let L := (SectorObj.tensor ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩).sector.sector
  let S := (O.standard (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).toBimodule
  have hU := space_tensorTwist (H := ⟨A, B, D, X, K⟩) (K := ⟨A', B', D', X', K'⟩) u u'
  obtain ⟨hl, hr⟩ := (S.restrict ι' (γ.comp ι)).intertwines_of_factors
    (L.toBimodule.restrict ι' ι) U
    (fun y t => (SectorObj.space _ _).injective <| (hU _).trans <|
      (congrArg _ ((hw.1 _ y (hD _)).1 t)).trans <|
        (DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (hu.1 y))) _).trans <|
          (congrArg _ (hU t).symm).trans (hT.left_leftFactor (hD _) (U t)).symm)
    (fun y t => (SectorObj.space _ _).injective <| (hU _).trans <|
      (congrArg _ ((hw.2.1 _ y (hD _)).1 t)).trans <|
        (DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (hu'.1 y))) _).trans <|
          (congrArg _ (hU t).symm).trans (hT.left_rightFactor (hD _) (U t)).symm)
    (fun x t => (SectorObj.space _ _).injective <| (hU _).trans <|
      (congrArg _ ((hw.1 _ _ (hγ.1 _ x (hX _))).2 t)).trans <|
        (DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (hu.2 x))) _).trans <|
          (congrArg _ (hU t).symm).trans (hT.right_leftFactor (hX _) (U t)).symm)
    (fun x t => (SectorObj.space _ _).injective <| (hU _).trans <|
      (congrArg _ ((hw.2.1 _ _ (hγ.2 _ x (hX _))).2 t)).trans <|
        (DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (hu'.2 x))) _).trans <|
          (congrArg _ (hU t).symm).trans (hT.right_rightFactor (hX _) (U t)).symm)
  have hbX : ∀ z, ι (χ.iso BiInterval.standard z) = z := fun z => congrArg (fun f => f z) hι
  have hbD : ∀ z, ι' (ψ.iso BiInterval.standard z) = z := fun z => congrArg (fun f => f z) hη
  refine ⟨fun y t => ?_, fun x t => ?_⟩
  · have h := hl (ψ.iso BiInterval.standard y) t
    change U (S.left (ι' (ψ.iso BiInterval.standard y)) t) =
      L.toBimodule.left (ι' (ψ.iso BiInterval.standard y)) (U t) at h
    rwa [hbD] at h
  · have h := hr (χ.iso BiInterval.standard x) t
    change U ((S.right (γ (ι (χ.iso BiInterval.standard x)))).unop t) =
      (L.toBimodule.right (ι (χ.iso BiInterval.standard x))).unop (U t) at h
    rwa [hbX] at h

end Twists

section Unit

/-- The standard space of the unit defect is the line, a unit vector of its cone going to the
unit. -/
theorem exists_unitTwist (O : Operations) :
    ∃ (u : (O.standard DefectObj.unit.defect).space ≃ₗᵢ[ℂ] SectorObj.unit.sector.sector.space)
      (o : (O.standard DefectObj.unit.defect).space),
      o ∈ (O.standard DefectObj.unit.defect).cone ∧ ‖o‖ = 1 ∧ (∀ v, ∃ r : ℂ, v = r • o) ∧
        u o = SectorObj.unitSpace.symm 1 := by
  have := DefectObj.unit.defect.separable BiInterval.standard
  have : Nontrivial (DefectObj.unit.defect.net.alg BiInterval.standard).space :=
    inferInstanceAs (Nontrivial scalarAlgebra.space)
  have hs : IsScalar (DefectObj.unit.defect.net.alg BiInterval.standard).alg :=
    ConformalNet.TensorUnit.isScalar_scalarAlgebra
  obtain ⟨o, ho, ho', hspan⟩ := exists_coneVector_of_isScalar hs
    (O.standard DefectObj.unit.defect)
  let φ := LinearIsometryEquiv.ofSurjective (LinearIsometry.toSpanSingleton ℂ _ ho') fun v =>
    (hspan v).imp fun r hr => hr.symm
  refine ⟨φ.symm.trans SectorObj.unitSpace.symm, o, ho, ho', hspan,
    congrArg SectorObj.unitSpace.symm (φ.symm_apply_eq.2 ?_)⟩
  exact (one_smul ℂ o).symm

/-- The identification of the standard space of the unit defect with the line. -/
def unitTwist (O : Operations) :
    (O.standard DefectObj.unit.defect).space ≃ₗᵢ[ℂ] SectorObj.unit.sector.sector.space :=
  O.exists_unitTwist.choose

variable (γ : NormalStarAlgHom (DefectObj.unit.defect.net.alg BiInterval.standard).alg
  (DefectObj.unit.defect.net.alg BiInterval.standard).alg)

/-- Both algebras of scalars act on the standard space of the unit defect and on the line by
multiplication. -/
theorem unitTwist_scalar (r : ℂ) (v : (O.standard DefectObj.unit.defect).space) :
    let x : (DefectObj.unit.defect.net.alg BiInterval.standard).Elements := r • 1
    (γ x = x) ∧
      O.unitTwist ((O.standard DefectObj.unit.defect).rep x v) =
        SectorObj.unit.sector.sector.toBimodule.left x (O.unitTwist v) ∧
      O.unitTwist (((O.standard DefectObj.unit.defect).right x).unop v) =
        (SectorObj.unit.sector.sector.toBimodule.right x).unop (O.unitTwist v) := by
  have h₁ := DFunLike.congr_fun ((map_smul (O.standard DefectObj.unit.defect).rep r 1).trans
    (congrArg (r • ·) (map_one (O.standard DefectObj.unit.defect).rep))) v
  have h₂ := DFunLike.congr_fun (congrArg MulOpposite.unop
    ((map_smul (O.standard DefectObj.unit.defect).right r 1).trans
      (congrArg (r • ·) (map_one (O.standard DefectObj.unit.defect).right)))) v
  have h₃ := DFunLike.congr_fun ((map_smul SectorObj.unit.sector.sector.toBimodule.left r 1).trans
    (congrArg (r • ·) (map_one SectorObj.unit.sector.sector.toBimodule.left))) (O.unitTwist v)
  have h₄ := DFunLike.congr_fun (congrArg MulOpposite.unop
    ((map_smul SectorObj.unit.sector.sector.toBimodule.right r 1).trans
      (congrArg (r • ·) (map_one SectorObj.unit.sector.sector.toBimodule.right)))) (O.unitTwist v)
  exact ⟨(map_smul γ.toStarAlgHom r 1).trans (congrArg (r • ·) (map_one γ.toStarAlgHom)),
    ((congrArg O.unitTwist h₁).trans (map_smul O.unitTwist r v)).trans h₃.symm,
    ((congrArg O.unitTwist h₂).trans (map_smul O.unitTwist r v)).trans h₄.symm⟩

/-- The line is twisted above by every map of scalars. -/
theorem isUpperTwist_unitTwist : O.IsUpperTwist γ SectorObj.unit.sector O.unitTwist := by
  refine ⟨fun x v => ?_, fun x v => ?_⟩ <;>
    obtain ⟨r, rfl⟩ := (ConformalNet.TensorUnit.isScalar_scalarAlgebra :
      IsScalar (DefectObj.unit.defect.net.alg BiInterval.standard).alg) x
  · exact (congrArg (fun z => O.unitTwist ((O.standard DefectObj.unit.defect).rep z v))
      (unitTwist_scalar γ r v).1).trans (unitTwist_scalar γ r v).2.1
  · exact (unitTwist_scalar γ r v).2.2

/-- The line is twisted below by every map of scalars. -/
theorem isLowerTwist_unitTwist : O.IsLowerTwist γ SectorObj.unit.sector O.unitTwist := by
  refine ⟨fun x v => ?_, fun x v => ?_⟩ <;>
    obtain ⟨r, rfl⟩ := (ConformalNet.TensorUnit.isScalar_scalarAlgebra :
      IsScalar (DefectObj.unit.defect.net.alg BiInterval.standard).alg) x
  · exact (unitTwist_scalar γ r v).2.1
  · exact (congrArg (fun z => O.unitTwist (((O.standard DefectObj.unit.defect).right z).unop v))
      (unitTwist_scalar γ r v).1).trans (unitTwist_scalar γ r v).2.2

end Unit

section Morphisms

variable {X X' X'' Y Y' : DefectObj} {H H' H'' K K' : SectorObj}
  {u : (O.standard X.defect).space ≃ₗᵢ[ℂ] H.sector.sector.space}
  {u' : (O.standard X'.defect).space ≃ₗᵢ[ℂ] H'.sector.sector.space}
  {v : (O.standard Y.defect).space ≃ₗᵢ[ℂ] K.sector.sector.space}
  {v' : (O.standard Y'.defect).space ≃ₗᵢ[ℂ] K'.sector.sector.space}

/-- `k` lies over `p` and `q` and is the map of twisted standard spaces of `f`. -/
def IsTwistHom (p : upperFunctor.obj H ⟶ upperFunctor.obj H')
    (q : lowerFunctor.obj H ⟶ lowerFunctor.obj H') (f : X ⟶ X')
    (u : (O.standard X.defect).space ≃ₗᵢ[ℂ] H.sector.sector.space)
    (u' : (O.standard X'.defect).space ≃ₗᵢ[ℂ] H'.sector.sector.space) (k : H ⟶ H') : Prop :=
  upperFunctor.map k = p ∧ lowerFunctor.map k = q ∧
    IsTwistMap (f.iso.hom BiInterval.standard) u u' (SectorHom.toCLM k)

variable {p : upperFunctor.obj H ⟶ upperFunctor.obj H'}
  {q : lowerFunctor.obj H ⟶ lowerFunctor.obj H'} {f : X ⟶ X'} {k : H ⟶ H'}

/-- Such morphisms over equal morphisms of defects are equal. -/
theorem IsTwistHom.eq {p' : upperFunctor.obj H ⟶ upperFunctor.obj H'}
    {q' : lowerFunctor.obj H ⟶ lowerFunctor.obj H'} {f' : X ⟶ X'} {k' : H ⟶ H'}
    (h : IsTwistHom p q f u u' k) (h' : IsTwistHom p' q' f' u u' k') (hp : p = p')
    (hq : q = q') (hf : f = f') : k = k' := by
  subst hp hq hf
  exact twistHom_unique (f.iso.bijective BiInterval.standard) h h'

/-- Such morphisms compose. -/
theorem IsTwistHom.comp {u'' : (O.standard X''.defect).space ≃ₗᵢ[ℂ] H''.sector.sector.space}
    {p' : upperFunctor.obj H' ⟶ upperFunctor.obj H''}
    {q' : lowerFunctor.obj H' ⟶ lowerFunctor.obj H''} {f' : X' ⟶ X''} {k' : H' ⟶ H''}
    (h : IsTwistHom p q f u u' k) (h' : IsTwistHom p' q' f' u' u'' k') :
    IsTwistHom (p ≫ p') (q ≫ q') (f ≫ f') u u'' (k ≫ k') :=
  ⟨(upperFunctor.map_comp _ _).trans (congrArg₂ (fun a b => a ≫ b) h.1 h'.1),
    (lowerFunctor.map_comp _ _).trans (congrArg₂ (fun a b => a ≫ b) h.2.1 h'.2.1),
    IsTwistMap.comp (f.iso.bijective _) (f'.iso.bijective _) h.2.2 h'.2.2⟩

/-- An identity is one. -/
theorem isTwistHom_id (u : (O.standard X.defect).space ≃ₗᵢ[ℂ] H.sector.sector.space) :
    IsTwistHom (𝟙 _) (𝟙 _) (𝟙 X) u u (𝟙 H) :=
  ⟨upperFunctor.map_id H, lowerFunctor.map_id H, isTwistMap_id u⟩

/-- **Such morphisms are closed under tensor products.** -/
theorem IsTwistHom.tensor {p' : upperFunctor.obj K ⟶ upperFunctor.obj K'}
    {q' : lowerFunctor.obj K ⟶ lowerFunctor.obj K'} {g : Y ⟶ Y'} {l : K ⟶ K'}
    (h : IsTwistHom p q f u u' k) (h' : IsTwistHom p' q' g v v' l) :
    IsTwistHom (H := SectorObj.tensor H K) (H' := SectorObj.tensor H' K')
      (DefectObj.tensorMap p p') (DefectObj.tensorMap q q') (DefectObj.tensorMap f g)
      (tensorTwist u v) (tensorTwist u' v') (SectorObj.tensorMap k l) := by
  refine ⟨(SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap h.1 h'.1),
    (SectorObj.lower_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap h.2.1 h'.2.1),
    fun {W} hW t => ?_⟩
  obtain ⟨W₁, hW₁⟩ := exists_isCanonicalUnitary (O.standard X.defect) (O.standard X'.defect) _
    (f.iso.bijective BiInterval.standard)
  obtain ⟨W₂, hW₂⟩ := exists_isCanonicalUnitary (O.standard Y.defect) (O.standard Y'.defect) _
    (g.iso.bijective BiInterval.standard)
  refine DFunLike.congr_fun (SectorObj.operator_ext (O.tensorStandardIso X Y)
    (S := (SectorObj.tensorMap k l).toCLM ∘L
      (tensorTwist u v).toLinearIsometry.toContinuousLinearMap)
    (T := (tensorTwist u' v').toLinearIsometry.toContinuousLinearMap ∘L
      W.toLinearIsometry.toContinuousLinearMap) fun a b => ?_) t
  show (SectorObj.tensorMap k l).toCLM (tensorTwist u v _) = tensorTwist u' v' (W _)
  have e : W ((O.tensorStandardIso X Y).symm (tensorVector a b)) =
      (O.tensorStandardIso X' Y').symm (tensorVector (W₁ a) (W₂ b)) := by
    rw [LinearIsometryEquiv.eq_symm_apply, (O.isTensorStandard_tensorStandardIso X Y)
      |>.canonicalUnitary_apply ((DefectObj.tensorProduct X Y).bijective BiInterval.standard)
        (O.isTensorStandard_tensorStandardIso X' Y')
        (DefectObj.isTensorMap_tensorMap f g BiInterval.standard) hW₁ hW₂ hW,
      LinearIsometryEquiv.apply_symm_apply, map_tensorVector]
    rfl
  exact ((congrArg (SectorObj.tensorMap k l).toCLM (tensorTwist_apply u v a b)).trans
    ((SectorObj.tensorMap_apply _ _ _ _).trans (congrArg₂ (fun s t =>
      (SectorObj.space H' K').symm (tensorVector s t)) (h.2.2 hW₁ a) (h'.2.2 hW₂ b)))).trans
    ((congrArg (tensorTwist u' v') e).trans (tensorTwist_apply u' v' _ _)).symm

/-- **The exchange is a map of twisted standard spaces.** -/
theorem isTwistHom_exchange (u : (O.standard X.defect).space ≃ₗᵢ[ℂ] H.sector.sector.space)
    (v : (O.standard Y.defect).space ≃ₗᵢ[ℂ] K.sector.sector.space) :
    IsTwistHom (H := SectorObj.tensor H K) (H' := SectorObj.tensor K H)
      (DefectObj.exchange (upperFunctor.obj H) (upperFunctor.obj K))
      (DefectObj.exchange (lowerFunctor.obj H) (lowerFunctor.obj K)) (DefectObj.exchange X Y)
      (tensorTwist u v) (tensorTwist v u) (SectorObj.exchange H K) := by
  refine ⟨SectorObj.upper_exchange H K, SectorObj.lower_exchange H K, fun {W} hW t => ?_⟩
  refine DFunLike.congr_fun (SectorObj.operator_ext (O.tensorStandardIso X Y)
    (S := (SectorObj.exchange H K).toCLM ∘L
      (tensorTwist u v).toLinearIsometry.toContinuousLinearMap)
    (T := (tensorTwist v u).toLinearIsometry.toContinuousLinearMap ∘L
      W.toLinearIsometry.toContinuousLinearMap) fun a b => ?_) t
  exact ((congrArg (SectorObj.exchange H K).toCLM (tensorTwist_apply u v a b)).trans
    (SectorObj.exchange_apply _ _)).trans ((congrArg (tensorTwist v u)
      ((O.isTensorStandard_tensorStandardIso X Y).canonicalUnitary_exchange
        ((DefectObj.tensorProduct X Y).bijective BiInterval.standard)
        (O.isTensorStandard_tensorStandardIso Y X)
        (DefectObj.isExchangeMap_exchange X Y BiInterval.standard) hW a b)).trans
      (tensorTwist_apply v u b a)).symm

/-- **The reassociation is a map of twisted standard spaces.** -/
theorem isTwistHom_reassociation (u : (O.standard X.defect).space ≃ₗᵢ[ℂ] H.sector.sector.space)
    (u' : (O.standard X'.defect).space ≃ₗᵢ[ℂ] H'.sector.sector.space)
    (v : (O.standard Y.defect).space ≃ₗᵢ[ℂ] K.sector.sector.space) :
    IsTwistHom (H := SectorObj.tensor (SectorObj.tensor H H') K)
      (H' := SectorObj.tensor H (SectorObj.tensor H' K))
      (DefectObj.reassociation (upperFunctor.obj H) (upperFunctor.obj H') (upperFunctor.obj K))
      (DefectObj.reassociation (lowerFunctor.obj H) (lowerFunctor.obj H') (lowerFunctor.obj K))
      (DefectObj.reassociation X X' Y) (tensorTwist (tensorTwist u u') v)
      (tensorTwist u (tensorTwist u' v)) (SectorObj.reassociation H H' K) := by
  refine ⟨SectorObj.upper_reassociation H H' K, SectorObj.lower_reassociation H H' K,
    fun {W} hW t => ?_⟩
  refine DFunLike.congr_fun (ext_threefold (u := O.tensorStandardIso X X')
    (v := O.tensorStandardIso (DefectObj.tensor X X') Y)
    (S := (SectorObj.reassociation H H' K).toCLM ∘L
      (tensorTwist (tensorTwist u u') v).toLinearIsometry.toContinuousLinearMap)
    (S' := (tensorTwist u (tensorTwist u' v)).toLinearIsometry.toContinuousLinearMap ∘L
      W.toLinearIsometry.toContinuousLinearMap) fun a b d => ?_) t
  exact ((congrArg (SectorObj.reassociation H H' K).toCLM
    ((tensorTwist_apply (tensorTwist u u') v _ d).trans (congrArg (fun s =>
      (SectorObj.space (SectorObj.tensor H H') K).symm (tensorVector s (v d)))
        (tensorTwist_apply u u' a b)))).trans (SectorObj.reassociation_apply _ _ _)).trans
    ((congrArg (tensorTwist u (tensorTwist u' v))
      ((O.isTensorStandard_tensorStandardIso X X').canonicalUnitary_reassociation
        ((DefectObj.tensorProduct X X').bijective BiInterval.standard)
        ((DefectObj.tensorProduct (DefectObj.tensor X X') Y).bijective BiInterval.standard)
        ((DefectObj.tensorProduct X' Y).bijective BiInterval.standard)
        (O.isTensorStandard_tensorStandardIso (DefectObj.tensor X X') Y)
        (O.isTensorStandard_tensorStandardIso X' Y)
        (O.isTensorStandard_tensorStandardIso X (DefectObj.tensor X' Y))
        (DefectObj.isReassociationMap_reassociation X X' Y BiInterval.standard) hW a b d)).trans
      ((tensorTwist_apply u (tensorTwist u' v) a _).trans (congrArg (fun s =>
        (SectorObj.space H (SectorObj.tensor H' K)).symm (tensorVector (u a) s))
          (tensorTwist_apply u' v b d)))).symm

/-- **The removal of the line is a map of twisted standard spaces.** -/
theorem isTwistHom_removal (u : (O.standard X.defect).space ≃ₗᵢ[ℂ] H.sector.sector.space) :
    IsTwistHom (H := SectorObj.tensor H SectorObj.unit) (H' := H)
      (DefectObj.removal (upperFunctor.obj H)) (DefectObj.removal (lowerFunctor.obj H))
      (DefectObj.removal X)
      (tensorTwist u O.unitTwist) u (SectorObj.removal H) := by
  refine ⟨SectorObj.upper_removal H, SectorObj.lower_removal H, fun {W} hW t => ?_⟩
  obtain ⟨o, ho, ho', hspan, huo⟩ := O.exists_unitTwist.choose_spec
  refine DFunLike.congr_fun (SectorObj.operator_ext (O.tensorStandardIso X DefectObj.unit)
    (S := (SectorObj.removal H).toCLM ∘L
      (tensorTwist u O.unitTwist).toLinearIsometry.toContinuousLinearMap)
    (T := u.toLinearIsometry.toContinuousLinearMap ∘L
      W.toLinearIsometry.toContinuousLinearMap) fun a b => ?_) t
  obtain ⟨r, rfl⟩ := hspan b
  rw [tensorVector_smul, map_smul, map_smul, map_smul]
  refine congrArg (r • ·) (((congrArg (SectorObj.removal H).toCLM
    (tensorTwist_apply u O.unitTwist a o)).trans (SectorObj.removal_apply _ _)).trans ?_)
  refine ((congrArg (fun z => SectorObj.unitSpace z • u a) huo).trans ?_).trans (congrArg u
    ((O.isTensorStandard_tensorStandardIso X DefectObj.unit).canonicalUnitary_rightUnit ho ho' hspan
      (DefectObj.isRightUnitMap_removal X BiInterval.standard) hW a)).symm
  show SectorObj.unitSpace (SectorObj.unitSpace.symm 1) • u a = u a
  rw [LinearIsometryEquiv.apply_symm_apply, one_smul]

end Morphisms

end Operations

end FieldTheoryResults.ConformalNets

end
