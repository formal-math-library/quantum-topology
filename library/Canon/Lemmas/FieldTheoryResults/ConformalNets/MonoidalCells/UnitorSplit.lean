/-
Unitors of vertical composition as splittings.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.SplitFusions

/-!
# Unitors as splittings

A vertical composite with a vacuum sector below is split through the unitors, as is one with a
vacuum sector on top. Tensor products of isomorphisms of sectors carry identifications along, so
such a splitting intertwines the right actions of the gluing interval with those of the factors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsBottomUnit.exists_split`: composites with vacuum sectors
  below are split through their unitors.
* `FieldTheoryResults.ConformalNets.firstBimodule_factor_of_iso`: the actions of the gluing interval on
  identifications carried along isomorphisms.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- A tensor product of isomorphisms of sectors is injective on spaces. -/
theorem injective_map_hom {H K H' K' : SectorObj} (e : H ≅ K) (e' : H' ≅ K') :
    Function.Injective (map (SectorHom.toCLM e.hom) (SectorHom.toCLM e'.hom)) := by
  refine Function.LeftInverse.injective
    (g := map (SectorHom.toCLM e.inv) (SectorHom.toCLM e'.inv)) fun v => ?_
  refine (DFunLike.congr_fun (HilbertTensor.map_comp (SectorHom.toCLM e.inv)
    (SectorHom.toCLM e.hom) (SectorHom.toCLM e'.inv) (SectorHom.toCLM e'.hom)) v).symm.trans ?_
  exact (congrArg (fun T : HilbertTensor _ _ →L[ℂ] _ => T v) (congrArg₂ map
    (congrArg SectorHom.toCLM e.hom_inv_id) (congrArg SectorHom.toCLM e'.hom_inv_id))).trans
      (DFunLike.congr_fun HilbertTensor.map_one v)

/-- An operator known on products of vectors is a tensor product of operators. -/
theorem apply_eq_map_of_symm {P Q H₁ H₂ K₁ K₂ : Type} [NormedAddCommGroup P]
    [InnerProductSpace ℂ P] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂]
    [InnerProductSpace ℂ K₂] {w : P ≃ₗᵢ[ℂ] HilbertTensor H₁ H₂}
    {U : Q ≃ₗᵢ[ℂ] HilbertTensor K₁ K₂} {T : P →L[ℂ] Q} {a : H₁ →L[ℂ] K₁} {b : H₂ →L[ℂ] K₂}
    (h : ∀ x y, T (w.symm (tensorVector x y)) = U.symm (tensorVector (a x) (b y))) (v : P) :
    U (T v) = map a b (w v) :=
  DFunLike.congr_fun (SectorObj.operator_ext w
    (S := U.toLinearIsometry.toContinuousLinearMap ∘L T)
    (T := map a b ∘L w.toLinearIsometry.toContinuousLinearMap) fun x y =>
      ((congrArg U (h x y)).trans (U.apply_symm_apply _)).trans
        ((congrArg (map a b) (w.apply_symm_apply _)).trans (map_tensorVector _ _ _ _)).symm) v

/-- Carried along isomorphisms over the identities of the black nets, an identification that
intertwines the right actions of the gluing interval with those of the factors is one. -/
theorem firstBimodule_factor_of_iso {A A' B B' : FiniteNet} {D E : Defect A B}
    {D' E' : Defect A' B'} {H H₁ : DefectSector D E} {H' H₁' : DefectSector D' E'}
    {Z Z₁ : DefectSector (tensorDefect D D') (tensorDefect E E')}
    {e : Z.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space}
    {e₁ : Z₁.sector.space ≃ₗᵢ[ℂ] HilbertTensor H₁.sector.space H₁'.sector.space}
    (h₁ : Sector.IsTensor (DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩) H₁.sector H₁'.sector Z₁.sector e₁)
    (f : (⟨_, _, _, _, Z⟩ : SectorObj) ≅ ⟨_, _, _, _, Z₁⟩)
    (hf : upperFunctor.map f.hom = 𝟙 (⟨_, _, tensorDefect D D'⟩ : DefectObj))
    (u : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D, E, H₁⟩)
    (hu : upperFunctor.map u.hom = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (u' : (⟨A', B', D', E', H'⟩ : SectorObj) ≅ ⟨A', B', D', E', H₁'⟩)
    (hu' : upperFunctor.map u'.hom = 𝟙 (⟨A', B', D'⟩ : DefectObj))
    (he : ∀ x y, SectorHom.toCLM f.hom (e.symm (tensorVector x y)) =
      e₁.symm (tensorVector (SectorHom.toCLM u.hom x) (SectorHom.toCLM u'.hom y))) :
    (∀ z x, (B.tensorProduct B').iso gluingInterval z = leftFactor _ x → ∀ v,
        e ((Z.sector.firstBimodule.right z).unop v) =
          leftAmp (H.sector.firstBimodule.right x).unop (e v)) ∧
      ∀ z y, (B.tensorProduct B').iso gluingInterval z = rightFactor _ y → ∀ v,
        e ((Z.sector.firstBimodule.right z).unop v) =
          rightAmp (H'.sector.firstBimodule.right y).unop (e v) :=
  firstBimodule_factor_of_map
    (fun z x hz v => (h₁.2.1 _ _ _ v).1 _ ((B.tensorProduct B').map_left toGluingBlack z x hz))
    (fun z y hz v => (h₁.2.1 _ _ _ v).2 _ ((B.tensorProduct B').map_right toGluingBlack z y hz))
    f.hom (congrArg DefectHom.tgt hf :) u.hom (congrArg DefectHom.tgt hu :) u'.hom
    (congrArg DefectHom.tgt hu' :) (injective_map_hom u u') (apply_eq_map_of_symm he)

namespace Operations

variable {O : Operations} {A B A' B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}

/-- **A composite with a vacuum sector below is split through the unitors.** -/
theorem IsBottomUnit.exists_split (H : DefectSector D E) (H' : DefectSector D' E') {e e' e''}
    (he : O.IsBottomUnit H e) (he' : O.IsBottomUnit H' e')
    (he'' : O.IsBottomUnit (tensorSector H H') e'') :
    ∃ eV : (O.vertical (tensorSector H H') (O.vacuum (tensorDefect E E'))).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (O.vertical H (O.vacuum E)).sector.space
          (O.vertical H' (O.vacuum E')).sector.space,
      SlicesSplit (O.verticalFusion H (O.vacuum E)) (O.verticalFusion H' (O.vacuum E'))
        (O.verticalFusion (tensorSector H H') (O.vacuum (tensorDefect E E'))) (O.vacuumIso E)
        (O.vacuumIso E') (O.vacuumIso (tensorDefect E E')) (tensorSpace H H')
        (O.vacuumTensorSpace ⟨A, B, E⟩ ⟨A', B', E'⟩)
        (eV : (O.vertical (tensorSector H H') (O.vacuum (tensorDefect E E'))).sector.space →L[ℂ] _)
        (O.vacuumTensorSpace ⟨A, B, E⟩ ⟨A', B', E'⟩) ∧
      ∀ x y, SectorHom.toCLM e''.hom (eV.symm (tensorVector x y)) =
        (tensorSpace H H').symm
          (tensorVector (SectorHom.toCLM e.hom x) (SectorHom.toCLM e'.hom y)) := by
  obtain ⟨Υ₁, h₁, i₁⟩ := he.inv_apply
  obtain ⟨Υ₂, h₂, i₂⟩ := he'.inv_apply
  obtain ⟨Υ, h, i⟩ := he''.inv_apply
  obtain ⟨m, hm⟩ := exists_unitary_eq_map Υ₁ Υ₂
  let eV : (O.vertical (tensorSector H H') (O.vacuum (tensorDefect E E'))).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical H (O.vacuum E)).sector.space
        (O.vertical H' (O.vacuum E')).sector.space :=
    (Υ.symm.trans (tensorSpace H H')).trans m
  have hT := SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  refine ⟨eV, ?_, fun x y => ?_⟩
  · intro T₁ T₂ T W₁ W₂ W
    refine slicesSplit_of_interchange
      ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).bijective BiInterval.standard)
      (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).isTensorSplit
      (fun _ _ hz v => hT.right_leftFactor hz v) (fun _ _ hz v => hT.right_rightFactor hz v)
      (vacuumTensorSpace_vacuumIso ⟨A, B, E⟩ ⟨A', B', E'⟩) ?_
    exact interchange_of_secondUnit (vacuumTensorSpace_vacuumIso ⟨A, B, E⟩ ⟨A', B', E'⟩) h₁ h₂ h
      (W := eV) fun x => (congrArg (fun z => m (tensorSpace H H' z))
        (Υ.symm_apply_apply x)).trans (hm _)
  have key : Υ.symm (eV.symm (tensorVector x y)) =
      (tensorSpace H H').symm (tensorVector (Υ₁.symm x) (Υ₂.symm y)) := by
    refine (tensorSpace H H').injective (m.injective ?_)
    refine Eq.trans ?_ (congrArg m ((tensorSpace H H').apply_symm_apply _)).symm
    refine Eq.trans ?_ ((hm _).trans (map_tensorVector _ _ _ _)).symm
    exact (eV.apply_symm_apply _).trans (congrArg₂ tensorVector
      (Υ₁.apply_symm_apply x).symm (Υ₂.apply_symm_apply y).symm)
  exact ((inv_toCLM_eq e''.symm Υ i _).trans key).trans (congrArg (tensorSpace H H').symm
    (congrArg₂ tensorVector (inv_toCLM_eq e.symm Υ₁ i₁ x).symm
      (inv_toCLM_eq e'.symm Υ₂ i₂ y).symm))

end Operations

end FieldTheoryResults.ConformalNets

end
