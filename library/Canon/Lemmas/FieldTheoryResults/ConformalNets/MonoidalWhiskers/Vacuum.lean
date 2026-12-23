/-
The comparison of vacuum sectors of defects seen from equal nets.
-/
import Canon.Lemmas.ConformalNet.IsTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Factors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightMaps

/-!
# Vacuum sectors of tensor products seen from equal nets

The comparison of the vacuum sector of a tensor product of two defects with the tensor product of
their vacuum sectors is read from equal nets on the white side. Its inverse identifies the vacuum
sector of the tensor product as a tensor product of sectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.castVacuumComparison`,
  `FieldTheoryResults.ConformalNets.Operations.castVacuumSpace`: the comparison and the identification.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- The tensor product of two defects seen from equal nets. -/
abbrev castTensorObj {Y Y' : DefectObj} {P P' : FiniteNet} (e : P = Y.src) (e' : P' = Y'.src) :
    DefectObj :=
  castObj (Y := DefectObj.tensor Y Y')
    (congrArg₂ FiniteNet.tensor e e' : P.tensor P' = (DefectObj.tensor Y Y').src)

/-- Two actions on a tensor product through its factors, intertwined with one another. -/
theorem apply_factors_of_comp {X Y Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {α β γ : Type} {p : α → β → Prop} {q : α → γ → Prop} {a : α → (X →L[ℂ] X)}
    {b : α → (Y →L[ℂ] Y)} {F : β → (Z →L[ℂ] Z)} {G : γ → (Z →L[ℂ] Z)} {T : X →L[ℂ] Y}
    {U : X ≃ₗᵢ[ℂ] Z} {V : Y ≃ₗᵢ[ℂ] Z} (hT : ∀ t, V (T t) = U t) (e : ∀ z, T ∘L a z = b z ∘L T)
    (h : ∀ z v, (∀ x, p z x → U (a z v) = F x (U v)) ∧ ∀ y, q z y → U (a z v) = G y (U v))
    (z : α) (v : Y) :
    (∀ x, p z x → V (b z v) = F x (V v)) ∧ ∀ y, q z y → V (b z v) = G y (V v) := by
  obtain ⟨t, rfl⟩ : ∃ t, T t = v :=
    ⟨U.symm (V v), V.injective ((hT _).trans (U.apply_symm_apply _))⟩
  rw [show V (b z (T t)) = U (a z t) from
    (congrArg V (DFunLike.congr_fun (e z) t).symm).trans (hT _), hT]
  exact h z t

/-- A sector isomorphic to a tensor product over identities is one. -/
theorem isTensor_of_intertwiner {A A' B B' R Q : Net} {τ : Net.TensorProduct A A' R}
    {σ : Net.TensorProduct B B' Q} {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'}
    {F G : BicolouredNet R Q} {φ : BicolouredNet.TensorProduct τ σ D D' F}
    {ψ : BicolouredNet.TensorProduct τ σ E E' G} {H : Sector D E} {K : Sector D' E'}
    {L L' : Sector F G} {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
    (hU : Sector.IsTensor φ ψ H K L U) {V : L'.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
    (c : Sector.Hom L L') (hc : ∀ t, V (c.toCLM t) = U t) : Sector.IsTensor φ ψ H K L' V := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Sector.isTensor_iff.1 hU
  exact Sector.isTensor_iff.2 ⟨fun J h => apply_factors_of_comp hc (c.comm_white J h) (h₁ J h),
    fun J h => apply_factors_of_comp hc (c.comm_black J h) (h₂ J h),
    fun I h => apply_factors_of_comp hc (c.comm_upper I h) (h₃ I h),
    fun I h => apply_factors_of_comp hc (c.comm_lower I h) (h₄ I h)⟩

/-- An operator that intertwines two actions does so for an equal element. -/
theorem comp_eq_of_eq {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {α : Type} {T : X →L[ℂ] Y} {a : X →L[ℂ] X}
    {ρ : α → (Y →L[ℂ] Y)} {y z : α} (h : T ∘L a = ρ y ∘L T) (e : y = z) : T ∘L a = ρ z ∘L T :=
  e ▸ h

/-- A morphism of sectors over identities is an intertwiner. -/
theorem exists_intertwiner_of_over {A B : FiniteNet} {D E : Defect A B} {H K : DefectSector D E}
    (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, K⟩)
    (hu : upperFunctor.map f = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : lowerFunctor.map f = 𝟙 (⟨A, B, E⟩ : DefectObj)) :
    ∃ k : Sector.Hom H.sector K.sector, k.toCLM = f.toCLM :=
  ⟨⟨f.toCLM,
    fun J h z => comp_eq_of_eq (f.comm_white J h z)
      (congrArg (fun q : NetIso A.net A.net => q.hom J z) (congrArg DefectHom.src hu :)),
    fun J h z => comp_eq_of_eq (f.comm_black J h z)
      (congrArg (fun q : NetIso B.net B.net => q.hom J z) (congrArg DefectHom.tgt hu :)),
    fun I h z => comp_eq_of_eq (f.comm_upper I h z)
      (congrArg (fun q : DefectHom _ _ => q.iso.hom I z) hu :),
    fun I h z => comp_eq_of_eq (f.comm_lower I h z)
      (congrArg (fun q : DefectHom _ _ => q.iso.hom I z) hl :)⟩, rfl⟩

namespace Operations

variable (O : Operations) {Y Y' : DefectObj} {P P' : FiniteNet} (e : P = Y.src) (e' : P' = Y'.src)

/-- The comparison of vacuum sectors, seen from equal nets. -/
def castVacuumComparison :
    SectorObj.tensor (O.vacuumFunctor.obj (castObj e)) (O.vacuumFunctor.obj (castObj e')) ⟶
      O.vacuumFunctor.obj (castTensorObj e e') := by
  subst e e'
  exact O.vacuumComparison Y Y'

/-- Its upper defect lies over the identities of the nets. -/
theorem upper_castVacuumComparison :
    (upperFunctor.map (O.castVacuumComparison e e')).src = NetIso.id _ ∧
      (upperFunctor.map (O.castVacuumComparison e e')).tgt = NetIso.id _ := by
  subst e e'
  exact ⟨congrArg DefectHom.src (O.upper_vacuumComparison Y Y'),
    congrArg DefectHom.tgt (O.upper_vacuumComparison Y Y')⟩

/-- The vacuum sector of a tensor product is a tensor product of sectors, by an identification
inverse to the comparison. -/
theorem exists_castVacuumSpace :
    ∃ V : (O.vacuumFunctor.obj (castTensorObj e e')).sector.sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (O.vacuumFunctor.obj (castObj e)).sector.sector.space
          (O.vacuumFunctor.obj (castObj e')).sector.sector.space,
      Sector.IsTensor (castTensorProduct e e') (castTensorProduct e e')
          (O.vacuumFunctor.obj (castObj e)).sector.sector
          (O.vacuumFunctor.obj (castObj e')).sector.sector
          (O.vacuumFunctor.obj (castTensorObj e e')).sector.sector V ∧
        ∀ t, V ((O.castVacuumComparison e e').toCLM t) =
          SectorObj.space (O.vacuumFunctor.obj (castObj e)) (O.vacuumFunctor.obj (castObj e'))
            t := by
  subst e e'
  obtain ⟨m, hm⟩ := exists_tensorUnitary (O.vacuumIso Y.defect) (O.vacuumIso Y'.defect)
  let T := SectorObj.tensor (O.vacuumFunctor.obj Y) (O.vacuumFunctor.obj Y')
  let K := O.vacuumFunctor.obj (DefectObj.tensor Y Y')
  let S := SectorObj.space (O.vacuumFunctor.obj Y) (O.vacuumFunctor.obj Y')
  let V : K.sector.sector.space ≃ₗᵢ[ℂ] _ :=
    ((O.vacuumIso (DefectObj.tensor Y Y').defect).symm.trans (O.tensorStandardIso Y Y')).trans m
  let c := O.vacuumComparison Y Y'
  have hc : ∀ t, V (c.toCLM t) = S t := fun t => by
    refine DFunLike.congr_fun (SectorObj.operator_ext S
      (S := V.toLinearIsometry.toContinuousLinearMap ∘L c.toCLM)
      (T := S.toLinearIsometry.toContinuousLinearMap) fun ξ η => ?_) t
    obtain ⟨a, rfl⟩ := (O.vacuumIso Y.defect).surjective ξ
    obtain ⟨b, rfl⟩ := (O.vacuumIso Y'.defect).surjective η
    exact ((congrArg V (O.vacuumComparison_apply a b)).trans
      ((congrArg (fun v => m (O.tensorStandardIso Y Y' v))
        ((O.vacuumIso _).symm_apply_apply _)).trans
        ((congrArg m ((O.tensorStandardIso Y Y').apply_symm_apply _)).trans (hm a b)))).trans
      (S.apply_symm_apply _).symm
  obtain ⟨k, hk⟩ := exists_intertwiner_of_over (H := T.sector) (K := K.sector) c
    (O.upper_vacuumComparison Y Y') (O.lower_vacuumComparison Y Y')
  exact ⟨V, isTensor_of_intertwiner (SectorObj.isTensor _ _) k
    (fun t => (congrArg (fun q => V (q t)) hk).trans (hc t)), hc⟩

/-- The identification of the vacuum sector of a tensor product with the tensor product. -/
def castVacuumSpace : (O.vacuumFunctor.obj (castTensorObj e e')).sector.sector.space ≃ₗᵢ[ℂ]
    HilbertTensor (O.vacuumFunctor.obj (castObj e)).sector.sector.space
      (O.vacuumFunctor.obj (castObj e')).sector.sector.space :=
  (O.exists_castVacuumSpace e e').choose

/-- It makes the vacuum sector a tensor product of sectors. -/
theorem isTensor_castVacuumSpace :
    Sector.IsTensor (castTensorProduct e e') (castTensorProduct e e')
      (O.vacuumFunctor.obj (castObj e)).sector.sector
      (O.vacuumFunctor.obj (castObj e')).sector.sector
      (O.vacuumFunctor.obj (castTensorObj e e')).sector.sector (O.castVacuumSpace e e') :=
  (O.exists_castVacuumSpace e e').choose_spec.1

/-- Its inverse is the comparison. -/
theorem castVacuumSpace_symm (t : HilbertTensor
    (O.vacuumFunctor.obj (castObj e)).sector.sector.space
    (O.vacuumFunctor.obj (castObj e')).sector.sector.space) :
    (O.castVacuumSpace e e').symm t = (O.castVacuumComparison e e').toCLM
      ((SectorObj.space (O.vacuumFunctor.obj (castObj e))
        (O.vacuumFunctor.obj (castObj e'))).symm t) :=
  (O.castVacuumSpace e e').injective <| ((O.castVacuumSpace e e').apply_symm_apply t).trans
    (((O.exists_castVacuumSpace e e').choose_spec.2 _).trans
      (LinearIsometryEquiv.apply_symm_apply _ t)).symm

/-- The comparison seen from equal nets is natural. -/
theorem castVacuumComparison_natural {Y₂ Y₂' : DefectObj} {P₂ P₂' : FiniteNet} (e₂ : P₂ = Y₂.src)
    (e₂' : P₂' = Y₂'.src) (φ : P ⟶ P₂) (φ' : P' ⟶ P₂') (χ : P.tensor P' ⟶ P₂.tensor P₂')
    (g : Y ⟶ Y₂) (g' : Y' ⟶ Y₂') (w : φ ≫ eqToHom e₂ = eqToHom e ≫ g.src)
    (w' : φ' ≫ eqToHom e₂' = eqToHom e' ≫ g'.src)
    (w'' : χ ≫ eqToHom (congrArg₂ FiniteNet.tensor e₂ e₂' :
        P₂.tensor P₂' = (DefectObj.tensor Y₂ Y₂').src) =
      eqToHom (congrArg₂ FiniteNet.tensor e e' : P.tensor P' = (DefectObj.tensor Y Y').src) ≫
        (DefectObj.tensorMap g g').src) :
    SectorObj.tensorMap (O.vacuumFunctor.map (castHom e e₂ φ g w))
          (O.vacuumFunctor.map (castHom e' e₂' φ' g' w')) ≫ O.castVacuumComparison e₂ e₂' =
      O.castVacuumComparison e e' ≫ O.vacuumFunctor.map
        (castHom (Y := DefectObj.tensor Y Y') (Y' := DefectObj.tensor Y₂ Y₂')
          (congrArg₂ FiniteNet.tensor e e') (congrArg₂ FiniteNet.tensor e₂ e₂') χ
          (DefectObj.tensorMap g g') w'') := by
  subst e e' e₂ e₂'
  obtain rfl : φ = g.src := by simpa using w
  obtain rfl : φ' = g'.src := by simpa using w'
  obtain rfl : χ = (DefectObj.tensorMap g g').src :=
    (Category.comp_id χ).symm.trans (w''.trans (Category.id_comp _))
  exact O.vacuumComparison_natural g g'

/-- Maps of vacuum sectors of tensor products are tensor products of the maps. -/
theorem isTensorOperator_vacuumFunctor_castHom {Y₂ Y₂' : DefectObj} {P₂ P₂' : FiniteNet}
    (e₂ : P₂ = Y₂.src) (e₂' : P₂' = Y₂'.src) (φ : P ⟶ P₂) (φ' : P' ⟶ P₂')
    (χ : P.tensor P' ⟶ P₂.tensor P₂') (g : Y ⟶ Y₂) (g' : Y' ⟶ Y₂')
    (w : φ ≫ eqToHom e₂ = eqToHom e ≫ g.src) (w' : φ' ≫ eqToHom e₂' = eqToHom e' ≫ g'.src)
    (w'' : χ ≫ eqToHom (congrArg₂ FiniteNet.tensor e₂ e₂' :
        P₂.tensor P₂' = (DefectObj.tensor Y₂ Y₂').src) =
      eqToHom (congrArg₂ FiniteNet.tensor e e' : P.tensor P' = (DefectObj.tensor Y Y').src) ≫
        (DefectObj.tensorMap g g').src) :
    IsTensorOperator (O.castVacuumSpace e e') (O.castVacuumSpace e₂ e₂')
      (O.vacuumFunctor.map (castHom e e₂ φ g w)).toCLM
      (O.vacuumFunctor.map (castHom e' e₂' φ' g' w')).toCLM
      (O.vacuumFunctor.map (castHom (Y := DefectObj.tensor Y Y') (Y' := DefectObj.tensor Y₂ Y₂')
          (congrArg₂ FiniteNet.tensor e e') (congrArg₂ FiniteNet.tensor e₂ e₂') χ
          (DefectObj.tensorMap g g') w'')).toCLM := fun ξ η => by
  refine (LinearIsometryEquiv.eq_symm_apply _).1 ?_
  rw [O.castVacuumSpace_symm, O.castVacuumSpace_symm]
  exact ((congrArg (O.castVacuumComparison e₂ e₂').toCLM
    (SectorObj.tensorMap_apply _ _ ξ η)).symm.trans (congrArg
      (fun k : SectorObj.tensor (O.vacuumFunctor.obj (castObj e))
      (O.vacuumFunctor.obj (castObj e')) ⟶ O.vacuumFunctor.obj (castTensorObj e₂ e₂') =>
      k.toCLM ((SectorObj.space _ _).symm (tensorVector ξ η)))
      (O.castVacuumComparison_natural e e' e₂ e₂' φ φ' χ g g' w w' w''))).symm

end Operations

end FieldTheoryResults.ConformalNets
