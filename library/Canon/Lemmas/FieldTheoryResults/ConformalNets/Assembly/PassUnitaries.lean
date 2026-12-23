/-
Unitaries between the spaces under the left pass of a tensor product.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassGapTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.PositiveVector

/-!
# Unitaries for the left pass of a tensor product

The left whisker with the identity defect of a tensor product of nets is, by the comparison of
identity defects and by splitting, a tensor product of whiskers through a unitary. Bounded vectors
of a tensor product of sectors and vertical composites of isomorphisms are moved along such maps.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.exists_whiskerIdentityTensor`: the unitary of whiskers.
* `FieldTheoryResults.ConformalNets.exists_boundedVector_moved`, `FieldTheoryResults.ConformalNets.splitVert_moved`:
  bounded vectors and interchanges moved from tensor products.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)
open BiInterval (standard)

/-- The map of an isomorphism of sectors is onto. -/
theorem SectorObj.surjective_toCLM {H K : SectorObj} (f : H ⟶ K) [IsIso f] :
    Function.Surjective f.toCLM := fun y =>
  ⟨(inv f).toCLM y, congrArg (fun g : K ⟶ K => g.toCLM y) (IsIso.inv_hom_id f)⟩

/-- The map of an isomorphism of sectors is bijective. -/
theorem SectorObj.bijective_toCLM {H K : SectorObj} (f : H ⟶ K) [IsIso f] :
    Function.Bijective f.toCLM :=
  ⟨Function.LeftInverse.injective (g := fun y => (inv f).toCLM y) fun x =>
    congrArg (fun g : H ⟶ H => g.toCLM x) (IsIso.hom_inv_id f), surjective_toCLM f⟩

section Moved

variable {A B A' B' P Q : FiniteNet} {D E F : Defect A B} {D' E' F' : Defect A' B'}
  {D'' E'' F'' : Defect P Q} (O : Operations) {H : DefectSector D E} {H' : DefectSector D' E'}
  {K : DefectSector E F} {K' : DefectSector E' F'} {H'' : DefectSector D'' E''}
  {K'' : DefectSector E'' F''}
  (f : SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩ ⟶ ⟨P, Q, D'', E'', H''⟩)
  {U₁ : H''.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space}
  (hU₁ : ∀ x, U₁ (f.toCLM x) = SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩ x)
  {w₀ : (O.standard E'').space ≃ₗᵢ[ℂ] HilbertTensor (O.standard E).space (O.standard E').space}
  (hw₀ : ∀ W, IsCanonicalUnitary (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)
      (O.standard E'') ((lowerFunctor.map f).iso.hom standard) W →
    ∀ v, w₀ (W v) = O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v)

include hU₁ hw₀

/-- A tensor product of bounded vectors, read through moved identifications, is a bounded
vector. -/
theorem exists_boundedVector_moved (ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule)
    (ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule) :
    ∃ ξ : (O.standard E'').boundedVectors H''.sector.toBimodule,
      ∀ z, U₁ (ξ.1 z) = map ξ₁.1 ξ₂.1 (w₀ z) := by
  have h := SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  obtain ⟨η, hη⟩ := exists_tensor_boundedVector
    ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).bijective standard)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).isTensorSplit
    (X := (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector.sector.toBimodule)
    (X₁ := H.sector.toBimodule) (X₂ := H'.sector.toBimodule)
    (U := SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (fun _ _ hz v => h.right_leftFactor hz v) (fun _ _ hz v => h.right_rightFactor hz v) ξ₁ ξ₂
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary
    (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect) (O.standard E'') _
    ((lowerFunctor.map f).iso.bijective standard)
  obtain ⟨ξ, hξ⟩ := exists_boundedVector_over ((lowerFunctor.map f).iso.bijective standard)
    hW.right (f := f.toCLM) (X' := H''.sector.toBimodule) (fun y => f.comm_right y) η
  refine ⟨ξ, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := W.surjective z
  exact ((congrArg U₁ (hξ z)).trans (hU₁ _)).trans
    ((hη z).trans (congrArg (map ξ₁.1 ξ₂.1) (hw₀ W hW z).symm))

/-- **An operator that undoes a vertical composite of isomorphisms and then splits is an
interchange** for the moved identifications. -/
theorem splitVert_moved (hf : IsIso f)
    (g : SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩ ⟶ ⟨P, Q, E'', F'', K''⟩)
    (hfg : lowerFunctor.map f = upperFunctor.map g)
    {U₂ : K''.sector.space ≃ₗᵢ[ℂ] HilbertTensor K.sector.space K'.sector.space}
    (hU₂ : ∀ x, U₂ (g.toCLM x) = SectorObj.space ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩ x)
    {m : (O.tensorVertObj H K H' K').sector.sector.space →L[ℂ] (O.vertical H'' K'').sector.space}
    (hv : O.IsVerticalValue f g m)
    {S : (O.tensorVertObj H K H' K').sector.sector.space →L[ℂ]
      (SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩
        ⟨A', B', D', F', O.vertical H' K'⟩).sector.sector.space}
    (hs : O.IsVerticalSplit H K H' K' S)
    {T : (O.vertical H'' K'').sector.space →L[ℂ]
      (SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩
        ⟨A', B', D', F', O.vertical H' K'⟩).sector.sector.space}
    (hT : ∀ x, T (m x) = S x)
    (ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule)
    (ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule)
    (ξ : (O.standard E'').boundedVectors H''.sector.toBimodule) (η₁ : K.sector.space)
    (η₂ : K'.sector.space) (hξ : ∀ v, U₁ (ξ.1 v) = map ξ₁.1 ξ₂.1 (w₀ v)) :
    SectorObj.space ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩
        (T ((O.verticalFusion H'' K'').iso
          ((O.verticalFusion H'' K'').product.tmul ξ (U₂.symm (tensorVector η₁ η₂))))) =
      tensorVector ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ₁ η₁))
        ((O.verticalFusion H' K').iso ((O.verticalFusion H' K').product.tmul ξ₂ η₂)) := by
  have hσ : g.upper.hom standard = (lowerFunctor.map f).iso.hom standard :=
    (congrArg (fun q : DefectHom _ _ => q.iso.hom standard) hfg).symm
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary
    (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect) (O.standard E'') _
    ((lowerFunctor.map f).iso.bijective standard)
  obtain ⟨ξ₀, hξ₀⟩ := exists_boundedVector_comap
    (X := (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector.sector.toBimodule)
    (X' := H''.sector.toBimodule) hW.right (f := f.toCLM) (SectorObj.bijective_toCLM f)
    (fun y => f.comm_right y) ξ
  have hξ' : ∀ v, SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩ (ξ₀.1 v) =
      map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v) := fun v =>
    ((hU₁ _).symm.trans (congrArg U₁ (hξ₀ v).symm)).trans
      ((hξ (W v)).trans (congrArg (map ξ₁.1 ξ₂.1) (hw₀ W hW v)))
  let η := (SectorObj.space ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).symm (tensorVector η₁ η₂)
  have hη : g.toCLM η = U₂.symm (tensorVector η₁ η₂) :=
    U₂.injective (((hU₂ η).trans (LinearIsometryEquiv.apply_symm_apply _ _)).trans
      (U₂.apply_symm_apply _).symm)
  have hx := (O.verticalValue_apply hv (W := W) (hσ.symm ▸ hW) ξ₀ ξ hξ₀ η).trans
    (congrArg (fun z => (O.verticalFusion H'' K'').iso
      ((O.verticalFusion H'' K'').product.tmul ξ z)) hη)
  have hy := O.verticalSplit_apply hs hξ' η₁ η₂
  refine (congrArg (fun z => SectorObj.space ⟨A, B, D, F, O.vertical H K⟩
    ⟨A', B', D', F', O.vertical H' K'⟩ (T z)) hx.symm).trans ?_
  refine (congrArg (SectorObj.space ⟨A, B, D, F, O.vertical H K⟩
    ⟨A', B', D', F', O.vertical H' K'⟩) ((hT ((O.verticalFusion
      (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
      (SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).sector).iso
        ((O.verticalFusion (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
          (SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).sector).product.tmul
            ξ₀ η))).trans hy)).trans ?_
  exact LinearIsometryEquiv.apply_symm_apply _ _

end Moved

namespace Operations

variable (O : Operations)

/-- The comparison of a left whisker with tensor products is a unitary. -/
theorem exists_splitWhiskerLeftEquiv (M : O.MiddleSplitting) {H H' : SectorObj} {Y Y' : DefectObj}
    (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    ∃ u : (O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
          (tensor_leftWhiskerable e e')).sector.sector.space ≃ₗᵢ[ℂ]
        (SectorObj.tensor (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')).sector.sector.space,
      ∀ x, u x = (O.splitWhiskerLeft M e e').toCLM x := by
  have hU := O.isTensor_vacuumTensorSpace Y Y'
  have hw := M.isTensorSplit Y.tgt Y'.tgt
  obtain ⟨u, hu⟩ := exists_unitary_isHorizontalInterchange hU (isTensor_castSectorSpace e e') hw
    (SectorObj.space (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e'))
    (O.leftFusion Y.defect (castSector e)) (O.leftFusion Y'.defect (castSector e'))
    (O.leftFusion (DefectObj.tensor Y Y').defect (castSector (tensor_leftWhiskerable e e')))
  exact ⟨u, fun x => DFunLike.congr_fun
    (hu.eq hU hw (O.isLeftWhiskerSplit_splitWhiskerLeft M e e')) x⟩

end Operations

namespace Choices

variable (C : Choices)

/-- The comparison of a left whisker over an identity is an isomorphism. -/
theorem isIso_whiskerIdentitySplit (H H' : SectorObj) :
    IsIso (C.whiskerIdentitySplit H H') := by
  let X := DefectObj.tensor (identityFunctor.obj H.src) (identityFunctor.obj H'.src)
  let Z := identityFunctor.obj (H.src.tensor H'.src)
  let ι := identityComparison H.src H'.src
  let T := SectorObj.tensor H H'
  have e : X.tgt = T.src := Operations.tensor_leftWhiskerable rfl rfl
  have h₀ : DefectObj.tgtFunctor.map ι = 𝟙 _ := tgt_identityComparison _ _
  have h₁ : DefectHom.tgt (inv ι) = NetIso.id _ := by
    refine ((Category.comp_id _).symm.trans (congrArg (DefectObj.tgtFunctor.map (inv ι) ≫ ·)
      h₀.symm)).trans ?_
    exact ((DefectObj.tgtFunctor.map_comp _ _).symm.trans
      (congrArg DefectObj.tgtFunctor.map (IsIso.inv_hom_id ι))).trans
      (DefectObj.tgtFunctor.map_id _)
  have w' : (inv ι).tgt ≫ eqToHom e = eqToHom (rfl : Z.tgt = T.src) ≫ SectorHom.src (𝟙 T) :=
    comp_eqToHom_of_id h₁ rfl
  refine ⟨⟨C.op.whiskerLeftMap (Y := Z) (Y' := X) rfl e (inv ι) (𝟙 T) w', ?_, ?_⟩⟩
  · refine (C.op.whiskerLeftMap_comp (Y := X) (Y' := Z) (Y'' := X) e rfl e ι (𝟙 T) (inv ι) (𝟙 T)
      (comp_eqToHom_of_id (tgt_identityComparison _ _) rfl) w' ?_).symm.trans ?_
    · rw [IsIso.hom_inv_id, Category.id_comp]
      exact comp_eqToHom_of_id rfl rfl
    · simp only [IsIso.hom_inv_id, Category.id_comp]
      exact C.op.whiskerLeftMap_id e _
  · refine (C.op.whiskerLeftMap_comp (Y := Z) (Y' := X) (Y'' := Z) rfl e rfl (inv ι) (𝟙 T) ι (𝟙 T)
      w' (comp_eqToHom_of_id (tgt_identityComparison _ _) rfl) ?_).symm.trans ?_
    · rw [IsIso.inv_hom_id, Category.id_comp]
      exact comp_eqToHom_of_id rfl rfl
    · simp only [IsIso.inv_hom_id, Category.id_comp]
      exact C.op.whiskerLeftMap_id (Y := Z) rfl _

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- The comparison of a left whisker over an identity is an isometry. -/
theorem norm_whiskerIdentitySplit (H H' : SectorObj) (x) :
    ‖(C.whiskerIdentitySplit H H').toCLM x‖ = ‖x‖ := by
  let X := DefectObj.tensor (identityFunctor.obj H.src) (identityFunctor.obj H'.src)
  let Z := identityFunctor.obj (H.src.tensor H'.src)
  let ι := identityComparison H.src H'.src
  let T := SectorObj.tensor H H'
  have e : X.tgt = T.src := Operations.tensor_leftWhiskerable rfl rfl
  have w : ι.tgt ≫ eqToHom (rfl : Z.tgt = T.src) = eqToHom e ≫ SectorHom.src (𝟙 T) :=
    comp_eqToHom_of_id (tgt_identityComparison _ _) rfl
  obtain ⟨W, hT⟩ := C.op.isConnesFusionMap_whiskerLeftMap (Y := X) (Y₂ := Z) e rfl ι (𝟙 T) w
  obtain ⟨Wι, u, -, hu, -⟩ := C.op.exists_vacuumEquiv ι
  have hc : (castSectorHom e rfl ι.tgt (𝟙 T) w).toCLM = ContinuousLinearMap.id ℂ _ :=
    congrArg SectorHom.toCLM (castSectorHom_eq_self (H := T) (H' := T) ι.tgt _ w)
  obtain ⟨r, rfl⟩ := (C.op.leftFusion X.defect (castSector e)).iso.surjective x
  refine (((C.op.leftFusion Z.defect (castSector (rfl : Z.tgt = T.src))).iso.symm.norm_map
    _).symm.trans ?_).trans ((C.op.leftFusion X.defect (castSector e)).iso.norm_map r).symm
  refine IsFusedOperator.norm_apply (fun a b => ?_) (fun a b => ?_) hT r
  · exact (congrArg₂ (inner ℂ) (hu a).symm (hu b).symm).trans (u.inner_map_map a b)
  · exact congrArg₂ (inner ℂ) (DFunLike.congr_fun hc a) (DFunLike.congr_fun hc b)

/-- **The left whisker with the identity of a tensor product of nets is, through a unitary, the
tensor product of the whiskers.** -/
theorem exists_whiskerIdentityTensor (H H' : SectorObj) :
    ∃ V : (C.op.whiskerLeftObj (identityFunctor.obj (H.src.tensor H'.src))
          (SectorObj.tensor H H') rfl).sector.sector.space ≃ₗᵢ[ℂ]
        (SectorObj.tensor (C.op.whiskerLeftObj (identityFunctor.obj H.src) H rfl)
          (C.op.whiskerLeftObj (identityFunctor.obj H'.src) H' rfl)).sector.sector.space,
      ∀ x, V ((C.whiskerIdentitySplit H H').toCLM x) =
        (C.op.splitWhiskerLeft C.middleSplitting (Y := identityFunctor.obj H.src)
          (Y' := identityFunctor.obj H'.src) (H := H) (H' := H') rfl rfl).toCLM x := by
  have := C.isIso_whiskerIdentitySplit H H'
  let k := LinearIsometryEquiv.ofSurjective
    ⟨(C.whiskerIdentitySplit H H').toCLM.toLinearMap, C.norm_whiskerIdentitySplit H H'⟩
    (SectorObj.surjective_toCLM (C.whiskerIdentitySplit H H'))
  obtain ⟨u, hu⟩ := C.op.exists_splitWhiskerLeftEquiv C.middleSplitting
    (Y := identityFunctor.obj H.src) (Y' := identityFunctor.obj H'.src) (H := H) (H' := H') rfl rfl
  exact ⟨k.symm.trans u, fun x => (congrArg u (k.symm_apply_apply x)).trans (hu x)⟩

end Choices

end FieldTheoryResults.ConformalNets

end
