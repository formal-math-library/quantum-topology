/-
The unitors of vertical composition and tensor products of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.Basic
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VerticalInterchange

/-!
# The unitors of vertical composition are monoidal

An interchange of vertical composition with tensor products, followed by the tensor product of
two unitors, is the unitor of the tensor product taken after the comparison of vacuum sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsBottomUnit.tensor`: the lower unitor.
* `FieldTheoryResults.ConformalNets.Operations.IsTopUnit.tensor`: the upper unitor.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)
open BiInterval (standard)

/-- A tensor product of maps that factor through operators is the tensor product of the factors
after the amplifications. -/
theorem map_apply_amp {H K H' K' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    {p a : H →L[ℂ] H'} {q b : K →L[ℂ] K'} {x : H →L[ℂ] H} {y : K →L[ℂ] K}
    (hp : ∀ v, p v = a (x v)) (hq : ∀ v, q v = b (y v)) (t : HilbertTensor H K) :
    map p q t = map a b (leftAmp x (rightAmp y t)) := by
  have h : map p q = map a b ∘L leftAmp x ∘L rightAmp y := HilbertTensor.ext fun u v => by
    simp [hp, hq]
  exact DFunLike.congr_fun h t

namespace Operations

variable {O : Operations} {A B A' B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
  {H : DefectSector D E} {H' : DefectSector D' E'}

/-- **The lower unitor is monoidal.** -/
theorem IsBottomUnit.tensor {e e' e''} (he : O.IsBottomUnit H e) (he' : O.IsBottomUnit H' e')
    (he'' : O.IsBottomUnit (tensorSector H H') e'')
    {Θ : (⟨_, _, _, _, O.vertical (tensorSector H H')
          (tensorSector (O.vacuum E) (O.vacuum E'))⟩ : SectorObj) ⟶
        SectorObj.tensor ⟨A, B, D, E, O.vertical H (O.vacuum E)⟩
          ⟨A', B', D', E', O.vertical H' (O.vacuum E')⟩}
    (hu : upperFunctor.map Θ = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (hl : lowerFunctor.map Θ = 𝟙 (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩))
    (hΘ : IsVerticalInterchange (O.verticalFusion H (O.vacuum E))
      (O.verticalFusion H' (O.vacuum E'))
      (O.verticalFusion (tensorSector H H') (tensorSector (O.vacuum E) (O.vacuum E')))
      (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩) (tensorSpace H H')
      (tensorSpace (O.vacuum E) (O.vacuum E'))
      (tensorSpace (O.vertical H (O.vacuum E)) (O.vertical H' (O.vacuum E'))) Θ.toCLM)
    {k : (⟨_, _, _, _, O.vertical (tensorSector H H')
          (tensorSector (O.vacuum E) (O.vacuum E'))⟩ : SectorObj) ⟶
        ⟨_, _, _, _, O.vertical (tensorSector H H') (O.vacuum (tensorDefect E E'))⟩}
    (hku : upperFunctor.map k = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (hkl : lowerFunctor.map k = 𝟙 (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩))
    (hk : O.IsVerticalValue (SectorHom.id ⟨_, _, _, _, tensorSector H H'⟩)
      (O.vacuumComparison ⟨A, B, E⟩ ⟨A', B', E'⟩) k.toCLM) :
    Θ ≫ SectorObj.tensorMap e.hom e'.hom = k ≫ e''.hom := by
  refine SectorObj.hom_ext ?_ ?_ (ext_verticalFusion_tensor
    (SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩)
    (U₂ := tensorSpace (O.vacuum E) (O.vacuum E'))
    (O.verticalFusion _ _) fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_)
  · exact ((upperFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hu
      ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap he.1 he'.1).trans
        (DefectObj.tensorMap_id _ _))))).trans ((Category.comp_id _).trans
      ((upperFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hku he''.1).trans
        (Category.comp_id _))).symm)
  · exact ((lowerFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hl
      ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap he.2.1 he'.2.1).trans
        (DefectObj.tensorMap_id _ _))))).trans ((Category.comp_id _).trans
      ((lowerFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hkl he''.2.1).trans
        (Category.comp_id _))).symm)
  obtain ⟨v₁, rfl⟩ := (O.vacuumIso E).surjective η₁
  obtain ⟨v₂, rfl⟩ := (O.vacuumIso E').surjective η₂
  show (SectorObj.tensorMap e.hom e'.hom).toCLM (Θ.toCLM _) =
    SectorHom.toCLM e''.hom (k.toCLM _)
  have hl' := (LinearIsometryEquiv.eq_symm_apply _).2
    (hΘ ξ₁ ξ₂ ξ (O.vacuumIso E v₁) (O.vacuumIso E' v₂) hξ)
  have hr := IsVerticalValue.apply (K := tensorSector (O.vacuum E) (O.vacuum E'))
    (K' := O.vacuum (tensorDefect E E')) (O.upper_vacuumComparison ⟨A, B, E⟩ ⟨A', B', E'⟩) hk ξ ξ
    ((tensorSpace (O.vacuum E) (O.vacuum E')).symm
      (tensorVector (O.vacuumIso E v₁) (O.vacuumIso E' v₂))) fun _ => rfl
  have hv : (O.vacuumComparison ⟨A, B, E⟩ ⟨A', B', E'⟩).toCLM
      ((tensorSpace (O.vacuum E) (O.vacuum E')).symm
        (tensorVector (O.vacuumIso E v₁) (O.vacuumIso E' v₂))) =
      O.vacuumIso (tensorDefect E E')
        ((O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).symm (tensorVector v₁ v₂)) :=
    O.vacuumComparison_apply (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) v₁ v₂
  have hm := ((hξ ((O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).symm (tensorVector v₁ v₂))).trans
    (congrArg (map ξ₁.1 ξ₂.1) (LinearIsometryEquiv.apply_symm_apply _ _))).trans
      (map_tensorVector _ _ _ _)
  refine ((congrArg _ hl').trans ((SectorObj.tensorMap_apply e.hom e'.hom _ _).trans
    ((congrArg₂ (fun s t => (tensorSpace H H').symm (tensorVector s t))
      (he.2.2.map_tmul ξ₁ v₁) (he'.2.2.map_tmul ξ₂ v₂)).trans
        ((LinearIsometryEquiv.symm_apply_eq _).2 hm.symm)))).trans
    (((congrArg (SectorHom.toCLM e''.hom) hr).trans
      ((congrArg (fun z => SectorHom.toCLM e''.hom ((O.verticalFusion _ _).iso
        ((O.verticalFusion _ _).product.tmul ξ z))) hv).trans (he''.2.2.map_tmul ξ _))).symm)

/-- The tensor product of two vectors of vacuum sectors, compared with the vacuum sector of the
tensor product of the defects. -/
theorem vacuumComparison_map (X Y : DefectObj)
    (t : HilbertTensor (O.standard X.defect).space (O.standard Y.defect).space) :
    (O.vacuumComparison X Y).toCLM
        ((SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)).symm
          (map (O.vacuumIso X.defect : (O.standard X.defect).space →L[ℂ]
              (O.vacuum X.defect).sector.space)
            (O.vacuumIso Y.defect : (O.standard Y.defect).space →L[ℂ]
              (O.vacuum Y.defect).sector.space) t)) =
      O.vacuumIso (DefectObj.tensor X Y).defect ((O.tensorStandardIso X Y).symm t) := by
  have h : (O.vacuumComparison X Y).toCLM ∘L
      (SectorObj.space (O.vacuumFunctor.obj X)
          (O.vacuumFunctor.obj Y)).symm.toLinearIsometry.toContinuousLinearMap ∘L
        map (O.vacuumIso X.defect : (O.standard X.defect).space →L[ℂ]
            (O.vacuum X.defect).sector.space)
          (O.vacuumIso Y.defect : (O.standard Y.defect).space →L[ℂ]
            (O.vacuum Y.defect).sector.space) =
      (O.vacuumIso (DefectObj.tensor X Y).defect).toLinearIsometry.toContinuousLinearMap ∘L
        (O.tensorStandardIso X Y).symm.toLinearIsometry.toContinuousLinearMap :=
    HilbertTensor.ext fun a b => (congrArg (fun z => (O.vacuumComparison X Y).toCLM
      ((SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)).symm z))
        (map_tensorVector _ _ a b)).trans (O.vacuumComparison_apply (X := X) (Y := Y) a b)
  exact DFunLike.congr_fun h t

/-- **The upper unitor is monoidal.** -/
theorem IsTopUnit.tensor {e e' e''} (he : O.IsTopUnit H e) (he' : O.IsTopUnit H' e')
    (he'' : O.IsTopUnit (tensorSector H H') e'')
    {Θ : (⟨_, _, _, _, O.vertical (tensorSector (O.vacuum D) (O.vacuum D'))
          (tensorSector H H')⟩ : SectorObj) ⟶
        SectorObj.tensor ⟨A, B, D, E, O.vertical (O.vacuum D) H⟩
          ⟨A', B', D', E', O.vertical (O.vacuum D') H'⟩}
    (hu : upperFunctor.map Θ = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (hl : lowerFunctor.map Θ = 𝟙 (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩))
    (hΘ : IsVerticalInterchange (O.verticalFusion (O.vacuum D) H)
      (O.verticalFusion (O.vacuum D') H')
      (O.verticalFusion (tensorSector (O.vacuum D) (O.vacuum D')) (tensorSector H H'))
      (O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩) (tensorSpace (O.vacuum D) (O.vacuum D'))
      (tensorSpace H H')
      (tensorSpace (O.vertical (O.vacuum D) H) (O.vertical (O.vacuum D') H')) Θ.toCLM)
    {k : (⟨_, _, _, _, O.vertical (tensorSector (O.vacuum D) (O.vacuum D'))
          (tensorSector H H')⟩ : SectorObj) ⟶
        ⟨_, _, _, _, O.vertical (O.vacuum (tensorDefect D D')) (tensorSector H H')⟩}
    (hku : upperFunctor.map k = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (hkl : lowerFunctor.map k = 𝟙 (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩))
    (hk : O.IsVerticalValue (O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (SectorHom.id ⟨_, _, _, _, tensorSector H H'⟩) k.toCLM) :
    Θ ≫ SectorObj.tensorMap e.hom e'.hom = k ≫ e''.hom := by
  refine SectorObj.hom_ext ?_ ?_ (ext_verticalFusion_tensor
    (SectorObj.isTensor ⟨A, B, D, D, O.vacuum D⟩ ⟨A', B', D', D', O.vacuum D'⟩)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩)
    (U₂ := tensorSpace H H')
    (O.verticalFusion _ _) fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_)
  · exact ((upperFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hu
      ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap he.1 he'.1).trans
        (DefectObj.tensorMap_id _ _))))).trans ((Category.comp_id _).trans
      ((upperFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hku he''.1).trans
        (Category.comp_id _))).symm)
  · exact ((lowerFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hl
      ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap he.2.1 he'.2.1).trans
        (DefectObj.tensorMap_id _ _))))).trans ((Category.comp_id _).trans
      ((lowerFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hkl he''.2.1).trans
        (Category.comp_id _))).symm)
  obtain ⟨n₁, hn₁⟩ := exists_vacuum_coord ξ₁
  obtain ⟨n₂, hn₂⟩ := exists_vacuum_coord ξ₂
  obtain ⟨zL, hzL⟩ :=
    ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).bijective BiInterval.standard).2
      (leftFactor _ n₁)
  obtain ⟨zR, hzR⟩ :=
    ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).bijective BiInterval.standard).2
      (rightFactor _ n₂)
  let w := O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩
  obtain ⟨ξ', hc⟩ := exists_boundedVector (O := O)
    (L := tensorSector (O.vacuum D) (O.vacuum D')) (L' := O.vacuum (tensorDefect D D'))
    (O.lower_vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩) ξ
  have hrep : ∀ v, map ξ₁.1 ξ₂.1 (w v) =
      map (O.vacuumIso D : (O.standard D).space →L[ℂ] (O.vacuum D).sector.space)
        (O.vacuumIso D' : (O.standard D').space →L[ℂ] (O.vacuum D').sector.space)
        (w ((O.standard (tensorDefect D D')).rep (zL * zR) v)) := fun v => by
    have h₁ := ((O.isTensorStandard_tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩).1 zL n₁ hzL).1
    have h₂ := ((O.isTensorStandard_tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩).2.1 zR n₂ hzR).1
    have hm : (O.standard (tensorDefect D D')).rep (zL * zR) v =
        (O.standard (tensorDefect D D')).rep zL ((O.standard (tensorDefect D D')).rep zR v) :=
      DFunLike.congr_fun (map_mul (O.standard (tensorDefect D D')).rep zL zR) v
    have hw := ((congrArg w hm).trans (h₁ _)).trans (congrArg (leftAmp _) (h₂ v))
    refine Eq.trans ?_ (congrArg _ hw).symm
    exact map_apply_amp hn₁ hn₂ (w v)
  have hξ' : ∀ v, ξ'.1 v = O.vacuumIso (tensorDefect D D')
      ((O.standard (tensorDefect D D')).rep (zL * zR) v) := fun v => by
    have hv : ξ.1 v = (tensorSpace (O.vacuum D) (O.vacuum D')).symm
        (map (O.vacuumIso D : (O.standard D).space →L[ℂ] (O.vacuum D).sector.space)
          (O.vacuumIso D' : (O.standard D').space →L[ℂ] (O.vacuum D').sector.space)
          (w ((O.standard (tensorDefect D D')).rep (zL * zR) v))) :=
      (LinearIsometryEquiv.eq_symm_apply (tensorSpace (O.vacuum D) (O.vacuum D'))).2
        ((hξ v).trans (hrep v))
    exact (hc v).trans ((congrArg (⇑(O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩).toCLM)
      hv).trans ((vacuumComparison_map ⟨A, B, D⟩ ⟨A', B', D'⟩ _).trans
        (congrArg (O.vacuumIso (tensorDefect D D')) (w.symm_apply_apply _))))
  show (SectorObj.tensorMap e.hom e'.hom).toCLM (Θ.toCLM _) =
    SectorHom.toCLM e''.hom (k.toCLM _)
  have hl' := (LinearIsometryEquiv.eq_symm_apply _).2 (hΘ ξ₁ ξ₂ ξ η₁ η₂ hξ)
  have hr := IsVerticalValue.apply (H := tensorSector (O.vacuum D) (O.vacuum D'))
    (H' := O.vacuum (tensorDefect D D')) (K := tensorSector H H') (K' := tensorSector H H')
    (g := SectorHom.id ⟨_, _, _, _, tensorSector H H'⟩) (upperFunctor.map_id _) hk ξ ξ'
    ((tensorSpace H H').symm (tensorVector η₁ η₂)) hc
  have hL : tensorSpace H H' ((tensorSector H H').sector.toBimodule.left (zL * zR)
      ((tensorSpace H H').symm (tensorVector η₁ η₂))) =
      tensorVector (H.sector.toBimodule.left n₁ η₁) (H'.sector.toBimodule.left n₂ η₂) := by
    have ht := SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
    have hm : (tensorSector H H').sector.toBimodule.left (zL * zR)
        ((tensorSpace H H').symm (tensorVector η₁ η₂)) =
        (tensorSector H H').sector.toBimodule.left zL
          ((tensorSector H H').sector.toBimodule.left zR
            ((tensorSpace H H').symm (tensorVector η₁ η₂))) :=
      DFunLike.congr_fun (map_mul (tensorSector H H').sector.toBimodule.left zL zR) _
    have h₁ : ∀ v, tensorSpace H H' ((tensorSector H H').sector.toBimodule.left zL v) =
        leftAmp (H.sector.toBimodule.left n₁) (tensorSpace H H' v) :=
      fun v => ht.left_leftFactor hzL v
    have h₂ : ∀ v, tensorSpace H H' ((tensorSector H H').sector.toBimodule.left zR v) =
        rightAmp (H'.sector.toBimodule.left n₂) (tensorSpace H H' v) :=
      fun v => ht.left_rightFactor hzR v
    exact ((congrArg (tensorSpace H H') hm).trans (h₁ _)).trans ((congrArg
      (leftAmp (H.sector.toBimodule.left n₁)) (((h₂ _).trans (congrArg
        (rightAmp (H'.sector.toBimodule.left n₂))
          ((tensorSpace H H').apply_symm_apply (tensorVector η₁ η₂)))).trans
        (rightAmp_tensorVector (H := H.sector.toBimodule.space)
          (H'.sector.toBimodule.left n₂) η₁ η₂))).trans
      (leftAmp_tensorVector (H := H.sector.toBimodule.space)
        (K := H'.sector.toBimodule.space) _ _ _))
  refine ((congrArg _ hl').trans ((SectorObj.tensorMap_apply e.hom e'.hom _ _).trans
    ((congrArg₂ (fun s t => (tensorSpace H H').symm (tensorVector s t))
      (he.2.2.map_tmul ξ₁ n₁ η₁ hn₁) (he'.2.2.map_tmul ξ₂ n₂ η₂ hn₂)).trans
        ((LinearIsometryEquiv.symm_apply_eq _).2 hL.symm)))).trans
    (((congrArg (SectorHom.toCLM e''.hom) hr).trans (he''.2.2.map_tmul ξ' (zL * zR) _ hξ')).symm)

end Operations

end FieldTheoryResults.ConformalNets
