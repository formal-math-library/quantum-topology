/-
The associator of vertical composition and tensor products of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.Basic
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VerticalInterchange

/-!
# The associator of vertical composition is monoidal

On either bracket two interchanges of vertical composition with tensor products compare the
composite of tensor products with the tensor product of composites. They intertwine the associator
of tensor products with the tensor product of the associators.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.ext_tensor_triples`: tensor products of composites of three
  sectors are spanned by tensor products of elementary triples.
* `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso.tensor`: the associator is monoidal.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)
open BiInterval (standard)

namespace Operations

variable {O : Operations} {A B A' B' : FiniteNet} {D E F G : Defect A B}
  {D' E' F' G' : Defect A' B'} {H : DefectSector D E} {K : DefectSector E F}
  {L : DefectSector F G} {H' : DefectSector D' E'} {K' : DefectSector E' F'}
  {L' : DefectSector F' G'}

/-- Operators out of a tensor product of two composites of three sectors agree as soon as they
agree on the tensor products of two elementary triples. -/
theorem ext_tensor_triples {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S T : (tensorSector (O.vertical (O.vertical H K) L)
      (O.vertical (O.vertical H' K') L')).sector.space →L[ℂ] X}
    (h : ∀ (ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule)
      (η₁ : (O.standard F).boundedVectors K.sector.toBimodule)
      (θ₁ : (O.standard F).boundedVectors (O.vertical H K).sector.toBimodule) ζ₁
      (ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule)
      (η₂ : (O.standard F').boundedVectors K'.sector.toBimodule)
      (θ₂ : (O.standard F').boundedVectors (O.vertical H' K').sector.toBimodule) ζ₂,
      (∀ v, θ₁.1 v =
        (O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ₁ (η₁.1 v))) →
      (∀ v, θ₂.1 v =
        (O.verticalFusion H' K').iso ((O.verticalFusion H' K').product.tmul ξ₂ (η₂.1 v))) →
      S ((tensorSpace (O.vertical (O.vertical H K) L) (O.vertical (O.vertical H' K') L')).symm
          (tensorVector
            ((O.verticalFusion (O.vertical H K) L).iso
              ((O.verticalFusion (O.vertical H K) L).product.tmul θ₁ ζ₁))
            ((O.verticalFusion (O.vertical H' K') L').iso
              ((O.verticalFusion (O.vertical H' K') L').product.tmul θ₂ ζ₂)))) =
        T ((tensorSpace (O.vertical (O.vertical H K) L) (O.vertical (O.vertical H' K') L')).symm
          (tensorVector
            ((O.verticalFusion (O.vertical H K) L).iso
              ((O.verticalFusion (O.vertical H K) L).product.tmul θ₁ ζ₁))
            ((O.verticalFusion (O.vertical H' K') L').iso
              ((O.verticalFusion (O.vertical H' K') L').product.tmul θ₂ ζ₂))))) : S = T := by
  let u := (tensorSpace (O.vertical (O.vertical H K) L)
    (O.vertical (O.vertical H' K') L')).symm.toLinearIsometry.toContinuousLinearMap
  refine SectorObj.operator_ext
    (tensorSpace (O.vertical (O.vertical H K) L) (O.vertical (O.vertical H' K') L')) fun s t => ?_
  refine DFunLike.congr_fun (eq_of_triples (S := S ∘L u ∘L tensorCLM s)
    (T := T ∘L u ∘L tensorCLM s) fun ξ₂ η₂ θ₂ ζ₂ hθ₂ => ?_) t
  exact DFunLike.congr_fun (eq_of_triples
    (S := S ∘L u ∘L tensorCLM.flip ((O.verticalFusion (O.vertical H' K') L').iso
      ((O.verticalFusion (O.vertical H' K') L').product.tmul θ₂ ζ₂)))
    (T := T ∘L u ∘L tensorCLM.flip ((O.verticalFusion (O.vertical H' K') L').iso
      ((O.verticalFusion (O.vertical H' K') L').product.tmul θ₂ ζ₂)))
    fun ξ₁ η₁ θ₁ ζ₁ hθ₁ => h ξ₁ η₁ θ₁ ζ₁ ξ₂ η₂ θ₂ ζ₂ hθ₁ hθ₂) s

/-- An interchange carries the pair of two tensor products of bounded vectors to the tensor
product of the two pairs. -/
theorem exists_tensorPair
    {Θ : (⟨_, _, _, _, O.vertical (tensorSector H H') (tensorSector K K')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩}
    (hl : lowerFunctor.map Θ = 𝟙 (DefectObj.tensor ⟨A, B, F⟩ ⟨A', B', F'⟩))
    (hΘ : IsVerticalInterchange (O.verticalFusion H K) (O.verticalFusion H' K')
      (O.verticalFusion (tensorSector H H') (tensorSector K K'))
      (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩) (tensorSpace H H') (tensorSpace K K')
      (tensorSpace (O.vertical H K) (O.vertical H' K')) Θ.toCLM)
    {ξ : (O.standard (tensorDefect E E')).boundedVectors (tensorSector H H').sector.toBimodule}
    {ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule}
    {ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule}
    {η : (O.standard (tensorDefect F F')).boundedVectors (tensorSector K K').sector.toBimodule}
    {η₁ : (O.standard F).boundedVectors K.sector.toBimodule}
    {η₂ : (O.standard F').boundedVectors K'.sector.toBimodule}
    {θ₁ : (O.standard F).boundedVectors (O.vertical H K).sector.toBimodule}
    {θ₂ : (O.standard F').boundedVectors (O.vertical H' K').sector.toBimodule}
    (hξ : ∀ v, tensorSpace H H' (ξ.1 v) =
      map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v))
    (hη : ∀ v, tensorSpace K K' (η.1 v) =
      map η₁.1 η₂.1 (O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩ v))
    (hθ₁ : ∀ v, θ₁.1 v =
      (O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ₁ (η₁.1 v)))
    (hθ₂ : ∀ v, θ₂.1 v =
      (O.verticalFusion H' K').iso ((O.verticalFusion H' K').product.tmul ξ₂ (η₂.1 v))) :
    ∃ θ' : (O.standard (tensorDefect F F')).boundedVectors
        (tensorSector (O.vertical H K) (O.vertical H' K')).sector.toBimodule,
      (∀ v, θ'.1 v =
        Θ.toCLM ((O.verticalVector (tensorSector H H') (tensorSector K K') ξ η).1 v)) ∧
      ∀ v, tensorSpace (O.vertical H K) (O.vertical H' K') (θ'.1 v) =
        map θ₁.1 θ₂.1 (O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩ v) := by
  obtain ⟨θ', hc⟩ := exists_boundedVector (O := O)
    (L := O.vertical (tensorSector H H') (tensorSector K K'))
    (L' := tensorSector (O.vertical H K) (O.vertical H' K')) hl
    (O.verticalVector (tensorSector H H') (tensorSector K K') ξ η)
  refine ⟨θ', hc, DFunLike.congr_fun (SectorObj.operator_ext
    (O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩)
    (S := (tensorSpace (O.vertical H K)
      (O.vertical H' K')).toLinearIsometry.toContinuousLinearMap ∘L θ'.1)
    (T := map θ₁.1 θ₂.1 ∘L
      (O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩).toLinearIsometry.toContinuousLinearMap)
    fun a b => ?_)⟩
  let v := (O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩).symm (tensorVector a b)
  have hw : O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩ v = tensorVector a b :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have hv : η.1 v = (tensorSpace K K').symm (tensorVector (η₁.1 a) (η₂.1 b)) :=
    (LinearIsometryEquiv.eq_symm_apply (tensorSpace K K')).2
      ((hη v).trans ((congrArg (map η₁.1 η₂.1) hw).trans (map_tensorVector _ _ a b)))
  show tensorSpace (O.vertical H K) (O.vertical H' K') (θ'.1 v) =
    map θ₁.1 θ₂.1 (O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩ v)
  refine Eq.trans ?_ ((congrArg (map θ₁.1 θ₂.1) hw).trans
    ((map_tensorVector _ _ a b).trans (congrArg₂ tensorVector (hθ₁ a) (hθ₂ b)))).symm
  refine (congrArg (tensorSpace (O.vertical H K) (O.vertical H' K'))
    ((hc v).trans (congrArg (fun z => Θ.toCLM ((O.verticalFusion _ _).iso
      ((O.verticalFusion _ _).product.tmul ξ z))) hv))).trans ?_
  exact hΘ ξ₁ ξ₂ ξ (η₁.1 a) (η₂.1 b) hξ

/-- **The associator of vertical composition is monoidal.** -/
theorem IsAssociatorIso.tensor {a a' a''} (ha : O.IsAssociatorIso H K L a)
    (ha' : O.IsAssociatorIso H' K' L' a')
    (ha'' : O.IsAssociatorIso (tensorSector H H') (tensorSector K K') (tensorSector L L') a'')
    {Θ₁ : (⟨_, _, _, _, O.vertical (tensorSector H H') (tensorSector K K')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩}
    (hl₁ : lowerFunctor.map Θ₁ = 𝟙 (DefectObj.tensor ⟨A, B, F⟩ ⟨A', B', F'⟩))
    (hΘ₁ : IsVerticalInterchange (O.verticalFusion H K) (O.verticalFusion H' K')
      (O.verticalFusion (tensorSector H H') (tensorSector K K'))
      (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩) (tensorSpace H H') (tensorSpace K K')
      (tensorSpace (O.vertical H K) (O.vertical H' K')) Θ₁.toCLM)
    {Θ₂ : (⟨_, _, _, _, O.vertical (tensorSector (O.vertical H K) (O.vertical H' K'))
        (tensorSector L L')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, G, O.vertical (O.vertical H K) L⟩
        ⟨A', B', D', G', O.vertical (O.vertical H' K') L'⟩}
    (hu₂ : upperFunctor.map Θ₂ = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (hl₂ : lowerFunctor.map Θ₂ = 𝟙 (DefectObj.tensor ⟨A, B, G⟩ ⟨A', B', G'⟩))
    (hΘ₂ : IsVerticalInterchange (O.verticalFusion (O.vertical H K) L)
      (O.verticalFusion (O.vertical H' K') L')
      (O.verticalFusion (tensorSector (O.vertical H K) (O.vertical H' K')) (tensorSector L L'))
      (O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩)
      (tensorSpace (O.vertical H K) (O.vertical H' K')) (tensorSpace L L')
      (tensorSpace (O.vertical (O.vertical H K) L) (O.vertical (O.vertical H' K') L'))
      Θ₂.toCLM)
    {Θ₃ : (⟨_, _, _, _, O.vertical (tensorSector K K') (tensorSector L L')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, E, G, O.vertical K L⟩ ⟨A', B', E', G', O.vertical K' L'⟩}
    (hu₃ : upperFunctor.map Θ₃ = 𝟙 (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩))
    (hΘ₃ : IsVerticalInterchange (O.verticalFusion K L) (O.verticalFusion K' L')
      (O.verticalFusion (tensorSector K K') (tensorSector L L'))
      (O.tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩) (tensorSpace K K') (tensorSpace L L')
      (tensorSpace (O.vertical K L) (O.vertical K' L')) Θ₃.toCLM)
    {Θ₄ : (⟨_, _, _, _, O.vertical (tensorSector H H')
        (tensorSector (O.vertical K L) (O.vertical K' L'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, G, O.vertical H (O.vertical K L)⟩
        ⟨A', B', D', G', O.vertical H' (O.vertical K' L')⟩}
    (hu₄ : upperFunctor.map Θ₄ = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (hl₄ : lowerFunctor.map Θ₄ = 𝟙 (DefectObj.tensor ⟨A, B, G⟩ ⟨A', B', G'⟩))
    (hΘ₄ : IsVerticalInterchange (O.verticalFusion H (O.vertical K L))
      (O.verticalFusion H' (O.vertical K' L'))
      (O.verticalFusion (tensorSector H H') (tensorSector (O.vertical K L) (O.vertical K' L')))
      (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩) (tensorSpace H H')
      (tensorSpace (O.vertical K L) (O.vertical K' L'))
      (tensorSpace (O.vertical H (O.vertical K L)) (O.vertical H' (O.vertical K' L')))
      Θ₄.toCLM)
    {k₁ : (⟨_, _, _, _, O.vertical (O.vertical (tensorSector H H') (tensorSector K K'))
        (tensorSector L L')⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.vertical H K) (O.vertical H' K'))
        (tensorSector L L')⟩}
    (hi : IsIso (k₁ ≫ Θ₂))
    (hku₁ : upperFunctor.map k₁ = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (hkl₁ : lowerFunctor.map k₁ = 𝟙 (DefectObj.tensor ⟨A, B, G⟩ ⟨A', B', G'⟩))
    (hk₁ : O.IsVerticalValue Θ₁ (SectorHom.id ⟨_, _, _, _, tensorSector L L'⟩) k₁.toCLM)
    {k₂ : (⟨_, _, _, _, O.vertical (tensorSector H H')
        (O.vertical (tensorSector K K') (tensorSector L L'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector H H')
        (tensorSector (O.vertical K L) (O.vertical K' L'))⟩}
    (hku₂ : upperFunctor.map k₂ = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (hkl₂ : lowerFunctor.map k₂ = 𝟙 (DefectObj.tensor ⟨A, B, G⟩ ⟨A', B', G'⟩))
    (hk₂ : O.IsVerticalValue (SectorHom.id ⟨_, _, _, _, tensorSector H H'⟩) Θ₃ k₂.toCLM) :
    k₁ ≫ Θ₂ ≫ SectorObj.tensorMap a.hom a'.hom = a''.hom ≫ k₂ ≫ Θ₄ := by
  have := hi
  rw [← Category.assoc, ← IsIso.eq_inv_comp]
  refine SectorObj.hom_ext ?_ ?_ (ext_tensor_triples
    fun ξ₁ η₁ θ₁ ζ₁ ξ₂ η₂ θ₂ ζ₂ hθ₁ hθ₂ => ?_)
  · have hM : upperFunctor.map (k₁ ≫ Θ₂) = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩) :=
      (upperFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hku₁ hu₂).trans (Category.comp_id _))
    have hI : upperFunctor.map (inv (k₁ ≫ Θ₂)) = 𝟙 (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩) :=
      (Category.id_comp _).symm.trans ((congrArg (· ≫ upperFunctor.map (inv (k₁ ≫ Θ₂)))
          hM.symm).trans
        (((upperFunctor.map_comp _ _).symm.trans
          (congrArg upperFunctor.map (IsIso.hom_inv_id (k₁ ≫ Θ₂)))).trans (upperFunctor.map_id _)))
    refine ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap ha.1 ha'.1).trans
      (DefectObj.tensorMap_id _ _))).trans (Eq.symm ?_)
    refine (upperFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hI
      ((upperFunctor.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) ha''.1 ((upperFunctor.map_comp _ _).trans
        (congrArg₂ (· ≫ ·) hku₂ hu₄))))).trans ?_)
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))
  · have hM : lowerFunctor.map (k₁ ≫ Θ₂) = 𝟙 (DefectObj.tensor ⟨A, B, G⟩ ⟨A', B', G'⟩) :=
      (lowerFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hkl₁ hl₂).trans (Category.comp_id _))
    have hI : lowerFunctor.map (inv (k₁ ≫ Θ₂)) = 𝟙 (DefectObj.tensor ⟨A, B, G⟩ ⟨A', B', G'⟩) :=
      (Category.id_comp _).symm.trans ((congrArg (· ≫ lowerFunctor.map (inv (k₁ ≫ Θ₂)))
          hM.symm).trans
        (((lowerFunctor.map_comp _ _).symm.trans
          (congrArg lowerFunctor.map (IsIso.hom_inv_id (k₁ ≫ Θ₂)))).trans (lowerFunctor.map_id _)))
    refine ((SectorObj.lower_tensorMap _ _).trans
      ((congrArg₂ DefectObj.tensorMap ha.2.1 ha'.2.1).trans
      (DefectObj.tensorMap_id _ _))).trans (Eq.symm ?_)
    refine (lowerFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hI
      ((lowerFunctor.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) ha''.2.1 ((lowerFunctor.map_comp _ _).trans
        (congrArg₂ (· ≫ ·) hkl₂ hl₄))))).trans ?_)
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))
  obtain ⟨ξ, hξ⟩ := exists_tensor_boundedVector (X₁ := H.sector.toBimodule)
    (X₂ := H'.sector.toBimodule) (X := (tensorSector H H').sector.toBimodule)
    (U := tensorSpace H H')
    ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).bijective BiInterval.standard)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).isTensorSplit
    (fun _ _ hz v => (SectorObj.isTensor ⟨A, B, D, E, H⟩
      ⟨A', B', D', E', H'⟩).right_leftFactor hz v)
    (fun _ _ hz v => (SectorObj.isTensor ⟨A, B, D, E, H⟩
      ⟨A', B', D', E', H'⟩).right_rightFactor hz v) ξ₁ ξ₂
  obtain ⟨η, hη⟩ := exists_tensor_boundedVector (X₁ := K.sector.toBimodule)
    (X₂ := K'.sector.toBimodule) (X := (tensorSector K K').sector.toBimodule)
    (U := tensorSpace K K')
    ((DefectObj.tensorProduct ⟨A, B, F⟩ ⟨A', B', F'⟩).bijective BiInterval.standard)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, F⟩ ⟨A', B', F'⟩).isTensorSplit
    (fun _ _ hz v => (SectorObj.isTensor ⟨A, B, E, F, K⟩
      ⟨A', B', E', F', K'⟩).right_leftFactor hz v)
    (fun _ _ hz v => (SectorObj.isTensor ⟨A, B, E, F, K⟩
      ⟨A', B', E', F', K'⟩).right_rightFactor hz v) η₁ η₂
  obtain ⟨θ', hc, hθ'⟩ := exists_tensorPair hl₁ hΘ₁ hξ hη hθ₁ hθ₂
  let ζ := (tensorSpace L L').symm (tensorVector ζ₁ ζ₂)
  let x := (O.verticalFusion (O.vertical (tensorSector H H') (tensorSector K K'))
    (tensorSector L L')).iso ((O.verticalFusion (O.vertical (tensorSector H H')
      (tensorSector K K')) (tensorSector L L')).product.tmul
        (O.verticalVector (tensorSector H H') (tensorSector K K') ξ η) ζ)
  have hx₁ := IsVerticalValue.apply (H := O.vertical (tensorSector H H') (tensorSector K K'))
    (H' := tensorSector (O.vertical H K) (O.vertical H' K')) (K := tensorSector L L')
    (K' := tensorSector L L') (g := SectorHom.id ⟨_, _, _, _, tensorSector L L'⟩)
    (upperFunctor.map_id _) hk₁ (O.verticalVector (tensorSector H H') (tensorSector K K') ξ η)
    θ' ζ hc
  have hx : (k₁ ≫ Θ₂).toCLM x =
      (tensorSpace (O.vertical (O.vertical H K) L) (O.vertical (O.vertical H' K') L')).symm
        (tensorVector
          ((O.verticalFusion (O.vertical H K) L).iso
            ((O.verticalFusion (O.vertical H K) L).product.tmul θ₁ ζ₁))
          ((O.verticalFusion (O.vertical H' K') L').iso
            ((O.verticalFusion (O.vertical H' K') L').product.tmul θ₂ ζ₂))) :=
    (congrArg Θ₂.toCLM hx₁).trans
      ((LinearIsometryEquiv.eq_symm_apply _).2 (hΘ₂ θ₁ θ₂ θ' ζ₁ ζ₂ hθ'))
  have hy₁ := IsAssociatorIso.apply ha'' ξ η
    (O.verticalVector (tensorSector H H') (tensorSector K K') ξ η) ζ fun _ => rfl
  have hy₂ := IsVerticalValue.apply (H := tensorSector H H') (H' := tensorSector H H')
    (K := O.vertical (tensorSector K K') (tensorSector L L'))
    (K' := tensorSector (O.vertical K L) (O.vertical K' L')) hu₃ hk₂ ξ ξ
    ((O.verticalFusion (tensorSector K K') (tensorSector L L')).iso
      ((O.verticalFusion (tensorSector K K') (tensorSector L L')).product.tmul η ζ))
    fun _ => rfl
  have hy₃ := (LinearIsometryEquiv.eq_symm_apply
    (tensorSpace (O.vertical K L) (O.vertical K' L'))).2 (hΘ₃ η₁ η₂ η ζ₁ ζ₂ hη)
  have hy : (a''.hom ≫ k₂ ≫ Θ₄).toCLM x =
      (tensorSpace (O.vertical H (O.vertical K L)) (O.vertical H' (O.vertical K' L'))).symm
        (tensorVector
          ((O.verticalFusion H (O.vertical K L)).iso
            ((O.verticalFusion H (O.vertical K L)).product.tmul ξ₁
              ((O.verticalFusion K L).iso ((O.verticalFusion K L).product.tmul η₁ ζ₁))))
          ((O.verticalFusion H' (O.vertical K' L')).iso
            ((O.verticalFusion H' (O.vertical K' L')).product.tmul ξ₂
              ((O.verticalFusion K' L').iso
                ((O.verticalFusion K' L').product.tmul η₂ ζ₂))))) :=
    (congrArg (fun z => Θ₄.toCLM (k₂.toCLM z)) hy₁).trans <|
      (congrArg Θ₄.toCLM hy₂).trans <|
        (congrArg (fun z => Θ₄.toCLM ((O.verticalFusion _ _).iso
          ((O.verticalFusion _ _).product.tmul ξ z))) hy₃).trans <|
          (LinearIsometryEquiv.eq_symm_apply _).2 (hΘ₄ ξ₁ ξ₂ ξ _ _ hξ)
  have hinv : (inv (k₁ ≫ Θ₂)).toCLM ((k₁ ≫ Θ₂).toCLM x) = x :=
    DFunLike.congr_fun (congrArg SectorHom.toCLM (IsIso.hom_inv_id (k₁ ≫ Θ₂))) x
  refine ((SectorObj.tensorMap_apply a.hom a'.hom _ _).trans
    (congrArg₂ (fun s t => (tensorSpace (O.vertical H (O.vertical K L))
      (O.vertical H' (O.vertical K' L'))).symm (tensorVector s t))
      (IsAssociatorIso.apply ha ξ₁ η₁ θ₁ ζ₁ hθ₁)
      (IsAssociatorIso.apply ha' ξ₂ η₂ θ₂ ζ₂ hθ₂))).trans (Eq.symm ?_)
  exact (congrArg (inv (k₁ ≫ Θ₂) ≫ a''.hom ≫ k₂ ≫ Θ₄).toCLM hx).symm.trans
    ((congrArg (a''.hom ≫ k₂ ≫ Θ₄).toCLM hinv).trans hy)

end Operations

end FieldTheoryResults.ConformalNets

end
