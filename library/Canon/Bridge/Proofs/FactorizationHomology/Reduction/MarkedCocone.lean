/-
The value of a factorization homology of marked surfaces at a punctured surface as a disc cocone.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.BalancedReading
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.RestrictionStrips
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingBalanced
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Hypotheses
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarMorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LabelTensor
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMemberPairings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedKanExtension
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedReading

/-!
# A punctured surface in a factorization homology of marked surfaces

The reading at the families without marks of a factorization homology of marked surfaces has
balanced planes with the labels of the plane, makes a punctured surface and a disc stand for
pairs, and its value at the punctured surface is a factorization homology of the small copy.

## Main results

* `FactorizationHomology.Bridge.Puncture.exists_markedValueCocone`.
* `FactorizationHomology.Bridge.isEquivalence_unmarkedPairing`.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve Topology

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor MarkedPointSurface

/-- Equivalences with the value of one category correspond along equal families. -/
theorem singleEquiv_heq {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}
    {D : Pr.{w, w, w + 1} k} (eX : X = single D) (eY : Y = single D) :
    singleEquiv eX ≍ singleEquiv eY := by
  subst eY
  cases eX
  rfl

/-- The two ways to a category of one member agree along equal families. -/
theorem singleIn_totalCast_heq_oneIncl {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}
    {D : Pr.{w, w, w + 1} k} (eX : X = single D) (eY : Y = single D) :
    singleIn D ⋙ totalCast eX.symm ≍ oneIncl eY := by
  subst eY
  cases eX
  rfl

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}

/-- A surface and a plane stand for pairs at the families without marks. -/
theorem isEquivalence_unmarkedPairing {A : Type*} [Category A]
    (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) (S' : Surface.{w + 1} false)
    (K : PlaneCoordinates (unmarkedPart 𝔾) A) :
    (pairingFunctor K (X₀ := ⟨Mfld2Op.single S', trivial⟩)
      (Xd := ⟨Mfld2Op.withDisk S', trivial⟩) (Fam.memberHom (Mfld2Op.withDisk S') 0)
      (Fam.memberHom (Mfld2Op.withDisk S') 1)).IsEquivalence := by
  let Z : {_X : coveringClass.{w + 1}.Wide // True} :=
    ⟨unmarkedFamilies.obj (Mfld2Op.withDisk S'), trivial⟩
  have : (Functor.pi' fun i : Fin 2 =>
      ((markedReading 𝔾).map Z (memberSingle Z i)).obj ⟨inertTo Z.1 i⟩).IsEquivalence :=
    isEquivalence_markedPicks h hG Z
  have e : (((markedReading 𝔾).app (X := Z) (Y := memberSingle Z (0 : Fin 2))
      (inertTo Z.1 (0 : Fin 2))).prod' ((markedReading 𝔾).app (X := Z)
        (Y := memberSingle Z (1 : Fin 2)) (inertTo Z.1 (1 : Fin 2)))).IsEquivalence :=
    isEquivalence_prod'_of_pi' fun i : Fin 2 =>
      ((markedReading 𝔾).map Z (memberSingle Z i)).obj ⟨inertTo Z.1 i⟩
  rw [← unmarkedFamilies_map_memberHom, ← unmarkedFamilies_map_memberHom] at e
  exact e

namespace Puncture

variable {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  {M : Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S] [ConnectedSpace S]
  [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : S ≃ₜ M₀)
  {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{w + 1} false ⟶ S'}
  (hc : Surface.IsPlaneBesidePuncture e j c)
  {D : Pr.{w, w, w + 1} k}
  (eD : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single D)
  (eA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)

include h hc in
/-- **The value at a punctured surface**: the reading at the families without marks has strips
with the cells of the balanced structure and the labels of the plane, whose values at the
punctured surface compare with a factorization homology of the copy. -/
theorem exists_markedValueCocone
    (h𝔾 : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ) :
    letI := balancedBraided hθ
    ∃ (K : PlaneCoordinates (unmarkedPart 𝔾) A.carrier) (T : StripMultiplication K),
      T.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b)
        (fun a => Canon.BalancedBraided.twist a) ∧
      T.toPlane.IsBalanced ∧
      (∃ (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
        (hm : (⟨_, _, readHom (markedData 𝔾)
            (X := ⟨unmarkedFamilies.obj (Disk2Op.planes 2), trivial⟩)
            (Y := ⟨markedOne plane, trivial⟩)
            (unmarkedFamilies.map Disk2Op.mulMap.toHom)⟩ : Arr k) = ⟨_, _, tensorHom A hA⟩)
        (e₂ : readObj (markedData 𝔾) ⟨unmarkedFamilies.obj (Disk2Op.planes 2), trivial⟩ = pair A A)
        (η : K.one ≅ singleIn A ⋙ totalCast eA.symm), T.IsProductOf (tensorIn hm e₂ eA) η) ∧
      ∃ ν : Canon.DiscCocone k A.carrier (asPresentable D).carrier (punctured (chartDisc h e)),
        ν.IsFactorizationHomology ∧ Nonempty (DiscSystem.Comparison
          (T.toPlane.surfaceOps (singleEquiv eD : D.carrier ≌
              (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩)
            (smoothModel S' K.mem))
          (⟨ν.relabel, ν.fuse, ν.unit⟩ : DiscSystem.Ops (S := DiscSystem.disc
            (punctured (chartDisc h e))) ν.value)
          (copyMap h hc) (𝟭 _)) := by
  let := balancedBraided hθ
  obtain ⟨hFH, hAlg, -, -⟩ := h𝔾
  have hK := isLeftKanExtendedFromDisk2_unmarked hFH
  let eS : readObj (familiesData (Mkd2Op.unmarked ≫ 𝔾)) ⟨Mfld2Op.single S', trivial⟩ = single D :=
    (readObj_unmarkedFamilies 𝔾 _).trans eD
  obtain ⟨K₀, eB, T, η₁, η₂, hT, ⟨he, hl⟩, hx⟩ := exists_hasCells_labels hAlg fun _ => rfl
  have : K₀.one.IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ K₀.one (oneEval eB)
      (isEquivalence_oneEval eB) he
  have hm := (arr_unmarkedFamilies 𝔾 (X := ⟨Disk2Op.planes 2, trivial⟩)
    (Y := ⟨Disk2Op.planes 1, trivial⟩) Disk2Op.mulMap.toHom).symm.trans (arr_mulMap hAlg)
  have key : ∀ (F : DiskFunctor.{w, w + 1} (fullPart IsFamily.{w}).continuous_comp IsFamily.{w}),
      F = familiesReading (Mkd2Op.unmarked ≫ 𝔾) →
      ∀ (e' : D.carrier ≌ F.obj ⟨Mfld2Op.single S', trivial⟩)
        (I : A.carrier ⥤ F.obj ⟨Disk2Op.planes 1, trivial⟩)
        (J : (Fin 2 → A.carrier) ⥤ F.obj ⟨Disk2Op.planes 2, trivial⟩)
        (μ : J ⋙ F.app (X := ⟨Disk2Op.planes 2, trivial⟩) (Y := ⟨Disk2Op.planes 1, trivial⟩)
          Disk2Op.mulMap.toHom ≅ tensorAt (0 : Fin 2) 1 ⋙ I),
        e' ≍ singleEquiv eS →
        I ≍ singleIn A ⋙ totalCast (planesReadObj_one hAlg).symm →
        J ≍ pairLabels A ⋙ totalCast (planesReadObj_two hAlg).symm →
        μ ≍ tensorIn (arr_mulMap hAlg) (planesReadObj_two hAlg) (planesReadObj_one hAlg) →
      ∃ (K : PlaneCoordinates F A.carrier) (T : StripMultiplication K),
        T.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b)
          (fun a => Canon.BalancedBraided.twist a) ∧
        T.toPlane.IsBalanced ∧ (∃ η : K.one ≅ I, T.IsProductOf μ η) ∧
        ∃ ν : Canon.DiscCocone k A.carrier (asPresentable D).carrier (punctured (chartDisc h e)),
          ν.IsFactorizationHomology ∧ Nonempty (DiscSystem.Comparison
            (T.toPlane.surfaceOps e' (smoothModel S' K.mem))
            (⟨ν.relabel, ν.fuse, ν.unit⟩ : DiscSystem.Ops (S := DiscSystem.disc
              (punctured (chartDisc h e))) ν.value)
            (copyMap h hc) (𝟭 _)) := by
    rintro F rfl e' I J μ he' hI hJ hμ
    obtain rfl := eq_of_heq he'
    obtain rfl := eq_of_heq hI
    obtain rfl := eq_of_heq hJ
    obtain rfl := eq_of_heq hμ
    exact ⟨K₀.ofDisk _, T.ofDisk, hT.ofDisk, hT.isBalanced_toPlane.ofDisk, ⟨η₁, η₂, hx⟩,
      valueCocone hAlg.1 T.toPlane hT.isBalanced_toPlane eB he hl h hc eS hK,
      isFactorizationHomology_valueCocone hAlg.1 T.toPlane hT.isBalanced_toPlane eB he hl h hc eS
        hK,
      ⟨readingComparison hAlg.1 T.toPlane hT.isBalanced_toPlane eB he hl (copyMap h hc) eS
        (isUniversal_valueRestricted hAlg.1 h eS j hK).isLinearLeg⟩⟩
  obtain ⟨K, U, hU, hbal, ⟨η, hη⟩, hν⟩ := key (unmarkedPart 𝔾)
    (comap_markedReading_unmarkedFamilies 𝔾) _ _ _
    (tensorIn hm (congrArg Arr.src hm) eA) (singleEquiv_heq eD eS)
    (comp_totalCast_heq eA (planesReadObj_one hAlg) (singleIn A))
    (comp_totalCast_heq (congrArg Arr.src hm) (planesReadObj_two hAlg) (pairLabels A))
    (tensorIn_heq hm (arr_mulMap hAlg) _ _ _ _)
  exact ⟨K, U, hU, hbal, ⟨_, hm, congrArg Arr.src hm, η, hη⟩, hν⟩

end Puncture

end FactorizationHomology.Bridge

end
