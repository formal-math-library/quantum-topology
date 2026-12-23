import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.ClosedPushPull
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectInvariance
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ClosedValue
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Descent
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.RightAdjointValues
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits

/-!
# Push-pull of units on tuples of one stack

Let `u` be the map from the units to a tuple of one stack `Y` over `S`.  If the structure map of
`Y` is an equivalence the sheaves pull back along `u` by an equivalence.  If `Y` is equivalent
over `S` to `M`, the value at the image of a unit of a right adjoint of pullback along `u` is,
read on `S`, the pushforward of the structure sheaf of `M`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `FieldTheoryResults.SurfaceTFT.isEquivalence_map_units_of_entries`
* `FieldTheoryResults.SurfaceTFT.exists_pushPullValue`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)

/-- The tuple of the units with one position. -/
abbrev unitTuple : PointedTuple (PerfectOver S) :=
  PointedTuple.unitsObj (basePoint hS) (FinPtd.of.{u + 2} 1)

/-- A map from the units to a tuple of one stack is that of the structure map. -/
theorem units_hom_eq {Y : PerfectOver S}
    (u : unitTuple hS ⟶ (PointedTuple.constant 1).obj (op Y)) (hu : IsIso (toFinPtd.map u)) :
    u = (PointedTuple.constant 1).map ((isTerminalBasePoint hS).from Y).op :=
  hom_units_ext (isTerminalBasePoint hS) hu (inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u + 2} 1))))

/-- A tuple with one position is the constant tuple of its entry. -/
theorem exists_eq_constant {P : PointedTuple (PerfectOver S)}
    (hP : P.index = FinPtd.of.{u + 2} 1) (r : Fin P.index.card) :
    P = (PointedTuple.constant 1).obj (op (P.obj r)) := by
  obtain ⟨a, o⟩ := P
  subst hP
  have ho : o = fun _ => o r := funext fun i => congrArg o (Subsingleton.elim (α := Fin 1) i r)
  exact congrArg (PointedTuple.mk (FinPtd.of.{u + 2} 1)) ho

/-- **Units pull back by an equivalence to a stack equivalent to the base.** -/
theorem isEquivalence_map_units_of_entries {P : PointedTuple (PerfectOver S)}
    (hP : P.index = FinPtd.of.{u + 2} 1)
    (h : ∀ r : Fin P.index.card, IsEquivalenceOver (P.obj r).obj.left.obj.hom S.obj.hom
      (P.obj r).obj.hom.hom.left)
    (u : unitTuple hS ⟶ P) (hu : IsIso (toFinPtd.map u)) :
    InfinityCat.IsEquivalence ((sheaves S).map u) := by
  have hr : Nonempty (Fin P.index.card) :=
    hP.symm ▸ (inferInstanceAs (Nonempty (Fin 1)))
  obtain ⟨r⟩ := hr
  have he := h r
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P.obj r := ⟨_, rfl⟩
  have hPY := exists_eq_constant hP r
  rw [← hY] at hPY he
  subst hPY
  rw [units_hom_eq hS u hu]
  exact isEquivalence_sheaves_map ((isTerminalBasePoint hS).from Y) he

/-- **Push-pull of a unit along the structure map.**  For a stack `Y` equivalent over `S` to `M`
the pushforward of the structure sheaf of `M` represents the maps out of pullbacks to `Y` into the
pullback of a unit. -/
theorem exists_pushPullValue (hS : IsPerfectQC S) {M : Prestack k} (π : M ⟶ S)
    {Y : PerfectOver S} (φ : Over.mk π ⟶ Y.obj)
    (hφ : IsEquivalenceOver M.obj.hom Y.obj.left.obj.hom φ.left.hom.left) :
    ∃ O s : (QC S : SSet.{u + 1}) _⦋0⦌, IsUnitVertex (qcProj S) O.1 ∧
      IsUnitAdjointValue (qcPullback π) (qcPullback_proj π) s ∧
      RepresentsImage (underlyingMap (qcPullback (Y.obj.hom : Y.obj.left ⟶ S))
        (qcPullback_proj _)) O s := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let g₁ : (Y.obj.left : Prestack k) ⟶ S := Y.obj.hom
  let φ₁ : M ⟶ (Y.obj.left : Prestack k) := φ.left
  have hφ₁ : IsEquivalenceOver M.obj.hom Y.obj.left.obj.hom φ₁.hom.left := hφ
  have hπ : φ₁ ≫ g₁ = π := Over.w φ
  have hM : IsPerfectQC M := IsPerfectQC.of_isEquivalenceOver
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj φ₁ hφ₁ Y.property
  obtain ⟨s, hs⟩ := exists_isUnitAdjointValue_qcPullback π hM hS
  obtain ⟨O, hO⟩ := exists_unitObject (qcMonoidal hq S)
  obtain ⟨O', hO', hval⟩ := id hs
  let Fπ := underlyingMap (qcPullback π) (qcPullback_proj π)
  have : Quasicategory (QC S : SSet.{u + 1}) := (underlyingQCat (qcMonoidal hq S)).property
  have : Quasicategory (QC M : SSet.{u + 1}) := (underlyingQCat (qcMonoidal hq M)).property
  have : Quasicategory (QC Y.obj.left : SSet.{u + 1}) :=
    (underlyingQCat (qcMonoidal hq Y.obj.left)).property
  have hunit : IsUnitVertex (qcProj M) (Fπ.app _ O).1 :=
    hO.isUnitVertex.map ⟨qcPullback_proj π, (isSymMonFunctor_qcPullback hq π).2⟩
  obtain ⟨j⟩ := IsUnitVertex.nonempty_iso (isSymmetricMonoidal_qcProj hq M) hO' hunit
  obtain ⟨e⟩ := hval.nonempty_representableBy
  have h₁ : RepresentsImage Fπ O s := ⟨e.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso j))⟩
  -- along the equivalence over `S`
  let Fg := underlyingMap (qcPullback g₁) (qcPullback_proj g₁)
  let Fφ := underlyingMap (qcPullback φ₁) (qcPullback_proj φ₁)
  have hcomp : Fg ≫ Fφ = 𝟙 _ ≫ Fπ := by
    rw [← cancel_mono (QC M).ι, Category.id_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (Fg ≫ ·) (underlyingMap_ι _ _)).trans ?_)
    refine (underlyingMap_ι_assoc _ _ _).trans (Eq.trans ?_ (underlyingMap_ι _ _).symm)
    exact congrArg ((InfinityCat.underlying (qcProj S)).ι ≫ ·)
      ((qcPullback_comp φ₁ g₁).symm.trans (congrArg qcPullback hπ))
  exact ⟨O, s, hO.isUnitVertex, hs, representsImage_of_square' (f := Fg) (a := 𝟙 _) (b := Fφ)
    (isEquivalence_of_isIso _) (isEquivalence_qcPullback_of_isEquivalenceOver φ₁ hφ₁)
    (hcomp ▸ areNaturallyEquivalent_refl _) h₁⟩

end FieldTheoryResults.SurfaceTFT
