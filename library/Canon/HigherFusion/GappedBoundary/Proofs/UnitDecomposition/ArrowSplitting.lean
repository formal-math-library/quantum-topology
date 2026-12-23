/-
Splittings of objects read on the homotopy categories of arrows.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitSplitting
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedComparison

/-!
# Splittings on arrows

A splitting in the homotopy bicategory of a complete space is the same as arrows whose composites
split the identity arrow in the homotopy categories of arrows. In this form it is carried by
functors on arrows that keep composites, identities, coproducts and zero objects, such as
whiskering by a fixed arrow, and it is read back in the homotopy bicategory of the target.

* `HigherFusion.ArrowSplitting`: the splitting on arrows.
* `HigherFusion.UnitSplitting.exists_arrowSplitting`: that of a splitting.
* `HigherFusion.ArrowSplitting.exists_map`: carried along functors.
* `HigherFusion.ArrowSplitting.exists_marked`: read in the homotopy bicategory.
-/

universe v

open CategoryTheory CategoryTheory.Limits HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {m : ℕ} {X : NUpleSimplicialSpace.{v} (m + 2)} (hX : IsCompleteNFoldSegal X)

/-- Arrows through `o` that split the identity arrow of `q` into copies of that of `o`. -/
structure ArrowSplitting (o q : X.Obj) (κ : Type) where
  /-- The inclusions. -/
  s : κ → hoCat (X.homSpace o q)
  /-- The projections. -/
  p : κ → hoCat (X.homSpace q o)
  /-- The summands of the identity. -/
  ι : ∀ j, (compFunctor hX q o q).obj (p j, s j) ⟶ hoCat.mk (X.idHom q)
  /-- They exhaust it. -/
  isColimit : IsColimit (Cofan.mk (hoCat.mk (X.idHom q)) ι)
  diag : ∀ j, Nonempty ((compFunctor hX o q o).obj (s j, p j) ≅ hoCat.mk (X.idHom o))
  offDiag : ∀ i j, i ≠ j → IsZero ((compFunctor hX o q o).obj (s i, p j))

/-- The arrows between two objects are the 1-morphisms between their marks. -/
instance isEquivalence_markedHom (x y : X.Obj) : (markedHom hX x y).IsEquivalence where
  full := full_markedHom hX x y
  faithful := faithful_markedHom hX x y
  essSurj := essSurj_markedHom hX x y

variable {hX}

/-- A splitting in the homotopy bicategory is one on arrows, with the same inclusions. -/
theorem UnitSplitting.exists_arrowSplitting {o q : X.Obj}
    (S : UnitSplitting (markedObj hX o) (markedObj hX q)) :
    ∃ A : ArrowSplitting hX o q (Fin S.n),
      ∀ j, Nonempty ((markedHom hX o q).obj (A.s j) ≅ S.s j) := by
  let H := markedHom hX
  let σ := fun j => (H o q).objObjPreimageIso (S.s j)
  let π := fun j => (H q o).objObjPreimageIso (S.p j)
  let δ : ∀ i j, (H o o).obj ((compFunctor hX o q o).obj
      ((H o q).objPreimage (S.s i), (H q o).objPreimage (S.p j))) ≅ S.s i ≫ S.p j := fun i j =>
    markedCompIsoApp hX _ _ ≪≫ Bicategory.whiskerRightIso (σ i) _ ≪≫
      Bicategory.whiskerLeftIso _ (π j)
  let e : ∀ j, (H q q).obj ((compFunctor hX q o q).obj
      ((H q o).objPreimage (S.p j), (H o q).objPreimage (S.s j))) ≅ S.p j ≫ S.s j := fun j =>
    markedCompIsoApp hX _ _ ≪≫ Bicategory.whiskerRightIso (π j) _ ≪≫
      Bicategory.whiskerLeftIso _ (σ j)
  let i := fun x => (nonempty_iso_id_markedHom_idHom hX x).some
  refine ⟨{
    s := fun j => (H o q).objPreimage (S.s j)
    p := fun j => (H q o).objPreimage (S.p j)
    ι := fun j => (H q q).preimage ((e j).hom ≫ S.ι j ≫ (i q).inv)
    isColimit := isColimitOfIsColimitCofanMkObj (H q q) _ _
      (isColimitOfCofanIso _ _ S.isColimit e (i q).symm fun j => (H q q).map_preimage _)
    diag := fun j => ⟨(H o o).preimageIso (δ j j ≪≫ (S.diag j).some ≪≫ (i o).symm)⟩
    offDiag := fun a b h => ?_ }, fun j => ⟨σ j⟩⟩
  refine (isZero_obj_of_isEquivalence (H o o).inv ((S.offDiag a b h).of_iso (δ a b))).of_iso ?_
  exact (H o o).asEquivalence.unitIso.app _

namespace ArrowSplitting

variable {o q : X.Obj} {κ : Type} (A : ArrowSplitting hX o q κ)

/-- A splitting carried along functors on arrows that keep composites and identities. -/
theorem exists_map {Y : NUpleSimplicialSpace.{v} (m + 2)} {hY : IsCompleteNFoldSegal Y}
    {o' q' : Y.Obj} (Woo : hoCat (X.homSpace o o) ⥤ hoCat (Y.homSpace o' o'))
    (Woq : hoCat (X.homSpace o q) ⥤ hoCat (Y.homSpace o' q'))
    (Wqo : hoCat (X.homSpace q o) ⥤ hoCat (Y.homSpace q' o'))
    (Wqq : hoCat (X.homSpace q q) ⥤ hoCat (Y.homSpace q' q'))
    (hoqo : ∀ k l, Nonempty ((compFunctor hY o' q' o').obj (Woq.obj k, Wqo.obj l) ≅
      Woo.obj ((compFunctor hX o q o).obj (k, l))))
    (hqoq : ∀ k l, Nonempty ((compFunctor hY q' o' q').obj (Wqo.obj k, Woq.obj l) ≅
      Wqq.obj ((compFunctor hX q o q).obj (k, l))))
    (hido : Nonempty (Woo.obj (hoCat.mk (X.idHom o)) ≅ hoCat.mk (Y.idHom o')))
    (hidq : Nonempty (Wqq.obj (hoCat.mk (X.idHom q)) ≅ hoCat.mk (Y.idHom q')))
    [PreservesColimitsOfShape (Discrete κ) Wqq]
    (hzero : ∀ {k}, IsZero k → IsZero (Woo.obj k)) :
    ∃ B : ArrowSplitting hY o' q' κ,
      ∀ j, B.s j = Woq.obj (A.s j) ∧ B.p j = Wqo.obj (A.p j) :=
  ⟨{ s := fun j => Woq.obj (A.s j)
     p := fun j => Wqo.obj (A.p j)
     ι := fun j => (hqoq (A.p j) (A.s j)).some.hom ≫ Wqq.map (A.ι j) ≫ hidq.some.hom
     isColimit := isColimitOfCofanIso _ _ (isColimitCofanMkObjOfIsColimit Wqq _ _ A.isColimit)
       (fun j => (hqoq (A.p j) (A.s j)).some) hidq.some fun _ => rfl
     diag := fun j => ⟨(hoqo (A.s j) (A.p j)).some ≪≫ Woo.mapIso (A.diag j).some ≪≫ hido.some⟩
     offDiag := fun i j h => (hzero (A.offDiag i j h)).of_iso (hoqo (A.s i) (A.p j)).some },
    fun _ => ⟨rfl, rfl⟩⟩

/-- A splitting on arrows read in the homotopy bicategory. -/
theorem exists_marked :
    ∃ c : ∀ j, (markedHom hX q o).obj (A.p j) ≫ (markedHom hX o q).obj (A.s j) ⟶
        𝟙 (markedObj hX q),
      Nonempty (IsColimit (Cofan.mk (𝟙 (markedObj hX q)) c)) ∧
      (∀ j, Nonempty ((markedHom hX o q).obj (A.s j) ≫ (markedHom hX q o).obj (A.p j) ≅
        𝟙 (markedObj hX o))) ∧
      ∀ i j, i ≠ j → IsZero ((markedHom hX o q).obj (A.s i) ≫ (markedHom hX q o).obj (A.p j)) := by
  let i := fun x => (nonempty_iso_id_markedHom_idHom hX x).some
  refine ⟨fun j => (markedCompIsoApp hX _ _).inv ≫ (markedHom hX q q).map (A.ι j) ≫ (i q).hom,
    ⟨isColimitOfCofanIso _ _ (isColimitCofanMkObjOfIsColimit (markedHom hX q q) _ _ A.isColimit)
      (fun j => (markedCompIsoApp hX _ _).symm) (i q) fun _ => rfl⟩,
    fun j => ⟨(markedCompIsoApp hX _ _).symm ≪≫ (markedHom hX o o).mapIso (A.diag j).some ≪≫ i o⟩,
    fun a b h => (isZero_obj_of_isEquivalence (markedHom hX o o) (A.offDiag a b h)).of_iso
      (markedCompIsoApp hX _ _).symm⟩

end ArrowSplitting

end HigherFusion
