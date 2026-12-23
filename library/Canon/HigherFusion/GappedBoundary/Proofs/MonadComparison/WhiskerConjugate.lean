import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.CompositeWhisker
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LegReading
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionInPart
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.ArrowWhiskered

/-!
# Whiskering endomorphisms at a witness

In a fully dualizable symmetric monoidal 3-category the endomorphisms of the first side of a
witness of composition act on the composite by whiskering with the second side.  This functor
lifts monoidally, keeps multiples of the unit, is a left adjoint and, read in the homotopy
bicategory, is conjugation of the whiskering by the comparison at the witness.

## Main results

* `HigherFusion.exists_whiskerConjugate`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open HigherFusion.SplitColimits (readIso₃)
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- With adjoints in both dimensions, whiskering at a witness by its second side is a left
adjoint. -/
theorem isLeftAdjoint_pairWhisker_idHom {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (h₁ : AdmitsAdjointCells (X.cells 1))
    (h₂ : ∀ a b, AdmitsAdjointCells ((X.homSpace a b).cells 1)) {x y z : X.Obj}
    (p : (X.compSpace x y z).Obj) :
    haveI : ((hoCat.map (homSpaceMapOfEq (X.compFirst x y z) (rfl : objMap _ p = _) rfl)).prod'
        (hoCat.map (homSpaceMapOfEq (X.compSecond x y z)
          (rfl : objMap _ p = _) rfl))).IsEquivalence :=
      (isPairSpan_homSpaceMapOfEq (arrowSpan hX x y z).isPairSpan (t := p) (t' := p)
        rfl rfl rfl rfl).isEquivalence
    (pairWhisker (hoCat.map (homSpaceMapOfEq (X.compFirst x y z) (rfl : objMap _ p = _) rfl))
      (hoCat.map (homSpaceMapOfEq (X.compSecond x y z) (rfl : objMap _ p = _) rfl))
      (hoCat.map (homSpaceMapOfEq (X.compComposite x y z) (rfl : objMap _ p = _) rfl))
      (hoCat.mk ((X.homSpace y z).idHom (objMap (X.compSecond x y z) p)))).IsLeftAdjoint := by
  obtain ⟨g, adj, -, -⟩ := exists_adjunction_hasPartner hX h₁ h₂ (objMap (X.compSecond x y z) p)
  let τ : (arrowSpan hX x y z).Point (objMap (X.compFirst x y z) p)
      (objMap (X.compSecond x y z) p) (objMap (X.compComposite x y z) p) := ⟨p, rfl, rfl, rfl⟩
  have : (Prod.sectR (hoCat.mk ((X.homSpace y z).idHom (objMap (X.compSecond x y z) p))) _ ⋙
      (arrowSpan hX x y z).swap.comp τ.swap τ.swap).IsLeftAdjoint :=
    (adjoints_whiskerSnd_arrows hX adj (fun h => adjoints_of_admitsAdjointCells
      (isCompleteNFoldSegal_homSpace hX x y) (h₂ x y) h) τ).1
  obtain ⟨I⟩ := CompSpan.nonempty_comp_swap (arrowSpan hX x y z) τ τ
  exact Functor.isLeftAdjoint_of_iso
    (Functor.isoWhiskerLeft
      (Prod.sectR (hoCat.mk ((X.homSpace y z).idHom (objMap (X.compSecond x y z) p))) _) I)

/-- An endomorphism isomorphic to an identity has the class of the identity. -/
theorem homMk_eq_id_of_iso {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {a : Y.Obj} {w : (Y.homSpace a a).Obj}
    (i : hoCat.mk w ≅ hoCat.mk (Y.idHom a)) : hoCat.homMk w = 𝟙 _ :=
  (homMk_eq_of_iso hY i).trans (hoCat.homMk_idHom a)

/-- Whiskering is horizontal composition, at an arrow between witnesses with the classes of an
endomorphism and of an identity on its sides. -/
theorem readHom_map_witness_classes {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {x y z : X.Obj} {p : (X.compSpace x y z).Obj} (v : ((X.compSpace x y z).homSpace p p).Obj)
    {θ : hoCat.mk (objMap (X.compComposite x y z) p) ⟶
      hoCat.mk (objMap (X.compComposite x y z) p)}
    (hθ : θ = hoCat.homMk (objMap (homSpaceMapOfEq (X.compComposite x y z) rfl rfl) v))
    {χ : hoCat.mk (objMap (X.compFirst x y z) p) ⟶ hoCat.mk (objMap (X.compFirst x y z) p)}
    (hχ : χ = hoCat.homMk (objMap (homSpaceMapOfEq (X.compFirst x y z) rfl rfl) v))
    (hyz : IsCompleteNFoldSegal (X.homSpace y z))
    (ib : hoCat.mk (objMap (homSpaceMapOfEq (X.compSecond x y z)
        (rfl : objMap _ p = _) (rfl : objMap _ p = _)) v) ≅
      hoCat.mk ((X.homSpace y z).idHom (objMap (X.compSecond x y z) p))) :
    (readHom hX (𝟙 X) x z).map θ =
      (readIso₃ hX p rfl rfl rfl).hom ≫
        (readHom hX (𝟙 X) x y).map χ ▷ (readHom hX (𝟙 X) y z).obj _ ≫
          (readIso₃ hX p rfl rfl rfl).inv := by
  have key : ∀ θB, θB = hoCat.homMk (objMap (homSpaceMapOfEq (X.compSecond x y z)
      (rfl : objMap _ p = _) (rfl : objMap _ p = _)) v) →
      (readHom hX (𝟙 X) x z).map θ ≫ (readIso₃ hX p rfl rfl rfl).hom =
        (readIso₃ hX p rfl rfl rfl).hom ≫
          (readHom hX (𝟙 X) x y).map χ ▷ (readHom hX (𝟙 X) y z).obj _ ≫
            (readHom hX (𝟙 X) x y).obj _ ◁ (readHom hX (𝟙 X) y z).map θB := by
    rintro _ rfl
    subst hθ hχ
    with_reducible exact readHom_map_named hX (𝟙 X) rfl rfl rfl rfl rfl rfl v
  have h := key (𝟙 _) (homMk_eq_id_of_iso (n := 0) hyz ib).symm
  rw [CategoryTheory.Functor.map_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
  exact ((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y z : (A.obj (1 : ℕ)).Obj}

/-- **Whiskering at a witness** of composition in a fully dualizable category. -/
theorem exists_whiskerConjugate (hD : IsFullyDualizableCategory A)
    (p : ((A.obj (1 : ℕ)).compSpace x y z).Obj) {l : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {π : ((A.obj (1 : ℕ)).homSpace y z).Obj} {M : ((A.obj (1 : ℕ)).homSpace x z).Obj}
    (pa : objMap ((A.obj (1 : ℕ)).compFirst x y z) p = l)
    (pb : objMap ((A.obj (1 : ℕ)).compSecond x y z) p = π)
    (pd : objMap ((A.obj (1 : ℕ)).compComposite x y z) p = M)
    (hxy : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x y))
    (hxz : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x z)) :
    ∃ H : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace l l) ⥤
        hoCat (((A.obj (1 : ℕ)).homSpace x z).homSpace M M),
      LiftsMonoidally hxy hxz H ∧
        (∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {g g'}
          (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ)) ∧
        H.IsLeftAdjoint ∧
        ∀ e (θ : hoCat.mk M ⟶ hoCat.mk M) (χ : hoCat.mk l ⟶ hoCat.mk l),
          θ = hoCat.homMk (H.obj e).as → χ = hoCat.homMk e.as →
            (readHom (hD.1.2 (1 : ℕ)) (𝟙 (A.obj (1 : ℕ))) x z).map θ =
              (readIso₃ (hD.1.2 (1 : ℕ)) p pa pb pd).hom ≫
                (readHom (hD.1.2 (1 : ℕ)) (𝟙 (A.obj (1 : ℕ))) x y).map χ ▷ _ ≫
                  (readIso₃ (hD.1.2 (1 : ℕ)) p pa pb pd).inv := by
  subst pa pb pd
  have hC := hD.1
  have hX : IsCompleteNFoldSegal (A.obj (1 : ℕ)) := hC.2 (1 : ℕ)
  have hyz := isCompleteNFoldSegal_homSpace hX y z
  have := isEquivalence_witnessEnds p hC
  let π := objMap (m := 2) ((A.obj (1 : ℕ)).compSecond x y z) p
  let b : hoCat (((A.obj (1 : ℕ)).homSpace y z).homSpace π π) :=
    hoCat.mk (((A.obj (1 : ℕ)).homSpace y z).idHom π)
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := 0) hyz π
  refine ⟨witnessWhisker p hC b,
    liftsMonoidally_witnessWhisker p hC b hxy hyz hxz j.mop,
    fun {a} φ {g g'} η θ h => isUnitMultiple_witnessWhisker p hC b h, ?_, fun e θ χ hθ hχ => ?_⟩
  · with_reducible
      exact isLeftAdjoint_pairWhisker_idHom (n := 0) hX
        (admitsAdjointCells_one_of_isFullyDualizable hD)
        (admitsAdjointCells_homSpace hD) p
  · obtain ⟨v, hv⟩ := hoCat.mk_bijective.2
      (((witnessEndFirst p).prod' (witnessEndSecond p)).inv.obj (e, b))
    let i : ((witnessEndFirst p).prod' (witnessEndSecond p)).obj (hoCat.mk v) ≅ (e, b) :=
      (((witnessEndFirst p).prod' (witnessEndSecond p)).mapIso (eqToIso hv)) ≪≫
        ((witnessEndFirst p).prod' (witnessEndSecond p)).asEquivalence.counitIso.app (e, b)
    with_reducible refine readHom_map_witness_classes _ v ?_ ?_ hyz ?_
    · exact hθ.trans (congrArg (fun q => hoCat.homMk ((witnessEndComposite p).obj q).as) hv.symm)
    · exact hχ.trans (homMk_eq_of_iso hxy ((CategoryTheory.Prod.fst _ _).mapIso i)).symm
    · exact (CategoryTheory.Prod.snd _ _).mapIso i

end HigherFusion

end
