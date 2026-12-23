/-
Witnesses of composition and composites along spans in the homotopy bicategory.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Composition

/-!
# Composition witnesses in the homotopy bicategory

A witness of composition gives an invertible 2-morphism between the 1-morphism of its long side
and the composite of those of its short sides. The composite of two classes of arrows between
arrows along witnesses is, through these, their horizontal composite.

* `HigherFusion.witnessCompIso`, `namedCompIso`: the 2-morphisms.
* `HigherFusion.witnessCompIso_natural`: naturality.
* `HigherFusion.markedHom_map_named`: composites along witnesses are horizontal composites.
* `HigherFusion.exists_witness_arrowComp`: a composite along a span comes from a witness.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj}

/-- The long side of a witness is the composite of its short sides. -/
def witnessCompIso (w : (X.compSpace x y z).Obj) :
    (markedHom hX x z).obj (hoCat.mk (objMap (X.compComposite x y z) w)) ≅
      (markedHom hX x y).obj (hoCat.mk (objMap (X.compFirst x y z) w)) ≫
        (markedHom hX y z).obj (hoCat.mk (objMap (X.compSecond x y z) w)) :=
  triangleCompIsoApp (witnessPoints hX x y z) (witnessPoints_δ_two hX x y z)
    (witnessPoints_δ_zero hX x y z) (witnessPoints_δ_one hX x y z) (hoCat.mk w)

/-- The comparisons at witnesses are natural in arrows between witnesses. -/
theorem witnessCompIso_natural {w w' : (X.compSpace x y z).Obj}
    (u : ((X.compSpace x y z).homSpace w w').Obj) :
    (markedHom hX x z).map (hoCat.homMk (objMap (homSpaceMap (X.compComposite x y z) w w') u)) ≫
        (witnessCompIso hX w').hom =
      (witnessCompIso hX w).hom ≫
        (markedHom hX x y).map (hoCat.homMk (objMap (homSpaceMap (X.compFirst x y z) w w') u)) ▷ _ ≫
          _ ◁ (markedHom hX y z).map
            (hoCat.homMk (objMap (homSpaceMap (X.compSecond x y z) w w') u)) := by
  have h := (triangleCompIso (witnessPoints hX x y z) (witnessPoints_δ_two hX x y z)
    (witnessPoints_δ_zero hX x y z) (witnessPoints_δ_one hX x y z)).hom.naturality (hoCat.homMk u)
  rw [← hoCat.map_map_homMk, ← hoCat.map_map_homMk, ← hoCat.map_map_homMk]
  exact h

variable {a a' : (X.homSpace x y).Obj} {b b' : (X.homSpace y z).Obj} {d d' : (X.homSpace x z).Obj}

/-- The comparison at a witness of named sides. -/
def namedCompIso {t : (X.compSpace x y z).Obj} (ha : objMap (X.compFirst x y z) t = a)
    (hb : objMap (X.compSecond x y z) t = b) (hd : objMap (X.compComposite x y z) t = d) :
    (markedHom hX x z).obj (hoCat.mk d) ≅
      (markedHom hX x y).obj (hoCat.mk a) ≫ (markedHom hX y z).obj (hoCat.mk b) :=
  eqToIso (congrArg (fun e => (markedHom hX x z).obj (hoCat.mk e)) hd.symm) ≪≫
    witnessCompIso hX t ≪≫
      eqToIso (congrArg₂ (fun e e' => (markedHom hX x y).obj (hoCat.mk e) ≫
        (markedHom hX y z).obj (hoCat.mk e')) ha hb)

/-- **Composites along witnesses are horizontal composites**, on classes. -/
theorem markedHom_map_named {t t' : (X.compSpace x y z).Obj}
    (ha : objMap (X.compFirst x y z) t = a) (hb : objMap (X.compSecond x y z) t = b)
    (hd : objMap (X.compComposite x y z) t = d) (ha' : objMap (X.compFirst x y z) t' = a')
    (hb' : objMap (X.compSecond x y z) t' = b') (hd' : objMap (X.compComposite x y z) t' = d')
    (u : ((X.compSpace x y z).homSpace t t').Obj) :
    (markedHom hX x z).map
          (hoCat.homMk (objMap (homSpaceMapOfEq (X.compComposite x y z) hd hd') u)) ≫
        (namedCompIso hX ha' hb' hd').hom =
      (namedCompIso hX ha hb hd).hom ≫
        (markedHom hX x y).map (hoCat.homMk (objMap (homSpaceMapOfEq (X.compFirst x y z) ha ha') u)) ▷
            (markedHom hX y z).obj (hoCat.mk b) ≫
          (markedHom hX x y).obj (hoCat.mk a') ◁ (markedHom hX y z).map
            (hoCat.homMk (objMap (homSpaceMapOfEq (X.compSecond x y z) hb hb') u)) := by
  subst ha hb hd ha' hb' hd'
  simp only [namedCompIso, eqToIso_refl, Iso.trans_refl, Iso.refl_trans, homSpaceMapOfEq_rfl]
  exact witnessCompIso_natural hX u

section Span

variable {m : ℕ} {P A B D : NUpleSimplicialSpace.{v} (m + 2)} {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ D}
  {a a' : A.Obj} {b b' : B.Obj} {d d' : D.Obj}

/-- A composite along a span is the third image of an arrow over the pair of classes. -/
theorem exists_witness_arrowComp (h : IsPairSpan α β) (τ : SpanPoint α β γ a b d)
    (τ' : SpanPoint α β γ a' b' d') (v : hoCat (A.homSpace a a')) (w : hoCat (B.homSpace b b')) :
    ∃ u : (P.homSpace τ.pt τ'.pt).Obj,
      hoCat.homMk (objMap (homSpaceMapOfEq α τ.fst_eq τ'.fst_eq) u) = hoCat.homMk v.as ∧
      hoCat.homMk (objMap (homSpaceMapOfEq β τ.snd_eq τ'.snd_eq) u) = hoCat.homMk w.as ∧
      objMap (homSpaceMapOfEq γ τ.third_eq τ'.third_eq) u = ((arrowComp h τ τ').obj (v, w)).as := by
  let hs := isPairSpan_homSpaceMapOfEq h τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq
  have := hs.isEquivalence
  let E := (Functor.prod' (hoCat.map (homSpaceMapOfEq α τ.fst_eq τ'.fst_eq))
    (hoCat.map (homSpaceMapOfEq β τ.snd_eq τ'.snd_eq))).asEquivalence
  refine ⟨(E.inverse.obj (v, w)).as, ?_, ?_, rfl⟩
  · exact hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace h.fst_complete a a')
      ((CategoryTheory.Prod.fst _ _).mapIso (E.counitIso.app (v, w))))
  · exact hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace h.snd_complete b b')
      ((CategoryTheory.Prod.snd _ _).mapIso (E.counitIso.app (v, w))))

end Span

end HigherFusion

end
