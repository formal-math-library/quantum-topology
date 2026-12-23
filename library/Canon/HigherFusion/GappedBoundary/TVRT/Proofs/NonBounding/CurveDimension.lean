/-
The value of a framed theory of curves at the circle is the dimension of its value at the point.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CircleClasses
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction
import Canon.FusionFieldTheory.Proofs.Powers.FamilyValue
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.CircleCurve
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable

/-!
# The dimension of the value at the point

Let a framed field theory of dimension one take values in a symmetric monoidal complete Segal
space.  For every exact pairing at its value at the point, coevaluation, braiding and evaluation
compose to a morphism in the class of the value at the framed unit circle.

## Main results

* `FurtherProofs.TVRT.arrowClass_dimension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CobordismLow.DimensionOne (Index levelEdge arrowLevel modelUnit)
open CobordismLow.Local (model)
open CobordismGeneral.Assembly (framesPoint)
open HigherBord FusionFieldTheory FusionFieldTheory.CircleValue
open FusionFieldTheory.Dualizable (arrowClass)

noncomputable section

namespace FurtherProofs.TVRT

/-- The class of the arrow of an edge is that of the edge. -/
theorem arrowClass_homOfEdge {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    arrowClass hX (hoCat.homOfEdge e hs ht) = SSet.π₀.mk e :=
  (congrArg (fun u => (HoPoint.arrow u).edgeClass)
    (hoCat.lift_map_homMk _ _ _ _ (hoCat.edgeArrow X e hs ht))).trans
      ((congrArg HoArrow.edgeClass (HoArrow.mk_point_eq_ofEdge e hs ht)).trans
        (HoArrow.edgeClass_ofEdge e))

/-- Composing with isomorphisms on both sides keeps the class of a morphism. -/
theorem arrowClass_conj {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} (hX : IsCompleteNFoldSegal X)
    {p q r s : hoCat X} (i : p ≅ q) (f : q ⟶ r) (j : r ≅ s) :
    arrowClass hX (x := p.as) (y := s.as) (i.hom ≫ f ≫ j.hom) =
      arrowClass hX (x := q.as) (y := r.as) f :=
  (@Dualizable.arrowClass_comp_left _ _ hX _ _ _ i.hom i.isIso_hom _).trans
    (@Dualizable.arrowClass_comp_right _ _ hX _ _ _ f j.hom j.isIso_hom)

/-- Braided functors keep the composite of coevaluation, braiding and evaluation. -/
theorem mapExactPairing_dimension {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] (X Y : C)
    [p : ExactPairing X Y] :
    (Functor.Monoidal.mapExactPairing F X Y).coevaluation' ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
        (Functor.Monoidal.mapExactPairing F X Y).evaluation' =
      ε F ≫ F.map (p.coevaluation' ≫ (β_ X Y).hom ≫ p.evaluation') ≫ η F := by
  have hc : (Functor.Monoidal.mapExactPairing F X Y).coevaluation' =
      ε F ≫ F.map p.coevaluation' ≫ δ F X Y := rfl
  have he : (Functor.Monoidal.mapExactPairing F X Y).evaluation' =
      μ F Y X ≫ F.map p.evaluation' ≫ η F := rfl
  simp [hc, he, Functor.map_braiding]

variable {L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- The comparison with the model, level by level. -/
theorem app_app_modelUnit (d : Index) : ((modelUnit L).app d.1).app d.2 =
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app d := by
  simp [modelUnit]

/-- The edge of the image in the model of a vertex of level one is the image of its edge. -/
theorem levelEdge_modelUnit (e : ((Functor.uncurry.obj L).obj (Index.mk 1 1)) _⦋0⦌) :
    levelEdge (G := model L) (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app
        (Index.mk 1 1)).app (op ⦋0⦌) e) =
      ((Dualizable.levelsMap ((modelUnit L).app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌)
        (levelEdge (G := Functor.uncurry.obj L) e) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).naturality arrowLevel) (op ⦋0⦌)) e
  exact h.symm

/-- The value of a theory of curves with a frame as field at a framed curve. -/
theorem evalAt_core (w : (coherentNat (CobordismLow.Opens.fieldBord
      (Canon.Bordism.frameType 1 1)) (Functor.uncurry.obj L)) _⦋0⦌)
    (b : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌) :
    (symmMonoidalFun.evalAt L (op fun _ => ⦋1⦌) b).app (op ⦋0⦌)
        ((TwoDim.fromFieldModel L).app (op ⦋0⦌) w) =
      (coherentNat.evalAt (Index.mk 1 1) (((TwoDim.toFrames 1).app (Index.mk 1 1)).app
        (op ⦋0⦌) b)).app (op ⦋0⦌) w :=
  congrArg (fun t => t.app (op ⦋0⦌) w) (coherentNat.precomp_evalAt _ (Index.mk 1 1) _)

variable (hL : IsSymmetricMonoidalComplete L)
  [MonoidalCategory (hoCat (L.obj (1 : ℕ)))] [SymmetricCategory (hoCat (L.obj (1 : ℕ)))]

/-- **The value at the framed circle is the dimension of the value at the point**: for every exact
pairing at the value at the point, the value at the circle is in the class of the composite of
coevaluation, braiding and evaluation. -/
theorem arrowClass_dimension (hI : Nonempty (InducedComparisons L))
    (T : (symmMonoidalFun (PBordFrGamma 1 1) L).Obj) {X Y : hoCat (L.obj (1 : ℕ))}
    (p : ExactPairing X Y)
    (hX : SSet.π₀.mk X.as = SSet.π₀.mk ((PBordFrGamma.evalPoint 1 L).app (op ⦋0⦌) T)) :
    arrowClass (hL.2 (1 : ℕ)) (x := (𝟙_ (hoCat (L.obj (1 : ℕ)))).as)
        (y := (𝟙_ (hoCat (L.obj (1 : ℕ)))).as)
        (p.coevaluation' ≫ (β_ X Y).hom ≫ p.evaluation') =
      SSet.π₀.mk (levelEdge (G := Functor.uncurry.obj L)
        ((symmMonoidalFun.evalAt L (op fun _ => ⦋1⦌) cutCircle).app (op ⦋0⦌) T)) := by
  have hT := CobordismLow.DimensionOne.isSymmetricMonoidalComplete_model hL
  let := (hoSymmMonoidal hT.1).1
  let := (hoSymmMonoidal hT.1).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hT.1
  let Φ := hoCat.map ((modelUnit L).app (1 : ℕ))
  obtain ⟨br⟩ := InducedComparisons.nonempty_braided_map hI hL.1 ⟨h⟩ (modelUnit L)
  let _ : Φ.Braided := br
  let _ : ExactPairing X Y := p
  obtain ⟨c, hc⟩ := (TwoDim.isWeakEquivalence_fromFieldModel L hL).bijective_mapπ₀.2 (SSet.π₀.mk T)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have hval : ∀ (d : Index) (q : (curves.obj d) _⦋0⦌),
      SSet.π₀.mk (((strictHom w).app d).app (op ⦋0⦌) q) =
        SSet.π₀.mk (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app d).app (op ⦋0⦌)
          ((coherentNat.evalAt d q).app (op ⦋0⦌) w)) := fun d q => by
    have h := (isHomotopic_strictHom_familyTheory (fun d => (hL.2 d.1).2.1 d.2.unop)
      (SSet.const w : Δ[0] ⟶ _) d q).π₀_mk_eq (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    rw [strictHom_familyTheory_const] at h
    simpa [Canon.mapSpace.proj] using h
  -- the strict values of the theory at the point and at the circle
  have hpt : SSet.π₀.mk ((coherentNat.evalAt (Index.mk 1 0) (framesPoint 1)).app (op ⦋0⦌) w) =
      SSet.π₀.mk X.as :=
    ((congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (TwoDim.fromFieldModel_evalPoint L) (op ⦋0⦌)) w)).symm.trans
        (Bridge.π₀_mk_app_eq (PBordFrGamma.evalPoint 1 L) hc)).trans hX.symm
  have hci : SSet.π₀.mk ((coherentNat.evalAt (Index.mk 1 1) (((TwoDim.toFrames 1).app
      (Index.mk 1 1)).app (op ⦋0⦌) cutCircle)).app (op ⦋0⦌) w) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt L (op fun _ => ⦋1⦌) cutCircle).app (op ⦋0⦌) T) :=
    (congrArg SSet.π₀.mk (evalAt_core w cutCircle)).symm.trans
      (Bridge.π₀_mk_app_eq (symmMonoidalFun.evalAt L (op fun _ => ⦋1⦌) cutCircle) hc)
  obtain ⟨hA⟩ : Nonempty (valueClass (strictHom w) (framesPoint 1) ≅ Φ.obj X) :=
    CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq ((hval (Index.mk 1 0) (framesPoint 1)).trans
      ((Bridge.π₀_mk_app_eq _ hpt).trans (congrArg SSet.π₀.mk (congrArg
        (fun t => t.app (op ⦋0⦌) X.as) (app_app_modelUnit (L := L)
          (Index.mk 1 0)).symm))))
  obtain ⟨υ₀, υ₁, hυ⟩ := exists_circle_halves (CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hL)) h (strictHom w)
      (ContinuousMap.const _ PUnit.unit) rfl
  have hυ := (hυ (Functor.Monoidal.mapExactPairing Φ X Y) hA).2
  rw [mapExactPairing_dimension] at hυ
  refine (CobordismLow.DimensionOne.isWeakEquivalence_modelUnit L (1 : ℕ) _).bijective_mapπ₀.1
    ((Dualizable.arrowClass_map (hL.2 (1 : ℕ)) (hT.2 (1 : ℕ)) ((modelUnit L).app (1 : ℕ))
      _).symm.trans ?_)
  refine ((arrowClass_conj (hT.2 (1 : ℕ)) υ₀.symm _ υ₁).trans (arrowClass_conj (hT.2 (1 : ℕ))
    (Functor.Monoidal.εIso Φ) _ (Functor.Monoidal.εIso Φ).symm)).symm.trans ?_
  refine (congrArg (arrowClass (hT.2 (1 : ℕ)) (x := _) (y := _)) hυ.symm).trans
    ((arrowClass_homOfEdge (hT.2 (1 : ℕ)) _ _ _).trans ?_)
  rw [← toFrames_cutCircle]
  exact (Bridge.π₀_mk_app_eq ((model L).map arrowLevel) ((hval (Index.mk 1 1) _).trans
    (Bridge.π₀_mk_app_eq _ hci))).trans
      ((congrArg SSet.π₀.mk (levelEdge_modelUnit _)).trans (SSet.mapπ₀_mk _ _).symm)

end FurtherProofs.TVRT
