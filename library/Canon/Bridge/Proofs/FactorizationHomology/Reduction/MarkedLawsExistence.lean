/-
Marked factorization homology from prescriptions without marks and the laws of the readings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedBesideSimplices
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPrescribedExistence
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedStandardPrescriptions

/-!
# Existence from the laws of the readings

Prescriptions at edges out of families without marks that make the planes without marks the
algebra extend by the standard ones beside the marked plane, so the laws of the readings there
give marked factorization homology with a pushforward at every chart.

* `exists_marked_of_laws`: the map and the pushforward.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction Simplicial Opposite InfinityCat
open InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface Mkd2Op

variable {k : Type w} [Field k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [MonoidalRightAction A.carrier M.carrier]
  [Pr.IsRightModuleCategory k A M]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
  (hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
  [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}
  {V : HalfPlane.ValComparison σ ψ}

/-- **Marked factorization homology from the laws of the readings.** -/
theorem exists_marked_of_laws (hV : (markedAlgebra V).HasMarkedProjections)
    {h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' →
      ∀ x y, dotMaps i x ≠ dotMaps i' y}
    {r : (HalfPlane.Val σ 3 2).obj
        ⟨HalfPlane.planesMor (Disk2Op.strips ![0, 0, 1] dotMaps h).toHom.{w + 1}⟩ ≅
      DiscTuple.merge (SquareZero A M) 1}
    (hassoc : ∀ γ : Path (markedHom keepsMarks_mulBeside ≫ markedHom keepsMarks_attach)
        (markedHom (keepsMarks_dotBeside h) ≫ markedHom keepsMarks_attach),
      (∀ t, forgetFam.map (γ t).1 ≍ Mfld2Op.attachAssocPath
        (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id t) →
      ((markedPlanes (isStable_planesPseudo V)).val tripleColour oneColour).map
          (X := ⟨_⟩) (Y := ⟨_⟩) (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes (isStable_planesPseudo V)).comp (markedHom (keepsMarks_dotBeside h))
          (markedHom keepsMarks_attach) _ rfl ≫
          hcomp (dotBesideCell hM V r) (attachCell hM V) =
      (markedPlanes (isStable_planesPseudo V)).comp (markedHom keepsMarks_mulBeside)
          (markedHom keepsMarks_attach) _ rfl ≫
        hcomp (mulBesideCell hA V) (attachCell hM V) ≫
          eqToHom (CellMap.readHom_comp (piecesValue_tripleColour A M).symm
            (piecesValue_pairColour A M).symm (piecesValue_oneColour A M).symm _ _).symm ≫
          (CellMap.readHom (piecesValue_tripleColour A M).symm
            (piecesValue_oneColour A M).symm).map (actionAssocCell A M hA hM) ≫
          eqToHom (CellMap.readHom_comp _ (piecesValue_pairColour A M).symm _ _ _))
    (hunit : ∀ γ : Path (𝟙 (coveringClass.{w + 1}.pieces markedPiece.{w + 1} oneColour))
        (markedHom keepsMarks_emptyBeside ≫ markedHom keepsMarks_attach),
      (∀ t, forgetFam.map (γ t).1 ≍ Mfld2Op.attachUnitPath
        (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id t) →
      Groupoid.inv ((markedPlanes (isStable_planesPseudo V)).unit oneColour) ≫
        ((markedPlanes (isStable_planesPseudo V)).val oneColour oneColour).map
          (X := ⟨_⟩) (Y := ⟨_⟩) (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes (isStable_planesPseudo V)).comp (markedHom keepsMarks_emptyBeside)
          (markedHom keepsMarks_attach) _ rfl ≫
          hcomp (emptyBesideCell V) (attachCell hM V) =
      eqToHom (readHom_obj_id (piecesValue_oneColour A M).symm).symm ≫
        (CellMap.readHom (piecesValue_oneColour A M).symm (piecesValue_oneColour A M).symm).map
          (Groupoid.inv (actionUnitCell A M hM)) ≫
        eqToHom (CellMap.readHom_comp _ (piecesValue_pairColour A M).symm _ _ _))
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)
    (hloop : ∀ γ : Path (markedHom keepsMarks_attach) (markedHom keepsMarks_attach),
      (∀ t, forgetFam.map (γ t).1 ≍ Mfld2Op.centreLoop.{w + 1} t) →
      PrOp.homotopy (Groupoid.inv (attachCell hM V) ≫
        ((markedPlanes (isStable_planesPseudo V)).val pairColour oneColour).map
          (X := ⟨_⟩) (Y := ⟨_⟩) (Path.Homotopic.Quotient.mk γ) ≫ attachCell hM V) =
        PrOp.homotopy (monodromyCell A M hM E))
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}
    (hturn : ∀ γ : Path (𝟙 (coveringClass.{w + 1}.pieces markedPiece.{w + 1} oneColour)) (𝟙 _),
      (∀ t, forgetFam.map (γ t).1 ≍ Mfld2Op.centreTurn.{w + 1} (1 - t)) →
      PrOp.homotopy (Groupoid.inv ((markedPlanes (isStable_planesPseudo V)).unit oneColour) ≫
        ((markedPlanes (isStable_planesPseudo V)).val oneColour oneColour).map
          (X := ⟨_⟩) (Y := ⟨_⟩) (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes (isStable_planesPseudo V)).unit oneColour) =
        PrOp.homotopy (twistCell M φ))
    {Std₀ : Set (FamPseudoOn.markedMap hV).Prescription}
    (h₀ : (FamPseudoOn.markedMap hV).IsConsistent Std₀)
    (hU : ∀ q ∈ Std₀, ∀ (n : ℕ) (c : Fin n → Bool), (∃ i, c i = true) →
      q.1 ≠ PiecesPseudo.piecesVertex c)
    (hdisk : ∀ (Std : Set (FamPseudoOn.markedMap hV).Prescription)
      (hStd : (FamPseudoOn.markedMap hV).IsConsistent Std), Std₀ ⊆ Std →
      IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ Mkd2Op.unmarked ≫
        ((FamPseudoOn.markedMap hV).gauged hStd).toHom) A θ)
    (hY : pair A A = piecesValue (SquareZero.sideValue A M) fun _ : Fin 2 => false)
    (hZ : PrOp.Fam.single A = piecesValue (SquareZero.sideValue A M) fun _ : Fin 1 => false)
    {g : coveringClass.{w + 1}.pieces markedPiece pairColour ⟶
      coveringClass.pieces markedPiece (fun _ : Fin 1 => false)}
    {g' : coveringClass.{w + 1}.pieces markedPiece tripleColour ⟶
      coveringClass.pieces markedPiece (fun _ : Fin 2 => false)}
    {m : coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin 2 => false) ⟶
      coveringClass.pieces markedPiece (fun _ : Fin 1 => false)}
    (b : ((markedPlanes (isStable_planesPseudo V)).val pairColour fun _ => false).obj ⟨g⟩ ⟶
      (CellMap.readHom (piecesValue_pairColour A M).symm hZ).obj (Hom.proj (pair M A) 1))
    (b' : ((markedPlanes (isStable_planesPseudo V)).val tripleColour fun _ => false).obj ⟨g'⟩ ⟶
      (CellMap.readHom (piecesValue_tripleColour A M).symm hY).obj (Hom.tripleSndThd M A A))
    {c : ((markedPlanes (isStable_planesPseudo V)).val (fun _ => false) fun _ => false).obj ⟨m⟩ ⟶
      (CellMap.readHom hY hZ).obj (tensorHom A hA)}
    (hc : (markedPlanes (isStable_planesPseudo V)).prescription hV m _ c ∈ Std₀)
    (he : markedHom keepsMarks_mulBeside ≫ g = g' ≫ m)
    (he' : actTensorPieces A M hA ≫
        (CellMap.readHom (piecesValue_pairColour A M).symm hZ).obj (Hom.proj (pair M A) 1) =
      (CellMap.readHom (piecesValue_tripleColour A M).symm hY).obj (Hom.tripleSndThd M A A) ≫
        (CellMap.readHom hY hZ).obj (tensorHom A hA))
    (hbeside : (markedPlanes (isStable_planesPseudo V)).comp
        (markedHom keepsMarks_mulBeside) g _ rfl ≫
        hcomp (mulBesideCell hA V) b ≫ eqToHom he' =
      eqToHom (by rw [he]) ≫ (markedPlanes (isStable_planesPseudo V)).comp g' m _ rfl ≫ hcomp b' c)
    (hlifts : IsMulBesideLifts
      (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam tripleColour))
        (Y := wideObj (markedFam pairColour)) (Z := wideObj (markedFam fun _ : Fin 1 => false))
        (markedHom keepsMarks_mulBeside) g (Path.refl _)).simplex
      (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam tripleColour))
        (Y := wideObj (markedFam fun _ : Fin 2 => false))
        (Z := wideObj (markedFam fun _ : Fin 1 => false)) g' m (Path.refl _)).simplex)
    {S : Surface.{w + 1} false} (e : Surface.plane.{w + 1} false ⟶ S) :
    ∃ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (D : Pr.{w, w, w+1} k)
      (i : M.carrier ⥤ D.carrier),
      IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ ∧ IsPointPushforward 𝔾 e M D i := by
  obtain ⟨Std, hStd, hsub, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    (markedPlanes (isStable_planesPseudo V)).exists_isConsistent_standard hV h₀ hU
      (attachCell hM V) (mulBesideCell hA V) (dotBesideCell hM V r) (emptyBesideCell V) b b'
      ((markedPlanes (isStable_planesPseudo V)).comp (markedHom keepsMarks_mulBeside) g
        (markedHom keepsMarks_mulBeside ≫ g) rfl ≫ hcomp (mulBesideCell hA V) b)
  have p := fun {a b : (Mkd2Op.{w + 1}).1 _⦋0⦌} {e : SSet.Edge a b}
    {q : (FamPseudoOn.markedMap hV).Replacement e} hq =>
      CellMap.prescribed_eq hStd (a := a) (b := b) (e := e) (r := q) hq
  exact exists_marked_of_prescriptions hA hM hV hStd (p h₁) (p h₂) (p h₃) (p h₄) hassoc hunit E
    hloop hturn
    (sendsMulBesideMarkedToTensor_gauged hV hStd hA he (piecesValue_tripleColour A M).symm
      (piecesValue_pairColour A M).symm hY hZ he' hbeside (p h₂) (p h₅) (p h₆) (p (hsub hc))
      (p h₇) hlifts)
    (hdisk Std hStd hsub) e

end FactorizationHomology.Bridge

end
