/-
Marked factorization homology from prescriptions and the readings of the standard simplices.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedActionSimplices
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedAlgebraProjections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedChart
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedExtensionHomology
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedGauge
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.MarkedFusing

/-!
# Existence from prescriptions

A gauge of the map of the extension with the morphisms of the action at the standard morphisms
beside the marked plane is factorization homology with the coefficients of the module once the
four laws hold, the tensor product is sent beside the marked plane and the planes without marks
give the algebra; every chart then has a pushforward.

* `CellMap.gauged_app_edge_of_prescribed`: the map gauged at an edge.
* `PiecesPseudo.edge_replacement`, `readObj_of_app_edge`: the edge of a prescription and its end.
* `exists_marked_of_prescriptions`: the map and the pushforward.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction Simplicial Opposite InfinityCat
open InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface Mkd2Op

/-- The map gauged at an edge, in the replacement there. -/
theorem CellMap.gauged_app_edge_of_prescribed {k : Type w} [CommRing k] {K : SSet.{w + 2}}
    {D : CellMap k K} {Std : Set D.Prescription} (hStd : D.IsConsistent Std) {a b : K _⦋0⦌}
    {e : SSet.Edge a b} {r : D.Replacement e} (h : D.prescribed Std e = r) :
    (D.gauged hStd).toHom.app (op ⦋1⦌) e.edge = PrOp.edge r.1 := by
  subst h
  exact (D.gauged hStd).toHom_app_edge e

/-- The value at the end of an edge with a known value. -/
theorem readObj_of_app_edge {k : Type w} [CommRing k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
    {X Y : {_X : coveringClass.{w + 1}.Wide // True}} (f : X.1 ⟶ Y.1) {X' Y' : PrOp.Fam.{w} k}
    (g : X' ⟶ Y')
    (h : 𝔾.app (op ⦋1⦌) (partEdge (P := coveringPart.{w}) f).edge = PrOp.edge g) :
    readObj (markedData 𝔾) Y = Y' :=
  congrArg Arr.tgt (arr_markedData f g h)

namespace PiecesPseudo

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)
  (hV : P.toMarkedPseudo.HasMarkedProjections)

/-- A prescription has the edge of the morphism that it prescribes. -/
theorem edge_replacement {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d)
    (R : piecesValue A c ⟶ piecesValue A d) (a : (P.val c d).obj ⟨f⟩ ⟶ R) :
    PrOp.edge (P.replacement hV rfl rfl f R a).1 = PrOp.edge R :=
  CellMap.edge_replacementOfArr _ _ _ _ _

end PiecesPseudo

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

/-- **Marked factorization homology from prescriptions.** -/
theorem exists_marked_of_prescriptions (hV : (markedAlgebra V).HasMarkedProjections)
    {Std : Set (FamPseudoOn.markedMap hV).Prescription}
    (hStd : (FamPseudoOn.markedMap hV).IsConsistent Std)
    {h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' →
      ∀ x y, dotMaps i x ≠ dotMaps i' y}
    {r : (HalfPlane.Val σ 3 2).obj
        ⟨HalfPlane.planesMor (Disk2Op.strips ![0, 0, 1] dotMaps h).toHom.{w + 1}⟩ ≅
      DiscTuple.merge (SquareZero A M) 1}
    (hatt : (FamPseudoOn.markedMap hV).prescribed Std
      (PiecesPseudo.piecesEdge (markedHom keepsMarks_attach)) =
        (markedPlanes (isStable_planesPseudo V)).replacement hV rfl rfl _
          (actPieces A M hM) (attachCell hM V))
    (hmul : (FamPseudoOn.markedMap hV).prescribed Std
      (PiecesPseudo.piecesEdge (markedHom keepsMarks_mulBeside)) =
        (markedPlanes (isStable_planesPseudo V)).replacement hV rfl rfl _
          (actTensorPieces A M hA) (mulBesideCell hA V))
    (hdot : (FamPseudoOn.markedMap hV).prescribed Std
      (PiecesPseudo.piecesEdge (markedHom (keepsMarks_dotBeside h))) =
        (markedPlanes (isStable_planesPseudo V)).replacement hV rfl rfl _
          (actLeftPieces A M hM) (dotBesideCell hM V r))
    (hempty : (FamPseudoOn.markedMap hV).prescribed Std
      (PiecesPseudo.piecesEdge (markedHom keepsMarks_emptyBeside)) =
        (markedPlanes (isStable_planesPseudo V)).replacement hV rfl rfl _
          (actUnitPieces A M) (emptyBesideCell V))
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
    (hbeside : SendsMulBesideMarkedToTensor
      ((Disk2MkdOp.{w + 1}).ι ≫ ((FamPseudoOn.markedMap hV).gauged hStd).toHom) A M)
    (hdisk : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ Mkd2Op.unmarked ≫
      ((FamPseudoOn.markedMap hV).gauged hStd).toHom) A θ)
    {S : Surface.{w + 1} false} (e : Surface.plane.{w + 1} false ⟶ S) :
    ∃ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (D : Pr.{w, w, w+1} k)
      (i : M.carrier ⥤ D.carrier),
      IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ ∧ IsPointPushforward 𝔾 e M D i := by
  have hext : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k)
      (FamPseudoOn.markedMap hV).toHom :=
    (congrArg (IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k))
      (CellMap.toHom_ofHom ((FamPseudoOn.markedExtension hV).toMkd2Map fun _ => trivial))).mpr
      (FamPseudoOn.isMarkedSurfaceFactorizationHomology_markedExtension hV
        (markedPlanes (isStable_planesPseudo V)).toMarkedPseudo_isMarkedFusing)
  have hFH := CellMap.isMarkedSurfaceFactorizationHomology_gauged
    (FamPseudoOn.markedMap hV) hStd hext
  obtain ⟨tensor, left, assoc, unit₂, unit, hlifts, hact⟩ := exists_action_simplices hA hM hV hStd
    hatt hmul hdot hempty hassoc hunit
  obtain ⟨γl, hγl, xl, hxl⟩ := exists_centreLoop_lift.{w + 1}
  obtain ⟨γt, hγt, xt, hxt⟩ := exists_centreTurn_lift.{w + 1}
  obtain ⟨pl, hpl, exl⟩ := exists_partHomotopy_of_lift
    (A := coveringClass.{w + 1}.pieces markedPiece pairColour)
    (C := coveringClass.{w + 1}.pieces markedPiece oneColour)
    isFirstMarked_pairColour isFirstMarked_oneColour forgetFam_obj_pairColour rfl
    forgetFam_attach forgetFam_attach hxl
  obtain ⟨pt, hpt, ext'⟩ := exists_partHomotopy_of_lift
    (A := coveringClass.{w + 1}.pieces markedPiece oneColour)
    (C := coveringClass.{w + 1}.pieces markedPiece oneColour)
    isFirstMarked_oneColour isFirstMarked_oneColour rfl rfl (heq_forgetFam_id rfl)
    (heq_forgetFam_id rfl) hxt
  have hunit₀ := (markedPlanes (isStable_planesPseudo V)).prescribed_id hV hStd oneColour
  have hM₀ : readObj (markedData ((FamPseudoOn.markedMap hV).gauged hStd).toHom)
      ⟨coveringClass.{w + 1}.pieces markedPiece oneColour, trivial⟩ = PrOp.Fam.single M :=
    (readObj_of_app_edge
      (X := ⟨coveringClass.{w + 1}.pieces markedPiece pairColour, trivial⟩)
      (Y := ⟨coveringClass.{w + 1}.pieces markedPiece oneColour, trivial⟩)
      (markedHom keepsMarks_attach) (actPieces A M hM)
      ((CellMap.gauged_app_edge_of_prescribed hStd hatt).trans
        ((markedPlanes (isStable_planesPseudo V)).edge_replacement hV _ _ _))).trans
      (piecesValue_oneColour A M)
  obtain ⟨D, i, hi⟩ := exists_isPointPushforward hFH.2.2.1.1 e M hM₀
  refine ⟨_, D, i, ⟨hFH, hdisk, ⟨⟨⟨tensor, hlifts.1.mem_disk2MkdOp⟩,
    ⟨left, hlifts.2.1.mem_disk2MkdOp⟩, ⟨assoc, hlifts.2.2.1.mem_disk2MkdOp⟩,
    ⟨unit₂, hlifts.2.2.2.1.mem_disk2MkdOp⟩, ⟨unit, hlifts.2.2.2.2.mem_disk2MkdOp⟩,
    ⟨xl, hxl.mem_disk2MkdOp⟩,
    ⟨hlifts.1, hlifts.2.1, hlifts.2.2.1, hlifts.2.2.2.1, hlifts.2.2.2.2, γl, hγl, hxl⟩, hact,
      ⟨hM, ?_⟩⟩, hbeside, ⟨θ, hdisk⟩, hFH.2.1⟩, xt, ⟨γt, hγt, hxt⟩, ?_⟩, hi⟩
  · change ((FamPseudoOn.markedMap hV).gauged hStd).toHom.app _ xl = _
    rw [exl]
    exact ((markedPlanes (isStable_planesPseudo V)).gauged_app_partHomotopy hV hStd rfl rfl pl
      hatt hatt).trans (hloop pl fun t => (hpl t).trans (heq_of_eq (hγl t)))
  · rw [ext']
    exact ((markedPlanes (isStable_planesPseudo V)).gauged_app_partHomotopy hV hStd rfl rfl pt
      hunit₀ hunit₀).trans (hturn pt fun t => (hpt t).trans (heq_of_eq (hγt t)))

end FactorizationHomology.Bridge

end
