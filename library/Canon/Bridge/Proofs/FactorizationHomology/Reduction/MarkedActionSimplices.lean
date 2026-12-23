/-
The action read off the gauged map on marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedActionLifts
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedActionRead
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedStandard
import Canon.FactorizationHomology.MarkedPointModule

/-!
# The simplices of the action

When a gauge of the map of the extension prescribes the morphisms of the action at the four
standard morphisms beside the marked plane, and the identifications there satisfy the associativity
and the unit law along the lifted isotopies, the lifts of the five simplices go to the action.

* `PiecesPseudo.readCell_refl`: the isomorphism at a triangle of a constant path.
* `exists_action_simplices`: the five simplices.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction Simplicial Opposite InfinityCat
open InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface Mkd2Op

namespace PiecesPseudo

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)

/-- The isomorphism of the data at the triangle of a constant path. -/
theorem readCell_refl {l m n : ℕ} {b : Fin l → Bool} {c : Fin m → Bool} {d : Fin n → Bool}
    (f : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece c)
    (g : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d)
    {R : piecesValue A b ⟶ piecesValue A c} {S : piecesValue A c ⟶ piecesValue A d}
    {T : piecesValue A b ⟶ piecesValue A d} (a : (P.val b c).obj ⟨f⟩ ⟶ R)
    (a' : (P.val c d).obj ⟨g⟩ ⟶ S) (a'' : (P.val b d).obj ⟨f ≫ g⟩ ⟶ T) :
    P.readCell rfl rfl rfl f g (Path.refl (f ≫ g)) a a' a'' =
      Groupoid.inv a'' ≫ P.comp f g (f ≫ g) rfl ≫ hcomp a a' := by
  refine congrArg (Groupoid.inv a'' ≫ ·) ?_
  exact congrArg₂ (· ≫ ·) ((congrArg (· ≫ _) ((P.val b d).map_id ⟨f ≫ g⟩)).trans
    (Category.id_comp _)) (Category.id_comp _)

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

/-- **The lifts of the simplices of the action go to the action.** -/
theorem exists_action_simplices (hV : (markedAlgebra V).HasMarkedProjections)
    {Std : Set (FamPseudoOn.markedMap hV).Prescription}
    (hStd : (FamPseudoOn.markedMap hV).IsConsistent Std)
    {h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' →
      ∀ x y, dotMaps i x ≠ dotMaps i' y}
    {r : (HalfPlane.Val σ 3 2).obj
        ⟨HalfPlane.planesMor (Disk2Op.strips ![0, 0, 1] dotMaps h).toHom.{w + 1}⟩ ≅
      DiscTuple.merge (SquareZero A M) 1}
    (hatt : (FamPseudoOn.markedMap hV).prescribed Std
      (PiecesPseudo.piecesEdge (markedHom keepsMarks_attach)) =
        (markedPlanes
            (isStable_planesPseudo (A := A) (M := M) V)).replacement hV rfl rfl _ (actPieces A M
              hM) (attachCell hM V))
    (hmul : (FamPseudoOn.markedMap hV).prescribed Std
      (PiecesPseudo.piecesEdge (markedHom keepsMarks_mulBeside)) =
        (markedPlanes
            (isStable_planesPseudo (A := A) (M := M) V)).replacement hV rfl rfl _ (actTensorPieces
              A M hA) (mulBesideCell hA V))
    (hdot : (FamPseudoOn.markedMap hV).prescribed Std
      (PiecesPseudo.piecesEdge (markedHom (keepsMarks_dotBeside h))) =
        (markedPlanes
            (isStable_planesPseudo (A := A) (M := M) V)).replacement hV rfl rfl _ (actLeftPieces A
              M hM) (dotBesideCell hM V r))
    (hempty : (FamPseudoOn.markedMap hV).prescribed Std
      (PiecesPseudo.piecesEdge (markedHom keepsMarks_emptyBeside)) =
        (markedPlanes
            (isStable_planesPseudo (A := A) (M := M) V)).replacement hV rfl rfl _ (actUnitPieces A
              M) (emptyBesideCell V))
    (hassoc : ∀ γ : Path (markedHom keepsMarks_mulBeside ≫ markedHom keepsMarks_attach)
        (markedHom (keepsMarks_dotBeside h) ≫ markedHom keepsMarks_attach),
      (∀ t, forgetFam.map (γ t).1 ≍ Mfld2Op.attachAssocPath
        (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id t) →
      ((markedPlanes
          (isStable_planesPseudo (A := A) (M := M) V)).val tripleColour oneColour).map (X := ⟨_⟩)
            (Y := ⟨_⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes
            (isStable_planesPseudo (A := A) (M := M) V)).comp (markedHom (keepsMarks_dotBeside h))
              (markedHom keepsMarks_attach) _ rfl ≫
          hcomp (dotBesideCell hM V r) (attachCell hM V) =
      (markedPlanes
          (isStable_planesPseudo (A := A) (M := M) V)).comp (markedHom keepsMarks_mulBeside)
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
      Groupoid.inv ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).unit oneColour) ≫
        ((markedPlanes
            (isStable_planesPseudo (A := A) (M := M) V)).val oneColour oneColour).map (X := ⟨_⟩) (Y
              := ⟨_⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes
            (isStable_planesPseudo (A := A) (M := M) V)).comp (markedHom keepsMarks_emptyBeside)
              (markedHom keepsMarks_attach) _ rfl ≫
          hcomp (emptyBesideCell V) (attachCell hM V) =
      eqToHom (readHom_obj_id (piecesValue_oneColour A M).symm).symm ≫
        (CellMap.readHom (piecesValue_oneColour A M).symm (piecesValue_oneColour A M).symm).map
          (Groupoid.inv (actionUnitCell A M hM)) ≫
        eqToHom (CellMap.readHom_comp _ (piecesValue_pairColour A M).symm _ _ _)) :
    ∃ tensor left assoc unit₂ unit : (Mkd2Op.{w + 1}).1 _⦋2⦌,
      (IsFirstMarkedLift tensor (OperadicNerve.triangle (Mfld2Op.attachMulHom _)
          (Mfld2Op.attachHom _ Surface.isProperAtEnd_id) (Path.refl _)) ∧
        IsFirstMarkedLift left (OperadicNerve.triangle
          (Mfld2Op.attachLeftHom _ Surface.isProperAtEnd_id)
          (Mfld2Op.attachHom _ Surface.isProperAtEnd_id) (Path.refl _)) ∧
        IsFirstMarkedLift assoc
          (OperadicNerve.homotopy (Mfld2Op.attachAssocPath _ Surface.isProperAtEnd_id)) ∧
        IsFirstMarkedLift unit₂ (OperadicNerve.triangle (Mfld2Op.besideDiskHom _)
          (Mfld2Op.attachHom _ Surface.isProperAtEnd_id) (Path.refl _)) ∧
        IsFirstMarkedLift unit
          (OperadicNerve.homotopy (Mfld2Op.attachUnitPath _ Surface.isProperAtEnd_id))) ∧
      PrOp.CarriesRightAction A M (((FamPseudoOn.markedMap hV).gauged hStd).toHom.app _ tensor)
        (((FamPseudoOn.markedMap hV).gauged hStd).toHom.app _ left)
        (((FamPseudoOn.markedMap hV).gauged hStd).toHom.app _ assoc)
        (((FamPseudoOn.markedMap hV).gauged hStd).toHom.app _ unit₂)
        (((FamPseudoOn.markedMap hV).gauged hStd).toHom.app _ unit) := by
  obtain ⟨xa, hxa⟩ := exists_attachAssoc_lift.{w + 1}
  obtain ⟨xu, hxu⟩ := exists_attachUnit_lift.{w + 1}
  obtain ⟨γa, hγa, exa⟩ := exists_partHomotopy_of_lift
    (A := coveringClass.{w + 1}.pieces markedPiece tripleColour)
    (C := coveringClass.{w + 1}.pieces markedPiece oneColour)
    isFirstMarked_tripleColour isFirstMarked_oneColour forgetFam_obj_tripleColour rfl
    (heq_forgetFam_comp forgetFam_obj_tripleColour forgetFam_obj_pairColour rfl
      forgetFam_mulBeside forgetFam_attach)
    (heq_forgetFam_comp forgetFam_obj_tripleColour forgetFam_obj_pairColour rfl
      (forgetFam_dotBeside h) forgetFam_attach) hxa
  obtain ⟨γu, hγu, exu⟩ := exists_partHomotopy_of_lift
    (A := coveringClass.{w + 1}.pieces markedPiece oneColour)
    (C := coveringClass.{w + 1}.pieces markedPiece oneColour)
    isFirstMarked_oneColour isFirstMarked_oneColour rfl rfl
    (heq_forgetFam_id rfl)
    (heq_forgetFam_comp rfl forgetFam_obj_pairColour rfl forgetFam_emptyBeside forgetFam_attach)
    hxu
  obtain ⟨R₁, a₁, h₁⟩ := (markedPlanes
      (isStable_planesPseudo (A := A) (M := M) V)).exists_replacement hV ((FamPseudoOn.markedMap
        hV).prescribed Std
    (PiecesPseudo.piecesEdge (markedHom keepsMarks_mulBeside ≫ markedHom keepsMarks_attach)))
  obtain ⟨R₂, a₂, h₂⟩ := (markedPlanes
      (isStable_planesPseudo (A := A) (M := M) V)).exists_replacement hV ((FamPseudoOn.markedMap
        hV).prescribed Std
    (PiecesPseudo.piecesEdge (markedHom (keepsMarks_dotBeside h) ≫ markedHom keepsMarks_attach)))
  obtain ⟨R₃, a₃, h₃⟩ := (markedPlanes
      (isStable_planesPseudo (A := A) (M := M) V)).exists_replacement hV ((FamPseudoOn.markedMap
        hV).prescribed Std
    (PiecesPseudo.piecesEdge (markedHom keepsMarks_emptyBeside ≫ markedHom keepsMarks_attach)))
  refine ⟨_, _, xa, _, xu,
    ⟨isFirstMarkedLift_partTriangle isFirstMarked_tripleColour isFirstMarked_pairColour
        isFirstMarked_oneColour forgetFam_obj_tripleColour forgetFam_obj_pairColour rfl
        forgetFam_mulBeside forgetFam_attach (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _),
      isFirstMarkedLift_partTriangle isFirstMarked_tripleColour isFirstMarked_pairColour
        isFirstMarked_oneColour forgetFam_obj_tripleColour forgetFam_obj_pairColour rfl
        (forgetFam_dotBeside h) forgetFam_attach (Nat.succ_pos _) (Nat.succ_pos _)
        (Nat.succ_pos _),
      hxa,
      isFirstMarkedLift_partTriangle isFirstMarked_oneColour isFirstMarked_pairColour
        isFirstMarked_oneColour rfl forgetFam_obj_pairColour rfl forgetFam_emptyBeside
        forgetFam_attach (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _),
      hxu⟩, ?_⟩
  rw [exa, exu]
  refine Eq.mpr (congr (congr (congr (congr (congrArg (PrOp.CarriesRightAction A M)
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).gauged_app_partTriangle hV hStd rfl rfl rfl
          (Path.refl _) hmul hatt h₁))
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).gauged_app_partTriangle hV hStd rfl rfl rfl
          (Path.refl _) hdot hatt h₂))
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).gauged_app_partHomotopy hV hStd rfl rfl γa h₂
          h₁))
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).gauged_app_partTriangle hV hStd rfl rfl rfl
          (Path.refl _) hempty hatt h₃))
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).gauged_app_partHomotopy hV hStd rfl rfl γu h₃
          ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).prescribed_id hV hStd
            oneColour))) ?_
  refine carriesRightAction_read hA hM (piecesValue_tripleColour A M).symm
    (piecesValue_pairColour A M).symm (piecesValue_oneColour A M).symm _ _ _ _ _ ?_ ?_
  · rw [PiecesPseudo.readCell_refl, PiecesPseudo.readCell_refl]
    exact cancel_middle (hassoc γa hγa)
  · rw [PiecesPseudo.readCell_refl]
    exact cancel_end (hunit γu hγu)
where
  cancel_middle {𝒞 : Type _} [Groupoid 𝒞] {e h r₁ r₂ u v₀ t v : 𝒞} {a₁ : e ⟶ r₁}
      {a₂ : h ⟶ r₂} {m : e ⟶ h} {c₁ : e ⟶ u} {c₂ : h ⟶ v₀} {d₁ : u ⟶ t} {d₂ : v₀ ⟶ v}
      {q : t ⟶ v} (H : m ≫ c₂ ≫ d₂ = c₁ ≫ d₁ ≫ q) :
      (Groupoid.inv a₁ ≫ m ≫ a₂) ≫ Groupoid.inv a₂ ≫ c₂ ≫ d₂ =
        (Groupoid.inv a₁ ≫ c₁ ≫ d₁) ≫ q := by
    simp [Groupoid.inv_eq_inv, H]
  cancel_end {𝒞 : Type _} [Groupoid 𝒞] {e o h r v₀ v : 𝒞} {u : e ⟶ o} {a : h ⟶ r}
      {m : e ⟶ h} {c : h ⟶ v₀} {d : v₀ ⟶ v} {q : o ⟶ v}
      (H : Groupoid.inv u ≫ m ≫ c ≫ d = q) :
      (Groupoid.inv u ≫ m ≫ a) ≫ Groupoid.inv a ≫ c ≫ d = q := by
    simpa [Groupoid.inv_eq_inv] using H

end FactorizationHomology.Bridge

end
