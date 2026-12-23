/-
The closings of the surfaces with the rows of fingers.
-/
import Canon.DGGPR.StateSpace.Proofs.Handle.Model
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Test
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Values

/-!
# Closings

With an epimorphic leg every coupon into loops beside the bundle of a finger, or of two fingers,
has a closing: a coupon on linking feet whose drawing outside the handlebody is a test that sees
the fillings through the trace of their readings against the form of the coupon.

## Main results

* `FieldTheoryResults.DGGPR.exists_testValue_linkPart`: the tests of coupons on linking feet.
* `FieldTheoryResults.DGGPR.hasClosings_fingerRow`, `FieldTheoryResults.DGGPR.hasClosings_pairFingerRow`:
  **the closings**.
-/

open CategoryTheory MonoidalCategory RibbonGraphB TensorCat Canon Canon.SpinTQFT
  DGGPR DGGPR.Spanning DGGPR.StateSpace DGGPR.Universal
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (footColour linkRow holeRow linkLanesValue capHoleValue
  capArchValue)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink} {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k} {L : CobordismLaws C}

omit [MonoidalLinear k C] in
/-- **The tests of coupons on linking feet.** -/
theorem exists_testValue_linkPart (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hD : D ≠ 0) (hdm : dm ≠ 0)
    (R : FreeMonoidalCategory (C × Bool))
    (h : ∃ j, Projective ((RibbonDiagramB.ends R).get j).1) :
    ∃ c : k, c ≠ 0 ∧ ∀ (Y : ℕ → C)
      (f : RibbonDiagramB.obj R ⟶ labelObj (footColour Y Y) (linkRow (g + 1))),
      ∃ N : (⟨rowSurface g s (RibbonDiagramB.ends R)⟩ : Cob L) ⟶ 𝟙_ (Cob L),
        ∀ (X : ℕ → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j)),
          ∃ U : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C),
            (∀ e, U.presentedVal ht.1 (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
              (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
                (f ≫ eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1)))) ▷
                    labelObj (footColour X Y) (holeRow (g + 1)) ≫
                  (linkLanesValue X Y (g + 1) ≫ capHoleValue X Y (g + 1) ≫
                    capArchValue X Y (g + 1)) ≫ eqToHom Boundary.evalObj_empty.symm) ∧
            ∃ hP : isProjective C (levelBoundary g R (footColour X Y)).evalObj,
              testValue (τ := value hZ.congr) N
                  (rowClass L (value hZ.congr) g s h (fun j => X j) φ) =
                c * t ⟨_, hP⟩ (U.presentedVal ht.1 (isCentred_levelBoundary g R _)
                    Boundary.isCentred_empty ≫ eqToHom Boundary.evalObj_empty ≫ φ ≫
                  eqToHom (evalObj_levelBoundary g R X Y).symm) := by
  obtain ⟨c, hc, hN⟩ := exists_testValue_eq_trace_level (s := s) (Lw := L) hZ hI ht hD hdm
  refine ⟨c, hc, fun Y f => ?_⟩
  obtain ⟨Γ, hΓ⟩ := exists_linkDiagram g R Y Y ht.1 f
  refine ⟨Cob.homMk (T := 𝟙_ (Cob L))
    (rowCofilling g s (RibbonDiagramB.ends R) (rowPoints_eq_rowLevel_pts R _) Γ
      (notMem_solid_of_linkDiagram g s R Γ hΓ (isClear_linkPart R Y Y f)))
    (isAdmissible_rowCofilling _ _ Γ _), fun X φ => ?_⟩
  obtain ⟨U, hU, hUval⟩ := exists_upperDiagram g R X Y ht.1
    (f ≫ eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1))))
  rw [linkPart_eq g R Y Y X f _ (labelRow_linkRow Y X Y (g + 1))] at hU
  obtain ⟨hP, hv⟩ := hN R h (rowPoints_eq_rowLevel_pts R _) Γ hΓ (isClear_linkPart R Y Y f)
    X Y φ U hU
  exact ⟨U, hUval, hP, hv⟩

/-- **The closings of a finger.** -/
theorem hasClosings_fingerRow (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hD : D ≠ 0) (hdm : dm ≠ 0)
    (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {G : C}
    (hG : Epi (toRightCoendLeg i G)) (A : (isProjective C).FullSubcategory) :
    HasClosings (L := L) (g := g) (value hZ.congr) s i w t (P := modelBundle A)
      (couponReading k i g (fingerRow A.obj)) (exists_projective_fingerRow A.property) := by
  set R := RibbonDiagramB.listRow (fingerRow A.obj)
  obtain ⟨c, hc, hN⟩ := exists_testValue_linkPart (s := s) (g := g) (L := L) hZ hI ht hD hdm R
    (exists_projective_fingerRow A.property)
  refine ⟨c, hc, fun Y q => ?_⟩
  obtain ⟨f, hf⟩ := exists_linkCoupon_couponReading g R ht hw hnd (Y := fun _ => G) (fun _ => hG)
    (isProjective_rowObj (fingerRow A.obj) ⟨(A.obj, true), List.mem_cons_self, A.property⟩)
    (modelBundle A).property (closingForm i w (g + 1) Y q)
  obtain ⟨N, hN⟩ := hN (fun _ => G) f
  refine ⟨N, fun X φ => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X' : ℕ → C, (fun j : Fin (g + 1) => X' j) = X :=
    ⟨Function.extend Fin.val X fun _ => G, funext fun j => Fin.val_injective.extend_apply X _ j⟩
  obtain ⟨U, hU, hP, hv⟩ := hN X φ
  exact hv.trans (congrArg (c * ·) (hf X φ U hU hP))

/-- **The closings of two fingers.** -/
theorem hasClosings_pairFingerRow (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hD : D ≠ 0) (hdm : dm ≠ 0)
    (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {G : C}
    (hG : Epi (toRightCoendLeg i G)) (A B : (isProjective C).FullSubcategory) :
    HasClosings (L := L) (g := g) (value hZ.congr) s i w t
      (P := ⟨(modelBundle A).obj ⊗ (modelBundle B).obj,
        (ht.2.1.2 _ (modelBundle B).obj (modelBundle A).property).1⟩)
      (pairReading k i g (fingerRow B.obj) (fingerRow A.obj))
      (exists_projective_pairFingerRow A.obj B.property) := by
  set R := RibbonDiagramB.listRow (fingerRow B.obj)
  set R' := RibbonDiagramB.listRow (fingerRow A.obj)
  obtain ⟨c, hc, hN⟩ := exists_testValue_linkPart (s := s) (g := g) (L := L) hZ hI ht hD hdm
    (R.tensor R') (exists_projective_pairFingerRow A.obj B.property)
  refine ⟨c, hc, fun Y q => ?_⟩
  obtain ⟨f, hf⟩ := exists_linkCoupon_pairReading g R R' ht hw hnd (Y := fun _ => G)
    (fun _ => hG)
    (isProjective_rowObj (fingerRow B.obj ++ fingerRow A.obj)
      ⟨(B.obj, true), List.mem_cons_self, B.property⟩)
    (ht.2.1.2 _ (modelBundle B).obj (modelBundle A).property).1 (closingForm i w (g + 1) Y q)
  obtain ⟨N, hN⟩ := hN (fun _ => G) f
  refine ⟨N, fun X φ => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X' : ℕ → C, (fun j : Fin (g + 1) => X' j) = X :=
    ⟨Function.extend Fin.val X fun _ => G, funext fun j => Fin.val_injective.extend_apply X _ j⟩
  obtain ⟨U, hU, hP, hv⟩ := hN X φ
  exact hv.trans (congrArg (c * ·) (hf X φ U hU hP))

end FieldTheoryResults.DGGPR

end
