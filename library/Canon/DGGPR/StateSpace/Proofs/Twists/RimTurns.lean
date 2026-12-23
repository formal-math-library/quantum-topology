/-
The turns about the rims of the holes.
-/
import Canon.DGGPR.Proofs.StateSpace.HandleAdjoint
import Canon.DGGPR.StateSpace.Proofs.Handle.HandleModel
import Canon.DGGPR.StateSpace.Proofs.Handle.TurnActs
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.HasClosings
import Canon.DGGPR.StateSpace.Proofs.Twists.MovedFilling
import Canon.DGGPR.StateSpace.Proofs.Twists.MovedTurns
import Canon.DGGPR.StateSpace.Proofs.Twists.RimCofilling
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedCap
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedSlide
import Canon.DGGPR.StateSpace.Proofs.Twists.Weights

/-!
# The turns about the rims

A mapping cylinder of the twist about a rim glued before a closing gives the closing with the
front linking foot at that hole turned, up to the weight.  Its form is that of the coupon after
the transpose of the twist of the coend, so the twist reads as the readings followed by this
transpose in the factor of the hole.

## Main results

* `FieldTheoryResults.DGGPR.exists_testValue_rimTurn`: the tests moved by the twist.
* `FieldTheoryResults.DGGPR.hasTurn_rimCircle`: **the turns**.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB TensorCat Canon Canon.SpinTQFT
  DGGPR DGGPR.Spanning DGGPR.StateSpace DGGPR.Universal
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (footColour linkRow holeRow linkLegs linkLanesValue capHoleValue
  capArchValue nestedPairing)
open Canon.StandardSurface (rimCircle)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The kink does not see the colours round the holes. -/
theorem eqToHom_comp_footTurn (θ : 𝟭 C ≅ 𝟭 C) (X X' Y : ℕ → C) : ∀ (n : ℕ) (j : Fin n)
    (e : labelObj (footColour X' Y) (linkRow n) = labelObj (footColour X Y) (linkRow n)),
    eqToHom e ≫ footTurn θ X Y n j = footTurn θ X' Y n j ≫ eqToHom e
  | 0, j, _ => j.elim0
  | n + 1, j, e => by
    have e' : labelObj (footColour X' Y) (linkRow n) = labelObj (footColour X Y) (linkRow n) :=
      congrArg RibbonDiagramB.obj (labelRow_linkRow X' X Y n)
    refine Fin.lastCases ?_ (fun l => ?_) j
    · have key : ∀ {P L L' : C} (_ : L = L') (e : P ⊗ L = P ⊗ L') (a : P ⟶ P),
          eqToHom e ≫ (a ▷ L') = (a ▷ L) ≫ eqToHom e := by
        rintro P L _ rfl e a
        simp
      rw [footTurn_last, footTurn_last]
      exact key e' e _
    · have key : ∀ {P L L' : C} (h : L = L') (e : P ⊗ L = P ⊗ L') (a : L ⟶ L) (a' : L' ⟶ L'),
          eqToHom h ≫ a' = a ≫ eqToHom h →
            eqToHom e ≫ (P ◁ a') = (P ◁ a) ≫ eqToHom e := by
        rintro P L _ rfl e a a' h
        obtain rfl : a' = a := by simpa using h
        simp
      rw [footTurn_castSucc, footTurn_castSucc]
      exact key e' e _ _ (eqToHom_comp_footTurn θ X X' Y n l e')

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The turned slide does not see the colours round the holes. -/
theorem turnedSlide_eq {g : ℕ} (j : Fin (g + 1)) (X X' Y : ℕ → C) :
    turnedSlide g X' Y j = turnedSlide g X Y j := by
  have hj : (labels (linkRow (g + 1))).get (turnIndex g j) = (DefectTQFT.HandlebodyModel.Foot.front,
      (j : ℕ)) := List.getElem_idxOf (turnIndex g j).2
  rw [turnedSlide, turnedSlide, figure_turnedTracks_slideLanes g _ _ _ hj,
    figure_turnedTracks_slideLanes g _ _ _ hj]
  refine iSup_congr fun x => iSup_congr fun hx => ?_
  obtain ⟨k, l⟩ := x
  rcases (DefectTQFT.HandlebodyModel.labels_linkRow_mem.1 hx).1 with rfl | rfl <;> rfl

end Colours

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k} {L : CobordismLaws C} {g : ℕ} {s : Shrink}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The weight of a cylinder glued before the cofillings does not depend on the drawings. -/
theorem exists_weight_precomposed {row : List (C × Bool)}
    (A : DecoratedCobordism (rowSurface g s row) (rowSurface g s row)) :
    ∃ n : ℤ, ∀ {B : Boundary C} (hB : B.pts = rowPoints g row)
      (Γ : Diagram B (Boundary.empty : Boundary C))
      (hΓ : ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g)
      (W : DecoratedCobordism (rowSurface g s row) DecoratedSurface.empty),
      A.IsGluing (rowCofilling g s row hB Γ hΓ) W → W.weight = n := by
  by_cases h : ∃ (B : Boundary C) (hB : B.pts = rowPoints g row)
      (Γ : Diagram B (Boundary.empty : Boundary C))
      (hΓ : ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g)
      (W : DecoratedCobordism (rowSurface g s row) DecoratedSurface.empty),
      A.IsGluing (rowCofilling g s row hB Γ hΓ) W
  · obtain ⟨B₀, hB₀, Γ₀, hΓ₀, W₀, hW₀⟩ := h
    exact ⟨W₀.weight, fun hB Γ hΓ W hW => weight_precomposed_eq hW hW₀⟩
  · exact ⟨0, fun hB Γ hΓ W hW => absurd ⟨_, hB, Γ, hΓ, W, hW⟩ h⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hF in
/-- A test after a cylinder is, up to the weight, the test of a cofilling diffeomorphic to the
gluing. -/
theorem testValue_map_of_precomposed (hZ : IsInvariantExtension θ hF Λ t D dm Z) (hδ : D / dm ≠ 0)
    {row : List (C × Bool)} (h : ∃ j, Projective (row.get j).1)
    {A : DecoratedCobordism (rowSurface g s row) (rowSurface g s row)} (hA : A.IsAdmissible)
    {N₀ N₁ W : DecoratedCobordism (rowSurface g s row) DecoratedSurface.empty}
    (hN₀ : N₀.IsAdmissible) (hN₁ : N₁.IsAdmissible) (hN₁0 : N₁.weight = 0) {n : ℤ}
    (hW : A.IsGluing N₀ W) (hn : W.weight = n)
    (hd : ({ W with weight := 0 } : DecoratedCobordism (rowSurface g s row)
      DecoratedSurface.empty).IsDiffeomorphic N₁)
    (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) :
    testValue (τ := value (L := L) hZ.congr)
        (Cob.homMk (S := ⟨rowSurface g s row⟩) (T := 𝟙_ (Cob L)) N₀ hN₀)
        (FillingKernel.map
          (Cob.homMk (S := ⟨rowSurface g s row⟩) (T := ⟨rowSurface g s row⟩) A hA)
          (rowClass L (value hZ.congr) g s h X φ)) =
      (D / dm) ^ n * testValue (τ := value (L := L) hZ.congr)
        (Cob.homMk (S := ⟨rowSurface g s row⟩) (T := 𝟙_ (Cob L)) N₁ hN₁)
        (rowClass L (value hZ.congr) g s h X φ) := by
  set T : Cob L := ⟨rowSurface g s row⟩
  have hφ : (rowFilling g s row X φ).IsAdmissible := isAdmissible_rowFilling (.inl h)
  rw [rowClass, Canon.FillingKernel.map_classOf, testValue_classOf, testValue_classOf,
    Category.assoc]
  have hWa := hW.isAdmissible hA hN₀
  set N₁' : DecoratedCobordism (rowSurface g s row) DecoratedSurface.empty :=
    { N₁ with weight := n }
  have hd' : W.IsDiffeomorphic N₁' := by
    obtain ⟨χ, hχ, hfig, -⟩ := hd
    exact ⟨χ, hχ, hfig, hn⟩
  have hN₁' : N₁'.IsAdmissible := hN₁
  have e : Cob.homMk (S := T) (T := T) A hA ≫ Cob.homMk (S := T) (T := 𝟙_ (Cob L)) N₀ hN₀ =
      Cob.homMk (S := T) (T := 𝟙_ (Cob L)) N₁' hN₁' :=
    (Cob.homMk_comp (S := T) (T := T) (U := 𝟙_ (Cob L)) hA hN₀ hWa hW).trans
      (Cob.homMk_congr (S := T) (T := 𝟙_ (Cob L)) hWa hN₁' hd')
  rw [e]
  obtain ⟨V, hV⟩ := DecoratedCobordism.exists_isGluing (rowFilling g s row X φ) N₁
  have hV' : DecoratedCobordism.IsGluing (rowFilling g s row X φ) N₁'
      { V with weight := V.weight + n } := by
    obtain ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, hw'⟩ := hV
    refine ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, ?_⟩
    show V.weight + n = _ + n - _
    rw [hw', hN₁0]
    ring
  refine (congrArg (value hZ.congr) (Cob.homMk_comp (L := L) (S := 𝟙_ (Cob L)) (T := T)
    (U := 𝟙_ (Cob L)) hφ hN₁' (hV'.isAdmissible hφ hN₁') hV')).trans
      ((value_weight hZ hδ V n).trans ?_)
  exact congrArg ((D / dm) ^ n * ·) (congrArg (value hZ.congr) (Cob.homMk_comp (L := L)
    (S := 𝟙_ (Cob L)) (T := T) (U := 𝟙_ (Cob L)) hφ hN₁ (hV.isAdmissible hφ hN₁) hV)).symm

/-- **The tests moved by the twist about a rim.** -/
theorem exists_testValue_rimTurn (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hD : D ≠ 0) (hdm : dm ≠ 0)
    (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {T B : F ≅ F}
    (hT : ∀ V : C, toRightCoendLeg i V ≫ T.hom =
      ((Vᘁ : C) ◁ θ.hom.app V) ≫ toRightCoendLeg i V)
    (hTB : (T.hom ▷ F) ≫ w = (F ◁ B.hom) ≫ w) {G : C} (hG : Epi (toRightCoendLeg i G))
    {j : Fin (g + 1)} (R : FreeMonoidalCategory (C × Bool))
    (h : ∃ l, Projective ((RibbonDiagramB.ends R).get l).1)
    (hQ : Projective (rowObj (RibbonDiagramB.ends R)))
    (hP : isProjective C ((rowObj (RibbonDiagramB.ends R))ᘁ : C))
    (Ψ : (Complement.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      (Complement.bordism g).carrier)
    (hΨ : (Complement.bordism g).orientation.Preserves (Complement.bordism g).orientation Ψ)
    (hΨT : ∀ p, Complement.toSpace g (Ψ.symm p) = DefectTQFT.HandlebodyModel.outsideMap
      (DefectTQFT.HandlebodyModel.rimTurn g j (-DefectTQFT.HandlebodyModel.rimAngle))
        (Complement.toSpace g p))
    {f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier}
    (hf : (Handlebody.surface g).orientation.Preserves (Handlebody.surface g).orientation f)
    (hbd : ∀ y, Ψ ((Complement.bordism g).inEnd y) = (Complement.bordism g).inEnd (f y))
    (hleft : ∀ y ∈ leftPart g, f y = y)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (Handlebody.surface g).carrier,
      f p.2 ∈ leftPart g → Manifold.halfLineCoord p.1 < ε →
      Ψ ((Complement.bordism g).inCollar p) = (Complement.bordism g).inCollar (p.1, f p.2))
    {A : DecoratedCobordism (rowSurface g s (RibbonDiagramB.ends R))
      (rowSurface g s (RibbonDiagramB.ends R))} (hA : A.IsAdmissible)
    (hAf : A.IsMappingCylinder f) :
    ∃ c c' : k, c ≠ 0 ∧ c' ≠ 0 ∧
      ∀ b : BraidRep.tensorPow F (g + 1) ⟶ ((rowObj (RibbonDiagramB.ends R))ᘁ : C),
      ∃ N : (⟨rowSurface g s (RibbonDiagramB.ends R)⟩ : Cob L) ⟶ 𝟙_ (Cob L),
        ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) X)),
          testValue (τ := value hZ.congr) N (rowClass L (value hZ.congr) g s h X φ) =
            c * t ⟨_, hP⟩ (couponReading k i g (RibbonDiagramB.ends R) X φ ≫ b) ∧
          testValue (τ := value hZ.congr) N (FillingKernel.map
              (Cob.homMk (S := ⟨rowSurface g s (RibbonDiagramB.ends R)⟩)
                (T := ⟨rowSurface g s (RibbonDiagramB.ends R)⟩) A hA)
              (rowClass L (value hZ.congr) g s h X φ)) =
            c' * t ⟨_, hP⟩ ((couponReading k i g (RibbonDiagramB.ends R) X φ ≫
              (BraidRep.atFactor B (g + 1) j).hom) ≫ b) := by
  obtain ⟨c, hc, hN⟩ := exists_testValue_eq_trace_level (s := s) (g := g) (Lw := L) hZ hI ht hD hdm
  obtain ⟨n, hn⟩ := exists_weight_precomposed A
  have hδ : D / dm ≠ 0 := div_ne_zero hD hdm
  refine ⟨c, (D / dm) ^ n * c, hc, mul_ne_zero (zpow_ne_zero _ hδ) hc, fun b => ?_⟩
  set Y : ℕ → C := fun _ => G
  obtain ⟨u, hP', hu⟩ := exists_iso_trace_couponReading (i := i) g R ht hP
  obtain ⟨q, hq⟩ := exists_linkCoupon hnd (Y := Y) (fun _ => hG)
    (Projective.of_iso (rowObjIso R rfl) hQ) (g + 1)
    ((RibbonDiagramB.obj R ◁ ((powIso F (g + 1)).hom ≫ b ≫ u.hom)) ≫
      ModifiedTrace.twistedEvaluation θ (RibbonDiagramB.obj R))
  have hqB : (((q ≫ footTurn θ Y Y (g + 1) j) ≫ linkLegs Y Y (toRightCoendLeg i) (g + 1)) ▷
        GluingPattern.tensorPow F (g + 1)) ≫ nestedPairing w (g + 1) =
      (RibbonDiagramB.obj R ◁ ((powIso F (g + 1)).hom ≫
          ((BraidRep.atFactor B (g + 1) j).hom ≫ b) ≫ u.hom)) ≫
        ModifiedTrace.twistedEvaluation θ (RibbonDiagramB.obj R) := by
    rw [linkCoupon_footTurn θ hT hTB (g + 1) j hq, Category.assoc]
  have hsl := @DefectTQFT.HandlebodyModel.boundary_slideLanes g C (footColour Y Y)
    (labels (linkRow (g + 1)))
    (fun _ h => (DefectTQFT.HandlebodyModel.labels_linkRow_mem.1 h).2)
    (DefectTQFT.HandlebodyModel.nodup_linkRow g)
  obtain ⟨L₁, hL₁⟩ := exists_turnedLinkLayer g Y Y j (hsl false) (hsl true)
  obtain ⟨Γ₀, hΓ₀⟩ := exists_linkDiagram g R Y Y ht.1 q
  obtain ⟨Γ₁, hΓ₁⟩ := exists_linkDiagramWith g R Y Y ht.1 q (hsl false) (hsl true) L₁ hL₁
  have hc₀ : IsClear g s (linkPart g R Y Y q) := isClear_linkPart R Y Y q
  have hc₁ : IsClear g s (linkPartWith g R Y Y q (turnedSlide g Y Y j)) :=
    isClear_linkPartWith R Y Y q (isClear_turnedSlide j s Y Y)
  have hpts := rowPoints_eq_rowLevel_pts (g := g) R (footColour Y Y)
  have hs₀ := notMem_solid_of_linkDiagram g s R Γ₀ hΓ₀ hc₀
  have hs₁ := notMem_solid_of_linkDiagram g s R Γ₁ hΓ₁ hc₁
  obtain ⟨W, hW⟩ := DecoratedCobordism.exists_isGluing A
    (rowCofilling g s (RibbonDiagramB.ends R) hpts Γ₀ hs₀)
  have hN₀ := hN R h hpts Γ₀ hΓ₀ hc₀
  have hN₁ := hN R h hpts Γ₁ hΓ₁ hc₁
  refine ⟨Cob.homMk (T := 𝟙_ (Cob L)) (rowCofilling g s (RibbonDiagramB.ends R) hpts Γ₀ hs₀)
    (isAdmissible_rowCofilling _ hpts Γ₀ hs₀), fun X φ => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X' : ℕ → C, (fun l : Fin (g + 1) => X' l) = X :=
    ⟨Function.extend Fin.val X fun _ => G, funext fun l => Fin.val_injective.extend_apply X _ l⟩
  have hlab : labelObj (footColour Y Y) (linkRow (g + 1)) =
      labelObj (footColour X Y) (linkRow (g + 1)) :=
    congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1))
  have hrow := labelRow_linkRow Y X Y (g + 1)
  constructor
  · obtain ⟨U, hU, hUval⟩ := exists_upperDiagram g R X Y ht.1 (q ≫ eqToHom hlab)
    rw [linkPart_eq g R Y Y X q _ hrow] at hU
    obtain ⟨hPl, hv⟩ := hN₀ X Y φ U hU
    exact hv.trans (congrArg (c * ·)
      ((trace_closingCap g R ht hw hP' hq X φ U hUval hPl).trans (hu b X φ)))
  · obtain ⟨L₀, hL₀, hlv⟩ := exists_turnedLayer g X Y j ht.1
    obtain ⟨U, hU, hUval⟩ := exists_upperDiagramWith g R X Y ht.1 (q ≫ eqToHom hlab) L₀ hL₀ _ hlv
    rw [linkPartWith_eq g R Y Y X q _ _ hrow, turnedSlide_eq j Y X Y] at hU
    obtain ⟨hPl, hv⟩ := hN₁ X Y φ U hU
    have key : ∀ {Q Q' Q'' H W W' Z : C} (a : Q ⟶ Q') (b : Q' ⟶ Q'') (c : Q'' ⟶ Q'')
        (ll : Q'' ⊗ H ⟶ W) (cap : W ⟶ W') (e : W' ⟶ Z) (_ : H = H),
        ((a ≫ b) ▷ H) ≫ (((c ▷ H) ≫ ll) ≫ cap) ≫ e = ((a ≫ b ≫ c) ▷ H) ≫ (ll ≫ cap) ≫ e := by
      intros
      simp
    have hUval' : ∀ e, U.presentedVal ht.1 (isCentred_levelBoundary g R _)
        Boundary.isCentred_empty =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          (((q ≫ footTurn θ Y Y (g + 1) j) ≫ eqToHom hlab) ▷
              labelObj (footColour X Y) (holeRow (g + 1))) ≫
            (linkLanesValue X Y (g + 1) ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
              eqToHom Boundary.evalObj_empty.symm := fun e => by
      refine (hUval e).trans (congrArg
        (fun m => (rowComparison (levelBoundary g R (footColour X Y))
          (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫ m) ?_)
      have hf' : q ≫ eqToHom hlab ≫ footTurn θ X Y (g + 1) j =
          (q ≫ footTurn θ Y Y (g + 1) j) ≫ eqToHom hlab := by
        rw [eqToHom_comp_footTurn θ X Y Y (g + 1) j hlab, Category.assoc]
      rw [← hf']
      exact key _ _ _ _ _ _ rfl
    have hd := isDiffeomorphic_precomposed_rowCofilling R Y Y q hpts hpts hΓ₀ hΓ₁ hs₀ hs₁ Ψ hΨT
      hf hΨ hbd hleft hcol hAf hW
    have hv' := (testValue_map_of_precomposed hZ hδ h hA
      (isAdmissible_rowCofilling _ hpts Γ₀ hs₀) (isAdmissible_rowCofilling _ hpts Γ₁ hs₁) rfl hW
      (hn hpts Γ₀ hs₀ W hW) hd _ φ).trans (congrArg ((D / dm) ^ n * ·) (hv.trans
        (congrArg (c * ·) ((trace_closingCap g R ht hw hP' hqB X φ U hUval' hPl).trans
          (hu _ X φ)))))
    rw [mul_assoc, Category.assoc]
    exact hv'

/-- **The rims have turns.** The twist about the rim of a hole reads as the conjugate of the twist
of the coend by the operator `S` in the factor of that hole. -/
theorem hasTurn_rimCircle [IsAlgClosed k] {Δ : F ⟶ F ⊗ F} {Λ' : 𝟙_ C ⟶ F} {TL SL : F ≅ F}
    {J : F ⊗ F ≅ F ⊗ F} (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hu : IsDistinguishedInvertible (𝟙_ C))
    (hop : Lyubashenko.IsHandleOperators θ i w Δ Λ' TL SL J)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0) (hD : D ≠ 0)
    (hdm : dm ≠ 0) {G : C} (hG₀ : Projective G) (hG : Epi (toRightCoendLeg i G))
    (hbound : HasRowBounds (value (L := L) hZ.congr) g F)
    [∀ T : Cob L, FiniteDimensional k ((pointedKernel (value (L := L) hZ.congr)).Space T)]
    (j : Fin (g + 1)) :
    HasTurn (value (L := L) hZ.congr) i ⟨G, hG₀⟩ (rimCircle (g + 1) j)
      (BraidRep.atFactor (SL ≪≫ TL ≪≫ SL.symm) (g + 1) j) := by
  obtain ⟨Ψ, f, hΨ, hΨT, hbd, hf, hleft, hcol, hcls⟩ := exists_rimTurnDiffeo_left j
  obtain ⟨A, hA, hAf⟩ := DecoratedCobordism.exists_isMappingCylinder_of_image_marks
    (S := rowSurface g (Shrink.half true) (fingerRow G))
    (T := rowSurface g (Shrink.half true) (fingerRow G)) f hf (map_rowSurface_marks hleft)
  refine ⟨f, A, hA, hf, hcls, fun a => hleft _ ?_, hAf, ?_⟩
  · rw [show (rowSitePair (C := C) g).site false G = rowSite g true G from rfl, plane_rowSite]
    exact siteDisc_map_mem_leftPart _ _ _
  obtain ⟨m, ε, hm, hε, hΛ', hn⟩ := hop.exists_isTwoSidedIntegral
  have hΛ0 : Λ' ≠ 0 := fun h => by
    simp only [h, Limits.zero_comp] at hn
    have := h1
    exact id_nonzero (𝟙_ C) hn.symm
  have hconj : (TL.hom ▷ F) ≫ w = (F ◁ (SL ≪≫ TL ≪≫ SL.symm).hom) ≫ w :=
    (whiskerLeft_handleConj_pairing hC h1 hop.isRibbon hop.isLeftCoendPairing.1
      hop.isLeftCoendPairing hop.isNondegenerate hm hε hop.isCoendComul hΛ0 hΛ' hop).symm
  obtain ⟨c, c', hc, hc', htest⟩ := exists_testValue_rimTurn (L := L) hZ hI ht hD hdm
    hop.isLeftCoendPairing hop.isNondegenerate
    (toRightCoendLeg_comp_twist hop.isRibbon hop.isLeftCoendPairing.1.1 hop.comp_T)
    hconj hG (RibbonDiagramB.listRow (fingerRow G)) (exists_projective_fingerRow hG₀)
    (isProjective_rowObj (fingerRow G) ⟨(G, true), List.mem_cons_self, hG₀⟩)
    (modelBundle ⟨G, hG₀⟩).property Ψ hΨ hΨT hf hbd hleft hcol hA hAf
  refine turnsClasses_of_closings (i := i) hC h1 hu ht ht0 hG hop.isNondegenerate
    (fun _ P => hasClosings_fingerRow hZ hI ht hD hdm hop.isLeftCoendPairing hop.isNondegenerate
      hG P) hbound hG₀ hc hc' fun Y q => ?_
  exact htest (closingForm i w (g + 1) Y q)

end FieldTheoryResults.DGGPR

end
