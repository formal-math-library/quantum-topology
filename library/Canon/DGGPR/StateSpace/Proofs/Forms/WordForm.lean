import Canon.DGGPR.StateSpace.Proofs.Bichrome.BlueCoupon
import Canon.DGGPR.StateSpace.Proofs.Forms.Bichrome
import Canon.DGGPR.StateSpace.Proofs.Forms.KindBlue
import Canon.DGGPR.StateSpace.Proofs.Forms.KindCap
import Canon.DGGPR.StateSpace.Proofs.Forms.KindCobordism
import Canon.DGGPR.StateSpace.Proofs.Handle.Model
import Canon.DGGPR.StateSpace.Proofs.Presentation.Caps
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.ClosedTurn
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.LittleArc

/-!
# The functionals of the standard surfaces are pairings with bichrome cofillings

A form on the power of the coend gives a functional on the space of a standard surface. It is the
pairing with a bichrome cofilling: a word of red cycles, linked with the loops of the fillings,
whose blue coupon comes from the form.

## Main results

* `FieldTheoryResults.DGGPR.mem_bichromeForms_of_form`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat Canon Canon.SpinTQFT
  DGGPR DGGPR.Finger DGGPR.Spanning DGGPR.StateSpace DGGPR.Universal
open DefectTQFT.HandlebodyModel (handleSurface)
open LatticeConjectures.Skein (mapDiagram)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

attribute [local instance] TensorCat.evaluationBraided

section

variable {C : Type (v + 1)} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : CobordismLaws C}

/-- A cofilling read on an equal set of marked points. -/
theorem exists_cofilling_marks_eq {S T : DecoratedSurface C}
    {m m' : Set (MarkedPoint C S.surface)} {hm : m.Finite} {hi : InjOn MarkedPoint.pt m}
    {hm' : m'.Finite} {hi' : InjOn MarkedPoint.pt m'} (h : m = m')
    (W : BordismB S.surface T.surface)
    (G : CobordismGraph (S := (⟨S.toExtendedSurface, m', hm', hi'⟩ : DecoratedSurface C)) (S' := T)
      W) (n : ℤ) :
    ∃ G₀ : CobordismGraph (S := (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface C)) (S' := T)
        W, G₀.figure = G.figure ∧
      ∀ hG : (⟨W, G, n⟩ : DecoratedCobordism ⟨S.toExtendedSurface, m', hm', hi'⟩ T).IsAdmissible,
        ∃ h₀ : (⟨W, G₀, n⟩ : DecoratedCobordism ⟨S.toExtendedSurface, m, hm, hi⟩ T).IsAdmissible,
        Cob.homMk (L := L) (S := ⟨⟨S.toExtendedSurface, m, hm, hi⟩⟩) (T := ⟨T⟩) ⟨W, G₀, n⟩ h₀ =
          Cob.ofIso (marksIso h) ≫ Cob.homMk (L := L)
            (S := ⟨⟨S.toExtendedSurface, m', hm', hi'⟩⟩) (T := ⟨T⟩) ⟨W, G, n⟩ hG := by
  subst h
  refine ⟨G, rfl, fun hG => ⟨hG, ?_⟩⟩
  rw [show (marksIso (S := S) (hm := hm) (hi := hi) (hm' := hm') (hi' := hi') rfl) =
    SurfaceIso.refl _ from SurfaceIso.ext_apply fun _ => rfl, Cob.ofIso_refl]
  exact (Category.id_comp _).symm

end

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  {hF : IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {Z' : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k} {L : CobordismLaws C}

open LabelColour in
omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
in
/-- A little arc has red edges. -/
theorem exists_mem_columnFigure_littleArc (A : C) :
    ∃ z ∈ (Spanning.columnFigure (littleArc (.of ((blue A : LabelColour (Fin 2) C), true))
      (red C 0))).1, z.2.2.2 = red C 0 := by
  obtain ⟨z, hz, h, -⟩ := exists_mem_figure
    (littleArc (.of ((blue A : LabelColour (Fin 2) C), true)) (red C 0)) true
    (.inl ⟨_, .inl ⟨_, rfl, rfl⟩, rfl⟩)
  obtain ⟨h1, h2⟩ := mem_cube_of_mem_figure _ hz
  exact ⟨z, ⟨.inl (.inr hz), ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩,
    by linarith [h2.1], by linarith [h2.2]⟩, h⟩

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
in
/-- The value of a test after a morphism. -/
theorem testValue_map {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k} {T T' : Cob L} (f : T ⟶ T')
    (N : T' ⟶ 𝟙_ (Cob L)) (v : (pointedKernel τ).Space T) :
    testValue N (FillingKernel.map f v) = testValue (f ≫ N) v :=
  LinearMap.congr_fun (f := testValue N ∘ₗ FillingKernel.map f)
    (FillingKernel.hom_ext fun x => by simp) v

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value of a functional on a filling that is a composite with the cap of a site. -/
theorem apply_classOf_of_capHom (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    {S : DecoratedSurface C} (σ : Site S)
    {α : Module.Dual k ((pointedKernel (value hZ.congr)).Space (⟨S⟩ : Cob L))}
    {P : DecoratedCobordism σ.surface DecoratedSurface.empty} (hP : P.IsAdmissible)
    (h : ∀ v : (pointedKernel (value hZ.congr)).Space (⟨σ.surface⟩ : Cob L),
      α (FillingKernel.map (capHom σ) v) = testValue (Cob.homMk (T := 𝟙_ (Cob L)) P hP) v)
    {N₀ : DecoratedCobordism DecoratedSurface.empty σ.surface} (hN₀ : N₀.IsAdmissible)
    {N : DecoratedCobordism DecoratedSurface.empty S} (hN : N.IsAdmissible)
    {Y : DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty} (hY : Y.IsAdmissible)
    (h₁ : N₀.IsGluing σ.cap N) (h₂ : N₀.IsGluing P Y) :
    α ((pointedKernel (value hZ.congr)).classOf (Cob.homMk (S := 𝟙_ (Cob L)) (T := ⟨S⟩) N hN)) =
      Z Y := by
  refine (congrArg α ((congrArg _ (Cob.homMk_comp (S := 𝟙_ (Cob L)) hN₀ σ.isAdmissible_cap hN
    h₁).symm).trans (FillingKernel.map_classOf _ _).symm)).trans ((h _).trans ?_)
  exact (testValue_classOf _ _).trans (congrArg (value hZ.congr)
    (Cob.homMk_comp (S := 𝟙_ (Cob L)) (U := 𝟙_ (Cob L)) hN₀ hP hY h₂))

/-- **A form on the power of the coend gives a pairing** with a bichrome cofilling of the standard
surface. -/
theorem mem_bichromeForms_of_form (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hD : D ≠ 0) (hdm : dm ≠ 0)
    (hR : Lyubashenko.IsRenormalizationPair k θ i Λ D (D / dm))
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) (hZ' : IsBichromeExtension θ hF Λ t D dm Z')
    {G : C} (hG : Epi (toRightCoendLeg i G)) {g : ℕ}
    (hspan : ∀ (A : (isProjective C).FullSubcategory)
      (v : (pointedKernel (value hZ.congr)).Space ((rowSitePair g).under (L := L) (false, A))),
      ∃ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow A.obj) X)),
        v = FillingKernel.map (underRowIso g L (false, A)).inv
          (rowClass L _ g (Shrink.half true) (exists_projective_fingerRow A.property) X φ))
    {α : Module.Dual k ((pointedKernel (value hZ.congr)).Space (⟨handleSurface g⟩ : Cob L))}
    {x : BraidRep.tensorPow F (g + 1) ⟶ 𝟙_ C}
    (hα : ∀ (A : (isProjective C).FullSubcategory) (X : Fin (g + 1) → C)
      (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow A.obj) X)),
      α (FillingKernel.map ((rowSitePair g).cap (false, A))
          (FillingKernel.map (underRowIso g L (false, A)).inv
            (rowClass L _ g (Shrink.half true) (exists_projective_fingerRow A.property) X φ))) =
        t (modelBundle A) (couponReading k i g (fingerRow A.obj) X φ ≫ x ≫ modelUnit θ A)) :
    (fun y => α ((pointedKernel (value hZ.congr)).classOf y)) ∈
      bichromeForms Z' (⟨handleSurface g⟩ : Cob L) := by
  have hbi : Limits.HasBinaryBiproducts C := by
    obtain ⟨a, ha⟩ := hC.1.abelian
    subst ha
    infer_instance
  have hzero : Limits.HasZeroObject C := by
    obtain ⟨a, -⟩ := hC.1.abelian
    infer_instance
  have hnt : Nontrivial C := by
    obtain ⟨X, hX⟩ := hzero
    exact ⟨X, 𝟙_ C, fun h => Simple.not_isZero (𝟙_ C) (h ▸ hX)⟩
  obtain ⟨c, hc, hclose⟩ := exists_wordClosing (Lw := L) hZ hI hw ht hD hdm g (Shrink.half true)
  obtain ⟨δ, hδ, hδ1, hnhd, hfeet⟩ := exists_thickness (g := g) (s := Shrink.half true)
  obtain ⟨x', hx'⟩ := exists_blueCoupon hC h1 hθ hw hnd hI (g + 1) (c⁻¹ • x)
  obtain ⟨M', hM', hcap⟩ := exists_isGluing_kindWord i hθ hδ hδ1 hnhd hfeet x'
  refine ⟨M', hM', fun N hN X hX => ?_⟩
  -- the filling as a composite with the cap of a site
  obtain ⟨A, hA, hs⟩ := N.exists_hasStrandAt_of_pointed (fun x => isEmptyElim x) hN
    ((rowSitePair g).site false (𝟙_ C)).spot.pt
  have hpt : ((rowSitePair g).site false A).spot.pt =
      ((rowSitePair g).site false (𝟙_ C)).spot.pt := by
    rw [← Site.plane_zero, (rowSitePair g).plane_site false A (𝟙_ C), Site.plane_zero]
  obtain ⟨N₁, X₁, hN₁, hN₁X, hX₁⟩ := Finger.exists_factor N hN ((rowSitePair g).site false A)
    (by rw [(rowSitePair g).colour_site, hpt]; exact hs)
  replace hN₁X := StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hN₁X hX₁
  obtain ⟨cap, hcap₁, hcol, hcoup, hglue⟩ := hcap A
  have := epi_whiskerRight_of_rightRigid (toRightCoendLeg i G) A
  have : Projective (𝟙_ C ⊗ A) := Projective.of_iso (λ_ A).symm hA
  obtain ⟨f, hf⟩ := Projective.factors (Λ ▷ A) (toRightCoendLeg i G ▷ A)
  -- the cycles turn blue one after the other
  choose T hT hrow using exists_kindGraph i hθ hδ hδ1 hnhd cap f x'
  let M : ℕ → BichromeCobordism i ((rowSitePair g).site false A).surface DecoratedSurface.empty :=
    fun m => ⟨_, isBichrome_kindGraph i hcol hcoup f x' m (hT m) (hrow m)⟩
  have hMa : ∀ m, (M m).IsAdmissible := fun m x hx => by
    have : ConnectedSpace (M m).toDecorated.toBordismB.carrier := Complement.connectedSpace g
    exact (Set.disjoint_left.1 hx
      ((PreconnectedSpace.connectedComponent_eq_univ x).ge (mem_univ _))
      ⟨topPoint g (0, 27 / 10), rfl⟩).elim
  choose Y hY using fun m => (BichromeCobordism.ofBlue i N₁).exists_isGluing (M m)
  have hYa : ∀ m, (Y m).IsAdmissible := fun m =>
    (BichromeCobordism.isAdmissible_ofBlue_iff.2 hN₁).of_isGluing (hMa m) (hY m)
  have step : ∀ m ≤ g, Z' (Y m) = Z' (Y (m + 1)) := fun m hm =>
    TurnsBlue.eq_of_isTurn (turnsBlue_littleArc hθ hI ht hA hf (f' := LabelColour.turnCoupon 0 f)
      ((dif_pos rfl).trans (Category.comp_id f))) (exists_mem_columnFigure_littleArc A)
      hR hZ'.closed hZ'.congr hZ'.mul (hYa m) (hYa (m + 1))
      ((isTurn_kindGraph i (id_nonzero _) hδ hnhd hfeet hcol hcoup f x' hT hm
        (DecoratedCobordism.isDiffeomorphic_refl _)
        (DecoratedCobordism.isDiffeomorphic_refl _)).glue_right (hY m) (hY (m + 1)))
  have chain : ∀ m ≤ g + 1, Z' (Y 0) = Z' (Y m) := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun h => (ih (by omega)).trans (step m (by omega))
  -- the last word is blue
  obtain ⟨P₁, hP₁, hval⟩ := hclose hδ hδ1 hnhd (strandRow A) (fun _ => G)
    (linkedWord i (L := .of (A, true)) (R := .of (A, false))
      (mapDiagram (isRecolouring_evaluation (θ := θ) ⟨fun _ : Fin (g + 1) => G⟩) cap)
      (fun _ => .coupon (FreeMonoidalCategory.unit.tensor (.of (A, true)))
        ((cyclePair G).tensor (.of (A, true))) f) (g + 1) x') (rowPlace_strandRow A)
  obtain ⟨hP₁a, hval⟩ := hval (exists_projective_fingerRow hA)
  obtain ⟨P, hP, hPhom⟩ := exists_cofilling_marks_eq (L := L) (S := baseSurface g)
    (hm := ((rowSitePair g).site false A).surface.finite_marks)
    (hi := ((rowSitePair g).site false A).surface.injOn_pt)
    (marks_surface_rowSite g true A) _ P₁ 0
  obtain ⟨hPa, hPhom⟩ := hPhom hP₁a
  obtain ⟨W, hW⟩ := N₁.exists_isGluing (⟨_, P, 0⟩ :
    DecoratedCobordism ((rowSitePair g).site false A).surface DecoratedSurface.empty)
  have hWa := hW.isAdmissible hN₁ hPa
  have hblue : (M (g + 1)).toDecorated.IsDiffeomorphic (DecoratedCobordism.blue ⟨_, P, 0⟩) :=
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
      (figure_read_kindGraph i f x' (hT (g + 1)) (hP.trans hP₁)), rfl⟩
  have hlast : Z' (Y (g + 1)) = Z W :=
    (hZ'.congr _ (.ofBlue i W) ((hY (g + 1)).isDiffeomorphic_congr
      (DecoratedCobordism.isDiffeomorphic_refl _) hblue hW.blue)).trans (hZ'.apply_ofBlue hZ hWa)
  refine (apply_classOf_of_capHom hZ ((rowSitePair g).site false A) hPa (fun v => ?_) hN₁ hN hWa
    hN₁X hW).trans (hlast.symm.trans ((chain _ le_rfl).symm.trans (hZ'.congr _ _ ?_)))
  · obtain ⟨X, φ, rfl⟩ := hspan ⟨A, hA⟩ v
    refine (hα ⟨A, hA⟩ X φ).trans (Eq.trans ?_ (testValue_map _ _ _).symm)
    have e : (underRowIso g L (false, ⟨A, hA⟩)).inv ≫ Cob.homMk (T := 𝟙_ (Cob L)) _ hPa =
        Cob.homMk (S := (⟨rowSurface g (Shrink.half true) (fingerRow A)⟩ : Cob L))
          (T := 𝟙_ (Cob L)) _ hP₁a := (Iso.inv_comp_eq _).2 hPhom
    obtain ⟨X, rfl⟩ : ∃ X' : ℕ → C, X = fun j : Fin (g + 1) => X' j :=
      ⟨fun j => X (Fin.ofNat (g + 1) j), funext fun j => by simp⟩
    have hQ : isProjective C ((RibbonDiagramB.obj (strandRow A))ᘁ : C) :=
      isProjective_rightDual (Projective.of_iso (rowObjIso (strandRow A) rfl)
        (isProjective_rowObj (fingerRow A) ⟨(A, true), List.mem_cons_self, hA⟩))
    have hcap₂ : RibbonDiagramB.eval θ
        (mapDiagram (isRecolouring_evaluation (θ := θ) ⟨fun _ : Fin (g + 1) => G⟩) cap) =
          (λ_ A).hom ▷ (Aᘁ : C) ≫ ModifiedTrace.twistedEvaluation θ A :=
      (LatticeConjectures.Skein.eval_mapDiagram _ cap).trans ((Category.id_comp _).trans
        ((Category.comp_id _).trans (congrArg (fun e => NatTrans.app e ⟨fun _ => G⟩) hcap₁)))
    refine (trace_bend_comp_capVector (i := i) ht g (strandRow A) (modelBundle ⟨A, hA⟩).property hQ
      (fingerCap θ A) x X φ).symm.trans (Eq.trans ?_ ((congrArg (fun y => testValue y _) e).trans
        (hval hQ _ ((hx' A G f _ hf).trans (whiskerRight_cap_comp hθ (A := A) hcap₂ (c⁻¹ • x))) X
          φ)).symm)
    rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, map_smul, smul_eq_mul,
      mul_inv_cancel_left₀ hc]
  · exact (hN₁X.blue.assoc_symm (hglue G f (T 0) (hT 0) (M 0)
      (DecoratedCobordism.isDiffeomorphic_refl _)) (hY 0)).isDiffeomorphic hX

end FieldTheoryResults.DGGPR

end
