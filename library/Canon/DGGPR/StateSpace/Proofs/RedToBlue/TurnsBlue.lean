import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.DrawnColours
import Canon.DGGPR.StateSpace.Proofs.GraphValue.FamilyValue
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.ClosedWords
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.CycleWord
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.FamilyFigures
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.LastPairValue
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.LiftedPair
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.OpenedWord
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Relabel
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.RecolourMoves

/-!
# Red turns blue in space

A red cycle that passes by a projective blue strand is made blue: where it has a little arc below
the strand, a coupon on the strand takes the place of the arc. Closed bichrome graphs that differ in
this way have a value in common.

## Main results

* `DGGPR.exists_commonValue`: a common value, with a label for each cycle.
* `DGGPR.turnsBlue_of_isotopicB`: the arc turns into the coupon.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Supplements
open Canon Canon.SlicedTangle Lyubashenko Lyubashenko.Bichrome
open LatticeConjectures.Skein (mapSpaceFigure mapDiagram figure_mapDiagram isotopicB_mapDiagram)

noncomputable section

universe w v u

namespace DGGPR

open LabelColour

section Occurs

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  [BraidedCategory K] [Canon.RibbonCategory K]
  {G : Diagram (Boundary.empty : Boundary K) Boundary.empty}

/-- The colour of a minimum at the bottom of a cut word is the colour of a ribbon. -/
theorem exists_ribbon_of_isDrawing (R : G.Realisation) {T : Skein.RibbonLevel.ClosedGraph K}
    (hT : ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded ((idTransfer K).labelling G.colouring)
      isEmbeddingOn_ofCoords3 (subset_univ _) G.not_isFree_empty) T)
    {A V : K} {N : List (Slice K (CouponColour K))}
    (hN : IsPath [(A, false), (A, true), (V, true)] N [(V, true)])
    (hd : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) (SlicedTangle.closeUp
      ⟨pairCups [A] [(V, true)] ++ N, (isPath_pairCups [A] _).append hN⟩)) :
    ∃ r, G.colouring.ribbon r = A := by
  obtain ⟨a, ha⟩ := hd.exists_strandColour_eq (x := ⟨[], .cup (A, false), [(V, true), (V, false)]⟩)
    (e := (A, true)) (by
      simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
        pairCups, Slice.whisker, TangleEnd.flip, redPairs]) (by
      simp [Slice.tgt, Generator.tgt, TangleEnd.flip])
  obtain ⟨b, hb⟩ := (hT.exists_strandColour_eq_iff A).2 ⟨a, ha⟩
  rw [R.strandColour_embedded] at hb
  exact ⟨_, hb⟩

end Occurs

section Values

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Nontrivial C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  [Limits.HasBinaryBiproducts C] [Canon.RibbonCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {m : ℕ}
  {X Y Z Z' : FreeMonoidalCategory (LabelColour (Fin (m + 1)) C × Bool)}

/-- **A common value of two graphs.** Closed graphs with a label for each red cycle agree outside a
cube. In the cube the last cycle of the first one has a little arc below a projective blue strand,
and the second one has a coupon there that gives the integral on the leg of the coend. -/
theorem exists_commonValue (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    (hΛ : IsNonzeroIntegral hF Λ) (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {P V : C}
    (hV : isProjective C V)
    {G₀ G₁ : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (h₀ : IsBichrome i G₀) (h₁ : IsBichrome i G₁) {Z₀ : Fin (m + 1) → Set (ℝ × ℝ × ℝ)}
    {Z₁ : Fin m → Set (ℝ × ℝ × ℝ)} (hZ₀ : AreCycles G₀.figure Z₀) (hZ₁ : AreCycles G₁.figure Z₁)
    {l : ℝ × ℝ × ℝ → (Fin (m + 1) → C) → C} (hl : IsCycleLabel G₀ l)
    (hlZ : ∀ j, ∀ p ∈ Z₀ j, l p = fun x => x j)
    {D : Fin 2 → Diagram (Boundary.empty : Boundary (LabelColour (Fin (m + 1)) C)) Boundary.empty}
    {hA hB} (hD : D 0 = h₀.lift hl hA hB)
    (hD₁ : G₁.figure = mapSpaceFigure
      (relabel fun (Y : C) => (Fin.snoc (fun _ => Y) P : Fin (m + 1) → C)) (D 1).figure)
    (hD₁' : ∀ x : Fin m → C, IsLabelled G₁.figure Z₁ x (mapSpaceFigure
      ((evaluation (Discrete (Fin (m + 1) → C)) C).obj ⟨Fin.snoc x P⟩) (D 1).figure))
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {E : Fin 2 → RibbonDiagramB (LabelColour (Fin (m + 1)) C) X Y}
    (hE : SurfaceDiagram.IsCubePicture ε (fun a => (E a).figure) fun a => (D a).toSurface)
    {R : LabelColour (Fin (m + 1)) C} (hR : R = red C (Fin.last m))
    (A : RibbonDiagramB (LabelColour (Fin (m + 1)) C) X (Z.tensor (.of (blue V, true))))
    (M : RibbonDiagramB (LabelColour (Fin (m + 1)) C) Z Z')
    (B : RibbonDiagramB (LabelColour (Fin (m + 1)) C)
      (Z'.tensor (bottomRow 1 (fun _ => R) (blue V))) Y)
    (c : blue V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => R) (blue V)))
    (hc : ∀ x : Fin m → C, (c.app ⟨Fin.snoc x P⟩ : V ⟶ RibbonDiagramB.obj
      (bottomRow 1 (fun _ => R.obj ⟨Fin.snoc x P⟩) V)) ≫
        bottomLegs i 1 (fun _ => R.obj ⟨Fin.snoc x P⟩) V = (λ_ V).inv ≫ powPoint Λ 1 ▷ V)
    (hE₀ : (E 0).IsotopicB (A.comp ((M.tensor (bottomArcs 1 (fun _ => R) (blue V))).comp B)))
    (hE₁ : (E 1).IsotopicB (A.comp ((M.tensor (.coupon (.of (blue V, true))
      (bottomRow 1 (fun _ => R) (blue V)) c)).comp B))) :
    ∃ x, IsGraphValueAt k θ hF Λ t G₀ V x ∧ IsGraphValueAt k θ hF Λ t G₁ V x := by
  subst hR
  let a : LabelColour (Fin (m + 1)) C := red C (Fin.last m)
  let v : LabelColour (Fin (m + 1)) C := blue V
  let cs : List (LabelColour (Fin (m + 1)) C) := List.ofFn fun j : Fin m => red C j.castSucc
  have hcs : List.ofFn (red C) = cs ++ [a] := List.ofFn_succ_last
  obtain ⟨N, hN, hword⟩ := exists_commonWord 0 hE A M B
    ![bottomArcs 1 (fun _ => a) v, .coupon (.of (v, true)) (bottomRow 1 (fun _ => a) v) c]
    (Fin.forall_fin_two.2 ⟨hE₀, hE₁⟩)
  change IsPath [(a, false), (a, true), (v, true)] N [(v, true)] at hN
  -- the word of the first graph
  obtain ⟨R₀⟩ := (D 0).exists_realisation
  obtain ⟨T₀, hT₀, hd₀⟩ := hword 0 (pairCups [a] [(v, true)]) (isPath_pairCups [a] _)
    (sliced_bottomArcs_one a v) R₀
  obtain ⟨W₀, hW₀, hiso⟩ := exists_openedWord R₀ hT₀ hN hd₀ (cs := cs)
    (List.nodup_ofFn.2 (red_injective.comp (Fin.castSucc_injective m)))
    (fun h => by
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
      exact (Fin.castSucc_lt_last j).ne (red_injective hj))
    (fun h => by
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
      exact LabelColour.red_ne_blue _ _ hj)
    (fun c hc => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
      obtain ⟨r, hr⟩ := hZ₀.exists_redPiece_subset j.castSucc
      rw [hD]
      refine ⟨r.1, (congrArg₂ (fun (s : (Fin (m + 1) → C) → C) (c : BichromeColour C) =>
        (relabel s).obj c) (hlZ _ _ (hr (strand_mem_redPiece r ⟨le_rfl, zero_le_one⟩)))
          r.2).trans ?_⟩
      exact Discrete.functor_ext fun _ => rfl)
  have e : WordIsotopic [(v, true)] [(v, true)] (pairCups [a] [(v, true)] ++ N)
      (pairCups (List.ofFn (red C)) [(v, true)] ++ W₀) := by
    rw [hcs, pairCups_append, List.append_assoc]
    exact hiso.symm.appendLeft (isPath_pairCups [a] _)
  obtain ⟨T₀', hT₀', hd₀'⟩ := exists_isDrawing_of_equivalent (equivalent_closeUp e) hd₀
  have hW₀' : IsPath (redPairs (List.ofFn (red C)) ++ [(v, true)]) W₀ [(v, true)] := by
    rw [hcs, redPairs_append, List.append_assoc]
    exact hW₀
  obtain ⟨W, hWc, hWs⟩ := exists_cycleWord_of_isDrawing h₀ hZ₀ hl hlZ hD hW₀' R₀
    (.trans _ _ _ hT₀ hT₀') hd₀'
  obtain ⟨f, hf⟩ := exists_bottomLegs_comp_cycleWord θ hθ hF V W hWc
  subst hWs
  refine ⟨_, isGraphValueAt_of_families ht hΛ h₀ hZ₀ (E := D 0) (s := fun Y _ => Y) ?_
    (r := fun x => x) (fun x => ?_) hV (X := red C) (fun _ => rfl) (fun _ _ => rfl)
    (isPresentedBy_of_sliced R₀ (.trans _ _ _ hT₀ hT₀') hd₀' (sliced_platTrace (familyWord i W)
      (map_forgetSlice_familyWord i W) hW₀')) (figure_filledWord i W) hf, ?_⟩
  · rw [hD]
    refine Bichrome.figure_eq_of_lift h₀ hl hA hB fun p hp Y => ?_
    obtain ⟨j, hj⟩ := hZ₀.2.superset (mem_image_of_mem _ hp)
    exact congrFun (hlZ j p (hj ▸ mem_connectedComponentIn hp)) _
  · rw [hD]
    exact h₀.isLabelled_of_lift hl hA hB hZ₀ (fun j p hp => congrFun (hlZ j p hp) x) rfl
  -- the word of the second graph
  obtain ⟨R₁⟩ := (D 1).exists_realisation
  obtain ⟨T₁, hT₁, hd₁⟩ := hword 1 [pairCoupon c] ⟨rfl, rfl⟩ rfl R₁
  obtain ⟨T₁', hT₁', hd₁'⟩ := exists_isDrawing_of_equivalent (equivalent_closeUp
    (hiso.symm.appendLeft (u := [(v, true)]) (v := [pairCoupon c]) ⟨rfl, rfl⟩)) hd₁
  obtain ⟨g, hg, hval⟩ := exists_eval_lastPair (i := i) θ Λ V m
  have key : ∀ x : Fin m → C, ∃ T : RibbonDiagramB C (bottomRow m x V) (.of (V, true)),
      T.figure = mapSpaceFigure ((evaluation (Discrete (Fin (m + 1) → C)) C).obj ⟨Fin.snoc x P⟩)
        ((lastPair m (red C) c).comp (cutExpression (familyWord i W))).figure ∧
      bottomLegs i m x V ≫ g ≫ f = RibbonDiagramB.eval θ T := by
    intro x
    obtain ⟨y, hy, hxy, hc⟩ : ∃ y : Fin (m + 1) → C, (fun j => y j.castSucc) = x ∧
        Fin.snoc x P = y ∧
        (c.app ⟨y⟩ : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => y (Fin.last m)) V)) ≫
          bottomLegs i 1 (fun _ => y (Fin.last m)) V = (λ_ V).inv ≫ powPoint Λ 1 ▷ V :=
      ⟨Fin.snoc x P, funext fun j => Fin.snoc_castSucc (α := fun _ => C) _ _ _, rfl, hc x⟩
    subst hy
    rw [hxy]
    refine ⟨(lastPair m y (c.app ⟨y⟩)).comp (cutExpression (filledWord i y V W)),
      recolour_comp (figure_lastPair_app y c) (figure_filledWord i W y), ?_⟩
    refine Eq.trans ?_ (congrArg (RibbonDiagramB.eval θ (lastPair m y _) ≫ ·) (hf y))
    rw [← Category.assoc, ← hval y _ hc, Category.assoc]
  choose T hT hT' using key
  have h := isGraphValueAt_of_families (k := k) (hF := hF) ht hΛ h₁ hZ₁ (E := D 1) hD₁
    (r := fun x => Fin.snoc x P) hD₁' hV (X := fun j => red C j.castSucc)
    (fun j => Discrete.functor_ext fun Y =>
      Fin.snoc_castSucc (α := fun _ => C) P (fun _ => Y) j)
    (fun _ _ => Fin.snoc_castSucc (α := fun _ => C) _ _ _)
    (isPresentedBy_of_sliced R₁ (.trans _ _ _ hT₁ hT₁') hd₁'
      (sliced_platTrace_lastPair c (familyWord i W) (map_forgetSlice_familyWord i W) hW₀)) hT hT'
  rwa [← Category.assoc (powPoint Λ m ▷ V), ← Category.assoc (λ_ V).inv, hg, Category.assoc] at h

end Values

section Final

attribute [local instance] relabelBraided

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Nontrivial C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  [Limits.HasBinaryBiproducts C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {X Y Z Z' : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool)}

/-- **Red turns blue** where a little arc of a red cycle below a projective blue strand turns into a
coupon on the strand that gives the integral on the leg of the coend. -/
theorem turnsBlue_of_isotopicB (hθ : TensorCat.IsRibbon θ) (hΛ : IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {P V : C} (hV : isProjective C V)
    {E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) X Y}
    (hE : ∀ a, ∀ z ∈ (E a).figure.1, z.2.2.2 = red C 0 ∨ ∃ W : C, z.2.2.2 = blue W)
    (A : RibbonDiagramB (LabelColour (Fin 2) C) X (Z.tensor (.of (blue V, true))))
    (M : RibbonDiagramB (LabelColour (Fin 2) C) Z Z')
    (B : RibbonDiagramB (LabelColour (Fin 2) C)
      (Z'.tensor (bottomRow 1 (fun _ => red C 0) (blue V))) Y)
    (c : blue V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => red C 0) (blue V)))
    (hc : (c.app ⟨![P, P]⟩ : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => P) V)) ≫
      bottomLegs i 1 (fun _ => P) V = (λ_ V).inv ≫ powPoint Λ 1 ▷ V)
    (h₀ : (E 0).IsotopicB (A.comp ((M.tensor (bottomArcs 1 (fun _ => red C 0) (blue V))).comp B)))
    (h₁ : (E 1).IsotopicB (A.comp ((M.tensor (.coupon (.of (blue V, true))
      (bottomRow 1 (fun _ => red C 0) (blue V)) c)).comp B))) :
    TurnsBlue k θ hF Λ t P V E := by
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  intro G ε hG hcol hconn hb₀ hb₁
  have hne : (colourPart (G 0) (red C 0)).Nonempty := by
    obtain ⟨N, hN, hword⟩ := exists_commonWord 0 hG A M B
      ![bottomArcs 1 (fun _ => red C 0) (blue V),
        .coupon (.of (blue V, true)) (bottomRow 1 (fun _ => red C 0) (blue V)) c]
      (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    obtain ⟨R⟩ := (G 0).exists_realisation
    obtain ⟨T, hT, hd⟩ := hword 0 (pairCups [red C 0] [(blue V, true)])
      (isPath_pairCups [red C 0] _) (sliced_bottomArcs_one (red C 0) (blue V)) R
    obtain ⟨r, hr⟩ := exists_ribbon_of_isDrawing R hT hN hd
    exact ⟨_, _, ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, hr, .inl rfl⟩
  obtain ⟨m, Z₀, Z₁, l, hl, D, hZ₀, hZ₁, hlZ, hcube, hD, hD'⟩ :=
    exists_lifted_pair hE hG hcol hne hconn hb₀ hb₁
  have hs := isRecolouring_relabel (fun (x : Fin (m + 1) → C) (_ : Fin 2) => x (Fin.last m)) θ
  have hc' : ∀ z : Fin 2 → C, z = ![P, P] →
      (c.app ⟨z⟩ : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => z 0) V)) ≫
        bottomLegs i 1 (fun _ => z 0) V = (λ_ V).inv ≫ powPoint Λ 1 ▷ V := by
    rintro _ rfl
    exact hc
  refine exists_commonValue (hF := hF) (fun _ => rfl) hΛ ht hV hb₀ hb₁ hZ₀ hZ₁ hl hlZ rfl hD hD'
    (E := fun a => mapDiagram hs (E a)) (by simpa only [figure_mapDiagram] using hcube)
    (R := (relabel fun (x : Fin (m + 1) → C) (_ : Fin 2) => x (Fin.last m)).obj (red C 0))
    (Discrete.functor_ext fun _ => rfl) (mapDiagram hs A) (mapDiagram hs M) (mapDiagram hs B)
    _ (fun x => ?_) (isotopicB_mapDiagram hs h₀) (isotopicB_mapDiagram hs h₁)
  refine Eq.trans (congrArg (· ≫ _) ?_) (hc' (fun _ =>
    (Fin.snoc x P : Fin (m + 1) → C) (Fin.last m)) (funext fun j => ?_))
  · rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  · rw [Fin.snoc_last]
    fin_cases j <;> rfl

end Final

end DGGPR

end
