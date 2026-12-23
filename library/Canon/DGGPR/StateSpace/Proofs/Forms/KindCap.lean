import Canon.DGGPR.StateSpace.Proofs.Bichrome.WordDrawing
import Canon.DGGPR.StateSpace.Proofs.Forms.KindColours
import Canon.DGGPR.StateSpace.Proofs.Forms.KindTurn
import Canon.Lemmas.DGGPR.Bichrome.BlueLift
import Canon.Lemmas.StatementNotions.DGGPR.GluingTarget

/-!
# The cap of a site before a bichrome word

The word without strands is the graph of an admissible bichrome cobordism from the handle surface
to the empty surface. The cap of a site, glued before it, gives the word with two strands before
any of its cycles turns blue: over the label colours this is the gluing of words, and families of
objects are read at any labels.

## Main results

* `DGGPR.isGluing_blue_read`: a gluing over the label colours, read at any labels.
* `DGGPR.exists_isGluing_kindWord`: the cap of a site before a bichrome word.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace
  Canon.SpinTQFT
open DefectTQFT.RT
open DefectTQFT.HandlebodyModel (handleSurface)
open RibbonDiagramB (couponRows endColours endColours_of endColours_tensor endColours_unit obj
  strandColours)

universe v u

noncomputable section

namespace DGGPR

open LabelColour

/-- The colours of a word without strands. -/
theorem colour_linkedWord_emptyCap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {Q : Set C} (hF : F ∈ Q) {c : ℕ → C}
    (hc : ∀ j, c j ∈ Q) {n : ℕ} (x : obj (blueRow F n .unit) ⟶ 𝟙_ C) :
    ∀ z ∈ (linkedWord i emptyCap (fun j => littleArc .unit (c j)) n x).figure.1, z.2.2.2 ∈ Q := by
  have hu : endColours (𝟙_ (FreeMonoidalCategory (C × Bool))) = ∅ := endColours_unit
  have ht : ∀ X Y : FreeMonoidalCategory (C × Bool),
    endColours (X ⊗ Y) = endColours X ∪ endColours Y := endColours_tensor
  refine colour_linkedWord i hF (R := .unit) (by simp [hu]) (fun z hz => ?_) (fun j => ?_) x
  · have h := RibbonDiagramB.colours_figure_subset_strandColours _ ⟨z, hz, rfl⟩
    simp [emptyCap, strandColours, hu, ht] at h
  · simp [strandColours, littleArc, RibbonDiagramB.nestedCup, RibbonDiagramB.dualRow, hu,
      endColours_of, hc]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)
  {g : ℕ}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A cobordism is blue as the one with its figure in constant families is, read at any labels. -/
theorem isDiffeomorphic_blue {J : Type} (s : C → J → C) {S S' : DecoratedSurface C}
    {m : Set (MarkedPoint (LabelColour J C) S.surface)} {hm : m.Finite}
    {hi : InjOn MarkedPoint.pt m} {n : Set (MarkedPoint (LabelColour J C) S'.surface)}
    {hn : n.Finite} {hj : InjOn MarkedPoint.pt n} (K : DecoratedCobordism S S')
    (K' : CobordismGraph (S := (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface _))
      (S' := (⟨S'.toExtendedSurface, n, hn, hj⟩ : DecoratedSurface _)) K.toBordismB)
    (h : K'.figure = LatticeConjectures.Skein.mapFigure (Functor.const (Discrete (J → C)))
      K.graph.figure)
    (hA : S.blue.marks = Recolour.mark (relabel s) '' m)
    (hB : S'.blue.marks = Recolour.mark (relabel s) '' n) :
    K.blue.IsDiffeomorphic (Recolour.cobordism (isStrictOnObjects_relabel s)
      (⟨K.toBordismB, K', K.weight⟩ : DecoratedCobordism (⟨S.toExtendedSurface, m, hm, hi⟩ :
        DecoratedSurface _) (⟨S'.toExtendedSurface, n, hn, hj⟩ : DecoratedSurface _)) hA hB) := by
  refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
    ((CobordismGraph.figure_blue _).trans (Eq.trans ?_ (Recolour.figure_graph
      (isStrictOnObjects_relabel s) K' (hA := hA) (hB := hB)).symm)), rfl⟩
  exact (Prod.ext (image_image _ _ _) (image_image _ _ _)).symm.trans (congrArg
    (LatticeConjectures.Skein.mapFigure (relabel s)) h.symm)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- Graphs with one figure on surfaces with other marked points, read at the same labels. -/
theorem isDiffeomorphic_read {J : Type} (s : C → J → C) {S S' : DecoratedSurface C}
    {m : Set (MarkedPoint (LabelColour J C) S.surface)} {hm : m.Finite}
    {hi : InjOn MarkedPoint.pt m} {n : Set (MarkedPoint (LabelColour J C) S'.surface)}
    {hn : n.Finite} {hj : InjOn MarkedPoint.pt n} {W : BordismB S.surface S'.surface}
    (U : CobordismGraph (S := S.labelled (J → C)) (S' := S'.labelled (J → C)) W)
    (V : CobordismGraph (S := (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface _))
      (S' := (⟨S'.toExtendedSurface, n, hn, hj⟩ : DecoratedSurface _)) W) (h : U.figure = V.figure)
    (hA : S.blue.marks = Recolour.mark (relabel s) '' m)
    (hB : S'.blue.marks = Recolour.mark (relabel s) '' n) :
    ((⟨W, U, 0⟩ : DecoratedCobordism (S.labelled (J → C)) (S'.labelled (J → C))).read
      s).IsDiffeomorphic (Recolour.cobordism (isStrictOnObjects_relabel s)
        (⟨W, V, 0⟩ : DecoratedCobordism (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface _)
          (⟨S'.toExtendedSurface, n, hn, hj⟩ : DecoratedSurface _)) hA hB) :=
  ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
    ((Recolour.figure_graph (isStrictOnObjects_relabel s) U).trans ((congrArg _ h).trans
      (Recolour.figure_graph (isStrictOnObjects_relabel s) V).symm)), rfl⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A gluing over the label colours, read at any labels, is a gluing to a blue cobordism. -/
theorem isGluing_blue_read {J : Type} (s : C → J → C) {S S' S'' : DecoratedSurface C}
    {m : Set (MarkedPoint (LabelColour J C) S.surface)} {hm : m.Finite}
    {hi : InjOn MarkedPoint.pt m} {n : Set (MarkedPoint (LabelColour J C) S'.surface)}
    {hn : n.Finite} {hj : InjOn MarkedPoint.pt n}
    {l : Set (MarkedPoint (LabelColour J C) S''.surface)} {hl : l.Finite}
    {hk : InjOn MarkedPoint.pt l} (K : DecoratedCobordism S S')
    {K' : CobordismGraph (S := (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface _))
      (S' := (⟨S'.toExtendedSurface, n, hn, hj⟩ : DecoratedSurface _)) K.toBordismB}
    (hK : K'.figure = LatticeConjectures.Skein.mapFigure (Functor.const (Discrete (J → C)))
      K.graph.figure) {W : BordismB S'.surface S''.surface} {W' : BordismB S.surface S''.surface}
    {N₀ : CobordismGraph (S := S'.labelled (J → C)) (S' := S''.labelled (J → C)) W}
    {N₁ : CobordismGraph (S := (⟨S'.toExtendedSurface, n, hn, hj⟩ : DecoratedSurface _))
      (S' := (⟨S''.toExtendedSurface, l, hl, hk⟩ : DecoratedSurface _)) W}
    (hN : N₀.figure = N₁.figure)
    {T : CobordismGraph (S := S.labelled (J → C)) (S' := S''.labelled (J → C)) W'}
    {V : CobordismGraph (S := (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface _))
      (S' := (⟨S''.toExtendedSurface, l, hl, hk⟩ : DecoratedSurface _)) W'}
    (hT : T.figure = V.figure)
    (hglued : (⟨K.toBordismB, K', K.weight⟩ : DecoratedCobordism (⟨S.toExtendedSurface, m, hm, hi⟩ :
      DecoratedSurface _) (⟨S'.toExtendedSurface, n, hn, hj⟩ : DecoratedSurface _)).IsGluing
        (⟨W, N₁, 0⟩ : DecoratedCobordism _ (⟨S''.toExtendedSurface, l, hl, hk⟩ :
          DecoratedSurface _)) ⟨W', V, 0⟩)
    (hA : S.blue.marks = Recolour.mark (relabel s) '' m)
    (hB : S'.blue.marks = Recolour.mark (relabel s) '' n)
    (hC : S''.blue.marks = Recolour.mark (relabel s) '' l) {M : DecoratedCobordism S.blue S''.blue}
    (hM : ((⟨W', T, 0⟩ : DecoratedCobordism (S.labelled (J → C)) (S''.labelled (J → C))).read
      s).IsDiffeomorphic M) :
    K.blue.IsGluing ((⟨W, N₀, 0⟩ : DecoratedCobordism (S'.labelled (J → C))
      (S''.labelled (J → C))).read s) M := by
  have hg := Recolour.isGluing (isStrictOnObjects_relabel s) hglued (hA := hA) (hB := hB) (hC := hC)
  obtain ⟨X', hX'⟩ := K.blue.exists_isGluing ((⟨W, N₀, 0⟩ : DecoratedCobordism
    (S'.labelled (J → C)) (S''.labelled (J → C))).read s)
  exact StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hX' ((hX'.isDiffeomorphic_congr
    (isDiffeomorphic_blue s K K' hK hA hB) (isDiffeomorphic_read s N₀ N₁ hN hB hC) hg).trans
      ((isDiffeomorphic_read s T V hT hA hC).symm.trans hM))

/-- **The cap of a site before a bichrome word** without strands. -/
theorem exists_isGluing_kindWord (hθ : TensorCat.IsRibbon θ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnhd : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g (Shrink.half true))
    (hfeet : ∀ p ∈ guideBlock 1, wordPlace g δ p ∈ cofillingNhd g (Shrink.half true))
    (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) :
    ∃ M' : BichromeCobordism i (handleSurface g) DecoratedSurface.empty,
      M'.IsAdmissible ∧ ∀ A : C, ∃ cap : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
          (guideRow (.of (blue A, true)) (.of (blue A, false))) .unit,
        RibbonDiagramB.eval (TensorCat.familyTwist fun _ => θ) cap = (λ_ (blue A)).hom ▷
          (((blue A)ᘁ : LabelColour (Fin (g + 1)) C)) ≫
            ModifiedTrace.twistedEvaluation (TensorCat.familyTwist fun _ => θ) (blue A) ∧
        (∀ z ∈ cap.figure.1, z.2.2.2 = blue A) ∧ cap.figure.2 = ∅ ∧
        ∀ (G : C) (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A)
          (T : CobordismGraph
            (S := ((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
            (S' := DecoratedSurface.empty.labelled (Fin (g + 1) → C))
            (Complement.bordism g)),
          T.figure = kindFigure i cap f x 0 (Shrink.half true) δ →
          ∀ M₀ : BichromeCobordism i ((rowSitePair g).site false A).surface DecoratedSurface.empty,
            ((⟨_, T, 0⟩ : DecoratedCobordism
              (((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
              (DecoratedSurface.empty.labelled (Fin (g + 1) → C))).read
                fun X => turnedLabel G 0 fun _ => X).IsDiffeomorphic M₀.toDecorated →
            ((rowSitePair g).site false A).cap.blue.IsGluing M'.toDecorated M₀.toDecorated := by
  have := TensorCat.functorCategory_monoidalPreadditive (C := C) (Discrete (Fin (g + 1) → C))
  have harc : ∀ c : LabelColour (Fin (g + 1)) C, couponRows (littleArc .unit c) = ∅ := fun c => by
    simp [littleArc, RibbonDiagramB.nestedCup, couponRows]
  let K := LabelColour (Fin (g + 1)) C
  let c : ℕ → K := fun j => red C (Fin.ofNat (g + 1) j)
  have hθ' := TensorCat.isRibbon_familyTwist fun _ : Fin (g + 1) → C => hθ
  -- the word without strands
  obtain ⟨N, hN, hrow⟩ := exists_wordGraph hθ' hδ hδ1 hnhd c
    (linkedWord (leg i) emptyCap (fun j => littleArc .unit (c j)) (g + 1) (blueCoupon x))
    fun j => j.elim0
  have h0 : (rowSurface (C := K) g (Shrink.half true) []).marks = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨j, _⟩ => j.elim0
  obtain ⟨N₁, hN₁, -⟩ := exists_graph_of_marks_eq (S := rowSurface g _ _)
    (T := DecoratedSurface.empty) (m := (handleSurface g : DecoratedSurface K).marks)
    (hm := finite_empty) (hi := injOn_empty _)
    (n := (DecoratedSurface.empty : DecoratedSurface K).marks) (hn := finite_empty)
    (hj := injOn_empty _) h0.symm rfl N
  let S := (handleSurface g : DecoratedSurface C).labelled (Fin (g + 1) → C)
  let S' := (DecoratedSurface.empty : DecoratedSurface C).labelled (Fin (g + 1) → C)
  obtain ⟨N₀, hN₀, hrow₀⟩ := exists_graph_of_marks_eq (S := rowSurface g _ _)
    (T := DecoratedSurface.empty) (m := S.marks) (hm := S.finite_marks) (hi := S.injOn_pt)
    (n := S'.marks) (hn := S'.finite_marks) (hj := S'.injOn_pt) ((image_empty _).trans h0.symm)
    (image_empty _) N
  let s : C → Fin (g + 1) → C := fun X _ => X
  let M : DecoratedCobordism (handleSurface g : DecoratedSurface C).blue
      DecoratedSurface.empty.blue := (⟨_, N₀, 0⟩ : DecoratedCobordism S S').read s
  have hM : IsBichrome i M.graph.diagram := by
    refine isBichrome_read i x (fun _ => .inl fun _ => rfl) rfl (fun j _ r hr => ?_) (hrow₀ _ hrow)
      fun z hz₀ => ?_
    · exact ((harc (c j)).le hr).elim
    · let Q : Set K := {c | (∃ j, c = red C j) ∨ ∃ V, c = blue V}
      rw [footedFigure_of_pts_eq_empty _ pts_boundary_guideRow_unit] at hN
      obtain ⟨z, ⟨z, hz, rfl⟩ | ⟨j, -, -, hz⟩, rfl⟩ := (congrArg Prod.fst (hN₀.trans hN)).le hz₀
      · exact colour_linkedWord_emptyCap (Q := Q) (leg i) (.inr ⟨F, rfl⟩) (fun j => .inl ⟨_, rfl⟩)
          (blueCoupon x) z hz
      · exact .inl ⟨_, hz⟩
  refine ⟨⟨M, hM⟩, fun y hy => ?_, fun A => ?_⟩
  · have : ConnectedSpace (BichromeCobordism.toDecorated ⟨M, hM⟩).toBordismB.carrier :=
      Complement.connectedSpace g
    exact (disjoint_left.1 hy ((PreconnectedSpace.connectedComponent_eq_univ y).ge (mem_univ _))
      ⟨topPoint g (0, 27 / 10), rfl⟩).elim
  obtain ⟨cap, hcap, hcol, hcoup, hglue⟩ := exists_isGluing_word (leg i) hθ' false (blue A : K)
    hδ hnhd hfeet (link := linkLoops g) (fun j z hz => mem_of_mem_linkLoops _ hz) (blueCoupon x)
  refine ⟨cap, hcap, hcol, hcoup, fun G f T hT M₀ hM₀ => ?_⟩
  obtain ⟨V, hV, hglued⟩ := hglue c N₁ (hN₁.trans hN)
  rw [show (fun X => turnedLabel G 0 fun _ => X : C → Fin (g + 1) → C) = s from
    funext₂ fun X j => (if_neg (Nat.not_lt_zero _)).trans (ite_self _)] at hM₀
  exact isGluing_blue_read s ((rowSitePair g).site false A).cap
    (S'' := DecoratedSurface.empty) (l := (DecoratedSurface.empty : DecoratedSurface K).marks)
    (hl := finite_empty) (hk := injOn_empty _) (W := Complement.bordism g)
    (W' := Complement.bordism g) (N₀ := N₀) (N₁ := N₁) (T := T) (V := V)
    (K' := ((rowSitePair g).site false (blue A : K)).cap.graph)
    (figure_cap_obj g false A (Functor.const (Discrete (Fin (g + 1) → C))))
    (hN₀.trans hN₁.symm) (hT.trans ((wordFigure_congr cap (blueCoupon x)
      fun j _ => if_neg (Nat.not_lt_zero j)).trans hV.symm)) hglued
    ((((rowSitePair g).site false A).surface.marks_blue_eq_image s).trans
      (congrArg (Recolour.mark (relabel s) '' ·)
        (marks_site_obj g false A (Functor.const (Discrete (Fin (g + 1) → C)))).symm))
    ((image_empty _).trans (image_empty _).symm) ((image_empty _).trans (image_empty _).symm) hM₀

end DGGPR

end
