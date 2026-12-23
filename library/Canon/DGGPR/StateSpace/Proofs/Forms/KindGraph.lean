import Canon.DGGPR.StateSpace.Proofs.Bichrome.CapValue
import Canon.DGGPR.StateSpace.Proofs.Forms.KindBichrome
import Canon.DGGPR.StateSpace.Proofs.Forms.SiteColours
import Canon.DGGPR.StateSpace.Proofs.Forms.WordGraph
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Glue

/-!
# The cobordisms of words with a colour for each red cycle

## Main results

* `DGGPR.exists_kindGraph`: the graph of a word outside the handlebody.
* `DGGPR.isBichrome_read`: the cobordism is bichrome when each label varies freely or is fixed.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace
open Canon.SpinTQFT
open RibbonDiagramB (obj couponRows)

universe v u

noncomputable section

namespace DGGPR

/-- A graph of a bordism between surfaces with the same marked points. -/
theorem exists_graph_of_marks_eq {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [RightRigidCategory K] {S T : DecoratedSurface K} {m : Set (MarkedPoint K S.surface)}
    {hm : m.Finite} {hi : InjOn MarkedPoint.pt m} {n : Set (MarkedPoint K T.surface)}
    {hn : n.Finite} {hj : InjOn MarkedPoint.pt n} (h : m = S.marks) (h' : n = T.marks)
    {W : BordismB S.surface T.surface} (G : CobordismGraph (S := S) (S' := T) W) :
    ∃ G₀ : CobordismGraph (S := (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface K))
        (S' := (⟨T.toExtendedSurface, n, hn, hj⟩ : DecoratedSurface K)) W,
      G₀.figure = G.figure ∧ ∀ R : Set (List (K × Bool) × List (K × Bool) × Arrow K),
        (∀ c, G.diagram.couponRow c ∈ R) → ∀ c, G₀.diagram.couponRow c ∈ R := by
  subst h h'
  exact ⟨G, rfl, fun _ h => h⟩

open LabelColour

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {J : Type}

/-- A cobordism with the drawing of a word is bichrome when each label varies freely or is fixed. -/
theorem isBichrome_read {κ : ℕ → J} {L R : FreeMonoidalCategory (LabelColour J C × Bool)}
    {cap : RibbonDiagramB (LabelColour J C) (guideRow L R) .unit}
    {b : ∀ j, RibbonDiagramB (LabelColour J C) (FreeMonoidalCategory.unit.tensor L)
      ((cyclePair (red C (κ j))).tensor L)}
    {n : ℕ} (x : obj (blueRow F n .unit) ⟶ 𝟙_ C) {s : C → J → C}
    (hs : ∀ j, (∀ X, s X j = X) ∨ ∃ P, ∀ X, s X j = P) (hcap : couponRows cap = ∅)
    (hb : ∀ j < n, ∀ r ∈ couponRows (b j),
      (∀ a ∈ r.1 ++ r.2.1, ∃ V, (relabel s).obj a.1 = BichromeColour.blue V) ∧
        ∃ f : Arrow C, ∀ X, Arrow.mk (r.2.2.hom.app ⟨s X⟩) = f)
    {S T : DecoratedSurface C} {U : DecoratedCobordism (S.labelled (J → C)) (T.labelled (J → C))}
    (hU : ∀ c, U.graph.diagram.couponRow c ∈
      couponRows (linkedWord (leg i) cap b n (blueCoupon x)))
    (hcol : ∀ z ∈ U.graph.figure.1, (∃ j, z.2.2.2 = red C j) ∨ ∃ V, z.2.2.2 = blue V) :
    IsBichrome i (U.read s).graph.diagram := by
  refine isBichrome_relabel_linkedWord i x hs hcap hb hU (fun r => ?_) (fun e he => ?_) rfl rfl
  · obtain ⟨-, z, hz, -, e⟩ := U.graph.exists_mem_figure_of_strand (r := r)
      ⟨by norm_num, by norm_num⟩ (strand_half_mem_openCube _ r)
    exact e ▸ hcol z hz
  · obtain ⟨top, a, ha, h, -⟩ := U.graph.diagram.free_end e he
    rw [h]
    cases top
    · obtain ⟨p, hp, _, h'⟩ := U.graph.bottom_end a ha
      exact (DecoratedSurface.colour_labelled hp).imp fun V => h'.1.trans
    · obtain ⟨p, hp, _, h'⟩ := U.graph.top_end a ha
      exact (DecoratedSurface.colour_labelled hp).imp fun V => h'.1.trans

end

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)
  {A G : C} {g : ℕ}

/-- **The graph of a word** outside the handlebody. -/
theorem exists_kindGraph (hθ : TensorCat.IsRibbon θ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hcube : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g (Shrink.half true))
    (cap : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
      (guideRow (.of (blue A, true)) (.of (blue A, false))) .unit)
    (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) (m : ℕ) :
    ∃ T : CobordismGraph (S := ((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
        (S' := DecoratedSurface.empty.labelled (Fin (g + 1) → C)) (Complement.bordism g),
      T.figure = kindFigure i cap f x m (Shrink.half true) δ ∧
        ∀ c, T.diagram.couponRow c ∈ couponRows (kindWord i cap f x m) := by
  have := TensorCat.functorCategory_monoidalPreadditive (C := C) (Discrete (Fin (g + 1) → C))
  obtain ⟨T, hT, hrow⟩ := exists_wordGraph (TensorCat.isRibbon_familyTwist fun _ => hθ) hδ hδ' hcube
    (fun j => red C (Fin.ofNat (g + 1) j)) (kindWord i cap f x m) (rowPlace_strandRow _)
  let S := ((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C)
  let S' := (DecoratedSurface.empty : DecoratedSurface C).labelled (Fin (g + 1) → C)
  obtain ⟨T₀, hT₀, hrow₀⟩ := exists_graph_of_marks_eq (S := rowSurface g _ _)
    (T := DecoratedSurface.empty) (m := S.marks) (hm := S.finite_marks) (hi := S.injOn_pt)
    (n := S'.marks) (hn := S'.finite_marks) (hj := S'.injOn_pt) ((marks_site_obj g false A
      (Functor.const (Discrete (Fin (g + 1) → C)))).symm.trans (marks_surface_rowSite g true _))
    (image_empty _) T
  exact ⟨T₀, hT₀.trans hT, hrow₀ _ hrow⟩

end DGGPR

end
