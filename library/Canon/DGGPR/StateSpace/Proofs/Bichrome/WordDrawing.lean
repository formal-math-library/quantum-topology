import Canon.DGGPR.StateSpace.Proofs.Bichrome.Guide
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Steps
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Strands

/-!
# The cap of a site before a word

The cap of a site before a word without strands adds two strands beside the word.

## Main results

* `DGGPR.exists_isGluing_word`
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace Canon.SpinTQFT

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {g : ℕ}
  {s : Shrink} {δ : ℝ} {link : ℕ → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

omit [RigidCategory C] in
/-- A figure over no points is not continued below. -/
theorem footedFigure_of_pts_eq_empty [RightRigidCategory C] {X Y : FreeMonoidalCategory (C × Bool)}
    (E : RibbonDiagramB C X Y) (h : (RibbonDiagramB.boundary X).pts = ∅) :
    footedFigure E = E.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨.inr hz, ?_⟩⟩) rfl
  · rintro ⟨⟨_, ⟨a, ha, _⟩, rfl⟩ | hz, -⟩
    exacts [(h.le ha).elim, hz]
  · exact lt_of_lt_of_le (by norm_num) (mem_cube_of_mem_figure E hz).2.1

omit [Category.{v} C] [MonoidalCategory C] [RigidCategory C] in
/-- The row of a word without strands has no points. -/
theorem pts_boundary_guideRow_unit : (RibbonDiagramB.boundary ((FreeMonoidalCategory.unit.tensor
    (.unit : FreeMonoidalCategory (C × Bool))).tensor (guideRow .unit .unit))).pts = ∅ :=
  eq_empty_of_forall_notMem fun a ha => by
    rcases ha with ⟨a, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩ |
      ⟨a, (⟨a, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩ <;> exact ha.elim

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {θ : 𝟭 C ≅ 𝟭 C}

/-- **The cap of a site before a word without strands** is the word with the little arcs beside the
strands. -/
theorem exists_isGluing_word (hθ : TensorCat.IsRibbon θ) (b : Bool) (A : C) (hδ : 0 < δ)
    (hnhd : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g (Shrink.half (!b)))
    (hfeet : ∀ p ∈ guideBlock 1, wordPlace g δ p ∈ cofillingNhd g (Shrink.half (!b)))
    (hlink : ∀ j, ∀ z ∈ link j, z.1 ∈ cofillingNhd g (Shrink.half (!b)) ∧ 19 / 32 ≤ z.1.2.2)
    (x : RibbonDiagramB.obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) :
    ∃ cap : RibbonDiagramB C (guideRow (.of (A, true)) (.of (A, false))) .unit,
      RibbonDiagramB.eval θ cap =
        (λ_ A).hom ▷ ((Aᘁ : C)) ≫ ModifiedTrace.twistedEvaluation θ A ∧
      (∀ z ∈ cap.figure.1, z.2.2.2 = A) ∧ cap.figure.2 = ∅ ∧
      ∀ (c : ℕ → C) (N : CobordismGraph (S := DefectTQFT.HandlebodyModel.handleSurface g)
          (S' := DecoratedSurface.empty) (Complement.bordism g)),
        N.figure = wordFigure i emptyCap g (Shrink.half (!b)) δ link x
          (fun j => ⟨c j, littleArc _ (c j)⟩) →
        ∃ G : CobordismGraph (S := ((rowSitePair g).site b A).surface)
            (S' := DecoratedSurface.empty) (Complement.bordism g),
          G.figure = wordFigure i cap g (Shrink.half (!b)) δ link x
            (fun j => ⟨c j, littleArc _ (c j)⟩) ∧
          ((rowSitePair g).site b A).cap.IsGluing (⟨Complement.bordism g, N, 0⟩ :
              DecoratedCobordism (DefectTQFT.HandlebodyModel.handleSurface g)
                DecoratedSurface.empty) ⟨Complement.bordism g, G, 0⟩ := by
  obtain ⟨cap, hcap, hcol, hcoup, hglue⟩ := exists_isGluing_guide hθ g b A hδ hfeet
  refine ⟨cap, hcap, hcol, hcoup, fun c N hN => ?_⟩
  set E := linkedWord i emptyCap (fun j => littleArc .unit (c j)) (g + 1) x
  have hfoot : footedFigure E = E.figure :=
    footedFigure_of_pts_eq_empty E pts_boundary_guideRow_unit
  obtain ⟨hguide₁, hguide₂⟩ := notMem_guideBlock_of_mem_linkedWord c (g + 1) x
  have hcube₁ : ∀ z ∈ E.figure.1, z.1 ∈ wordCube := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_cube_of_mem_figure E hz
    exact ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2, h2⟩
  have hcube₂ : ∀ κ ∈ E.figure.2, ∀ q, κ.1 q ∈ wordCube := fun κ hκ q => by
    obtain ⟨h1, h2⟩ := RibbonDiagramB.mem_openCube_of_mem_figure_snd E hκ q
    exact ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2, Ioo_subset_Icc_self h2⟩
  have hr : 0 < (1 / 2 : ℝ) ^ (g + 1) := by positivity
  have hr' : (1 / 2 : ℝ) ^ (g + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) g.succ_ne_zero
  obtain ⟨G, hG, hglued⟩ := hglue N _ hN
    (by
      rintro _ (⟨z, hz, rfl⟩ | ⟨j, -, hz, -⟩)
      exacts [hnhd _ (hcube₁ z (hfoot ▸ hz)), (hlink j _ hz).1])
    (by
      rintro _ (⟨κ, hκ, rfl⟩ | hκ) q
      exacts [hnhd _ (hcube₂ κ hκ q), hκ.elim])
    ((1 - (1 / 2) ^ (g + 1)) / 2) ((1 / 2) ^ (g + 1) / 4) (by linarith) (by linarith) (by linarith)
    (by
      rintro _ (⟨z, hz, rfl⟩ | ⟨j, -, hz, -⟩) ⟨p, hp, e⟩
      · exact hguide₁ z (hfoot ▸ hz) (injective_wordPlace g hδ e ▸ hp)
      · have h1 := (hlink j _ hz).2
        rw [← show _ = _ from e] at h1
        have h2 := hp.2.2.2
        simp only [wordPlace] at h1
        linarith)
    (by
      rintro _ (⟨κ, hκ, rfl⟩ | hκ) q ⟨p, hp, e⟩
      · exact hguide₂ κ hκ q (injective_wordPlace g hδ e ▸ hp)
      · exact hκ.elim)
  refine ⟨G, hG.trans (congrArg (closingImage g _) ?_), hglued⟩
  rw [sup_right_comm, ← Figure.map_sup]
  exact congrArg (fun T => Figure.map (wordPlace g δ) T ⊔ _) (footedFigure_linkedWord A cap ..).symm

end

end DGGPR

end
