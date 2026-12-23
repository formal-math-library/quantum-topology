/-
Juxtapositions of deformable diagrams are deformable into each other.
-/
import Canon.Lemmas.RibbonGraph.TubeFamily

/-!
# Juxtapositions of deformable diagrams

Two smooth families of diagrams, moved into the two halves of the square, form a smooth family.

## Main statements

* `Export.exists_tensorFamily`: the juxtaposition of two families.
* `Export.isDeformableTo_of_isTensor`: juxtapositions of deformable diagrams are deformable.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- **The juxtaposition of two smooth families.** -/
theorem exists_tensorFamily {I : Set ℝ} (F : Diagram.Family A B I)
    (G : Diagram.Family A' B' I) :
    ∃ H : Diagram.Family (A.tensor A') (B.tensor B') I, ∀ t ht,
      (F.diagram t ht).IsTensor (G.diagram t ht) (H.diagram t ht) := by
  have hl := Block.isRect_lHalf
  have hr := Block.isRect_rHalf
  obtain ⟨F', hF'⟩ := F.exists_moveAlong (P := fun _ => Block.lHalf) contDiff_const
    (fun _ => by norm_num [Block.lHalf]) (fun _ p hp => hl.app_mem hp)
    fun _ => Eventually.of_forall fun _ => rfl
  obtain ⟨G', hG'⟩ := G.exists_moveAlong (P := fun _ => Block.rHalf) contDiff_const
    (fun _ => by norm_num [Block.rHalf]) (fun _ p hp => hr.app_mem hp)
    fun _ => Eventually.of_forall fun _ => rfl
  obtain ⟨H, hH⟩ := F'.exists_union G' (X := A.tensor A') (Y := B.tensor B') (fun t ht => by
    rw [disjoint_left, Diagram.support_eq_image_of_figure_eq _ _ (hF' t ht),
      Diagram.support_eq_image_of_figure_eq _ _ (hG' t ht)]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact Block.YBelow.app_ne hl hr
      (by norm_num [Block.YBelow, Block.lHalf, Block.rHalf, Block.rect])
      (Diagram.fst_mem_openSquare_of_mem_support _ hp)
      (Diagram.fst_mem_openSquare_of_mem_support _ hq)
      (Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) h.symm)
        (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h.symm))) rfl rfl
  exact ⟨H, fun t ht => (hH t ht).trans (by rw [hF', hG'])⟩

/-- Two juxtapositions of the same diagrams are deformable into each other. -/
theorem isDeformableTo_of_isTensor_self {F : Diagram A B} {G : Diagram A' B'}
    {S S' : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G S) (h' : F.IsTensor G S') :
    S.IsDeformableTo S' :=
  Diagram.isDeformableTo_of_figure_eq (Eq.trans h (Eq.symm h'))

/-- **Juxtapositions of deformable diagrams are deformable into each other.** -/
theorem isDeformableTo_of_isTensor {F F' : Diagram A B} {G G' : Diagram A' B'}
    (hF : F.IsDeformableTo F') (hG : G.IsDeformableTo G')
    {S S' : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G S) (h' : F'.IsTensor G' S') :
    S.IsDeformableTo S' := by
  have step : ∀ (Φ : Diagram.Family A B (Icc (0 : ℝ) 1))
      (Ψ : Diagram.Family A' B' (Icc (0 : ℝ) 1)) {S S' : Diagram (A.tensor A') (B.tensor B')},
      (Φ.diagram 0 (left_mem_Icc.2 zero_le_one)).IsTensor
        (Ψ.diagram 0 (left_mem_Icc.2 zero_le_one)) S →
      (Φ.diagram 1 (right_mem_Icc.2 zero_le_one)).IsTensor
        (Ψ.diagram 1 (right_mem_Icc.2 zero_le_one)) S' → S.IsDeformableTo S' := by
    intro Φ Ψ S S' h h'
    obtain ⟨H, hH⟩ := exists_tensorFamily Φ Ψ
    exact ((isDeformableTo_of_isTensor_self h (hH 0 _)).trans H.isDeformableTo).trans
      (isDeformableTo_of_isTensor_self (hH 1 _) h')
  have left : ∀ {F F' : Diagram A B} (G : Diagram A' B'), F.IsDeformableTo F' →
      ∀ {S S' : Diagram (A.tensor A') (B.tensor B')},
        F.IsTensor G S → F'.IsTensor G S' → S.IsDeformableTo S' := by
    intro F F' G hF
    induction hF with
    | rel F F' e =>
      intro S S' h h'
      rcases e with e | e
      · unfold Diagram.IsTensor at h h'
        exact Diagram.isDeformableTo_of_figure_eq (by rw [h, h', e])
      · obtain ⟨Φ, h₀, h₁⟩ := Diagram.isDeformationStep_iff_exists_family.1 e
        obtain ⟨K, hK⟩ := LatticeConjectures.Skein.exists_family_const G
        refine step Φ K ?_ ?_ <;> rw [hK]
        · rwa [← Φ.eq_diagram (left_mem_Icc.2 zero_le_one) h₀]
        · rwa [← Φ.eq_diagram (right_mem_Icc.2 zero_le_one) h₁]
    | refl F => exact fun h h' => isDeformableTo_of_isTensor_self h h'
    | symm F F' _ ih => exact fun h h' => (ih h' h).symm
    | trans F F₁ F₂ _ _ ih ih' =>
      intro S S' h h'
      obtain ⟨S₁, h₁⟩ := F₁.exists_isTensor G
      exact (ih h h₁).trans (ih' h₁ h')
  have right : ∀ (F : Diagram A B) {G G' : Diagram A' B'}, G.IsDeformableTo G' →
      ∀ {S S' : Diagram (A.tensor A') (B.tensor B')},
        F.IsTensor G S → F.IsTensor G' S' → S.IsDeformableTo S' := by
    intro F G G' hG
    induction hG with
    | rel G G' e =>
      intro S S' h h'
      rcases e with e | e
      · unfold Diagram.IsTensor at h h'
        exact Diagram.isDeformableTo_of_figure_eq (by rw [h, h', e])
      · obtain ⟨Φ, h₀, h₁⟩ := Diagram.isDeformationStep_iff_exists_family.1 e
        obtain ⟨K, hK⟩ := LatticeConjectures.Skein.exists_family_const F
        refine step K Φ ?_ ?_ <;> rw [hK]
        · rwa [← Φ.eq_diagram (left_mem_Icc.2 zero_le_one) h₀]
        · rwa [← Φ.eq_diagram (right_mem_Icc.2 zero_le_one) h₁]
    | refl G => exact fun h h' => isDeformableTo_of_isTensor_self h h'
    | symm G G' _ ih => exact fun h h' => (ih h' h).symm
    | trans G G₁ G₂ _ _ ih ih' =>
      intro S S' h h'
      obtain ⟨S₁, h₁⟩ := F.exists_isTensor G₁
      exact (ih h h₁).trans (ih' h₁ h')
  obtain ⟨S₁, h₁⟩ := F'.exists_isTensor G
  exact (left G hF h h₁).trans (right F' hG h₁ h')

end Export
