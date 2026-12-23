import Canon.HigherFusion.Ribbon.Proofs.ColumnComparisons
import Canon.HigherFusion.Ribbon.Proofs.QuadrantFrames

/-!
# The interchange of the two products at vertices

At a vertex of two by two intervals slide the edges to the quadrants of a frame.  The two
composites of the products then differ by the slide between the two straightenings of four blocks,
the interchange of the braiding.

## Main results

* `HigherFusion.Ribbon.interchange_of_quadrants`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-- The interchange from the two composites read in quadrants. -/
theorem interchange_of_readings {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {a b c d ab cd ac bd top AB AB' wab wcd wac wbd : C}
    {u v w z : C} {fa : a ⟶ u} {fb : b ⟶ v} {fc : c ⟶ w} {fd : d ⟶ z}
    {ψ₂ : a ⊗ b ⟶ ab} {ψ₀ : c ⊗ d ⟶ cd} {χ₁ : ab ⊗ cd ⟶ top} {χ₂ : a ⊗ c ⟶ ac}
    {χ₀ : b ⊗ d ⟶ bd} {ψ₁ : ac ⊗ bd ⟶ top}
    {gab : ab ⟶ wab} {gcd : cd ⟶ wcd} {gac : ac ⟶ wac} {gbd : bd ⟶ wbd}
    {fA : top ≅ AB} {fB : top ⟶ AB'} {e₂ : wab = u ⊗ v} {e₀ : wcd = w ⊗ z}
    {e₂' : wac = u ⊗ w} {e₀' : wbd = v ⊗ z} {eA : AB = wab ⊗ wcd} {eB : AB' = wac ⊗ wbd}
    {δ : AB ⟶ AB'}
    (h₂ : fa ⊗ₘ fb = ψ₂ ≫ gab ≫ eqToHom e₂) (h₀ : fc ⊗ₘ fd = ψ₀ ≫ gcd ≫ eqToHom e₀)
    (h₁ : gab ⊗ₘ gcd = χ₁ ≫ fA.hom ≫ eqToHom eA)
    (k₂ : fa ⊗ₘ fc = χ₂ ≫ gac ≫ eqToHom e₂') (k₀ : fb ⊗ₘ fd = χ₀ ≫ gbd ≫ eqToHom e₀')
    (k₁ : gac ⊗ₘ gbd = ψ₁ ≫ fB ≫ eqToHom eB) (hδ : fA.hom ≫ δ = fB)
    (hμ : δ ≫ eqToHom (eB.trans (by rw [e₂', e₀'])) =
      eqToHom (eA.trans (by rw [e₂, e₀])) ≫ tensorμ u v w z) :
    (ψ₂ ⊗ₘ ψ₀) ≫ χ₁ = tensorμ a b c d ≫ (χ₂ ⊗ₘ χ₀) ≫ ψ₁ := by
  subst e₂ e₀ e₂' e₀' eA eB
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h₂ h₀ h₁ k₂ k₀ k₁ hμ
  subst hμ hδ
  have : IsIso (tensorμ u v w z) :=
    ⟨tensorδ u v w z, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  refine (cancel_mono (fA.hom ≫ tensorμ u v w z)).1 ?_
  calc ((ψ₂ ⊗ₘ ψ₀) ≫ χ₁) ≫ fA.hom ≫ tensorμ u v w z
      = ((fa ⊗ₘ fb) ⊗ₘ fc ⊗ₘ fd) ≫ tensorμ u v w z := by
        rw [h₂, h₀, ← tensorHom_comp_tensorHom]
        simp only [Category.assoc]
        rw [reassoc_of% h₁]
    _ = tensorμ a b c d ≫ ((fa ⊗ₘ fc) ⊗ₘ fb ⊗ₘ fd) := tensorμ_natural _ _ _ _
    _ = (tensorμ a b c d ≫ (χ₂ ⊗ₘ χ₀) ≫ ψ₁) ≫ fA.hom ≫ tensorμ u v w z := by
        rw [k₂, k₀, ← tensorHom_comp_tensorHom, k₁]
        simp only [Category.assoc]

variable (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋2⦌ ⦋0⦌) 0)

/-- The interchange at a vertex, given the class between the two straightenings of four blocks. -/
theorem interchange_of_quadrants
    (hcross : ∀ {y : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0} (F : BoxFrame y.I)
      {a b c d : ℕ} {P₂₂ : PointConfig a} {P₀₂ : PointConfig b} {P₂₀ : PointConfig c}
      {P₀₀ : PointConfig d} (S₂₂ : Straightening P₂₂) (S₀₂ : Straightening P₀₂)
      (S₂₀ : Straightening P₂₀) (S₀₀ : Straightening P₀₀),
      HasFrameConfig y F (ExtSimplex.vertex 0) 0
        (((P₂₂.juxtapose P₀₂).rescale (c := 1 / 2) one_half_pos).stack
          ((P₂₀.juxtapose P₀₀).rescale (c := 1 / 2) one_half_pos)) →
      HasFrameConfig y F (ExtSimplex.vertex 0) 0
        (((P₂₂.stack P₂₀).juxtapose (P₀₂.stack P₀₀)).rescale (c := 1 / 2) one_half_pos) →
      ∃ δ : wordObj (((S₂₂.juxtapose S₀₂).rescale (c := 1 / 2) one_half_pos).stack
            ((S₂₀.juxtapose S₀₀).rescale (c := 1 / 2) one_half_pos)) ⟶
          wordObj (((S₂₂.stack S₂₀).juxtapose (S₀₂.stack S₀₀)).rescale (c := 1 / 2) one_half_pos),
        SlidesFrame y F F (ExtSimplex.vertex 0) 0
          (((S₂₂.juxtapose S₀₂).rescale (c := 1 / 2) one_half_pos).stack
            ((S₂₀.juxtapose S₀₀).rescale (c := 1 / 2) one_half_pos))
          (((S₂₂.stack S₂₀).juxtapose (S₀₂.stack S₀₀)).rescale (c := 1 / 2) one_half_pos) δ ∧
        δ ≫ eqToHom ((wordObj_split _ _).trans (by rw [wordObj_stack, wordObj_stack])) =
          eqToHom ((wordObj_stack _ _).trans (by rw [wordObj_split, wordObj_split])) ≫
            tensorμ (wordObj S₂₂) (wordObj S₀₂) (wordObj S₂₀) (wordObj S₀₀)) :
    InterchangeAtVertex columnTensor columnStack x := by
  let row : Fin 3 → OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0 := fun k =>
    x.reindex (secondSelect (SimplexCategory.δ k) ⦋2⦌ ⦋0⦌)
  let col : Fin 3 → OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0 := fun k =>
    x.reindex (firstSelect (SimplexCategory.δ k) ⦋2⦌ ⦋0⦌)
  have h₀ := isSplitAt_middle (x.I 0)
  have h₁ := isSplitAt_middle (x.I 1)
  set c₀ : ExtSimplex 0 → ℝ := middle (x.I 0) 1
  set c₁ : ExtSimplex 0 → ℝ := middle (x.I 1) 1
  set V₀ : ExtSimplex 0 → ℝ := fun p => (x.I 0).b (Fin.last 2) p - (x.I 0).a 0 p
  set V₁ : ExtSimplex 0 → ℝ := fun p => (x.I 1).b (Fin.last 2) p - (x.I 1).a 0 p
  have H : ∀ k, IsSplitAt ((row k).I 0) c₀ V₀ := fun k =>
    ⟨h₀.smooth, h₀.smooth_width, h₀.pos, h₀.mem, h₀.le, h₀.ge⟩
  have K : ∀ k, IsSplitAt ((col k).I 1) c₁ V₁ := fun k =>
    ⟨h₁.smooth, h₁.smooth_width, h₁.pos, h₁.mem, h₁.le, h₁.ge⟩
  have r₂ : IsSpan ((row 2).I 1) (c₁ - V₁) c₁ :=
    ⟨(K 1).spanLower.smooth_left, (K 1).spanLower.smooth_right, (K 1).spanLower.lt,
      (K 1).spanLower.le, (K 1).spanLower.ge⟩
  have r₀ : IsSpan ((row 0).I 1) c₁ (c₁ + V₁) :=
    ⟨(K 1).spanUpper.smooth_left, (K 1).spanUpper.smooth_right, (K 1).spanUpper.lt,
      (K 1).spanUpper.le, (K 1).spanUpper.ge⟩
  have r₁ : IsSpan ((row 1).I 1) (c₁ - V₁) (c₁ + V₁) :=
    ⟨(K 1).spanRow.smooth_left, (K 1).spanRow.smooth_right, (K 1).spanRow.lt,
      (K 1).spanRow.le, (K 1).spanRow.ge⟩
  have s₂ : IsSpan ((col 2).I 0) (c₀ - V₀) c₀ :=
    ⟨(H 1).spanLeft.smooth_left, (H 1).spanLeft.smooth_right, (H 1).spanLeft.lt,
      (H 1).spanLeft.le, (H 1).spanLeft.ge⟩
  have s₀ : IsSpan ((col 0).I 0) c₀ (c₀ + V₀) :=
    ⟨(H 1).spanRight.smooth_left, (H 1).spanRight.smooth_right, (H 1).spanRight.lt,
      (H 1).spanRight.le, (H 1).spanRight.ge⟩
  have s₁ : IsSpan ((col 1).I 0) (c₀ - V₀) (c₀ + V₀) :=
    ⟨(H 1).span.smooth_left, (H 1).span.smooth_right, (H 1).span.lt, (H 1).span.le,
      (H 1).span.ge⟩
  have comm : ∀ k k', tensorFace k (row k') = stackFace k' (col k) := fun _ _ =>
    reindex_select_comm _ _ x
  obtain ⟨a, P₂₂, S₂₂, q₂₂⟩ := exists_straightened (tensorFace 2 (row 2)) ((H 2).leftSpans r₂)
  obtain ⟨b, P₀₂, S₀₂, q₀₂⟩ := exists_straightened (tensorFace 0 (row 2)) ((H 2).rightSpans r₂)
  obtain ⟨c, P₂₀, S₂₀, q₂₀⟩ := exists_straightened (tensorFace 2 (row 0)) ((H 0).leftSpans r₀)
  obtain ⟨d, P₀₀, S₀₀, q₀₀⟩ := exists_straightened (tensorFace 0 (row 0)) ((H 0).rightSpans r₀)
  have q₁₂ := (H 2).hasFrameConfig_spans r₂ q₂₂ q₀₂
  have q₁₀ := (H 0).hasFrameConfig_spans r₀ q₂₀ q₀₀
  have q₁ := (K 1).hasFrameConfig_stackSpans s₁
    (HasFrameConfig.congr_frame (comm 1 2) (F := (K 1).lowerSpans s₁)
      (F' := (H 2).longSpans r₂) (by funext j p; fin_cases j <;> rfl)
      (by funext j p; fin_cases j <;> rfl) q₁₂)
    (HasFrameConfig.congr_frame (comm 1 0) (F := (K 1).upperSpans s₁)
      (F' := (H 0).longSpans r₀) (by funext j p; fin_cases j <;> rfl)
      (by funext j p; fin_cases j <;> rfl) q₁₀)
  have q₂₁ := (K 2).hasFrameConfig_stackSpans s₂
    (HasFrameConfig.congr_frame (comm 2 2) (F := (K 2).lowerSpans s₂)
      (F' := (H 2).leftSpans r₂) (by funext j p; fin_cases j <;> rfl)
      (by funext j p; fin_cases j <;> rfl) q₂₂)
    (HasFrameConfig.congr_frame (comm 2 0) (F := (K 2).upperSpans s₂)
      (F' := (H 0).leftSpans r₀) (by funext j p; fin_cases j <;> rfl)
      (by funext j p; fin_cases j <;> rfl) q₂₀)
  have q₀₁ := (K 0).hasFrameConfig_stackSpans s₀
    (HasFrameConfig.congr_frame (comm 0 2) (F := (K 0).lowerSpans s₀)
      (F' := (H 2).rightSpans r₂) (by funext j p; fin_cases j <;> rfl)
      (by funext j p; fin_cases j <;> rfl) q₀₂)
    (HasFrameConfig.congr_frame (comm 0 0) (F := (K 0).upperSpans s₀)
      (F' := (H 0).rightSpans r₀) (by funext j p; fin_cases j <;> rfl)
      (by funext j p; fin_cases j <;> rfl) q₀₀)
  let A₂₁ : BoxFrame (tensorFace 2 (row 1)).I := (H 1).leftSpans r₁
  let A₀₁ : BoxFrame (tensorFace 0 (row 1)).I := (H 1).rightSpans r₁
  have q₂₁' : HasFrameConfig (tensorFace 2 (row 1)) A₂₁ (ExtSimplex.vertex 0) 0 _ :=
    HasFrameConfig.congr_frame (comm 2 1).symm (F' := (K 2).longRowSpans s₂)
      (by funext j p; fin_cases j <;> rfl) (by funext j p; fin_cases j <;> rfl) q₂₁
  have q₀₁' : HasFrameConfig (tensorFace 0 (row 1)) A₀₁ (ExtSimplex.vertex 0) 0 _ :=
    HasFrameConfig.congr_frame (comm 0 1).symm (F' := (K 0).longRowSpans s₀)
      (by funext j p; fin_cases j <;> rfl) (by funext j p; fin_cases j <;> rfl) q₀₁
  let W : BoxFrame (stackFace 1 (col 1)).I := (K 1).longRowSpans s₁
  have qB : HasFrameConfig (stackFace 1 (col 1)) W (ExtSimplex.vertex 0) 0 _ :=
    HasFrameConfig.congr_frame (comm 1 1) (F' := (H 1).longSpans r₁)
      (by funext j p; fin_cases j <;> rfl) (by funext j p; fin_cases j <;> rfl)
      ((H 1).hasFrameConfig_spans r₁ q₂₁' q₀₁')
  obtain ⟨f₂₂, hf₂₂⟩ := exists_standardSlide _ q₂₂ S₂₂
  obtain ⟨f₀₂, hf₀₂⟩ := exists_standardSlide _ q₀₂ S₀₂
  obtain ⟨f₂₀, hf₂₀⟩ := exists_standardSlide _ q₂₀ S₂₀
  obtain ⟨f₀₀, hf₀₀⟩ := exists_standardSlide _ q₀₀ S₀₀
  obtain ⟨f₁₂, hf₁₂⟩ :=
    exists_standardSlide _ q₁₂ ((S₂₂.juxtapose S₀₂).rescale (c := 1 / 2) one_half_pos)
  obtain ⟨f₁₀, hf₁₀⟩ :=
    exists_standardSlide _ q₁₀ ((S₂₀.juxtapose S₀₀).rescale (c := 1 / 2) one_half_pos)
  obtain ⟨f₂₁, hf₂₁⟩ := exists_standardSlide _ q₂₁' (S₂₂.stack S₂₀)
  obtain ⟨f₀₁, hf₀₁⟩ := exists_standardSlide _ q₀₁' (S₀₂.stack S₀₀)
  obtain ⟨fA, hfA⟩ := exists_standardSlide _ q₁
    (((S₂₂.juxtapose S₀₂).rescale (c := 1 / 2) one_half_pos).stack
      ((S₂₀.juxtapose S₀₀).rescale (c := 1 / 2) one_half_pos))
  obtain ⟨fB, hfB⟩ := exists_standardSlide _ qB
    (((S₂₂.stack S₂₀).juxtapose (S₀₂.stack S₀₀)).rescale (c := 1 / 2) one_half_pos)
  obtain ⟨δ, hδ, hμ⟩ := hcross W S₂₂ S₀₂ S₂₀ S₀₀ q₁ qB
  exact interchange_of_readings (fA := fA)
    (columnTensor_at_spans (row 2) rfl rfl rfl (H 2) r₂ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      hf₂₂ hf₀₂ hf₁₂)
    (columnTensor_at_spans (row 0) rfl rfl rfl (H 0) r₀ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      hf₂₀ hf₀₀ hf₁₀)
    (columnStack_at_spans (col 1) (comm 1 2).symm (comm 1 0).symm rfl s₁ (K 1)
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩ ⟨rfl, rfl⟩
      hf₁₂ hf₁₀ hfA)
    (columnStack_at_spans (col 2) (comm 2 2).symm (comm 2 0).symm (comm 2 1).symm s₂ (K 2)
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩
      hf₂₂ hf₂₀ hf₂₁)
    (columnStack_at_spans (col 0) (comm 0 2).symm (comm 0 0).symm (comm 0 1).symm s₀ (K 0)
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩
      hf₀₂ hf₀₀ hf₀₁)
    (columnTensor_at_spans (row 1) rfl rfl (comm 1 1) (H 1) r₁ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      ⟨by funext j p; fin_cases j <;> rfl, by funext j p; fin_cases j <;> rfl⟩
      hf₂₁ hf₀₁ hfB)
    ((SlidesFrame.comp hfA hδ).unique hfB) hμ

end HigherFusion.Ribbon

end
