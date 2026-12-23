/-
The strict Segal condition for bordisms with coloured boundary.
-/
import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.Glue
import Canon.Lemmas.AdditionalLemmas.PBordSegal.StrictSegal

/-!
# Bordisms with coloured boundary form a strict multiple category

In every direction the simplicial spaces of tuples of bordisms with coloured boundary satisfy the
strict Segal condition: a tuple on `p + q` steps is the same as one on `p` steps and one on `q`
steps that agree on the object between them.

## Main results

* `HigherBord.PBordStrBdryGamma.isPullback_map`: gluing in one direction, as a pullback square.
* `HigherBord.PBordStrBdryGamma.isPullback_row`: the strict Segal condition.
-/

open Bundle CategoryTheory Opposite Limits Simplicial HigherCat AdditionalLemmas.PBordSegal

namespace HigherBord.PBordStrBdryGamma

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n d : ℕ} {i : Fin d}

/-- A square of multi-indices that adds rows of intervals in one direction and is constant in the
other directions goes to a pullback square. -/
theorem isPullback_map {K K₁ K₂ K₀ : (Fin d → SimplexCategory)ᵒᵖ} {g₁ : K ⟶ K₁} {g₂ : K ⟶ K₂}
    {c₁ : K₁ ⟶ K₀} {c₂ : K₂ ⟶ K₀} (w : g₁ ≫ c₁ = g₂ ≫ c₂)
    (hi : IsConcat (c₁.unop i).toOrderHom (c₂.unop i).toOrderHom (g₁.unop i).toOrderHom
      (g₂.unop i).toOrderHom)
    (hj : ∀ j, j ≠ i → IsRepeat (c₁.unop j).toOrderHom (c₂.unop j).toOrderHom
      (g₁.unop j).toOrderHom (g₂.unop j).toOrderHom) (m : SegalGamma) :
    IsPullback (((PBordStrBdryGamma F E n d).obj m).map g₁)
      (((PBordStrBdryGamma F E n d).obj m).map g₂) (((PBordStrBdryGamma F E n d).obj m).map c₁)
      (((PBordStrBdryGamma F E n d).obj m).map c₂) := by
  have hw : ((PBordStrBdryGamma F E n d).obj m).map g₁ ≫
      ((PBordStrBdryGamma F E n d).obj m).map c₁ =
        ((PBordStrBdryGamma F E n d).obj m).map g₂ ≫
          ((PBordStrBdryGamma F E n d).obj m).map c₂ := by
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app hw L, fun p q h => ?_, fun p₁ p₂ h => ?_⟩
  · exact (StableBdryTuple.existsUnique_reindex hi hj _ _
      (congrArg (fun t => t.app L q) hw)).unique ⟨h.1, h.2⟩ ⟨rfl, rfl⟩
  · exact (StableBdryTuple.existsUnique_reindex hi hj p₁ p₂ h).exists

variable (F E n) in
/-- The simplicial space of the tuples of `m` bordisms with coloured boundary whose number of
intervals varies in the direction `i` alone. -/
abbrev row (i : Fin d) (K : Fin d → SimplexCategory) (m : SegalGamma) : SimplicialObject SSet.{0} :=
  NUpleSimplicialSpace.slice ((PBordStrBdryGamma F E n d).obj m) i K

/-- **The strict Segal condition** for bordisms with coloured boundary in the direction `i`. -/
theorem isPullback_row (i : Fin d) (K : Fin d → SimplexCategory) (p q : ℕ) (m : SegalGamma) :
    IsPullback
      ((row F E n i K m).map
        (SimplexCategory.subinterval 0 p (by omega) : ⦋p⦌ ⟶ ⦋p + q⦌).op)
      ((row F E n i K m).map (SimplexCategory.subinterval p q le_rfl : ⦋q⦌ ⟶ ⦋p + q⦌).op)
      ((row F E n i K m).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op)
      ((row F E n i K m).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op) :=
  isPullback_map (map_subinterval_comp_map_const (sliceFunctor i K).op p q)
    (isConcat_map (if_pos rfl) p q) (fun _ hj => isRepeat_map (if_neg hj) p q) m

end HigherBord.PBordStrBdryGamma
