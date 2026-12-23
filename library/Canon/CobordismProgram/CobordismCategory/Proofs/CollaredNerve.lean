import Canon.CobordismProgram.CobordismCategory.ArrowTopology
import Canon.CobordismProgram.CobordismCategory.CollaredLifts
import Canon.CobordismProgram.CobordismCategory.Proofs.StringModel
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.CollaredStrings
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.ComparisonTheorems.CobordismComparison.WideNerve

/-!
# Strings of cobordisms whose structures are constant near the walls

The cobordisms whose structures restrict to those of their ends on the collars form a subcategory of
the cobordism category.  Its strings are the strings whose graph is a product near the times, and
its nerve is weakly equivalent to that of the cobordism category.

## Main results

* `ComparisonTheorems.CobordismCategory.forall_collaredLifts_iff`
* `ComparisonTheorems.CobordismCategory.areWeaklyEquivalent_collaredNerve`
-/

open CategoryTheory CobordismProgram Set ComparisonTheorems.StringFamilies
open ComparisonTheorems.TopologicalCategory

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d p : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}
  {x y : Obj θ} {ε c : ℝ}

/-- Among the times in `I` the graph is constant in time at distance less than `ε` from `c`. -/
def IsConstantNear (ε c : ℝ) (I : Set ℝ) (G : Set ((ℕ →₀ ℝ) × B)) : Prop :=
  ∀ t ∈ I, |t - c| < ε → ∀ v b, (atTime t v, b) ∈ G ↔ (atTime c v, b) ∈ G

omit [TopologicalSpace B] in
/-- The graph of a string is a product near the times if it is constant near each of them. -/
theorem isProductNear_iff {x : StringGraph B p} (hx : Monotone x.1) (hε : 0 < ε)
    (hG : ∀ z ∈ x.2, z.1 0 ∈ Icc (x.1 0) (x.1 (Fin.last p))) :
    IsProductNear ε x ↔ ∀ i, IsConstantNear ε (x.1 i) (Icc (x.1 0) (x.1 (Fin.last p))) x.2 := by
  refine ⟨fun h i t ht hti v b ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, ?_⟩
  · have := h i _ hz (x.1 i - t)
    rw [atTime_add_single, GMTW.time, atTime_zero, add_sub_cancel, sub_self, abs_zero] at this
    exact this hti hε ⟨hx (Fin.zero_le i), hx (Fin.le_last i)⟩
  · have := h i _ hz (t - x.1 i)
    rw [atTime_add_single, GMTW.time, atTime_zero, add_sub_cancel, sub_self, abs_zero] at this
    exact this hε hti ht
  · rintro h i ⟨w, b⟩ hw c h₁ h₂ h₃
    obtain ⟨v, hv⟩ := exists_atTime w
    rw [← hv, atTime_add_single]
    rw [← hv] at hw
    exact (h i _ h₃ h₂ v b).2 ((h i _ (hG (w, b) (hv ▸ hw)) h₁ v b).1 hw)

/-- The structure of a morphism restricts to those of its ends on the collars if it is constant near
both walls. -/
theorem collaredLifts_iff (f : x ⟶ y) : collaredLifts θ f ↔ ∃ ε > 0,
    IsConstantNear ε x.time (Icc x.time y.time) (Hom.graph f) ∧
      IsConstantNear ε y.time (Icc x.time y.time) (Hom.graph f) := by
  have hx : ∀ v b, (atTime x.time v, b) ∈ Hom.graph f ↔ (atTime x.time v, b) ∈ x.graph :=
    fun v b ↦ by
      rw [← Hom.graph_source f]
      exact (and_iff_left (atTime_zero _ _)).symm
  have hy : ∀ v b, (atTime y.time v, b) ∈ Hom.graph f ↔ (atTime y.time v, b) ∈ y.graph :=
    fun v b ↦ by
      rw [← Hom.graph_target f]
      exact (and_iff_left (atTime_zero _ _)).symm
  change Hom x y at f
  cases f with
  | id =>
    refine iff_of_true (.id x) ⟨1, one_pos, fun t ht _ v b ↦ ?_, fun t ht _ v b ↦ ?_⟩ <;>
      rw [le_antisymm ht.2 ht.1]
  | cobordism f =>
    constructor
    · rintro (_ | ⟨ε, hε, h⟩)
      refine ⟨ε, hε, fun t ht hε v b ↦ ?_, fun t ht hε v b ↦ ?_⟩
      · rw [hx]
        exact (h v b).1 t ⟨ht.1, by linarith [le_abs_self (t - x.time)]⟩
      · rw [hy]
        exact (h v b).2 t ⟨by linarith [neg_abs_le (t - y.time)], ht.2⟩
    · rintro ⟨ε, hε, h₁, h₂⟩
      refine .cobordism ⟨min ε (y.time - x.time), lt_min hε (sub_pos.2 f.time_lt), fun v b ↦
        ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
      · rw [← hx]
        exact h₁ t ⟨ht.1, by linarith [ht.2, min_le_right ε (y.time - x.time)]⟩ (by
          rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
          linarith [ht.2, min_le_left ε (y.time - x.time)]) v b
      · rw [← hy]
        exact h₂ t ⟨by linarith [ht.1, min_le_right ε (y.time - x.time)], ht.2⟩ (by
          rw [abs_of_nonpos (sub_nonpos.2 ht.2)]
          linarith [ht.1, min_le_left ε (y.time - x.time)]) v b

/-- Between the ends of a morphism the graph of a string is that of the morphism. -/
theorem isConstantNear_map_iff (σ : ComposableArrows (Obj θ) p) {i j : Fin (p + 1)} (f : i ⟶ j)
    (hc : c ∈ Icc (σ.obj i).time (σ.obj j).time) :
    IsConstantNear ε c (Icc (σ.obj i).time (σ.obj j).time) (Hom.graph (σ.map f)) ↔
      IsConstantNear ε c (Icc (σ.obj i).time (σ.obj j).time) (stringData σ).2 := by
  have h : ∀ t ∈ Icc (σ.obj i).time (σ.obj j).time, ∀ v b,
      (atTime t v, b) ∈ Hom.graph (σ.map f) ↔ (atTime t v, b) ∈ (stringData σ).2 :=
    fun t ht v b ↦ by
      rw [graph_map_eq_restrict]
      exact and_iff_left ((congrArg (· ∈ Icc _ _) (atTime_zero t v)).mpr ht)
  exact forall₂_congr fun t ht ↦ forall_congr' fun _ ↦ forall₂_congr fun v b ↦
    iff_congr (h t ht v b) (h c hc v b)

/-- **The morphisms of a string have collared structures** if its graph is a product near the
times. -/
theorem forall_collaredLifts_iff (σ : ComposableArrows (Obj θ) p) :
    (∀ ⦃i j⦄ (f : i ⟶ j), collaredLifts θ (σ.map f)) ↔
      ∃ ε > 0, IsProductNear ε (stringData σ) := by
  have hm : Monotone (stringData σ).1 := fun i j h ↦ Hom.time_le (σ.map (homOfLE h))
  have hG : ∀ z ∈ (stringData σ).2,
      z.1 0 ∈ Icc ((stringData σ).1 0) ((stringData σ).1 (Fin.last p)) := fun z ↦ Hom.time_mem _
  constructor
  · intro h
    have h' : ∀ i, ∃ ε > 0, IsConstantNear ε ((stringData σ).1 i)
        (Icc ((stringData σ).1 0) ((stringData σ).1 (Fin.last p))) (stringData σ).2 := fun i ↦ by
      obtain ⟨ε, hε, -, h₁⟩ := (collaredLifts_iff _).1 (h (homOfLE (Fin.zero_le i)))
      obtain ⟨ε', hε', h₂, -⟩ := (collaredLifts_iff _).1 (h (homOfLE (Fin.le_last i)))
      replace h₁ := (isConstantNear_map_iff _ _ ⟨hm (Fin.zero_le i), le_rfl⟩).1 h₁
      replace h₂ := (isConstantNear_map_iff _ _ ⟨le_rfl, hm (Fin.le_last i)⟩).1 h₂
      refine ⟨min ε ε', lt_min hε hε', fun t ht hti ↦ ?_⟩
      rcases le_total t (σ.obj i).time with hi | hi
      · exact h₁ t ⟨ht.1, hi⟩ (hti.trans_le (min_le_left _ _))
      · exact h₂ t ⟨hi, ht.2⟩ (hti.trans_le (min_le_right _ _))
    choose ε hε h' using h'
    obtain ⟨k, hk⟩ := Finite.exists_min ε
    exact ⟨ε k, hε k, (isProductNear_iff hm (hε k) hG).2 fun i t ht hti ↦
      h' i t ht (hti.trans_le (hk i))⟩
  · rintro ⟨ε, hε, h⟩ i j f
    rw [isProductNear_iff hm hε hG] at h
    have hij := hm (leOfHom f)
    have hIcc : Icc (σ.obj i).time (σ.obj j).time ⊆ Icc ((stringData σ).1 0)
      ((stringData σ).1 (Fin.last p)) := Icc_subset_Icc (hm (Fin.zero_le i)) (hm (Fin.le_last j))
    exact (collaredLifts_iff _).2 ⟨ε, hε, (isConstantNear_map_iff σ f ⟨le_rfl, hij⟩).2 fun t ht ↦
      h i t (hIcc ht), (isConstantNear_map_iff σ f ⟨hij, le_rfl⟩).2 fun t ht ↦ h j t (hIcc ht)⟩

/-- **The nerve of the subcategory** of the cobordisms with collared structures, as a subspace of
the nerve of the cobordism category. -/
theorem mem_range_forgetWide_collaredLifts {n : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows (Obj θ) n.unop.len) :
    (show (nerve (arrowTopology θ)).obj n from σ) ∈ range ((forgetWide _ (collaredLifts θ)).app n) ↔
      ∃ ε > 0, IsProductNear ε (stringData σ) :=
  (mem_range_forgetWide _ _ _).trans (forall_collaredLifts_iff σ)

/-- **The nerve of the cobordisms with collared structures** is weakly equivalent to that of all
cobordisms. -/
theorem areWeaklyEquivalent_collaredNerve (θ : C(B, TopCat.infiniteGrassmannian d)) :
    AreWeaklyEquivalent (nerve ((arrowTopology θ).induced
      (wideSubcategoryInclusion (collaredLifts θ)).mapArrow.obj) ⋙ TopCat.toSSet)
      (nerve (arrowTopology θ) ⋙ TopCat.toSSet) :=
  .rel _ _ ⟨Functor.whiskerRight (forgetWide _ _) _, (stringModel θ).isWeakEquivalence_sub
    (Q := fun _ x ↦ ∃ ε > 0, IsProductNear ε x) _ (fun _ ↦ Strings.isEmbedding_forget _ _ _)
      (fun _ σ ↦ mem_range_forgetWide_collaredLifts σ) (isWeakEquivalence_collared θ)⟩

end ComparisonTheorems.CobordismCategory
