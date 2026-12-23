/-
Gluing the traces of two consecutive pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Piece
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Trace
import Mathlib.Topology.Algebra.Field

/-!
# Gluing consecutive pieces

The colourings of a piece from the bottom are sums over the colourings of the points at a cut of
the products of the numbers of the two parts.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsPiece.card_colourings_glue`: the count.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- The change of heights `t ↦ m * t + c` of the plane. -/
def heightHomeo (m c : ℝ) (hm : m ≠ 0) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (Homeomorph.refl ℝ).prodCongr (affineHomeomorph m c hm)

theorem heightHomeo_apply (m c : ℝ) (hm : m ≠ 0) (p : ℝ × ℝ) :
    heightHomeo m c hm p = (p.1, m * p.2 + c) :=
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y Z : Boundary C} {D : Diagram A B}

/-- The trace of a stretched strip in the coordinates of a larger one. -/
theorem heightHomeo_image_scaleTrace {a b c d : ℝ} (hab : a < b) (hcd : c < d) (S : Set (ℝ × ℝ))
    (hm : (b - a) / (d - c) ≠ 0) :
    heightHomeo ((b - a) / (d - c)) ((a - c) / (d - c)) hm '' (scaleTrace a b '' S) =
      scaleTrace c d '' S := by
  rw [image_image]
  refine image_congr fun p _ => Prod.ext rfl ?_
  have h1 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h2 : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  simp only [heightHomeo_apply, scaleTrace]
  field_simp
  ring

open Classical in
/-- **Gluing two consecutive pieces.** -/
theorem IsPiece.card_colourings_glue {T₀ : Diagram X Y} {T₁ : Diagram Y Z} {T : Diagram X Z}
    {z z' : ℝ} (hz : 0 < z) (hzz : z < z') (h₀ : IsPiece T₀ D 0 z) (h₁ : IsPiece T₁ D z z')
    (h : IsPiece T D 0 z') (s₀ : CouponsSeparated D 0 z) (s₁ : CouponsSeparated D z z')
    (s : CouponsSeparated D 0 z') (g : Fin Z.colWord.length → Bool) :
    Nat.card (colourings (planarTrace T) (edgePoints Z true) g) =
      ∑ m : Fin Y.colWord.length → Bool,
        Nat.card (colourings (planarTrace T₀) (edgePoints Y true) m) *
          Nat.card (colourings (planarTrace T₁) (Sum.elim (edgePoints Y false) (edgePoints Z true))
            (Sum.elim m g)) := by
  have hz' : 0 < z' := hz.trans hzz
  have hm₀ : (z - 0) / (z' - 0) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  have hm₁ : (z' - z) / (z' - 0) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  let φ₀ := heightHomeo ((z - 0) / (z' - 0)) ((0 - 0) / (z' - 0)) hm₀
  let φ₁ := heightHomeo ((z' - z) / (z' - 0)) ((z - 0) / (z' - 0)) hm₁
  let P : Set (ℝ × ℝ) := planarTrace D
  have e₀ : φ₀ '' planarTrace T₀ = scaleTrace 0 z' '' (P ∩ {p | p.2 ∈ Icc 0 z}) := by
    rw [h₀.planarTrace_eq s₀]
    exact heightHomeo_image_scaleTrace hz hz' _ hm₀
  have e₁ : φ₁ '' planarTrace T₁ = scaleTrace 0 z' '' (P ∩ {p | p.2 ∈ Icc z z'}) := by
    rw [h₁.planarTrace_eq s₁]
    exact heightHomeo_image_scaleTrace hzz hz' _ hm₁
  have hT : planarTrace T = φ₀ '' planarTrace T₀ ∪ φ₁ '' planarTrace T₁ := by
    rw [e₀, e₁, ← image_union, ← inter_union_distrib_left, h.planarTrace_eq s]
    refine congrArg (fun S => scaleTrace 0 z' '' (P ∩ S)) (Set.ext fun p => ?_)
    simp only [mem_union, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total p.2 z with h3 | h3
      exacts [Or.inl ⟨h1, h3⟩, Or.inr ⟨h3, h2⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hmid : φ₁ ∘ edgePoints Y false = φ₀ ∘ edgePoints Y true := by
    funext i
    simp only [Function.comp_apply, φ₀, φ₁, heightHomeo_apply, edgePoints, level,
      Bool.false_eq_true, if_false, if_true, mul_zero, zero_add, mul_one, sub_zero, zero_div,
      add_zero]
  have htop : φ₁ ∘ edgePoints Z true = edgePoints Z true := by
    funext i
    simp only [Function.comp_apply, φ₁, heightHomeo_apply, edgePoints, level, if_true, mul_one,
      sub_zero]
    congr 1
    field_simp
    ring
  have hfin₀ : ∀ m, (colourings (φ₀ '' planarTrace T₀) (φ₀ ∘ edgePoints Y true) m).Finite :=
    fun m => by
      have := (finite_colourings_planarTrace T₀ (edgePoints Y true) m).to_subtype
      refine finite_colourings (ι := Fin T₀.graph.ribbons ⊕ Fin T₀.graph.coupons)
        (Sum.elim (fun r => φ₀ '' ((fun s => (T₀.strand r s).2) '' Icc 0 1))
          fun c => φ₀ '' ((fun q => (T₀.plaque c q).2) '' unitSquare)) ?_ ?_ _ m
      · rintro (r | c)
        · exact (isPreconnected_Icc.image _
            (T₀.strand_contDiff r).continuous.snd.continuousOn).image _ φ₀.continuous.continuousOn
        · exact ((isPreconnected_Icc.prod isPreconnected_Icc).image _
            (T₀.plaque_contDiff c).continuous.snd.continuousOn).image _ φ₀.continuous.continuousOn
      · rw [planarTrace, image_union, image_iUnion, image_iUnion, iUnion_sumElim]
  have hfin₁ : ∀ m, (colourings (φ₁ '' planarTrace T₁)
      (Sum.elim (φ₀ ∘ edgePoints Y true) (edgePoints Z true)) (Sum.elim m g)).Finite := fun m => by
    refine finite_colourings (ι := Fin T₁.graph.ribbons ⊕ Fin T₁.graph.coupons)
      (Sum.elim (fun r => φ₁ '' ((fun s => (T₁.strand r s).2) '' Icc 0 1))
        fun c => φ₁ '' ((fun q => (T₁.plaque c q).2) '' unitSquare)) ?_ ?_ _ _
    · rintro (r | c)
      · exact (isPreconnected_Icc.image _
          (T₁.strand_contDiff r).continuous.snd.continuousOn).image _ φ₁.continuous.continuousOn
      · exact ((isPreconnected_Icc.prod isPreconnected_Icc).image _
          (T₁.plaque_contDiff c).continuous.snd.continuousOn).image _ φ₁.continuous.continuousOn
    · rw [planarTrace, image_union, image_iUnion, image_iUnion, iUnion_sumElim]
  rw [hT, card_colourings_union ((isCompact_planarTrace T₀).image φ₀.continuous).isClosed
    ((isCompact_planarTrace T₁).image φ₁.continuous).isClosed (m := φ₀ ∘ edgePoints Y true)
    (fun i => mem_image_of_mem φ₀ (edgePoints_mem_planarTrace T₀ true i))
    (fun i => congrFun hmid i ▸ mem_image_of_mem φ₁ (edgePoints_mem_planarTrace T₁ false i)) ?_
    (fun i => congrFun htop i ▸ mem_image_of_mem φ₁ (edgePoints_mem_planarTrace T₁ true i)) g
    hfin₀ hfin₁]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [card_colourings_image, ← card_colourings_image φ₁ (planarTrace T₁), Sum.comp_elim, hmid,
      htop]
  · rw [e₀, e₁, ← image_inter (scaleTrace_injective hz')]
    rintro _ ⟨p, ⟨⟨hp, hp0⟩, -, hp1⟩, rfl⟩
    have hlev : p.2 = z := le_antisymm hp0.2 hp1.1
    have hp₀ : scaleTrace 0 z p ∈ planarTrace T₀ ∩ {q | q.2 = level true} := by
      refine ⟨(h₀.planarTrace_eq s₀).symm ▸ mem_image_of_mem _ ⟨hp, hp0⟩, ?_⟩
      simp [scaleTrace, hlev, level, hz.ne']
    rw [planarTrace_inter_edge] at hp₀
    obtain ⟨i, hi⟩ := hp₀
    refine ⟨i, (congrArg φ₀ hi).trans (Prod.ext rfl ?_)⟩
    have := hz.ne'
    simp only [φ₀, heightHomeo_apply, scaleTrace]
    field_simp
    ring_nf

end DefectTQFT.FrobeniusNetwork

end
