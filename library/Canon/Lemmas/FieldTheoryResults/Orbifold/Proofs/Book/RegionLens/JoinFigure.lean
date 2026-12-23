/-
The figure of a system with bands attached.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.InnerFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.DGGPR.Proofs.Local.ImageFamily

/-!
# The figure of a system with bands attached

Let some tetrahedra of a system be those of systems on cylinders, carried by maps of the
cylinders, every face of which that is glued there staying glued, and let no face of the others
be free.  Carried along, the dual graph consists of the pieces of the others, the crossings at
their faces and the carried dual graphs of the cylinders.

## Main results

* `FieldTheoryResults.Orbifold.innerFigure_map_split`: the figure.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB DGGPR DGGPR.Spanning DefectTQFT DefectTQFT.TetraSystem

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C]

/-- The image of a union of figures is the union of the images. -/
theorem bordismFigure_map_iSup {κ : Sort*} {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y) (F : κ → BordismFigure C X) :
    (⨆ k, F k).map j = ⨆ k, (F k).map j := by
  refine Prod.ext ?_ ?_
  · simp only [BordismFigure.map, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [BordismFigure.map, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

variable [MonoidalCategory C] {A₀ A₁ B₀ B₁ : ClosedOrientedManifold 2}
  {W : BordismB A₀ A₁} {V : BordismB B₀ B₁}

/-- The carried figure of a system: the carried pieces and crossings. -/
theorem innerFigure_map_dualData {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    (hT : T.IsRegular) {j : W.carrier → V.carrier}
    (hj : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    (d : T.DualData C) :
    d.innerFigure.map j =
      (⨆ t, Figure.image (𝓡∂ (2 + 1)) (j ∘ T.chart t) (DualModel.pieceFigure (T.positive t)
        (fun l => d.obj (t, l)) (Arrow.mk (d.coupon t)))) ⊔
      ⨆ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
        Figure.image (𝓡∂ (2 + 1)) (j ∘ T.sew a b) (DualModel.crossFigure (d.obj a)) := by
  simp only [DualData.innerFigure, BordismFigure.map_sup, bordismFigure_map_iSup]
  refine congrArg₂ (· ⊔ ·) (iSup_congr fun t => map_figureImage _ _ _ ?_ ?_)
    (iSup_congr fun a => iSup_congr fun b => iSup_congr fun h => map_figureImage _ _ _ ?_ ?_)
  · rintro z ⟨l, s, hs, _, _, _, _, _, rfl⟩
    exact (hT.chart_regular t _ (leg_mem_regularSet l hs)).1.mdifferentiableAt (by simp)
  · rintro z ⟨l, s, hs, _, _, _, _, _, rfl⟩
    exact hj _ (chart_notMem_boundary T t (leg_mem_regularSet l hs))
  · rintro z ⟨_, _, _, _, _, rfl⟩
    exact (hT.sew_regular a b h.1).mdifferentiableAt (by simp)
  · rintro z ⟨_, _, _, _, _, rfl⟩
    exact hj _ (T.sew_zero_notMem h.1)

variable {ι α : Type} {S : ι → ClosedOrientedManifold 2}
  {Cs : ∀ i, TetraSystem (BordismB.cylinder (S i)).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier)}

/-- **The figure of a system with bands attached**, carried by a map: the carried pieces of the
other tetrahedra, the crossings at their faces and the carried figures of the bands. -/
theorem innerFigure_map_split {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    (hT : T.IsRegular) (hCs : ∀ i, (Cs i).IsRegular) {j : W.carrier → V.carrier}
    (hj : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    {β : ∀ i, (BordismB.cylinder (S i)).carrier → W.carrier}
    (hβ : ∀ i, ∀ x ∉ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j ∘ β i) x)
    (idx : α ⊕ (Σ i, Fin (Cs i).card) ≃ Fin T.card)
    (hcell : ∀ i t y, T.cell (idx (.inr ⟨i, t⟩)) y = β i ((Cs i).cell t y))
    (hpos : ∀ i t, T.positive (idx (.inr ⟨i, t⟩)) = (Cs i).positive t)
    (hband : ∀ i a b, (Cs i).mate a = some b →
      T.mate (idx (.inr ⟨i, a.1⟩), a.2) = some (idx (.inr ⟨i, b.1⟩), b.2))
    (hfree : ∀ i a, (Cs i).mate a = none → ∀ b, T.mate (idx (.inr ⟨i, a.1⟩), a.2) = some b →
      ∃ t, b.1 = idx (.inl t))
    (hin : ∀ t l, T.mate (idx (.inl t), l) ≠ none)
    {d : T.DualData C} {dC : ∀ i, (Cs i).DualData C}
    (hobj : ∀ i t l, d.obj (idx (.inr ⟨i, t⟩), l) = (dC i).obj (t, l))
    (hcoupon : ∀ i t, Arrow.mk (d.coupon (idx (.inr ⟨i, t⟩))) = Arrow.mk ((dC i).coupon t))
    {sw : α → Fin 4 → ℝ × ℝ × ℝ → V.carrier}
    (hsw : ∀ t l b, T.mate (idx (.inl t), l) = some b → sw t l =
      if T.outgoing (idx (.inl t), l) then j ∘ T.sew (idx (.inl t), l) b
      else j ∘ T.sew b (idx (.inl t), l)) :
    d.innerFigure.map j =
      (⨆ t, Figure.image (𝓡∂ (2 + 1)) (j ∘ T.chart (idx (.inl t)))
          (DualModel.pieceFigure (T.positive (idx (.inl t))) (fun l => d.obj (idx (.inl t), l))
            (Arrow.mk (d.coupon (idx (.inl t)))))) ⊔
        (⨆ (t) (l), Figure.image (𝓡∂ (2 + 1)) (sw t l)
          (DualModel.crossFigure (d.obj (idx (.inl t), l)))) ⊔
        ⨆ i, (dC i).innerFigure.map (j ∘ β i) := by
  have hchart : ∀ i t, j ∘ T.chart (idx (.inr ⟨i, t⟩)) = (j ∘ β i) ∘ (Cs i).chart t :=
    fun i t => funext fun p => by
      simp only [comp_apply, TetraSystem.chart]
      split <;> rw [hcell]
  have hsew : ∀ i a b,
      j ∘ T.sew (idx (.inr ⟨i, a.1⟩), a.2) (idx (.inr ⟨i, b.1⟩), b.2) =
        (j ∘ β i) ∘ (Cs i).sew a b := fun i a b => funext fun w => by
    simp only [comp_apply]
    rcases le_or_gt w.2.2 0 with h | h
    · rw [T.sew_of_le _ _ h, (Cs i).sew_of_le _ _ h]
      exact congrFun (hchart i a.1) _
    · rw [T.sew_of_lt _ _ h, (Cs i).sew_of_lt _ _ h]
      exact congrFun (hchart i b.1) _
  have hout : ∀ i a, T.outgoing (idx (.inr ⟨i, a.1⟩), a.2) = (Cs i).outgoing a := fun i a => by
    simp [TetraSystem.outgoing, hpos]
  rw [innerFigure_map_dualData hT hj d]
  simp only [innerFigure_map_dualData (hCs _) (hβ _)]
  refine le_antisymm (sup_le (iSup_le fun t => ?_) (iSup₂_le fun a b => iSup_le fun h => ?_))
    (sup_le (sup_le (iSup_le fun t => ?_) (iSup₂_le fun t l => ?_))
      (iSup_le fun i => sup_le (iSup_le fun t => ?_) (iSup₂_le fun a b => iSup_le fun h => ?_)))
  · obtain ⟨t | ⟨i, t⟩, rfl⟩ := idx.surjective t
    · exact le_sup_of_le_left (le_sup_of_le_left (le_iSup_of_le t le_rfl))
    · refine le_sup_of_le_right (le_iSup_of_le i (le_sup_of_le_left (le_iSup_of_le t ?_)))
      rw [hchart, hpos, hcoupon, funext (hobj i t)]
  · obtain ⟨s, l⟩ := a
    obtain ⟨t | ⟨i, t⟩, rfl⟩ := idx.surjective s
    · refine le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le t l ?_))
      rw [hsw t l b h.1, if_pos h.2]
    cases hm : (Cs i).mate (t, l) with
    | some c =>
      obtain rfl : (idx (.inr ⟨i, c.1⟩), c.2) = b :=
        Option.some_injective _ ((hband i (t, l) c hm).symm.trans h.1)
      refine le_sup_of_le_right (le_iSup_of_le i (le_sup_of_le_right (le_iSup₂_of_le (t, l) c
        (le_iSup_of_le ⟨hm, (hout i (t, l)).symm.trans h.2⟩ ?_))))
      rw [hsew i (t, l) c, hobj]
    | none =>
      obtain ⟨u, hu⟩ := hfree i (t, l) hm b h.1
      obtain ⟨b₁, b₂⟩ := b
      obtain rfl : b₁ = idx (.inl u) := hu
      have hb := T.mate_symm _ _ h.1
      have ho : T.outgoing (idx (.inl u), b₂) = false := by simpa [h.2] using T.outgoing_mate hb
      refine le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le u b₂ ?_))
      rw [hsw u b₂ _ hb, if_neg (by simp [ho]), d.obj_mate _ _ h.1]
  · exact le_sup_of_le_left (le_iSup_of_le (idx (.inl t)) le_rfl)
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hin t l)
    rw [hsw t l b hb]
    cases ho : T.outgoing (idx (.inl t), l)
    · have hb' : T.outgoing b = true := by
        simpa [ho] using T.outgoing_mate (T.mate_symm _ _ hb)
      refine le_sup_of_le_right (le_iSup₂_of_le b (idx (.inl t), l)
        (le_iSup_of_le ⟨T.mate_symm _ _ hb, hb'⟩ ?_))
      rw [if_neg (by simp), ← d.obj_mate _ _ (T.mate_symm _ _ hb)]
    · exact le_sup_of_le_right (le_iSup₂_of_le _ b (le_iSup_of_le ⟨hb, ho⟩ (by simp)))
  · refine le_sup_of_le_left (le_iSup_of_le (idx (.inr ⟨i, t⟩)) ?_)
    rw [hchart, hpos, hcoupon, funext (hobj i t)]
  · refine le_sup_of_le_right (le_iSup₂_of_le (idx (.inr ⟨i, a.1⟩), a.2)
      (idx (.inr ⟨i, b.1⟩), b.2) (le_iSup_of_le ⟨hband i a b h.1, (hout i a).trans h.2⟩ ?_))
    rw [hsew, hobj]

end FieldTheoryResults.Orbifold

end
