import Canon.Lemmas.DefectTQFT.VectorTheory.TubeValue
import Canon.Lemmas.RibbonDiagram.ClosureFigure

/-!
# The values of cups and caps

The two ends of an arc have one label.

## Main results

* `RibbonDiagramB.VectorSpaces.drawnValue_cup`, `RibbonDiagramB.VectorSpaces.drawnValue_cap`.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe u

noncomputable section

namespace RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k]

theorem value_arc {N : DefectTQFT.Network k (ℝ × ℝ × ℝ)} (hN : N.coupons = ∅)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ) {n : ℕ}
    (hp : N.points = (γ '' Icc 0 1) ×ˢ ({n} : Set ℕ)) (i j : Fin n)
    {P : (ℝ × ℝ × ℝ → ℕ) → Prop} (hP : ∀ c, P c ↔ c (γ 0) = i ∧ c (γ 1) = j) :
    N.value P = if i = j then 1 else 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hp' : N.points = ⋃ _ : Unit, (γ '' Icc 0 1) ×ˢ ({n} : Set ℕ) := by rw [hp, iUnion_const]
  have hb := DefectTQFT.bijOn_labels_iUnion (ι := Unit) (A := fun _ => γ '' Icc 0 1)
    (V := fun _ => n) (x := fun _ => γ 0) (fun _ => (isCompact_Icc.image hγ).isClosed)
    (fun _ => isPreconnected_Icc.image _ hγ.continuousOn)
    (fun i j h => (h (Subsingleton.elim i j)).elim) fun _ => mem_image_of_mem γ h0
  rw [← hp'] at hb
  refine DefectTQFT.Network.value_of_existsUnique hN (R := fun c => c (γ 0) = i) ?_ fun c hc => ?_
  · obtain ⟨c, hc, e⟩ := hb.surjOn
      (show (fun _ : Unit => (i : ℕ)) ∈ {l : Unit → ℕ | ∀ u, l u < n} from fun _ => i.2)
    exact ⟨c, ⟨hc, congrFun e ()⟩, fun c' hc' => hb.injOn hc'.1 hc
      ((funext fun _ => hc'.2).trans e.symm)⟩
  · have h : c (γ 1) = c (γ 0) := by
      refine (isPreconnected_Icc.image γ hγ.continuousOn).constant (hc.1.mono ?_)
        (mem_image_of_mem γ (by simp)) (mem_image_of_mem γ h0)
      rw [hp, fst_image_prod _ (singleton_nonempty n)]
    rw [hP, h]
    exact and_congr_right fun h => h ▸ Fin.ext_iff.symm

theorem arc_zero_centre (top : Bool) :
    arc top 0 (1 / 2, 1 / 2) 0 = side false (1 / 2, 1 / 2, level top) := by
  rw [side_apply, arc, arcHeight_of_le (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
  simp [level]

theorem arc_one_centre (top : Bool) :
    arc top 0 (1 / 2, 1 / 2) 1 = side true (1 / 2, 1 / 2, level top) := by
  rw [side_apply, arc, arcHeight_of_ge (by norm_num), smoothStep_of_ge (by norm_num) (by norm_num)]
  simp [level]
  norm_num

theorem rowPoints_of (x : FGModuleCat.{u} k × Bool) (t : ℝ) :
    rowPoints (.of x : Row k) t = [(1 / 2, 1 / 2, t)] := by
  simp [rowPoints, places]

theorem points_arcsFigure (top : Bool) (x : FGModuleCat.{u} k × Bool) :
    (fun z => (z.1, Module.finrank k z.2.2.2)) '' ((point x).arcsFigure top 0).1 =
      (arc top 0 (1 / 2, 1 / 2) '' Icc 0 1) ×ˢ ({dim x} : Set ℕ) := by
  rw [arcsFigure_point]
  ext y
  constructor
  · rintro ⟨_, ⟨s, hs, a, -, b, -, e, rfl⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨⟨s, hs, h₁⟩, h₂⟩
    exact ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, Prod.ext h₁ h₂.symm⟩

/-- The values of a cup. -/
theorem drawnValue_cup (V : FGModuleCat.{u} k)
    {D : Diagram (boundary (.unit : Row k)) (boundary (.tensor (.of (V, true)) (.of (V, false))))}
    (hD : D.figure = (RibbonDiagramB.cup V : RibbonDiagramB (FGModuleCat.{u} k) _ _).figure)
    (a : Index (.unit : Row k)) (i j : Fin (Module.finrank k V)) :
    drawnValue (Y := .tensor (.of (V, true)) (.of (V, false))) D a (i, j) =
      if i = j then 1 else 0 := by
  have hpts : D.network.points = (arc true 0 (1 / 2, 1 / 2) '' Icc 0 1) ×ˢ
      ({Module.finrank k V} : Set ℕ) := by
    refine .trans ?_ (points_arcsFigure true (V, true))
    rw [Diagram.network, hD]
    rfl
  refine value_arc (coupons_network_eq_empty ?_) (contDiff_arc _ _ _).continuous hpts i j
    fun c => ?_
  · rw [hD]
    exact eq_empty_of_forall_notMem fun w hw => (arrows_figure (.cup V)).le ⟨w, hw, rfl⟩
  · rw [arc_zero_centre, arc_one_centre, rowPoints_tensor, rowPoints_of, rowPoints_of]
    simp [rowPoints, places, flat, level]

/-- The values of a cap. -/
theorem drawnValue_cap (V : FGModuleCat.{u} k)
    {D : Diagram (boundary (.tensor (.of (V, false)) (.of (V, true)))) (boundary (.unit : Row k))}
    (hD : D.figure = (RibbonDiagramB.cap V : RibbonDiagramB (FGModuleCat.{u} k) _ _).figure)
    (i j : Fin (Module.finrank k V)) (b : Index (.unit : Row k)) :
    drawnValue (X := .tensor (.of (V, false)) (.of (V, true))) D (i, j) b =
      if i = j then 1 else 0 := by
  have hpts : D.network.points = (arc false 0 (1 / 2, 1 / 2) '' Icc 0 1) ×ˢ
      ({Module.finrank k V} : Set ℕ) := by
    refine .trans ?_ (points_arcsFigure false (V, true))
    rw [Diagram.network, hD]
    rfl
  refine value_arc (coupons_network_eq_empty ?_) (contDiff_arc _ _ _).continuous hpts i j
    fun c => ?_
  · rw [hD]
    exact eq_empty_of_forall_notMem fun w hw => (arrows_figure (.cap V)).le ⟨w, hw, rfl⟩
  · rw [arc_zero_centre, arc_one_centre, rowPoints_tensor, rowPoints_of, rowPoints_of]
    simp [rowPoints, places, flat, level]

end RibbonDiagramB.VectorSpaces

end
