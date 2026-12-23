/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Chains
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorBranches

/-!
# Chains of rows upside down

A chain of rows of a levelled picture gives, read backwards, a chain of the picture upside down
with the reflected windows and levels.  In the drawing of a mirror image the slab of a coupon has
the coupon of the mirrored cell between the rows of the original in the opposite order, so every
slab of a chain is read off the original.

## Main definitions

* `DefectTQFT.MoveBall.mirrorWindows`: the windows upside down.

## Main results

* `RibbonGraphB.Diagram.IsUpsideDown.isLevelled`: the windows and levels upside down.
* `RibbonGraphB.Diagram.IsUpsideDown.isRowChain`: a chain read backwards.
* `DefectTQFT.MoveBall.FiveCells.hasSlabValue_coupon_mirror`: the slab of a coupon.
-/

open Set Function CategoryTheory MonoidalCategory Autonomous RibbonGraphB
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

/-- The windows upside down. -/
def mirrorWindows (W : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  W.image fun w => (1 - w.2, 1 - w.1)

/-- A slab clear of the windows is clear of them upside down. -/
theorem mirrorWindows_clear {W : Finset (ℝ × ℝ)} {z z' : ℝ}
    (hW : ∀ w ∈ W, w.2 < z ∨ z' < w.1) :
    ∀ w ∈ mirrorWindows W, w.2 < 1 - z' ∨ 1 - z < w.1 := fun w hw => by
  obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hw
  rcases hW w hw' with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

end DefectTQFT.MoveBall

open DefectTQFT.MoveBall (upsideDown mirrorWindows)

namespace RibbonGraphB.Diagram.IsUpsideDown

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {D' : Diagram A' B'} {D : Diagram A B}
  {ρ : Fin D'.graph.ribbons ≃ Fin D.graph.ribbons} (hU : D'.IsUpsideDown D ρ)
include hU

/-- **Windows and levels upside down.** -/
theorem isLevelled {W : Finset (ℝ × ℝ)} {L : Set ℝ} (h : D.IsLevelled W L)
    (hfront : D'.IsFrontPicture) (hframe : D'.IsFramedToViewer) :
    D'.IsLevelled (mirrorWindows W) ((fun z => 1 - z) '' L) := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨hfront, hframe, fun r r' s hs s' hs' e hne => ?_, h.finite.image _, ?_, ?_, ?_, ?_⟩
  · rw [hU.strand r s hs, hU.strand r' s' hs'] at e
    obtain ⟨w, hw, h₁⟩ := h.double (ρ r) (ρ r') _ (hI s hs) _ (hI s' hs')
      (Prod.ext (congrArg Prod.fst e :) (sub_right_injective (congrArg Prod.snd e :))) fun e' =>
      hne (Prod.ext (ρ.injective (congrArg Prod.fst e' :))
        (sub_right_injective (congrArg Prod.snd e' :)))
    refine ⟨_, Finset.mem_image_of_mem _ hw, ?_⟩
    rw [hU.strand r s hs]
    exact ⟨sub_lt_sub_left h₁.2 1, sub_lt_sub_left h₁.1 1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨sub_pos.2 (h.subset hz).2, by linarith [(h.subset hz).1]⟩
  · rintro _ ⟨z, hz, rfl⟩ w hw hmem
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hw
    exact h.off_window z hz w hw' ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · rintro r s hs ⟨z, hz, e⟩
    rw [hU.deriv_height r hs]
    refine h.regular (ρ r) _ (hI s hs) ?_
    rw [hU.strand r s hs] at e
    exact sub_right_injective e ▸ hz
  · rintro c q hq ⟨z, hz, e⟩
    obtain ⟨c₀, q₀, hq₀, e'⟩ := hU.plaque c q hq
    exact h.off_coupon c₀ q₀ hq₀ (sub_right_injective (e.trans e') ▸ hz)

omit hU in
/-- **A chain read backwards** at the opposite heights. -/
theorem isRowChain {n : ℕ} {L : Set ℝ} {R : Fin (n + 1) → D.Row}
    {R' : Fin (n + 1) → D'.Row} (h : D.IsRowChain L R)
    (e : ∀ j, (R' j).height = 1 - (R j.rev).height) :
    D'.IsRowChain ((fun z => 1 - z) '' L) R' where
  bottom := by rw [e, Fin.rev_zero, h.top, sub_self]
  top := by rw [e, Fin.rev_last, h.bottom, sub_zero]
  levels j h₀ h₁ := ⟨_, h.levels j.rev (by simpa [Fin.rev_eq_iff] using h₁)
    (by simpa [Fin.rev_eq_iff] using h₀), (e j).symm⟩
  strictMono a b hab := by
    show (R' a).height < (R' b).height
    rw [e, e]
    exact sub_lt_sub_left (h.strictMono (Fin.rev_lt_rev.2 hab)) 1
  subset := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨sub_pos.2 (h.subset hz).2, by linarith [(h.subset hz).1]⟩

end RibbonGraphB.Diagram.IsUpsideDown

namespace DefectTQFT.MoveBall.FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ i : Bool)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {cut : Fin (F.system σ i).card × Fin 4 → ℝ}
  {d : (F.system σ i).DualData C} {A B : Boundary C}
  (h : (F.system σ i).IsDrawnBy f cut d A B) (hreg : (F.mirror.system (!σ) i).IsInnerRegular)
  (d' : (F.mirror.system (!σ) i).DualData C) (hobj : ∀ a, d'.obj a = d.obj a)
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The slab of a coupon of the mirror image**: between the rows of the original in the opposite
order, with the coupon of the mirrored cell, when the two outer branches above the coupon start
at it. -/
theorem hasSlabValue_coupon_mirror {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
    {z z' : ℝ} {n m : ℕ} {γ : Fin n → h.drawing.Branch} {γ' : Fin m → h.drawing.Branch}
    (hP : h.drawing.IsRowOf z γ) (hQ : h.drawing.IsRowOf z' γ') (hlt : z < z')
    (hW : ∀ x ∈ Icc (1 - z') (1 - z), ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (h.drawing.strand r s).2.2 ∈ Icc z z' →
      (deriv (h.drawing.strand r) s).2.2 ≠ 0)
    (t : Fin (F.system σ i).card) (hlow : z < ((F.system σ i).readSquare f t (0, 0)).2.2)
    (hhigh : ((F.system σ i).readSquare f t (1, 1)).2.2 < z')
    (honly : ∀ t', t' ≠ t → ((F.system σ i).readSquare f t' (1, 1)).2.2 < z ∨
      z' < ((F.system σ i).readSquare f t' (0, 0)).2.2)
    {Lc Rc : List (C × Bool)} {a₀ a₁ b₀ b₁ : C} (g : b₀ ⊗ b₁ ⟶ a₀ ⊗ a₁)
    (hg : Arrow.mk g = Arrow.mk (d'.coupon t))
    (ha₀ : d.obj (t, (F.system σ i).port t false 0) = a₀)
    (ha₁ : d.obj (t, (F.system σ i).port t false 1) = a₁)
    (hb₀ : d.obj (t, (F.system σ i).port t true 0) = b₀)
    (hb₁ : d.obj (t, (F.system σ i).port t true 1) = b₁)
    (hp : hP.row.word = Lc ++ ([(a₀, true), (a₁, true)] ++ Rc))
    (hq : hQ.row.word = Lc ++ ([(b₀, true), (b₁, true)] ++ Rc))
    (hend : ∀ j : Fin m, j.1 = Lc.length ∨ j.1 = Lc.length + 1 →
      (∃ k, (γ' j).ribbon = (F.system σ i).arcEquiv
        ((F.system σ i).arcOf (t, (F.system σ i).port t true k))) ∧ ((γ' j).start = 0 ∨
        ∃ β : h.drawing.Branch, β.ribbon = (γ' j).ribbon ∧ β.start = 0 ∧
          ∃ c ∈ Icc (γ' j).start (γ' j).stop,
            c ∈ Icc β.start β.stop ∧ (γ' j).height c ∈ Icc z z')) :
    Diagram.HasSlabValue hθ (F.isDrawnBy_mirror σ i h hreg d' hobj).drawing W L
      ((F.isUpsideDown_mirror σ i h hreg d' hobj).isRowOf hQ).row
      ((F.isUpsideDown_mirror σ i h hreg d' hobj).isRowOf hP).row
      ((castIso signedObj
          (((F.isUpsideDown_mirror σ i h hreg d' hobj).row_word hQ).trans hq)).hom ≫
        listWhiskerLeft signedObj Lc ((appIso signedObj [(b₀, true), (b₁, true)] Rc).hom ≫
          ((tensorListIso signedObj [(b₀, true), (b₁, true)]).inv ≫ g ≫
            (tensorListIso signedObj [(a₀, true), (a₁, true)]).hom) ▷ listObj signedObj Rc ≫
          (appIso signedObj [(a₀, true), (a₁, true)] Rc).inv) ≫
        (castIso signedObj
          (((F.isUpsideDown_mirror σ i h hreg d' hobj).row_word hP).trans hp)).inv) := by
  have hU := F.isUpsideDown_mirror σ i h hreg d' hobj
  refine (F.isDrawnBy_mirror σ i h hreg d' hobj).hasSlabValue_coupon_drawing (hU.isRowOf hQ)
    (hU.isRowOf hP) (sub_lt_sub_left hlt 1) hW (hU.deriv_height_ne_zero hmono) t ?_ ?_
    (fun t' ht' => ?_) g hg ?_ ?_ ?_ ?_ _ _ fun j hj => ?_
  · rw [F.readSquare_low_mirror σ i h t]
    linarith
  · rw [F.readSquare_high_mirror σ i h t]
    linarith
  · rw [F.readSquare_low_mirror σ i h t', F.readSquare_high_mirror σ i h t']
    exact (honly t' ht').symm.imp (fun e => by linarith) fun e => by linarith
  · rw [hobj, F.port_mirror σ i t false 0]; exact hb₀
  · rw [hobj, F.port_mirror σ i t false 1]; exact hb₁
  · rw [hobj, F.port_mirror σ i t true 0]; exact ha₀
  · rw [hobj, F.port_mirror σ i t true 1]; exact ha₁
  · obtain ⟨⟨k, hk⟩, hs⟩ := hend j hj
    refine ⟨⟨k, (congrArg (F.ribbonEquivMirror σ i).symm hk).trans ((Equiv.symm_apply_eq _).2 ?_)⟩,
      hs.imp (fun e => show 1 - (γ' j).start = 1 by rw [e, sub_zero]) fun ⟨β, hr, h₀, c, hc, hc',
        hh⟩ => ⟨hU.branch β, congrArg (F.ribbonEquivMirror σ i).symm hr,
          show 1 - β.start = 1 by rw [h₀, sub_zero], ?_⟩⟩
    · rw [F.port_mirror σ i t false k]
      exact (F.ribbonEquivMirror_arcOf σ i _).symm
    · obtain ⟨-, c', h₁, h₂, h₃⟩ := hU.join (z := z) (z' := z') ⟨hr.symm, c, hc, hc', hh⟩
      exact ⟨c', h₁, h₂, h₃⟩

end DefectTQFT.MoveBall.FiveCells

end
