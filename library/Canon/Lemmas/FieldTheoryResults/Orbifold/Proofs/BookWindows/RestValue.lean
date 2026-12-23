/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Rest
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RestStretch

/-!
# The part at rest of a drawing of one colour

On the screen of an open book whose faces all have one object, the part of the diagram above the
letters has the operator of the windows at rest on the coupons of their flips.

## Main definitions

* `FieldTheoryResults.Orbifold.restCoupons`: the coupons by their numbers among the flips at rest.

## Main results

* `FieldTheoryResults.Orbifold.exists_pos_restPart`: the value.
-/

open Set CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (RestKind restFlip BookShears BookChoices BookScene
  IsWindowCut)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord staticFlips)
open TangleB.RibbonCat (signedObj)
open FieldTheoryResults.SurgeryHQFT (BookDrawing restIndex levels_eq plan_eq_rest exists_restRows
  hasBraidValue_restBottom)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- **The coupons of the flips at rest** by their numbers. -/
def restCoupons {w : List (Fin (n - 1) × Bool)}
    (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)) (m : ℕ) : X ⊗ X ⟶ X ⊗ X :=
  if h : m < (bookFlips w).length then f ⟨m, h⟩ else 𝟙 _

omit [Category.{v} C] [MonoidalCategory C] in
/-- The labels of a stage at rest are the letters of its preparation. -/
theorem stageLabel_rest {w : List (Fin (n - 1) × Bool)} (slotCol : Fin n → C) {m : ℕ}
    {s : RestKind n} {back : Bool} (hm : (staticFlips n)[m]? = some (restFlip s back)) :
    Cell.stageLabel w (fun _ _ => X) slotCol (fun _ => false) (m + back.toNat) =
      prepFactor X slotCol s.prep := by
  have hle : m + back.toNat ≤ (staticFlips n).length := by
    have := (List.getElem?_eq_some_iff.1 hm).1
    have := back.toNat_le
    omega
  funext y
  rcases y with i | i
  · exact Prod.ext rfl (by
      simp [prepFactor, Cell.stageLabel, Presentation.after_take_static hle,
        (Cell.after_take_restFlip hm).1])
  · rfl

variable [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (X)

/-- **The value of the part of a drawing above its letters**, for one bound on the slack: between
the highest level of the first letter, or the bottom of the cube if there is none, and the top it
is the operator of the windows at rest. -/
theorem exists_pos_restPart (hθ : TensorCat.IsRibbon θ) (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ {sh : BookShears w} {slack : ℝ} {M : BookChoices sh slack}, slack ≤ δ →
      ∀ {E : BookScene M} {f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)} {slotCol : Fin n → C}
        {A : Boundary C}
        (B : BookDrawing E (fun _ _ => X) (fun m => Arrow.mk (f m)) slotCol A)
        {W : Finset (ℝ × ℝ)},
      (∀ k, IsWindowCut (B.germ k) (B.plan k) W B.levels.levels) →
      (∀ k i, ∃ R : B.diagram.Row, R.height = B.levels.level k i) →
      ∀ {P₀ T : B.diagram.Row}, (bookWord w = [] → P₀.height = 0) →
      (∀ h : (staticFlips n).length < (bookFlips w).length,
        P₀.height = B.levels.level ⟨(staticFlips n).length, h⟩ 11) →
      T.height = 1 →
      HasSignedValue hθ B.diagram W B.levels.levels signedObj P₀ T
        (restOp X θ slotCol (restCoupons f)) := by
  obtain ⟨δ, hδ, hrows⟩ := exists_restRows (C := C) hθ w
  refine ⟨δ, hδ, fun {sh slack M} hslack {E f slotCol A} B {W} hcut hall {P₀ T} hbot hfirst hT => ?_⟩
  set N := (staticFlips n).length with hN
  obtain ⟨Pr, R, htop, hlev, hband, hgap, hgaplt, hwords⟩ :=
    hrows hslack B (fun _ _ => X) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  have hpos : 0 < N := by
    rcases n with _ | _ | n <;> simp [N, staticFlips, Stages.staticWalks]
  have hlast : N - 1 < N := by omega
  let germ : ℕ → B.diagram.StagedGerm := fun m =>
    if hm : m < N then B.germ (restIndex w m hm) else B.germ (restIndex w _ hlast)
  have hgerm : ∀ m (hm : m < N), germ m = B.germ (restIndex w m hm) := fun m hm => dif_pos hm
  let L := B.levels.levels
  have hmem : ∀ m (hm : m < N) (i : Fin 12), B.levels.level (restIndex w m hm) i ∈ L :=
    fun m hm i => B.levels.level_mem_levels _ i
  have hC : IsRestColumn hθ W L n germ Pr R :=
    { subset := B.levels.levels_subset
      germ_bottom := fun m hm => by
        rw [(hlev m hm).2.1, hgerm m hm, (levels_eq B _).2.1]
      germ_top := fun m hm => by
        rw [(hlev m hm).2.2.1, hgerm m hm, (levels_eq B _).2.2.1]
      lower := fun m s back hm => (hband m s back hm W L).1
      upper := fun m s back hm => (hband m s back hm W L).2
      gap := fun m hm => hgap m hm W L
      mem := fun m hm i => by
        fin_cases i
        · exact (hlev m hm).2.1 ▸ hmem m hm 1
        · exact (hlev m hm).2.2.1 ▸ hmem m hm 10
        · exact (hlev m hm).2.2.2 ▸ hmem m hm 11
      mem_between := fun m h₀ hm => by
        obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        exact (hlev m (by omega)).1 ▸ hmem m (by omega) 0
      top_mem := Or.inl htop
      bottom_mem := Or.inr (by
        rw [show (staticFlips n).length = N - 1 + 1 by omega]
        exact (hlev _ hlast).1 ▸ hmem _ hlast 0)
      lt_lower := fun m hm => by
        rw [(hlev m hm).1, (hlev m hm).2.1]
        exact B.levels.level_strictMono _ (show (0 : Fin 12) < 1 by decide)
      lt_upper := fun m hm => by
        rw [(hlev m hm).2.2.1, (hlev m hm).2.2.2]
        exact B.levels.level_strictMono _ (show (10 : Fin 12) < 11 by decide)
      lt_gap := hgaplt }
  have hG : IsRestShown X slotCol (restCoupons f) W L germ :=
    { cut := fun m s back hm => by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
        rw [hgerm m hlt, ← plan_eq_rest B hm hlt]
        exact hcut _
      coupon := fun m s back hm => by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
        refine ⟨B.couponEquiv (restIndex w m hlt), ?_, ?_⟩
        · have e : (bookFlips w)[(restIndex w m hlt).1] = restFlip s back :=
            Presentation.getElem_staticFlip hm
          rw [hgerm m hlt, ← e]
          split_ifs with hp <;>
            exact B.isCouponOf _ (by simp [Cell.facePorts, hp]) (by simp [Cell.facePorts, hp])
        · rw [B.coupon_eq]
          exact congrArg Arrow.mk (dif_pos (hlt.trans_le Presentation.length_staticFlips_le))
      left := fun m s back hm => by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
        rw [hgerm m hlt, ← stageLabel_rest (X := X) slotCol hm (w := w), List.map_map]
        exact (hwords m s back hm hlt).1
      right := fun m s back hm => by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
        rw [hgerm m hlt, ← stageLabel_rest (X := X) slotCol hm (w := w), List.map_map]
        exact (hwords m s back hm hlt).2 }
  have hRN : (R N).height = B.levels.level (restIndex w _ hlast) 0 := by
    have h := (hlev _ hlast).1
    rwa [show N - 1 + 1 = N by omega] at h
  obtain ⟨hlt, hbraid⟩ := hasBraidValue_restBottom (hθ := hθ) B (fun _ _ => X)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) hlast (by omega) hRN hbot hfirst
  rw [Row.eq_of_height (hT.trans htop.symm)]
  refine (hbraid W L).nil_trans (hC.hasSignedValue_restOp hG) (hRN ▸ hmem _ hlast 0) ?_
    hC.top_mem B.levels.levels_subset hlt (hC.lt_between hpos le_rfl)
  by_cases h : N < (bookFlips w).length
  · exact Or.inr (hfirst h ▸ B.levels.level_mem_levels _ _)
  · refine Or.inl (hbot ?_)
    simp only [N, bookFlips, List.length_append, Stages.length_wordFlips] at h
    exact List.eq_nil_of_length_eq_zero (by omega)

end FieldTheoryResults.Orbifold

end
