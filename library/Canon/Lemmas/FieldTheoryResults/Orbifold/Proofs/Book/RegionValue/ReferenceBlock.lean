/-
The diagram of a leaf at its reference region in the fan coordinate.
-/
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RegionBlock

/-!
# A leaf at its reference in the fan coordinate

The reference region of genus `g` is the region of the middle slots of `g + 2` slots, and the
motion that stays there is a motion of regions.  So the diagram of a leaf at its reference reads
in the fan coordinate with the straight lines of the slots, and the value there is the operator of
the leaf.

## Main results

* `FieldTheoryResults.Orbifold.isRegionMotion_refl`: the motion that stays.
* `FieldTheoryResults.Orbifold.exists_referenceBlock`: the diagram in the fan coordinate and its value.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology Autonomous RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath rowTable slots)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K₀ : ℝ × ℝ × ℝ → ℂ}

/-- **The reference moves to itself by standing still.** -/
theorem isRegionMotion_refl (hK : IsRegionChart h₀ δ K₀) :
    IsRegionMotion (h₀ := h₀) h₀ δ K₀ fun _ r => r.1 where
  chart := hK
  zero _ := rfl
  smooth := ⟨1, one_pos, (contDiff_fst.comp contDiff_snd).contDiffOn⟩
  middle _ := Filter.Eventually.of_forall fun _ _ _ _ => (Convex.combo_self (by ring) _).symm
  compatible := fun s _ => by
    refine ⟨fun _ _ _ _ _ e => e, fun r hr => ⟨?_, ?_, fun k => ?_⟩⟩
    · rw [show (fun w : ℂ => w) = id from rfl, fderiv_id]
      simp [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    · rw [hK.image_inside] at hr
      obtain ⟨x, q, e, hlt⟩ := hr
      exact ⟨x, q, (e.symm.trans (Convex.combo_self (by ring) _).symm), hlt⟩
    · rw [hK.image_inside] at hr
      obtain ⟨x, q, e, hlt⟩ := hr
      have hin := (hK.profile_pos_iff x q).1 ((sq_nonneg r.2).trans_lt hlt)
      rw [e] at hin
      simpa using hin.2.2 ⟨k + 1, by omega⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A leaf at its reference in the fan coordinate.** -/
theorem exists_referenceBlock (hθ : TensorCat.IsRibbon θ) (hδ : IsRegionPattern g δ)
    (hK : IsRegionChart h₀ δ K₀)
    {w₀ : List (Fin (g + 2 - 1) × Bool)} {s₀ : BookShears w₀} {slack₀ : ℝ}
    {C₀ : BookChoices s₀ slack₀} (E₀ : BookScene C₀) {t₀ : ℝ} (ht₀ : t₀ < E₀.margin)
    {Pf : ℝ → ℝ × ℝ → ℝ × ℝ} (hPf : IsPlanePath fanDomain Pf)
    (hfan : ∀ x, pagePlace (g + 2) (restPath (g + 2) x) ∈ fanDomain ∧
      (∀ t, (fderiv ℝ (Pf t) (pagePlace (g + 2) (restPath (g + 2) x))
        (1, frameSlope (g + 2) x)).1 = 1) ∧
      Pf 1 (pagePlace (g + 2) (restPath (g + 2) x)) =
        (1 / 2, fanHeight (g + 2) (fanAcross (g + 2) (restPath (g + 2) x))) ∧
      fderiv ℝ (Pf 1) (pagePlace (g + 2) (restPath (g + 2) x)) (1, frameSlope (g + 2) x) = (1, 0))
    (hlay : ∀ t x x', x ≠ x' → (Pf t (pagePlace (g + 2) (restPath (g + 2) x))).2 =
        (Pf t (pagePlace (g + 2) (restPath (g + 2) x'))).2 →
      segDepth (g + 2) x ≠ segDepth (g + 2) x' ∧ (segDepth (g + 2) x < segDepth (g + 2) x' →
        (Pf t (pagePlace (g + 2) (restPath (g + 2) x))).1 <
          (Pf t (pagePlace (g + 2) (restPath (g + 2) x'))).1))
    (hnear : ∀ z ∈ openHexagon (g + 2), ∃ u,
      (Pf 1 (pagePlace (g + 2) z)).2 = fanHeight (g + 2) u ∧
        |u - fanAcross (g + 2) z| ≤ 1 / 1000)
    (X : C) (slN : Fin (g + 2) → C) {sl : Fin g → C}
    (hsl : ∀ k : Fin g, slN ⟨1 + k, by omega⟩ = sl k)
    (F₀ : Figure C) {K' : Set (ℝ × ℝ × ℝ)} (hK'c : IsCompact K') (hF₀ : LiesIn F₀ K')
    (hK' : ∀ p ∈ K', p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
      straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
        p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ))
    (D₀ : Diagram (blockBoundary X sl) (blockBoundary X sl))
    (hD₀ : D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl) :
    ∃ D : Diagram (fanBoundary (pageFactor X slN) (regionEmb h₀))
        (fanBoundary (pageFactor X slN) (regionEmb h₀)),
      D.figure = F₀.map (fanBox (g + 2) Pf t₀ E₀.margin) ⊔ fanSlots h₀ sl ∧
      LiesIn F₀ {p | straightPoint p ∈ openHexagon (g + 2)} ∧
      (∀ p ∈ D.support, p.2.1 ∈ fanStrip (g + 2) 1 g) ∧
      ∀ e₁ : (fanBoundary (pageFactor X slN) (regionEmb h₀)).colWord.map signedObj =
          (regionWord X sl).map sweepObj,
        regionValue hθ X sl D₀ = (Boundary.evalObjIso _ ≪≫ signedIso sweepObj e₁).inv ≫
          D.presentedVal hθ (isCentred_fanBoundary _ _) (isCentred_fanBoundary _ _) ≫
          (Boundary.evalObjIso _ ≪≫ signedIso sweepObj e₁).hom := by
  have hne : E₀.margin - t₀ ≠ 0 := (sub_pos.2 ht₀).ne'
  have hid : regionMove (fun _ r => r.1) t₀ E₀.margin t₀ E₀.margin = id := by
    funext p
    rw [regionMove, div_mul_cancel₀ _ hne, sub_sub_cancel]
    rfl
  obtain ⟨D, hD, hin, hsupp, hval⟩ := exists_regionBlock hθ hδ hK h₀ le_rfl (by omega)
    (isRegionMotion_refl hK) E₀ ht₀ hPf hfan hlay hnear X slN hsl F₀ hK'c hF₀ hK' D₀ hD₀ ht₀
  rw [hid, Figure.map_id] at hD hin
  exact ⟨D, hD, hin, fun p hp => (hsupp p hp).2, fun e₁ => (hval e₁).symm⟩

end FieldTheoryResults.Orbifold

end
