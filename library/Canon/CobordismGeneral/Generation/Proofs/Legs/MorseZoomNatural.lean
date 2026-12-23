import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomStart
import Canon.CobordismGeneral.Sites.Proofs.Patches.Change

/-!
# Naturality of the zoom

A piece which has the members of a family, with the centres, scales and intervals pulled back
along the map of parameters, reads the same times, frames and labels over the same vectors.  So
the moving patches of its squeezed family and its zoomed patches are those of the family along
the map.

## Main results

* `CobordismGeneral.Generation.IsPatchedAround.coordinateFrame_pointMap_piece`: frames and labels.
* `CobordismGeneral.Generation.IsPatchedAround.zoomTimes_piece`: the zoomed times.
* `CobordismGeneral.Generation.labelled_squeezedMove_piece`, `labelled_zoomPatches_piece`.
-/

open CategoryTheory Set Filter Function Metric Canon Canon.Bordism CobordismLow
open CobordismLow.DimensionTwo (zoom)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateTag coordinateValue labelled)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ} {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)} {i : ℕ}
  {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {c' : Canon.TopologicalSimplex b.len → Ambient (n + 1)}
  (hσ : IsPatchedAround σ c) (hτ : Stage.IsPiece i σ τ u) (hτe : IsPatchedAround τ c')
  (hc : ∀ s, c' s = c (u s)) (hall : ∀ s e, (e, u s) ∈ σ.family.total → (e, s) ∈ τ.family.total)
include hσ hτ hτe hc hall

/-- A piece has the points over vectors in all coordinates. -/
theorem IsPatchedAround.inclLinear_pointMap_piece {y : Coord (n + 1)}
    {s : Canon.TopologicalSimplex b.len} (hy : (y, u s) ∈ coordDomain σ c) :
    inclLinear (n + 1) (pointBound τ) (pointMap τ c' (y, s)) =
      inclLinear (n + 1) (pointBound σ) (pointMap σ c (y, u s)) := by
  have hy' := (hσ.mem_coordDomain_piece_iff hτ hτe (hc s) (hall s) y).2 hy
  rw [pointMap, pointMap, inclLinear_projLinear_pointBound (hτe.coordPoint_spec hy').1,
    inclLinear_projLinear_pointBound (hσ.coordPoint_spec hy).1,
    hσ.coordPoint_piece hτ hτe (hc s) (hall s)]

/-- **A piece reads the frames and labels of the family.** -/
theorem IsPatchedAround.coordinateFrame_pointMap_piece {y : Coord (n + 1)}
    {s : Canon.TopologicalSimplex b.len} (hy : (y, u s) ∈ coordDomain σ c) :
    coordinateFrame τ (pointMap τ c') (y, s) = coordinateFrame σ (pointMap σ c) (y, u s) ∧
      ∀ j, coordinateTag τ (pointMap τ c') j (y, s) =
        coordinateTag σ (pointMap σ c) j (y, u s) := by
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  obtain ⟨W', hW'⟩ := hτe.exists_isPatchOf_pointMap
  have hmem : ∀ v, (v, u s) ∈ coordDomain σ c →
      inclPoint (pointBound σ) (pointMap σ c (v, u s), s) ∈ τ.family.total := fun v hv ↦ by
    rw [inclPoint_eq, ← hσ.inclLinear_pointMap_piece hτ hτe hc hall hv,
      pointMap, inclLinear_projLinear_pointBound (hτe.coordPoint_spec
        ((hσ.mem_coordDomain_piece_iff hτ hτe (hc s) (hall s) v).2 hv)).1]
    exact (hτe.coordPoint_spec ((hσ.mem_coordDomain_piece_iff hτ hτe (hc s) (hall s) v).2 hv)).1
  obtain ⟨e₁, e₂⟩ := hW.coordinateFrame_piece hτ (q := (y, s)) hy (hmem y hy)
  have hev : ∀ᶠ v in 𝓝 y, inclPoint (pointBound τ)
      (pointMap τ c' ((ContinuousLinearEquiv.refl ℝ (Coord (n + 1))) v, s), s) =
        inclPoint (pointBound σ) (pointMap σ c (v, u s), s) := by
    filter_upwards [(hσ.isOpen_coordDomain.preimage (Continuous.prodMk_left (u s))).mem_nhds hy]
      with v hv
    simp [inclPoint_eq, hσ.inclLinear_pointMap_piece hτ hτe hc hall hv]
  obtain ⟨f₁, f₂⟩ := (hW.piece hτ).coordinateFrame_eq_of_eventually hW'
    (ContinuousLinearEquiv.refl ℝ (Coord (n + 1))) (u := y) (s := s) ⟨hy, hmem y hy⟩
    ((hσ.mem_coordDomain_piece_iff hτ hτe (hc s) (hall s) y).2 hy) hev
  exact ⟨f₁.trans e₁, fun _ ↦ f₂.trans e₂⟩

variable (k : ℕ)

/-- **A piece has the zoomed times.** -/
theorem IsPatchedAround.zoomTimes_piece (w : Coord (n + 1)) (s : Canon.TopologicalSimplex b.len)
    (r : ℝ) : zoomTimes τ c' k (w, s, r) = zoomTimes σ c k (w, u s, r) := by
  have hh : (fun y ↦ heightAt τ c' (y, s)) = fun y ↦ heightAt σ c (y, u s) :=
    funext fun y ↦ hσ.heightAt_piece hτ hτe (hc s) (hall s) y
  have hl : ∀ y, lowerAt τ c' (y, s) = lowerAt σ c (y, u s) := fun y ↦
    hσ.lowerAt_piece hτ hτe (hc s) (hall s) y
  have hT : (fun y ↦ timedAt τ c' k (y, s)) = fun y ↦ timedAt σ c k (y, u s) :=
    funext fun y ↦ funext fun j ↦ congrFun (hl y) j.1
  have h₁ : ∀ y, fibreDeriv (fibreDeriv (heightAt τ c')) (y, s) =
      fibreDeriv (fibreDeriv (heightAt σ c)) (y, u s) := fun y ↦
    congrArg (fun φ ↦ fderiv ℝ (fderiv ℝ φ) y) hh
  have h₂ : ∀ y, fibreDeriv (timedAt τ c' k) (y, s) = fibreDeriv (timedAt σ c k) (y, u s) :=
    fun y ↦ congrArg (fun φ ↦ fderiv ℝ φ y) hT
  refine funext fun d ↦ Fin.lastCases ?_ (fun j ↦ ?_) d
  · simp only [zoomTimes_last, zoom, h₁, hc]
  · rcases lt_or_ge (j : ℕ) (morseStart n k) with hj | hj
    · simp only [zoomTimes_untimed _ hj, hl, hc]
    · rw [zoomTimes_timed _ ⟨j, hj⟩, zoomTimes_timed _ ⟨j, hj⟩]
      simp only [rowZoom, h₂, hc]

variable {ρ : Canon.TopologicalSimplex a.len → ℝ}
  {D : MovingGrid (Canon.TopologicalSimplex a.len) k₀} {β : Fin m}
  {ρ' : Canon.TopologicalSimplex b.len → ℝ} (hρu : ∀ s, ρ' s = ρ (u s))
  {D' : MovingGrid (Canon.TopologicalSimplex b.len) k₀} (hD : D.comap u = D')
include hρu hD

omit k in
/-- **The moving patches of the squeezed family of a piece are those of the family.** -/
theorem labelled_squeezedMove_piece
    (hM : (squeezedMove τ c' ρ' D' β).IsPlaced (D'.comap ⟨Prod.fst, continuous_fst⟩))
    (hM₀ : (squeezedMove σ c ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
    {e : SimplexCategory} (w : C(Canon.TopologicalSimplex e.len,
      Canon.TopologicalSimplex b.len × unitInterval)) :
    labelled hM hτe.continuousOn_squeezedTag w =
      labelled hM₀ hσ.continuousOn_squeezedTag
        ((u.prodMap (ContinuousMap.id unitInterval)).comp w) := by
  subst hD
  have hmem := fun y s ↦ hσ.mem_coordDomain_piece_iff hτ hτe (hc s) (hall s) y
  refine Sites.labelled_moved_congr (A := squeezedPatches σ c ρ D β)
    (B := squeezedPatches τ c' ρ' (D.comap u) β) hM₀ hσ.continuousOn_squeezedTag hM
    hτe.continuousOn_squeezedTag u w (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ y q ↦ ?_)
    rfl (fun _ y q hq ↦ ?_) (fun _ y q t hq ↦ ?_) fun j y q t hq ↦ ?_
  · change ((y, u q) ∈ coordDomain σ c ∧ ‖y‖ < ρ (u q) ∧ (coordPoint σ c (y, u q)).2 ∈
      D.span (u q)) ↔
      ((y, q) ∈ coordDomain τ c' ∧ ‖y‖ < ρ' q ∧ (coordPoint τ c' (y, q)).2 ∈ (D.comap u).span q)
    rw [hmem, hρu, hσ.coordPoint_piece hτ hτe (hc q) (hall q)]
    rfl
  · exact (hσ.inclLinear_pointMap_piece hτ hτe hc hall ((hmem y q).1 hq.1)).symm
  · exact ((hσ.coordinateFrame_pointMap_piece hτ hτe hc hall ((hmem y q).1 hq.1)).1).symm
  · exact ((hσ.coordinateFrame_pointMap_piece hτ hτe hc hall ((hmem y q).1 hq.1)).2 j).symm

/-- **The zoomed patches of a piece are those of the family.** -/
theorem labelled_zoomPatches_piece
    (hM : (zoomPatches τ c' k ρ' D' β).IsPlaced (D'.comap ⟨Prod.fst, continuous_fst⟩))
    (hM₀ : (zoomPatches σ c k ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
    (ht : ∀ j, ContinuousOn (zoomTag τ c' j) ((zoomPatches τ c' k ρ' D' β).dom j))
    (ht₀ : ∀ j, ContinuousOn (zoomTag σ c j) ((zoomPatches σ c k ρ D β).dom j))
    {S : Canon.TopologicalSimplex a.len → ℝ} (hw : IsZoomWindow σ c k ρ S D)
    {e : SimplexCategory} (w : C(Canon.TopologicalSimplex e.len,
      Canon.TopologicalSimplex b.len × unitInterval)) :
    labelled hM ht w = labelled hM₀ ht₀ ((u.prodMap (ContinuousMap.id unitInterval)).comp w) := by
  subst hD
  have hz := hσ.zoomTimes_piece hτ hτe hc hall k
  have hdom : ∀ (y : Coord (n + 1)) (q : Canon.TopologicalSimplex b.len × unitInterval),
      (y, u q.1, q.2) ∈ zoomDomain σ c k ρ D ↔ (y, q) ∈ zoomDomain τ c' k ρ' (D.comap u) :=
    fun y q ↦ by
      change (‖y‖ < ρ (u q.1) ∧ zoomTimes σ c k (y, u q.1, _) ∈ D.span (u q.1)) ↔ _
      rw [← hz, ← hρu]
      rfl
  have hr : ∀ t : unitInterval, 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
  refine Sites.labelled_congr_point hM ht w hM₀ ht₀ _ (Equiv.refl _) (fun _ ↦ rfl)
    (fun _ y s ↦ hdom y (w s)) rfl (fun _ y s _ ↦ ?_) (fun _ y s hy ↦ ?_) fun j y s hy ↦ ?_
  · change inclLinear (n + 1) _ (_, zoomTimes σ c k (y, u (w s).1, _)) = _
    rw [← hz]
    rfl
  · exact ((hσ.coordinateFrame_pointMap_piece hτ hτe hc hall
      (hw.smul_mem ((hdom y (w s)).2 hy).1.le (hr (w s).2))).1).symm
  · exact ((hσ.coordinateFrame_pointMap_piece hτ hτe hc hall
      (hw.smul_mem ((hdom y (w s)).2 hy).1.le (hr (w s).2))).2 j).symm

end CobordismGeneral.Generation
