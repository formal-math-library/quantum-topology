import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomSweep
import Canon.CobordismProgram.Wall.Proofs.Models.MorseSlot
import Canon.CobordismProgram.Wall.Proofs.Transfer.MorseZoom

/-!
# Naturality of the move and the zoom inside a collar

The collared points of the move depend on the position in `ℝ^∞` and the length of the normal
vector alone, so the moved and zoomed patches in the collar of a piece are those of the family.
The move and the zoom of natural centres on the wall are thus deformations natural in the
simplices, from the cuts to natural data split along the wall.

## Main results

* `CobordismProgram.Transfer.labelled_wallMove_piece`, `labelled_wallZoom_piece`: naturality.
* `CobordismProgram.Transfer.wallMoveSweep`, `wallZoomSweep`: the two deformations.
* `CobordismProgram.Transfer.wallMoveSweep_zero`, `wallMoveSweep_one`, `wallZoomSweep_one`: their
  ends.
-/

open CategoryTheory Opposite Simplicial Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (shiftCoords keepCoords oddCoords shiftStage moveStage)
open CobordismLow.Patches (padCoords)
open CobordismGeneral (labelType)
open CobordismGeneral.Sites (familyOf labelled evenCoords movedPosition inclLinear_fst
  inclLinear_movedCoords movedCoords coordinateFrame)
open CobordismGeneral.Generation (Coord IsZoomWindow pointBound pointValue pointValue_eq pointMap
  coordDomain coordPoint inclLinear_projLinear_pointBound zoomTimes zoomTag squeezedTag zoomDomain
  ZoomInput QuadraticData IsPatchedAround)
open CobordismProgram.Models (IsWallData wallDataMap)

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {n m k : ℕ}

/-- A position being moved, in `ℝ^∞`: the position without its first slot moving to the mark of
the coordinates on the wall. -/
theorem inclLinear_moveSlots (N : ℕ) (w : unitInterval) (x : Fin N → ℝ) (u t : Coord (n + 1)) :
    inclLinear (n + 1) _ (moveSlots n N (x, u, shiftStage w, moveStage w), t) =
      (movedPosition w (Function.update (inclLinear (n + 1) N (x, t)).1 0 0) 0
        (Collar.wallCoords u), t) := by
  have hx : Function.update (inclLinear (n + 1) N (x, t)).1 0 0 =
      (inclLinear (n + 1) N (dropFirst N x, t)).1 := funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [inclLinear_fst, dropFirst_apply]
    · simp [inclLinear_fst, dropFirst_apply, hj]
  rw [hx, ← inclLinear_movedCoords N 0 w (dropFirst N x) (Collar.wallCoords u) t]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simp only [inclLinear_fst]
  split_ifs with h₁ h₂ h₂
  · simp [moveSlots, movedCoords, wallMark, evenCoords, padCoords]
  · omega
  · omega
  · rfl

variable {k₀ : Fin (n + 1) → ℕ} {a b : SimplexCategory} {i : ℕ}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1)}
  {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {c' : Canon.TopologicalSimplex b.len → Bordism.Ambient (n + 1)}

/-- The points of the move, from the position in `ℝ^∞`. -/
theorem point_wallMove_eq {ρ : Canon.TopologicalSimplex a.len → ℝ}
    {D : MovingGrid (Canon.TopologicalSimplex a.len) k₀} {β : Fin m} (j : Fin 1)
    (y : Coord (n + 1)) (p : Canon.TopologicalSimplex a.len) (w : unitInterval) :
    (wallMove σ c ρ D β).point j (y, p, w) =
      (movedPosition w
          (Function.update (inclLinear (n + 1) (pointBound σ) (pointMap σ c (y, p))).1 0 0) 0
          (Collar.wallCoords y), (pointMap σ c (y, p)).2) +
        (Pi.single 0 (collarScale σ c p * y (Fin.last n)), 0) :=
  (point_wallMove σ c ρ D β j (y, p, w)).trans (congrArg (· + _) (inclLinear_moveSlots _ _ _ _ _))

variable (hσ : IsPatchedAround σ c) (hτ : Stage.IsPiece i σ τ u) (hτe : IsPatchedAround τ c')
  (hc : ∀ s, c' s = c (u s))
include hσ hτ hτe hc

/-- A piece has the lengths of the normal vectors. -/
theorem collarScale_piece (s : Canon.TopologicalSimplex b.len) :
    collarScale τ c' s = collarScale σ c (u s) := by
  have hv : pointValue τ c' s = pointValue σ c (u s) := by
    rw [pointValue_eq τ c' (hτe.mem s), hτ.value_eq _ (hτe.mem s),
      pointValue_eq σ c (hσ.mem (u s))]
    exact congrArg (value σ) (Subtype.ext (Prod.ext (hc s) rfl))
  rw [collarScale, collarScale, hv]

variable (hall : ∀ s e, (e, u s) ∈ σ.family.total → (e, s) ∈ τ.family.total)
  {ρ : Canon.TopologicalSimplex a.len → ℝ} {D : MovingGrid (Canon.TopologicalSimplex a.len) k₀}
  {β : Fin m} {ρ' : Canon.TopologicalSimplex b.len → ℝ} (hρu : ∀ s, ρ' s = ρ (u s))
  {D' : MovingGrid (Canon.TopologicalSimplex b.len) k₀} (hD : D.comap u = D')
include hall hρu hD

/-- **The move in the collar of a piece is that of the family.** -/
theorem labelled_wallMove_piece
    (hM : (wallMove τ c' ρ' D' β).IsPlaced (D'.comap ⟨Prod.fst, continuous_fst⟩))
    (hM₀ : (wallMove σ c ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
    {e : SimplexCategory} (w : C(Canon.TopologicalSimplex e.len,
      Canon.TopologicalSimplex b.len × unitInterval)) :
    labelled hM hτe.continuousOn_squeezedTag w =
      labelled hM₀ hσ.continuousOn_squeezedTag
        ((u.prodMap (ContinuousMap.id unitInterval)).comp w) := by
  subst hD
  have hmem := fun y s ↦ hσ.mem_coordDomain_piece_iff hτ hτe (hc s) (hall s) y
  refine CobordismGeneral.Sites.labelled_congr_point hM hτe.continuousOn_squeezedTag w hM₀
    hσ.continuousOn_squeezedTag _ (Equiv.refl _) (fun _ ↦ rfl) (fun _ y s ↦ ?_) rfl
    (fun j y s hy ↦ ?_) (fun j y s hy ↦ ?_) fun j y s hy ↦ ?_
  · change ((y, u (w s).1) ∈ coordDomain σ c ∧ ‖y‖ < ρ (u (w s).1) ∧
        (coordPoint σ c (y, u (w s).1)).2 ∈ D.span (u (w s).1)) ↔
      ((y, (w s).1) ∈ coordDomain τ c' ∧ ‖y‖ < ρ' (w s).1 ∧
        (coordPoint τ c' (y, (w s).1)).2 ∈ (D.comap u).span (w s).1)
    rw [hmem, hρu, hσ.coordPoint_piece hτ hτe (hc _) (hall _)]
    rfl
  · have he := hσ.inclLinear_pointMap_piece hτ hτe hc hall ((hmem y (w s).1).1 hy.1)
    have ht : (pointMap τ c' (y, (w s).1)).2 = (pointMap σ c (y, u (w s).1)).2 :=
      congrArg Prod.snd he
    refine (point_wallMove_eq j y (u (w s).1) (w s).2).trans
      (Eq.trans ?_ (point_wallMove_eq j y (w s).1 (w s).2).symm)
    rw [he, ht, collarScale_piece hσ hτ hτe hc (w s).1]
  · exact ((hσ.coordinateFrame_pointMap_piece hτ hτe hc hall ((hmem y (w s).1).1 hy.1)).1).symm
  · exact ((hσ.coordinateFrame_pointMap_piece hτ hτe hc hall ((hmem y (w s).1).1 hy.1)).2 j).symm

/-- **The zoom in the collar of a piece is that of the family.** -/
theorem labelled_wallZoom_piece
    (hM : (wallZoom τ c' k ρ' D' β).IsPlaced (D'.comap ⟨Prod.fst, continuous_fst⟩))
    (hM₀ : (wallZoom σ c k ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
    (ht : ∀ j, ContinuousOn (zoomTag τ c' j) ((wallZoom τ c' k ρ' D' β).dom j))
    (ht₀ : ∀ j, ContinuousOn (zoomTag σ c j) ((wallZoom σ c k ρ D β).dom j))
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
  refine CobordismGeneral.Sites.labelled_congr_point hM ht w hM₀ ht₀ _ (Equiv.refl _)
    (fun _ ↦ rfl) (fun _ y s ↦ hdom y (w s)) rfl (fun _ y s _ ↦ ?_) (fun _ y s hy ↦ ?_)
    fun j y s hy ↦ ?_
  · change inclLinear (n + 1) _ (wallPosition (fun p ↦ collarScale σ c p.1) (zoomPositions 0)
        (y, u (w s).1, (w s).2), zoomTimes σ c k (y, u (w s).1, _)) =
      inclLinear (n + 1) _ (wallPosition (fun p ↦ collarScale τ c' p.1) (zoomPositions 0)
        (y, w s), zoomTimes τ c' k (y, (w s).1, _))
    rw [← hz, inclLinear_wallPosition, inclLinear_wallPosition]
    dsimp only
    rw [collarScale_piece hσ hτ hτe hc (w s).1]
    rfl
  · exact ((hσ.coordinateFrame_pointMap_piece hτ hτe hc hall
      (hw.smul_mem ((hdom y (w s)).2 hy).1.le (hr (w s).2))).1).symm
  · exact ((hσ.coordinateFrame_pointMap_piece hτ hτe hc hall
      (hw.smul_mem ((hdom y (w s)).2 hy).1.le (hr (w s).2))).2 j).symm

omit hσ hτ hτe hc hall hρu hD

section Sweeps

variable {d : Local.Index (n + 1)} {K : SSet.{0}} {φ ψ : K ⟶ (fieldBord (labelType (n + 1))).obj d}
  (Z : ZoomInput k φ ψ)
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsWallCentre (familyOf φ x) (Z.centre x) k)

/-- The cuts moving to standard positions inside the collar, as a deformation. -/
def wallMoveSweep : CobordismLow.Sites.Sweep K ((fieldBord (labelType (n + 1))).obj d) :=
  CobordismGeneral.Sites.sweepOfPatches
    (A := fun _ x ↦ wallMove (familyOf φ x) (Z.centre x) (Z.scale x) (Z.grid x) Z.colour)
    (D := fun _ x ↦ (Z.grid x).comap ⟨Prod.fst, continuous_fst⟩)
    (fun _ x ↦ squeezedTag (familyOf φ x) (Z.centre x))
    (fun _ x ↦ (isWallPositions_wallMove (h x) (Z.cut x) (map_continuous _)).isPlaced
      ((Z.cut x).isPlaced_squeezedMove (h x).isPatchedAround (map_continuous _)).1)
    (fun _ x ↦ (h x).isPatchedAround.continuousOn_squeezedTag)
    fun _ _ f x _ w ↦ labelled_wallMove_piece (h x).isPatchedAround (ZoomInput.isPiece_map f x).1
      (h (K.map f x)).isPatchedAround (Z.centre_map f x) (ZoomInput.isPiece_map f x).2
      (Z.scale_map f x) (Z.grid_map f x) _ _ w

/-- The zoom inside the collar, as a deformation. -/
def wallZoomSweep : CobordismLow.Sites.Sweep K ((fieldBord (labelType (n + 1))).obj d) :=
  CobordismGeneral.Sites.sweepOfPatches
    (A := fun _ x ↦ wallZoom (familyOf φ x) (Z.centre x) k (Z.scale x) (Z.grid x) Z.colour)
    (D := fun _ x ↦ (Z.grid x).comap ⟨Prod.fst, continuous_fst⟩)
    (fun _ x ↦ zoomTag (familyOf φ x) (Z.centre x))
    (fun _ x ↦ (isWallPositions_wallZoom (h x) (map_continuous _)).isPlaced
      (CobordismGeneral.Generation.isPlaced_zoomPatches (h x).hasMorseCentre (Z.window x)
        (map_continuous _)))
    (fun _ x ↦ (Z.window x).continuousOn_zoomTag (β := Z.colour) (h x).hasMorseCentre)
    fun _ _ f x _ w ↦ labelled_wallZoom_piece (h x).isPatchedAround (ZoomInput.isPiece_map f x).1
      (h (K.map f x)).isPatchedAround (Z.centre_map f x) (ZoomInput.isPiece_map f x).2
      (Z.scale_map f x) (Z.grid_map f x) _ _ _ _ (Z.window x) w

variable {Z h}

/-- **The move starts at the cuts.** -/
theorem wallMoveSweep_zero {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (wallMoveSweep Z h).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = ψ.app L x :=
  labelled_wallMove_zero (h x) (Z.cut x) (map_continuous _) _

/-- **The move ends where the zoom starts.** -/
theorem wallMoveSweep_one {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (wallMoveSweep Z h).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (wallZoomSweep Z h).value x ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) :=
  labelled_wallMove_one (h x) (hw := Z.window x) _ _ (b := L.unop) (ContinuousMap.id _)

/-- **The zoom ends at data split along the wall.** -/
theorem wallZoomSweep_one {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2}
    (hX : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      ((Z.hasCentre x).zoomData (Z.grid x)).IsAdmissible θ)
    {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (wallZoomSweep Z h).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (wallDataMap Z.colour (X := fun _ x ↦ (Z.hasCentre x).zoomData (Z.grid x))
        (fun _ x ↦ (h x).isWallData_zoomData _) hX
        fun _ _ f x s ↦ Z.sameAt_zoomData_map f x s).app L x :=
  labelled_wallZoom_one (h x) (hw := Z.window x) (hX x) _ (b := L.unop) (ContinuousMap.id _)

end Sweeps

end CobordismProgram.Transfer
