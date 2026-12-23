import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Natural
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomLast
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomNatural
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseModelMap
import Canon.CobordismGeneral.Sites.Proofs.Patches.Sweep

/-!
# Squeezed families deform to data at zoom factor zero

Over a simplicial set let a map into labelled bordisms have Morse centres, scales and intervals
which may be zoomed, natural in the simplices.  A map of cuts to these intervals deforms to the map
of the data at zoom factor zero by two deformations natural in the simplices: the positions move
to the standard ones and the times are zoomed.

## Main definitions

* `CobordismGeneral.Generation.ZoomInput`: the natural input of the zoom.
* `CobordismGeneral.Generation.ZoomInput.moveSweep`, `zoomSweep`: the two deformations.

## Main results

* `CobordismGeneral.Generation.ZoomInput.moveSweep_zero`, `moveSweep_one`, `zoomSweep_one`: the
  first starts at the cuts, the second follows it and ends at the data.
-/

open CategoryTheory Opposite Simplicial Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Sites (familyOf labelled)

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ} {d : Local.Index (n + 1)} {K : SSet.{0}}

/-- Centres, scales and intervals which may be zoomed, natural over the simplices of a map into
labelled bordisms, with a map of cuts to them. -/
structure ZoomInput (k : ℕ) (φ ψ : K ⟶ (fieldBord (labelType (n + 1))).obj d) where
  /-- The centres. -/
  centre : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    C(Canon.TopologicalSimplex L.unop.len, Ambient (n + 1))
  /-- The scales. -/
  scale : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ)
  /-- The bounds. -/
  bound : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → Canon.TopologicalSimplex L.unop.len → ℝ
  /-- The intervals. -/
  grid : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len) fun i ↦ (d.2.unop i).len
  /-- The part of the centres. -/
  colour : Fin (Bridge.toCanonGamma.obj d.1).card
  /-- The families have Morse centres. -/
  hasCentre : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    HasMorseCentre (familyOf φ x) (centre x) k
  /-- The intervals may be zoomed. -/
  window : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    IsZoomWindow (familyOf φ x) (centre x) k (scale x) (bound x) (grid x)
  /-- The second map is of cuts to them. -/
  cut : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    IsZoomCut (familyOf φ x) (centre x) (scale x) (grid x) colour (familyOf ψ x)
  /-- The centres are natural. -/
  centre_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    centre (K.map f x) s = centre x (Canon.TopologicalSimplex.map f.unop s)
  /-- The scales are natural. -/
  scale_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    scale (K.map f x) s = scale x (Canon.TopologicalSimplex.map f.unop s)
  /-- The intervals are natural. -/
  grid_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
    (grid x).comap (Canon.TopologicalSimplex.map f.unop) = grid (K.map f x)

namespace ZoomInput

variable {k : ℕ} {φ ψ : K ⟶ (fieldBord (labelType (n + 1))).obj d} (Z : ZoomInput k φ ψ)

/-- A face is a piece of the family with all its members. -/
theorem isPiece_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : K.obj L) :
    Stage.IsPiece 0 (familyOf φ x) (familyOf φ (K.map f x))
        (Canon.TopologicalSimplex.map f.unop) ∧
      ∀ s e, (e, Canon.TopologicalSimplex.map f.unop s) ∈ (familyOf φ x).family.total →
        (e, s) ∈ (familyOf φ (K.map f x)).family.total := by
  have hτ : familyOf φ (K.map f x) =
      (familyOf φ x).reindex some (fun _ ↦ OrderHom.id) f.unop :=
    NatTrans.naturality_apply φ f x
  rw [hτ]
  exact ⟨Stage.isPiece_reindex 0 _ some (fun _ ↦ OrderHom.id) f.unop,
    fun s e ↦ (mem_total_reindex_iff _ f.unop e s).2⟩

/-- The positions of the cuts moving to standard ones, as a deformation. -/
def moveSweep : Sites.Sweep K ((fieldBord (labelType (n + 1))).obj d) :=
  Sites.sweepOfPatches
    (A := fun _ x ↦ squeezedMove (familyOf φ x) (Z.centre x) (Z.scale x) (Z.grid x) Z.colour)
    (D := fun _ x ↦ (Z.grid x).comap ⟨Prod.fst, continuous_fst⟩)
    (fun _ x ↦ squeezedTag (familyOf φ x) (Z.centre x))
    (fun _ x ↦ ((Z.cut x).isPlaced_squeezedMove (Z.hasCentre x).isPatchedAround
      (map_continuous _)).1)
    (fun _ x ↦ (Z.hasCentre x).isPatchedAround.continuousOn_squeezedTag)
    fun _ _ f x _ w ↦ labelled_squeezedMove_piece (Z.hasCentre x).isPatchedAround
      (isPiece_map f x).1 (Z.hasCentre (K.map f x)).isPatchedAround (Z.centre_map f x)
      (isPiece_map f x).2 (Z.scale_map f x) (Z.grid_map f x) _ _ w

/-- The zoom, as a deformation. -/
def zoomSweep : Sites.Sweep K ((fieldBord (labelType (n + 1))).obj d) :=
  Sites.sweepOfPatches
    (A := fun _ x ↦ zoomPatches (familyOf φ x) (Z.centre x) k (Z.scale x) (Z.grid x) Z.colour)
    (D := fun _ x ↦ (Z.grid x).comap ⟨Prod.fst, continuous_fst⟩)
    (fun _ x ↦ zoomTag (familyOf φ x) (Z.centre x))
    (fun _ x ↦ isPlaced_zoomPatches (Z.hasCentre x) (Z.window x) (map_continuous _))
    (fun _ x ↦ (Z.window x).continuousOn_zoomTag (Z.hasCentre x))
    fun _ _ f x _ w ↦ labelled_zoomPatches_piece (Z.hasCentre x).isPatchedAround
      (isPiece_map f x).1 (Z.hasCentre (K.map f x)).isPatchedAround (Z.centre_map f x)
      (isPiece_map f x).2 k (Z.scale_map f x) (Z.grid_map f x) _ _ _ _ (Z.window x) w

variable {Z}

/-- **The move starts at the cuts.** -/
theorem moveSweep_zero {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    Z.moveSweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = ψ.app L x :=
  (Z.cut x).labelled_squeezedMove_zero (Z.hasCentre x).isPatchedAround (map_continuous _)

/-- **The move ends where the zoom starts.** -/
theorem moveSweep_one {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    Z.moveSweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      Z.zoomSweep.value x ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) :=
  (Z.cut x).labelled_squeezedMove_one (Z.hasCentre x) (Z.window x) (map_continuous _)
    (b := L.unop) (ContinuousMap.id _)

variable (Z) in
/-- The data at zoom factor zero are natural in the simplices. -/
theorem sameAt_zoomData_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len) :
    ((Z.hasCentre (K.map f x)).zoomData (Z.grid (K.map f x))).SameAt s
      ((Z.hasCentre x).zoomData (Z.grid x)) (Canon.TopologicalSimplex.map f.unop s) :=
  (Z.hasCentre x).sameAt_zoomData (isPiece_map f x).1 (Z.hasCentre (K.map f x)) (Z.centre_map f x)
    (isPiece_map f x).2 (fun r j t ↦ by rw [← Z.grid_map f x]; rfl)
    (fun r j t ↦ by rw [← Z.grid_map f x]; rfl) s

/-- **The zoom ends at the data at zoom factor zero.** -/
theorem zoomSweep_one {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2}
    (hX : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      ((Z.hasCentre x).zoomData (Z.grid x)).IsAdmissible θ)
    {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    Z.zoomSweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (dataMap Z.colour hX fun _ _ f x s ↦ Z.sameAt_zoomData_map f x s).app L x :=
  (Z.window x).labelled_zoomPatches_one (Z.hasCentre x) (map_continuous _) (hX x)
    (b := L.unop) (ContinuousMap.id _)

end ZoomInput

end CobordismGeneral.Generation
