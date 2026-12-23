import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoom

/-!
# A squeezed family as moving patches

A family cut to intervals which may be zoomed, with all its points over the ball of the scale, is
the family of the patch of the points over that ball.  Its positions move to the standard ones,
with times, frames and labels fixed, and this ends where the zoom starts.

## Main definitions

* `CobordismGeneral.Generation.IsZoomCut`: a squeezed family.
* `CobordismGeneral.Generation.squeezedPatches`, `squeezedMove`, `squeezedTag`, `zoomTag`.

## Main results

* `CobordismGeneral.Generation.IsZoomCut.isPatchOf`, `isPlaced_squeezedMove`.
* `CobordismGeneral.Generation.IsZoomCut.labelled_squeezedMove_zero`: it starts at the family.
* `CobordismGeneral.Generation.IsZoomCut.labelled_squeezedMove_one`: it ends where the zoom starts.
-/

open CategoryTheory Set Filter Function Metric Canon Canon.Bordism CobordismLow
open CobordismLow.Patches (markPoint padCoords)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateTag coordinateValue evenCoords
  markPosition moved labelled)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ} {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)
  (c : Canon.TopologicalSimplex a.len → Ambient (n + 1)) (k : ℕ)
  (ρ : Canon.TopologicalSimplex a.len → ℝ)
  (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀) (β : Fin m)

/-- A family cut to intervals about the centres, with all its points over the ball. -/
structure IsZoomCut (τ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a) :
    Prop where
  /-- Its intervals are the given ones. -/
  intervals : τ.family.intervals = D.grid (ContinuousMap.id _)
  /-- It is a piece of the family. -/
  piece : Stage.IsPiece 0 σ τ (ContinuousMap.id _)
  /-- It has the points of the family over the spans. -/
  mem_total_iff : ∀ e s, (e, s) ∈ τ.family.total ↔ (e, s) ∈ σ.family.total ∧ e.2 ∈ D.span s
  /-- Its points are over the ball. -/
  exists_coord : ∀ e s, (e, s) ∈ τ.family.total →
    ∃ y ∈ ball (0 : Coord (n + 1)) (ρ s), (y, s) ∈ coordDomain σ c ∧ coordPoint σ c (y, s) = e
  /-- It has one part. -/
  part_eq : ∀ γ, γ ≠ β → τ.family.part γ = ∅

/-- The vectors of the ball with points over the spans. -/
def squeezedDomain : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len) :=
  {q | q ∈ coordDomain σ c ∧ ‖q.1‖ < ρ q.2 ∧ (coordPoint σ c q).2 ∈ D.span q.2}

/-- The squeezed family as a patch over its parameters. -/
abbrev squeezedPatches : Patches (Canon.TopologicalSimplex a.len) (n + 1) m :=
  Sites.coordinatePatches σ β (squeezedDomain σ c ρ D) (pointMap σ c)

/-- Its positions moving to standard ones, frames fixed. -/
abbrev squeezedMove : Patches (Canon.TopologicalSimplex a.len × unitInterval) (n + 1) m :=
  moved (squeezedPatches σ c ρ D β) fun _ q ↦ coordinateFrame σ (pointMap σ c) (q.1, q.2.1)

/-- The labels of the moving patch. -/
def squeezedTag (i : Fin 1)
    (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    Fin (n + 1) → Coord (n + 1) :=
  coordinateTag σ (pointMap σ c) i (q.1, q.2.1)

/-- The labels of the zoomed patches: those at the rescaled vectors. -/
def zoomTag (i : Fin 1) (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    Fin (n + 1) → Coord (n + 1) :=
  coordinateTag σ (pointMap σ c) i ((1 - (q.2.2 : ℝ)) • q.1, q.2.1)

variable {σ c k ρ D β}
  {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  (hσ : IsPatchedAround σ c) (hτ : IsZoomCut σ c ρ D β τ)
include hσ hτ

/-- **The squeezed family is one patch.** -/
theorem IsZoomCut.isPatchOf (hρ : Continuous ρ) :
    IsPatchOf τ.family.total univ (squeezedDomain σ c ρ D) (pointMap σ c) := by
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have hback : ∀ q ∈ coordDomain σ c,
      inclPoint (pointBound σ) (pointMap σ c q, q.2) = (coordPoint σ c q, q.2) := fun q hq ↦ by
    rw [inclPoint_eq]
    exact Prod.ext (inclLinear_projLinear_pointBound (hσ.coordPoint_spec hq).1) rfl
  refine
    { isOpen := isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
      smooth := hW.smooth.mono fun q hq ↦ hq.1
      injOn := hW.injOn.mono fun q hq ↦ hq.1
      injective_fibreDeriv := fun q hq ↦ hW.injective_fibreDeriv q hq.1
      image_eq := Set.ext fun p ↦ ⟨?_, fun hp ↦ ?_⟩ }
  · have hc : ContinuousAt (fun q ↦ (pointMap σ c q).2) q :=
      ((hW.smooth.continuousOn.continuousAt (hW.isOpen.mem_nhds hq.1))).snd
    have h₂ : ∀ᶠ q' in 𝓝 q, (coordPoint σ c q').2 ∈ D.span q'.2 := by
      refine Filter.eventually_all.2 fun r ↦ ?_
      have hTr := (continuous_apply r).continuousAt.comp hc
      exact (((D.lo r 0).continuous.comp continuous_snd).continuousAt.eventually_lt hTr
        (hq.2.2 r).1).and (hTr.eventually_lt
          ((D.hi r (Fin.last _)).continuous.comp continuous_snd).continuousAt (hq.2.2 r).2)
    filter_upwards [hW.isOpen.mem_nhds hq.1, continuousAt_fst.norm.eventually_lt
      (hρ.continuousAt.comp continuousAt_snd) hq.2.1, h₂] with q' h₁ h₁' h₂'
    exact ⟨h₁, h₁', h₂'⟩
  · rintro ⟨q, hq, rfl⟩
    simp only [hback q hq.1]
    exact ⟨trivial, (hτ.mem_total_iff _ _).2 ⟨(hσ.coordPoint_spec hq.1).1, hq.2.2⟩⟩
  · obtain ⟨e, s⟩ := p
    obtain ⟨y, hy, hyd, rfl⟩ := hτ.exists_coord e s hp.2
    exact ⟨(y, s), ⟨hyd, mem_ball_zero_iff.1 hy, ((hτ.mem_total_iff _ _).1 hp.2).2⟩,
      hback (y, s) hyd⟩

/-- Over its patch the squeezed family has the values of the family. -/
theorem IsZoomCut.coordinateValue_eq (hρ : Continuous ρ)
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ squeezedDomain σ c ρ D) :
    coordinateValue τ (pointMap σ c) q = coordinateValue σ (pointMap σ c) q := by
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  rw [(hτ.isPatchOf hσ hρ).coordinateValue_eq hq, hW.coordinateValue_eq hq.1]
  exact hτ.piece.value_eq _ _

/-- The moving patch is placed. -/
theorem IsZoomCut.isPlaced_squeezedMove (hρ : Continuous ρ) :
    (squeezedMove σ c ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩) ∧
      (squeezedPatches σ c ρ D β).IsPlaced D := by
  have hp := hτ.isPatchOf hσ hρ
  have hframe : ∀ q ∈ squeezedDomain σ c ρ D,
      coordinateFrame τ (pointMap σ c) q = coordinateFrame σ (pointMap σ c) q := fun q hq ↦
    funext fun j ↦ by
      change invFun _ (projLinear _ _ _) = _
      rw [hτ.coordinateValue_eq hσ hρ hq]
      rfl
  have hgrid : Sites.gridOf τ.family.intervals = D := by
    rw [hτ.intervals]
    rfl
  have hA₀ := hp.isPlaced_coordinatePatches (β := β)
  rw [hgrid] at hA₀
  have hA : (squeezedPatches σ c ρ D β).IsPlaced D :=
    { hA₀ with
      continuousOn_frame := fun i ↦ (hA₀.continuousOn_frame i).congr fun q hq ↦ (hframe q hq).symm
      frame_indep := fun {i q} hq ↦ by
        change LinearIndependent ℝ (coordinateFrame σ (pointMap σ c) q)
        rw [← hframe q hq]
        exact hA₀.frame_indep (i := i) hq }
  refine ⟨Sites.isPlaced_moved hA (fun i ↦ ?_) fun {i q} hq ↦ hA.frame_indep (i := i) hq, hA⟩
  exact (hA.continuousOn_frame i).comp
    (Continuous.continuousOn
      (f := fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
        (q.1, q.2.1)) (by fun_prop)) fun q hq ↦ hq

omit hτ in
/-- The labels of the moving patch are continuous. -/
theorem IsPatchedAround.continuousOn_squeezedTag (i : Fin 1) :
    ContinuousOn (squeezedTag σ c i) ((squeezedMove σ c ρ D β).dom i) := by
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  exact (hW.continuousOn_coordinateTag i).comp (Continuous.continuousOn (by fun_prop))
    fun q hq ↦ hq.1

/-- **The move starts at the squeezed family.** -/
theorem IsZoomCut.labelled_squeezedMove_zero (hρ : Continuous ρ) :
    labelled (hτ.isPlaced_squeezedMove hσ hρ).1 hσ.continuousOn_squeezedTag
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = τ := by
  have hp := hτ.isPatchOf hσ hρ
  have hA := (hτ.isPlaced_squeezedMove hσ hρ).2
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have ha : ∀ i, ContinuousOn (coordinateTag σ (pointMap σ c) i)
      ((squeezedPatches σ c ρ D β).dom i) := fun i ↦
    (hW.continuousOn_coordinateTag i).mono fun _ hq ↦ hq.1
  refine (Sites.labelled_moved_zero _ hσ.continuousOn_squeezedTag (ContinuousMap.id _) hA ha
    (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl).trans ?_
  have hid : DimensionOne.pullField (ContinuousMap.id _) τ = τ :=
    StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl rfl) fun _ _ _ ↦ rfl
  refine ((Sites.labelled_congr_point hA ha (ContinuousMap.id _)
    (hp.isPlaced_coordinatePatches (β := β)) hp.continuousOn_coordinateTag (ContinuousMap.id _)
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) ?_ (fun _ _ _ _ ↦ rfl) ?_ ?_).trans
      (hp.labelled_coordinatePatches hτ.part_eq (ContinuousMap.id _))).trans hid
  · rw [hτ.intervals]
    rfl
  · intro i u s hu
    refine funext fun j ↦ ?_
    change invFun _ (projLinear _ _ _) = _
    rw [hτ.coordinateValue_eq hσ hρ hu]
    rfl
  · intro i u s hu
    exact congrArg Prod.snd (hτ.coordinateValue_eq hσ hρ hu)

omit hσ hτ in
/-- The labels of the zoomed patches are continuous. -/
theorem IsZoomWindow.continuousOn_zoomTag {S : Canon.TopologicalSimplex a.len → ℝ}
    (h : HasMorseCentre σ c k) (hw : IsZoomWindow σ c k ρ S D) (i : Fin 1) :
    ContinuousOn (zoomTag σ c i) ((zoomPatches σ c k ρ D β).dom i) := by
  obtain ⟨W, hW⟩ := h.isPatchedAround.exists_isPatchOf_pointMap
  exact (hW.continuousOn_coordinateTag i).comp (Continuous.continuousOn (by fun_prop))
    fun q hq ↦ hw.smul_mem hq.1.le ⟨sub_nonneg.2 q.2.2.2.2, sub_le_self _ q.2.2.2.1⟩

omit hσ in
/-- **The move ends where the zoom starts.** -/
theorem IsZoomCut.labelled_squeezedMove_one {S : Canon.TopologicalSimplex a.len → ℝ}
    (h : HasMorseCentre σ c k) (hw : IsZoomWindow σ c k ρ S D) (hρ : Continuous ρ)
    {b : SimplexCategory} (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    labelled (hτ.isPlaced_squeezedMove h.isPatchedAround hρ).1
        h.isPatchedAround.continuousOn_squeezedTag (g.prodMk (ContinuousMap.const _ 1)) =
      labelled (isPlaced_zoomPatches (β := β) h hw hρ) (hw.continuousOn_zoomTag h)
        (g.prodMk (ContinuousMap.const _ 0)) := by
  have hσ := h.isPatchedAround
  have hcrit := h.isRowCriticalFamily.critical
  have h0 : 1 - ((0 : unitInterval) : ℝ) = 1 := by simp
  refine Sites.labelled_congr_point _ _ _ _ _ _ (Equiv.refl _) (fun _ ↦ rfl) (fun i u s ↦ ?_) rfl
    (fun i u s hu ↦ ?_) (fun i u s hu ↦ ?_) fun i u s hu ↦ ?_
  · change (‖u‖ < ρ (g s) ∧ zoomTimes σ c k (u, g s, 1 - ((0 : unitInterval) : ℝ)) ∈ D.span (g s)) ↔
      ((u, g s) ∈ coordDomain σ c ∧ ‖u‖ < ρ (g s) ∧ (coordPoint σ c (u, g s)).2 ∈ D.span (g s))
    rw [h0]
    refine ⟨fun ⟨hu, hs⟩ ↦ ?_, fun ⟨hd, hu, hs⟩ ↦ ⟨hu, by rwa [hσ.zoomTimes_one hcrit hd]⟩⟩
    have hd : (u, g s) ∈ coordDomain σ c := by
      simpa using hw.smul_mem (r := 1) hu.le ⟨zero_le_one, le_rfl⟩
    exact ⟨hd, hu, by rwa [← hσ.zoomTimes_one hcrit hd]⟩
  · change inclLinear (n + 1) (2 * (n + 1 + 1)) (zoomPosition (n + 1) ((0 : unitInterval) : ℝ)
      (markPoint 0 u), zoomTimes σ c k (u, g s, 1 - ((0 : unitInterval) : ℝ))) = _
    rw [h0, hσ.zoomTimes_one hcrit (w := u) (s := g s) hu.1]
    refine ((inclLinear_zoomPosition_zero u _).trans ?_).trans
      (Sites.point_moved_one (squeezedPatches σ c ρ D β) _ i u (g s)).symm
    rw [show (i : ℕ) = 0 from Nat.lt_one_iff.1 i.2]
    rfl
  · change coordinateFrame σ (pointMap σ c) ((1 - ((0 : unitInterval) : ℝ)) • u, g s) = _
    rw [h0, one_smul]
    rfl
  · change coordinateTag σ (pointMap σ c) _ ((1 - ((0 : unitInterval) : ℝ)) • u, g s) = _
    rw [h0, one_smul]
    rfl

end CobordismGeneral.Generation
