/-
The lines of a cut level with any colour.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutPoints

/-!
# The cut levels with any colour

The planar surface of a level cut at the two ends of a slab takes every colour of the level, and
the coloured cut levels give lines with four values whose long face is the coloured level.  Their
images without colours do not depend on the colour, and a face sees only the colour on the strip
of the plane over which it lies; the constant colour is that of the surfaces of one colour.  These
are the surfaces of the colours that do not contract a meridian, whose slices carry the loops of
the meridian.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.exists_colourCuts`: **the cut colours.**
* `FusionFieldTheory.Handles.Tower.LevelChains.exists_colourLines`: **their lines.**
-/

open Bundle Set CategoryTheory MonoidalCategory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge
open Surface.StandardModel (centre radius)
open scoped Manifold

noncomputable section

namespace FusionFieldTheory.Handles.Tower.LevelChains

open CosliceTwo Stabilise

variable {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {M : SlabMargins σ lam c η}
  {B : Type} [TopologicalSpace B]

/-- The colours of a level continuous on its points. -/
abbrev LevelColour (T : LevelChains φ φ' hΦ M) (B : Type) [TopologicalSpace B] (l : Fin (g + 1)) :=
  {C : TotalInf 2 0 → B //
    ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 β))}

/-- The abscissae of the points over which the face `d` of a level cut at the slab of `i` lies. -/
def cutStrip (T : LevelChains φ φ' hΦ M) (i : Fin g) {e : SimplexCategory} (d : e ⟶ ⦋3⦌) :
    Set ℝ :=
  {x | (1 ≤ d.toOrderHom 0 → centre g i - halfWidth g - T.ε < x) ∧
    (2 ≤ d.toOrderHom 0 → centre g i + halfWidth g - T.ε < x) ∧ d.toOrderHom 0 ≠ 3 ∧
    (d.toOrderHom (Fin.last _) ≤ 1 → x < centre g i - halfWidth g + T.ε) ∧
    (d.toOrderHom (Fin.last _) ≤ 2 → x < centre g i + halfWidth g + T.ε) ∧
    d.toOrderHom (Fin.last _) ≠ 0}

/-- **The cut levels with any colour.** See the module's doc. -/
theorem exists_colourCuts (T : LevelChains φ φ' hΦ M) (l : Fin (g + 1)) (i : Fin g) :
    ∃ q : T.LevelColour B l → (lengthCells (colouredPlanar E B) ⦋3⦌) _⦋0⦌,
      (∀ C, closedCells.HasUnitFaces 1 (n := 1) (colouredPlanar E B) (lineLevel ⦋3⦌) (q C)) ∧
      (∀ C, (((colouredPlanar E B).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom cutEdge)).op).app (op ⦋0⦌) (q C) =
        StableStrTuple.colour (T.p l) C.1 C.2) ∧
      (∃ r, ∀ C, (((planarForget E B).app (1 : ℕ)).app
        (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) (q C) = r) ∧
      (∀ (b₀ : B) {e : SimplexCategory} (d : e ⟶ ⦋3⦌), ∃ t,
        (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
            (op ⦋0⦌) (q ⟨fun _ => b₀, fun _ => continuousOn_const⟩) =
          (((PBordStrGamma.oneColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2).app (1 : ℕ)).app
            (op (loopIndex 1 (n := 1) (lineLevel e)))).app (op ⦋0⦌) t) ∧
      ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (C C' : T.LevelColour B l),
        (∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 0),
          (planePoint y).re ∈ T.cutStrip i d → C.1 y = C'.1 y) →
        (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
            (op ⦋0⦌) (q C) =
          (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
            (op ⦋0⦌) (q C') := by
  obtain ⟨q, -, ⟨_, hab, h₀, h₁, hI⟩, hG, hlong, hav, -, -⟩ := T.exists_slabCut l i
  have hC : ∀ (C : T.LevelColour B l) β,
      ContinuousOn C.1 (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 β)) := fun C β => by
    rw [hG]
    exact C.2 β
  refine ⟨fun C => StableStrTuple.colour q C.1 (hC C),
    fun C => hasUnitFaces_of_avoids (k := 1) (m := 1) fun y hy => hav y ?_, fun C => ?_,
    ⟨q, fun C => StableStrTuple.forgetColour_colour q _ (hC C)⟩,
    fun b₀ e d => ⟨(((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
        (op ⦋0⦌) q, StableStrTuple.reindex_colour _ q _ (hC _)⟩, fun {e} d C C' hd => ?_⟩
  · exact (GraphInf.support_image_colour _ _).le hy
  · refine (StableStrTuple.reindex_colour _ q _ (hC C)).trans ?_
    have key : ∀ (r : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
        (_ : r = T.p l) hr,
        StableStrTuple.colour r C.1 hr = StableStrTuple.colour (T.p l) C.1 C.2 := by
      rintro r rfl hr
      rfl
    exact key _ hlong _
  refine (StableStrTuple.reindex_colour _ q _ (hC C)).trans (Eq.trans
    (StableStrTuple.colour_congr _ _ _ fun β y hy => ?_)
    (StableStrTuple.reindex_colour _ q _ (hC C')).symm)
  obtain ⟨z, ⟨hz, hbox⟩, rfl⟩ := hy
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [hG] at hz
  have hs : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 0) := ⟨z, hz, rfl⟩
  obtain ⟨w, hw⟩ := (T.support l).le hs
  obtain ⟨hlo, hhi⟩ := hbox 1
  rw [hI] at hlo hhi
  have hb₀ := (T.between l w 1).1
  have hb₁ := (T.between l w 1).2
  have he : (z.1.1.2.1 : Fin 2 → ℝ) 1 = (planeCoords (T.Ψ l w)).2 1 :=
    congrArg (fun t : TotalInf 2 0 => t.2.1 1) hw.symm
  rw [← he] at hb₀ hb₁
  have hv : z.1.1.2.2 = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero _
  rw [← hv] at hb₀ hb₁
  have lo : ∃ A₀ A₁ : ℝ, ![A₀, centre g i - halfWidth g - T.ε, centre g i + halfWidth g - T.ε, A₁]
      (d.toOrderHom 0) < (planePoint z.1.1).re ∧ (planePoint z.1.1).re ≤ A₁ := by
    exact ⟨_, _, hlo, hb₁.le⟩
  have hi' : ∃ B₀ B₁ : ℝ, (planePoint z.1.1).re < ![B₀, centre g i - halfWidth g + T.ε,
      centre g i + halfWidth g + T.ε, B₁] (d.toOrderHom (Fin.last _)) ∧
      B₀ ≤ (planePoint z.1.1).re := by
    exact ⟨_, _, hhi, hb₀.le⟩
  obtain ⟨A₀, A₁, hlo, hA₁⟩ := lo
  obtain ⟨B₀, B₁, hhi, hB₀⟩ := hi'
  refine hd _ hs ?_
  have hε := T.pos
  have hw₀ : 0 ≤ halfWidth g := (halfWidth_pos i).le
  change (_ → _) ∧ (_ → _) ∧ _ ∧ (_ → _) ∧ (_ → _) ∧ _
  revert hlo hhi
  generalize d.toOrderHom 0 = v
  generalize d.toOrderHom (Fin.last _) = v'
  intro hlo hhi
  fin_cases v <;> fin_cases v' <;> simp at hlo hhi ⊢ <;>
    (repeat' apply And.intro) <;> linarith

/-- **The lines of the cut levels with any colour.** See the module's doc. -/
theorem exists_colourLines (T : LevelChains φ φ' hΦ M)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (α : colouredPlanar E B ⟶ A)
    (l : Fin (g + 1)) (i : Fin g) :
    ∃ ξ : T.LevelColour B l → ((lineDiagram (gammaUnit A)).obj (op ⦋3⦌)) _⦋0⦌,
      (∀ C, ∃ h, ((lineDiagram (gammaUnit A)).map cutEdge.op).app (op ⦋0⦌) (ξ C) =
        lineCell A (((α.app (1 : ℕ)).app (op (loopIndex 2 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
          (StableStrTuple.colour (T.p l) C.1 C.2)) h) ∧
      (∀ {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (β : A ⟶ A')
          (β₀ : planar E ⟶ A'), α ≫ β = planarForget E B ≫ β₀ →
        ∀ C C' : T.LevelColour B l, ((lineDiagramMap (u := gammaUnit A) (u' := gammaUnit A')
          (β.app ((0 : ℕ) : SegalGamma)) (β.app ((1 : ℕ) : SegalGamma))
          (β.naturality _)).app (op ⦋3⦌)).app (op ⦋0⦌) (ξ C) =
          ((lineDiagramMap (u := gammaUnit A) (u' := gammaUnit A')
          (β.app ((0 : ℕ) : SegalGamma)) (β.app ((1 : ℕ) : SegalGamma))
          (β.naturality _)).app (op ⦋3⦌)).app (op ⦋0⦌) (ξ C')) ∧
      (∀ (b₀ : B) {σ₀ : planar E ⟶ A},
        PBordStrGamma.oneColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2 ≫ α = σ₀ →
        ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌), ∃ t,
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌)
              (ξ ⟨fun _ => b₀, fun _ => continuousOn_const⟩) =
            ((lineDiagramMap (u := gammaUnit (planar E)) (u' := gammaUnit A)
              (σ₀.app ((0 : ℕ) : SegalGamma)) (σ₀.app ((1 : ℕ) : SegalGamma))
              (σ₀.naturality _)).app (op e)).app (op ⦋0⦌) t) ∧
      ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (C C' : T.LevelColour B l),
        (∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 0),
          (planePoint y).re ∈ T.cutStrip i d → C.1 y = C'.1 y) →
        ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ C) =
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ C') := by
  obtain ⟨q, hq, hlong, ⟨r₃, hr₃⟩, hone, hparts⟩ := T.exists_colourCuts (B := B) l i
  let q' : T.LevelColour B l → (lengthCells A ⦋3⦌) _⦋0⦌ := fun C =>
    ((α.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) (q C)
  have hmap : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) C,
      (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) (q' C)) =
        ((α.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel e)))).app (op ⦋0⦌)
          ((((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
            (op ⦋0⦌) (q C)) := fun d C =>
    (congrArg (fun t => t.app (op ⦋0⦌) (q C))
      ((α.app (1 : ℕ)).naturality (loopIndexMap 1 (n := 1) (lineHom d)).op)).symm
  have hu : ∀ C, closedCells.HasUnitFaces 1 (n := 1) A (lineLevel ⦋3⦌) (q' C) :=
    fun C => closedCells.HasUnitFaces.app (k := 1) (n := 1) α (hq C)
  have hu' : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) C, closedCells.HasUnitFaces 1 (n := 1) A
      (lineLevel e)
      (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) (q' C)) :=
    fun d C => (hu C).map_loopIndexMap _
  have hlc : ∀ {e : SimplexCategory} (x y : (lengthCells A e) _⦋0⦌) hx hy, x = y →
      lineCell A x hx = lineCell A y hy := by
    rintro e x y hx hy rfl
    rfl
  refine ⟨fun C => lineCell A (q' C) (hu C), fun C => ?_, fun {A'} β β₀ hβ C₁ C₂ => ?_,
    fun b₀ {σ₀} hσ {e} d => ?_, fun {e} d C C' hd => ?_⟩
  · have hx := (hmap cutEdge C).trans (congrArg _ (hlong C))
    exact ⟨hx ▸ hu' cutEdge C,
      (map_lineCell cutEdge _ _ (hu' cutEdge C)).trans (hlc _ _ _ _ hx)⟩
  · let r' := ((β₀.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) r₃
    have he : ∀ C, ((β.app (1 : ℕ)).app
        (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) (q' C) = r' := fun C =>
      (congrArg (fun t : colouredPlanar E B ⟶ A' => ((t.app (1 : ℕ)).app
        (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) (q C)) hβ).trans
          (congrArg _ (hr₃ C))
    have hr' : closedCells.HasUnitFaces 1 (n := 1) A' (lineLevel ⦋3⦌) r' := by
      have h := closedCells.HasUnitFaces.app (k := 1) (n := 1) β (hu C₁)
      rwa [he] at h
    exact (relHomMap_app_lineCell β _ _ (he C₁) hr').trans
      (relHomMap_app_lineCell β _ _ (he C₂) hr').symm
  · obtain ⟨t, ht⟩ := hone b₀ d
    let C₀ : T.LevelColour B l := ⟨fun _ => b₀, fun _ => continuousOn_const⟩
    have ht' : closedCells.HasUnitFaces 1 (n := 1) (planar E) (lineLevel e) t := by
      have h := closedCells.HasUnitFaces.app (k := 1) (n := 1) (planarForget E B)
        ((hq C₀).map_loopIndexMap (lineHom d))
      rw [ht] at h
      exact (congrArg (fun r => closedCells.HasUnitFaces 1 (n := 1) (planar E) (lineLevel e) r)
        (congrArg (fun s : planar E ⟶ planar E => ((s.app (1 : ℕ)).app _).app (op ⦋0⦌) t)
          (PBordStrGamma.oneColour_comp_forgetColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2))).mp h
    subst hσ
    refine ⟨lineCell (planar E) t ht', (map_lineCell d _ _ (hu' d C₀)).trans
      (relHomMap_app_lineCell _ t ht' ?_ _).symm⟩
    exact ((hmap d C₀).trans (congrArg _ ht)).symm
  · exact (map_lineCell d _ _ (hu' d C)).trans ((hlc _ _ _ _ ((hmap d C).trans
      ((congrArg _ (hparts d C C' hd)).trans (hmap d C').symm))).trans
        (map_lineCell d _ _ (hu' d C')).symm)

end FusionFieldTheory.Handles.Tower.LevelChains
