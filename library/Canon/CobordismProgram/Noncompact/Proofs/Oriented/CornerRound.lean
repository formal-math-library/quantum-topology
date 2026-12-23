import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumAttached
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CornerRoundModel

/-!
# From the corner of a birth to the corner of a round disc

The moving models over the faces of the corner give a homotopy of maps into bordisms with minima.
It starts at the cap of the births of indices zero and one over a direction and ends at the corner
of the round disc: the paraboloid over the coordinates, framed by them, with label zero.

## Main definitions

* `CobordismProgram.Oriented.roundMap`: the homotopy along a path of directions.
* `CobordismProgram.Oriented.roundEnd`: its two ends.
* `CobordismProgram.Oriented.roundCorner`: the corner of the round disc.

## Main results

* `CobordismProgram.Oriented.roundEnd_zero`: the homotopy starts at the cap.
* `CobordismProgram.Oriented.roundEnd_one`: it ends at the corner of the round disc.
* `CobordismProgram.Oriented.roundCorner_app`: the values of that corner.
* `CobordismProgram.Oriented.isHomotopic_precomp_cornerCap_round`: restrictions along the two
  are homotopic.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism
open HigherCat CobordismLow
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Local (Index pairIndex pairCorner vertexMap part)
open CobordismLow.Opens (value)
open CobordismLow.Slices (Directions directionSimplices straight firstShare secondShare)
open CobordismLow.Sites (colour faceGrid foldTimes rotatedFrames intervalReading cornerCap
  directionPoint pairProfile)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Oriented

variable (γ : C(I, Directions)) {d d' : Index 2} {z : Index.mk 1 pairIndex ⟶ d}

/-- **The moving configurations over faces of faces** are the images of those over the faces. -/
theorem reindex_roundLabelled (hz : Local.face z ∈ pairCorner) (g : d ⟶ d') {a : SimplexCategory}
    (w : C(Canon.TopologicalSimplex a.len, I)) :
    (roundLabelled γ hz w).reindex (Bridge.toCanonGamma.map g.1).toFun
        (fun i ↦ (g.2.unop i).toOrderHom) (𝟙 a) =
      roundLabelled γ (pairCorner.lower (Local.face_comp_le z g) hz) w := by
  set hz' := pairCorner.lower (Local.face_comp_le z g) hz
  set φ := (Bridge.toCanonGamma.map g.1).toFun
  set θ := fun i ↦ (g.2.unop i).toOrderHom
  have hid : ∀ p : Point 2 a.len, (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) = p := fun p ↦
    Prod.ext rfl (by simp [Canon.TopologicalSimplex.map_id])
  have hI : (faceGrid roundGrid (z ≫ g)).grid w =
      ((faceGrid roundGrid z).grid w).reindex θ (𝟙 a) := funext fun r ↦ by
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    all_goals simp [IntervalGrid.reindex, IntervalFamily.reindex, MovingGrid.reindex,
      Canon.TopologicalSimplex.map_id]
    all_goals rfl
  refine (isPlaced_round γ hz').eq_labelled (tag := fun _ ↦ roundLabel γ) _ w hI.symm
    (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_
  · refine Iff.trans ?_ ((roundPatches (z ≫ g) γ).mem_piece_iff w _ p).symm
    show (timeParam p ∈ (((faceGrid roundGrid z).grid w).reindex θ (𝟙 a)).box ∧
      ∃ β', φ β' = some β ∧ (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈
        (roundPatches z γ).piece w fun i ↦ (colour z).toList.get i = β') ↔ _
    rw [← hI, hid]
    constructor
    · rintro ⟨hbox, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ := ((roundPatches z γ).mem_piece_iff w _ p).1 hp
      have hsome : colour (z ≫ g) = some β := by
        rw [Sites.colour_comp, (Sites.exists_get_toList_iff (colour z) β').1 ⟨i, hi⟩]
        exact hβ
      obtain ⟨i', hi'⟩ := (Sites.exists_get_toList_iff _ β).2 hsome
      refine ⟨i', u, hi', ?_, he⟩
      have := ((faceGrid roundGrid (z ≫ g)).mem_box_grid w).1 hbox
      rw [timeParam, ← he] at this
      exact this
    · rintro ⟨i', u, hi', hu, he⟩
      obtain ⟨β', hβ', hβ⟩ := Option.bind_eq_some_iff.1 ((Sites.colour_comp z g).symm.trans
        ((Sites.exists_get_toList_iff _ β).1 ⟨i', hi'⟩))
      obtain ⟨i, hi⟩ := (Sites.exists_get_toList_iff (colour z) β').2 hβ'
      refine ⟨((faceGrid roundGrid (z ≫ g)).mem_box_grid w).2 ?_, β', hβ,
        ((roundPatches z γ).mem_piece_iff w _ p).2
          ⟨i, u, hi, (faceGrid roundGrid z).span_reindex_subset θ _ hu, he⟩⟩
      rw [timeParam, ← he]
      exact hu
  · obtain ⟨i₀, u₀, hu₀, he₀⟩ := ((isPlaced_round γ hz).mem_total_family_iff w
      (Opens.basePoint (roundLabelled γ hz w) φ θ (𝟙 a) p).1).1
      (Opens.basePoint (roundLabelled γ hz w) φ θ (𝟙 a) p).2
    refine ((isPlaced_round γ hz).value_labelled (tag := fun _ ↦ roundLabel γ)
      (fun _ ↦ (roundLabel γ).continuous.continuousOn) w
      (Opens.basePoint (roundLabelled γ hz w) φ θ (𝟙 a) p) hu₀ he₀).trans ?_
    have hb : (Opens.basePoint (roundLabelled γ hz w) φ θ (𝟙 a) p).1 = p.1 := hid p.1
    rw [hb] at hu₀ he₀ ⊢
    obtain rfl : u₀ = u := spreadPoint_injective (congrArg Prod.fst
      (LeftInverse.injective projLinear_inclLinear (he₀.trans he.symm) :
        (roundPatches z γ).param i₀ (u₀, w p.1.2) =
          (roundPatches (z ≫ g) γ).param i (u, w p.1.2)) :)
    rfl

/-- The homotopy, among all labelled bordisms. -/
def roundFold : (part pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    Opens.fieldBord labelType where
  app d :=
    { app := fun l ↦ ↾fun y ↦
        (roundLabelled γ (z := (y.1.1 : Index.mk 1 pairIndex ⟶ d)) y.1.2 (intervalReading.read y.2)
          (a := l.unop) :)
      naturality := fun l l' f ↦ by
        ext y
        refine Eq.trans ?_ ((isPlaced_round γ (z := (y.1.1 : Index.mk 1 pairIndex ⟶ d))
          y.1.2).labelled_comp_map (tag := fun _ ↦ roundLabel γ)
            (fun _ ↦ (roundLabel γ).continuous.continuousOn) (intervalReading.read y.2) f.unop)
        exact congrArg (fun w ↦ roundLabelled γ (z := (y.1.1 : Index.mk 1 pairIndex ⟶ d)) y.1.2 w)
          (intervalReading.read_map f y.2) }
  naturality d d' g := by
    ext l y
    refine Eq.trans ?_ (Opens.fieldBord_map_apply g _).symm
    exact (reindex_roundLabelled γ (z := (y.1.1 : Index.mk 1 pairIndex ⟶ d)) y.1.2 g _).symm

/-- **The homotopy**, through bordisms with minima. -/
def roundMap : (part pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    minimumSub.toDiagram :=
  Local.Sub.lift (roundFold γ) minimumSub fun y ↦
    hasCriticalPointsIn_round γ y.1.2 (intervalReading.read y.2)

/-- The two ends of the homotopy. -/
def roundEnd (t : Fin 2) : (part pairCorner).toDiagram ⟶ minimumSub.toDiagram :=
  Local.insertParam _ (SSet.stdSimplex.obj₀Equiv.symm t : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ roundMap γ

/-- The time of an end. -/
theorem read_vertex (t : Fin 2) (l : SimplexCategoryᵒᵖ) :
    intervalReading.read ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm t)) = ContinuousMap.const _ (if t = 0 then 0 else 1 : I) := by
  rw [intervalReading.read_map]
  refine ContinuousMap.ext fun _ ↦ Subtype.ext ((edgeParam_const (L := op ⦋0⦌) t _).trans ?_)
  fin_cases t <;> simp

/-- **The homotopy starts at the cap.** -/
theorem roundEnd_zero {s : directionSimplices _⦋0⦌} (hγ : γ 0 = directionPoint s) :
    roundEnd γ 0 = cornerCap s := by
  refine (cancel_mono minimumSub.ι).1 (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  have hy := (Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le)) y.2
  show roundLabelled γ (z := (y.1 : Index.mk 1 pairIndex ⟶ d)) y.2 (intervalReading.read
      ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm 0))) =
    (rotatedFrames.isFoldModel_pair (y.1 : Index.mk 1 pairIndex ⟶ d) hy).labelled
      rotatedFrames.labelAt.continuous.continuousOn
      ((Sites.stdReading Directions).read
        (directionSimplices.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s))
  rw [read_vertex, (Sites.stdReading Directions).read_map, Sites.read_eq_directionPoint]
  have hs : firstShare 0 = 0 ∧ secondShare 0 = 0 := by norm_num [firstShare, secondShare]
  have hμ : ∀ X, roundProfile (X, 0) = pairProfile 0 X := fun X ↦ by simp [roundProfile, hs.1]
  have hg : ∀ r : Fin 2, (faceGrid roundGrid (y.1 : Index.mk 1 pairIndex ⟶ d)).grid
      (ContinuousMap.const (Canon.TopologicalSimplex l.unop.len) 0) r =
        (faceGrid (Sites.pairGrid Directions) (y.1 : Index.mk 1 pairIndex ⟶ d)).grid
          (ContinuousMap.const _ (directionPoint s)) r := fun r ↦ by
    refine IntervalFamily.ext (funext fun j ↦ funext fun _ ↦ ?_)
      (funext fun j ↦ funext fun _ ↦ ?_)
    · show roundLo 0 r (vertexMap (y.1 : Index.mk 1 pairIndex ⟶ d) r j) = _
      fin_cases r <;>
        norm_num [roundLo, roundTop, hs.1, hs.2, Sites.pairGrid, Sites.Exchange.boxGrid] <;> rfl
    · show roundHi 0 r (vertexMap (y.1 : Index.mk 1 pairIndex ⟶ d) r j) = _
      fin_cases r <;>
        norm_num [roundHi, roundTop, hs.1, hs.2, Sites.pairGrid, Sites.Exchange.boxGrid] <;> rfl
  have ht : ∀ u, foldTimes 1 roundProfile (u, (0 : I)) =
      foldTimes 1 (fun q : ℝ × Directions ↦ pairProfile 0 q.1) (u, directionPoint s) := fun u ↦ by
    simp [foldTimes, hμ]
  have hspan := fun q ↦ Set.ext_iff.1 (Set.ext fun t ↦ by
    rw [← MovingGrid.mem_box_grid (q := (t, q)), ← MovingGrid.mem_box_grid (q := (t, q)),
      funext hg] : (faceGrid roundGrid (y.1 : Index.mk 1 pairIndex ⟶ d)).span
        (ContinuousMap.const (Canon.TopologicalSimplex l.unop.len) 0 q) =
      (faceGrid (Sites.pairGrid Directions) (y.1 : Index.mk 1 pairIndex ⟶ d)).span
        (ContinuousMap.const _ (directionPoint s) q))
  refine (isPlaced_round γ (z := (y.1 : Index.mk 1 pairIndex ⟶ d)) y.2).labelled_congr_point
    (fun _ ↦ (roundLabel γ).continuous.continuousOn) _
    (rotatedFrames.isFoldModel_pair (y.1 : Index.mk 1 pairIndex ⟶ d) hy).isPlaced
    (fun _ ↦ rotatedFrames.labelAt.continuous.continuousOn) _ (Equiv.refl _) (fun _ ↦ rfl)
    (fun _ u q ↦ ?_) (funext hg) (fun _ u _ _ ↦ ?_) (fun _ u _ _ ↦ ?_) fun _ u _ _ ↦ ?_
  · show foldTimes 1 (fun q : ℝ × Directions ↦ pairProfile 0 q.1) (u, directionPoint s) ∈
        (faceGrid (Sites.pairGrid Directions) (y.1 : Index.mk 1 pairIndex ⟶ d)).span
          (directionPoint s) ↔
      foldTimes 1 roundProfile (u, (0 : I)) ∈
        (faceGrid roundGrid (y.1 : Index.mk 1 pairIndex ⟶ d)).span (0 : I)
    rw [ht u]
    exact (hspan q _).symm
  · show inclLinear 2 3 (_, foldTimes 1 _ (u, directionPoint s)) =
      inclLinear 2 3 (spreadPoint (u, (0 : I)), foldTimes 1 roundProfile (u, (0 : I)))
    rw [ht u, spreadPoint_zero]
  · show rotatedFrames.frame (directionPoint s) = rotatedFrames.frame (γ 0)
    rw [hγ]
  · show rotatedFrames.label (directionPoint s) =
      (1 - ((0 : I) : ℝ)) • rotatedFrames.label (γ 0)
    simp [hγ]

/-- **The corner of the round disc.** -/
def roundCorner : (part pairCorner).toDiagram ⟶ minimumSub.toDiagram :=
  roundEnd (ContinuousMap.const I straight) 1

/-- **A homotopy turning to the standard vector ends at the corner of the round disc.** -/
theorem roundEnd_one (hγ : γ 1 = straight) : roundEnd γ 1 = roundCorner := by
  refine (cancel_mono minimumSub.ι).1 (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  show roundLabelled γ (z := (y.1 : Index.mk 1 pairIndex ⟶ d)) y.2 (intervalReading.read
      ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm 1))) =
    roundLabelled (ContinuousMap.const I straight) (z := (y.1 : Index.mk 1 pairIndex ⟶ d)) y.2
      (intervalReading.read ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm 1)))
  rw [read_vertex]
  refine (isPlaced_round γ (z := (y.1 : Index.mk 1 pairIndex ⟶ d)) y.2).labelled_congr_point _ _
    (isPlaced_round (ContinuousMap.const I straight) y.2) _ _ (Equiv.refl _) (fun _ ↦ rfl)
    (fun _ _ _ ↦ Iff.rfl) rfl (fun _ _ _ _ ↦ rfl) (fun _ u _ _ ↦ ?_) fun _ u _ _ ↦ ?_
  · show rotatedFrames.frame straight = rotatedFrames.frame (γ 1)
    rw [hγ]
  · show ((1 : ℝ) - 1) • rotatedFrames.label straight = ((1 : ℝ) - 1) • rotatedFrames.label (γ 1)
    rw [hγ]

/-- **The cap and the corner of the round disc give homotopic restrictions**, also after a map
out of the bordisms with minima. -/
theorem isHomotopic_precomp_cornerCap_round (s : directionSimplices _⦋0⦌) {F : Local.Diagram 2}
    (u : minimumSub.toDiagram ⟶ F) (G : Local.Diagram 2) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (cornerCap s ≫ u) G)
      (Canon.mapSpace.precomp (roundCorner ≫ u) G) := by
  obtain ⟨γ, h₀, h₁⟩ : ∃ γ : C(I, Directions), γ 0 = directionPoint s ∧ γ 1 = straight :=
    let P := (Slices.joined_straight (directionPoint s)).somePath
    ⟨P.toContinuousMap, P.source, P.target⟩
  refine .of_homotopy _
    (Canon.mapSpace.ι₀_precompHomotopy (H := roundMap γ ≫ u) (fun d ↦ ?_) G)
    (Canon.mapSpace.ι₁_precompHomotopy (H := roundMap γ ≫ u) (fun d ↦ ?_) G)
  · rw [← roundEnd_zero γ h₀]
    rfl
  · rw [← roundEnd_one γ h₁]
    rfl

/-- **The values of the corner of the round disc**: the configurations at time one. -/
theorem roundCorner_app {l : SimplexCategoryᵒᵖ} (y : ((part pairCorner).toDiagram.obj d).obj l) :
    ((roundCorner.app d).app l y).1 =
      roundLabelled (ContinuousMap.const I straight) (z := (y.1 : Index.mk 1 pairIndex ⟶ d)) y.2
        (ContinuousMap.const (Canon.TopologicalSimplex l.unop.len) 1) := by
  show roundLabelled _ (z := (y.1 : Index.mk 1 pairIndex ⟶ d)) y.2 (intervalReading.read
    ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 1))) = _
  rw [read_vertex]
  rfl

/-- At time one the times are a coordinate and the square of the distance from the centre. -/
theorem foldTimes_roundProfile_one (u : Fin 2 → ℝ) :
    foldTimes 1 roundProfile (u, (1 : I)) = ![u 0, u 0 ^ 2 + u 1 ^ 2] := by
  have h : firstShare (1 : I) = 1 := by norm_num [firstShare]
  simp [foldTimes, roundProfile, h]

/-- At time one the positions are the coordinates. -/
theorem spreadPoint_one (u : Fin 2 → ℝ) : spreadPoint (u, (1 : I)) = Fin.cons 0 u := by
  simp [spreadPoint, spread]

/-- At time one, turned to the standard vector, the frame is that of the coordinates. -/
theorem roundFrame_one (hγ : γ 1 = straight) (u : Fin 2 → ℝ) (j : Fin 2) :
    roundFrame γ (u, (1 : I)) j = Pi.single j 1 := by
  show rotatedFrames.frame (γ 1) j = _
  rw [hγ]
  funext i
  fin_cases j <;> fin_cases i <;> simp [rotatedFrames, straight]

/-- At time one the label is zero. -/
theorem roundLabel_one (u : Fin 2 → ℝ) : roundLabel γ (u, (1 : I)) = 0 := by
  simp [roundLabel]

/-- At time one the intervals are those of a disc of radius two with a middle interval. -/
theorem roundGrid_one :
    roundLo 1 0 = (![-6, -4, -1 / 2, 2] : Fin 4 → ℝ) ∧
      roundHi 1 0 = (![-5, -2, -1 / 4, 4] : Fin 4 → ℝ) ∧
      roundLo 1 1 = (![-4, 2, 5] : Fin 3 → ℝ) ∧ roundHi 1 1 = (![-2, 4, 6] : Fin 3 → ℝ) := by
  have h : firstShare (1 : I) = 1 ∧ secondShare (1 : I) = 1 := by
    norm_num [firstShare, secondShare]
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_, funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · fin_cases j <;> norm_num [roundLo, h.2]
  · fin_cases j <;> norm_num [roundHi, h.2]
  · fin_cases j <;> norm_num [roundLo, roundTop, h.1, h.2]
  · fin_cases j <;> norm_num [roundHi, roundTop, h.1, h.2]

end CobordismProgram.Oriented

end
