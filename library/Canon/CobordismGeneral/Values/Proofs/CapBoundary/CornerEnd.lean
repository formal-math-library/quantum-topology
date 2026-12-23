import Canon.CobordismGeneral.Values.Proofs.CapBoundary.RoundPositions
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedCorner

/-!
# The round cap with coordinate positions is the sheared cap at the first stage

At the first stage the moving cap is the paraboloid with the coordinates as positions, so sheared
it has the times of the round cap, over the same intervals.  Hence the pairs form of the standard
cap passes along the path of sheared caps to its end.

## Main results

* `CobordismGeneral.Values.positionFamily_roundEnd_eq_lift`: the families agree.
* `CobordismGeneral.Values.coordinateCap_eq`: the caps agree.
* `CobordismGeneral.Values.IsPairsForm.to_shearedCap`: **pairs with the standard cap are pairs
  with the sheared cap.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Matrix HigherCat Canon
  Canon.Bordism
open CobordismLow
open CobordismLow.Local (Index part part_mono Sub Sub.homOfLE insertParam vertexMap)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Slices (regularSub)
open CobordismLow.Sites (intervalReading)
open CobordismGeneral.Generation
open CobordismGeneral.Assembly (IsCornerPairsForm)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

/-- The shear of the coordinates is the shear of the ambient space. -/
theorem inclLinear_liftChart {n N : ℕ} (r : Fin n) (hN : 0 < N) (c : ℝ)
    (q : (Fin N → ℝ) × (Fin n → ℝ)) :
    inclLinear n N (liftChart r hN c q) = liftTime r c (inclLinear n N q) := by
  refine Prod.ext ?_ ?_
  · funext i
    by_cases h : i < N <;> simp [liftChart_apply, inclLinear, h]
  · simp [liftChart_apply, liftTime_snd, inclLinear, hN]

variable {j : ℕ}

/-- At weight zero a point of the model is the sheared point of the cap at stage zero. -/
theorem param_roundEnd_eq {w : C(I, I)} {t u : I} (hw : (w t : ℝ) = 0) (hu : (u : ℝ) = 0)
    (v : Coord (j + 2)) :
    ((blendPosition (w t : ℝ) v, profileTimes (timedRows (roundEndFraming j))
        (foldProfile j roundEndProfile) (modelForm (roundEndFraming j) 0) (v, t)) :
      (Fin (j + 1 + 1 + 1) → ℝ) × (Fin (j + 1 + 1) → ℝ)) =
      ((lastZero (j + 2)).prodMap (ContinuousLinearMap.id ℝ (Fin (j + 2) → ℝ)))
        (liftChart (cutDir j) (Nat.succ_pos _) (1 / 2)
          ((capPatches (j + 1)).param (0 : Fin 1) (v, u))) := by
  rw [hw, blendPosition_zero, profileTimes_roundEnd]
  have hp : capPosition (n := j + 1) (v, u) = v := by
    simp [capPosition, capScale, hu]
  refine Prod.ext ?_ (funext fun r ↦ ?_)
  · simp [liftChart_apply, hp]
  · induction r using Fin.lastCases with
    | last =>
      simp [liftChart_apply, hp, capTimes, capHeight, squareSum, hu]
    | cast r =>
      induction r using Fin.lastCases with
      | last => simp [liftChart_apply, hp, capTimes]; ring
      | cast r =>
        simp [liftChart_apply, hp, capTimes]

variable {m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory}

/-- The points of a face of the moving cap. -/
theorem mem_part_capMember_reindex (g : C(Canon.TopologicalSimplex a.len, I))
    (φ : Fin 1 → Option (Fin m)) (γ : ∀ r, Fin (k r + 1) →o Fin (boxLen (j + 1) r + 1))
    (β : Fin m) (p : Point (j + 2) a.len) :
    p ∈ ((capMember (n := j + 1) g).reindex φ γ (𝟙 a)).family.part β ↔
      timeParam p ∈ ((capMember (n := j + 1) g).reindex φ γ (𝟙 a)).family.intervals.box ∧
        φ 0 = some β ∧ ∃ u, (u, g p.2) ∈ (capPatches (j + 1)).dom (0 : Fin 1) ∧
          (capPatches (j + 1)).point (0 : Fin 1) (u, g p.2) = p.1 := by
  change (timeParam p ∈ _ ∧ ∃ β', φ β' = some β ∧
    (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈
      (capPatches (j + 1)).piece g fun i ↦ (capPatches (j + 1)).label i = β') ↔ _
  rw [show Canon.TopologicalSimplex.map (𝟙 a) p.2 = p.2 by simp [Canon.TopologicalSimplex.map_id]]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨β', hβ, hq⟩
    obtain ⟨i, u, -, hu, he⟩ := ((capPatches (j + 1)).mem_piece_iff g _ _).1 hq
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : β' = 0 := Subsingleton.elim _ _
    exact ⟨hβ, u, hu, he⟩
  · rintro ⟨hβ, u, hu, he⟩
    exact ⟨0, hβ, ((capPatches (j + 1)).mem_piece_iff g _ _).2 ⟨(0 : Fin 1), u, rfl, hu, he⟩⟩

/-- The value of a face of the moving cap. -/
theorem value_capMember_reindex (g : C(Canon.TopologicalSimplex a.len, I))
    (φ : Fin 1 → Option (Fin m)) (γ : ∀ r, Fin (k r + 1) →o Fin (boxLen (j + 1) r + 1))
    (p : ((capMember (n := j + 1) g).reindex φ γ (𝟙 a)).family.total) {u : Fin (j + 2) → ℝ}
    (hu : (u, g p.1.2) ∈ (capPatches (j + 1)).dom (0 : Fin 1))
    (he : (capPatches (j + 1)).point (0 : Fin 1) (u, g p.1.2) = p.1.1) :
    value ((capMember (n := j + 1) g).reindex φ γ (𝟙 a)) p = capFrame (u, g p.1.2) := by
  have e : Canon.TopologicalSimplex.map (𝟙 a) p.1.2 = p.1.2 := by
    simp [Canon.TopologicalSimplex.map_id]
  refine (value_patchField (isPlaced_cap (j + 1)) _ _ g (CobordismLow.Opens.basePoint
    (capMember (n := j + 1) g) φ γ (𝟙 a) p) (i := (0 : Fin 1)) (u := u) ?_ ?_).trans ?_
  · change (u, g (Canon.TopologicalSimplex.map (𝟙 a) p.1.2)) ∈ _
    rw [e]; exact hu
  · change (capPatches (j + 1)).point (0 : Fin 1)
      (u, g (Canon.TopologicalSimplex.map (𝟙 a) p.1.2)) = _
    rw [e]; exact he
  · change capFrame (u, g (Canon.TopologicalSimplex.map (𝟙 a) p.1.2)) = _
    rw [e]

/-- A time in the intervals of a face of the moving cap is in the domain of the cap. -/
theorem mem_dom_of_mem_box (g : C(Canon.TopologicalSimplex a.len, I)) (φ : Fin 1 → Option (Fin m))
    (γ : ∀ r, Fin (k r + 1) →o Fin (boxLen (j + 1) r + 1)) {u : Fin (j + 2) → ℝ}
    {s : Canon.TopologicalSimplex a.len}
    (hb : timeParam ((((capPatches (j + 1)).point (0 : Fin 1) (u, g s)), s) : Point (j + 2) a.len) ∈
      ((capMember (n := j + 1) g).reindex φ γ (𝟙 a)).family.intervals.box) :
    (u, g s) ∈ (capPatches (j + 1)).dom (0 : Fin 1) := by
  have h₁ := ((capGrid (j + 1)).mem_box_grid g).1
    (((capGrid (j + 1)).grid g).mapsTo_box_reindex γ (𝟙 a) hb)
  change capTimes (u, g s) ∈ (capGrid (j + 1)).span (g (Canon.TopologicalSimplex.map (𝟙 a) s))
    at h₁
  rw [show Canon.TopologicalSimplex.map (𝟙 a) s = s by simp [Canon.TopologicalSimplex.map_id]]
    at h₁
  exact (capTimes_mem_span_iff (u, g s)).1 h₁

variable {k' : Fin (j + 2) → ℕ} {D : MovingGrid I k'}
  {o : Option (Fin m)} {R : ℝ}
  (h : IsProfileModel D (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
    (modelForm (roundEndFraming j) 0) (standardFrame (j + 1) I) o)
  (hR : ∀ q, profileTimes (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
    (modelForm (roundEndFraming j) 0) q ∈ D.span q.2 → ‖q.1‖ ≤ R)
  {w : C(I, I)} {gI gc : C(Canon.TopologicalSimplex a.len, I)}

/-- The model at weight zero is the sheared cap at stage zero. -/
theorem positionFamily_roundEnd_eq_lift (hw : ∀ s, (w (gI s) : ℝ) = 0)
    (hg : ∀ s, (gc s : ℝ) = 0) {φ : Fin 1 → Option (Fin m)} (hφ : φ 0 = o)
    (γ : ∀ r, Fin (k r + 1) →o Fin (boxLen (j + 1) r + 1))
    (c : C(Canon.TopologicalSimplex a.len, ℝ)) (hc : ∀ s, c s = 1 / 2)
    (hl : IsLiftable (cutDir j) ((capMember (n := j + 1) gc).reindex φ γ (𝟙 a)).family
      (D.grid gI) c) :
    positionFamily h hR w gI =
      liftStructured ((capMember (n := j + 1) gc).reindex φ γ (𝟙 a)) hl := by
  have hpt : ∀ i u s, (positionPatches (timedRows (roundEndFraming j))
      (foldProfile j roundEndProfile) (modelForm (roundEndFraming j) 0) D o w).point i (u, gI s) =
      liftTime (cutDir j) (1 / 2) ((capPatches (j + 1)).point (0 : Fin 1) (u, gc s)) :=
    fun i u s ↦ by
    change inclLinear _ _ (blendPosition _ u, _) = _
    rw [param_roundEnd_eq (hw s) (hg s) u]
    exact (inclLinear_lastZero _ _).trans (inclLinear_liftChart _ _ _ _)
  have hback : ∀ (i) (u : Fin (j + 2) → ℝ) (p : Point (j + 2) a.len),
      (positionPatches (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
        (modelForm (roundEndFraming j) 0) D o w).point i (u, gI p.2) = p.1 →
      liftPoint (cutDir j) (-c) p = ((capPatches (j + 1)).point (0 : Fin 1) (u, gc p.2), p.2) :=
    fun i u p he ↦ Prod.ext (by
      change liftTime _ (-c p.2) p.1 = _
      rw [hc, ← he, hpt, liftTime_neg]) rfl
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · change p ∈ (positionPatches (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
        (modelForm (roundEndFraming j) 0) D o w).piece gI (fun i ↦ o.toList.get i = β) ↔
      liftPoint (cutDir j) (-c) p ∈
        ((capMember (n := j + 1) gc).reindex φ γ (𝟙 a)).family.part β ∧
          timeParam p ∈ (D.grid gI).box
    rw [Patches.mem_piece_iff, mem_part_capMember_reindex]
    constructor
    · rintro ⟨i, u, hi, hu, he⟩
      have hb : timeParam p ∈ (D.grid gI).box := by
        rw [timeParam, ← he]
        exact (D.mem_box_grid gI).2 hu
      have hq := hback i u p he
      have hb₀ : timeParam (liftPoint (cutDir j) (-c) p) ∈
          ((capMember (n := j + 1) gc).reindex φ γ (𝟙 a)).family.intervals.box := by
        have e : timeParam (liftPoint (cutDir j) (-c) p) =
            (Function.update p.1.2 (cutDir j) 0, p.2) := by
          refine Prod.ext (funext fun r ↦ ?_) rfl
          change (liftPoint (cutDir j) (-c) p).1.2 r = Function.update p.1.2 (cutDir j) 0 r
          rcases eq_or_ne r (cutDir j) with rfl | hr
          · rw [Function.update_self, hq]
            exact capTimes_castSucc (u, gc p.2) _
          · rw [Function.update_of_ne hr]
            exact liftTime_snd_of_ne _ _ _ hr
        rw [e]
        have hm := hl.update_mem_box _ hb
        simp only [timeParam] at hm
        exact hm
      exact ⟨⟨hb₀, hφ.trans ((CobordismLow.Sites.exists_get_toList_iff o β).1 ⟨i, hi⟩), u,
        mem_dom_of_mem_box gc φ γ (hq ▸ hb₀), (congrArg Prod.fst hq).symm⟩, hb⟩
    · rintro ⟨⟨-, hβ, u, -, he₀⟩, hb⟩
      obtain ⟨i, hi⟩ := (CobordismLow.Sites.exists_get_toList_iff o β).2 (hφ.symm.trans hβ)
      have he : (positionPatches (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
          (modelForm (roundEndFraming j) 0) D o w).point i (u, gI p.2) = p.1 := by
        rw [hpt]
        refine (congrArg (fun x ↦ liftTime (cutDir j) (1 / 2) x) he₀).trans ?_
        change liftTime _ _ (liftTime _ (-c p.2) p.1) = _
        rw [hc, liftTime_neg']
      refine ⟨i, u, hi, ?_, he⟩
      have := (D.mem_box_grid gI).1 hb
      rw [timeParam, ← he] at this
      exact this
  · obtain ⟨i, u, hu, he⟩ := ((isPlaced_position h hR w).mem_total_family_iff gI p).1 hp
    refine (value_patchField _ _ _ gI ⟨p, hp⟩ hu he).trans ?_
    have hq := hback i u p he
    have hcap := ((mem_total_liftFamily hl).1 hp').1
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hcap
    have hd := mem_dom_of_mem_box gc φ γ (hq ▸ ((mem_part_capMember_reindex gc φ γ β _).1 hβ).1)
    refine Eq.trans ?_ (congrArg ((frameType (j + 2) (j + 2)).map
      (liftTime (cutDir j) (c p.2) : Ambient (j + 2) →ₗ[ℝ] Ambient (j + 2)))
        (value_capMember_reindex gc φ γ ⟨_, hcap⟩ (u := u) hd (congrArg Prod.fst hq).symm)).symm
    rw [hc]
    funext l
    have hderiv :=
      (((((lastZero (j + 2)).prodMap (ContinuousLinearMap.id ℝ (Fin (j + 2) → ℝ))).comp
        (liftChart (cutDir j) (Nat.succ_pos _) (1 / 2))).hasFDerivAt.comp u
          (smooth_cap.hasFDerivAt (q := (u, gc p.2)) hd)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ param_roundEnd_eq (hw p.2) (hg p.2) v)).fderiv
    refine (congrArg (fun L : _ →L[ℝ] _ ↦ inclLinear (j + 2) (j + 2 + 1) (L (Pi.single l 1)))
      hderiv).trans ?_
    exact (inclLinear_lastZero _ _).trans (inclLinear_liftChart _ _ _ _)

/-- The intervals of the round cap at all parameters are those of the sheared caps. -/
theorem roundEndGrid_grid {d : Index (j + 2)} (z : Index.mk 1 (cubePairIndex j) ⟶ d)
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    (faceGrid (roundEndGrid j) z).grid g = cutFaceGrid z a := by
  refine funext fun r ↦ IntervalFamily.ext (funext fun x ↦ funext fun s ↦ ?_)
    (funext fun x ↦ funext fun s ↦ ?_)
  · change (if _ then _ else _) = (if _ then _ else _)
    rw [(prefixGrid_congr (D := roundGrid.comap (ContinuousMap.const I 1)) (D' := roundGrid)
      (p := g s) (p' := 1) (fun _ _ ↦ ⟨rfl, rfl⟩) j r _).1]
    rfl
  · change (if _ then _ else _) = (if _ then _ else _)
    rw [(prefixGrid_congr (D := roundGrid.comap (ContinuousMap.const I 1)) (D' := roundGrid)
      (p := g s) (p' := 1) (fun _ _ ↦ ⟨rfl, rfl⟩) j r _).2]
    rfl

/-- Over a face of the corner the model at weight zero is the sheared cap at stage zero. -/
theorem positionFamily_roundEnd_eq_shearedFamily {d : Index (j + 2)}
    (z : Index.mk 1 (cubePairIndex j) ⟶ d) (hz : Local.face z ∈ cubeCorner j) {a : SimplexCategory}
    {g₁ g₀ : C(Canon.TopologicalSimplex a.len, I)} (h₁ : ∀ s, g₁ s = 1) (h₀ : ∀ s, g₀ s = 0) :
    positionFamily (isProfileModel_roundEnd z hz) (norm_le_of_face norm_le_two_of_roundEnd z)
        fallingWeight g₁ =
      shearedFamily z hz (capMember g₀) (isCapLike_capMember g₀) := by
  have hl := IsCapLike.isLiftable_corner (isCapLike_capMember (j := j) g₀) hz
  have hJ := roundEndGrid_grid z g₁
  refine (positionFamily_roundEnd_eq_lift (isProfileModel_roundEnd z hz)
    (norm_le_of_face norm_le_two_of_roundEnd z) (fun s ↦ ?_) (fun s ↦ congrArg Subtype.val (h₀ s))
    (φ := (Bridge.toCanonGamma.map z.1).toFun) rfl (k := boxLen (j + 1))
    (fun _ ↦ OrderHom.id) (halfShear _) (fun _ ↦ rfl) ?_).trans
      (liftStructured_congr rfl hJ rfl _ hl)
  swap
  · rw [hJ]
    exact hl
  change ((unitInterval.symm (g₁ s) : I) : ℝ) = 0
  rw [h₁, unitInterval.symm_one]
  rfl

/-- **The round cap with coordinate positions is the sheared cap at the first stage.** -/
theorem coordinateCap_eq (j : ℕ) :
    coordinateCap j =
      insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        shearedCapPath j :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    positionFamily_roundEnd_eq_shearedFamily y.1 y.2
      (g₁ := intervalReading.read ((Δ[1] : SSet.{0}).map
        (SimplexCategory.const L.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 1)))
      (g₀ := intervalReading.read ((Δ[1] : SSet.{0}).map
        (SimplexCategory.const L.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 0)))
      (fun s ↦ by rw [intervalReading.read_map, intervalReading_read.2]; rfl)
      fun s ↦ by rw [intervalReading.read_map, intervalReading_read.1]; rfl)

/-- **Pairs with the standard cap are pairs with the sheared cap.** -/
theorem IsPairsForm.to_shearedCap {j : ℕ}
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}
    (hC : IsSymmetricMonoidalComplete C) (hP : IsCornerPairsForm j C hC) :
    IsPairsForm (Z := Local.model C) (shearedCapBoundary_ι j)
      (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)) := by
  have key {c₀} {v₀ : (part (cubeCornerBoundary j)).toDiagram ⟶
        (regularFrames (j + 1)).toDiagram}
      {u₀ : v₀ ≫ (regularFrames (j + 1)).ι =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c₀}
      (hc : c₀ = insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        shearedCapPath j)
      (hP₀ : IsPairsForm (Z := Local.model C) u₀
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j))) :
      IsPairsForm (Z := Local.model C) (shearedCapBoundary_ι j)
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)) := by
    subst hc
    obtain rfl : v₀ = insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        shearedBoundaryPath j :=
      (cancel_mono (regularFrames (j + 1)).ι).1 (u₀.trans (by
        rw [Category.assoc, shearedBoundaryPath_ι, ← Category.assoc,
          Local.insertParam_naturality, Category.assoc]))
    exact IsPairsForm.of_path hC (shearedCapPath j) (shearedBoundaryPath j)
      (shearedBoundaryPath_ι j) _ _ hP₀ _
  exact key (coordinateCap_eq j) (IsPairsForm.to_coordinateCap hC hP)

end CobordismGeneral.Values
