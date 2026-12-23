import Canon.CobordismGeneral.Values.Proofs.CapBoundary.EndsStages
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Edges
import Canon.CobordismProgram.Wall.Proofs.Base.Products

/-!
# The collar of the standard minimum across the wall

The moving collar of the standard minimum in `n + 2` coordinates is placed across the wall: the
first position is the coordinate of the level, those of the cube move up by one, and the position
of the cut shrinks to zero. The times and the intervals are those of the moving collar and the
frame is the standard one. So the wall is regular and there is no critical point, and the maps out
of the boundary of the corner given by the first and the last stage give homotopic restrictions.

## Main definitions

* `CobordismProgram.Walls.wallCollarPatches n`: the moving collar across the wall.
* `CobordismProgram.Walls.wallCollarField`: its families with frames as fields.
* `CobordismProgram.Walls.wallCollarVertex`: as bordisms with regular walls.

## Main results

* `CobordismProgram.Walls.mem_regularClass_wallCollarField`: it has regular walls and no critical
  point.
* `CobordismProgram.Walls.isHomotopic_precomp_wallCollar`: the homotopy between the ends.
-/

open CategoryTheory Simplicial Opposite Set Function HigherCat Canon.Bordism Matrix
open CobordismLow (Patches MovingGrid Local.Diagram)
open CobordismLow.Opens (value)
open CobordismGeneral.Slices (lastTimes)
open CobordismGeneral.Values
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ}

/-- The positions at a stage: the coordinate of the level, those of the cube, and the shrinking
one of the cut. -/
def wallShift (s : ℝ) (x : Fin (n + 1 + 1) → ℝ) : Fin (n + 1 + 1) → ℝ :=
  Fin.cons (x (levelDir n))
    (Fin.snoc (fun i : Fin n ↦ x i.castSucc.castSucc) ((1 - s) * x (cutDir n)))

/-- The moving collar across the wall as a patch. -/
abbrev wallCollarPatches (n : ℕ) : Patches I (n + 1 + 1) 1 where
  num := 1
  coords := n + 1 + 1
  label _ := 0
  dom _ := {q | collarTimes q ∈ (collarGrid n).span q.2}
  param _ q := (wallShift (q.2 : ℝ) q.1, collarTimes q)
  frame _ _ j := Pi.single j 1

/-- The first position is the coordinate of the level. -/
theorem wallShift_zero (s : ℝ) (x : Fin (n + 1 + 1) → ℝ) : wallShift s x 0 = x (levelDir n) :=
  rfl

/-- The positions and the time of the cut determine a vector. -/
theorem eq_of_wallShift_eq {s : ℝ} {v v' : Fin (n + 1 + 1) → ℝ}
    (h : wallShift s v = wallShift s v') (h' : v (cutDir n) = v' (cutDir n)) : v = v' := by
  funext i
  induction i using Fin.lastCases with
  | last => exact congrFun h 0
  | cast i =>
    induction i using Fin.lastCases with
    | last => exact h'
    | cast i => simpa [wallShift] using congrFun h i.castSucc.succ

/-- The positions are linear in the point. -/
def wallShiftMap (s : ℝ) : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.proj (levelDir n))
    (Fin.snoc (fun i : Fin n ↦ ContinuousLinearMap.proj i.castSucc.castSucc)
      ((1 - s) • ContinuousLinearMap.proj (cutDir n))))

/-- They are given by that map. -/
theorem wallShiftMap_apply (s : ℝ) (x : Fin (n + 1 + 1) → ℝ) :
    wallShiftMap s x = wallShift s x := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last => simp [wallShiftMap, wallShift]
    | cast i => simp [wallShiftMap, wallShift]

/-- The derivative: the positions move linearly, the times as those of the moving collar. -/
theorem deriv_wallCollar (q : (Fin (n + 1 + 1) → ℝ) × I) (v : Fin (n + 1 + 1) → ℝ) :
    (wallCollarPatches n).deriv (0 : Fin 1) q v =
      (wallShift (q.2 : ℝ) v, ((collarPatches n).deriv (0 : Fin 1) q v).2) := by
  obtain ⟨y, u⟩ := q
  have hs : ∀ r : Fin (n + 1 + 1), Differentiable ℝ fun z : ℝ ↦
      (Pi.single r z : Fin (n + 1 + 1) → ℝ) := fun r ↦
    (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1 + 1) ↦ ℝ) r).differentiable
  have hd : DifferentiableAt ℝ (fun w ↦ (collarPatches n).param (0 : Fin 1) (w, u)) y :=
    (differentiableAt_id.sub (((((hs _).comp (by fun_prop)).add ((hs _).comp (by fun_prop))) y
      ).const_smul (u : ℝ))).prodMk ((((hs _).comp (by fun_prop)).add
        ((hs _).comp (by simp only [dotProduct]; fun_prop))) y)
  have hp : HasFDerivAt (fun w ↦ wallShift (u : ℝ) w) (wallShiftMap (u : ℝ)) y :=
    (wallShiftMap (u : ℝ)).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (wallShiftMap_apply _ w).symm)
  change fibreDeriv ((wallCollarPatches n).param (0 : Fin 1)) (y, u) v = _
  rw [show fibreDeriv ((wallCollarPatches n).param (0 : Fin 1)) (y, u) = _ from
    (hp.prodMk hd.hasFDerivAt.snd).fderiv]
  exact Prod.ext (wallShiftMap_apply _ v) rfl

/-- The times move with the times of the moving collar. -/
theorem deriv_wallCollar_snd (q : (Fin (n + 1 + 1) → ℝ) × I) (v : Fin (n + 1 + 1) → ℝ) :
    ((wallCollarPatches n).deriv (0 : Fin 1) q v).2 = Pi.single (cutDir n) (v (cutDir n)) +
      Pi.single (levelDir n) ((1 - (q.2 : ℝ) / 2) * (2 * (q.1 ⬝ᵥ v))) := by
  rw [deriv_wallCollar, deriv_collar]

/-- The moving positions are continuous. -/
theorem continuous_wallShift :
    Continuous fun q : (Fin (n + 1 + 1) → ℝ) × I ↦ wallShift (q.2 : ℝ) q.1 := by
  refine continuous_pi fun i ↦ ?_
  induction i using Fin.cases with
  | zero => exact (continuous_apply (levelDir n)).comp continuous_fst
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [wallShift, Fin.cons_succ, Fin.snoc_last]
      fun_prop
    | cast i =>
      simp only [wallShift, Fin.cons_succ, Fin.snoc_castSucc]
      fun_prop

/-- **The collar across the wall is placed.** -/
theorem isPlaced_wallCollar (n : ℕ) : (wallCollarPatches n).IsPlaced (collarGrid n) where
  isOpen _ := (isPlaced_collar n).isOpen (0 : Fin 1)
  smooth i := by
    let g : (Fin (n + 1 + 1) → ℝ) × ℝ →
        (Fin (n + 1 + 1) → ℝ) × (Fin (n + 1 + 1) → ℝ) := fun z ↦
      (wallShift z.2 z.1, Pi.single (cutDir n) (z.1 (cutDir n)) +
        Pi.single (levelDir n) ((1 - z.2 / 2) * (z.1 ⬝ᵥ z.1)))
    have hs : ∀ r : Fin (n + 1 + 1), ContDiff ℝ ∞ fun z : ℝ ↦
        (Pi.single r z : Fin (n + 1 + 1) → ℝ) := fun r ↦
      (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1 + 1) ↦ ℝ) r).contDiff
    have hw : ContDiff ℝ ∞ fun z : (Fin (n + 1 + 1) → ℝ) × ℝ ↦ wallShift z.2 z.1 := by
      refine contDiff_pi.2 fun r ↦ ?_
      induction r using Fin.cases with
      | zero => exact (contDiff_apply ℝ ℝ (levelDir n)).comp contDiff_fst
      | succ r =>
        induction r using Fin.lastCases with
        | last =>
          simp only [wallShift, Fin.cons_succ, Fin.snoc_last]
          fun_prop
        | cast r =>
          simp only [wallShift, Fin.cons_succ, Fin.snoc_castSucc]
          fun_prop
    have hg : ContDiff ℝ ∞ g :=
      hw.prodMk (((hs _).comp (by fun_prop)).add ((hs _).comp (by unfold dotProduct; fun_prop)))
    exact IsSmoothAlongFibres.of_contDiff_param hg continuous_subtype_val _
  continuousOn_frame _ := continuousOn_const
  inj {s i i' v v'} _ _ e := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨rfl, eq_of_wallShift_eq (congrArg Prod.fst e) ?_⟩
    simpa using congrFun (congrArg Prod.snd e) (cutDir n)
  injective_deriv {i q} _ v v' e := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have ht := congrFun (congrArg Prod.snd e) (cutDir n)
    rw [deriv_wallCollar_snd, deriv_wallCollar_snd] at ht
    rw [deriv_wallCollar, deriv_wallCollar] at e
    refine eq_of_wallShift_eq (congrArg Prod.fst e) ?_
    simpa [cutDir_ne_levelDir] using ht
  frame_indep _ := Pi.linearIndependent_single_one (Fin (n + 1 + 1)) ℝ
  mem_span hq := hq
  proper := (isPlaced_collar n).proper
  bounded _ := by
    refine (((isCompact_closedBall (0 : Fin (n + 1 + 1) → ℝ) 2).prod
      (isCompact_univ (X := I))).image continuous_wallShift).isBounded.subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨mem_closedBall_zero_iff.2 (norm_le_of_mem_collar hq), mem_univ _⟩, rfl⟩
  regular {i q} hq r j hj w := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨v, hv⟩ := (isPlaced_collar n).regular (i := (0 : Fin 1)) hq r j hj w
    exact ⟨v, fun r' hr' ↦ (congrFun (congrArg Prod.snd (deriv_wallCollar q v)) r').trans
      (hv r' hr')⟩

/-- The value of the collar at a point: the standard frame. -/
def wallCollarFrame (q : (Fin (n + 1 + 1) → ℝ) × I) (j : Fin (n + 1 + 1)) : Ambient (n + 1 + 1) :=
  inclLinear (n + 1 + 1) (n + 1 + 1)
    ((wallCollarPatches n).deriv (0 : Fin 1) q (Pi.single j 1))

/-- The frame is continuous. -/
theorem continuousOn_wallCollarFrame :
    ContinuousOn (wallCollarFrame (n := n)) ((wallCollarPatches n).dom (0 : Fin 1)) :=
  continuousOn_pi.2 fun _ ↦ (inclLinear (n + 1 + 1) (n + 1 + 1)).continuous.comp_continuousOn
    ((((isPlaced_wallCollar n).smooth (0 : Fin 1)).fibreDeriv
      ((isPlaced_wallCollar n).isOpen (0 : Fin 1))).continuousOn.clm_apply continuousOn_const)

/-- The frame is admissible. -/
theorem isAdmissible_wallCollarFrame {q : (Fin (n + 1 + 1) → ℝ) × I}
    (hq : q ∈ (wallCollarPatches n).dom (0 : Fin 1)) :
    (frameType (n + 1 + 1) (n + 1 + 1)).IsAdmissible
      ((LinearMap.range ((wallCollarPatches n).deriv (0 : Fin 1) q).toLinearMap).map
        (inclLinear (n + 1 + 1) (n + 1 + 1)).toLinearMap) (wallCollarFrame q) := by
  refine ⟨?_, fun j ↦ Submodule.mem_map_of_mem ⟨Pi.single j 1, rfl⟩⟩
  refine ((isPlaced_wallCollar n).frame_indep (i := (0 : Fin 1)) hq).map'
    ((inclLinear (n + 1 + 1) (n + 1 + 1)).toLinearMap.comp
      ((wallCollarPatches n).deriv (0 : Fin 1) q).toLinearMap) (LinearMap.ker_eq_bot.2 ?_)
  exact (LeftInverse.injective projLinear_inclLinear).comp
    ((isPlaced_wallCollar n).injective_deriv hq)

/-- **The collar across the wall as families with a frame as field.** -/
def wallCollarField {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n) a :=
  patchField (isPlaced_wallCollar n) (v := fun _ ↦ wallCollarFrame) (fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact continuousOn_wallCollarFrame)
    (fun i q hq ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact isAdmissible_wallCollarFrame hq) g

/-- The first coordinates of the frame are those of the coordinate of the level. -/
theorem wallDiff_wallCollarFrame (q : (Fin (n + 1 + 1) → ℝ) × I) :
    wallDiff (wallCollarFrame q) = Pi.single (levelDir n) 1 := by
  funext j
  change (inclLinear (n + 1 + 1) (n + 1 + 1) _).1 0 = _
  rw [CobordismGeneral.Sites.inclLinear_fst]
  rw [dif_pos (Nat.succ_pos _), deriv_wallCollar]
  change wallShift (q.2 : ℝ) (Pi.single j 1) 0 = _
  rw [wallShift_zero, Pi.single_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The last times of the frame. -/
theorem lastTimes_wallCollarFrame (q : (Fin (n + 1 + 1) → ℝ) × I) (j : Fin (n + 1 + 1)) :
    lastTimes (wallCollarFrame q) j = (1 - (q.2 : ℝ) / 2) * (2 * q.1 j) := by
  change ((wallCollarPatches n).deriv (0 : Fin 1) q (Pi.single j 1)).2 (levelDir n) = _
  rw [deriv_wallCollar_snd, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne cutDir_ne_levelDir.symm, zero_add, dotProduct_single, mul_one]

variable {a : SimplexCategory}

/-- The collar is transverse to the wall. -/
theorem isTransverse_wallCollarField (g : C(Canon.TopologicalSimplex a.len, I)) :
    IsTransverse (wallCollarField (n := n) g).family := by
  intro p hp h0
  obtain ⟨i, v, hv, he⟩ := ((isPlaced_wallCollar n).mem_total_family_iff g p).1 hp
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hl : v (levelDir n) = 0 := by
    rw [← he] at h0
    change (inclLinear (n + 1 + 1) (n + 1 + 1) _).1 0 = 0 at h0
    rw [CobordismGeneral.Sites.inclLinear_fst] at h0
    simpa [wallShift] using h0
  let e := inclLinear (n + 1 + 1) (n + 1 + 1)
    ((wallCollarPatches n).deriv (0 : Fin 1) (v, g p.2) (Pi.single (levelDir n) 1))
  have hmem : e ∈ verticalTangent (wallCollarField (n := n) g).family.total p := by
    change _ ∈ verticalTangent ((isPlaced_wallCollar n).family g).total p
    rw [(isPlaced_wallCollar n).total_family,
      (isPlaced_wallCollar n).verticalTangent_piece g _ trivial hv he]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  have hw : wallCoord e ≠ 0 := by
    change wallDiff (wallCollarFrame (v, g p.2)) (levelDir n) ≠ 0
    rw [wallDiff_wallCollarFrame, Pi.single_eq_same]
    exact one_ne_zero
  have ht : ∀ i, e.2 i = 0 := fun i ↦ by
    change ((wallCollarPatches n).deriv (0 : Fin 1) (v, g p.2) _).2 i = 0
    rw [deriv_wallCollar_snd, dotProduct_single]
    simp [hl]
  exact ⟨⟨e, hmem, hw⟩, fun i j _ ↦ ⟨e, hmem, hw, fun i' _ ↦ ht i'⟩⟩

/-- **The collar has regular walls and no critical point of the last time.** -/
theorem mem_regularClass_wallCollarField (K : ℝ → (Fin (n + 1 + 1) → ℝ) → Prop)
    (hK : ∀ x b, b ≠ 0 → K x b) (g : C(Canon.TopologicalSimplex a.len, I)) :
    (regularClass K).Mem (d := collarIndex n) (l := op a) (wallCollarField g) := by
  refine ⟨isTransverse_wallCollarField g, fun (p : (wallCollarField (n := n) g).family.total) ↦ ?_⟩
  obtain ⟨i, v, hv, he⟩ := ((isPlaced_wallCollar n).mem_total_family_iff g p.1).1 p.2
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hval : value (wallCollarField (n := n) g) p = wallCollarFrame (v, g p.1.2) :=
    value_patchField (isPlaced_wallCollar n) _ _ g p hv he
  have hc : (1 - (g p.1.2 : ℝ) / 2) * 2 ≠ 0 := by
    have := (g p.1.2).2.2
    exact mul_ne_zero (by linarith) two_ne_zero
  have hb : ∀ j, lastTimes (value (wallCollarField (n := n) g) p) j = 0 → v j = 0 := fun j hj ↦ by
    rw [hval, lastTimes_wallCollarFrame, ← mul_assoc] at hj
    exact (mul_eq_zero.1 hj).resolve_left hc
  have hne : lastTimes (value (wallCollarField (n := n) g) p) ≠ 0 := fun hz ↦ by
    refine (collar_bounds hv).1.ne' ?_
    simp [dotProduct, funext fun j ↦ hb j (congrFun hz j)]
  refine ⟨fun h0 ↦ ?_, hne, hK _ _ hne⟩
  change wallCoord p.1.1 = 0 at h0
  have hl : v (levelDir n) = 0 := by
    rw [← he] at h0
    change (inclLinear (n + 1 + 1) (n + 1 + 1) _).1 0 = 0 at h0
    rw [CobordismGeneral.Sites.inclLinear_fst] at h0
    simpa [wallShift] using h0
  change IsRegularPair (lastTimes (value (wallCollarField (n := n) g) p))
    (wallDiff (value (wallCollarField (n := n) g) p))
  refine (isRegularPair_iff_of_eq_zero ?_ fun i ↦ ?_).2 ?_
  · simp [hval, wallDiff_wallCollarFrame]
  · simp [hval, wallDiff_wallCollarFrame, (Fin.castSucc_lt_last i).ne]
  · by_contra! hz
    refine (collar_bounds hv).1.ne' ?_
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp [fun i ↦ hb _ (hz i), hl]

/-- **It has regular walls.** -/
theorem mem_baseSub_wallCollarField (g : C(Canon.TopologicalSimplex a.len, I)) :
    (baseSub (n + 1)).Mem (d := collarIndex n) (l := op a) (wallCollarField g) :=
  regularClass_le_baseSub (fun _ _ ↦ True) _
    (mem_regularClass_wallCollarField _ (fun _ _ _ ↦ trivial) g)

/-- **It avoids the ends.** -/
theorem avoidsEnds_wallCollarField (g : C(Canon.TopologicalSimplex a.len, I)) :
    AvoidsEnds (wallCollarField (n := n) g) := by
  intro p hp i j hj
  obtain ⟨k, u, hu, he⟩ := ((isPlaced_wallCollar n).mem_total_family_iff g p).1 hp
  have ht : p.1.2 = collarTimes (u, g p.2) := by
    rw [← he]
    rfl
  rw [ht]
  exact notMem_Ioo_collar (q := (u, g p.2)) hu hj

/-- The collar at a stage, as a bordism with regular walls. -/
abbrev wallCollarVertex {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, I)) :
    ((baseSub (n + 1)).toDiagram.obj (collarIndex n)).obj L :=
  patchVertex (Q := baseSub (n + 1)) (fun _ g ↦ mem_baseSub_wallCollarField g) g

/-- **The first and the last stage give homotopic restrictions.** -/
theorem isHomotopic_precomp_wallCollar (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (classSides
        (τ := wallCollarVertex (n := n) (L := op ⦋0⦌) (ContinuousMap.const _ (0 : I)))
        (avoidsEnds_wallCollarField _)) G)
      (Canon.mapSpace.precomp (classSides
        (τ := wallCollarVertex (n := n) (L := op ⦋0⦌) (ContinuousMap.const _ (1 : I)))
        (avoidsEnds_wallCollarField _)) G) :=
  isHomotopic_precomp_patchVertex _ (fun _ g ↦ avoidsEnds_wallCollarField g)
    (ContinuousMap.id I) G

end CobordismProgram.Walls
