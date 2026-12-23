import Canon.CobordismGeneral.Slices.Proofs.Contractible
import Canon.CobordismProgram.Collapse.Proofs.BordismLoops
import Canon.CobordismProgram.Excision.Proofs.BasePoint
import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim

/-!
# The collapse of a framed point

The framed point at a frame of a plane collapses to the horizontal plane `ℝ^d` with the values of
the squash.  Straightening the squash joins it, among the loops over any subset containing the
point of the frame, to the horizontal plane with the constant value of the frame.

## Main definitions

* `CobordismProgram.Collapse.pointField p₀`: the framed point at a frame, as a bordism.
* `CobordismProgram.Collapse.frameVertex p₀`: the plane with the value of the frame, as a vertex.

## Main results

* `CobordismProgram.Collapse.pointOver_val`
* `CobordismProgram.Collapse.π₀_mk_bordismToLoops_pointOver`: the image of the framed point is in
  the component of the vertex of the frame.
-/

open CategoryTheory Simplicial Opposite Set Bundle Canon Canon.Bordism CobordismLow
  CobordismProgram.Submanifolds CobordismProgram.Stages
open CobordismProgram.Excision (realisedSub)
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- A number of heights that suffices makes every larger one suffice. -/
theorem HasHeights.of_le {m : ℕ} {k : Fin d → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (structureClassType d (Frames θ))) m k a} {q q' : ℕ}
    (hq : HasHeights σ q) (h : q ≤ q') : HasHeights σ q' :=
  have hM := σ.family.isBordismFamily_total
  have h' := (⟨hM.mem_box, hq.1, hq.2, hM.isClosed, hM.proper, hM.bounded, hM.submersive⟩ :
    IsBordismFamilyOfDimIn d q σ.family.intervals σ.family.total).mono h
  ⟨h'.eq_zero, h'.isFibrewiseSubmanifold⟩

/-- Any stage with enough heights gives the class. -/
theorem stageIncl_bordismLoop_of_hasHeights {m : ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (structureClassType d (Frames θ))) m
      (fun _ ↦ a.len) a} {q : ℕ} (hq : HasHeights σ q) :
    (stageIncl θ m q).app (op a) (bordismLoop σ q hq) = bordismClass σ := by
  have key : ∀ q' (h : q ≤ q'), (stageIncl θ m q').app (op a) (bordismLoop σ q' (hq.of_le h)) =
      (stageIncl θ m q).app (op a) (bordismLoop σ q hq) := fun q' h ↦ by
    induction q', h using Nat.le_induction with
    | base => rfl
    | succ q' h ih =>
      rw [← ih, ← closedStep_bordismLoop σ q' (hq.of_le h)]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (closedStep_stageIncl θ m q') (op a)) (bordismLoop σ q' _)
  exact (key _ (le_max_left q (heightBound σ))).symm.trans
    (stageIncl_bordismLoop σ (le_max_right q (heightBound σ)))

/-- The whole space over the parameters is a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_univ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P] (h : Module.finrank ℝ E = d) :
    IsFibrewiseSubmanifold d (univ : Set (E × P)) := fun _ _ ↦
  ⟨OpenPartialHomeomorph.refl _, ⊤, trivial, (finrank_top ℝ E).trans h, fun _ _ ↦ rfl,
    IsSmoothAlongFibres.of_contDiff (g := fun e ↦ e) contDiff_id,
    IsSmoothAlongFibres.of_contDiff (g := fun e ↦ e) contDiff_id,
    fun _ _ ↦ iff_of_true trivial trivial⟩

/-- Values admissible at the whole space, continuous in point and parameter, form a family. -/
theorem isFamily_whole {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : FieldKind E} {P : Type*} [TopologicalSpace P]
    (h : Module.finrank ℝ E = d) {y : E × P → D.Value} (hy : Continuous y)
    (ha : ∀ p, D.IsAdmissible ⊤ (y p)) :
    IsFamily D d univ fun s e ↦ some (y (e, s)) := by
  have hg : familyGraph (fun (s : P) (e : E) ↦ some (y (e, s))) = univ :=
    eq_univ_of_forall fun _ ↦ rfl
  have hc : ∀ s, carrier (fun e ↦ some (y (e, s))) = univ := fun s ↦ eq_univ_of_forall fun _ ↦ rfl
  refine ⟨fun _ ↦ subset_univ _, hg ▸ isFibrewiseSubmanifold_univ h, fun p _ _ ↦ rfl,
    hy.comp continuous_subtype_val, fun p ↦ ?_⟩
  rw [hc, show tangentSpan (univ : Set E) p.1.1 = ⊤ by
    rw [tangentSpan, tangentConeAt_univ, Submodule.span_univ]]
  exact ha p.1

variable (p₀ : Frames θ)

/-- The framed point at a frame of a plane. -/
def pointField : StructuredFamily (fieldStructure (structureClassType d (Frames θ))) 1
    (fun _ ↦ 0) ⦋0⦌ :=
  frameFamily (ContinuousMap.const _ p₀) (continuousPoint d)

/-- It is the framed point over any set with the point of the frame. -/
theorem pointOver_val {T : Set X}
    (hp : (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X)) p₀ ∈ T) :
    (CobordismGeneral.Slices.pointOver
      (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X))
      (fun _ _ ↦ rfl) hp).1 = pointField p₀ := by
  have key : ∀ τ : StructuredFamily (framingStructure d) 1 (fun _ : Fin d ↦ 0) ⦋0⦌,
      τ = continuousPoint d →
      frameFamily (stdRestrict (ContinuousMap.const (HigherBord.ExtSimplex 0) p₀)) τ =
        pointField p₀ := by
    rintro τ rfl
    exact StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ rfl
  exact key _ (toContinuousBord_app_point d)

/-- The family of the point is that of the cube. -/
theorem mem_total_pointField {p : Point d 0} :
    p ∈ (pointField p₀).family.total ↔ p ∈ cubeFamily d 0 :=
  iff_of_eq (congrArg (p ∈ ·) BordismFamily.total_point)

/-- The point needs no heights. -/
theorem hasHeights_pointField : HasHeights (pointField p₀) 0 := by
  refine ⟨fun p hp j _ ↦ congrFun ((mem_total_pointField p₀).1 hp).1 j,
    IsFibrewiseSubmanifold.of_local fun q hq ↦ ⟨univ,
      (fun q ↦ timeParam (Bordism.inclPoint 0 q)) ⁻¹' (unitGrid (fun _ : Fin d ↦ 0) 0).box,
      isFibrewiseSubmanifold_univ (by rw [Module.finrank_prod]; simp), trivial,
      (IntervalGrid.isOpen_box _).preimage (continuous_timeParam.comp (continuous_inclPoint 0)),
      ((mem_total_pointField p₀).1 hq).2, fun r hr ↦ iff_of_true ?_ trivial⟩⟩
  exact (mem_total_pointField p₀).2 ⟨funext fun j ↦ by simp [Bordism.inclPoint], hr⟩

/-- The value of the frame at the coordinate plane. -/
def frameValue : (kind (colours θ 1) (d + 0)).Value :=
  ((p₀.proj, 0), frameColumns (toCoords d 0) (p₀, fun i ↦ (0, Pi.single i 1)))

/-- The value at the frame is admissible. -/
theorem isAdmissible_frameValue : (kind (colours θ 1) (d + 0)).IsAdmissible ⊤ (frameValue p₀) := by
  let c : Point d 0 := ((0, fun _ ↦ 1 / 2), default)
  have hc : c ∈ (pointField p₀).family.total :=
    (mem_total_pointField p₀).2 ⟨rfl, fun _ ↦ by norm_num [c]⟩
  set W := verticalTangent (pointField p₀).family.total c with hW
  have hinj : InjOn (toCoords d 0) W := by
    intro x hx y hy h
    obtain ⟨u, rfl⟩ := verticalTangent_le_range (hasHeights_pointField p₀) hc hx
    obtain ⟨v, rfl⟩ := verticalTangent_le_range (hasHeights_pointField p₀) hc hy
    change toCoords d 0 (inclLinear d 0 u) = toCoords d 0 (inclLinear d 0 v) at h
    rw [toCoords_inclLinear, toCoords_inclLinear] at h
    exact congrArg _ ((coordEquiv d 0).symm.injective h)
  have h := isThetaValue_classValue (toCoords d 0) (((pointField p₀).str :
    TangentField (structureClassType d (Frames θ)) (pointField p₀).family.total).isAdmissible
      ⟨c, hc⟩) hinj
  have htop : W.map (toCoords d 0).toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h.finrank_eq.trans (by simp))
  show IsThetaValue θ ⊤ (p₀.proj, frameColumns (toCoords d 0) (p₀, fun i ↦ (0, Pi.single i 1)))
  exact htop ▸ h

/-- The horizontal plane with the value of the frame, as a loop of no coordinates. -/
def frameLoop (a : SimplexCategoryᵒᵖ) : (closedStage (colours θ 1) 0).obj a :=
  ⟨fun _ _ _ ↦ some (frameValue p₀), isFamily_whole (by simp) (y := fun _ ↦ frameValue p₀)
    continuous_const fun _ ↦ isAdmissible_frameValue p₀, fun _ _ ht ↦ ht.choose.elim0⟩

/-- The plane with the value of the frame, as a vertex of the loops over a set. -/
def frameVertex {T : Set X} (hp : p₀.proj ∈ T) :
    ((overSub θ T).toDiagram.obj (objectIndex 0)) _⦋0⦌ :=
  ⟨(stageIncl θ 1 0).app _ (frameLoop p₀ _), 0, frameLoop p₀ _,
    fun _ _ _ _ h ↦ (Option.some_injective _ h) ▸ hp, rfl⟩

/-- The factors between those of the squash and `1`. -/
def straightFactor (p : EuclideanSpace ℝ (Fin (d + 0)) × TopologicalSimplex 1) (i : Fin d) : ℝ :=
  p.2 0 * ((1 / 2) * deriv (squashCoord 1) ((coordEquiv d 0 p.1).2 i))⁻¹ + p.2 1

/-- The factors of the straightening are positive. -/
theorem straightFactor_pos (p : EuclideanSpace ℝ (Fin (d + 0)) × TopologicalSimplex 1)
    (i : Fin d) : 0 < straightFactor p i := by
  have hc : 0 < ((1 / 2) * deriv (squashCoord 1) ((coordEquiv d 0 p.1).2 i))⁻¹ :=
    inv_pos.2 (mul_pos (by norm_num) (deriv_squashCoord_pos _ _))
  rcases (p.2.2.1 1).lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (p.2.2.1 0) hc.le) h
  · have h₀ : p.2 0 = 1 := by
      have := p.2.2.2
      rw [Fin.sum_univ_two] at this
      exact (add_zero _).symm.trans (h ▸ this)
    rw [straightFactor, h₀, show p.2 1 = 0 from h.symm, one_mul, add_zero]
    exact hc

/-- The factors of the straightening are continuous. -/
theorem continuous_straightFactor : Continuous (straightFactor (d := d)) := by
  refine continuous_pi fun i ↦ ?_
  have hs : Continuous (deriv (squashCoord 1)) :=
    (contDiff_squashCoord.comp (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ fun x : ℝ ↦ squashCoord 1 x).continuous_deriv (by simp)
  have hcoord : ∀ j : Fin 2, Continuous fun p : EuclideanSpace ℝ (Fin (d + 0)) ×
      TopologicalSimplex 1 ↦ p.2 j := fun j ↦
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  refine ((hcoord 0).mul ((continuous_const.mul (hs.comp ?_)).inv₀ fun p ↦
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (deriv_squashCoord_pos _ _)).ne')).add (hcoord 1)
  exact (continuous_apply i).comp ((coordEquiv d 0).continuous.comp continuous_fst).snd

/-- The values straightening the squash. -/
def straightValue (p : EuclideanSpace ℝ (Fin (d + 0)) × TopologicalSimplex 1) :
    (kind (colours θ 1) (d + 0)).Value :=
  (kind (colours θ 1) (d + 0)).map (scaleTimes d 0 (straightFactor p)) (frameValue p₀)

/-- The straightened value is continuous. -/
theorem continuous_straightValue : Continuous (straightValue p₀) := by
  refine continuous_const.prodMk (continuous_pi fun m ↦ ?_)
  simp only [scaleTimes_apply]
  refine (coordEquiv d 0).symm.continuous.comp (continuous_const.prodMk (continuous_pi fun i ↦ ?_))
  exact ((continuous_apply i).comp continuous_straightFactor).mul continuous_const

/-- The straightened values are admissible. -/
theorem isAdmissible_straightValue (p : EuclideanSpace ℝ (Fin (d + 0)) × TopologicalSimplex 1) :
    (kind (colours θ 1) (d + 0)).IsAdmissible ⊤ (straightValue p₀ p) := by
  have hb := (scaleTimesEquiv d 0 fun i ↦ (straightFactor_pos p i).ne').bijective
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 0)))).map
      (scaleTimes d 0 (straightFactor p)).toLinearMap = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.2 hb.2
  have h := (kind (colours θ 1) (d + 0)).isAdmissible_map (isAdmissible_frameValue p₀)
    (L := scaleTimes d 0 (straightFactor p)) hb.1.injOn
  rwa [htop] at h

/-- The straightening, as an edge of the loops. -/
def straightLoop : (closedStage (colours θ 1) 0).obj (op ⦋1⦌) :=
  ⟨fun t _ w ↦ some (straightValue p₀ (w, t)), by
    refine ⟨?_, fun _ _ ht ↦ ht.choose.elim0⟩
    have hy : Continuous fun p : EuclideanSpace ℝ (Fin (d + 0)) ×
        (TopologicalSimplex 1 × (Fin 0 → unitInterval)) ↦ straightValue p₀ (p.1, p.2.1) :=
      (continuous_straightValue p₀).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact isFamily_whole (D := kind (colours θ 1) (d + 0))
      (P := TopologicalSimplex 1 × (Fin 0 → unitInterval)) (by simp) hy
      fun p ↦ isAdmissible_straightValue p₀ _⟩

/-- The member of the framed point. -/
theorem diagonalMember_pointField (s : TopologicalSimplex (SimplexCategory.len ⦋0⦌))
    (w : EuclideanSpace ℝ (Fin (d + 0))) :
    diagonalMember (a := ⦋0⦌) (pointField p₀) 0 s w = some ((kind (colours θ 1) (d + 0)).map
      (scaleTimes d 0 fun i ↦ ((1 / 2) * deriv (squashCoord 1) ((coordEquiv d 0 w).2 i))⁻¹)
        (frameValue p₀)) := by
  have hlo : ∀ i, meanLo (a := ⦋0⦌) (pointField p₀).family.intervals i s = 0 := fun i ↦ by
    show ∑ j, s j * (0 : ℝ) = 0
    simp
  have hhi : ∀ i, meanHi (a := ⦋0⦌) (pointField p₀).family.intervals i s = 1 := fun i ↦ by
    show ∑ j, s j * (1 : ℝ) = 1
    simp
  set u := windowMap (q := 0) (meanLo (a := ⦋0⦌) (pointField p₀).family.intervals)
    (meanHi (a := ⦋0⦌) (pointField p₀).family.intervals) (w, s)
  have hu : (ofCoords d 0 u, s) ∈ (pointField p₀).family.total := by
    refine (mem_total_pointField p₀).2 ⟨funext fun j ↦ by simp [ofCoords, inclLinear], fun i ↦ ?_⟩
    have h := windowMap_mem_Ioo (q := 0) _ _
      (meanLo_lt_meanHi (a := ⦋0⦌) (pointField p₀).family.intervals) (w, s) i
    rwa [hlo, hhi] at h
  show (boxMember (pointField p₀) 0 s u).map _ = _
  rw [boxMember, dif_pos hu]
  refine congrArg some ?_
  have hlabel : label (pointField p₀).family ⟨_, hu⟩ = 0 := Subsingleton.elim _ _
  show (kind (colours θ 1) (d + 0)).map _ ((p₀.proj, label (pointField p₀).family ⟨_, hu⟩), _) = _
  rw [hlabel]
  refine congrArg (fun c ↦ (kind (colours θ 1) (d + 0)).map (scaleTimes d 0 c) _)
    (funext fun i ↦ ?_)
  simp [windowFactor, hlo, hhi]

/-- **The framed point collapses into the component of the vertex of its frame.** -/
theorem π₀_mk_bordismToLoops_pointOver {T : Set X}
    (hp : (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X)) p₀ ∈ T) :
    SSet.π₀.mk (((Local.Sub.restrictMap (bordismToLoops θ) _ _
      (mapsInto_bordismToLoops θ T)).app (objectIndex 0)).app (op ⦋0⦌)
        (CobordismGeneral.Slices.pointOver
          (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X))
          (fun _ _ ↦ rfl) hp)) =
      SSet.π₀.mk (frameVertex p₀ hp) := by
  have hp' : p₀.proj ∈ T := hp
  let e : ((overSub θ T).toDiagram.obj (objectIndex 0)) _⦋1⦌ :=
    ⟨(stageIncl θ 1 0).app _ (straightLoop p₀), 0, straightLoop p₀,
      fun _ _ _ _ h ↦ (Option.some_injective _ h) ▸ hp', rfl⟩
  have hδ : ∀ (j : Fin 2) (v : TopologicalSimplex 0) (i : Fin 2),
      TopologicalSimplex.map (SimplexCategory.δ j) v i = if i = j then 0 else 1 := fun j v i ↦ by
    have hj : SimplexCategory.δ j =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (if j = 0 then 1 else 0) := by
      fin_cases j <;> decide
    rw [hj]
    exact (congrArg (fun w : TopologicalSimplex 1 ↦ w i)
      (TopologicalSimplex.map_const_apply _ v)).trans (by fin_cases j <;> fin_cases i <;> simp)
  refine SSet.π₀.sound (SSet.Edge.mk e ?_ ?_)
  · refine Subtype.ext ?_
    show ((loopGamma θ).obj (1 : ℕ)).map (SimplexCategory.δ (1 : Fin 2)).op
      ((stageIncl θ 1 0).app _ (straightLoop p₀)) = bordismClass (a := ⦋0⦌) (m := 1)
        (CobordismGeneral.Slices.pointOver
          (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X))
          (fun _ _ ↦ rfl) hp).1
    rw [pointOver_val, ← stageIncl_bordismLoop_of_hasHeights (a := ⦋0⦌) (hasHeights_pointField p₀)]
    refine (NatTrans.naturality_apply (stageIncl θ 1 0) _ _).symm.trans (congrArg _ ?_)
    refine Subtype.ext (funext fun v ↦ funext fun y ↦ funext fun w ↦ ?_)
    refine Eq.trans ?_ (diagonalMember_pointField p₀ v w).symm
    refine congrArg (fun c ↦ some ((kind (colours θ 1) (d + 0)).map (scaleTimes d 0 c) _))
      (funext fun i ↦ ?_)
    simp [straightFactor, hδ]
  · refine Subtype.ext ?_
    refine (NatTrans.naturality_apply (stageIncl θ 1 0) _ _).symm.trans (congrArg _ ?_)
    refine Subtype.ext (funext fun v ↦ funext fun y ↦ funext fun w ↦ congrArg some ?_)
    have h1 : straightFactor (d := d)
        (w, TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) v) =
        fun _ ↦ (1 : ℝ) := funext fun i ↦ by simp [straightFactor, hδ]
    show straightValue p₀ (w, TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) v) = _
    rw [straightValue, h1]
    exact Prod.ext rfl (funext fun m ↦ by
      show scaleTimes d 0 (fun _ ↦ 1) ((frameValue p₀).2 m) = _
      rw [scaleTimes_apply]
      simp only [one_mul]
      exact (coordEquiv d 0).symm_apply_apply _)

end CobordismProgram.Collapse
