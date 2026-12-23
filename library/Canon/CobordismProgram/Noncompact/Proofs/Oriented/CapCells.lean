import Canon.CobordismLow.DimensionTwo.Proofs.Generation.CellMap
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Attached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Contractible
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapFamily
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# The caps as the cell of minima, with the frames as parameters

The caps of the simplices of frames form a map from the simplicial set of frames to the bordisms
with labels.  As the frames form a contractible space and the caps are minima in the standard
slots, up to a local map the bordisms with minima are those without critical points with this one
cell with parameters attached.  Turning the frames turns the framings of the caps and keeps their
points, so the cell is attached compatibly with the rotations.

## Main definitions

* `CobordismProgram.Oriented.capCells`: the caps of the simplices of frames.

## Main results

* `CobordismProgram.Oriented.family_capCells_turn`, `value_capCells_turn`: turning.
* `CobordismProgram.Oriented.exists_attached_capCells`: the minima are attached along the caps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open HigherBord
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.Sites (IsExtremumAt dotForm extremumPart)
open CobordismLow.Local (Index unitIndex Sub boundary part corep)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismProgram.Oriented

variable {L L' : SimplexCategoryᵒᵖ}

/-- The frames of a simplex of frames over the topological simplex. -/
def stdFrames (x : (frameParams 2).obj L) :
    C(Canon.TopologicalSimplex L.unop.len, StableTuple 2) :=
  (show C(ExtSimplex L.unop.len, StableTuple 2) from x.1).comp
    ⟨stdToExt, continuous_stdToExt⟩

/-- These frames are independent. -/
theorem linearIndependent_stdFrames (x : (frameParams 2).obj L)
    (s : Canon.TopologicalSimplex L.unop.len) : LinearIndependent ℝ (stdFrames x s) :=
  x.2.1 _

/-- These frames use the first coordinates only. -/
theorem stdFrames_eq_zero (x : (frameParams 2).obj L) (s : Canon.TopologicalSimplex L.unop.len)
    (j : Fin 2) (r : ℕ) (hr : x.2.2.choose ≤ r) : stdFrames x s j r = 0 :=
  x.2.2.choose_spec _ _ _ hr

/-- Caps of the same frames agree, whatever the numbers of coordinates. -/
theorem capLabelled_congr {a : SimplexCategory}
    {u u' : C(Canon.TopologicalSimplex a.len, StableTuple 2)} {N N' : ℕ}
    (hu : ∀ s, LinearIndependent ℝ (u s)) (hN : ∀ s j r, N ≤ r → u s j r = 0)
    (hu' : ∀ s, LinearIndependent ℝ (u' s)) (hN' : ∀ s j r, N' ≤ r → u' s j r = 0)
    (e : ∀ s, u s = u' s) : capLabelled hu hN = capLabelled hu' hN' := by
  obtain rfl : u = u' := ContinuousMap.ext e
  refine (isPlaced_capPatches hu hN).labelled_congr _ _ (isPlaced_capPatches hu' hN') _ _
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl (fun i w s _ ↦ ?_)
    (fun i w s j _ ↦ ?_) fun _ _ _ _ ↦ rfl
  · exact (point_capPatches hN' i (w, s)).trans (point_capPatches hN i (w, s)).symm
  · exact (inclLinear_deriv_capPatches hN' i (w, s) j).trans
      (inclLinear_deriv_capPatches hN i (w, s) j).symm

/-- The cap of a simplex of frames. -/
abbrev capSimplex (x : (frameParams 2).obj L) :
    StructuredFamily (fieldStructure labelType) 1 (fun _ : Fin 2 ↦ 1) L.unop :=
  capLabelled (linearIndependent_stdFrames x) (stdFrames_eq_zero x)

/-- **The caps of the simplices of frames**, at the index of the cell. -/
def capCells : frameParams 2 ⟶ (fieldBord labelType).obj (Index.mk 1 unitIndex) where
  app L := ↾fun x ↦ capSimplex x
  naturality L L' f := by
    ext x
    change capSimplex ((frameParams 2).map f x) =
      (capSimplex x).reindex some (fun _ ↦ OrderHom.id) f.unop
    refine Eq.trans ?_ ((isPlaced_capPatches (linearIndependent_stdFrames x)
      (stdFrames_eq_zero x)).labelled_comp_map (tag := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
        (ContinuousMap.id _) f.unop)
    have hu : ∀ s, LinearIndependent ℝ
        ((stdFrames x).comp (Canon.TopologicalSimplex.map f.unop) s) :=
      fun s ↦ linearIndependent_stdFrames x _
    have hN : ∀ s j r, x.2.2.choose ≤ r →
        (stdFrames x).comp (Canon.TopologicalSimplex.map f.unop) s j r = 0 :=
      fun s ↦ stdFrames_eq_zero x _
    refine (capLabelled_congr _ _ hu hN fun s ↦ ?_).trans ?_
    · exact congrArg (show C(ExtSimplex L.unop.len, StableTuple 2) from x.1)
        (stdToExt_map f.unop s).symm
    · refine (isPlaced_capPatches hu hN).labelled_congr _ _
        (isPlaced_capPatches (linearIndependent_stdFrames x) (stdFrames_eq_zero x)) _ _
        (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl (fun i w s _ ↦ ?_)
        (fun i w s j _ ↦ ?_) fun _ _ _ _ ↦ rfl
      · exact (point_capPatches (stdFrames_eq_zero x) i (w, _)).trans
          (point_capPatches hN i (w, s)).symm
      · exact (inclLinear_deriv_capPatches (stdFrames_eq_zero x) i (w, _) j).trans
          (inclLinear_deriv_capPatches hN i (w, s) j).symm

/-- The caps are minima in the standard slots. -/
theorem isExtremumAt_capCells (x : (frameParams 2).obj L) :
    IsExtremumAt 1 univ (0 : Fin 1) (fun _ ↦ OrderHom.id)
      (capCells.app L x : StructuredFamily (fieldStructure labelType) _ _ _) :=
  isExtremumAt_capLabelled (linearIndependent_stdFrames x) (stdFrames_eq_zero x)

variable (g : (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)).obj L) (x : (frameParams 2).obj L)

/-- Turning the frames keeps the points of the caps. -/
theorem family_capCells_turn :
    (capSimplex (turnFrames g x)).family = (capSimplex x).family := by
  refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  have hβ : ∀ y : (frameParams 2).obj L,
      p ∈ (capSimplex y).family.part β ↔ p ∈ (capSimplex y).family.total := fun y ↦
    ⟨fun h ↦ mem_iUnion.2 ⟨β, h⟩, fun h ↦ by
      obtain ⟨β', h⟩ := mem_iUnion.1 h
      rwa [Subsingleton.elim (α := Fin 1) β β']⟩
  rw [hβ, hβ]
  set o := (show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin 2) ℝ) from g)
    (stdToExt p.2)
  have hdot : ∀ w : Fin 2 → ℝ,
      dotForm (Matrix.vecMul w (o : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.vecMul w (o : Matrix (Fin 2) (Fin 2) ℝ)) = dotForm w w := fun w ↦
    (congrFun (congrArg Prod.snd (capPoint_turn o (stdFrames x p.2) w)) 1).symm
  refine (mem_total_capLabelled _ _ p).trans (Iff.trans ?_ (mem_total_capLabelled _ _ p).symm)
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨_, (hdot w).trans_lt hw, (capPoint_turn o (stdFrames x p.2) w).symm.trans he⟩
  · rintro ⟨w, hw, he⟩
    have hv : Matrix.vecMul (Matrix.vecMul w (o : Matrix (Fin 2) (Fin 2) ℝ).transpose)
        (o : Matrix (Fin 2) (Fin 2) ℝ) = w := by
      rw [Matrix.vecMul_vecMul, show (o : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        (o : Matrix (Fin 2) (Fin 2) ℝ) = 1 from (Matrix.mem_orthogonalGroup_iff' _ _).mp o.2,
        Matrix.vecMul_one]
    refine ⟨Matrix.vecMul w (o : Matrix (Fin 2) (Fin 2) ℝ).transpose, ?_, ?_⟩
    · rwa [← hdot, hv]
    · refine (capPoint_turn o (stdFrames x p.2) _).trans ?_
      rwa [hv]

/-- Turning the frames turns the framings of the caps and keeps the labels zero. -/
theorem value_capCells_turn (p : Point 2 L.unop.len)
    (hp : p ∈ (capSimplex (turnFrames g x)).family.total)
    (hp' : p ∈ (capSimplex x).family.total) :
    value (capSimplex (turnFrames g x)) ⟨p, hp⟩ =
      (Canon.frameSMul ((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin 2) ℝ) from g)
        (stdToExt p.2)) (value (capSimplex x) ⟨p, hp'⟩).1, 0) := by
  obtain ⟨w, hw, he⟩ := (mem_total_capLabelled _ _ p).1 hp
  set o := (show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin 2) ℝ) from g)
    (stdToExt p.2)
  have hturn := capPoint_turn o (stdFrames x p.2) w
  have hw' : dotForm (Matrix.vecMul w (o : Matrix (Fin 2) (Fin 2) ℝ))
      (Matrix.vecMul w (o : Matrix (Fin 2) (Fin 2) ℝ)) < 4 :=
    ((congrFun (congrArg Prod.snd hturn) 1).symm).trans_lt hw
  refine (value_capLabelled _ _ ⟨p, hp⟩ hw he).trans (Prod.ext ?_ rfl)
  refine (capFrame_turn o (stdFrames x p.2) w).trans (congrArg (Canon.frameSMul o) ?_)
  exact (congrArg Prod.fst (value_capLabelled (linearIndependent_stdFrames x)
    (stdFrames_eq_zero x) ⟨p, hp'⟩ hw' (hturn.symm.trans he))).symm

omit g x

/-- The map of the frames to the point. -/
def frameParamsToPoint : frameParams 2 ⟶ Canon.discreteSSet PUnit where
  app _ := ↾fun _ ↦ PUnit.unit

/-- The frames form a space weakly equivalent to a point. -/
theorem isWeakEquivalence_frameParams_toPoint :
    Canon.IsWeakEquivalence frameParamsToPoint := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_)
  rw [SSet.rlp_monomorphisms]
  intro A B i hi
  obtain ⟨n⟩ := hi
  refine ⟨fun {f b} sq ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_frameParams_filler n f
  exact CommSq.HasLift.mk'
    { l := e, fac_left := he
      fac_right := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        Subsingleton.elim (α := PUnit) _ _ }

/-- **The minima are attached along the caps.** Up to a local map, the bordisms with minima are
those without critical points with the cell of caps, parametrised by the frames, attached. -/
theorem exists_attached_capCells :
    ∃ (hB : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
        (z : ((part (boundary 1 unitIndex)).toDiagram ⋙
          tensorRight (frameParams 2)).obj d |>.obj l),
        DimensionTwo.Generation.noCriticalSub.Mem
          (((Functor.whiskerRight (part (boundary 1 unitIndex)).ι
            (tensorRight (frameParams 2)) ≫ Local.cellMap capCells).app d).app l z))
      (hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
        (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight (frameParams 2)).obj d).obj l),
          DimensionTwo.Generation.minimumSub.Mem (((Local.cellMap capCells).app d).app l z))
      (P : Local.Diagram 2)
      (a : DimensionTwo.Generation.noCriticalSub.toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight (frameParams 2) ⟶ P)
      (e : P ⟶ DimensionTwo.Generation.minimumSub.toDiagram),
      IsPushout
          (Sub.lift (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight _) ≫
            Local.cellMap capCells) _ hB)
          (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight _)) a c ∧
        Local.IsLocal e ∧
        a ≫ e = Sub.homOfLE DimensionTwo.Generation.noCriticalSub_le ∧
        c ≫ e = Sub.lift (Local.cellMap capCells) _ hφ := by
  let cls := frameParamsToPoint
  have hpart := fun l u ↦ Sites.mem_newPart_of_isExtremumAt (d := Index.mk 1 unitIndex)
    (z := capCells.app l u) (C := fun _ : PUnit ↦ univ) (i := cls.app l u) isOpenCondition_false
    Sites.isCentredStep_minimumStepSub Sites.minimum_data (isExtremumAt_capCells u)
  have hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight (frameParams 2)).obj d).obj l),
        Sites.minimumStepSub.Mem (((Local.cellMap capCells).app d).app l z) :=
    fun {_ _} z ↦ Sites.minimumStepSub.mem_app z.1 (hpart _ z.2).1.1
  have hcell : ∀ (l : SimplexCategoryᵒᵖ) (u : (frameParams 2).obj l),
      ¬ (Tower.pointSub (isPointProperty_isCriticalIn isOpenCondition_false)).Mem
        (((Local.cellMap capCells).app _).app l (𝟙 (Index.mk 1 unitIndex), u)) := fun l u ↦ by
    rw [Local.cellMap_app_id]
    exact (hpart l u).1.2
  obtain ⟨P, a, c, e, hP, he, hae, hce⟩ :=
    Sites.isCentredStep_minimumStepSub.exists_attached (Local.cellMap capCells) hφ hcell fun d t ↦
      Sites.isWeakEquivalence_leg_extremum isOpenCondition_false
        Sites.isCentredStep_minimumStepSub Sites.minimum_data t cls (Local.cellMap capCells) hφ
        hcell (C := fun _ : PUnit ↦ univ) (fun l u ↦ by
          rw [Local.cellMap_app_id]
          exact (isExtremumAt_capCells u).label_mem)
        isWeakEquivalence_frameParams_toPoint
        (fun _ ↦ isOpen_univ) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) fun β θ hθ _ ↦
          Sites.isContractible_extremumPart (Or.inl rfl) hθ convex_univ (c := 0) trivial
  refine ⟨_, fun z ↦ (singleSub_le_criticalSub Sites.isPartProperty_minimumStep :
    Sites.minimumStepSub ≤ DimensionTwo.Generation.minimumSub) _ (hφ z), P, a, c,
    e ≫ Sub.homOfLE (singleSub_le_criticalSub Sites.isPartProperty_minimumStep), hP,
    he.comp Sites.isLocal_minimumStepSub, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hae).trans (Sub.homOfLE_comp _ _))
  · rw [← Category.assoc, hce]
    rfl

end CobordismProgram.Oriented
