import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachPath
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.CornerPath
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Attached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Contractible

/-!
# The cap is attached to the bordisms without critical points

The bordisms with minima are, up to a local map, those without critical points with the corner of
a birth of indices zero and one attached along its boundary.  The square of the corner is joined
among bordisms with minima, its boundary staying without critical points, to a minimum, which the
step of minima attaches.

## Main definitions

* `CobordismLow.Sites.cornerCap`, `cornerCapBoundary`: the corner over one direction.

## Main results

* `CobordismLow.Sites.exists_attached_cornerCap`: the corner is attached.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (Index Sub unitIndex part corep boundary insertParam)

noncomputable section

namespace CobordismLow.Local

variable {N : ℕ}

/-- A parameter in a point is an isomorphism. -/
theorem isIso_insertParam_of_subsingleton (X : Diagram N) {L : SSet.{0}}
    [∀ l, Subsingleton (L.obj l)] (t : L _⦋0⦌) : IsIso (insertParam X t) :=
  ⟨⟨{ app := fun d ↦ CartesianMonoidalCategory.fst (X.obj d) L
      naturality := fun _ _ a ↦ by simp },
    NatTrans.ext (funext fun d ↦ CartesianMonoidalCategory.lift_fst _ _),
    by ext d l z; exact Prod.ext rfl (Subsingleton.elim (α := L.obj l) _ _)⟩⟩

/-- Maps out of a corepresentable diagram which agree at the identity are equal. -/
theorem corep_hom_ext {F : Diagram N} {d : Index N} {f g : corep d ⟶ F}
    (h : (f.app d).app (op ⦋0⦌) (𝟙 d) = (g.app d).app (op ⦋0⦌) (𝟙 d)) : f = g := by
  refine NatTrans.ext (funext fun e ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
  have key : ∀ k : corep d ⟶ F, (k.app e).app l u = (F.map u).app l
      ((F.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op ((k.app d).app (op ⦋0⦌) (𝟙 d))) :=
    fun k ↦ ((congrArg ((k.app e).app l) (Category.id_comp (X := d) u).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (k.naturality u) l) (𝟙 d))).trans
        (congrArg ((F.map u).app l)
          (NatTrans.naturality_apply (k.app d) (SimplexCategory.const l.unop ⦋0⦌ 0).op (𝟙 d)))
  rw [key f, key g, h]

end CobordismLow.Local

namespace CobordismLow.Sites

open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub)
open CobordismLow.Slices (Directions directionSimplices)

/-- Equal maps of diagrams agree at each simplex. -/
private theorem app_congr {N : ℕ} {F G : Local.Diagram N} {f g : F ⟶ G} (h : f = g)
    (d : Local.Index N) (l : SimplexCategoryᵒᵖ) (z : (F.obj d).obj l) :
    (f.app d).app l z = (g.app d).app l z := by
  rw [h]

/-- Maps into a part of a diagram which agree in the diagram are equal. -/
private theorem sub_hom_ext {N : ℕ} {F G : Local.Diagram N} {S : Local.Sub F}
    {f g : G ⟶ S.toDiagram}
    (h : ∀ (d : Local.Index N) (l : SimplexCategoryᵒᵖ) (z : (G.obj d).obj l),
      ((f ≫ S.ι).app d).app l z = ((g ≫ S.ι).app d).app l z) : f = g :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (h d l z))

/-- The point of a vertex of the directions. -/
def directionPoint (s : directionSimplices _⦋0⦌) : Directions :=
  (stdReading Directions).read s (stdSimplex.vertex 0)

/-- A vertex of the directions is read as its point. -/
theorem read_eq_directionPoint (s : directionSimplices _⦋0⦌) :
    (stdReading Directions).read s = ContinuousMap.const _ (directionPoint s) :=
  ContinuousMap.ext fun _ ↦ congrArg ((stdReading Directions).read s) (Subsingleton.elim _ _)

/-- **The cap**: the corner of the births of indices zero and one over one direction. -/
def cornerCap (s : directionSimplices _⦋0⦌) :
    (part Local.pairCorner).toDiagram ⟶ minimumSub.toDiagram :=
  Sub.homOfLE (Local.part_mono Local.pairCorner_le_old) ≫
    insertParam (part Local.pairOld).toDiagram s ≫ birthZeroOneOld

/-- The boundary of the cap has no critical points. -/
def cornerCapBoundary (s : directionSimplices _⦋0⦌) :
    (part Local.cornerBoundary).toDiagram ⟶ noCriticalSub.toDiagram :=
  Sub.lift (Sub.homOfLE (Local.part_mono Local.cornerBoundary_le) ≫ cornerCap s ≫ minimumSub.ι) _
    fun z ↦ rotatedFrames.pairMap_mem_noCriticalSub_cornerBoundary (stdReading Directions) _ z.2

/-- The boundary of the cap is that of the cap. -/
theorem cornerCapBoundary_comp (s : directionSimplices _⦋0⦌) :
    cornerCapBoundary s ≫ Sub.homOfLE noCriticalSub_le =
      Sub.homOfLE (Local.part_mono Local.cornerBoundary_le) ≫ cornerCap s :=
  sub_hom_ext fun _ _ _ ↦ rfl

/-- The cell of the end of the path of a corner is that path at its end. -/
theorem insertParam_cellMap_cornerEnd (p : Directions) :
    insertParam (corep (Index.mk 1 unitIndex))
        (PUnit.unit : (Canon.discreteSSet.{0} PUnit) _⦋0⦌) ≫
      Local.cellMap (memberCell (rotatedFrames.cornerEnd p)) =
      insertParam (corep (Index.mk 1 unitIndex))
        (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
          rotatedFrames.cornerPath p :=
  Local.corep_hom_ext (((Local.cellMap_app_id (memberCell (rotatedFrames.cornerEnd p))
    (op ⦋0⦌) PUnit.unit).trans (by
      show ((Opens.fieldBord labelType).obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        Functor.map_id_apply])).trans
      (rotatedFrames.cornerPath_end p).symm)

/-- **The cap is attached.** The bordisms with minima are, up to a local map, those without
critical points with the corner attached along its boundary. -/
theorem exists_attached_cornerCap
    (s : directionSimplices _⦋0⦌) :
    ∃ (P : Local.Diagram 2) (a : noCriticalSub.toDiagram ⟶ P)
      (c : (part Local.pairCorner).toDiagram ⟶ P) (e : P ⟶ minimumSub.toDiagram),
      IsPushout (cornerCapBoundary s) (Sub.homOfLE (Local.part_mono Local.cornerBoundary_le))
          a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE noCriticalSub_le ∧ c ≫ e = cornerCap s := by
  obtain ⟨w, k, hw, hk, sq⟩ := Local.exists_isPushout_pairCorner
  set p := directionPoint s
  let Δ₁ : SSet.{0} := Δ[1]
  let t₀ : Δ₁ _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let t₁ : Δ₁ _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let ιB := (part (boundary 1 unitIndex)).ι
  let x : corep (Index.mk 1 unitIndex) ⋙ tensorRight Δ₁ ⟶ minimumSub.toDiagram :=
    Sub.lift (rotatedFrames.cornerPath p) _ fun y ↦ rotatedFrames.cornerPath_mem_minimumSub p y
  let v : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight Δ₁ ⟶ noCriticalSub.toDiagram :=
    Sub.lift (Functor.whiskerRight ιB (tensorRight Δ₁) ≫ rotatedFrames.cornerPath p) _
      fun y ↦ rotatedFrames.cornerPath_mem_noCriticalSub p _ y.1.2
  have hv : v ≫ Sub.homOfLE noCriticalSub_le = Functor.whiskerRight ιB (tensorRight Δ₁) ≫ x :=
    sub_hom_ext fun _ _ _ ↦ rfl
  -- the end of the path is the cell of a minimum
  obtain ⟨hB, hφ, P, a, c, e, hP, he, hae, hce⟩ := exists_attached_minimumStepSub
    (rotatedFrames.isExtremumAt_cornerEnd p)
    fun hC hc _ _ _ hθ ↦ isContractible_extremumPart (Or.inl rfl) hθ hC hc
  let D : SSet.{0} := Canon.discreteSSet PUnit
  let pt : D _⦋0⦌ := PUnit.unit
  have hmember := insertParam_cellMap_cornerEnd p
  have : Subsingleton PUnit := inferInstance
  have h₁ : ∃ (P : Local.Diagram 2) (a : noCriticalSub.toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⟶ P) (e : P ⟶ minimumSub.toDiagram),
      IsPushout (insertParam _ t₁ ≫ v) ιB a c ∧ Local.IsLocal e ∧
        a ≫ e = Sub.homOfLE noCriticalSub_le ∧ c ≫ e = insertParam _ t₁ ≫ x := by
    have : ∀ l, Subsingleton (D.obj l) := fun _ ↦ inferInstanceAs (Subsingleton PUnit)
    have := Local.isIso_insertParam_of_subsingleton
      (part (boundary 1 unitIndex)).toDiagram pt
    have := Local.isIso_insertParam_of_subsingleton (corep (Index.mk 1 unitIndex)) pt
    refine ⟨P, a, insertParam _ pt ≫ c, e, ?_, he, hae, ?_⟩
    · have sq' : IsPushout (insertParam (part (boundary 1 unitIndex)).toDiagram pt) ιB
          (Functor.whiskerRight ιB (tensorRight D))
          (insertParam (corep (Index.mk 1 unitIndex)) pt) :=
        IsPushout.of_horiz_isIso ⟨(Local.insertParam_naturality ιB pt).symm⟩
      have ev : insertParam (part (boundary 1 unitIndex)).toDiagram t₁ ≫ v =
          insertParam (part (boundary 1 unitIndex)).toDiagram pt ≫ Sub.lift
            (Functor.whiskerRight ιB (tensorRight D) ≫
              Local.cellMap (memberCell (rotatedFrames.cornerEnd p))) noCriticalSub hB :=
        have key : (insertParam _ t₁ ≫ Functor.whiskerRight ιB (tensorRight Δ₁)) ≫
            rotatedFrames.cornerPath p = (insertParam _ pt ≫ Functor.whiskerRight ιB
              (tensorRight D)) ≫ Local.cellMap (memberCell (rotatedFrames.cornerEnd p)) := by
          rw [← Local.insertParam_naturality, ← Local.insertParam_naturality, Category.assoc,
            Category.assoc, hmember]
        sub_hom_ext fun d l z ↦ (app_congr key d l z :)
      rw [ev]
      exact sq'.paste_horiz hP
    · rw [Category.assoc, hce]
      exact sub_hom_ext fun d l z ↦ (app_congr hmember d l z :)
  have h₀ := Local.exists_attached_of_path v x hv t₁ t₀ h₁
  have hcap : insertParam (corep (Index.mk 1 unitIndex)) t₀ ≫ x = k ≫ cornerCap s :=
    sub_hom_ext fun d l z ↦ (app_congr (rotatedFrames.cornerPath_start p
      (stdReading Directions) (k ≫ Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))))
      (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        by exact (app_congr hk d l z :))) s
      (read_eq_directionPoint s)) d l z :)
  refine Local.exists_attached_of_isPushout sq (cornerCapBoundary_comp s) ?_
  obtain ⟨Q, a', c', e', hQ, he', hae', hce'⟩ := h₀
  refine ⟨Q, a', c', e', ?_, he', hae', hce'.trans hcap⟩
  have key : (w ≫ Sub.homOfLE (Local.part_mono Local.cornerBoundary_le)) ≫ cornerCap s =
      (insertParam _ t₀ ≫ Functor.whiskerRight ιB (tensorRight Δ₁)) ≫ x := by
    rw [sq.w, ← Local.insertParam_naturality, Category.assoc, Category.assoc, hcap]
  have e₀ : w ≫ cornerCapBoundary s = insertParam _ t₀ ≫ v :=
    sub_hom_ext fun d l z ↦ (congrArg Subtype.val (app_congr key d l z) :)
  rw [e₀]
  exact hQ

end CobordismLow.Sites
