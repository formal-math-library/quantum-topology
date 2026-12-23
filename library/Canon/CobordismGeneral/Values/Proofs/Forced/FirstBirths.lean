import Canon.CobordismGeneral.Values.Proofs.Classes.Families
import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredRegion

/-!
# The first births force units, in any number of directions

Let a member of a family of old data extend to a configuration of a cancelling pair and let a
mirrored configuration have the same corner up to components, the regular boxes and long boxes of
both coming from a diagram constant in the last direction and their bottom and top being idle.
Then every theory has a unit on that member, as soon as the target has adjoints.

## Main definitions

* `CobordismGeneral.Values.HasIdleEdge`: a degenerate value on an edge, up to components.
* `CobordismGeneral.Values.IsBirthMember`, `IsMirroredMember`: the conditions on both members.

## Main results

* `CobordismGeneral.Values.isUnitConfiguration_of_mirrored`
* `CobordismGeneral.Values.mk_mem_classesOver_unitClasses_of_mirrored`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

section

variable {R Y Z : Local.Diagram 2} {s : LowerSet (Local.Face 1 Local.pairIndex)}

/-- The value on an edge in the first direction is degenerate, up to components. -/
def HasIdleEdge (v : (Local.part s).toDiagram ⟶ Y) (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋0⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 0)) (pairFace α β) ∈ s) : Prop :=
  ∃ x : (Y.obj (Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌,
    SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
      SSet.π₀.mk ((Y.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))))).app (op ⦋0⦌) x)

/-- Maps have degenerate values on idle edges, up to components. -/
theorem HasIdleEdge.exists_π₀_mk_cellValue {v : (Local.part s).toDiagram ⟶ Y} {α : ⦋1⦌ ⟶ ⦋3⦌}
    {β : ⦋0⦌ ⟶ ⦋2⦌} {h} (hv : HasIdleEdge v α β h) (f : Y ⟶ Z) :
    ∃ x : levelPoint (diagramCells Z) 0,
      SSet.π₀.mk (cellValue ((mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f)) α β h) =
        SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x) := by
  obtain ⟨x, hx⟩ := hv
  refine ⟨(f.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) x, ?_⟩
  have e := congrArg (SSet.mapπ₀ (f.app _)) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e.trans (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality _) (op ⦋0⦌)) x))

/-- A configuration of a cancelling pair with regular boxes and long box from `g` and idle bottom
and top. -/
structure IsBirthMember (v : (Local.part Local.pairRegion).toDiagram ⟶ Y) (g : R ⟶ Y) : Prop where
  /-- The lower left box. -/
  left : ∃ z, SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (SimplexCategory.δ (2 : Fin 3)), pairFace_mem (by decide) (by decide)⟩) =
    SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)
  /-- The upper right box. -/
  right : ∃ z, SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.δ (0 : Fin 3)), pairFace_mem (by decide) (by decide)⟩) =
    SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)
  /-- The long box. -/
  long : ∃ z, SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3)), pairFace_mem (by decide) (by decide)⟩) =
    SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)
  /-- The bottom of the lower right box. -/
  bottom : HasIdleEdge v (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))
  /-- The top of the upper left box. -/
  top : HasIdleEdge v (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem (by decide) (by decide))

/-- A mirrored configuration with regular boxes and long box from `g` and idle bottom and top. -/
structure IsMirroredMember (v : (Local.part mirrorRegion).toDiagram ⟶ Y) (g : R ⟶ Y) : Prop where
  /-- The lower right box. -/
  right : ∃ z, SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.δ (2 : Fin 3)), pairFace_mem_mirror (by decide) (by decide)⟩) =
    SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)
  /-- The upper left box. -/
  left : ∃ z, SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (SimplexCategory.δ (0 : Fin 3)), pairFace_mem_mirror (by decide) (by decide)⟩) =
    SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)
  /-- The long box. -/
  long : ∃ z, SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3)), pairFace_mem_mirror (by decide) (by decide)⟩) =
    SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)
  /-- The bottom of the lower left box. -/
  bottom : HasIdleEdge v (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_mirror (by decide) (by decide))
  /-- The top of the upper right box. -/
  top : HasIdleEdge v (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_mirror (by decide) (by decide))

/-- **Two members with one corner force a unit**, when all morphisms are adjointable. -/
theorem isUnitConfiguration_of_mirrored (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (hadj : ∀ q : levelPoint (diagramCells Z) 1, IsAdjointable (diagramCells Z) q)
    (hR : IsConstantLast R) {g : R ⟶ Y} {v : (Local.part Local.pairRegion).toDiagram ⟶ Y}
    (hv : IsBirthMember v g) {v' : (Local.part mirrorRegion).toDiagram ⟶ Y}
    (hv' : IsMirroredMember v' g)
    (e : SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ v')) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫ v)))
    (f : Y ⟶ Z) :
    IsUnitConfiguration (oldPart ((mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f))) hZ := by
  have hiso : ∀ {s : LowerSet (Local.Face 1 Local.pairIndex)}
      (u : (Local.part s).toDiagram ⟶ Y) {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {h}
      {z : (R.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌},
      SSet.π₀.mk ((u.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
          SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) →
        (HoArrow.ofEdge
          (cellValue ((mapSpace.precomp u Z).app (op ⦋0⦌) (mapSpace.ofHom f)) α β h)).IsIso :=
    fun {_} u {_ _ h _} hz ↦ isIso_ofEdge_cellValue_precomp hZ u _ h hR g hz
  have hcap := isSurjectiveCorner_cornerShift hF hZ
    ((mapSpace.precomp v' Z).app (op ⦋0⦌) (mapSpace.ofHom f)) (hiso v' hv'.right.choose_spec)
    (hiso v' hv'.left.choose_spec) (hiso v' hv'.long.choose_spec)
    (hv'.bottom.exists_π₀_mk_cellValue f).choose_spec
    (hv'.top.exists_π₀_mk_cellValue f).choose_spec
  refine isUnitConfiguration_of_surjectiveCap
    (y := (mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f)) (hZ := hZ) hF
    (hiso v hv.left.choose_spec)
    (hiso v hv.right.choose_spec) (hiso v hv.long.choose_spec)
    (hv.bottom.exists_π₀_mk_cellValue f).choose_spec
    (hv.top.exists_π₀_mk_cellValue f).choose_spec (hadj _) (HasSurjectiveCap.of_π₀_eq hcap hF ?_)
  simp only [regionCorner, mapSpace.precomp_ofHom, ← Category.assoc]
  exact mapSpace.π₀_mk_ofHom_comp_right e f

end

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)} {R Y : Local.Diagram (j + 2)}

/-- **A member with a mirrored one has a unit in every theory.** -/
theorem mk_mem_classesOver_unitClasses_of_mirrored (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) (hR : IsConstantLast R) {g : R ⟶ Y}
    {v : cubePart j Local.pairRegion ⟶ Y}
    (hv : IsBirthMember (toLastTwo j v) (Functor.whiskerLeft (lastTwo j) g))
    {v' : (Local.part mirrorRegion).toDiagram ⟶ lastTwo j ⋙ Y}
    (hv' : IsMirroredMember v' (Functor.whiskerLeft (lastTwo j) g))
    (e : SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ v')) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫ toLastTwo j v)))
    (y : (mapSpace Y (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ Local.classesOver
      (cubePartMap j (Local.pairOld_le.trans Local.pairCell_le) ≫ v) (unitClasses hC) := by
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective y
  rw [Local.mk_mem_classesOver, mk_mem_unitClasses_iff,
    mapSpace.precomp_comp (cubePartMap j (Local.pairOld_le.trans Local.pairCell_le)) v,
    NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, cubePartMap_readPart,
    NatTrans.comp_app_apply, readPart_precomp_ofHom]
  exact ⟨_, rfl, isUnitConfiguration_of_mirrored (isInjectivelyFibrant_lastTwo_model hC)
    (isSymmetricMonoidalComplete_lastTwo_model hC) (isAdjointable_lastTwo hC hA) hR.lastTwo
    hv hv' e _⟩

end CobordismGeneral.Values

end
