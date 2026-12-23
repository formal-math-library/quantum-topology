/-
The four sides of families of idle squares.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedNullTurn

/-!
# The rims of idle squares

A map out of the four sides of the unit square is a pair of rows and a pair of columns with the
same corners, and restriction to them of the maps out of the boundary is a trivial fibration. A
family of theories of curves which are a point on the empty curves gives on every idle square the
constant point on bottom and sides and the value at the arc on top, naturally in the target; for
a theory of the plane over it these are the sides of its squares.

## Main definitions

* `FusionFieldTheory.TwoDim.rimRestriction`, `squareRim`: restriction to the four sides.
* `FusionFieldTheory.TwoDim.idleRim`: **the sides of idle squares.**

## Main results

* `FusionFieldTheory.TwoDim.idleRim_postcomp`, `idleRim_comp`: naturality in the target and in
  the parameters.
* `FusionFieldTheory.TwoDim.idleValue_squareRim`: the sides of the squares of a theory.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra Canon.Bordism CobordismLow
open HigherCat hiding cellIndex pinned
open CobordismLow.Local (Index Sub unitIndex part boundary model)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.RotationSphere
open Canon (mapSpace)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.TwoDim

set_option backward.isDefEq.respectTransparency false

section Rim

variable {Z : Local.Diagram 2}

/-- Maps out of the four sides of the unit square. -/
abbrev Rims (Z : Local.Diagram 2) : SSet.{0} := mapSpace (part rim).toDiagram Z

/-- Restriction to the four sides. -/
abbrev rimRestriction (Z : Local.Diagram 2) :
    mapSpace (part (boundary 1 unitIndex)).toDiagram Z ⟶ Rims Z :=
  mapSpace.precomp (Sub.homOfLE (Local.part_mono rim_le)) Z

/-- The four sides of a square. -/
abbrev squareRim (Z : Local.Diagram 2) : ((diagramCells Z) _⦋1⦌) _⦋1⦌ ⟶ Rims Z :=
  squareBoundary Z ≫ rimRestriction Z

/-- The two rows of the sides. -/
abbrev rimRowValues (Z : Local.Diagram 2) :
    Rims Z ⟶ ((diagramCells Z) _⦋1⦌) _⦋0⦌ ⊗ ((diagramCells Z) _⦋1⦌) _⦋0⦌ :=
  mapSpace.precomp rimRows Z ≫ pairValue Z (Local.Index.mk 1 (cellIndex 1 0))

/-- The two columns of the sides. -/
abbrev rimColumnValues (Z : Local.Diagram 2) :
    Rims Z ⟶ ((diagramCells Z) _⦋0⦌) _⦋1⦌ ⊗ ((diagramCells Z) _⦋0⦌) _⦋1⦌ :=
  mapSpace.precomp rimColumns Z ≫ pairValue Z (Local.Index.mk 1 (cellIndex 0 1))

/-- The rows of the sides of a boundary are its rows. -/
@[reassoc]
theorem rimRestriction_rows : rimRestriction Z ≫ rimRowValues Z = boundaryRows Z := by
  simp only [pairValue, boundaryRows, comp_lift, sideValue, ← Category.assoc,
    ← Canon.mapSpace.precomp_comp]
  rfl

/-- The columns of the sides of a boundary are its columns. -/
@[reassoc]
theorem rimRestriction_columns : rimRestriction Z ≫ rimColumnValues Z = boundaryColumns Z := by
  simp only [pairValue, boundaryColumns, comp_lift, sideValue, ← Category.assoc,
    ← Canon.mapSpace.precomp_comp]
  rfl

/-- The rows of the sides of a square are its rows. -/
theorem squareRim_rows : squareRim Z ≫ rimRowValues Z = squareRows (diagramCells Z) := by
  rw [Category.assoc, rimRestriction_rows, squareBoundary_rows]

/-- The columns of the sides of a square are its columns. -/
theorem squareRim_columns :
    squareRim Z ≫ rimColumnValues Z = squareColumns (diagramCells Z) (op ⦋1⦌) := by
  rw [Category.assoc, rimRestriction_columns, squareBoundary_columns]

/-- Sides agree when their rows and their columns do. -/
theorem hom_ext_rims {P : SSet.{0}} {a b : P ⟶ Rims Z}
    (hr : a ≫ rimRowValues Z = b ≫ rimRowValues Z)
    (hc : a ≫ rimColumnValues Z = b ≫ rimColumnValues Z) : a = b := by
  have := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 1 0))
  have := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 0 1))
  refine (mapSpace.isPullback_precomp isPushout_rim Z).flip.hom_ext
    ((cancel_mono (pairValue Z _)).1 ?_) ((cancel_mono (pairValue Z _)).1 ?_)
  · rw [Category.assoc, Category.assoc]
    exact hr
  · rw [Category.assoc, Category.assoc]
    exact hc

/-- Rows and columns with the same corners are sides. -/
theorem exists_rims {P : SSet.{0}}
    (r : P ⟶ ((diagramCells Z) _⦋1⦌) _⦋0⦌ ⊗ ((diagramCells Z) _⦋1⦌) _⦋0⦌)
    (c : P ⟶ ((diagramCells Z) _⦋0⦌) _⦋1⦌ ⊗ ((diagramCells Z) _⦋0⦌) _⦋1⦌)
    (h : r ≫ edgeVertices (diagramCells Z) = c ≫ columnVertices (diagramCells Z)) :
    ∃ a : P ⟶ Rims Z, a ≫ rimRowValues Z = r ∧ a ≫ rimColumnValues Z = c := by
  have i₁₀ := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 1 0))
  have i₀₁ := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 0 1))
  have := mono_cornerValue Z
  have pb := (mapSpace.isPullback_precomp isPushout_rim Z).flip
  let r' := r ≫ @inv _ _ _ _ (pairValue Z (Local.Index.mk 1 (cellIndex 1 0))) i₁₀
  let c' := c ≫ @inv _ _ _ _ (pairValue Z (Local.Index.mk 1 (cellIndex 0 1))) i₀₁
  have hr : r' ≫ pairValue Z _ = r :=
    (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _ i₁₀)).trans
      (Category.comp_id _))
  have hc : c' ≫ pairValue Z _ = c :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _ i₀₁)).trans
      (Category.comp_id _))
  have w : r' ≫ mapSpace.precomp cornerRows Z = c' ≫ mapSpace.precomp cornerColumns Z :=
    (cancel_mono (cornerValue Z)).1 ((Category.assoc _ _ _).trans
      ((congrArg (r' ≫ ·) (precomp_cornerRows Z)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hr).trans (h.trans ((congrArg (· ≫ _) hc).symm.trans
          ((Category.assoc _ _ _).trans ((congrArg (c' ≫ ·) (precomp_cornerColumns Z)).symm.trans
            (Category.assoc _ _ _).symm))))))))
  exact ⟨pb.lift r' c' w, by rw [← Category.assoc, pb.lift_fst, hr],
    by rw [← Category.assoc, pb.lift_snd, hc]⟩

/-- Restriction to the four sides is a fibration. -/
theorem fibration_rimRestriction (hF : Canon.IsInjectivelyFibrant Z) :
    Fibration (rimRestriction Z) :=
  Canon.mapSpace.fibration_precomp _ hF

/-- Restriction to the four sides is a weak equivalence. -/
theorem isWeakEquivalence_rimRestriction (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    HigherCat.IsWeakEquivalence (rimRestriction Z) :=
  (Bridge.isWeakEquivalence_iff _).1 (isLocal_rim.isWeakEquivalence_precomp_of_fibrant hF
    (Local.isTarget_of_isSymmetricMonoidalComplete hZ))

/-- Maps of targets commute with restriction to the sides. -/
theorem rimRestriction_postcomp {Z' : Local.Diagram 2} (β : Z ⟶ Z') :
    rimRestriction Z ≫ mapSpace.postcomp _ β =
      mapSpace.postcomp _ β ≫ rimRestriction Z' :=
  rfl

end Rim

/-- The value at an element of a family of maps. -/
theorem precomp_evalCorep_family {J : Type} [SmallCategory J] {F Z : J ⥤ SSet.{0}}
    {K : SSet.{0}} (φ : K ⟶ mapSpace F Z) {d : J} (k : mapSpace.corep d ⟶ F) :
    φ ≫ mapSpace.precomp k Z ≫ (mapSpace.evalCorep d Z).hom =
      lift (SSet.const ((k.app d).app (op ⦋0⦌) (𝟙 d))) (𝟙 K) ≫
        (mapSpace.homEquiv φ).app d := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  refine congrArg (fun y ↦ ((φ.app l t).app d).app l (y, mapSpace.idSimplex l)) ?_
  exact NatTrans.naturality_apply (k.app d) (SimplexCategory.const l.unop ⦋0⦌ 0).op (𝟙 d)

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {T : SSet.{0}}

/-- The values of a point at cells, moved along a map of indices. -/
theorem map_pointValue {Z : Local.Diagram 2} (π : pointDiagram ⟶ Z) {d d' : Index 2}
    (f : d ⟶ d') :
    (Z.map f).app (op ⦋0⦌) ((π.app d).app (op ⦋0⦌) HigherCat.pointVertex) =
      (π.app d').app (op ⦋0⦌) HigherCat.pointVertex :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (π.naturality f) (op ⦋0⦌))
    HigherCat.pointVertex).symm

section Family

variable {W : (forgetLast ⋙ fieldBord (frameType 1 1)) ⋙ tensorRight T ⟶ model C}
  {π : pointDiagram ⟶ model C}
  (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ W =
    Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π)

include hW in
/-- The values of the family on curves without points are the point. -/
theorem family_app_emptyCurves {S : SSet.{0}} {d : Index 2}
    (y : S ⟶ (forgetLast ⋙ fieldBord (frameType 1 1)).obj d)
    (hy : ∀ L (s : S.obj L), emptyCurves.Mem (y.app L s)) :
    y ▷ T ≫ W.app d = SSet.const ((π.app d).app (op ⦋0⦌) HigherCat.pointVertex) := by
  let l : S ⟶ emptyCurves.toDiagram.obj d :=
    SSet.Subcomplex.lift y fun L ↦ by
      rintro _ ⟨s, rfl⟩
      exact hy L s
  change l ▷ T ≫ (Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ W).app d = _
  rw [hW, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext
      ((l ▷ T ≫ (Canon.mapSpace.proj _ T).app d) ≫ (toPoint emptyCurves.toDiagram).app d)
      (SSet.const (HigherCat.pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌))]
  exact SSet.const_comp _ _

include hW in
/-- The two ends of the values on closed arcs are the point. -/
theorem closedArcs_endVertex (i : Fin 2) :
    (closedArcs.ι ▷ T ≫ W.app (Local.Index.mk 1 (cellIndex 1 0))) ≫
        (model C).map (endVertex i) =
      SSet.const (pointCell π 0 0) := by
  rw [Category.assoc, ← W.naturality (endVertex i), Functor.comp_map]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
    (family_app_emptyCurves hW
      (closedArcs.ι ≫ (forgetLast ⋙ fieldBord (frameType 1 1)).map (endVertex i))
      fun L s ↦ s.2 i))
  exact congrArg (· ≫ _) (comp_whiskerRight _ _ _).symm

include hW in
/-- The constant point on bottom and sides and the values on the arcs have the same corners. -/
theorem exists_idleRim :
    ∃ a : (idleSquares : SSet.{0}) ⊗ T ⟶ Rims (model C),
      a ≫ rimRowValues (model C) = lift (SSet.const (pointCell π 1 0))
          (topCut ▷ T ≫ closedArcs.ι ▷ T ≫ W.app (Local.Index.mk 1 (cellIndex 1 0))) ∧
        a ≫ rimColumnValues (model C) =
          lift (SSet.const (pointCell π 0 1)) (SSet.const (pointCell π 0 1)) := by
  have hp : ∀ {a b a' b' : ℕ} (f : Local.Index.mk 1 (cellIndex a b) ⟶
      Local.Index.mk 1 (cellIndex a' b')) {S : SSet.{0}},
      (SSet.const (pointCell π a b) : S ⟶ _) ≫ (model C).map f =
        SSet.const (pointCell π a' b') :=
    fun f _ ↦ (SSet.const_comp _ _).trans (congrArg SSet.const (map_pointValue π f))
  refine exists_rims _ _ ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, lift_map, comp_lift]
    exact congrArg₂ lift ((hp _).trans (hp _).symm) ((hp _).trans (hp _).symm)
  · simp only [Category.assoc, lift_snd, lift_map, comp_lift]
    have h : ∀ i : Fin 2, topCut ▷ T ≫ closedArcs.ι ▷ T ≫
        W.app (Local.Index.mk 1 (cellIndex 1 0)) ≫ (model C).map (endVertex i) =
          SSet.const (pointCell π 0 0) := fun i ↦ by
      have h' := congrArg (topCut ▷ T ≫ ·) (closedArcs_endVertex hW i)
      simpa only [Category.assoc, SSet.comp_const] using h'
    exact congrArg₂ lift ((h 0).trans (hp _).symm) ((h 1).trans (hp _).symm)

/-- **The sides of idle squares** at a family of theories of curves. -/
def idleRim : (idleSquares : SSet.{0}) ⊗ T ⟶ Rims (model C) :=
  (exists_idleRim hW).choose

/-- Bottom: the point; top: the values on the arcs. -/
theorem idleRim_rows :
    idleRim hW ≫ rimRowValues (model C) = lift (SSet.const (pointCell π 1 0))
      (topCut ▷ T ≫ closedArcs.ι ▷ T ≫ W.app (Local.Index.mk 1 (cellIndex 1 0))) :=
  (exists_idleRim hW).choose_spec.1

/-- The columns are the point. -/
theorem idleRim_columns :
    idleRim hW ≫ rimColumnValues (model C) =
      lift (SSet.const (pointCell π 0 1)) (SSet.const (pointCell π 0 1)) :=
  (exists_idleRim hW).choose_spec.2

/-- Maps of targets take the sides of idle squares to those of the image family. -/
theorem idleRim_postcomp (β : model C ⟶ model C')
    {W' : (forgetLast ⋙ fieldBord (frameType 1 1)) ⋙ tensorRight T ⟶ model C'}
    (hWW : W ≫ β = W')
    (hW' : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ W' =
      Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π ≫ β) :
    idleRim hW ≫ mapSpace.postcomp _ β = idleRim hW' := by
  subst hWW
  have hr : mapSpace.postcomp (part rim).toDiagram β ≫ rimRowValues (model C') =
      rimRowValues (model C) ≫
        (β.app (Local.Index.mk 1 (cellIndex 1 0)) ⊗ₘ β.app (Local.Index.mk 1 (cellIndex 1 0))) := by
    simp only [rimRowValues, pairValue, comp_lift, lift_map, Category.assoc]
    rfl
  have hc : mapSpace.postcomp (part rim).toDiagram β ≫ rimColumnValues (model C') =
      rimColumnValues (model C) ≫
        (β.app (Local.Index.mk 1 (cellIndex 0 1)) ⊗ₘ β.app (Local.Index.mk 1 (cellIndex 0 1))) := by
    simp only [rimColumnValues, pairValue, comp_lift, lift_map, Category.assoc]
    rfl
  refine hom_ext_rims ?_ ?_
  · rw [Category.assoc, hr, ← Category.assoc, idleRim_rows, idleRim_rows, lift_map,
      SSet.const_comp]
    simp only [Category.assoc]
    rfl
  · rw [Category.assoc, hc, ← Category.assoc, idleRim_columns, idleRim_columns, lift_map,
      SSet.const_comp]
    rfl

/-- Maps of parameters take the sides of idle squares to those of the restricted family. -/
theorem idleRim_comp {T' : SSet.{0}} (f : T' ⟶ T)
    {W' : (forgetLast ⋙ fieldBord (frameType 1 1)) ⋙ tensorRight T' ⟶ model C}
    (hWW : Functor.whiskerLeft (forgetLast ⋙ fieldBord (frameType 1 1))
      ((tensoringRight SSet.{0}).map f) ≫ W = W')
    (hW' : Functor.whiskerRight emptyCurves.ι (tensorRight T') ≫ W' =
      Canon.mapSpace.proj _ T' ≫ toPoint emptyCurves.toDiagram ≫ π) :
    (idleSquares : SSet.{0}) ◁ f ≫ idleRim hW = idleRim hW' := by
  subst hWW
  refine hom_ext_rims ?_ ?_
  · rw [Category.assoc, idleRim_rows, idleRim_rows, comp_lift, SSet.comp_const,
      whisker_exchange_assoc, whisker_exchange_assoc]
    rfl
  · rw [Category.assoc, idleRim_columns, idleRim_columns, comp_lift, SSet.comp_const]

end Family

/-- **The sides of the squares of a theory of the plane** over a theory of curves are those of
its constant family. -/
theorem idleValue_squareRim {g : planeRegular.toDiagram ⟶ model C}
    {t : fieldBord (frameType 2 2) ⟶ model C} (htg : planeRegular.ι ≫ t = g)
    {π : pointDiagram ⟶ model C}
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫
        Canon.mapSpace.proj _ T ≫ strictHom u =
      Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π) :
    fst _ _ ≫ idleValue t ≫ squareRim (model C) = idleRim hW := by
  have hi : ∀ {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
      (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (squareFace α β) ∈
        boundary 1 unitIndex),
      IsOuterFace (squareFace α β) →
      idleValue t ≫ (model C).map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
          ((α, β) : ((⦋a⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))) =
        SSet.const (pointCell π a b) :=
    fun α β h ho ↦ (idleValue_face htg α β h).trans (idleFace_app_outer he _ h ho)
  refine hom_ext_rims ?_ ?_
  · rw [Category.assoc, Category.assoc, squareRim_rows, idleRim_rows, comp_lift, comp_lift]
    refine congrArg₂ lift ?_ ?_
    · exact (congrArg (fst _ _ ≫ ·) (hi (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (squareFace_mem_boundary (.inr (not_surjective_const 0)))
        (.inl fun _ ↦ rfl))).trans (SSet.comp_const _ _)
    · refine (congrArg (fst _ _ ≫ ·) ((idleValue_face htg (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) topFace_mem).trans
          (congrArg (_ ≫ ·) (app_eq_levelCut_comp hcut 1)))).trans ?_
      rw [← Category.assoc (idleFace _ _), ← topCut_ι, Category.assoc]
      rfl
  · rw [Category.assoc, Category.assoc, squareRim_columns, idleRim_columns, comp_lift, comp_lift]
    refine congrArg₂ lift ?_ ?_ <;>
      refine (congrArg (fst _ _ ≫ ·) ?_).trans (SSet.comp_const _ _)
    · exact hi (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌)
        (squareFace_mem_boundary (.inl (not_surjective_const 0))) (.inr ⟨0, fun _ ↦ rfl⟩)
    · exact hi (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
        (squareFace_mem_boundary (.inl (not_surjective_const 1))) (.inr ⟨1, fun _ ↦ rfl⟩)

end FusionFieldTheory.TwoDim
