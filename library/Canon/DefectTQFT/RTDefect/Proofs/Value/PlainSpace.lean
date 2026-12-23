/-
The spaces of surfaces without circles are those of the theory on unmarked surfaces.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.RenameComp
import Canon.Lemmas.DGGPR.MappingCylinder

/-!
# Surfaces without circles

A state of a surface without circles marks nothing and its cylinder is the identity, so the space
of such a surface is that of the unmarked surface in the theory.  Under this identification the
maps of walls are their values, in particular a bordism without walls gives the map of the bordism
without ribbons, and disjoint unions give the isomorphisms of the theory.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsWallValue.plainSpaceIso`: the identification, through any state by
  `FieldTheoryResults.RTDefect.IsWallValue.plainSpaceIso_hom_eq`.
* `FieldTheoryResults.RTDefect.IsWallValue.wallMap_plainSpaceIso_of_val`,
  `FieldTheoryResults.RTDefect.IsWallValue.wallMap_plainSpaceIso`: maps of walls.
* `FieldTheoryResults.RTDefect.IsWallValue.renameMap_plainSpaceIso`,
  `FieldTheoryResults.RTDefect.IsWallValue.circleSpaceSum_plainSpaceIso`: renamings and unions.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The states of a surface without circles have no annuli. -/
theorem CircleMarks.count_eq_zero {S : BordismB.ExtendedSurface}
    {W : WallPattern θ S.surface.carrier} (hW : W.support = ∅) (a : CircleMarks W) :
    a.model.count = 0 := by
  by_contra h
  have : (a.model.annulus ⟨0, Nat.pos_of_ne_zero h⟩ (1, 0)) ∈ a.motion.last '' W.support := by
    rw [a.image_support]
    exact ⟨(⟨0, Nat.pos_of_ne_zero h⟩, 1), rfl⟩
  rw [hW, image_empty] at this
  exact this

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A state of a surface without circles has no marks. -/
theorem CircleMarks.marks_eq_empty {S : BordismB.ExtendedSurface}
    {W : WallPattern θ S.surface.carrier} (hW : W.support = ∅) (a : CircleMarks W)
    (positive : Bool) :
    (a.model.marked positive).marks = ∅ := by
  have : IsEmpty (Fin a.model.count) := by
    rw [CircleMarks.count_eq_zero hW a]
    exact Fin.isEmpty
  exact range_eq_empty _

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The decorated surface of a state without circles is the unmarked surface. -/
theorem CircleMarks.marked_eq_ofExtended {S : BordismB.ExtendedSurface}
    {W : WallPattern θ S.surface.carrier} (hW : W.support = ∅) (a : CircleMarks W) :
    a.model.marked true = DecoratedSurface.ofExtended S := by
  have := CircleMarks.marks_eq_empty hW a true
  simp only [CircleModel.marked] at this ⊢
  simp only [DecoratedSurface.ofExtended]
  congr 1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Maps of graphs without figure agree through equalities of the surfaces. -/
theorem map_eqToHom_of_figure_eq_empty (Z : RTTheory k θ D) {S S' : BordismB.ExtendedSurface}
    {m : Set (MarkedPoint C S.surface)} {m' : Set (MarkedPoint C S'.surface)} {hm hi hm' hi'}
    (h : m = ∅) (h' : m' = ∅) (eS eS') (W : BordismB S.surface S'.surface) (n : ℤ)
    (G₀ : CobordismGraph (S := ⟨S, m, hm, hi⟩) (S' := ⟨S', m', hm', hi'⟩) W)
    (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended S') W)
    (h₀ : G₀.figure = (∅, ∅)) (hG : G.figure = (∅, ∅)) :
    Z.map (S := ⟨S, m, hm, hi⟩) (T := ⟨S', m', hm', hi'⟩) ⟨W, G₀, n⟩ ≫
        eqToHom (X := Z.obj ⟨S', m', hm', hi'⟩) (Y := Z.obj (DecoratedSurface.ofExtended S')) eS' =
      eqToHom (X := Z.obj ⟨S, m, hm, hi⟩) (Y := Z.obj (DecoratedSurface.ofExtended S)) eS ≫
        Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended S')
          ⟨W, G, n⟩ := by
  subst h h'
  refine ((Category.comp_id _).trans ?_).trans (Category.id_comp _).symm
  exact Z.isGraphTQFT.1.map_congr
    (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended S') ⟨W, G₀, n⟩ ⟨W, G, n⟩
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
      ((BordismFigure.map_id_eq _).trans h₀).trans hG.symm, rfl⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cylinder without ribbons gives the identity. -/
theorem map_cylinder_eq_id (Z : RTTheory k θ D) (E : BordismB.ExtendedSurface)
    (G : CobordismGraph (S := (DecoratedSurface.ofExtended E : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended E) (cylinder E.surface))
    (hG : G.figure = (∅, ∅)) :
    Z.map (S := DecoratedSurface.ofExtended E) (T := DecoratedSurface.ofExtended E)
      ⟨cylinder E.surface, G, 0⟩ = 𝟙 _ := by
  refine Eq.trans ?_ (Z.isGraphTQFT.1.map_id _ _ (DecoratedCobordism.isMappingCylinder_plainRelabel
    (S := (DecoratedSurface.ofExtended E : DecoratedSurface C))
    (S' := DecoratedSurface.ofExtended E) rfl rfl (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _)))
  refine Z.isGraphTQFT.1.map_congr _ _ ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
    ((BordismFigure.map_id_eq _).trans hG).trans (CobordismGraph.figure_withoutRibbons
      (S := (DecoratedSurface.ofExtended E : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended E) rfl rfl _).symm,
    rfl⟩

variable {Z : RTTheory k θ D} {val : WallValues Z}

namespace IsWallValue

variable (h : IsWallValue Z val) (hne : HasStates θ) {X Y : CircleSurface θ}
include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Without walls the value is, between unmarked surfaces, the map without ribbons. -/
theorem val_comp_eqToHom_of_support_eq_empty (V : ExtendedBordismB X.surface Y.surface)
    (W : WallPattern θ V.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern) (hs : W.support = ∅)
    (hX : X.pattern.support = ∅) (hY : Y.pattern.support = ∅)
    (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern)
    (G : CobordismGraph (S := (DecoratedSurface.ofExtended X.surface : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended Y.surface) V.toBordismB) (hG : G.figure = (∅, ∅)) :
    val V W a b ≫ eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hY b)) =
      eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hX a)) ≫
        Z.map (S := DecoratedSurface.ofExtended X.surface)
          (T := DecoratedSurface.ofExtended Y.surface) ⟨V.toBordismB, G, V.weight⟩ := by
  have hf := CobordismGraph.figure_withoutRibbons (CircleMarks.marks_eq_empty hX a true)
    (CircleMarks.marks_eq_empty hY b true) V.toBordismB
  rw [h.map_plain V W a b hW hs _ hf]
  exact map_eqToHom_of_figure_eq_empty Z (CircleMarks.marks_eq_empty hX a true)
    (CircleMarks.marks_eq_empty hY b true) _ _ _ _ _ G hf hG

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Between states without circles the cylinder is the identity. -/
theorem cylinder_comp_eqToHom (hX : X.pattern.support = ∅) (a b : CircleMarks X.pattern) :
    val (idCylinder X.surface) (productPattern X.pattern) a b ≫
        eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hX b)) =
      eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hX a)) := by
  have hs : (productPattern X.pattern).support = ∅ :=
    eq_empty_of_forall_notMem fun w hw => notMem_empty _ (hX.subset hw)
  rw [h.val_comp_eqToHom_of_support_eq_empty (idCylinder X.surface) _
    (isWallBordism_productPattern X.isTameOn) hs hX hX a b
    (CobordismGraph.withoutRibbons rfl rfl _) (CobordismGraph.figure_withoutRibbons _ _ _)]
  exact (congrArg (CategoryStruct.comp _) (map_cylinder_eq_id Z X.surface _
    (CobordismGraph.figure_withoutRibbons _ _ _))).trans (Category.comp_id _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphism of a state without circles is the identity. -/
theorem stateProj_of_support_eq_empty (hX : X.pattern.support = ∅) (a : CircleMarks X.pattern) :
    stateProj val a = 𝟙 _ :=
  (cancel_mono (eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hX a)))).1
    ((h.cylinder_comp_eqToHom hX a a).trans (Category.id_comp _).symm)

/-- **The space of a surface without circles** is that of the unmarked surface. -/
def plainSpaceIso (X : CircleSurface θ) (hX : X.pattern.support = ∅) :
    circleSpace val hne X ≅ Z.obj (DecoratedSurface.ofExtended X.surface) where
  hom := chosenInclusion val hne X ≫
    eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hX (hne X).some))
  inv := eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hX (hne X).some)).symm ≫
    chosenRetraction val hne X
  hom_inv_id := by
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      h.chosenInclusion_chosenRetraction]
  inv_hom_id := by
    rw [Category.assoc, chosenRetraction_chosenInclusion_assoc,
      h.stateProj_of_support_eq_empty hX, Category.id_comp, eqToHom_trans, eqToHom_refl]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The identification is the inclusion into any state. -/
theorem plainSpaceIso_hom_eq (hX : X.pattern.support = ∅) (a : CircleMarks X.pattern) :
    (h.plainSpaceIso hne X hX).hom =
      stateInclusion val hne a ≫
        eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hX a)) := by
  rw [stateInclusion, Category.assoc, h.cylinder_comp_eqToHom hX (hne X).some a]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The map of walls between surfaces without circles** is their value in some states. -/
theorem wallMap_plainSpaceIso_of_val (V : ExtendedBordismB X.surface Y.surface)
    (W : WallPattern θ V.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern)
    (hX : X.pattern.support = ∅) (hY : Y.pattern.support = ∅)
    (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern)
    (m : Z.obj (DecoratedSurface.ofExtended X.surface) ⟶
      Z.obj (DecoratedSurface.ofExtended Y.surface))
    (hm : val V W a b ≫ eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hY b)) =
      eqToHom (congrArg Z.obj (CircleMarks.marked_eq_ofExtended hX a)) ≫ m) :
    wallMap val hne V W ≫ (h.plainSpaceIso hne Y hY).hom =
      (h.plainSpaceIso hne X hX).hom ≫ m := by
  rw [h.plainSpaceIso_hom_eq hne hY b, h.plainSpaceIso_hom_eq hne hX a,
    h.wallMap_stateInclusion_assoc hne V W hW a b, hm, Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A bordism without walls** gives the map without ribbons. -/
theorem wallMap_plainSpaceIso (V : ExtendedBordismB X.surface Y.surface)
    (W : WallPattern θ V.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern) (hs : W.support = ∅)
    (hX : X.pattern.support = ∅) (hY : Y.pattern.support = ∅)
    (G : CobordismGraph (S := (DecoratedSurface.ofExtended X.surface : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended Y.surface) V.toBordismB) (hG : G.figure = (∅, ∅)) :
    wallMap val hne V W ≫ (h.plainSpaceIso hne Y hY).hom =
      (h.plainSpaceIso hne X hX).hom ≫ Z.map (S := DecoratedSurface.ofExtended X.surface)
        (T := DecoratedSurface.ofExtended Y.surface) ⟨V.toBordismB, G, V.weight⟩ :=
  h.wallMap_plainSpaceIso_of_val hne V W hW hX hY (hne X).some (hne Y).some _
    (h.val_comp_eqToHom_of_support_eq_empty V W hW hs hX hY _ _ G hG)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An isomorphism which moves no point keeps the identification. -/
theorem renameMap_plainSpaceIso {E : BordismB.ExtendedSurface}
    {p q : WallPattern θ E.surface.carrier} {tp : p.IsTameOn 2 univ} {tq : q.IsTameOn 2 univ}
    (g : CircleIso (⟨E, p, tp⟩ : CircleSurface θ) ⟨E, q, tq⟩)
    (hg : ∀ x, g.toDiffeomorph x = x) (hp : p.support = ∅) (hq : q.support = ∅) :
    renameMap val hne g ≫ (h.plainSpaceIso hne ⟨E, q, tq⟩ hq).hom =
      (h.plainSpaceIso hne ⟨E, p, tp⟩ hp).hom := by
  obtain ⟨d, hd, hl, hc⟩ := g
  obtain rfl : d = Diffeomorph.refl _ _ _ := Diffeomorph.ext hg
  have hs : (CircleIso.pattern (⟨_, hd, hl, hc⟩ :
      CircleIso (⟨E, p, tp⟩ : CircleSurface θ) ⟨E, q, tq⟩)).support = ∅ :=
    eq_empty_of_forall_notMem fun w hw => notMem_empty _ (hq.subset hw)
  rw [renameMap, h.wallMap_plainSpaceIso hne _ _ (CircleIso.isWallBordism_pattern _) hs hp hq
    (CobordismGraph.withoutRibbons rfl rfl _) (CobordismGraph.figure_withoutRibbons _ _ _)]
  refine (congrArg ((h.plainSpaceIso hne ⟨E, p, tp⟩ hp).hom ≫ ·) ?_).trans (Category.comp_id _)
  exact Z.isGraphTQFT.1.map_id _ _ (DecoratedCobordism.isMappingCylinder_plainRelabel
    (S := (DecoratedSurface.ofExtended E : DecoratedSurface C))
    (S' := DecoratedSurface.ofExtended E) rfl rfl (Diffeomorph.refl _ _ _) hd)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Disjoint unions** give the isomorphisms of the theory. -/
theorem circleSpaceSum_plainSpaceIso (hX : X.pattern.support = ∅) (hY : Y.pattern.support = ∅)
    (hXY : (X.sum Y).pattern.support = ∅)
    (e : (DecoratedSurface.ofExtended X.surface : DecoratedSurface C).sum
      (DecoratedSurface.ofExtended Y.surface) =
        DecoratedSurface.ofExtended (X.surface.sum Y.surface)) :
    (h.circleSpaceSum val hne X Y (h.stateProj_join X Y)).hom ≫
        (h.plainSpaceIso hne (X.sum Y) hXY).hom =
      ((h.plainSpaceIso hne X hX).hom ⊗ₘ (h.plainSpaceIso hne Y hY).hom) ≫
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) := by
  let a := (hne X).some
  let b := (hne Y).some
  rw [h.plainSpaceIso_hom_eq hne hXY (sumState a b), h.circleSpaceSum_hom_stateInclusion_assoc,
    h.plainSpaceIso_hom_eq hne hX a, h.plainSpaceIso_hom_eq hne hY b,
    ← tensorHom_comp_tensorHom, Category.assoc]
  refine congrArg ((stateInclusion val hne a ⊗ₘ stateInclusion val hne b) ≫ ·) ?_
  have key : ∀ (A B : DecoratedSurface C) (U : DecoratedSurface C)
      (pA : A = DecoratedSurface.ofExtended X.surface)
      (pB : B = DecoratedSurface.ofExtended Y.surface) (r : A.sum B = U)
      (q : U = DecoratedSurface.ofExtended (X.surface.sum Y.surface)),
      ((Z.μ A B).hom ≫ eqToHom (congrArg Z.obj r)) ≫ eqToHom (congrArg Z.obj q) =
        (eqToHom (congrArg Z.obj pA) ⊗ₘ eqToHom (congrArg Z.obj pB)) ≫
          (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) := by
    intro A B U pA pB r q
    subst pA pB r
    simp
  exact key _ _ _ (CircleMarks.marked_eq_ofExtended hX a) (CircleMarks.marked_eq_ofExtended hY b)
    (marked_circleModelSum a.model b.model true).symm
    (CircleMarks.marked_eq_ofExtended (S := X.surface.sum Y.surface) hXY (sumState a b))

end IsWallValue

end FieldTheoryResults.RTDefect

end
