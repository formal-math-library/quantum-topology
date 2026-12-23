/-
Coherence of the spaces of disjoint unions of surfaces with circles.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.IsoOperators
import Canon.DefectTQFT.RTDefect.Proofs.Value.RenameComp

/-!
# Coherence of disjoint unions

The isomorphisms of the spaces of disjoint unions of surfaces with circles are associative,
symmetric and unital, the canonical diffeomorphisms acting through their maps and the space of a
surface without points through its coordinate.

## Main definitions and results

* `FieldTheoryResults.RTDefect.CircleIso.sumAssoc`, `FieldTheoryResults.RTDefect.CircleIso.sumComm`,
  `FieldTheoryResults.RTDefect.CircleIso.emptyUnion`, `FieldTheoryResults.RTDefect.CircleIso.unionEmpty`: the
  canonical isomorphisms.
* `FieldTheoryResults.RTDefect.IsWallValue.circleSpaceSum_assoc`,
  `FieldTheoryResults.RTDefect.IsWallValue.circleSpaceSum_comm`,
  `FieldTheoryResults.RTDefect.IsWallValue.circleSpaceSum_emptyUnion`,
  `FieldTheoryResults.RTDefect.IsWallValue.circleSpaceSum_unionEmpty`: coherence.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- Motions with the same homeomorphisms are equal. -/
theorem motion_ext {X : Type*} [TopologicalSpace X] {m m' : Motion X}
    (h : ∀ s x, m.toHomeomorph s x = m'.toHomeomorph s x) : m = m' := by
  obtain ⟨f, _, _⟩ := m
  obtain ⟨f', _, _⟩ := m'
  obtain rfl : f = f' := funext fun s => Homeomorph.ext (h s)
  rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The annuli and algebras of a reassociated union of models. -/
theorem circleModelSum_assoc {S T U : BordismB.ExtendedSurface} (P : CircleModel θ S)
    (Q : CircleModel θ T) (R : CircleModel θ U) (i : Fin (P.count + Q.count + R.count)) :
    (circleModelSum P (circleModelSum Q R)).annulus (finCongr (Nat.add_assoc _ _ _) i) =
        (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) ∘
          (circleModelSum (circleModelSum P Q) R).annulus i ∧
      (circleModelSum P (circleModelSum Q R)).algebra (finCongr (Nat.add_assoc _ _ _) i) =
        (circleModelSum (circleModelSum P Q) R).algebra i := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      rw [show finCongr (Nat.add_assoc P.count Q.count R.count)
          (Fin.castAdd _ (Fin.castAdd _ i)) = Fin.castAdd _ i from Fin.ext rfl]
      simp [circleModelSum, sumAnnulus]
      rfl
    | right i =>
      rw [show finCongr (Nat.add_assoc P.count Q.count R.count)
          (Fin.castAdd _ (Fin.natAdd _ i)) = Fin.natAdd _ (Fin.castAdd _ i) from Fin.ext rfl]
      simp [circleModelSum, sumAnnulus]
      rfl
  | right i =>
    rw [show finCongr (Nat.add_assoc P.count Q.count R.count)
        (Fin.natAdd _ i) = Fin.natAdd _ (Fin.natAdd _ i) from Fin.ext (Nat.add_assoc _ _ _)]
    simp [circleModelSum, sumAnnulus]
    rfl

namespace CircleIso

variable (X Y U : CircleSurface θ)

/-- The associativity of disjoint unions of surfaces with circles. -/
def sumAssoc : CircleIso ((X.sum Y).sum U) (X.sum (Y.sum U)) where
  toDiffeomorph :=
    ClosedOrientedManifold.sumAssoc X.surface.surface Y.surface.surface U.surface.surface
  preserves := ClosedOrientedManifold.preserves_sumAssoc _ _ _
  comap_lagrangian := sumLagrangian_comap_sumAssoc _ _ _
  isCarried := by
    let W := sumPattern X.pattern (sumPattern Y.pattern U.pattern)
    let W' := sumPattern (sumPattern X.pattern Y.pattern) U.pattern
    have hs : ∀ q, Equiv.sumAssoc _ _ _ q ∈ W.support ↔ q ∈ W'.support := by
      rintro ((x | y) | z) <;> simp [W, W', sumPattern]
    have hf : ∀ q, Equiv.sumAssoc _ _ _ q ∈ W.front ↔ q ∈ W'.front := by
      rintro ((x | y) | z) <;> simp [W, W', sumPattern]
    refine ⟨hs, fun _ _ => Eventually.of_forall hf, ?_⟩
    · rintro ⟨(x | y) | z, hz⟩ <;> rfl

/-- The symmetry of disjoint unions of surfaces with circles. -/
def sumComm : CircleIso (X.sum Y) (Y.sum X) where
  toDiffeomorph := ClosedOrientedManifold.sumComm X.surface.surface Y.surface.surface
  preserves := ClosedOrientedManifold.preserves_sumComm _ _
  comap_lagrangian := sumLagrangian_comap_sumComm _ _
  isCarried := by
    let W := sumPattern Y.pattern X.pattern
    let W' := sumPattern X.pattern Y.pattern
    have hs : ∀ q, Equiv.sumComm _ _ q ∈ W.support ↔ q ∈ W'.support := by
      rintro (x | y) <;> simp [W, W', sumPattern]
    have hf : ∀ q, Equiv.sumComm _ _ q ∈ W.front ↔ q ∈ W'.front := by
      rintro (x | y) <;> simp [W, W', sumPattern]
    refine ⟨hs, fun _ _ => Eventually.of_forall hf, ?_⟩
    · rintro ⟨x | y, hz⟩ <;> rfl

/-- A surface without points is a unit on the left. -/
def emptyUnion (E : CircleSurface θ) (hE : IsEmpty E.surface.surface.carrier) :
    CircleIso (E.sum Y) Y :=
  let g := @FieldTheoryResults.RTDefect.emptyUnionIso C (DecoratedSurface.ofExtended E.surface)
    (DecoratedSurface.ofExtended Y.surface) hE
  { toDiffeomorph := g.toDiffeomorph
    preserves := g.preserves
    comap_lagrangian := g.comap_lagrangian
    isCarried := by
      refine ⟨?_, fun z _ => Eventually.of_forall ?_, ?_⟩
      · rintro (x | y)
        exacts [hE.elim x, (inr_mem_support_sumPattern E.pattern Y.pattern y).symm]
      · rintro (x | y)
        · exact hE.elim x
        · show y ∈ Y.pattern.front ↔ Sum.inr y ∈ (sumPattern E.pattern Y.pattern).front
          simp [sumPattern]
      · rintro ⟨x | y, hz⟩
        exacts [(hE.false x).elim, rfl] }

/-- A surface without points is a unit on the right. -/
def unionEmpty (E : CircleSurface θ) (hE : IsEmpty E.surface.surface.carrier) :
    CircleIso (X.sum E) X :=
  let g := @FieldTheoryResults.RTDefect.unionEmptyIso C (DecoratedSurface.ofExtended X.surface)
    (DecoratedSurface.ofExtended E.surface) hE
  { toDiffeomorph := g.toDiffeomorph
    preserves := g.preserves
    comap_lagrangian := g.comap_lagrangian
    isCarried := by
      refine ⟨?_, fun z _ => Eventually.of_forall ?_, ?_⟩
      · rintro (x | y)
        exacts [(inl_mem_support_sumPattern X.pattern E.pattern x).symm, hE.elim y]
      · rintro (x | y)
        · show x ∈ X.pattern.front ↔ Sum.inl x ∈ (sumPattern X.pattern E.pattern).front
          simp [sumPattern]
        · exact hE.elim y
      · rintro ⟨x | y, hz⟩
        exacts [rfl, (hE.false y).elim] }

variable {X Y U}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The reassociated union of states. -/
theorem isRenumbering_sumAssoc (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern)
    (c : CircleMarks U.pattern) :
    IsRenumbering ((sumAssoc X Y U).mapState (sumState (sumState a b) c))
      (sumState a (sumState b c)) := by
  refine ⟨motion_ext fun s x => ?_, finCongr (Nat.add_assoc _ _ _),
    circleModelSum_assoc a.model b.model c.model⟩
  rcases x with x | y | z <;> rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The exchanged union of states. -/
theorem isRenumbering_sumComm (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern) :
    IsRenumbering ((sumComm X Y).mapState (sumState a b)) (sumState b a) := by
  refine ⟨motion_ext fun s x => ?_,
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv), fun i => ?_⟩
  · rcases x with x | y <;> rfl
  · induction i using Fin.addCases with
    | left i =>
      erw [show (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))
        (Fin.castAdd b.model.count i) = Fin.natAdd b.model.count i by simp]
      exact ⟨(sumAnnulus_right b.model a.model i).trans
          (congrArg ((sumComm X Y).toDiffeomorph ∘ ·) (sumAnnulus_left a.model b.model i)).symm,
        (Fin.addCases_right (motive := fun _ => WallAlgebra θ) i).trans
          (Fin.addCases_left (motive := fun _ => WallAlgebra θ) i).symm⟩
    | right i =>
      erw [show (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))
        (Fin.natAdd a.model.count i) = Fin.castAdd a.model.count i by simp]
      exact ⟨(sumAnnulus_left b.model a.model i).trans
          (congrArg ((sumComm X Y).toDiffeomorph ∘ ·) (sumAnnulus_right a.model b.model i)).symm,
        (Fin.addCases_left (motive := fun _ => WallAlgebra θ) i).trans
          (Fin.addCases_right (motive := fun _ => WallAlgebra θ) i).symm⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A state of a surface without points has no circles. -/
theorem count_eq_zero {E : CircleSurface θ} (hE : IsEmpty E.surface.surface.carrier)
    (e : CircleMarks E.pattern) : e.model.count = 0 :=
  Fintype.card_fin e.model.count ▸ Fintype.card_eq_zero_iff.2
    ⟨fun i => hE.elim (e.model.annulus i (1, 0))⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A union with a state without points on the left. -/
theorem isRenumbering_emptyUnion {E : CircleSurface θ} (hE : IsEmpty E.surface.surface.carrier)
    (e : CircleMarks E.pattern) (b : CircleMarks Y.pattern) :
    IsRenumbering ((emptyUnion Y E hE).mapState (sumState e b)) b := by
  refine ⟨motion_ext fun s x => rfl,
    finCongr (Nat.add_eq_right.2 (count_eq_zero hE e)), fun i => ?_⟩
  induction i using Fin.addCases with
  | left i => exact hE.elim (e.model.annulus i (1, 0))
  | right i =>
    erw [show finCongr (Nat.add_eq_right.2 (count_eq_zero hE e)) (Fin.natAdd _ i) = i from
      Fin.ext (by simp [count_eq_zero hE e])]
    exact ⟨(congrArg ((emptyUnion Y E hE).toDiffeomorph ∘ ·)
        (sumAnnulus_right e.model b.model i)).symm,
      (Fin.addCases_right (motive := fun _ => WallAlgebra θ) i).symm⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A union with a state without points on the right. -/
theorem isRenumbering_unionEmpty {E : CircleSurface θ} (hE : IsEmpty E.surface.surface.carrier)
    (a : CircleMarks X.pattern) (e : CircleMarks E.pattern) :
    IsRenumbering ((unionEmpty X E hE).mapState (sumState a e)) a := by
  refine ⟨motion_ext fun s x => rfl,
    finCongr (Nat.add_eq_left.2 (count_eq_zero hE e)), fun i => ?_⟩
  induction i using Fin.addCases with
  | right i => exact hE.elim (e.model.annulus i (1, 0))
  | left i =>
    erw [show finCongr (Nat.add_eq_left.2 (count_eq_zero hE e)) (Fin.castAdd _ i) = i from
      Fin.ext rfl]
    exact ⟨(congrArg ((unionEmpty X E hE).toDiffeomorph ∘ ·)
        (sumAnnulus_left a.model e.model i)).symm,
      (Fin.addCases_left (motive := fun _ => WallAlgebra θ) i).symm⟩

end CircleIso

namespace IsWallValue

variable {Z : RTTheory k θ D} {val : WallValues Z} (h : IsWallValue Z val) (hne : HasStates θ)
include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The unions are associative.** -/
theorem circleSpaceSum_assoc (X Y U : CircleSurface θ) :
    ((h.circleSpaceSum val hne X Y (h.stateProj_join X Y)).hom ▷ circleSpace val hne U) ≫
        (h.circleSpaceSum val hne (X.sum Y) U (h.stateProj_join _ U)).hom ≫
          renameMap val hne (CircleIso.sumAssoc X Y U) =
      (α_ (circleSpace val hne X) (circleSpace val hne Y) (circleSpace val hne U)).hom ≫
        (circleSpace val hne X ◁ (h.circleSpaceSum val hne Y U (h.stateProj_join Y U)).hom) ≫
          (h.circleSpaceSum val hne X (Y.sum U) (h.stateProj_join X _)).hom := by
  let a := (hne X).some
  let b := (hne Y).some
  let c := (hne U).some
  have hr := CircleIso.isRenumbering_sumAssoc a b c
  obtain ⟨φ, hφ, e⟩ := exists_operator_assoc Z
    (marked_circleModelSum a.model b.model true).symm
    (marked_circleModelSum (sumState a b).model c.model true).symm
    (marked_circleModelSum b.model c.model true).symm
    (marked_circleModelSum a.model (sumState b c).model true).symm (hr.marked_eq true)
    (f := (CircleIso.sumAssoc X Y U).toDiffeomorph) HEq.rfl
  have key : ((stateJoin Z a b).hom ▷ Z.obj (c.model.marked true)) ≫
      (stateJoin Z (sumState a b) c).hom ≫ φ ≫ eqToHom (congrArg Z.obj (hr.marked_eq true)) =
      (α_ _ _ _).hom ≫ (Z.obj (a.model.marked true) ◁ (stateJoin Z b c).hom) ≫
        (stateJoin Z a (sumState b c)).hom := e
  refine h.eq_of_stateInclusion hne (sumState a (sumState b c)) ?_
  simp only [Category.assoc]
  rw [h.renameMap_stateInclusion hne (CircleIso.sumAssoc X Y U) (sumState (sumState a b) c)
      (sumState a (sumState b c)) hr φ hφ,
    ← h.stateInclusion_stateProj hne (sumState a (sumState b c)),
    h.circleSpaceSum_hom_stateInclusion_assoc, h.circleSpaceSum_hom_stateInclusion_assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h.circleSpaceSum_hom_stateInclusion,
    Category.id_comp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    h.circleSpaceSum_hom_stateInclusion]
  calc
    _ = ((stateInclusion val hne a ⊗ₘ stateInclusion val hne b) ⊗ₘ stateInclusion val hne c) ≫
          (((stateJoin Z a b).hom ▷ _) ≫ (stateJoin Z (sumState a b) c).hom ≫ φ ≫
            eqToHom (congrArg Z.obj (hr.marked_eq true))) ≫
              stateProj val (sumState a (sumState b c)) := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc]
      exact whisker_eq _ (whisker_eq _ (Category.assoc _ _ _).symm)
    _ = _ := by
      rw [key]
      simp only [Category.assoc]
      rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The unions are symmetric.** -/
theorem circleSpaceSum_comm (X Y : CircleSurface θ) :
    (h.circleSpaceSum val hne X Y (h.stateProj_join X Y)).hom ≫
        renameMap val hne (CircleIso.sumComm X Y) =
      (β_ (circleSpace val hne X) (circleSpace val hne Y)).hom ≫
        (h.circleSpaceSum val hne Y X (h.stateProj_join Y X)).hom := by
  let a := (hne X).some
  let b := (hne Y).some
  have hr := CircleIso.isRenumbering_sumComm a b
  obtain ⟨φ, hφ, e⟩ := exists_operator_comm Z
    (marked_circleModelSum a.model b.model true).symm
    (marked_circleModelSum b.model a.model true).symm (hr.marked_eq true)
    (f := (CircleIso.sumComm X Y).toDiffeomorph) HEq.rfl
  have key : (stateJoin Z a b).hom ≫ φ ≫ eqToHom (congrArg Z.obj (hr.marked_eq true)) =
      (β_ _ _).hom ≫ (stateJoin Z b a).hom := e
  refine h.eq_of_stateInclusion hne (sumState b a) ?_
  simp only [Category.assoc]
  rw [h.renameMap_stateInclusion hne (CircleIso.sumComm X Y) (sumState a b) (sumState b a) hr φ hφ,
    ← h.stateInclusion_stateProj hne (sumState b a),
    h.circleSpaceSum_hom_stateInclusion_assoc, h.circleSpaceSum_hom_stateInclusion_assoc]
  erw [reassoc_of% key]
  rw [BraidedCategory.braiding_naturality_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A surface without points is a unit on the left.** -/
theorem circleSpaceSum_emptyUnion (E Y : CircleSurface θ)
    (hE : IsEmpty E.surface.surface.carrier) :
    (h.circleSpaceSum val hne E Y (h.stateProj_join E Y)).hom ≫
        renameMap val hne (CircleIso.emptyUnion Y E hE) =
      ((h.emptyCoordinate Z hne E hE).hom ▷ circleSpace val hne Y) ≫
        (λ_ (circleSpace val hne Y)).hom := by
  let e₀ := (hne E).some
  let b := (hne Y).some
  have hr := CircleIso.isRenumbering_emptyUnion hE e₀ b
  obtain ⟨φ, hφ, e⟩ := exists_operator_emptyUnion Z (hE := hE)
    (marked_circleModelSum e₀.model b.model true).symm (hr.marked_eq true)
    (f := (CircleIso.emptyUnion Y E hE).toDiffeomorph) HEq.rfl
  have key : (stateJoin Z e₀ b).hom ≫ φ ≫ eqToHom (congrArg Z.obj (hr.marked_eq true)) =
      ((emptyIso Z (e₀.model.marked true) hE).hom ▷ _) ≫ (λ_ _).hom := e
  refine h.eq_of_stateInclusion hne b ?_
  simp only [Category.assoc]
  rw [h.renameMap_stateInclusion hne (CircleIso.emptyUnion Y E hE) (sumState e₀ b) b hr φ hφ,
    h.circleSpaceSum_hom_stateInclusion_assoc]
  erw [reassoc_of% key]
  have he : stateInclusion val hne e₀ ≫ (emptyIso Z (e₀.model.marked true) hE).hom =
      (h.emptyCoordinate Z hne E hE).hom := by
    rw [show stateInclusion val hne e₀ = chosenInclusion val hne E from
      h.chosenInclusion_stateProj hne E]
    rfl
  conv_rhs => rw [← h.stateInclusion_stateProj hne b, ← leftUnitor_naturality_assoc]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, he]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A surface without points is a unit on the right.** -/
theorem circleSpaceSum_unionEmpty (X E : CircleSurface θ)
    (hE : IsEmpty E.surface.surface.carrier) :
    (h.circleSpaceSum val hne X E (h.stateProj_join X E)).hom ≫
        renameMap val hne (CircleIso.unionEmpty X E hE) =
      (circleSpace val hne X ◁ (h.emptyCoordinate Z hne E hE).hom) ≫
        (ρ_ (circleSpace val hne X)).hom := by
  let a := (hne X).some
  let e₀ := (hne E).some
  have hr := CircleIso.isRenumbering_unionEmpty hE a e₀
  obtain ⟨φ, hφ, e⟩ := exists_operator_unionEmpty Z (hE := hE)
    (marked_circleModelSum a.model e₀.model true).symm (hr.marked_eq true)
    (f := (CircleIso.unionEmpty X E hE).toDiffeomorph) HEq.rfl
  have key : (stateJoin Z a e₀).hom ≫ φ ≫ eqToHom (congrArg Z.obj (hr.marked_eq true)) =
      (_ ◁ (emptyIso Z (e₀.model.marked true) hE).hom) ≫ (ρ_ _).hom := e
  have he : stateInclusion val hne e₀ ≫ (emptyIso Z (e₀.model.marked true) hE).hom =
      (h.emptyCoordinate Z hne E hE).hom := by
    rw [show stateInclusion val hne e₀ = chosenInclusion val hne E from
      h.chosenInclusion_stateProj hne E]
    rfl
  refine h.eq_of_stateInclusion hne a ?_
  simp only [Category.assoc]
  rw [h.renameMap_stateInclusion hne (CircleIso.unionEmpty X E hE) (sumState a e₀) a hr φ hφ,
    h.circleSpaceSum_hom_stateInclusion_assoc]
  erw [reassoc_of% key]
  conv_rhs => rw [← h.stateInclusion_stateProj hne a, ← rightUnitor_naturality_assoc]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, he]

end IsWallValue

end FieldTheoryResults.RTDefect

end
