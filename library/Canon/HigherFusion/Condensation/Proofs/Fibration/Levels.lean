import Canon.HigherFusion.Condensation.Proofs.Fibration.RightFibration

/-!
# Right fibrations level by level, and their base change

An injective fibration over an injectively fibrant base is a right fibration exactly when at every
index the square of the last vertex in the first index is a homotopy pullback: the map from a
level to the fibre product of the base level with the level at the last vertex is a weak
equivalence. So a map of right fibrations over a base is a levelwise weak equivalence as soon as
it is one where the first index vanishes. Right fibrations are stable under base change.

## Main results

* `HigherFusion.Condensation.IsRightFibration.isWeakEquivalence_levelComparison`
* `HigherFusion.Condensation.IsRightFibration.of_levels`
* `HigherFusion.Condensation.IsRightFibration.isLevelwiseWeakEquivalence_of_first_zero`
* `HigherFusion.Condensation.IsRightFibration.of_isPullback`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

section Diagram

variable {J : Type} [SmallCategory J] {E B E' B' X X' : J ⥤ SSet.{u}} {p : E ⟶ B}
  {p' : E' ⟶ B'} {e : E' ⟶ E} {b : B' ⟶ B}

/-- Maps along which relative restriction is trivial stay such after base change of the map of
targets. -/
theorem RestrictsTrivially.base_change (sq : IsPullback e p' p b) {f : X ⟶ X'}
    (hf : RestrictsTrivially p f) : RestrictsTrivially p' f := by
  let q : pullback (mapSpace.precomp f B') (mapSpace.postcomp X p') ⟶
      pullback (mapSpace.precomp f B) (mapSpace.postcomp X p) :=
    pullback.lift (pullback.fst _ _ ≫ mapSpace.postcomp X' b)
      (pullback.snd _ _ ≫ mapSpace.postcomp X e) (by
        rw [Category.assoc, postcomp_precomp, pullback.condition_assoc, Category.assoc,
          ← mapSpace.postcomp_comp, ← mapSpace.postcomp_comp, sq.w])
  have hq : IsPullback q (pullback.fst _ _) (pullback.fst _ _) (mapSpace.postcomp X' b) := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (mapSpace.precomp f B) (mapSpace.postcomp X p)).flip
    simp only [q, pullback.lift_snd, postcomp_precomp]
    exact (IsPullback.of_hasPullback
      (mapSpace.precomp f B') (mapSpace.postcomp X p')).flip.paste_horiz
      (mapSpace.isPullback_postcomp sq X)
  have hr : IsPullback (mapSpace.postcomp X' e) (relativeRestriction p' f)
      (relativeRestriction p f) q := by
    refine IsPullback.of_bot ?_ (pullback.hom_ext ?_ ?_) hq
    · rw [relativeRestriction_fst, relativeRestriction_fst]
      exact mapSpace.isPullback_postcomp sq X'
    · rw [Category.assoc, relativeRestriction_fst, Category.assoc, pullback.lift_fst,
        relativeRestriction_fst_assoc, ← mapSpace.postcomp_comp, ← mapSpace.postcomp_comp, sq.w]
    · rw [Category.assoc, relativeRestriction_snd, Category.assoc, pullback.lift_snd,
        relativeRestriction_snd_assoc, postcomp_precomp]
  exact MorphismProperty.of_isPullback hr hf

end Diagram

variable {n : ℕ}

/-- The index with first entry reset to the point. -/
abbrev resetFirst (k : MultiSimplex (n + 1)) : MultiSimplex (n + 1) :=
  Function.update k 0 ⦋0⦌

/-- The last vertex in the first entry. -/
def lastFirst (k : MultiSimplex (n + 1)) : resetFirst k ⟶ k := fun j =>
  if h : j = 0 then SimplexCategory.const _ _ (Fin.last (k j).len)
  else eqToHom (Function.update_of_ne h _ _)

section Corep

variable {l k : MultiSimplex (n + 1)} {a : SimplexCategory} (h₀ : k 0 = a)
  (h : ∀ j : {j : Fin (n + 1) // j ≠ 0}, k j.1 = l j.1)

/-- A corepresentable as a simplex read in the first index. -/
def corepToRow : mapSpace.uliftCorep.{u} (op k) ⟶ (rowShape l).obj (SSet.stdSimplex.obj a) where
  app b :=
    { app := fun _ => ↾fun g => (⟨fun j => g.down.unop j.1 ≫ eqToHom (h j)⟩,
        SSet.stdSimplex.objEquiv.symm (g.down.unop 0 ≫ eqToHom h₀))
      naturality := fun _ _ _ => rfl }
  naturality {b b'} v := by
    refine SSet.hom_ext fun m => ?_
    ext g
    refine Prod.ext (ULift.ext _ _ (funext fun j => Category.assoc _ _ _))
      (SSet.stdSimplex.objEquiv.injective ?_)
    change (v.unop 0 ≫ g.down.unop 0) ≫ eqToHom h₀ = v.unop 0 ≫ g.down.unop 0 ≫ eqToHom h₀
    exact Category.assoc _ _ _

/-- This comparison is an isomorphism. -/
theorem isIso_corepToRow : IsIso (corepToRow.{u} h₀ h) := by
  subst h₀
  refine isIso_of_bijective _ fun b m => ⟨?_, ?_⟩
  · rintro ⟨g⟩ ⟨g'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    refine ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j => ?_))
    rcases eq_or_ne j 0 with rfl | hj
    · exact (cancel_mono (eqToHom (rfl : k 0 = k 0))).1
        (SSet.stdSimplex.objEquiv.symm.injective e₂)
    · exact (cancel_mono (eqToHom (h ⟨j, hj⟩))).1 (congrFun (congrArg ULift.down e₁) ⟨j, hj⟩)
  · rintro ⟨⟨g⟩, s⟩
    let φ : b.unop ⟶ k := fun j => if hj : j = 0 then
      eqToHom (by rw [hj]) ≫ SSet.stdSimplex.objEquiv s ≫ eqToHom (by rw [hj]) else
        g ⟨j, hj⟩ ≫ eqToHom (h ⟨j, hj⟩).symm
    refine ⟨⟨φ.op⟩, Prod.ext (ULift.ext _ _ (funext fun j => ?_))
      (SSet.stdSimplex.objEquiv.injective ?_)⟩
    · change φ j.1 ≫ eqToHom (h j) = g j
      simp only [φ, dif_neg j.2]
      simp
    · change φ 0 ≫ eqToHom rfl = SSet.stdSimplex.objEquiv s
      simp [φ]

end Corep

section Levels

variable {E B : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B) (k : MultiSimplex (n + 1))

/-- The map from a level to the base level and the level at the last vertex. -/
noncomputable def levelComparison : E.obj (op k) ⟶
    pullback (p.app (op (resetFirst k))) (B.map (lastFirst k).op) :=
  pullback.lift (E.map (lastFirst k).op) (p.app (op k)) (p.naturality (lastFirst k).op)

/-- The comparison of levels is relative restriction along the map of corepresentables. -/
theorem isWeakEquivalence_relativeRestriction_lastFirst_iff :
    IsWeakEquivalence (relativeRestriction p (mapSpace.uliftCorepMap (lastFirst k).op)) ↔
      IsWeakEquivalence (levelComparison p k) := by
  let sq := (IsPullback.of_hasPullback
    (mapSpace.precomp (mapSpace.uliftCorepMap (lastFirst k).op) B)
    (mapSpace.postcomp (mapSpace.uliftCorep (op (resetFirst k))) p)).flip.of_iso (Iso.refl _)
      (mapSpace.evalUliftCorep (op (resetFirst k)) E) (mapSpace.evalUliftCorep (op k) B)
      (mapSpace.evalUliftCorep (op (resetFirst k)) B)
      (fst' := pullback.snd _ _ ≫ (mapSpace.evalUliftCorep (op (resetFirst k)) E).hom)
      (snd' := pullback.fst _ _ ≫ (mapSpace.evalUliftCorep (op k) B).hom)
      (f' := p.app (op (resetFirst k))) (g' := B.map (lastFirst k).op)
      (Category.id_comp _).symm (Category.id_comp _).symm
      (mapSpace.postcomp_evalUliftCorep _ p) (mapSpace.precomp_uliftCorepMap _ B)
  have e : relativeRestriction p (mapSpace.uliftCorepMap (lastFirst k).op) ≫ sq.isoPullback.hom =
      (mapSpace.evalUliftCorep (op k) E).hom ≫ levelComparison p k := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst,
        relativeRestriction_snd_assoc, levelComparison, pullback.lift_fst,
        mapSpace.precomp_uliftCorepMap]
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd,
        relativeRestriction_fst_assoc, levelComparison, pullback.lift_snd,
        mapSpace.postcomp_evalUliftCorep]
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso sq.isoPullback.hom), e,
    IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)]

/-- At later values agreeing with those of `k`, the last vertex in the first index is the map of
corepresentables of the last vertex. -/
theorem exists_arrowIso_lastVertex {l : MultiSimplex (n + 1)} {a : SimplexCategory}
    (h₀ : k 0 = a) (h : ∀ j : {j : Fin (n + 1) // j ≠ 0}, k j.1 = l j.1) :
    Nonempty (Arrow.mk (mapSpace.uliftCorepMap.{u} (lastFirst k).op) ≅
      Arrow.mk ((rowShape l).map (lastVertex a))) := by
  have := isIso_corepToRow.{u} h₀ h
  have := isIso_corepToRow.{u} (l := l) (k := resetFirst k) (Function.update_self 0 _ k)
    fun j => (Function.update_of_ne j.2 _ _).trans (h j)
  subst h₀
  refine ⟨Arrow.isoMk (asIso (corepToRow _ _)) (asIso (corepToRow rfl h))
    (NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_))⟩
  ext g
  refine Prod.ext (ULift.ext _ _ (funext fun j => ?_)) (SSet.stdSimplex.objEquiv.injective ?_)
  · change g.down.unop j.1 ≫ eqToHom _ = (g.down.unop j.1 ≫ lastFirst k j.1) ≫ eqToHom _
    rw [lastFirst, dif_neg j.2, Category.assoc, eqToHom_trans]
  · change (g.down.unop 0 ≫ eqToHom _) ≫ SimplexCategory.const _ _ _ =
      (g.down.unop 0 ≫ lastFirst k 0) ≫ eqToHom _
    rw [lastFirst, dif_pos rfl, eqToHom_refl, Category.comp_id]
    ext i : 3
    rfl

end Levels

namespace IsRightFibration

variable {E B E' B' : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B}

/-- The last-vertex squares of a right fibration are homotopy pullbacks. -/
theorem isWeakEquivalence_levelComparison (hp : IsRightFibration p) (k : MultiSimplex (n + 1)) :
    IsWeakEquivalence (levelComparison p k) := by
  obtain ⟨e⟩ := exists_arrowIso_lastVertex.{u} k (l := k) rfl fun _ => rfl
  refine (isWeakEquivalence_relativeRestriction_lastFirst_iff p k).1 (.of_rlp ?_)
  exact (restrictsTrivially_iff p _).2 fun _ _ i hi =>
    (HasLiftingProperty.iff_of_arrow_iso_left e _).2
      ((restrictsTrivially_iff p _).1 (hp.lastVertex k _) i hi)

/-- An injective fibration whose last-vertex squares are homotopy pullbacks is a right
fibration. -/
theorem of_levels (hp : IsInjectiveFibration p) (hB : IsInjectivelyFibrant B)
    (h : ∀ k, IsWeakEquivalence (levelComparison p k)) : IsRightFibration p := by
  refine ⟨hp, fun l a => ?_⟩
  obtain ⟨e⟩ := exists_arrowIso_lastVertex.{u} (Function.update l 0 a) (l := l)
    (Function.update_self 0 a l) fun j => Function.update_of_ne j.2 _ _
  have := mono_rowShape_map.{u} l (Condensation.lastVertex a)
  have : Mono (mapSpace.uliftCorepMap.{u} (lastFirst (Function.update l 0 a)).op) :=
    ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e).2
      (show Mono ((rowShape l).map (Condensation.lastVertex a)) from inferInstance)
  refine (restrictsTrivially_iff p _).2 fun _ _ i hi =>
    (HasLiftingProperty.iff_of_arrow_iso_left e _).1 ((restrictsTrivially_iff p _).1
      (RestrictsTrivially.of_isWeakEquivalence hp hB
        ((isWeakEquivalence_relativeRestriction_lastFirst_iff p _).2 (h _))) i hi)

/-- Right fibrations are stable under base change. -/
theorem of_isPullback {p' : E' ⟶ B'} {e : E' ⟶ E} {b : B' ⟶ B} (sq : IsPullback e p' p b)
    (hp : IsRightFibration p) : IsRightFibration p' :=
  ⟨IsInjectiveFibration.of_isPullback sq hp.isInjectiveFibration,
    fun l a => (hp.lastVertex l a).base_change sq⟩

/-- A map of right fibrations over a base is a levelwise weak equivalence as soon as it is one
where the first index vanishes. -/
theorem isLevelwiseWeakEquivalence_of_first_zero {p' : E' ⟶ B} (hp : IsRightFibration p)
    (hp' : IsRightFibration p') (hB : IsInjectivelyFibrant B) {φ : E ⟶ E'} (w : φ ≫ p' = p)
    (h : ∀ k : MultiSimplex (n + 1), k 0 = ⦋0⦌ → IsWeakEquivalence (φ.app (op k))) :
    IsLevelwiseWeakEquivalence φ := by
  rintro ⟨k⟩
  have hw : φ.app (op (resetFirst k)) ≫ p'.app _ = p.app _ := by rw [← NatTrans.comp_app, w]
  let r : pullback (p.app (op (resetFirst k))) (B.map (lastFirst k).op) ⟶
      pullback (p'.app (op (resetFirst k))) (B.map (lastFirst k).op) :=
    pullback.map _ _ _ _ (φ.app _) (𝟙 _) (𝟙 _) (by simp [hw]) (by simp)
  have hr : IsWeakEquivalence r := by
    have := hp.isInjectiveFibration.fibration_app (op (resetFirst k))
    have := hp'.isInjectiveFibration.fibration_app (op (resetFirst k))
    have := hB.kanComplex_obj (op k)
    have := hB.kanComplex_obj (op (resetFirst k))
    exact IsWeakEquivalence.pullback_map_left (h _ (Function.update_self 0 _ k)) hw _
  have e : φ.app (op k) ≫ levelComparison p' k = levelComparison p k ≫ r := by
    refine pullback.hom_ext ?_ ?_
    · simp only [r, levelComparison, Category.assoc, pullback.lift_fst, pullback.map,
        pullback.lift_fst_assoc]
      exact (φ.naturality _).symm
    · simp only [r, levelComparison, Category.assoc, pullback.lift_snd, pullback.map,
        Category.comp_id]
      rw [← NatTrans.comp_app, w]
  refine (IsWeakEquivalence.comp_iff_left (hp'.isWeakEquivalence_levelComparison k)).1 ?_
  rw [e]
  exact (hp.isWeakEquivalence_levelComparison k).comp hr

end IsRightFibration

end HigherFusion.Condensation
