import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSheaves
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths

/-!
# Iterated fibre products of prestacks

The projections of a fibre product by paths are left fibrations on points, and along them the
squares that define an iterated fibre product are strict pullbacks. So the fibre product of the
projection `fibreProduct f g ⟶ U` with `t : S ⟶ U` has the sheaves of `fibreProduct f (t ≫ g)`, and
that of `f ≫ g` with `t : S ⟶ V` those of `f` with the projection `fibreProduct g t ⟶ W`.

## Main definitions and results

* `DerivedGeometry.Prestack.fibreProduct.pasteSnd`,
  `DerivedGeometry.Prestack.fibreProduct.pasteFst`: the comparisons, with their squares.
* `DerivedGeometry.Prestack.isEquivalence_qcohHo_map_pasteSnd`,
  `DerivedGeometry.Prestack.isEquivalence_qcohHo_map_pasteFst`.
-/

universe u

open CategoryTheory Limits SSet Simplicial

noncomputable section

namespace DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [CommRing k] {X U V W S S' : Prestack k}

/-- Equal maps of prestacks are equal on points. -/
theorem left_congr {φ ψ : X ⟶ U} (h : φ = ψ) : φ.hom.left = ψ.hom.left := by rw [h]

/-- Maps of simplicial sets to the points of a fibre product agree when their projections and
paths do. -/
theorem hom_ext_left {f : X ⟶ V} {g : U ⟶ V} {T : SSet.{u + 1}}
    {φ ψ : T ⟶ (fibreProduct f g).obj.left}
    (h₁ : φ ≫ (fst f g).hom.left = ψ ≫ (fst f g).hom.left)
    (h₂ : φ ≫ (snd f g).hom.left = ψ ≫ (snd f g).hom.left)
    (h₃ : φ ≫ path f g = ψ ≫ path f g) : φ = ψ :=
  pullback.hom_ext (pullback.hom_ext ((Category.assoc _ _ _).trans (h₁.trans
    (Category.assoc _ _ _).symm)) ((Category.assoc _ _ _).trans (h₂.trans
    (Category.assoc _ _ _).symm))) h₃

variable (f : X ⟶ V) (g : U ⟶ V)

/-- The path of a point starts at the image of the first point. -/
theorem path_source : path f g ≫ SSet.VerticalPath.source V.obj.hom =
    (fst f g).hom.left ≫ f.hom.left := by
  rw [← SSet.VerticalPath.ends_fst]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) pullback.condition.symm)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The path of a point ends at the image of the second point. -/
theorem path_target : path f g ≫ SSet.VerticalPath.target V.obj.hom =
    (snd f g).hom.left ≫ g.hom.left := by
  rw [← SSet.VerticalPath.ends_snd]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) pullback.condition.symm)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- Points with a path between their images give a map to the points of the fibre product. -/
theorem exists_liftLeft {T : SSet.{u + 1}} (x : T ⟶ X.obj.left) (y : T ⟶ U.obj.left)
    (γ : T ⟶ SSet.VerticalPath V.obj.hom) (w : x ≫ X.obj.hom = y ≫ U.obj.hom)
    (h₀ : γ ≫ SSet.VerticalPath.source V.obj.hom = x ≫ f.hom.left)
    (h₁ : γ ≫ SSet.VerticalPath.target V.obj.hom = y ≫ g.hom.left) :
    ∃ φ : T ⟶ (fibreProduct f g).obj.left, φ ≫ (fst f g).hom.left = x ∧
      φ ≫ (snd f g).hom.left = y ∧ φ ≫ path f g = γ := by
  refine ⟨pullback.lift (pullback.lift x y w) γ ?_,
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _),
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _), pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    rw [pullback.lift_fst_assoc, Category.assoc, SSet.VerticalPath.ends_fst, h₀]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    rw [pullback.lift_snd_assoc, Category.assoc, SSet.VerticalPath.ends_snd, h₁]

/-- The first projection is a left fibration on points. -/
theorem leftFibrations_fst : SSet.leftFibrations (fst f g).hom.left :=
  leftHornInclusions.rlp.comp_mem _ _
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip V.2.leftFibrations_ends)
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.obj.hom U.obj.hom).flip U.2)

/-- The second projection is a left fibration on points. -/
theorem leftFibrations_snd : SSet.leftFibrations (snd f g).hom.left :=
  leftHornInclusions.rlp.comp_mem _ _
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip V.2.leftFibrations_ends)
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.obj.hom U.obj.hom) X.2)

/-- Changing the second factor is a strict base change of the second projection. -/
theorem isPullback_mapRight_snd (t : S ⟶ U) :
    IsPullback (mapRight f t rfl : fibreProduct f (t ≫ g) ⟶ _).hom.left
      (snd f (t ≫ g)).hom.left (snd f g).hom.left t.hom.left := by
  refine IsPullback.mk' (left_congr (mapRight_snd t rfl)) (fun T φ φ' h₁ h₂ => ?_)
    fun T α β hαβ => ?_
  · refine hom_ext_left ?_ h₂ ?_
    · rw [show (fst f (t ≫ g)).hom.left = (mapRight f t rfl).hom.left ≫ (fst f g).hom.left from
        left_congr (mapRight_fst t rfl).symm]
      exact congrArg (· ≫ (fst f g).hom.left) h₁
    · rw [← mapRight_path t rfl]
      exact congrArg (· ≫ path f g) h₁
  · obtain ⟨φ, h₁, h₂, h₃⟩ := exists_liftLeft f (t ≫ g) (α ≫ (fst f g).hom.left) β (α ≫ path f g)
      (by rw [Category.assoc, Over.w (fst f g).hom, ← Over.w (snd f g).hom, reassoc_of% hαβ,
        Over.w t.hom])
      (by rw [Category.assoc, path_source, Category.assoc])
      (by rw [Category.assoc, path_target, reassoc_of% hαβ]; rfl)
    refine ⟨φ, hom_ext_left ?_ ?_ ?_, h₂⟩
    · rw [Category.assoc]
      exact (congrArg (φ ≫ ·) (left_congr (mapRight_fst t rfl))).trans h₁
    · rw [Category.assoc]
      exact (congrArg (φ ≫ ·) (left_congr (mapRight_snd t rfl))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.hom.left) h₂).trans hαβ.symm))
    · rw [Category.assoc, mapRight_path]
      exact h₃

/-- A map of the first factors is a strict base change along the first projections. -/
theorem isPullback_fst_mapLeft (f : X ⟶ W) (g : W ⟶ V) (t : S ⟶ V) :
    IsPullback (fst (f ≫ g) t).hom.left (mapLeft (g := t) f rfl).hom.left f.hom.left
      (fst g t).hom.left := by
  refine IsPullback.mk' (left_congr (mapLeft_fst f rfl).symm) (fun T φ φ' h₁ h₂ => ?_)
    fun T α β hαβ => ?_
  · refine hom_ext_left h₁ ?_ ?_
    · rw [show (snd (f ≫ g) t).hom.left = (mapLeft f rfl).hom.left ≫ (snd g t).hom.left from
        left_congr (mapLeft_snd f rfl).symm]
      exact congrArg (· ≫ (snd g t).hom.left) h₂
    · rw [← mapLeft_path f rfl]
      exact congrArg (· ≫ path g t) h₂
  · obtain ⟨φ, h₁, h₂, h₃⟩ := exists_liftLeft (f ≫ g) t α (β ≫ (snd g t).hom.left) (β ≫ path g t)
      (by rw [← Over.w f.hom, reassoc_of% hαβ, Category.assoc, Over.w (snd g t).hom,
        Over.w (fst g t).hom])
      (by rw [Category.assoc, path_source, ← reassoc_of% hαβ]; rfl)
      (by rw [Category.assoc, path_target, Category.assoc])
    refine ⟨φ, h₁, hom_ext_left ?_ ?_ ?_⟩
    · rw [Category.assoc]
      exact (congrArg (φ ≫ ·) (left_congr (mapLeft_fst f rfl))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.hom.left) h₁).trans hαβ))
    · rw [Category.assoc]
      exact (congrArg (φ ≫ ·) (left_congr (mapLeft_snd f rfl))).trans h₂
    · rw [Category.assoc, mapLeft_path]
      exact h₃

variable {t : S ⟶ U} {t' : S' ⟶ U}

/-- The comparison of `fibreProduct f (t ≫ g)` with the fibre product of the projection to `U` with
`t`. -/
def pasteSnd (t : S ⟶ U) : fibreProduct f (t ≫ g) ⟶ fibreProduct (snd f g) t :=
  lift (mapRight f t rfl) (snd f (t ≫ g)) (mapRight_snd t rfl)

/-- The comparison sits over the inclusion of `S` in the path replacement. -/
theorem pasteSnd_toPathReplacement (t : S ⟶ U) :
    pasteSnd f g t ≫ toPathReplacement (snd f g) t =
      toPathReplacement f (t ≫ g) ≫ snd (𝟙 V) (t ≫ g) ≫ pathReplacement.incl t := by
  rw [toPathReplacement_snd_assoc, show pathReplacement.incl t = lift t (𝟙 S)
    ((Category.comp_id t).trans (Category.id_comp t).symm) from rfl]
  refine hom_ext ?_ ?_ ?_
  · simp [pasteSnd, toPathReplacement_fst, lift_fst, lift_fst_assoc, mapRight_snd]
  · simp [pasteSnd, toPathReplacement_snd, lift_snd]
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
      toPathReplacement_path, pasteSnd, lift_path]
    simp [← Category.assoc, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
      mapRight_snd]

/-- The comparisons commute with a change of the point. -/
theorem pasteSnd_mapRight (r : S' ⟶ S) (h : r ≫ t = t') (h₁ : r ≫ t ≫ g = t' ≫ g) :
    pasteSnd f g t' ≫ mapRight (snd f g) r h = mapRight f r h₁ ≫ pasteSnd f g t := by
  subst h
  have e : mapRight f r h₁ ≫ mapRight f t rfl = mapRight f (r ≫ t) rfl := by
    refine hom_ext ?_ ?_ ?_
    · simp [mapRight_fst]
    · simp [mapRight_snd, mapRight_snd_assoc]
    · simp [mapRight_path]
  refine hom_ext ?_ ?_ ?_
  · simp [pasteSnd, mapRight_fst, lift_fst, e]
  · simp [pasteSnd, mapRight_snd, lift_snd, lift_snd_assoc]
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
      mapRight_path, pasteSnd, lift_path]
    rw [← e]
    simp

/-- The inclusions of the points in their path replacements commute with a change of the point. -/
theorem incl_mapRight {r : S' ⟶ S} (h : r ≫ t = t') :
    pathReplacement.incl t' ≫ mapRight (𝟙 U) r h = r ≫ pathReplacement.incl t := by
  subst h
  rw [show pathReplacement.incl t = lift t (𝟙 S)
      ((Category.comp_id t).trans (Category.id_comp t).symm) from rfl,
    show pathReplacement.incl (r ≫ t) = lift (r ≫ t) (𝟙 S')
      ((Category.comp_id (r ≫ t)).trans (Category.id_comp _).symm) from rfl]
  refine hom_ext ?_ ?_ ?_
  · simp [mapRight_fst, lift_fst]
  · simp [mapRight_snd, lift_snd, lift_snd_assoc]
  · simp [mapRight_path, lift_path]

/-- The square of `pasteSnd` on path replacements commutes with a change of the point. -/
theorem snd_incl_mapRight (r : S' ⟶ S) (h : r ≫ t = t') (h₁ : r ≫ t ≫ g = t' ≫ g) :
    (snd (𝟙 V) (t' ≫ g) ≫ pathReplacement.incl t') ≫ mapRight (𝟙 U) r h =
      mapRight (𝟙 V) r h₁ ≫ snd (𝟙 V) (t ≫ g) ≫ pathReplacement.incl t := by
  rw [mapRight_snd_assoc, Category.assoc, incl_mapRight]

variable (f : X ⟶ W) (g : W ⟶ V) {t : S ⟶ V} {t' : S' ⟶ V}

/-- The comparison of the fibre product of `f ≫ g` and `t` with that of `f` and the projection
`fibreProduct g t ⟶ W`. -/
def pasteFst (t : S ⟶ V) : fibreProduct (f ≫ g) t ⟶ fibreProduct f (fst g t) :=
  lift (fst (f ≫ g) t) (mapLeft f rfl) (mapLeft_fst f rfl).symm

/-- The map to the path replacement of a composite factors through the fibre product with the
second map. -/
theorem mapLeft_toPathReplacement (t : S ⟶ V) :
    mapLeft (g := t) f rfl ≫ toPathReplacement g t = toPathReplacement (f ≫ g) t := by
  refine hom_ext ?_ ?_ ?_
  · simp [toPathReplacement_fst, mapLeft_fst_assoc]
  · simp [toPathReplacement_snd, mapLeft_snd]
  · simp [toPathReplacement_path, mapLeft_path]

/-- The comparison sits over the inclusion of the fibre product in the path replacement. -/
theorem pasteFst_toPathReplacement (t : S ⟶ V) :
    pasteFst f g t ≫ toPathReplacement f (fst g t) =
      mapLeft f rfl ≫ pathReplacement.incl (fst g t) := by
  rw [show pathReplacement.incl (fst g t) = lift (fst g t) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
  refine hom_ext ?_ ?_ ?_
  · simp [pasteFst, toPathReplacement_fst, lift_fst, lift_fst_assoc, mapLeft_fst]
  · simp [pasteFst, toPathReplacement_snd, lift_snd]
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
      toPathReplacement_path, pasteFst, lift_path]
    simp [← Category.assoc, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
      mapLeft_fst]

/-- Changes of the first and the second factor commute. -/
theorem mapLeft_mapRight (r : S' ⟶ S) (h : r ≫ t = t') :
    mapLeft (g := t') f rfl ≫ mapRight g r h = mapRight (f ≫ g) r h ≫ mapLeft f rfl := by
  refine hom_ext ?_ ?_ ?_
  · simp [mapRight_fst, mapRight_fst_assoc, mapLeft_fst]
  · simp [mapRight_snd, mapLeft_snd, mapLeft_snd_assoc]
  · simp [mapRight_path, mapLeft_path]

/-- The comparisons commute with a change of the point. -/
theorem pasteFst_mapRight (r : S' ⟶ S) (h : r ≫ t = t') :
    pasteFst f g t' ≫ mapRight f (mapRight g r h) (mapRight_fst r h) =
      mapRight (f ≫ g) r h ≫ pasteFst f g t := by
  refine hom_ext ?_ ?_ ?_
  · simp [pasteFst, mapRight_fst, lift_fst]
  · simp [pasteFst, mapRight_snd, lift_snd, lift_snd_assoc, mapLeft_mapRight]
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
      mapRight_path, pasteFst, lift_path]
    simp [← Category.assoc, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
      mapRight_fst]

end DerivedGeometry.Prestack.fibreProduct

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X U V W S : Prestack k}

/-- The fibre product with a base change has the sheaves of the fibre product with the composite
point. -/
theorem isEquivalence_qcohHo_map_pasteSnd (f : X ⟶ V) (g : U ⟶ V) (t : S ⟶ U) :
    (qcohHo.map (fibreProduct.pasteSnd f g t).op).toFunctor.IsEquivalence :=
  isEquivalence_qcohHo_map_lift_left _ _ (fibreProduct.leftFibrations_snd f g)
    (fibreProduct.isPullback_mapRight_snd f g t) _

/-- The fibre product with a composite has the sheaves of the iterated fibre product. -/
theorem isEquivalence_qcohHo_map_pasteFst (f : X ⟶ W) (g : W ⟶ V) (t : S ⟶ V) :
    (qcohHo.map (fibreProduct.pasteFst f g t).op).toFunctor.IsEquivalence :=
  isEquivalence_qcohHo_map_lift_right _ _ (fibreProduct.leftFibrations_fst g t)
    (fibreProduct.isPullback_fst_mapLeft f g t) _

/-- A prestack has the sheaves of a path replacement of a map into it, after inclusion. -/
theorem isEquivalence_qcohHo_map_snd_incl (g : U ⟶ V) (t : S ⟶ U) :
    (qcohHo.map (fibreProduct.snd (𝟙 V) (t ≫ g) ≫ pathReplacement.incl t).op).toFunctor
      |>.IsEquivalence := by
  have := isEquivalence_qcohHo_map_of_rlp (fibreProduct.snd (𝟙 V) (t ≫ g))
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id (t ≫ g).hom V.property)
  have := isEquivalence_qcohHo_map_incl t
  rw [op_comp, qcohHo.map_comp, Cat.Hom.comp_toFunctor]
  infer_instance

end DerivedGeometry.Prestack
