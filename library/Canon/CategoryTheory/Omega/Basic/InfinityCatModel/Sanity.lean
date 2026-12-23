import Canon.CategoryTheory.Omega.Basic.InfinityCatModel
import Canon.HigherCat.UnivalentTower.Sanity
import Canon.HigherCat.ZeroTruncated.Sanity
import Canon.InfinityCat.Localization.Sanity
import Canon.Lemmas.ComplementaryLemmas.InftyCat.Components
import Canon.Lemmas.ComplementaryLemmas.InftyCat.Composition
import Canon.Lemmas.ComplementaryLemmas.InftyCat.MorphismFunctor
import Canon.Lemmas.ComplementaryLemmas.InftyCat.StrictTower
import Canon.Lemmas.ComplementaryLemmas.InftyCat.SuspensionMor
import Canon.Lemmas.ComplementaryLemmas.InftyCat.UnivalentSuspension
import Canon.Lemmas.InfinityCat.LocalizationQuasiIso

/-!
# Tests of the ∞-category of ∞-categories

The ∞-category `∞Cat` with its functor `Mor` is unique up to equivalence. Its objects are the towers
of n-fold Segal spaces, and the morphisms of an ∞-category are read off from its tower. The
morphisms compose. The delooping of a group is strict and not univalent, its classifying space is
univalent and not strict.
-/

namespace ComplementaryLemmas.InfinityCatModel

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat InfinityCat.LocalizationSanity

/-- `∞Cat` and its functor `Mor` exist. -/
theorem nonempty : Nonempty SSet.InfinityCatModel.{u} := by
  obtain ⟨L, N, i, j, g, hi, hb, hj, -, h⟩ := exists_localizations_mor.{u}
  exact ⟨⟨L, i, hi, hb, N, j, hj, g, h⟩⟩

variable (M : SSet.InfinityCatModel.{u})

/-- Any two choices of `∞Cat` are equivalent, compatibly with the functors `Mor`. -/
theorem exists_isEquivalence (M' : SSet.InfinityCatModel.{u}) :
    ∃ (G : M.cat ⟶ M'.cat) (H : M.bipointed ⟶ M'.bipointed), IsEquivalence G ∧ IsEquivalence H ∧
      AreNaturallyEquivalent (M.morFunctor ≫ G) (H ≫ M'.morFunctor) := by
  obtain ⟨G, hG, hG'⟩ := exists_isEquivalence_of_isLocalization M.isLocalization M'.isLocalization
  obtain ⟨H, hH, hH'⟩ := exists_isEquivalence_of_isLocalization M.isLocalization_bipointed
    M'.isLocalization_bipointed
  have := M'.isLocalization.1
  have := M'.isLocalization_bipointed.1
  refine ⟨G, H, hG, hH, areNaturallyEquivalent_of_comp M.isLocalization_bipointed ?_⟩
  rw [← Category.assoc, M.ofBipointed_morFunctor, Category.assoc, ← Category.assoc]
  refine (hG'.comp_left (nerveMap Bipointed.mor)).trans ?_
  rw [← M'.ofBipointed_morFunctor]
  exact (hH'.comp_right M'.morFunctor).symm

/-- A functor of towers that is a weak equivalence at every level is an equivalence in `∞Cat`. -/
theorem exists_isInvertibleEdge :
    ∀ (M : SSet.InfinityCatModel.{u}) (A B : InftyCat.{u}) (F : A ⟶ B),
      InftyCat.weakEquivalences F →
        ∃ e : SSet.Edge (M.ofTower A) (M.ofTower B), IsInvertibleEdge e :=
  fun M _ _ F hF => ⟨(nerve.edgeMk F).map M.ofInftyCat,
    isInvertibleEdge_map_of_isLocalization (W := InftyCat.weakEquivalences) M.isLocalization F hF⟩

/-- Every object of `∞Cat` comes from its tower. -/
theorem ofTower_tower (C : M.cat _⦋0⦌) : M.ofTower (M.tower C) = C := by
  have h := (Equiv.ofBijective _ M.bijective).apply_symm_apply C
  exact (congrArg (M.ofInftyCat.app _) (nerveEquiv.symm_apply_apply _)).trans h

/-- Different towers are different objects of `∞Cat`, so the tower of `A` is `A`. -/
theorem tower_ofTower (A : InftyCat.{u}) : M.tower (M.ofTower A) = A :=
  nerveEquiv.symm.injective (M.bijective.injective (ofTower_tower M (M.ofTower A)))

/-- An isomorphism of towers is an equivalence in `∞Cat`. -/
theorem exists_isInvertibleEdge_of_isIso {C D : InftyCat.{u}} (F : C ⟶ D) (hF : IsIso F) :
    ∃ e : SSet.Edge (M.ofTower C) (M.ofTower D), IsInvertibleEdge e :=
  ⟨(nerve.edgeMk F).map M.ofInftyCat,
    EquivalenceSanity.isInvertibleEdge_map (isInvertibleEdge_edgeMk_of_isIso F) _⟩

/-- `Mor` takes the suspension of `A` with its objects `0` and `1` to `A`. -/
theorem exists_morFunctor_susp :
    ∀ (M : SSet.InfinityCatModel.{u}) (A : InftyCat.{u}),
      ∃ e : SSet.Edge (M.ofTower A) (M.morFunctor.app _ (M.ofBipointed.app _
        (nerveEquiv.symm ⟨A.susp, A.suspPt 0, A.suspPt 1⟩))), IsInvertibleEdge e :=
  fun M A => by
    have h (B : Bipointed.{u}) : M.morFunctor.app (op ⦋0⦌) (M.ofBipointed.app (op ⦋0⦌)
        (nerveEquiv.symm B)) = M.ofTower (Bipointed.mor.obj B) := by
      have h' : (nerveMap Bipointed.mor).app (op ⦋0⦌) (nerveEquiv.symm B) =
          nerveEquiv.symm (Bipointed.mor.obj B) := nerveEquiv.injective rfl
      exact (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm B))
        M.ofBipointed_morFunctor).trans (congrArg (M.ofInftyCat.app (op ⦋0⦌)) h')
    exact h ⟨A.susp, A.suspPt 0, A.suspPt 1⟩ ▸
      exists_isInvertibleEdge_of_isIso M _ A.isIso_toMorSusp

/-- The objects of the suspension `S(A)` form the set `{0, 1}`. Its morphisms from `0` to `1` are
`A`, those from an object to itself are trivial, and there are none from `1` to `0`. -/
theorem exists_susp (A : M.cat _⦋0⦌) :
    ∃ i : discrete.obj (ULift.{u} (Fin 2)) ≅ M.obj (M.susp A),
      (∃ e : SSet.Edge A (M.mor (M.susp A) (i.hom.app _ ⟨0⟩) (i.hom.app _ ⟨1⟩)),
        IsInvertibleEdge e) ∧
      (∀ k, ∃ e : SSet.Edge M.point (M.mor (M.susp A) (i.hom.app _ k) (i.hom.app _ k)),
        IsInvertibleEdge e) ∧
      IsEmpty ((M.obj (M.mor (M.susp A) (i.hom.app _ ⟨1⟩) (i.hom.app _ ⟨0⟩))) _⦋0⦌) := by
  suffices h : ∀ T : InftyCat.{u}, T = (M.tower A).susp →
      ∃ i : discrete.obj (ULift.{u} (Fin 2)) ≅ T.objects,
        (∃ e : SSet.Edge A (M.ofTower (T.mor (i.hom.app _ ⟨0⟩) (i.hom.app _ ⟨1⟩))),
          IsInvertibleEdge e) ∧
        (∀ k, ∃ e : SSet.Edge M.point (M.ofTower (T.mor (i.hom.app _ k) (i.hom.app _ k))),
          IsInvertibleEdge e) ∧
        IsEmpty ((M.obj (M.ofTower (T.mor (i.hom.app _ ⟨1⟩) (i.hom.app _ ⟨0⟩)))) _⦋0⦌) from
    h _ (tower_ofTower M _)
  rintro _ rfl
  have := (M.tower A).isIso_suspObjects
  have := kanComplex_stdSimplex_zero.{u}
  have h (k : ULift.{u} (Fin 2)) :
      (M.tower A).suspObjects.app (op ⦋0⦌) k = (M.tower A).suspPt k.down :=
    NUpleSimplicialSpace.SuspensionSimplex.ext_of_isConstantMap
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))) rfl
  refine ⟨asIso (M.tower A).suspObjects, ?_, fun k => ?_, ?_⟩
  · have h' := exists_isInvertibleEdge_of_isIso M _ (M.tower A).isIso_toMorSusp
    rw [← h ⟨0⟩, ← h ⟨1⟩, ofTower_tower] at h'
    exact h'
  · have h' := exists_isInvertibleEdge_of_isIso M _ ((M.tower A).isIso_idMor_susp k.down)
    rw [← h k] at h'
    exact h'
  · have h' := (M.tower A).isEmpty_mor_susp 0 (op (zeroIndex 0))
    rw [SSet.InfinityCatModel.obj, tower_ofTower]
    rw [← h ⟨0⟩, ← h ⟨1⟩] at h'
    exact h'

/-- The space of morphisms from `x` to `y` is that of the tower. -/
theorem obj_mor (C : M.cat _⦋0⦌) (x y : (M.obj C) _⦋0⦌) :
    M.obj (M.mor C x y) = ((M.tower C).mor x y).objects :=
  congrArg InftyCat.objects (tower_ofTower M _)

/-- Every object has an identity, and morphisms `x ⟶ y` and `y ⟶ z` have a composite `x ⟶ z`. -/
theorem nonempty_mor (C : M.cat _⦋0⦌) (x y z : (M.obj C) _⦋0⦌) :
    Nonempty ((M.obj (M.mor C x x)) _⦋0⦌) ∧ ((M.obj (M.mor C x y)) _⦋0⦌ →
      (M.obj (M.mor C y z)) _⦋0⦌ → Nonempty ((M.obj (M.mor C x z)) _⦋0⦌)) := by
  have := kanComplex_stdSimplex_zero.{u}
  rw [obj_mor, obj_mor, obj_mor, obj_mor]
  exact ⟨⟨((M.tower C).idMor x).obj (SSet.stdSimplex.objEquiv.symm (𝟙 _))⟩,
    (M.tower C).nonempty_mor⟩

/-- An ∞-category is strict if the objects, arrows, squares, … of its tower form sets. -/
theorem isStrict (C : M.cat _⦋0⦌) (hC : (M.tower C).HasDiscreteLevels) : M.IsStrict C := fun n => by
  induction n generalizing C with
  | zero => exact hC.isHomotopicallyDiscrete_objects
  | succ n ih =>
    exact ⟨hC.isHomotopicallyDiscrete_objects, fun x y =>
      ih _ ((tower_ofTower M ((M.tower C).mor x y)).symm ▸ hC.mor x y)⟩

/-- The delooping of a group, an ∞-category with one object, is strict, but not univalent: all its
morphisms are invertible. -/
theorem isStrict_and_not_isUnivalent_bar (G : Type u) [AddCommGroup G] [Nontrivial G] :
    M.IsStrict (M.ofTower (InftyCatTower.ofOne (bar 1 G) (bar_isNFoldSegal G))) ∧
      ¬ M.IsUnivalent (M.ofTower (InftyCatTower.ofOne (bar 1 G) (bar_isNFoldSegal G))) := by
  have key (n : ℕ) : ∀ k, HasConstantPaths ((InftyCatTower.extendOne (bar 1 G) n).obj k) := by
    induction n with
    | zero => exact fun k => hasConstantPaths_discrete _
    | succ n ih => exact fun k => ih _
  refine ⟨isStrict M _ ((tower_ofTower M _).symm ▸ fun n k => ?_), fun h => ?_⟩
  · cases n with
    | zero => exact hasConstantPaths_discrete _
    | succ n => exact key n k
  · exact InftyCatTower.not_isUnivalent_bar G
      ((congrArg InftyCatTower.IsUnivalent (tower_ofTower M _)).mp h)

/-- The classifying space of a group is univalent, but not strict. -/
theorem isUnivalent_and_not_isStrict_nerve (G : Type u) [Group G] [Nontrivial G] :
    M.IsUnivalent (M.ofTower (InftyCat.ofSpace (nerve (SingleObj G)))) ∧
      ¬ M.IsStrict (M.ofTower (InftyCat.ofSpace (nerve (SingleObj G)))) :=
  ⟨(congrArg InftyCatTower.IsUnivalent (tower_ofTower M _)).mpr (InftyCat.isUnivalent_ofSpace _),
    fun h => ZeroTruncatedSanity.not_isHomotopicallyDiscrete_nerve_singleObj G
      ((congrArg (fun B => IsHomotopicallyDiscrete (InftyCat.objects B))
        (tower_ofTower M _)).mp (h 0))⟩

/-- The point and the walking arrow are not equivalent: they have one and two objects. -/
theorem not_isInvertibleEdge_point_arrow (e : SSet.Edge M.point M.arrow) :
    ¬ IsInvertibleEdge e := fun he => by
  obtain ⟨t⟩ := InftyCat.nonempty_equiv_π₀ M.isLocalization he
  have := (M.tower M.point).isIso_suspObjects
  have t' := (π₀DiscreteEquiv (ULift.{u} (Fin 2))).symm.trans
    ((SSet.π₀Functor.mapIso (asIso (M.tower M.point).suspObjects)).toEquiv.trans t.symm)
  have hs (a b : SSet.π₀ (Δ[0] : SSet.{u})) : a = b := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact absurd (t'.injective (hs (t' ⟨0⟩) (t' ⟨1⟩))) (by simp)

end ComplementaryLemmas.InfinityCatModel
