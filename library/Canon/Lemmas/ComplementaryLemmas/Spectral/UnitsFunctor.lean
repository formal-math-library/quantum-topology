import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.Family
import Canon.Lemmas.InfinityCat.FunctorColimit

/-!
# The group of units as a functor

A functor `M` from a simplicial set `T` to the commutative monoids in the `∞`-category of spaces has
a group of units `GL₁(M)`: a functor `U` from `T` to the commutative groups with a natural
transformation `j : U ⟶ M` such that at each vertex `t` the maps into `U(t)⟨1⟩` are the invertible
maps into `M(t)⟨1⟩`.

## Main definitions and results

* `ComplementaryLemmas.SpecialFunctor.valueHom`: the value at `⟨n⟩` of a morphism of functors on finite
  based sets.
* `ComplementaryLemmas.SpecialFunctor.exists_unitsFunctor`: the functor of groups of units.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.SpecialFunctor

/-- Being the inclusion of the units does not change along equalities. -/
theorem IsUnits.congr {S S' : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w}} (h : S = S')
    {U U' : hoFunctor.obj kanComplexNerve.{w}} {j : U ⟶ S.obj (fin 1)} {j' : U' ⟶ S'.obj (fin 1)}
    (hj : Arrow.mk j = Arrow.mk j') (hu : IsUnits S j) : IsUnits S' j' := by
  subst h
  obtain ⟨rfl, h, hj⟩ := (Arrow.mk_eq_mk_iff _ _).1 hj
  obtain rfl : j = j' := by simpa using hj
  exact hu

section Value

variable {C : SSet.{w}} {F G : ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj C) _⦋0⦌}

/-- The value at `⟨n⟩` of an edge of functors on finite based sets. -/
def valueEdge (e : Edge F G) (n : FinBasedSet.Skel) :
    Edge ((homOfVertex F).app _ (nerveEquiv.symm (AsSmall.up.obj n)))
      ((homOfVertex G).app _ (nerveEquiv.symm (AsSmall.up.obj n))) :=
  (e.map (SSet.evalAt _ _)).ofEq (evalAt_app_eq_homOfVertex_app _ _)
    (evalAt_app_eq_homOfVertex_app _ _)

/-- The value at `⟨n⟩` of a morphism of functors on finite based sets, in the homotopy category. -/
def valueHom (e : Edge F G) (n : FinBasedSet.Skel) :
    (segalDiagram (homOfVertex F)).obj n ⟶ (segalDiagram (homOfVertex G)).obj n :=
  Truncated.HomotopyCategory.homMk (valueEdge e n).toTruncated

end Value

section Curry

variable (N X : SSet.{w})

/-- The beginning of a cylinder over a product. -/
theorem whiskerLeft_ι₀_associator_inv : N ◁ ι₀ ≫ (α_ N X Δ[1]).inv = ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
    simp [ι₀]

/-- The end of a cylinder over a product. -/
theorem whiskerLeft_ι₁_associator_inv : N ◁ ι₁ ≫ (α_ N X Δ[1]).inv = ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
    simp [ι₁]

variable {N X}

/-- The values of the components of a curried homotopy are the components of the homotopy. -/
theorem curry_comp_evalAt {C : SSet.{w}} (H : (N ⊗ X) ⊗ Δ[1] ⟶ C) (n : N _⦋0⦌) (t : X _⦋0⦌) :
    lift (SSet.const t) (𝟙 Δ[1]) ≫ curry ((α_ N X Δ[1]).inv ≫ H) ≫ SSet.evalAt C n =
      lift (SSet.const ((lift (𝟙 N) (SSet.const t)).app _ n)) (𝟙 Δ[1]) ≫ H := by
  rw [comp_evalAt, uncurry_curry, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ H) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · simp only [Category.assoc, associator_inv_fst_fst, lift_fst, comp_lift, SSet.const_comp]
    rfl
  · simp only [Category.assoc, associator_inv_fst_snd, lift_fst, lift_snd_assoc, comp_lift,
      SSet.const_comp, Category.comp_id]
    exact congrArg SSet.const (SSet.const_app_vertex t n).symm
  · simp only [Category.assoc, associator_inv_snd, lift_snd, lift_snd_assoc, comp_lift,
      Category.comp_id]

end Curry

/-- **The group of units as a functor.**  For a functor `M` to the commutative monoids in spaces
there are a functor `U` to the commutative groups and a natural transformation `j : U ⟶ M` such that
at each vertex `t` composition with `j` identifies the maps into `U(t)⟨1⟩` with the invertible maps
into `M(t)⟨1⟩`. -/
theorem exists_unitsFunctor {T : SSet.{w + 1}}
    (M : T ⟶ (commMonoidObjects kanComplexNerve.{w} : SSet.{w + 1})) :
    ∃ (U : T ⟶ (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1}))
      (j : T ⊗ Δ[1] ⟶ (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w})
      (h₀ : ι₀ ≫ j = U ≫ (commGroupObjects _).ι) (h₁ : ι₁ ≫ j = M ≫ (commMonoidObjects _).ι),
      ∀ t : T _⦋0⦌, IsUnits (segalDiagram (homOfVertex (M.app _ t).1))
        (valueHom (MapEdge.component j h₀ h₁ t) (fin 1)) := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have e (t : T _⦋0⦌) := homOfVertex_app (M ≫ (commMonoidObjects _).ι) t
  obtain ⟨q, H, h₀, h₁, hH⟩ := exists_units (p := uncurry (M ≫ (commMonoidObjects _).ι)) fun t =>
    e t ▸ (vertex_mem_fullSubcomplex_iff_pred _ _).1 (M.app _ t).2
  let U : T ⟶ (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1}) :=
    Subcomplex.lift (curry q) (by
      rintro n _ ⟨x, rfl⟩ f
      rw [← NatTrans.naturality_apply, homOfVertex_curry_app]
      exact (hH _).1)
  have k₀ : ι₀ ≫ curry ((α_ _ T Δ[1]).inv ≫ H) = U ≫ (commGroupObjects _).ι := by
    refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
    rw [← Category.assoc]
    exact (congrArg (· ≫ H) (whiskerLeft_ι₀_associator_inv _ T)).trans h₀
  have k₁ : ι₁ ≫ curry ((α_ _ T Δ[1]).inv ≫ H) = M ≫ (commMonoidObjects _).ι := by
    refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    rw [← Category.assoc]
    exact (congrArg (· ≫ H) (whiskerLeft_ι₁_associator_inv _ T)).trans h₁
  refine ⟨U, curry ((α_ _ T Δ[1]).inv ≫ H), k₀, k₁, fun t => IsUnits.congr ?_ ?_ (hH t).2⟩
  · refine Eq.trans ?_ (congrArg segalDiagram (e t)).symm
    rw [segalDiagram, Functor.map_comp]
    rfl
  · exact Truncated.HomotopyCategory.congr_arrowMk_homMk (MapEdge.component H h₀ h₁
      ((lift (𝟙 _) (SSet.const t)).app _ (nerveEquiv.symm (AsSmall.up.obj (fin 1))))).toTruncated
      (valueEdge (MapEdge.component _ k₀ k₁ t) (fin 1)).toTruncated
      (congrArg SSet.yonedaEquiv (curry_comp_evalAt H _ t).symm)

end ComplementaryLemmas.SpecialFunctor
