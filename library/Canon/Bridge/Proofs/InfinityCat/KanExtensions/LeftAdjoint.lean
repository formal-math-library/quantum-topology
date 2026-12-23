import Canon.Bridge.Proofs.InfinityCat.KanExtensions.AdjointUnit
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.PointwiseUnit
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnitInvertible

/-!
# Every left adjoint of restriction computes pointwise left Kan extensions

For small quasicategories `C` and `D`, a map `f : C ⟶ D` and a quasicategory with small colimits,
restriction along `f` has a left adjoint, and the unit of any left adjoint at a functor exhibits the
value of the adjoint as a pointwise left Kan extension; it is invertible if `f` is fully faithful.

See more: Lurie, *Higher topos theory*, Propositions 4.3.2.15 and 4.3.3.7.

## Main results

* `InfinityCat.KanExtensions.exists_adjunction_restriction`
* `InfinityCat.KanExtensions.isPointwiseLeftKanExtension_unit`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (inclSource inclBase toBase)
open InfinityCat.TwoCells (funSimplex)
open InfinityCat.MapEdge (mapVertex mapVertex_injective)
open InfinityFoundations (IsPointwiseLeftKanExtension)

universe w u

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}}

/-- Restriction takes the vertex of a functor to that of its restriction. -/
theorem pre_app_mapVertex (f : C ⟶ D) (G : D ⟶ E) :
    ((MonoidalClosed.pre f).app E).app _ (mapVertex G) = mapVertex (f ≫ G) := by
  apply Functor.functorHom_ext
  intro m p
  rfl

/-- The vertex of a member of a family of functors. -/
theorem mapVertex_fibreIncl_uncurry {Y : SSet.{u}} (L : Y ⟶ (ihom D).obj E) (y : Y _⦋0⦌) :
    mapVertex (fibreIncl y ≫ MonoidalClosed.uncurry L) = L.app _ y := by
  obtain ⟨h, hh⟩ := TwoCells.exists_funSimplex_eq (X := D) (Y := E) (L.app _ y)
  have e : MonoidalClosed.uncurry ((SSet.yonedaEquiv.symm y : Δ[0] ⟶ Y) ≫ L) = h := by
    rw [← uncurry_yonedaEquiv_symm_funSimplex h, hh]
    exact congrArg MonoidalClosed.uncurry (SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_comp _ _).trans ((congrArg (L.app _) (Equiv.apply_symm_apply _ _)).trans
        (Equiv.apply_symm_apply _ _).symm)))
  rw [← hh, ← e, MonoidalClosed.uncurry_natural_left]
  show funSimplex (fst D Δ[0] ≫ fibreIncl y ≫ MonoidalClosed.uncurry L) = _
  refine congrArg funSimplex ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ MonoidalClosed.uncurry L)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [fibreIncl]) ?_)
  rw [InfinityFoundations.yonedaEquiv_symm_vertex y]
  simp [fibreIncl, SSet.comp_const]

/-- The vertex of the restriction of a member of a family is the value of the restricted family. -/
theorem mapVertex_comp_fibreIncl_uncurry {Y : SSet.{u}} (g : C ⟶ D) {L : Y ⟶ (ihom D).obj E}
    {L' : Y ⟶ (ihom C).obj E} (h : L ≫ (MonoidalClosed.pre g).app E = L') (y : Y _⦋0⦌) :
    mapVertex (g ≫ fibreIncl y ≫ MonoidalClosed.uncurry L) = L'.app _ y := by
  rw [← pre_app_mapVertex, mapVertex_fibreIncl_uncurry, ← h]
  rfl

/-- The component of the transformation of restrictions induced by a homotopy. -/
theorem uncurry_lift_const_precompTransformation {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y)
    (G : Y ⟶ E) :
    MonoidalClosed.uncurry (lift (SSet.const (mapVertex G)) (𝟙 Δ[1]) ≫
      precompTransformation E h) = h ≫ G := by
  rw [MonoidalClosed.uncurry_natural_left, precompTransformation, MonoidalClosed.uncurry_curry]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rfl

variable [Quasicategory E] [Quasicategory C] [Quasicategory D] (f : C ⟶ D)

/-- Restriction to a quasicategory with small colimits along a map of small quasicategories has a
left adjoint. -/
theorem exists_adjunction_restriction (hC : ∀ n, Small.{w} (C.obj n))
    (hD : ∀ n, Small.{w} (D.obj n)) (hE : HasSmallColimits.{w} E) :
    ∃ L, Nonempty (InfinityCat.Adjunction L (restriction (E := E) f)) :=
  let ⟨_, _, _, F, adj, _, _⟩ :=
    exists_leftAdjoint f (hasColimitsAlong_of_hasSmallColimits f hC hD hE)
  ⟨F, ⟨adj⟩⟩

/-- The unit of any left adjoint of restriction exhibits its values as pointwise left Kan
extensions. -/
theorem isPointwiseLeftKanExtension_unit (hC : ∀ n, Small.{w} (C.obj n))
    (hD : ∀ n, Small.{w} (D.obj n)) (hE : HasSmallColimits.{w} E)
    {L : (⟨(ihom C).obj E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(ihom D).obj E, inferInstance⟩}
    (adj : InfinityCat.Adjunction L (restriction f)) {F : C ⟶ E} {G : D ⟶ E}
    (hG : mapVertex G = L.hom.app _ (mapVertex F)) :
    IsPointwiseLeftKanExtension f F G
      (MonoidalClosed.uncurry (lift (SSet.const (mapVertex F)) (𝟙 Δ[1]) ≫ adj.unit)) := by
  obtain ⟨L₁, hL₁, hext, L₀, adj₀, hL₀, hunit⟩ :=
    exists_leftAdjoint f (hasColimitsAlong_of_hasSmallColimits f hC hD hE)
  let v : ((ihom C).obj E) _⦋0⦌ := mapVertex F
  let G₁ : mapCollage f ⟶ E := fibreIncl v ≫ MonoidalClosed.uncurry L₁
  have hG₁ : mapVertex G₁ = L₁.app _ v := mapVertex_fibreIncl_uncurry L₁ v
  have hF : inclSource f ≫ G₁ = F :=
    mapVertex_injective (mapVertex_comp_fibreIncl_uncurry (inclSource f) hL₁ v)
  have hG₀ : mapVertex (inclBase f ≫ G₁) = L₀.hom.app _ v :=
    mapVertex_comp_fibreIncl_uncurry (inclBase f) hL₀.symm v
  have hη₀ : inclSource f ▷ Δ[1] ≫ toBase f ≫ G₁ =
      MonoidalClosed.uncurry (lift (SSet.const v) (𝟙 Δ[1]) ≫ adj₀.unit) := by
    have hl : lift (SSet.const v) (𝟙 Δ[1]) ≫ L₁ ▷ Δ[1] =
        lift (SSet.const (mapVertex G₁)) (𝟙 Δ[1]) := by
      rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hG₁]
    rw [hunit, reassoc_of% hl]
    refine Eq.trans ?_ ((congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).symm.trans
      (MonoidalClosed.uncurry_pre_app _ _ _)).symm
    rw [uncurry_lift_const_precompTransformation]
  have hLKE := isPointwiseLeftKanExtension_of_isExtendedAt f (G := G₁) fun d ↦ hext d v
  rw [hF] at hLKE
  let η : C ⊗ Δ[1] ⟶ E :=
    MonoidalClosed.uncurry (lift (SSet.const v) (𝟙 Δ[1]) ≫ adj.unit)
  obtain ⟨η_src, η_tgt⟩ := ends_of_funSimplex_eq (a := F) (b := f ≫ G) rfl
    ((pre_app_mapVertex f G).symm.trans (congrArg _ hG))
    (TwoCells.componentEdge (f := 𝟙 _) (g := L ≫ restriction f) adj.unit adj.ι₀_unit
      adj.ι₁_unit v)
    (h := η) (by
      rw [← yonedaEquiv_curry_eq_funSimplex, MonoidalClosed.curry_uncurry]
      rfl)
  obtain ⟨θ, θ₀, θ₁, hθ, e⟩ := exists_invertible_comp_unit f adj₀ adj hG₀ hG hη₀ rfl
    hLKE.1 hLKE.2.1 η_src η_tgt
  exact isPointwiseLeftKanExtension_of_isInvertibleTransformation hLKE θ θ₀ θ₁ hθ η_src η_tgt e

end InfinityCat.KanExtensions
