import Canon.Lemmas.ComplementaryLemmas.BettiAction.Coherence
import Canon.Lemmas.ComplementaryLemmas.BettiAction.Points
import Canon.Lemmas.ComplementaryLemmas.BettiAction.TensorEndofunctor

/-!
# The action of representations along a local system

A local system `σ` with group `G` on `X` gives an action of `Rep(G)` on modules over `X`: a
representation of `G ^ I` gives a local system of modules on `X ^ I`, whose fibres act on modules by
the tensor product. If `G` is the group of the points of a group functor, then the representations
of the group functor act.
-/

universe w u₁ u₂ u₃

noncomputable section

open CategoryTheory GeometricLanglands Limits

namespace ComplementaryLemmas

variable {k : Type u₁} [CommRing k] {G : Type u₂} [Group G] {X : Type u₃} [TopologicalSpace X]

/-- The functor `− ⊗ M` on modules is linear and preserves colimits. -/
theorem linearCocontinuousEndofunctors_tensorRight (M : ModuleCat.{u₁} k) :
    linearCocontinuousEndofunctors k (ModuleCat.{u₁} k)
      ((MonoidalCategory.tensoringRight _).obj M) :=
  ⟨linearEndofunctor_tensorRight M, cocontinuousEndofunctors_tensorRight M⟩

/-- The functor `M ↦ − ⊗ M` from modules to the linear colimit-preserving endofunctors of
modules. -/
abbrev tensorAction (k : Type u₁) [CommRing k] :
    ModuleCat.{u₁} k ⥤ LinearCocontinuousEndofunctor k (ModuleCat.{u₁} k) :=
  tensorEndofunctor _ linearCocontinuousEndofunctors_tensorRight

/-- The action of `Rep(G)` on modules along a local system `σ` with group `G` on `X`. -/
def localSystemAction (σ : FundamentalGroupoid X ⥤ SingleObj G) :
    BettiAction.{w} k G X (ModuleCat.{u₁} k) where
  app := monodromyApp (tensorAction k) σ
  additive I :=
    inferInstanceAs (monodromyFunctor (powerLocalSystem σ I.as) (tensorAction k)).Additive
  linear I :=
    inferInstanceAs ((monodromyFunctor (powerLocalSystem σ I.as) (tensorAction k)).Linear k)
  preservesColimits I := inferInstanceAs (PreservesColimitsOfSize.{u₁, u₁}
    (monodromyFunctor (powerLocalSystem σ I.as) (tensorAction k)))
  naturality := monodromyAppNaturality (tensorAction k) σ
  naturality_id := monodromyApp_naturality_id (tensorAction k) σ
  naturality_comp := monodromyApp_naturality_comp (tensorAction k) σ
  monoidal I := monodromyFunctorMonoidal (powerLocalSystem σ I.as) (tensorAction k)
  naturality_isMonoidal f := isMonoidal_monodromyNaturality (tensorAction k) σ f.as.hom

/-- The action of the representations of a group functor `G` on modules along a local system `σ`
with group `G(k)` on `X`. -/
def algebraicLocalSystemAction {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}}
    (σ : FundamentalGroupoid X ⥤ SingleObj (PointGroup G)) :
    AlgebraicBettiAction k G X (ModuleCat.{u₁} k) :=
  DiagramAction.ofPoints (localSystemAction σ)

end ComplementaryLemmas
