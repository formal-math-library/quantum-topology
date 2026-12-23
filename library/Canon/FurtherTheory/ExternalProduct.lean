import Canon.DerivedGeometry.IntegralTransform
import Canon.FurtherTheory.QCModule
import Canon.InfinityCat.MonoidalTensor
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# The external product of sheaves over a base

For maps `f : X ⟶ Y` and `g : Z ⟶ Y` of prestacks, a sheaf `F` on `X` and a sheaf `G` on `Z` have an
external product `p^* F ⊗ q^* G` on the fibre product of `f` and `g`, with projections `p` and `q`.
It is balanced over the sheaves `V` on `Y`, as `p^* f^* V` and `q^* g^* V` are equivalent, and so it
is a functor `(F, V₁, …, Vₙ, G) ↦ p^* F ⊗ p^* f^* V₁ ⊗ ⋯ ⊗ p^* f^* Vₙ ⊗ q^* G` out of the two-sided
bar construction.

## Main definitions

* `FurtherTheory.IsExternalProduct f g P`: the functor `P` out of the bar construction of sheaves
  on `X` and sheaves on `Z` over sheaves on `Y` is the external product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory

section

variable {A A' B B' C C' E : SSet.{u}} {qB : B ⟶ NDelta.{u} 1} {qB' : B' ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qC' : C' ⟶ NDelta.{u} 1} {β : B ⟶ B'} {γ : C ⟶ C'}

/-- A monoidal functor, applied to the actions of two monoidal infinity-categories on themselves. -/
def selfTensoredMap (hβ : IsMonoidalFunctor qB qB' β) :
    (selfTensored qB : SSet.{u}) ⟶ selfTensored qB' :=
  Subcomplex.lift ((selfTensored qB).ι ≫ (ihom (Δ[1] : SSet.{u})).map β)
    (selfTensored.range_le _ (by
      simp only [Category.assoc]
      rw [← Functor.map_comp, hβ.1, selfTensored.ι_map, reassoc_of% map_arrowEnd β 1,
        reassoc_of% hβ.1, selfTensored.toBase]
      rfl) fun y => by
      change IsCoCartesianEdge qB' (ihomEdge
        (((ihom (Δ[1] : SSet.{u})).map β).app _ ((selfTensored qB).ι.app _ y)))
      rw [ihomEdge_map_app]
      exact hβ.2 _ (selfTensored.isCoCartesianEdge_vertex y))

theorem selfTensoredMap_toOperad (hβ : IsMonoidalFunctor qB qB' β) :
    selfTensoredMap hβ ≫ selfTensored.toOperad qB' = selfTensored.toOperad qB ≫ β := by
  rw [selfTensoredMap, selfTensored.toOperad, Subcomplex.lift_ι_assoc, Category.assoc,
    map_arrowEnd, selfTensored.toOperad, Category.assoc]

/-- Let `B` and `C` be tensored over `A` through monoidal functors `F` and `G`, and `B'` and `C'`
over `A'` through `F'` and `G'`.  Functors `φ`, `β` and `γ` that are compatible with these give a
functor `(b, a₁, …, aₙ, c) ↦ (β b, φ a₁, …, φ aₙ, γ c)` of the two-sided bar constructions. -/
def barMap {F : A ⟶ B} {F' : A' ⟶ B'} {G : A ⟶ C} {G' : A' ⟶ C'} (φ : A ⟶ A') (β : B ⟶ B')
    (γ : C ⟶ C') (hβ : IsMonoidalFunctor qB qB' β) (hγ : IsMonoidalFunctor qC qC' γ)
    (hF : F ≫ β = φ ≫ F') (hG : G ≫ γ = φ ≫ G') :
    pullback (pullback.fst F (selfTensored.toOperad (reversedMonoidal qB)))
        (pullback.fst G (selfTensored.toOperad qC)) ⟶
      pullback (pullback.fst F' (selfTensored.toOperad (reversedMonoidal qB')))
        (pullback.fst G' (selfTensored.toOperad qC')) :=
  pullback.map _ _ _ _
    (pullback.map _ _ _ _ φ (selfTensoredMap (ModuleReversal.isMonoidalFunctor_reversed hβ)) β hF
      (selfTensoredMap_toOperad _).symm)
    (pullback.map _ _ _ _ φ (selfTensoredMap hγ) γ hG (selfTensoredMap_toOperad _).symm) φ
    (pullback.lift_fst _ _ _).symm (pullback.lift_fst _ _ _).symm

/-- The two-sided bar construction `E ×_E E` of a monoidal infinity-category `q : E ⟶ N(Δᵒᵖ)` that
acts on itself from the right and from the left. -/
abbrev selfBar (q : E ⟶ NDelta.{u} 1) : SSet.{u} :=
  pullback (pullback.fst (𝟙 E) (selfTensored.toOperad (reversedMonoidal q)))
    (pullback.fst (𝟙 E) (selfTensored.toOperad q))

/-- A functor `m` out of the bar construction `E ×_E E` of a monoidal infinity-category is the
*multiplication* if it inverts the edges that are coCartesian over `N(Δᵒᵖ)` and, on the fibre over
`[0]`, which consists of pairs of objects, it is the tensor product of the two entries. -/
def IsBarMultiplication (q : E ⟶ NDelta.{u} 1)
    (m : selfBar q ⟶ (deltaUnderlying 1 q : SSet.{u})) : Prop :=
  (∀ e, IsCoCartesianEdge (barToBase q _ _) e → IsInvertibleEdge (Edge.mk' (m.app _ e))) ∧
    ∃ (T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
        (deltaUnderlying 1 q : SSet.{u})) (e : (fibre (barToBase q _ _) _ : SSet.{u}) ⟶ _),
      IsMonoidalProduct q T ∧
      e ≫ ((deltaUnderlying 1 q).ι ⊗ₘ (deltaUnderlying 1 q).ι) =
        (fibre (barToBase q _ _) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ CartesianMonoidalCategory.lift
          (pullback.fst _ _ ≫ pullback.snd _ _ ≫ selfTensored.source (reversedMonoidal q))
          (pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source q) ∧
      AreNaturallyEquivalent ((fibre (barToBase q _ _) _).ι ≫ m) (e ≫ T)

end

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- Pullbacks of sheaves compose. -/
theorem associativeFunctor_qcPullback_comp {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (h : a ≫ b = c) :
    associativeFunctor (qcPullback b) (qcPullback_proj b) ≫
      associativeFunctor (qcPullback a) (qcPullback_proj a) =
        associativeFunctor (qcPullback c) (qcPullback_proj c) := by
  subst h
  exact (qcMonoidalPullback_comp a b).symm

/-- Families of sheaves on `X`, on `Y` and on the path replacement of `g : Z ⟶ Y` give families of
sheaves on `X`, on `Y` and on `Z`, by pullback of the last entry along the constant paths.  This
functor of bar constructions is an equivalence. -/
def constantPathsPullback (f : X ⟶ Y) (g : Z ⟶ Y) :
    pullback (qcRightModule f).hom (qcModule (pathReplacement.proj g)).hom ⟶
      pullback (qcRightModule f).hom (qcModule g).hom :=
  barMap (𝟙 _) (𝟙 _) (associativeFunctor (qcPullback (pathReplacement.incl g)) (qcPullback_proj _))
    ⟨Category.id_comp _, fun _ he => he⟩ (isMonoidalFunctor_associativeFunctor_qcPullback _).2.2
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((associativeFunctor_qcPullback_comp (pathReplacement.incl_proj g)).trans
      (Category.id_comp _).symm)

/-- Families of sheaves on `X`, on `Y` and on the path replacement of `g : Z ⟶ Y` give families of
sheaves on the fibre product of `f : X ⟶ Y` and `g`, by pullback along its maps to these three
prestacks, which commute. -/
def fibreProductPullback (f : X ⟶ Y) (g : Z ⟶ Y) :
    pullback (qcRightModule f).hom (qcModule (pathReplacement.proj g)).hom ⟶
      selfBar (associativeMonoidal (qcProj (fibreProduct f g))) :=
  barMap (associativeFunctor (qcPullback (fibreProduct.fst f g ≫ f)) (qcPullback_proj _))
    (associativeFunctor (qcPullback (fibreProduct.fst f g)) (qcPullback_proj _))
    (associativeFunctor (qcPullback (fibreProduct.toPathReplacement f g)) (qcPullback_proj _))
    (isMonoidalFunctor_associativeFunctor_qcPullback _).2.2
    (isMonoidalFunctor_associativeFunctor_qcPullback _).2.2
    ((associativeFunctor_qcPullback_comp rfl).trans (Category.comp_id _).symm)
    ((associativeFunctor_qcPullback_comp (fibreProduct.toPathReplacement_proj f g)).trans
      (Category.comp_id _).symm)

/-- For maps `f : X ⟶ Y` and `g : Z ⟶ Y`, let `P` be a functor from the bar construction of sheaves
on `X` and sheaves on `Z` over sheaves on `Y` to sheaves on the fibre product, whose projections are
`p` and `q`.  It is the *external product*
`(F, V₁, …, Vₙ, G) ↦ p^* F ⊗ p^* f^* V₁ ⊗ ⋯ ⊗ p^* f^* Vₙ ⊗ q^* G` if it is naturally equivalent to
pullback to the fibre product followed by the tensor product there.  Sheaves on `Z` are taken here
as sheaves on the path replacement of `g`, to which the fibre product has a projection that commutes
with `p` over `Y`.

See more: ben-zvi-francis-nadler-integral-transforms p.31
See more: gaitsgory-rozenblyum-vol1 p.195 ; gaitsgory-rozenblyum-vol1 p.197
Convention: the functor on the relative tensor product is given by the balanced functor on the bar construction that induces it; it is determined up to natural equivalence, and so is a condition on `P`. -/
def IsExternalProduct (f : X ⟶ Y) (g : Z ⟶ Y)
    (P : pullback (qcRightModule f).hom (qcModule g).hom ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})) :
    Prop :=
  ∃ m, IsBarMultiplication (associativeMonoidal (qcProj (fibreProduct f g))) m ∧
    AreNaturallyEquivalent (constantPathsPullback f g ≫ P) (fibreProductPullback f g ≫ m)

end FurtherTheory
