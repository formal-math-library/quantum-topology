import Canon.CategoryTheory.Presentable.DGCategory.Rigid.Algebra
import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.Equivalences
import Canon.Lemmas.InfinityCat.CatElements.JointEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.TrivialAlgebraMap

/-!
# The trivial algebra is rigid

The unit of a monoidal infinity-category is an algebra whose multiplication and unit are
equivalences.  In the families of its tensor products all maps between groupings with the same
groups are equivalences, so the algebra is rigid.

## Main results

* `ComplementaryLemmas.isRigidFamily_of_isEquivalence`: families of equivalences are rigid.
* `ComplementaryLemmas.isRigidAlgebra_of_isCoCartesian`: the trivial algebra is rigid.
* `ComplementaryLemmas.exists_isRigid`: so the base is a rigid monoidal DG category over itself.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat SimplexCategory

namespace ComplementaryLemmas

/-- An equivalence has a right adjoint that preserves colimits, its inverse. -/
theorem hasContinuousRightAdjoint_of_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y}
    (h : IsEquivalence F) : HasContinuousRightAdjoint.{w} F := by
  obtain ⟨hX, hY, -⟩ := id h
  obtain ⟨G, adj, hG, -⟩ := exists_adjointEquivalence (C := ⟨X, hX⟩) (D := ⟨Y, hY⟩)
    (F := ObjectProperty.homMk F) h
  exact ⟨hX, hY, G.hom, ⟨adj⟩, hG.preservesSmallColimits⟩

/-- A square of maps between groupings commutes if it does on the factors and on the groups. -/
theorem tensorPower_map_comp {a b a' b' c d c' d' : SimplexCategory} {f : b ⟶ a} {f' : b' ⟶ a'}
    {k : d ⟶ c} {k' : d' ⟶ c'} {g : a' ⟶ a} {h : b' ⟶ b} {w : h ≫ f = f' ≫ g} {m : c' ⟶ a'}
    {n : d' ⟶ b'} {x : n ≫ f' = k' ≫ m} {g' : c ⟶ a} {h' : d ⟶ b} {w' : h' ≫ f = k ≫ g'}
    {m' : c' ⟶ c} {n' : d' ⟶ d} {x' : n' ≫ k = k' ≫ m'} (e : m ≫ g = m' ≫ g')
    (e' : n ≫ h = n' ≫ h') :
    TensorPower.map.{u} g h w ≫ TensorPower.map m n x = TensorPower.map g' h' w' ≫
      TensorPower.map m' n' x' :=
  Arrow.hom_ext _ _ (Quiver.Hom.unop_inj (funext fun _ => e))
    (Quiver.Hom.unop_inj (funext fun _ => e'))

/-- A family of tensor powers is rigid if its maps along all morphisms that fix the groups are
equivalences. -/
theorem isRigidFamily_of_isEquivalence {X : SSet.{u}} {π : X ⟶ nerve (Arrow (DeltaN.{u} 1)ᵒᵖ)}
    [InnerFibration π] (hπ : IsCoCartesianFibration π)
    (h : ∀ {f g : Arrow (DeltaN.{u} 1)ᵒᵖ} (e : f ⟶ g), IsIso e.right → ∀ t : Transport π e,
      IsEquivalence t.functor.hom) : IsRigidFamily.{w} π := by
  have h' : ∀ {a a' b : SimplexCategory} {f : b ⟶ a} {f' : b ⟶ a'} (g : a' ⟶ a)
      (x : 𝟙 _ ≫ f = f' ≫ g), ∃ t : Transport π (TensorPower.map.{u} g (𝟙 b) x),
        IsEquivalence t.functor.hom := fun g x => by
    obtain ⟨t⟩ := Transport.exists_transport hπ (TensorPower.map.{u} g (𝟙 _) x)
    exact ⟨t, h _ (inferInstanceAs (IsIso (𝟙 _))) t⟩
  have sq : ∀ {i j k l : Arrow (DeltaN.{u} 1)ᵒᵖ} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l}
      {bottom : k ⟶ l}, (∃ t : Transport π top, IsEquivalence t.functor.hom) →
        (∃ t : Transport π bottom, IsEquivalence t.functor.hom) →
          top ≫ right = left ≫ bottom → IsRightAdjointableAlong π top left right bottom :=
    fun ⟨t, ht⟩ ⟨s, hs⟩ w => isRightAdjointableAlong_of_isEquivalence hπ w t ht s hs
  obtain ⟨t, ht⟩ := h' (f := σ 0) (f' := 𝟙 ⦋1⦌) (σ 0) (by simp)
  obtain ⟨s, hs⟩ := h' (f := δ 1) (f' := 𝟙 ⦋1⦌) (δ 1) (by simp)
  exact
    { unit_continuous := ⟨t, hasContinuousRightAdjoint_of_isEquivalence ht⟩
      mul_continuous := ⟨s, hasContinuousRightAdjoint_of_isEquivalence hs⟩
      unit_linear := sq (h' _ _) ⟨t, ht⟩ (tensorPower_map_comp (by simp) (by simp))
      mul_left := sq (h' _ _) ⟨s, hs⟩ (tensorPower_map_comp (by decide) (by simp))
      mul_right := sq (h' _ _) ⟨s, hs⟩ (tensorPower_map_comp (by decide) (by simp)) }

/-- The tensor products of a section with coCartesian edges are its values. -/
theorem isPushforwardFamily_of_isCoCartesian {P : Type u} [Category.{0} P] {X : SSet.{u}}
    {p : X ⟶ nerve P} {s : nerve P ⟶ X} (hs : s ≫ p = 𝟙 (nerve P))
    (hc : ∀ f, IsCoCartesianEdge p (s.app _ f)) :
    IsPushforwardFamily p s (nerveMap Arrow.rightFunc ≫ s) where
  comp_proj := by rw [Category.assoc, hs, Category.comp_id]
  onIdentities := rfl
  isCoCartesianEdge _ _ := hc _

/-- **The trivial algebra is rigid**: an algebra whose edges are all coCartesian, so that its unit
and its multiplication are equivalences. -/
theorem isRigidAlgebra_of_isCoCartesian {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    (U : V ⟶ PrLTensor.{w, u}) {A : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal q}
    (hA : A ≫ associativeMonoidal q = 𝟙 _)
    (hc : ∀ f, IsCoCartesianEdge (associativeMonoidal q) (A.app _ f)) :
    IsRigidAlgebra q U A := by
  refine ⟨_, isPushforwardFamily_of_isCoCartesian hA hc, ?_⟩
  let D := familyDiagram q U (nerveMap Arrow.rightFunc ≫ A)
  have := innerFibration_catElementsProj D
  refine isRigidFamily_of_isEquivalence (isCoCartesianFibration_catElementsProj D) ?_
  intro f g e he t
  obtain ⟨β, hβ, hβt⟩ := exists_fibre_equivalence D
  have ht := hβt (nerve.edgeMk e) t.functor.hom
    ⟨t.homotopy, t.isCoCartesian, t.ι₀_homotopy, t.ι₁_homotopy⟩
  have hi : IsInvertibleEdge ((Ulift.edgeUp (nerve.edgeMk e)).map D) := by
    let F := liftedNerveMap (DeltaN.changeUniverse.{u + 1, u} 1).mapArrow ≫ nerveMap Arrow.rightFunc
    have h : IsInvertibleEdge ((Ulift.edgeUp (nerve.edgeMk e)).map F) :=
      isInvertibleEdge_of_edge_eq
        (f := nerve.edgeMk ((DeltaN.changeUniverse.{u + 1, u} 1).map e.right))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
        (isInvertibleEdge_edgeMk_of_isIso _)
    exact h.map (A ≫ pullback.fst q _ ≫ U ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)
  have : Quasicategory (fibre (catElements.proj D) (nerveEquiv.symm g) : SSet.{u}) := (hβ _).2.1
  refine (hβ _).of_comp_left ?_
  exact ((CatTransfer.isEquivalence_functor hi).comp (hβ _)).of_areNaturallyEquivalent ht.symm

/-- Every symmetric monoidal infinity-category has a trivial algebra, and it is rigid. -/
theorem exists_trivial_isRigidAlgebra {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    [IsSymmetricMonoidal q] (U : V ⟶ PrLTensor.{w, u}) :
    ∃ A : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal q,
      IsDeltaAlg (𝟙 _) (associativeMonoidal q) A ∧
        (∀ f, IsCoCartesianEdge (associativeMonoidal q) (A.app _ f)) ∧ IsRigidAlgebra q U A := by
  obtain ⟨O, hO, hOc⟩ := exists_isTrivial q
  let A : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal q :=
    pullback.lift (NDelta.cut 1 ≫ O) (𝟙 _) (by rw [Category.assoc, hO, Category.comp_id,
      Category.id_comp])
  have hA : A ≫ associativeMonoidal q = 𝟙 _ := pullback.lift_snd _ _ _
  have hc : ∀ f, IsCoCartesianEdge (associativeMonoidal q) (A.app _ f) := fun f =>
    IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q (NDelta.cut 1)) (by
      rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      exact hOc _)
  exact ⟨A, ⟨hA, fun f _ _ => hc f⟩, hc, isRigidAlgebra_of_isCoCartesian q U hA hc⟩

/-- **The base is rigid**: if the infinity-categories that are linear over `R` form a symmetric
monoidal infinity-category, its unit is a rigid monoidal infinity-category over `R`. -/
theorem exists_isRigid (R : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌)
    [IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj.{w, u} R)] :
    ∃ C : MonoidalDGCatCont R, (∀ f, IsCoCartesianEdge (linearCategories.{w} R) (C.1.app _ f)) ∧
      C.IsRigid := by
  obtain ⟨A, hA, hc, h⟩ := exists_trivial_isRigidAlgebra
    (commutativeModulesOver.proj PrLTensor.proj R) (FurtherTheory.forgetLinear R)
  exact ⟨⟨A, hA⟩, hc, h⟩

end ComplementaryLemmas
