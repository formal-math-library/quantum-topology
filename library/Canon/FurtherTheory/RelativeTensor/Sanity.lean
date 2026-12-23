/-
Tests of relative tensor products of infinity-categories with small colimits.
-/
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.FurtherTheory.RelativeTensor
import Canon.InfinityFoundations.SmallColimits.Sanity
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheory.RelativeTensor.Cardinals
import Canon.Lemmas.FurtherTheory.RelativeTensor.Exchange
import Canon.Lemmas.FurtherTheory.RelativeTensor.StableTargets
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroFactor
import Canon.Lemmas.FoundationalLemmas.PrL.Automorphisms
import Canon.Models.FoundationalLemmas.GoodTypes.TypesGood
import Canon.Models.FoundationalLemmas.LeftModule.MonoidFamilies
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Tests of relative tensor products of infinity-categories with small colimits

In general: a tensor product is unique, it is universal for the functors that the source describes
by conditions over every `[n]`, `M ⊗_A A = M`, `A ⊗_A N = N`, `M ⊗_A 0 = 0`, and `M ⊗_A N` is the
tensor product of `N` and `M` over the reverse of `A`.  A tensor product that is presentable and
stable is the one among presentable stable infinity-categories.

An ordered monoid acts cocontinuously on a partial order exactly when both have least upper bounds
of small sets and the products preserve them in each variable.  The cardinals so act on themselves,
and are the tensor product of themselves with themselves; the ordinals do not, nor the cardinals in
the reverse order.  Among stable infinity-categories the point takes the place of the cardinals.

The category of sets with the cartesian product acts cocontinuously on itself, and is the tensor
product of itself with itself.
-/

namespace FurtherTheory.RelativeTensorSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.MonoidBar FurtherTheory.StableRelativeTensor.OrderedBar
  FurtherTheory.OrderedTwoSided FoundationalLemmas.GoodDelta
open InfinityCat.OrderedAction (proj isActionFunctor_iff scalarIso elementIso elementPt scalar
  exists_scalar exists_elementPt smulMap lift_const_elementPt_smulMap lift_const_scalar_smulMap
  preservesSmallColimits_conj_iff monotone_smul_left monotone_smul_right)

/-! ### General properties -/

section General

variable {A M N T : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **The conditions on products have content**: a tensor product and an action exist, and both
preserve small colimits in each variable. -/
theorem exists_product_action (h : IsCocontinuouslyTensored.{w} p l) :
    ∃ T S, IsMonoidalProduct p T ∧ PreservesColimitsInEachVariable.{w} T ∧
      IsActionFunctor p l S ∧ PreservesColimitsInEachVariable.{w} S := by
  obtain ⟨T, hT⟩ := h.tensored.isDeltaMonoidal.exists_isMonoidalProduct
  obtain ⟨S, hS⟩ := exists_isActionFunctor_of_isLeftTensored h.tensored
  exact ⟨T, S, hT, h.product T hT, hS, h.action S hS⟩

/-- **The source's clauses.**  For cocontinuously tensored infinity-categories a functor is balanced
exactly when it inverts the coCartesian edges and preserves colimits separately in each variable
over every `[n]`. -/
theorem isBalancedCocontinuous_iff_source (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : IsCocontinuouslyTensored.{w} p l) {E : SSet.{w + 1}} [Quasicategory E]
    (G : pullback r l ⟶ E) : IsBalancedCocontinuous.{w} p r l G ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e →
          InfinityCat.IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
        ∀ n, StableRelativeTensor.PreservesColimitsAtLevel.{w} p r l n G := by
  obtain ⟨S, hS⟩ := exists_isActionFunctor_of_isLeftTensored hl.tensored
  exact StableRelativeTensor.isBalancedCocontinuous_iff_forall_level
    hl.tensored.isDeltaMonoidal.isCoCartesianFibration
    (RightTensored.isCoCartesianFibration hr.tensored) hl.tensored.isCoCartesianFibration
    (RightTensored.isCoCartesianEdge_map hr.tensored) hl.tensored.isCoCartesianEdge_map
    hl.tensored.isIsofibration (isEquivalence_barEnds_of_isLeftTensored
      (RightTensored.isCoCartesianFibration hr.tensored) hl.tensored) hS (hl.action S hS) G

/-- **The universal property in the source's clauses.**  A functor that inverts the coCartesian
edges and preserves colimits in each variable over every `[n]` factors through the tensor product
by a functor that preserves small colimits, unique up to natural equivalence. -/
theorem exists_unique_factor_source {P : pullback r l ⟶ T} (h : IsRelativeTensor.{w} p r l P)
    {E : SSet.{w + 1}} [Quasicategory E] (hE : HasSmallColimits.{w} E) (G : pullback r l ⟶ E)
    (h₁ : ∀ e, IsCoCartesianEdge (barToBase p r l) e →
      InfinityCat.IsInvertibleEdge (Edge.mk' (G.app _ e)))
    (h₂ : ∀ n, StableRelativeTensor.PreservesColimitsAtLevel.{w} p r l n G) :
    ∃ φ : T ⟶ E, SSet.PreservesSmallColimits.{w} φ ∧ AreNaturallyEquivalent (P ≫ φ) G ∧
      ∀ ψ : T ⟶ E, SSet.PreservesSmallColimits.{w} ψ → AreNaturallyEquivalent (P ≫ ψ) G →
        AreNaturallyEquivalent φ ψ := by
  obtain ⟨φ, hφ, e⟩ := h.exists_factor hE
    ((isBalancedCocontinuous_iff_source h.right h.left G).2 ⟨h₁, h₂⟩)
  exact ⟨φ, hφ, e, fun ψ hψ e' => h.areNaturallyEquivalent hE hφ hψ (e.trans e'.symm)⟩

/-- **Uniqueness.**  Two tensor products are equivalent by a functor that preserves small colimits
and carries one universal functor to the other. -/
theorem unique {T' : SSet.{w + 1}} {P : pullback r l ⟶ T} {Q : pullback r l ⟶ T'}
    (hP : IsRelativeTensor.{w} p r l P) (hQ : IsRelativeTensor.{w} p r l Q) :
    ∃ φ : T ⟶ T', SSet.PreservesSmallColimits.{w} φ ∧ InfinityCat.IsEquivalence φ ∧
      AreNaturallyEquivalent (P ≫ φ) Q :=
  hP.exists_isEquivalence hQ

/-- **The unit law.**  What `A` acts on from the right is the tensor product of itself with `A`. -/
theorem exists_unit (h : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r) :
    ∃ P, IsRelativeTensor.{w} p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))
      (T := tensoredUnderlying p r) P := by
  obtain ⟨P, -, hP, -⟩ := exists_isRelativeTensor_unit h
  exact ⟨P, hP⟩

/-- **The unit law on the left.**  What `A` acts on from the left is the tensor product of `A` with
itself. -/
theorem exists_unit_left (h : IsCocontinuouslyTensored.{w} p l) :
    ∃ P, IsRelativeTensor.{w} p (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) l
      (T := tensoredUnderlying p l) P :=
  exists_isRelativeTensor_unit_left h

/-- **Exchanging the factors** over the reverse of `A`. -/
theorem isRelativeTensor_exchange {P : pullback l r ⟶ T}
    (h : IsRelativeTensor.{w} (reversedMonoidal p) l r P) :
    IsRelativeTensor.{w} p r l ((pullbackSymmetry r l).hom ≫ P) :=
  h.exchange

/-- **The tensor product with zero is zero.** -/
theorem isRelativeTensor_zero (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : IsCocontinuouslyTensored.{w} p l)
    (hN : ∀ z, IsHomInitial (tensoredUnderlying p l : SSet.{w + 1}) z)
    (P : pullback r l ⟶ nerve PUnit.{w + 2}) : IsRelativeTensor.{w} p r l P :=
  ⟨hr, hl, inferInstance, ZeroCategory.isPresentable.1, isBalancedCocontinuous_toPoint P,
    fun E _ hE => ⟨_, balancedRestriction_ι _ E,
      isEquivalence_balancedRestriction_of_zero_right hr.tensored hl.tensored hN hE P⟩⟩

/-- **Presentable stable infinity-categories.**  A tensor product that is presentable and stable is
the one among presentable stable infinity-categories. -/
theorem isStableRelativeTensor {P : pullback r l ⟶ T} (h : IsRelativeTensor.{w} p r l P)
    (hT : ∃ _ : T.Quasicategory, InfinityCat.IsPresentable.{w} T) (hs : SSet.IsStableCategory T) :
    IsStableRelativeTensor.{w} p r l P :=
  (isStableRelativeTensor_iff h.isBalancedCocontinuous).2 ⟨hT, hs, fun _ _ hE _ =>
    h.isEquivalence_balancedRestriction hE.1⟩

/-- **Presentable infinity-categories.**  A monoidal infinity-category whose product preserves small
colimits in each variable acts cocontinuously on a presentable infinity-category exactly when the
latter is presentably left tensored. -/
theorem isCocontinuouslyTensored_iff_isPresentablyLeftTensored
    (hp : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (ht : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T)
    (hN : ∃ _ : Quasicategory (tensoredUnderlying p l : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (tensoredUnderlying p l : SSet.{w + 1})) :
    IsCocontinuouslyTensored.{w} p l ↔ IsPresentablyLeftTensored.{w} p l :=
  ⟨fun h => ⟨h.tensored, hN, h.action⟩, fun h => ⟨h.1, hp, h.2.1.2.1, ht, h.2.2⟩⟩

end General

/-! ### Ordered monoids acting on partial orders -/

/-- A monotone map of preorders preserves small colimits exactly when it preserves the least upper
bounds of small sets. -/
theorem preservesSmallColimits_nerveMap_iff {P Q : Type u} [Preorder P] [Preorder Q] {f : P → Q}
    (hf : Monotone f) : SSet.PreservesSmallColimits.{w} (nerveMap hf.functor) ↔
      ∀ (S : Set P) (b : P), Small.{w} S → IsLUB S b → IsLUB (f '' S) (f b) := by
  rw [SSet.FoundationsSanity.preservesSmallColimits_nerve_iff]
  exact Iff.rfl

/-- An infinity-category isomorphic to the nerve of a partial order has small colimits exactly when
small sets have least upper bounds. -/
theorem hasSmallColimits_iff {P : Type u} [PartialOrder P] {C : SSet.{u}} (e : nerve P ≅ C) :
    HasSmallColimits.{w} C ↔ ∀ S : Set P, Small.{w} S → ∃ b, IsLUB S b :=
  ⟨fun h => (SmallColimitsSanity.hasSmallColimits_nerve_iff P).1
    (exists_isColimitCocone_of_iso e.symm h), fun h => exists_isColimitCocone_of_iso e
      ((SmallColimitsSanity.hasSmallColimits_nerve_iff P).2 h)⟩

section

variable (G X : Type u) [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

variable {G} in
/-- The tensor products of an ordered monoid preserve small colimits in each variable exactly when
its product preserves the least upper bounds of small sets in each. -/
theorem preservesColimits_product_iff
    {T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⟶ deltaUnderlying 1 (orderedBarProj G)}
    (hT : IsMonoidalProduct (orderedBarProj G) T) : PreservesColimitsInEachVariable.{w} T ↔
      (∀ (y : G) (S : Set G) (b : G), Small.{w} S → IsLUB S b → IsLUB ((· * y) '' S) (b * y)) ∧
      ∀ (x : G) (S : Set G) (b : G), Small.{w} S → IsLUB S b → IsLUB ((x * ·) '' S) (x * b) := by
  have hl (y) : SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const y) ≫ T) ↔
      ∀ (S : Set G) (b : G), Small.{w} S → IsLUB S b →
        IsLUB ((· * elementVal y) '' S) (b * elementVal y) := by
    have hm : Monotone (· * elementVal y) := fun _ _ h => mul_le_mul_left h _
    rw [eq_of_elementVal_app hm (F := lift (𝟙 _) (SSet.const y) ≫ T) fun v =>
      (elementVal_tensor_app hT _).trans
        (congrArg (elementVal v * elementVal ·) (SSet.const_app_vertex y v))]
    exact (preservesSmallColimits_conj_iff (underlyingIso G).symm (underlyingIso G).symm _).trans
      (preservesSmallColimits_nerveMap_iff hm)
  have hr (x) : SSet.PreservesSmallColimits.{w} (lift (SSet.const x) (𝟙 _) ≫ T) ↔
      ∀ (S : Set G) (b : G), Small.{w} S → IsLUB S b →
        IsLUB ((elementVal x * ·) '' S) (elementVal x * b) := by
    have hm : Monotone (elementVal x * ·) := fun _ _ h => mul_le_mul_right h _
    rw [eq_of_elementVal_app hm (F := lift (SSet.const x) (𝟙 _) ≫ T) fun v =>
      (elementVal_tensor_app hT _).trans
        (congrArg (elementVal · * elementVal v) (SSet.const_app_vertex x v))]
    exact (preservesSmallColimits_conj_iff (underlyingIso G).symm (underlyingIso G).symm _).trans
      (preservesSmallColimits_nerveMap_iff hm)
  have hv (z : G) : elementVal ((underlyingIso G).inv.app _ (nerveEquiv.symm z)) = z :=
    congrArg nerveEquiv ((underlyingIso G).inv_hom_id_app_apply (op ⦋0⦌) (nerveEquiv.symm z))
  refine ⟨fun h => ⟨fun y => ?_, fun x => ?_⟩, fun h =>
    ⟨fun y => (hl y).2 (h.1 _), fun x => (hr x).2 (h.2 _)⟩⟩
  · have := (hl _).1 (h.1 ((underlyingIso G).inv.app _ (nerveEquiv.symm y)))
    rwa [hv] at this
  · have := (hr _).1 (h.2 ((underlyingIso G).inv.app _ (nerveEquiv.symm x)))
    rwa [hv] at this

variable {G X} in
/-- The action functors of an ordered monoid on a partial order preserve small colimits in each
variable exactly when the action preserves the least upper bounds of small sets in each. -/
theorem preservesColimits_action_iff
    {T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) ⟶
        tensoredUnderlying (orderedBarProj G) (proj G X)}
    (hT : IsActionFunctor (orderedBarProj G) (proj G X) T) :
    PreservesColimitsInEachVariable.{w} T ↔
      (∀ (x : X) (S : Set G) (b : G), Small.{w} S → IsLUB S b → IsLUB ((· • x) '' S) (b • x)) ∧
      ∀ (g : G) (S : Set X) (b : X), Small.{w} S → IsLUB S b → IsLUB ((g • ·) '' S) (g • b) := by
  have hl (x) : SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const (elementPt G X x)) ≫ T) ↔
      ∀ (S : Set G) (b : G), Small.{w} S → IsLUB S b → IsLUB ((· • x) '' S) (b • x) := by
    rw [(isActionFunctor_iff G X T).1 hT, lift_const_elementPt_smulMap]
    exact (preservesSmallColimits_conj_iff (scalarIso G) (elementIso G X) _).trans
      (preservesSmallColimits_nerveMap_iff _)
  have hr (g) : SSet.PreservesSmallColimits.{w} (lift (SSet.const (scalar G g)) (𝟙 _) ≫ T) ↔
      ∀ (S : Set X) (b : X), Small.{w} S → IsLUB S b → IsLUB ((g • ·) '' S) (g • b) := by
    rw [(isActionFunctor_iff G X T).1 hT, lift_const_scalar_smulMap]
    exact (preservesSmallColimits_conj_iff (elementIso G X) (elementIso G X) _).trans
      (preservesSmallColimits_nerveMap_iff _)
  refine ⟨fun h => ⟨fun x => (hl x).1 (h.1 _), fun g => (hr g).1 (h.2 _)⟩, fun h =>
    ⟨fun v => ?_, fun v => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := exists_elementPt G X v
    exact (hl x).2 (h.1 x)
  · obtain ⟨g, rfl⟩ := exists_scalar G v
    exact (hr g).2 (h.2 g)

end

/-- **Cocontinuously tensored partial orders.**  An ordered monoid `G` acts cocontinuously on a
partial order `X` exactly when small sets have least upper bounds in both, and the products `x * y`
and `g • x` preserve them in each variable. -/
theorem isCocontinuouslyTensored_iff (G X : Type (w + 1)) [Monoid G] [PartialOrder G]
    [MulLeftMono G] [MulRightMono G] [PartialOrder X] [MulAction G X] [IsOrderedSMul G X] :
    IsCocontinuouslyTensored.{w} (orderedBarProj G) (proj G X) ↔
      ((∀ S : Set G, Small.{w} S → ∃ b, IsLUB S b) ∧
        (∀ (y : G) (S : Set G) (b : G), Small.{w} S → IsLUB S b → IsLUB ((· * y) '' S) (b * y)) ∧
        ∀ (x : G) (S : Set G) (b : G), Small.{w} S → IsLUB S b → IsLUB ((x * ·) '' S) (x * b)) ∧
      (∀ S : Set X, Small.{w} S → ∃ b, IsLUB S b) ∧
        (∀ (x : X) (S : Set G) (b : G), Small.{w} S → IsLUB S b → IsLUB ((· • x) '' S) (b • x)) ∧
        ∀ (g : G) (S : Set X) (b : X), Small.{w} S → IsLUB S b →
          IsLUB ((g • ·) '' S) (g • b) := by
  obtain ⟨T, hT⟩ := (isDeltaMonoidal_orderedBarProj G).exists_isMonoidalProduct
  constructor
  · rintro ⟨-, h₁, h₂, h₃, h₄⟩
    exact ⟨⟨(hasSmallColimits_iff (scalarIso G)).1 h₁,
      (preservesColimits_product_iff hT).1 (h₃ T hT)⟩, (hasSmallColimits_iff (elementIso G X)).1 h₂,
      (preservesColimits_action_iff (InfinityCat.OrderedAction.isActionFunctor_smulMap G X)).1
        (h₄ _ (InfinityCat.OrderedAction.isActionFunctor_smulMap G X))⟩
  · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩
    exact ⟨InfinityCat.OrderedAction.isLeftTensored G X, (hasSmallColimits_iff (scalarIso G)).2 h₁,
      (hasSmallColimits_iff (elementIso G X)).2 h₂,
      fun T hT => (preservesColimits_product_iff hT).2 h₃,
      fun T hT => (preservesColimits_action_iff hT).2 h₄⟩

attribute [local instance] isOrderedSMul_self CardinalMonoid.mulLeftMono_pUnit
  CardinalMonoid.mulRightMono_pUnit CardinalMonoid.isOrderedSMul_pUnit_left

/-- **Example.**  The cardinals with their product act cocontinuously on themselves. -/
theorem isCocontinuouslyTensored_cardinal :
    IsCocontinuouslyTensored.{w} (orderedBarProj Cardinal.{w}) (proj Cardinal.{w} Cardinal.{w}) :=
  (isCocontinuouslyTensored_iff _ _).2
    ⟨⟨CardinalMonoid.exists_isLUB, fun y S b _ => CardinalMonoid.isLUB_image_mul_right y S b,
      fun x S b _ => CardinalMonoid.isLUB_image_mul_left x S b⟩, CardinalMonoid.exists_isLUB,
      fun y S b _ => CardinalMonoid.isLUB_image_mul_right y S b,
      fun x S b _ => CardinalMonoid.isLUB_image_mul_left x S b⟩

/-- **Non-example: the product must preserve colimits in the first variable.**  The product of
ordinals does so in the second only: `ω` is the least upper bound of the finite ordinals `n`, and
not `ω * 2` but `ω` is that of the `n * 2`.  So the ordinals act cocontinuously on nothing. -/
theorem not_isCocontinuouslyTensored_ordinal {N : SSet.{w + 1}}
    (l : N ⟶ nerve (OrderedElements (orderedBarFunctor Ordinal.{w}))) :
    (∀ (x : Ordinal.{w}) (S : Set Ordinal.{w}) (b : Ordinal.{w}), Small.{w} S → IsLUB S b →
        IsLUB ((x * ·) '' S) (x * b)) ∧
      ¬ IsCocontinuouslyTensored.{w} (orderedBarProj Ordinal.{w}) l := by
  refine ⟨fun x S b _ hb => ?_, fun h => ?_⟩
  · obtain rfl | hS := S.eq_empty_or_nonempty
    · obtain rfl : b = 0 := hb.unique (isLUB_empty_iff.2 fun _ => zero_le)
      simp
    obtain rfl | hx := eq_zero_or_pos (a := x)
    · simp [hS]
    · exact (Ordinal.isNormal_mul_right hx).map_isLUB hb hS
  · obtain ⟨T, hT⟩ := (isDeltaMonoidal_orderedBarProj Ordinal.{w}).exists_isMonoidalProduct
    have h₂ := ((preservesColimits_product_iff hT).1 (h.product T hT)).1 2
      (Set.range ((↑) : ℕ → Ordinal.{w})) Ordinal.omega0 inferInstance
      ⟨by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le,
        fun b hb => Ordinal.omega0_le.2 fun n => hb ⟨n, rfl⟩⟩
    have h₃ : Ordinal.omega0.{w} * 2 ≤ Ordinal.omega0 := h₂.2 (by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (show (n : Ordinal.{w}) * 2 ≤ Ordinal.omega0 by
        exact_mod_cast (Ordinal.natCast_lt_omega0 (n * 2)).le))
    exact (lt_mul_of_one_lt_right Ordinal.omega0_pos one_lt_two).not_ge h₃

/-- **Non-example: what acts must have small colimits.**  In the reverse order the cardinals have no
least element, and so they act cocontinuously on nothing. -/
theorem not_isCocontinuouslyTensored_orderDual {N : SSet.{w + 1}}
    (l : N ⟶ nerve (OrderedElements (orderedBarFunctor Cardinal.{w}ᵒᵈ))) :
    ¬ IsCocontinuouslyTensored.{w} (orderedBarProj Cardinal.{w}ᵒᵈ) l := fun h => by
  obtain ⟨b, hb⟩ := (hasSmallColimits_iff (scalarIso Cardinal.{w}ᵒᵈ)).1
    h.hasSmallColimits_acting ∅ inferInstance
  exact (Cardinal.cantor (OrderDual.ofDual b)).not_ge
    (isLUB_empty_iff.1 hb (OrderDual.toDual (2 ^ OrderDual.ofDual b)))

/-- **Non-example: the side of the action matters.**  The cardinals act on themselves from the
right, and this is no action from the left. -/
theorem not_isCocontinuouslyTensored_rightProj :
    IsCocontinuouslyTensored.{w} (reversedMonoidal (orderedBarProj Cardinal.{w}))
        (rightProj Cardinal.{w}) ∧
      ¬ IsCocontinuouslyTensored.{w} (orderedBarProj Cardinal.{w}) (rightProj Cardinal.{w}) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := OrderedSetting.right_setting.{w} Cardinal.{w}
      CardinalMonoid.exists_isLUB CardinalMonoid.isLUB_image_mul_right
      CardinalMonoid.isLUB_image_mul_left
    exact ⟨r₁, r₂, r₃, r₄, r₅⟩
  · obtain ⟨T, hT⟩ := exists_isActionFunctor_of_isLeftTensored h.tensored
    exact OrderedRightAction.not_isActionFunctor_rightProj (a := (0 : Cardinal.{w}))
      zero_ne_one (by rw [mul_zero, mul_zero]) T hT

/-- **Non-example: the action must preserve colimits of scalars.**  The monoid with one element
acts on every partial order by the identity, and cocontinuously on a point only: its element is
the least one and acts by the identity. -/
theorem subsingleton_of_isCocontinuouslyTensored_pUnit {X : Type (w + 1)} [PartialOrder X]
    (h : IsCocontinuouslyTensored.{w} (orderedBarProj PUnit.{w + 2}) (proj PUnit.{w + 2} X)) :
    Subsingleton X := by
  have hx (x : X) : IsLUB ∅ x := by
    have := ((isCocontinuouslyTensored_iff _ _).1 h).2.2.1 x ∅ PUnit.unit inferInstance
      (isLUB_empty_iff.2 fun _ => le_rfl)
    rwa [Set.image_empty] at this
  exact ⟨fun x y => (hx x).unique (hx y)⟩

/-! ### Relative tensor products of ordered monoids -/

/-- **An ordered monoid is the tensor product of itself with itself**, by its product, when small
sets have least upper bounds and the product preserves least upper bounds in each variable. -/
theorem isRelativeTensor_orderedMonoid (G : Type (w + 1)) [Monoid G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] (hG : ∀ S : Set G, Small.{w} S → ∃ b, IsLUB S b)
    (h₁ : ∀ (y : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((· * y) '' S) (b * y))
    (h₂ : ∀ (x : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((x * ·) '' S) (x * b)) :
    IsRelativeTensor.{w} (orderedBarProj G) (rightProj G) (proj G G) (cutMap (mul_mono G)) := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := OrderedSetting.right_setting.{w} G hG h₁ h₂
  obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ := OrderedSetting.left_setting.{w} G G hG hG h₁ h₂ h₁ h₂
  have hP : IsBalancedCocontinuous.{w} (orderedBarProj G) (rightProj G) (proj G G)
      (cutMap (mul_mono G)) :=
    isBalancedCocontinuous_cutMap (mul_mono G) (fun x a y => mul_assoc x a y) h₁ h₂
  exact ⟨⟨r₁, r₂, r₃, r₄, r₅⟩, ⟨l₁, l₂, l₃, l₄, l₅⟩, inferInstance,
    OrderedSetting.hasSmallColimits_nerve hG, hP, fun E _ _ =>
      ⟨balancedRestriction hP E, balancedRestriction_ι hP E,
        isEquivalence_balancedRestriction_cutMap hP⟩⟩

/-- **Example.**  The cardinals are the tensor product of the cardinals with themselves.  The
universal functor sends a family `(x, a₁, …, aₙ, y)` to the product of its entries. -/
theorem isRelativeTensor_cardinal :
    IsRelativeTensor.{w} (orderedBarProj Cardinal.{w}) (rightProj Cardinal.{w})
        (proj Cardinal.{w} Cardinal.{w}) (cutMap (mul_mono Cardinal.{w})) ∧
      ∀ x : OrderedElements (twoSidedFunctor Cardinal.{w}),
        nerveEquiv ((cutMap (mul_mono Cardinal.{w})).app (op ⦋0⦌)
          ((barIso Cardinal.{w}).hom.app _ (nerveEquiv.symm x))) = total x.val :=
  ⟨isRelativeTensor_orderedMonoid _ CardinalMonoid.exists_isLUB CardinalMonoid.isLUB_image_mul_right
    CardinalMonoid.isLUB_image_mul_left, fun x => cutMap_barIso (nerveEquiv.symm x)⟩

/-- **Non-example: the functor must be universal for all infinity-categories with small colimits.**
The functor to the point is balanced and preserves colimits in each variable, but the point is not
the tensor product of the cardinals with themselves.  It is so among presentable stable
infinity-categories, which have no partial orders other than the point. -/
theorem not_isRelativeTensor_toPoint (P : regularBar Cardinal.{w} ⟶ nerve PUnit.{w + 2}) :
    IsStableRelativeTensor.{w} (orderedBarProj Cardinal.{w}) (rightProj Cardinal.{w})
        (proj Cardinal.{w} Cardinal.{w}) P ∧
      ¬ IsRelativeTensor.{w} (orderedBarProj Cardinal.{w}) (rightProj Cardinal.{w})
        (proj Cardinal.{w} Cardinal.{w}) P := by
  refine ⟨(isStableRelativeTensor_iff (isBalancedCocontinuous_toPoint P)).2
    ⟨⟨inferInstance, ZeroCategory.isPresentable⟩, ZeroCategory.isStableCategory, fun E _ hEp hEs =>
      isEquivalence_balancedRestriction_toPoint_of_isStableCategory P hEs hEp.1⟩, fun h => ?_⟩
  obtain ⟨φ, -, -, e⟩ := h.exists_isEquivalence isRelativeTensor_cardinal.1
  have e' := e.comp_left (unitMap Cardinal.{w})
  rw [unitMap_comp_cutMap] at e'
  have h' := eq_of_areNaturallyEquivalent_nerve
    (fun x y i => le_antisymm (leOfHom i.hom) (leOfHom i.inv)) e'
  have key (x y : Cardinal.{w}) : x = y := by
    have hx (x : Cardinal.{w}) : nerveEquiv ((P ≫ φ).app (op ⦋0⦌) ((unitMap Cardinal.{w}).app _
        (nerveEquiv.symm x))) = x :=
      (congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm x))) h').trans
        (Equiv.apply_symm_apply _ _)
    rw [← hx x, ← hx y]
    exact congrArg (fun z => nerveEquiv (φ.app (op ⦋0⦌) z)) (nerveEquiv.injective rfl)
  exact zero_ne_one (key 0 1)

/-- **The monoid must act from both sides.** -/
theorem not_isRelativeTensor_pUnit {X : Type (w + 1)} [PartialOrder X] [Nontrivial X]
    {T : SSet.{w + 1}} (P : pullback (proj PUnit.{w + 2} X) (rightProj PUnit.{w + 2}) ⟶ T) :
    ¬ IsRelativeTensor.{w} (reversedMonoidal (orderedBarProj PUnit.{w + 2}))
      (proj PUnit.{w + 2} X) (rightProj PUnit.{w + 2}) P := fun h => by
  have := h.right
  rw [RightTensored.reversedMonoidal_reversedMonoidal] at this
  exact not_subsingleton X (subsingleton_of_isCocontinuouslyTensored_pUnit this)

/-! ### Sets -/

section Sets

open FoundationalLemmas.GoodTypes FoundationalLemmas.PrL FoundationalLemmas.MonoidAction

/-- The product of sets preserves small colimits in each variable. -/
theorem preservesColimits_prodFunctor : PreservesColimitsInEachVariable.{0}
    ((nerveProdIso Type Type).inv ≫ nerveMap prodFunctor.{0}) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
    change SSet.PreservesSmallColimits.{0} (nerveMap (tensorRight Y))
    exact preservesSmallColimits_nerveMap_of_leftAdjoint
      ((ihom.adjunction Y).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight Y))
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    change SSet.PreservesSmallColimits.{0} (nerveMap (tensorLeft X))
    exact preservesSmallColimits_nerveMap_of_leftAdjoint (ihom.adjunction X)

/-- The category of sets has small colimits, and its tensor products, the cartesian products,
preserve them in each variable. -/
theorem hasSmallColimits_prodTypes :
    HasSmallColimits.{0} (deltaUnderlying 1 prodTypes : SSet.{1}) ∧
      ∀ T, IsMonoidalProduct prodTypes T → PreservesColimitsInEachVariable.{0} T := by
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback isPullback_prodTypes
    NDelta.cutsTwo_cut.{1}.app_corolla
  refine ⟨exists_isColimitCocone_of_iso (TypeProd.underlyingIso ≪≫ e.symm)
    SmallColimitsSanity.hasSmallColimits_nerve_type, fun T hT => ?_⟩
  obtain ⟨u, Φ, ⟨a⟩, h⟩ := exists_iso_of_isMonoidalProduct isPullback_prodTypes
    NDelta.cutsTwo_cut hT
  have := isDeltaMonoidal_prodTypes.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 prodTypes : SSet.{1}) := quasicategory_fibre _ _
  have ha : AreNaturallyEquivalent (nerveMap Φ) (nerveMap prodFunctor) :=
    ⟨nerveHomotopy a.hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
      (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance⟩
  have hu : SSet.PreservesSmallColimits.{0} u.hom := fun K _ p c hc =>
    mapsToColimit_of_isIso u.hom hc
  refine ModuleAlong.preservesColimitsInEachVariable_of_comp (isEquivalence_of_isIso u.hom)
    hu hu preservesColimits_prodFunctor ?_
  have h' := (h.comp_right u.hom).symm.trans (by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ha.comp_left _)
  simpa using h'

/-- **Example.**  The category of sets with the cartesian product acts cocontinuously on itself,
and it is the tensor product of itself with itself. -/
theorem isRelativeTensor_prodTypes :
    IsCocontinuouslyTensored.{0} prodTypes (leftModuleOfFunctor.toAlgebra prodTypes (𝟙 _)) ∧
      ∃ P, IsRelativeTensor.{0} prodTypes
        (leftModuleOfFunctor.toAlgebra (reversedMonoidal prodTypes) (𝟙 _))
        (leftModuleOfFunctor.toAlgebra prodTypes (𝟙 _)) (T := deltaUnderlying 1 prodTypes) P := by
  obtain ⟨h₁, h₂⟩ := hasSmallColimits_prodTypes
  refine ⟨isCocontinuouslyTensored_self isDeltaMonoidal_prodTypes h₁ h₂, ?_⟩
  obtain ⟨h₁', h₂'⟩ := RightTensored.hasSmallColimits_reversedMonoidal isDeltaMonoidal_prodTypes
    h₁ h₂
  obtain ⟨P, -, hP, -⟩ := exists_isRelativeTensor_unit (isCocontinuouslyTensored_self
    isDeltaMonoidal_prodTypes.reversedMonoidal h₁' h₂')
  obtain ⟨R, -, hR⟩ := UnitBar.exists_isEquivalence_rightSource isDeltaMonoidal_prodTypes
    isDeltaMonoidal_prodTypes (Category.id_comp _)
  exact ⟨P ≫ R, hP.comp_isEquivalence hR⟩

end Sets

end FurtherTheory.RelativeTensorSanity
