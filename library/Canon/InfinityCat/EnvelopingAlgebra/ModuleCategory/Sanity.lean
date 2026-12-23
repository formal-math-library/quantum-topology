import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.ModuleCategory.CentreExistence
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.ModuleCategory.Presentable
import Canon.Lemmas.FurtherNotions.AssociatedMap.Cylinder
import Canon.Models.FurtherNotions.EnvelopingAlgebra.OrderedEndofunctors
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.Module
import Canon.InfinityCat.ClassifyingFibration.Sanity
import Canon.Lemmas.InfinityCat.OrderedElementsInd
import Canon.Lemmas.Supplements.LeftActions.Values
import Mathlib.Data.Sigma.Order

/-!
# Tests for left modules among infinity-categories

Every left-tensored infinity-category is a left module among infinity-categories, and every left
module among presentable infinity-categories is a left-tensored infinity-category, unique up to
equivalence, with the action of the module.  The definition also applies to sets, which have their
subsets as presentable infinity-categories: a monoid `P` that acts on a set `X` gives the subsets of
`P`, acting on the subsets of `X`.  For the permutations of two points the trivial action on the
same subsets will not do.
-/

namespace InfinityCat.ModuleCategorySanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open MonoidBar FoundationalLemmas.MonoidAction
open scoped Pointwise

/-! ### Modules among infinity-categories -/

section Diagram

variable {χ χ' : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1 ⊗ Δ[1]) ⟶ CatInfty.{u}}
  {T M T' M' : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T} {p' : T' ⟶ NDelta.{u} 1} {r' : M' ⟶ T'}

/-- **Every left-tensored infinity-category is a left module** among infinity-categories. -/
theorem exists_isModuleCategory_of_isLeftTensored (h : IsLeftTensored p r) :
    ∃ χ, IsModuleCategory χ p r := by
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_cylinder (NDelta.{u} 1)
  have hp := h.isDeltaMonoidal.isCoCartesianFibration
  have hC := FurtherNotions.AssociatedMap.isCoCartesianFibration_mapCylinder hp h.isCoCartesianFibration
    h.isCoCartesianEdge_map
  obtain ⟨χ, f, -, hf, g, hg, h₁, h₂⟩ := exists_isClassifyingEquivalence hC
  have hχ := isCoCartesianFibration_catElementsProj χ
  exact ⟨χ, h, FurtherNotions.AssociatedMap.isAssociatedMap_of_isEquivalenceOver hp
    h.isCoCartesianFibration h.isCoCartesianEdge_map hχ
    ⟨hg, f, hf, CatTransfer.areNaturallyEquivalentOver_symm hC h₂,
      CatTransfer.areNaturallyEquivalentOver_symm hχ h₁⟩⟩

/-- **It is unique**: the others are the equivalent left-tensored infinity-categories. -/
theorem isModuleCategory_iff_exists_isEquivalenceOver (h : IsModuleCategory χ p r) :
    IsModuleCategory χ p' r' ↔ IsLeftTensored p' r' ∧
      ∃ (m : M ⟶ M') (t : T ⟶ T'), IsEquivalenceOver (r ≫ p) (r' ≫ p') m ∧
        IsEquivalenceOver p p' t ∧ AreNaturallyEquivalentOver p' (m ≫ r') (r ≫ t) :=
  have := quasicategory_nDelta_one.{u}
  and_congr_right fun _ =>
    h.2.iff_exists_isEquivalenceOver (isCoCartesianFibration_catElementsProj _)

open Supplements in
/-- **The diagrams that classify left-tensored infinity-categories are the left action objects.**  At
the end `1` the functors from the value at `[n]` to those at its `n` intervals are jointly an
equivalence, and so are the functors from the value at `([n], 0)` to that at `([n], 1)` and, along
the last vertex, to that at `([0], 0)`. -/
theorem exists_isModuleCategory_iff :
    (∃ (T M : SSet.{u}) (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T), IsModuleCategory χ p r) ↔
      (∀ n : ℕ, IsEquivalence (Pi.lift fun c : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ =>
        LeftActions.functorOf χ (LeftActions.cylinderEdge (NDelta.cellEdge _ c) (le_refl 1)))) ∧
      ∀ n : ℕ, IsEquivalence (lift
        (LeftActions.functorOf χ
          (LeftActions.cylinderEdge (Edge.id (NDelta.pt fun _ => ⦋n⦌)) zero_le_one))
        (LeftActions.functorOf χ
          (LeftActions.cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0)))) :=
  LeftActions.exists_isLeftTensored_iff χ

/-- Equivalent modules are the same left-tensored infinity-categories. -/
theorem isModuleCategory_of_areNaturallyEquivalent (h : IsModuleCategory χ p r)
    (hχ : AreNaturallyEquivalent χ χ') : IsModuleCategory χ' p r :=
  h.of_areNaturallyEquivalent hχ

end Diagram

/-! ### Modules among presentable infinity-categories -/

section General

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  {N : NDelta.{u + 1} 1 ⟶
    (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})}
  {T M : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T}

/-- **Every left module is a left-tensored infinity-category**, and it is presentable, with an
action that preserves colimits in each variable. -/
theorem exists_isPresentablyLeftTensored [hq : IsSymmetricMonoidal q]
    (hU : IsOperadMap q PrLTensor.proj.{w, u} U)
    (N : {N : NDelta.{u + 1} 1 ⟶
        (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1}) //
      haveI := isDeltaMonoidal_of_isPullback_cut
        (IsPullback.of_hasPullback q (NDelta.cut.{u + 1} 1)) ‹_›
      IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) (N ≫ selfTensored.toOperad _) N}) :
    ∃ (T M : SSet.{u}) (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T),
      IsModuleCategory (moduleDiagram q U N.1) p r ∧ IsPresentablyLeftTensored.{w} p r := by
  obtain ⟨T, M, p, r, h⟩ := exists_isModuleCategory hU N
  have := isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback q (NDelta.cut.{u + 1} 1)) hq
  exact ⟨T, M, p, r, h, h.isPresentablyLeftTensored hq.isCoCartesianFibration hU N.2⟩

/-! The action `A ⊗ N ⟶ N` of the module `N` over its algebra `A`, as a functor out of the
infinity-category of the family `(A, N)`, and the functors from this to those of `A` and of `N`. -/

variable (q U N)

/-- The infinity-category of the algebra. -/
noncomputable abbrev algebraCategory : SSet.{u} :=
  categoryUnder q U ((N ≫ selfTensored.toOperad _).app _ (NDelta.corolla 1))

/-- The infinity-category of the module. -/
noncomputable abbrev moduleCategory : SSet.{u} :=
  categoryUnder q U (leftModuleUnderlying _ N)

/-- The infinity-category of the family of the algebra and the module. -/
noncomputable abbrev familyCategory : SSet.{u} :=
  categoryUnder q U ((N ≫ selfTensored.source _).app _ (NDelta.corolla 1))

/-- From the family to the algebra. -/
noncomputable abbrev familyToAlgebra : familyCategory q U N ⟶ algebraCategory q U N :=
  functorUnder q U (coCartesianArrowsOver.edgeAt (N ≫ Subcomplex.ι _) (NDelta.corolla 1))

/-- From the family to the module. -/
noncomputable abbrev familyToModule : familyCategory q U N ⟶ moduleCategory q U N :=
  functorUnder q U ((NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).map (N ≫ selfTensored.source _))

/-- The action of the algebra on the module. -/
noncomputable abbrev moduleAction : familyCategory q U N ⟶ moduleCategory q U N :=
  functorUnder q U ((NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).map (N ≫ selfTensored.source _))

variable {q U N}

/-- **The action is that of the module**: `M` and `T` have the infinity-categories of the module and
of its algebra under them, and the action functors are the action of the module. -/
theorem exists_action (h : IsModuleCategory (moduleDiagram q U N) p r) :
    ∃ (α : algebraCategory q U N ⟶ deltaUnderlying 1 p)
      (μ : moduleCategory q U N ⟶ tensoredUnderlying p r),
      IsEquivalence α ∧ IsEquivalence μ ∧ ∀ F, IsActionFunctor p r F ↔
        AreNaturallyEquivalent (moduleAction q U N ≫ μ)
          (lift (familyToAlgebra q U N) (familyToModule q U N) ≫ (α ⊗ₘ μ) ≫ F) :=
  h.exists_action

end General

/-! ### The subsets of a monoid that acts on a set -/

section Subsets

/-- A monoid that acts on a set, as a left module among infinity-categories. -/
noncomputable abbrev subsets (P X : Type) [Monoid P] [MulAction P X] :
    SSet.uliftFunctor.{1, 0}.obj (NDelta.{0} 1 ⊗ Δ[1]) ⟶ CatInfty.{0} :=
  moduleDiagram TypeProd.proj PowerSets.map (actionModule P X)

/-- **The subsets of a monoid act on the subsets of a set** on which it acts. -/
theorem isModuleCategory_subsets (P X : Type) [Monoid P] [MulAction P X] :
    IsModuleCategory (subsets P X) (orderedBarProj (Set P)) (OrderedAction.proj (Set P) (Set X)) :=
  PowerSets.isModuleCategory P X

/-- Another action of this kind is isomorphic to it. -/
theorem exists_equiv {P X P' X' : Type} [Monoid P] {_ : MulAction P X} [Monoid P']
    {_ : MulAction P' X'} (h : IsModuleCategory (subsets P X) (orderedBarProj (Set P'))
      (OrderedAction.proj (Set P') (Set X'))) :
    ∃ (τ : Set P ≃ Set P') (μ : Set X ≃ Set X'), ∀ S Y, μ (S • Y) = τ S • μ Y := by
  obtain ⟨m, t, hm, ht, hmt⟩ := (PowerSets.isModuleCategory P X).exists_isEquivalenceOver h
  exact FurtherNotions.OrderedEndofunctors.exists_equiv hm ht hmt

/-- The trivial action on the subsets of the two points is not the module of their permutations. -/
theorem not_isModuleCategory_trivial :
    letI := MulAction.compHom Bool (1 : Equiv.Perm Bool →* Equiv.Perm Bool)
    ¬ IsModuleCategory (@subsets (Equiv.Perm Bool) Bool _ (Equiv.Perm.applyMulAction Bool))
      (orderedBarProj (Set (Equiv.Perm Bool)))
      (OrderedAction.proj (Set (Equiv.Perm Bool)) (Set Bool)) := by
  have hσ (a : Bool) : ({Equiv.swap true false} : Set (Equiv.Perm Bool)) • ({a} : Set Bool) =
      {!a} := by
    rw [Set.smul_singleton, Set.image_singleton]
    cases a <;> rfl
  let := MulAction.compHom Bool (1 : Equiv.Perm Bool →* Equiv.Perm Bool)
  intro h
  obtain ⟨τ, μ, hμ⟩ := exists_equiv h
  have hs (a : Bool) : μ {!a} ⊆ μ {a} := by
    rw [← hσ a, hμ]
    exact Set.smul_subset_iff.2 fun _ _ _ hy => hy
  exact absurd (Set.singleton_injective (μ.injective ((hs true).antisymm (hs false)))) (by decide)

/-- **The action matters.**  Besides the module, other actions of its algebra have the same
underlying infinity-category. -/
theorem exists_other_action :
    ∃ (χ : SSet.uliftFunctor.{1, 0}.obj (NDelta.{0} 1 ⊗ Δ[1]) ⟶ CatInfty.{0}) (T M M' : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (r' : M' ⟶ T)
      (f : (tensoredUnderlying p r : SSet.{0}) ⟶ tensoredUnderlying p r'),
      IsModuleCategory χ p r ∧ IsLeftTensored p r' ∧ IsEquivalence f ∧
        ¬ IsModuleCategory χ p r' := by
  have h := isModuleCategory_subsets (Equiv.Perm Bool) Bool
  let e := OrderedAction.elementIso (Set (Equiv.Perm Bool)) (Set Bool)
  let := MulAction.compHom Bool (1 : Equiv.Perm Bool →* Equiv.Perm Bool)
  let e' := e.symm ≪≫ OrderedAction.elementIso (Set (Equiv.Perm Bool)) (Set Bool)
  have := h.1.isCoCartesianFibration.1
  exact ⟨_, _, _, _, _, _, _, e'.hom, h, OrderedAction.isLeftTensored _ _,
    isEquivalence_of_isIso e'.hom, not_isModuleCategory_trivial⟩

/-- **A linear functor from the module does not do**, as the empty subset gives one into every other
action on subsets. -/
theorem exists_linear_functor :
    ∃ (χ : SSet.uliftFunctor.{1, 0}.obj (NDelta.{0} 1 ⊗ Δ[1]) ⟶ CatInfty.{0}) (T M M' : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (r' : M' ⟶ T) (g : M ⟶ M'),
      IsModuleCategory χ p r ∧ IsLeftTensored p r' ∧ IsLinearFunctor p r r' g ∧
        ¬ IsModuleCategory χ p r' := by
  have h := isModuleCategory_subsets (Equiv.Perm Bool) Bool
  let F := OrderedAction.actFunctor (Set (Equiv.Perm Bool)) (Set Bool)
  let := MulAction.compHom Bool (1 : Equiv.Perm Bool →* Equiv.Perm Bool)
  let F' := OrderedAction.actFunctor (Set (Equiv.Perm Bool)) (Set Bool)
  let g : OrderedElements F ⥤ OrderedElements F' := OrderedElements.lift F' (OrderedElements.π F)
    (fun x => (x.val.1, ∅)) fun f => ⟨f.2.1, Set.smul_empty.le⟩
  refine ⟨_, _, _, _, _, _, _, nerveMap g, h, OrderedAction.isLeftTensored _ _,
    ⟨rfl, fun e he => ?_⟩, not_isModuleCategory_trivial⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf := congrArg Prod.fst ((OrderedElements.isCoCartesianEdge_iff F f).1 he)
  rw [InfinityCat.nerveMap_app_mk₁]
  exact (OrderedElements.isCoCartesianEdge_iff F' _).2 (Prod.ext hf Set.smul_empty)

end Subsets

end InfinityCat.ModuleCategorySanity

/-! ### Modules that differ by their algebra alone -/

namespace Supplements.ModuleCategory

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.ModuleCategorySanity MonoidBar OrderedAction

section Copies

variable {I J : Type}

/-- Copies of the natural numbers, one for each `i`.  A family `g` of numbers acts on the copy `i`
by adding the number `g (c i)`. -/
def Copies (_ : I → J) : Type := Σ _ : I, ℕ

instance (c : I → J) : PartialOrder (Copies c) := inferInstanceAs (PartialOrder (Σ _ : I, ℕ))

instance (c : I → J) : MulAction (J → Multiplicative ℕ) (Copies c) where
  smul g x := ⟨x.1, (g (c x.1)).toAdd + x.2⟩
  one_smul x := Sigma.ext rfl (heq_of_eq (zero_add x.2))
  mul_smul _ _ x := Sigma.ext rfl (heq_of_eq (add_assoc _ _ x.2))

instance (c : I → J) : IsOrderedSMul (J → Multiplicative ℕ) (Copies c) where
  smul_le_smul_left := by
    rintro _ _ ⟨i, a, b, h⟩ g
    exact Sigma.LE.fiber _ _ _ (Nat.add_le_add_left h _)
  smul_le_smul_right := by
    rintro g h hgh ⟨i, a⟩
    exact Sigma.LE.fiber _ _ _ (Nat.add_le_add_right (hgh (c i)) a)

/-- The action as a left-tensored infinity-category. -/
abbrev copies (c : I → J) : nerve (OrderedElements (actFunctor (J → Multiplicative ℕ) (Copies c))) ⟶
    nerve (OrderedElements (orderedBarFunctor (J → Multiplicative ℕ))) :=
  proj (J → Multiplicative ℕ) (Copies c)

/-- A functor between two actions with an inverse is an equivalence over `N(Δᵒᵖ)`. -/
theorem isEquivalenceOver_nerveMap {I' J' : Type} {c : I → J} {c' : I' → J'}
    {Φ : OrderedElements (actFunctor (J → Multiplicative ℕ) (Copies c)) ⥤
      OrderedElements (actFunctor (J' → Multiplicative ℕ) (Copies c'))}
    {Ψ : OrderedElements (actFunctor (J' → Multiplicative ℕ) (Copies c')) ⥤
      OrderedElements (actFunctor (J → Multiplicative ℕ) (Copies c))}
    (hΦ : Φ ⋙ OrderedElements.π _ = OrderedElements.π _) (h₁ : Φ ⋙ Ψ = 𝟭 _) (h₂ : Ψ ⋙ Φ = 𝟭 _) :
    IsEquivalenceOver (copies c ≫ orderedBarProj _) (copies c' ≫ orderedBarProj _)
      (nerveMap Φ) := by
  have : IsIso (nerveMap Φ) := ⟨nerveMap Ψ, (nerveMap_comp' _ _).symm.trans (congrArg nerveMap h₁),
    (nerveMap_comp' _ _).symm.trans (congrArg nerveMap h₂)⟩
  have {I J : Type} (c : I → J) : InnerFibration (copies c ≫ orderedBarProj _) :=
    (OrderedElements.isCoCartesianFibration_nerveMap_π _).1
  exact ClassifyingFibrationSanity.isEquivalenceOver_of_isIso _ _ _
    ((nerveMap_comp' _ _).symm.trans (congrArg nerveMap hΦ))

end Copies

/-! Pairs of numbers act on two copies, by the number `i` on the copy `i`, or by the first number on
both.  Exchanging the numbers over the second copy turns one action into the other. -/

section Exchange

/-- Exchanging the numbers of each pair, if `i` holds, commutes with products. -/
theorem segProd_xor (i : Bool) {k : ℕ} (v : Fin k → Bool → Multiplicative ℕ) (a b : ℕ) :
    segProd (fun l j => v l (i ^^ j)) a b = fun j => segProd v a b (i ^^ j) := by
  let e : (Bool → Multiplicative ℕ) →* (Bool → Multiplicative ℕ) :=
    { toFun := fun g j => g (i ^^ j), map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine Eq.trans ?_ (map_list_prod e _).symm
  rw [segProd, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  by_cases h : l < k <;> simp [h, e]
  rfl

variable {c c' : Bool → Bool}

variable (c c') in
/-- The exchange of the numbers over the second copy, at one object of `N(Δᵒᵖ)`. -/
def exchangeAt (b : (DeltaN.{0} 1)ᵒᵖ) : (actFunctor (Bool → Multiplicative ℕ) (Copies c)).obj b →o
    (actFunctor (Bool → Multiplicative ℕ) (Copies c')).obj b where
  toFun v := (fun l j => v.1 l (v.2.1 ^^ j), v.2)
  monotone' := by
    rintro ⟨v, x⟩ ⟨w, y⟩ ⟨h, i, a, b, h'⟩
    exact ⟨fun l j => h l (i ^^ j), Sigma.LE.fiber _ _ _ h'⟩

/-- The exchange is natural, if the same number acts on every copy after it. -/
theorem map_exchangeAt (hc : ∀ i, c i = (i ^^ c' i)) {b b' : (DeltaN.{0} 1)ᵒᵖ} (f : b ⟶ b')
    (v : (actFunctor (Bool → Multiplicative ℕ) (Copies c)).obj b) :
    (actFunctor (Bool → Multiplicative ℕ) (Copies c')).map f (exchangeAt c c' b v) =
      exchangeAt c c' b' ((actFunctor (Bool → Multiplicative ℕ) (Copies c)).map f v) := by
  refine Prod.ext (funext fun l => segProd_xor v.2.1 v.1 _ _) (Sigma.ext rfl (heq_of_eq ?_))
  refine congrArg (fun g : Multiplicative ℕ => g.toAdd + v.2.2) ?_
  exact (congrFun (segProd_xor v.2.1 v.1 _ _) _).trans (congrArg _ (hc _).symm)

/-- The exchange of the numbers over the second copy. -/
def exchange (hc : ∀ i, c i = (i ^^ c' i)) :
    OrderedElements (actFunctor (Bool → Multiplicative ℕ) (Copies c)) ⥤
      OrderedElements (actFunctor (Bool → Multiplicative ℕ) (Copies c')) :=
  OrderedElements.mapLax (exchangeAt c c') fun f v => (map_exchangeAt hc f v).le

/-- Exchanging twice changes nothing. -/
theorem exchange_comp (hc : ∀ i, c i = (i ^^ c' i)) (hc' : ∀ i, c' i = (i ^^ c i)) :
    exchange hc ⋙ exchange hc' = 𝟭 _ :=
  OrderedElements.functor_ext _ rfl fun ⟨b, v⟩ => congrArg (fun w =>
    (⟨b, (w, v.2)⟩ : OrderedElements (actFunctor (Bool → Multiplicative ℕ) (Copies c))))
      (funext fun l => funext fun j =>
        congrArg (v.1 l) ((by simp : ∀ i j : Bool, (i ^^ (i ^^ j)) = j) v.2.1 j))

/-- The two actions are different: an element that the first numbers do not see acts trivially on
both copies in one case only. -/
theorem not_exists_equiv :
    ¬ ∃ (τ : (Bool → Multiplicative ℕ) ≃ (Bool → Multiplicative ℕ))
      (μ : Copies (fun _ : Bool => false) ≃ Copies (id : Bool → Bool)),
        ∀ g x, μ (g • x) = τ g • μ x := by
  rintro ⟨τ, μ, h⟩
  have key (g : Bool → Multiplicative ℕ) (hg : g false = 1) : τ g = 1 := by
    have h' (y : Copies (id : Bool → Bool)) : τ g • y = y := by
      obtain ⟨x, rfl⟩ := μ.surjective y
      refine (h g x).symm.trans (congrArg μ (Sigma.ext rfl (heq_of_eq ?_)))
      exact (congrArg (fun n : Multiplicative ℕ => n.toAdd + x.2) hg).trans (zero_add _)
    exact funext fun i => eq_of_heq (Sigma.ext_iff.1 (h' ⟨i, (0 : ℕ)⟩)).2
  have := congrFun (τ.injective ((key (Pi.mulSingle true (Multiplicative.ofAdd 1)) rfl).trans
    (key 1 rfl).symm)) true
  exact absurd (congrArg Multiplicative.toAdd this) (by simp)

/-- **The map to the algebra matters**, not the two infinity-categories over `N(Δᵒᵖ)` alone.  Pairs
of numbers act on two copies of the numbers, by the number `i` on the copy `i` or by the first
number on both, and an exchange of the numbers over the second copy is an equivalence. -/
theorem exists_other_map :
    ∃ (χ : SSet.uliftFunctor.{1, 0}.obj (NDelta.{0} 1 ⊗ Δ[1]) ⟶ CatInfty.{0}) (T M M' : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (r' : M' ⟶ T) (e : M ⟶ M'),
      IsModuleCategory χ p r ∧ IsLeftTensored p r' ∧ IsEquivalenceOver (r ≫ p) (r' ≫ p) e ∧
        ¬ IsModuleCategory χ p r' := by
  have hc : ∀ i, (fun _ : Bool => false) i = (i ^^ id i) := by simp
  have hc' : ∀ i, id i = (i ^^ (fun _ : Bool => false) i) := by simp
  obtain ⟨χ, h⟩ := exists_isModuleCategory_of_isLeftTensored
    (OrderedAction.isLeftTensored (Bool → Multiplicative ℕ) (Copies fun _ : Bool => false))
  refine ⟨χ, _, _, _, _, _, _, _, h, OrderedAction.isLeftTensored _ (Copies (id : Bool → Bool)),
    isEquivalenceOver_nerveMap (Φ := exchange hc) rfl (exchange_comp hc hc') (exchange_comp hc' hc),
    fun h' => ?_⟩
  obtain ⟨m, t, hm, ht, hmt⟩ := h.exists_isEquivalenceOver h'
  exact not_exists_equiv (FurtherNotions.OrderedEndofunctors.exists_equiv hm ht hmt)

end Exchange

section Empty

variable {J J' : Type} (c : Empty → J) (c' : Empty → J')

instance : IsEmpty (OrderedElements (actFunctor (J → Multiplicative ℕ) (Copies c))) :=
  ⟨fun x => x.val.2.1.elim⟩

/-- The functor between two actions on no copies at all. -/
def emptyFunctor : OrderedElements (actFunctor (J → Multiplicative ℕ) (Copies c)) ⥤
    OrderedElements (actFunctor (J' → Multiplicative ℕ) (Copies c')) :=
  OrderedElements.lift _ (OrderedElements.π _) (fun x => isEmptyElim x) fun {x} => isEmptyElim x

/-- **The algebra matters**, even if the module is empty. -/
theorem exists_other_algebra :
    ∃ (χ : SSet.uliftFunctor.{1, 0}.obj (NDelta.{0} 1 ⊗ Δ[1]) ⟶ CatInfty.{0})
      (T T' M M' : SSet.{0}) (p : T ⟶ NDelta.{0} 1) (p' : T' ⟶ NDelta.{0} 1) (r : M ⟶ T)
      (r' : M' ⟶ T') (e : M ⟶ M') (s : T ⟶ T'), IsModuleCategory χ p r ∧ IsLeftTensored p' r' ∧
        IsEquivalenceOver (r ≫ p) (r' ≫ p') e ∧ s ≫ p' = p ∧ e ≫ r' = r ≫ s ∧
          ¬ IsModuleCategory χ p' r' := by
  let c : Empty → Bool := Empty.elim
  obtain ⟨χ, h⟩ := exists_isModuleCategory_of_isLeftTensored
    (OrderedAction.isLeftTensored (Bool → Multiplicative ℕ) (Copies c))
  let Φ : OrderedElements (orderedBarFunctor (Bool → Multiplicative ℕ)) ⥤
      OrderedElements (orderedBarFunctor (Empty → Multiplicative ℕ)) :=
    OrderedElements.lift _ (OrderedElements.π _) (fun _ _ i => i.elim) fun _ _ i => i.elim
  refine ⟨χ, _, _, _, _, _, _, _, _, _, nerveMap Φ, h,
    OrderedAction.isLeftTensored _ (Copies (id : Empty → Empty)),
    isEquivalenceOver_nerveMap (Φ := emptyFunctor c id) (Ψ := emptyFunctor id c) rfl
      (OrderedElements.functor_ext _ rfl fun x => isEmptyElim x)
      (OrderedElements.functor_ext _ rfl fun x => isEmptyElim x), rfl, ?_, fun h' => ?_⟩
  · exact OrderedElements.nerve_hom_ext _ rfl fun x => isEmptyElim (nerveEquiv x)
  · obtain ⟨m, t, hm, ht, hmt⟩ := h.exists_isEquivalenceOver h'
    obtain ⟨τ, -, -⟩ := FurtherNotions.OrderedEndofunctors.exists_equiv hm ht hmt
    exact absurd (congrFun (τ.injective (Subsingleton.elim (τ fun _ => Multiplicative.ofAdd 1)
      (τ 1))) true) (by simp)

end Empty

end Supplements.ModuleCategory
