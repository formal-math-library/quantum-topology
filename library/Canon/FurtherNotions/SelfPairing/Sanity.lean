import Canon.InfinityCat.EnvelopingAlgebra.Commutative.Sanity
import Canon.Lemmas.InfinityCat.HochschildTrace.TraceMap
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.Witnesses.TraceFunctor.Products
import Canon.Lemmas.Supplements.InfinityCat.TraceColimits
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Models.FurtherNotions.EnvelopingAlgebra.MonoidIntervals
import Canon.Models.FurtherNotions.EnvelopingAlgebra.TruthPoint
import Canon.FurtherNotions.SelfPairing

/-!
# Tests for the trace as a pairing over the enveloping algebra

The pairing of a monoidal presentable infinity-category with itself is unique up to equivalence,
together with its enveloping algebra and the action of that on the infinity-category.  Its functor
balances the actions, preserves colimits in each variable and gives the universal trace map.  The
truth values are paired with themselves, and the functor for the subsets of a monoid takes two
subsets to the classes of their products.  The bar construction alone does not determine the
enveloping algebra.
-/

namespace FurtherNotions.SelfPairingSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite
open InfinityCat FurtherTheory MonoidBar MonoidTrace PowerSetBimodule OrderedEndofunctors
open scoped Pointwise

noncomputable section

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  {S : assNerve.{u + 1} ⟶ V} {x x' : V _⦋0⦌} {A M N T A' M' N' T' : SSet.{u}}
  {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}
  {p' : A' ⟶ NDelta.{u} 1} {r' : M' ⟶ A'} {l' : N' ⟶ A'} {P' : pullback r' l' ⟶ T'}

/-! ### Uniqueness -/

/-- The pairing is unique up to equivalence, whatever the functor to `Pr^L`. -/
theorem through_value_unique (h : IsSelfPairing.Through q U S x p r l P)
    (h' : IsSelfPairing.Through q U S x' p' r' l' P') : ∃ e : Edge x x', IsInvertibleEdge e := by
  obtain ⟨-, _, hc, rfl, -⟩ := h
  obtain ⟨-, _, hc', rfl, -⟩ := h'
  exact hc.exists_equivalence hc'

/-- **The pairing is unique** up to equivalence. -/
theorem selfPairing_value_unique (h : IsSelfPairing q U S x p r l P)
    (h' : IsSelfPairing q U S x' p' r' l' P') : ∃ e : Edge x x', IsInvertibleEdge e :=
  through_value_unique h.through h'.through

/-- **The universal functor is unique** up to equivalence. -/
theorem selfPairing_functor_unique (h : IsSelfPairing q U S x p r l P)
    (h' : IsSelfPairing q U S x' p' r' l' P') :
    ∃ (g : pullback r l ⟶ pullback r' l') (e : T ⟶ T'),
      IsEquivalenceOver (barToBase p r l) (barToBase p' r' l') g ∧ IsEquivalence e ∧
        AreNaturallyEquivalent (g ≫ P') (P ≫ e) :=
  have ⟨_, hc, _, hC⟩ := h.through.2
  have ⟨_, hc', _, hC'⟩ := h'.through.2
  hC.unique ((hc.areNaturallyEquivalent hc').comp_right U) hC'

/-- **The enveloping algebra and its action are unique** up to equivalence. -/
theorem selfPairing_module_unique (h : IsSelfPairing q U S x p r l P)
    (h' : IsSelfPairing q U S x' p' r' l' P') :
    ∃ (m : N ⟶ N') (t : A ⟶ A'), IsEquivalenceOver (l ≫ p) (l' ≫ p') m ∧
      IsEquivalenceOver p p' t ∧ AreNaturallyEquivalentOver p' (m ≫ l') (l ≫ t) :=
  h.through.1.exists_isEquivalenceOver h'.through.1

/-- **An equivalent functor exhibits the same pairing**, out of every equivalent bar construction
over the enveloping algebra. -/
theorem isSelfPairing_of_equivalence (h : IsSelfPairing q U S x p r l P) {r' : M' ⟶ A}
    {P' : pullback r' l ⟶ T'} {g : pullback r l ⟶ pullback r' l} {e : T ⟶ T'}
    (hg : IsEquivalenceOver (barToBase p r l) (barToBase p r' l) g) (he : IsEquivalence e)
    (hP : AreNaturallyEquivalent (g ≫ P') (P ≫ e)) : IsSelfPairing q U S x p r' l P' := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  obtain ⟨⟨hN, c, hc, hx, hC⟩, hV⟩ := h
  obtain ⟨f, R, hf, hR, hE, hPf⟩ := hC.comp he
  have : Quasicategory T' := hE.2.1
  refine ⟨⟨hN, c, hc, hx, f ≫ g, R,
    ⟨hg.isCoCartesianFibration hf.1, hf.2.comp hg (isCoCartesianFibration_catElementsProj _)⟩, hR,
    hE, hPf.trans ?_⟩, hV⟩
  exact (Category.assoc f g P').symm ▸ (hP.comp_left f).symm

/-! ### Properties -/

/-- The enveloping algebra is monoidal, and the infinity-category is left tensored over it. -/
theorem isLeftTensored (h : IsSelfPairing q U S x p r l P) : IsLeftTensored p l :=
  let ⟨_, _, hl⟩ := h.through.1.exists_bimodule
  hl.1

/-- The target of the functor is the pairing. -/
theorem exists_equivalence_target (h : IsSelfPairing q U S x p r l P) :
    ∃ e : categoryOf U x ⟶ T, IsEquivalence e := by
  obtain ⟨_, -, rfl, hC⟩ := h.through.2
  exact hC.exists_isEquivalence

/-- **The functor inverts coCartesian edges**, so an object of the enveloping algebra may act on
either factor. -/
theorem isInvertibleEdge_app (h : IsSelfPairing q U S x p r l P) {e : (pullback r l) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p r l) e) : T.IsInvertibleEdge (P.app _ e) :=
  have ⟨_, _, _, hC⟩ := h.through.2
  hC.isInvertibleEdge_app he

/-- **The functor preserves small colimits separately in each variable**: each term of the bar
construction is a product of infinity-categories, the variables. -/
theorem exists_preservesColimitsSeparately (h : IsSelfPairing q U S x p r l P)
    (y : (NDelta.{u} 1) _⦋0⦌) :
    ∃ (n : ℕ) (X : Fin n → SSet.{u}) (j : piSSet X ⟶ (fibre (barToBase p r l) y : SSet.{u})),
      IsEquivalence j ∧ PreservesColimitsSeparately.{w} (j ≫ (fibre _ _).ι ≫ P) :=
  have ⟨⟨_, hU, _, _⟩, _, hc, _, hC⟩ := h.through
  Supplements.preservesColimitsSeparately_traceFunctor hU hc hC y

/-- **On the terms of the bar construction the functor is the colimit cone** of the trace. -/
theorem exists_leg (h : IsSelfPairing q U S x p r l P)
    {c : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ V} (hc : IsHochschildTrace q S c) :
    ∃ e : T ⟶ apexValue (c ≫ U), IsEquivalence e ∧ ∀ y a,
      ∃ j : barValue (c ≫ U) y ⟶ (fibre (barToBase p r l) y : SSet.{u}), IsEquivalence j ∧
        AreNaturallyEquivalent (j ≫ (fibre _ _).ι ≫ P ≫ e) (barLeg (c ≫ U) a) :=
  have ⟨_, hc', _, hC⟩ := h.through.2
  hC.exists_leg_of_areNaturallyEquivalent ((hc.areNaturallyEquivalent hc').comp_right U)

/-- **The trace map**: the algebra has a map `t` to the pairing whose composites with the
multiplication and with the opposite multiplication agree. -/
theorem exists_traceMap (h : IsSelfPairing q U S x p r l P) :
    ∃ (t : Edge (S.app _ (assVertex 1)) x) (e : Edge (S.app _ (assVertex 2)) x),
      q.app _ t.edge = NFin.σ 0 (NFin.pt 1) ∧
        Nonempty (Edge.CompStruct
          ((Supplements.HochschildTrace.arrow (Ass.ofOrdering [0, 1] (by decide))).map S) t e) ∧
        Nonempty (Edge.CompStruct
          ((Supplements.HochschildTrace.arrow (Ass.ofOrdering [1, 0] (by decide))).map S) t e) :=
  have ⟨_, hc, hx, _⟩ := h.through.2
  hx ▸ Supplements.HochschildTrace.exists_traceMap hc

/-- **In `Pr^L` itself** the pairing is the trace of a monoidal presentable infinity-category, with
its colimit cone as a functor. -/
theorem selfPairing_presentable {S : assNerve.{u + 1} ⟶ PrLTensor.{w, u}}
    {x : PrLTensor.{w, u} _⦋0⦌} (h : IsSelfPairing PrLTensor.proj (𝟙 _) S x p r l P) :
    ∃ c, IsHochschildTrace PrLTensor.proj S c ∧ c.app _ barConeApex = x ∧
      IsConeFunctor c p r l P :=
  h.through.2

/-- **A trace in `Pr^L` needs the tensor product of presentable infinity-categories**: where there is
one, `Pr^L` is symmetric monoidal. -/
theorem isSymmetricMonoidal_of_selfPairing {S : assNerve.{u + 1} ⟶ PrLTensor.{w, u}}
    {x : PrLTensor.{w, u} _⦋0⦌} (h : IsSelfPairing PrLTensor.proj (𝟙 _) S x p r l P) :
    IsSymmetricMonoidal PrLTensor.proj.{w, u} :=
  have ⟨_, hc, _⟩ := h.through.2
  hc.isSymmetricMonoidal

/-! ### Subsets of a monoid -/

/-- **The functor takes two subsets of a monoid to the classes of their products**, up to
`a b ∼ b a`. -/
theorem selfPairing_products {G : Type} [Monoid G] {x : (nerve TypeProd) _⦋0⦌} {A M N T : SSet.{0}}
    {p : A ⟶ NDelta.{0} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}
    (h : IsSelfPairing.Through TypeProd.proj PowerSets.map (monoidAlgebra G) x p r l P) :
    ∃ (j : nerve (Set G × Set G) ⟶
          (fibre (barToBase p r l) (nerveEquiv.symm MonoidTrace.point) : SSet.{0}))
      (e : T ⟶ nerve (Set (Classes G))), IsEquivalence j ∧ IsEquivalence e ∧ ∀ s t : Set G,
        nerveEquiv ((j ≫ (fibre _ _).ι ≫ P ≫ e).app (op ⦋0⦌) (nerveEquiv.symm (s, t))) =
          {c | ∃ a ∈ s, ∃ b ∈ t, Quot.mk _ (a * b) = c} :=
  have ⟨_, _, hc, _, hC⟩ := h
  exists_products hC hc

attribute [local instance] MulAction.prodOfSMulCommClass TypeProd.isSymmetricMonoidal_proj

/-- **Subsets of pairs act on the subsets of a monoid** from the two sides. -/
theorem exists_equivalence_subsets {G : Type} [Monoid G] {x : (nerve TypeProd) _⦋0⦌}
    {A M N T : SSet.{0}} {p : A ⟶ NDelta.{0} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}
    (h : IsSelfPairing.Through TypeProd.proj PowerSets.map (monoidAlgebra G) x p r l P) :
    ∃ (m : nerve (OrderedElements (OrderedAction.actFunctor (Set (G × Gᵐᵒᵖ)) (Set G))) ⟶ N)
      (t : nerve (OrderedElements (orderedBarFunctor (Set (G × Gᵐᵒᵖ)))) ⟶ A),
      IsEquivalenceOver (OrderedAction.proj _ (Set G) ≫ orderedBarProj _) (l ≫ p) m ∧
        IsEquivalenceOver (orderedBarProj _) p t ∧
          AreNaturallyEquivalentOver p (m ≫ l) (OrderedAction.proj _ (Set G) ≫ t) := by
  obtain ⟨K, hK, hl⟩ := h.1.exists_bimodule
  obtain ⟨K', hK', hl'⟩ := isBimodule G
  have hG : onIntervals h.1.isAlgebra = algebra G := (eq_onIntervals _ (monoidAlg_comp_fst G)).symm
  exact (hl'.of_isRegularBimodule hK' (hG ▸ hK)).exists_isEquivalenceOver hl

/-! ### Truth values -/

section Truth

open TruthPairing StableRelativeTensor.OrderedBar OrderedTwoSided

attribute [local instance] linearOrderSet isOrderedSMul_self

/-- A map of the classes of the trivial monoid gives a cone on its bar construction, and this cone
is a functor of two truth values. -/
theorem exists_truthCone {X : TypeProd} (t : classes PUnit ⟶ X) :
    ∃ (c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ nerve TypeProd) (T : SSet.{0})
      (P : pullback (rightProj (Set TruthPairing.Pair))
        (OrderedAction.proj _ (Set TruthPairing.Pair)) ⟶ T),
      c.app _ barConeApex = nerveEquiv.symm X ∧ IsConeFunctor (c ≫ PowerSets.map)
        (orderedBarProj (Set TruthPairing.Pair)) (rightProj _)
          (OrderedAction.proj _ (Set TruthPairing.Pair)) P := by
  obtain ⟨T, P, h⟩ := TruthPairing.exists_isConeFunctor (G := (Functor.const _).obj X)
    { app := fun p ↦ leg PUnit p.1 ≫ t
      naturality := fun _ _ f ↦ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ t) (map_comp_leg PUnit f.1))).trans (Category.comp_id _).symm }
  exact ⟨_, T, P, ComposableArrows.ext₀ rfl, h⟩

/-- **The truth values are paired with themselves.**  They are the subsets of the trivial monoid,
and their enveloping algebra is the truth values again, which act by conjunction. -/
theorem exists_through_truth :
    ∃ (T : SSet.{0}) (P : pullback (rightProj (Set TruthPairing.Pair))
        (OrderedAction.proj _ (Set TruthPairing.Pair)) ⟶ T),
      IsSelfPairing.Through TypeProd.proj PowerSets.map (monoidAlgebra PUnit)
        (nerveEquiv.symm (classes PUnit)) (orderedBarProj (Set TruthPairing.Pair))
          (rightProj (Set TruthPairing.Pair))
          (OrderedAction.proj (Set TruthPairing.Pair) (Set TruthPairing.Pair)) P := by
  obtain ⟨T, P, h⟩ := TruthPairing.exists_isConeFunctor (G := (Functor.const _).obj (classes PUnit))
    { app := fun p ↦ leg PUnit p.1
      naturality := fun _ _ f ↦ (map_comp_leg PUnit f.1).trans (Category.comp_id _).symm }
  exact ⟨T, P, ⟨inferInstance, PowerSets.isOperadMap_map, isOperadMap_monoidAlgebra PUnit,
    exists_bimodule _⟩, _, isHochschildTrace_cone PUnit, ComposableArrows.ext₀ rfl, h⟩

/-- **One functor does not exhibit two objects**: no set without elements is the pairing of the
trivial monoid with itself. -/
theorem exists_other_value :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0}) (S : assNerve.{1} ⟶ V)
      (x x' : V _⦋0⦌) (A M N T : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (l : N ⟶ A)
      (P : pullback r l ⟶ T),
      IsSelfPairing.Through q U S x p r l P ∧ ¬ IsSelfPairing.Through q U S x' p r l P := by
  obtain ⟨T, P, h⟩ := exists_through_truth
  refine ⟨_, _, _, _, _, nerveEquiv.symm ⟨1, fun _ => Empty⟩, _, _, _, _, _, _, _, P, h,
    fun h' => ?_⟩
  obtain ⟨e, -⟩ := through_value_unique h h'
  let f : classes PUnit ⟶ (⟨1, fun _ => Empty⟩ : TypeProd) := nerve.homEquiv e
  exact (f.map 0 fun _ _ => Quot.mk _ PUnit.unit).elim

/-- **The cone must be a colimit**: the trivial monoid also has a cone with a set of two elements as
its apex. -/
theorem exists_other_cone :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0}) (S : assNerve.{1} ⟶ V)
      (x : V _⦋0⦌) (c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ V) (A M N T T' : SSet.{0})
      (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (l : N ⟶ A) (P : pullback r l ⟶ T)
      (P' : pullback r l ⟶ T'), IsSelfPairing.Through q U S x p r l P ∧
        IsConeFunctor (c ≫ U) p r l P' ∧
          ¬ IsSelfPairing.Through q U S (c.app _ barConeApex) p r l P' := by
  obtain ⟨T, P, h⟩ := exists_through_truth
  obtain ⟨c, T', P', hc, hP⟩ :=
    exists_truthCone (⟨some, fun _ _ => true⟩ : classes PUnit ⟶ ⟨1, fun _ => Bool⟩)
  refine ⟨_, _, _, _, _, c, _, _, _, T, T', _, _, _, P, P', h, hP, fun h' => ?_⟩
  obtain ⟨e, he⟩ := through_value_unique h (hc ▸ h')
  let f : classes PUnit ⟶ (⟨1, fun _ => Bool⟩ : TypeProd) := nerve.homEquiv e
  have : IsIso f := (isInvertibleEdge_iff_isIso_homEquiv e).1 he
  have : Subsingleton (Classes PUnit) := inferInstanceAs (Subsingleton (Quot _))
  have hb (b : Bool) : f.map 0 (fun j hj => (inv f).map j fun _ _ => b) = b :=
    congrArg (fun g : (⟨1, fun _ => Bool⟩ : TypeProd) ⟶ ⟨1, fun _ => Bool⟩ => g.map 0 fun _ _ => b)
      (IsIso.inv_hom_id f)
  exact Bool.false_ne_true ((hb false).symm.trans ((congrArg (f.map 0)
    (funext fun _ => funext fun _ => Subsingleton.elim (α := Classes PUnit) _ _)).trans (hb true)))

/-- **Not every functor exhibits the pairing.**  That to the base does not invert the coCartesian
edges. -/
theorem exists_other_functor :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0}) (S : assNerve.{1} ⟶ V)
      (x : V _⦋0⦌) (A M N T T' : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (l : N ⟶ A)
      (P : pullback r l ⟶ T) (P' : pullback r l ⟶ T'),
      IsSelfPairing.Through q U S x p r l P ∧ ¬ IsSelfPairing.Through q U S x p r l P' := by
  obtain ⟨T, P, h⟩ := exists_through_truth
  refine ⟨_, _, _, _, _, _, _, _, T, _, _, _, _, P,
    barToBase (orderedBarProj (Set TruthPairing.Pair)) _ _, h,
    fun h' => ?_⟩
  obtain ⟨-, _, -, -, hC⟩ := h'
  let b (n : ℕ) : (DeltaN.{0} 1)ᵒᵖ := op ⟨fun _ ↦ ⦋n⦌⟩
  let g : b 0 ⟶ b 1 := Quiver.Hom.op fun _ => SimplexCategory.σ 0
  let v : (twoSidedFunctor (Set TruthPairing.Pair)).obj (b 0) := (fun _ => 1, (1, 1))
  let f : (⟨b 0, v⟩ : OrderedElements (twoSidedFunctor (Set TruthPairing.Pair))) ⟶
      ⟨b 1, (twoSidedFunctor (Set TruthPairing.Pair)).map g v⟩ := ⟨g, le_rfl⟩
  have hf := (congrArg (fun φ : nerve _ ⟶ NDelta.{0} 1 ↦ φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (barIso_hom_barToBase (Set TruthPairing.Pair))).trans (CategoryTheory.nerveMap_app_mk₁ _ f)
  have : IsIso g := isIso_of_isInvertibleEdge_nerve_mk₁ g
    (hf ▸ hC.isInvertibleEdge_app (isCoCartesianEdge_barIso f rfl))
  have hi (a : Fin 2) :
      ((inv g).unop 0).toOrderHom ((SimplexCategory.σ (0 : Fin 1)).toOrderHom a) = a :=
    congrArg (fun φ : b 1 ⟶ b 1 ↦ (φ.unop 0).toOrderHom a) (IsIso.inv_hom_id g)
  exact absurd ((hi 0).symm.trans ((congrArg _ (Subsingleton.elim (α := Fin 1) _ _)).trans (hi 1)))
    (by decide)

/-- **The infinity-category in which the algebra lives matters.**  The sets, whose subsets are
forgotten, give a functor of two truth values, but no trace. -/
theorem exists_through_not :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0}) (S : assNerve.{1} ⟶ V)
      (x : V _⦋0⦌) (A M N T : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (l : N ⟶ A)
      (P : pullback r l ⟶ T),
      IsSelfPairing.Through q U S x p r l P ∧ ¬ IsSelfPairing q U S x p r l P := by
  obtain ⟨T, P, h⟩ := exists_isConeFunctor_toPoint
  have hσ := LinearPowerSets.isOperadMap_base PUnit
  have hU : IsOperadMap TypeProd.proj PrLTensor.proj truthMap :=
    ⟨(congrArg (TypeProd.proj ≫ ·) hσ.1).trans (Category.comp_id _),
      fun e he => hσ.2 _ ⟨he.1, isCoCartesianEdge_id _⟩⟩
  refine ⟨_, _, _, _, _, _, _, _, T, _, _, _, P, ⟨⟨inferInstance, hU,
    isOperadMap_monoidAlgebra PUnit, _, (congrArg (IsRegularBimodule TypeProd.proj · _)
      (eq_onIntervals _ (monoidAlg_comp_fst PUnit)).symm).mpr
        (FoundationalLemmas.MonoidAction.isRegularBimodule_actionModule PUnit),
    isModuleCategory_toPoint⟩, _, isHochschildTrace_cone PUnit, rfl, h⟩, fun h' =>
      CommEnvelopingAlgebraSanity.ne_of_isLinearPresentable h'.isLinearPresentable
        (congrArg (TypeProd.proj ≫ ·) (algebraSection_algebraOfOperadMap hσ).symm)⟩

/-- **Not every functor exhibits a trace**: the enveloping algebra acts on a presentable
infinity-category, which is not empty. -/
theorem exists_isLinearPresentable_not :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0}) (S : assNerve.{1} ⟶ V)
      (x : V _⦋0⦌) (A M N T : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (l : N ⟶ A)
      (P : pullback r l ⟶ T), IsLinearPresentable q U ∧ ¬ IsSelfPairing q U S x p r l P := by
  refine ⟨_, PrLTensor.proj, 𝟙 _, underlyingAssociative _ (LinearPowerSets.base PUnit.{1}),
    (algebraSection _ (LinearPowerSets.base PUnit.{1})).app _ (NFin.pt 1), _, _,
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex), _, 𝟙 _, 𝟙 _, Subcomplex.isInitialBot.to _, 𝟙 _,
        .inl rfl, fun h => ?_⟩
  obtain ⟨⟨-, ⟨_, hp⟩, -⟩, -⟩ :=
    CommEnvelopingAlgebraSanity.exists_isEquivalence_underlying h.through.1
  obtain ⟨c, -⟩ := hp.1 (DiscreteDiagram.sset PEmpty.{1}) (fun _ => inferInstance)
    (DiscreteDiagram.hom fun e => e.elim)
  exact (coconeApex c).1.2.elim

end Truth

/-! ### The action of the enveloping algebra -/

attribute [local instance] MulAction.prodOfSMulCommClass

/-- **The bar construction does not determine the action.**  A colimit cone is also a functor out of
a bar construction over another monoidal infinity-category than the enveloping algebra. -/
theorem exists_other_action :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0}) (S : assNerve.{1} ⟶ V)
      (c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ V) (A M N T : SSet.{0})
      (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (l : N ⟶ A) (P : pullback r l ⟶ T),
      IsOperadMap q PrLTensor.proj U ∧ IsHochschildTrace q S c ∧ IsConeFunctor (c ≫ U) p r l P ∧
        ¬ IsSelfPairing.Through q U S (c.app _ barConeApex) p r l P := by
  obtain ⟨N, r, P, h⟩ := exists_isConeFunctor_subsets PUnit
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, PowerSets.isOperadMap_map,
    isHochschildTrace_cone PUnit, h, fun h' => ?_⟩
  obtain ⟨-, t, -, ⟨ht, g, -, hg, -⟩, -⟩ := exists_equivalence_subsets h'
  let E := OrderedElements (orderedBarFunctor.{0} (Set (PUnit × PUnitᵐᵒᵖ)))
  let b : (DeltaN.{0} 1)ᵒᵖ := op ⟨fun _ => ⦋1⦌⟩
  let v (s : Set (PUnit × PUnitᵐᵒᵖ)) : (nerve E) _⦋0⦌ := nerveEquiv.symm (⟨b, fun _ => s⟩ : E)
  have key (s) : v s = g.app (op ⦋0⦌) (nerveEquiv.symm b) :=
    (congrArg (fun φ : nerve E ⟶ nerve E => φ.app (op ⦋0⦌) (v s))
      (eq_of_areNaturallyEquivalentOver hg)).trans (congrArg (g.app (op ⦋0⦌))
        ((congrArg (fun φ : nerve E ⟶ NDelta.{0} 1 => φ.app (op ⦋0⦌) (v s))
          ((Category.comp_id t).symm.trans ht)).trans (ComposableArrows.ext₀ rfl)))
  have h₁ := OrderedElements.val_injective (orderedBarFunctor (Set (PUnit × PUnitᵐᵒᵖ)))
    (nerveEquiv.symm.injective ((key ∅).trans (key Set.univ).symm))
  exact absurd (congrFun h₁ 0) Set.empty_ne_univ

end

end FurtherNotions.SelfPairingSanity
