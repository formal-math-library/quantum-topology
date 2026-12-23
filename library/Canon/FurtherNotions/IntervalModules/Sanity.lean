import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs.Sanity
import Canon.Lemmas.ComparisonTheorems.IntervalModules.BarShape
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.ModulesOfPair
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ChainLocalization
import Canon.Models.FurtherNotions.IntervalModules.LabelOrder
import Canon.Models.FurtherNotions.IntervalModules.Truth
import Canon.FurtherNotions.IntervalModules

/-!
# Tests for the modules of a pair on an interval

* The shape of two modules over one algebra is the opposite of the category of monotone maps to
  `[2]` without jumps.
* Every algebra over `AssocRL` is yielded by a functor on the disks in `[-1, 1]`, together with a
  triple `B`.  It determines both up to equivalence.  The functor is the locally constant algebra on
  `[-1, 1]` that the algebra over `AssocRL` gives.
* The algebra and the two modules are the values of the functor on the intervals, and the outer
  algebras are a unit object.
* An augmented monoid is yielded by a functor with one element on the intervals at the two ends.
  The functor of first labels yields the monoid of first labels, which is not commutative and acts
  on itself from both sides, and not the opposite monoid.
* In truth values the algebras and the triples that a functor yields are determined completely.
-/

namespace ComparisonTheorems.IntervalModules.Sanity

universe u

open CategoryTheory Limits Opposite SSet Simplicial Set
open InfinityCat FoundationalLemmas FactorizationHomology PropFam ComparisonTheorems.IntervalAlgebra
  ComparisonTheorems.IntervalAlgebra.ModulePairsSanity

/-! ### The shape of two modules over one algebra -/

/-- Six objects have no endomorphism except the identity: the points `0`, `1` and `2`, the step from
`0` to `1` of the right module, the step from `1` to `2` of the left module, and these two steps in
a row.  There is no step from `0` to `2`. -/
theorem card_rigid_moduleShape : Nat.card {X : ModuleShape.{u} // Subsingleton (X ⟶ X)} = 6 :=
  card_rigid_cellular

/-- A monotone map to `[2]`, an object of the simplex category over `[2]`, has *no jumps* if it
sends successive elements to equal or to successive ones. -/
def NoJumps : ObjectProperty (Over ⦋2⦌) := fun X =>
  ∀ i : Fin X.left.len, (X.hom.toOrderHom i.succ : ℕ) ≤ X.hom.toOrderHom i.castSucc + 1

/-- The functor from the monotone maps to `[2]` without jumps to the opposite of the shape. -/
def noJumpsFunctor : NoJumps.FullSubcategory ⥤ DeltaN.CellOver.{u} DeltaN.two where
  obj X := ⟨Over.mk (Y := DeltaN.of fun _ => X.obj.left)
    (fun _ => X.obj.hom : (DeltaN.of fun _ => X.obj.left) ⟶ DeltaN.of DeltaN.two),
    fun _ => X.property⟩
  map f := ObjectProperty.homMk (Over.homMk (fun _ => f.hom.left) (funext fun _ => Over.w f.hom))

/-- The shape is equivalent to the opposite of the category of monotone maps to `[2]` without jumps,
a full subcategory of the simplex category over `[2]`. -/
theorem nonempty_equivalence_noJumps :
    Nonempty (ModuleShape.{u} ≌ NoJumps.FullSubcategoryᵒᵖ) := by
  have hf : noJumpsFunctor.{u}.Faithful := ⟨fun {X Y} f g h => by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    exact congrArg (fun f : noJumpsFunctor.{u}.obj X ⟶ noJumpsFunctor.obj Y => f.hom.left 0) h⟩
  have hF : noJumpsFunctor.{u}.Full := ⟨fun {X Y} f =>
    ⟨ObjectProperty.homMk (Over.homMk (f.hom.left 0)
      (congrArg (fun h : (noJumpsFunctor.{u}.obj X).obj.left ⟶ DeltaN.of DeltaN.two => h 0)
        (Over.w f.hom))), by
      refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (funext fun k => ?_))
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rfl⟩⟩
  have hE : noJumpsFunctor.{u}.EssSurj := ⟨fun X => by
    obtain ⟨⟨⟨L⟩, ⟨⟨⟩⟩, f⟩, hX⟩ := X
    obtain ⟨a, rfl⟩ : ∃ a, L = fun _ => a :=
      ⟨L 0, funext fun k => congrArg L (Subsingleton.elim k 0)⟩
    refine ⟨⟨Over.mk (f 0), hX 0⟩, ⟨eqToIso ?_⟩⟩
    refine ObjectProperty.FullSubcategory.ext (congrArg
      (fun f : (DeltaN.of.{u} fun _ => a) ⟶ DeltaN.of DeltaN.two => Over.mk f) (funext fun k => ?_))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl⟩
  have := Functor.IsEquivalence.mk (F := noJumpsFunctor.{u})
  exact ⟨noJumpsFunctor.{u}.op.asEquivalence.symm⟩

/-- The shape has an initial object, the identity of `[2]`: the right module and the left module. -/
theorem hasInitial_moduleShape : HasInitial ModuleShape.{u} := by
  have h : IsTerminal (⟨Over.mk (𝟙 (DeltaN.of.{u} DeltaN.two)), fun _ _ => le_rfl⟩ :
      DeltaN.CellOver.{u} DeltaN.two) :=
    IsTerminal.ofUniqueHom
      (fun X => ObjectProperty.homMk (Over.homMk X.obj.hom (Category.comp_id _)))
      fun X f => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((Category.comp_id _).symm.trans (Over.w f.hom)))
  exact IsInitial.hasInitial (initialOpOfTerminal h)

/-- The shape has no terminal object: it is not the category of monotone maps to `[2]` itself. -/
theorem not_hasTerminal_moduleShape : ¬ HasTerminal ModuleShape.{u} := by
  intro h
  let X : DeltaN.CellOver.{u} DeltaN.two := (⊤_ ModuleShape.{u} : ModuleShape.{u}).unop
  have key (i : Fin 3) : (X.obj.hom 0).toOrderHom 0 = i := by
    let Y : DeltaN.CellOver.{u} DeltaN.two :=
      ⟨Over.mk (Y := DeltaN.of fun _ => ⦋0⦌) (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ i :
        (DeltaN.of fun _ => ⦋0⦌) ⟶ DeltaN.of DeltaN.two), fun _ (j : Fin 0) => j.elim0⟩
    exact (hom_app_left (terminal.from (C := ModuleShape.{u}) (op Y)).unop.hom 0).symm
  exact absurd ((key 0).symm.trans (key 1)) (by decide)

/-- The two-sided bar construction sends `[a]` to a step of the right module, `a` steps of the
algebra and a step of the left module. -/
def barFunctor : (DeltaN.{u} 1)ᵒᵖ ⥤ ModuleShape.{u} :=
  DeltaN.bar.op

/-- The two-sided bar construction embeds the opposite of the simplex category in the shape, as the
full subcategory on the maps that take the values `0` and `2` exactly once. -/
theorem full_faithful_barFunctor : barFunctor.{u}.Full ∧ barFunctor.{u}.Faithful ∧
    ∀ X, barFunctor.{u}.essImage X ↔ (∃! i, (X.unop.obj.hom 0).toOrderHom i = 0) ∧
      ∃! i, (X.unop.obj.hom 0).toOrderHom i = 2 := by
  have := full_bar.{u}
  have := faithful_bar.{u}
  refine ⟨inferInstanceAs DeltaN.bar.op.Full, inferInstanceAs DeltaN.bar.op.Faithful, fun X => ?_⟩
  rw [← essImage_bar_iff]
  exact ⟨fun ⟨Y, ⟨e⟩⟩ => ⟨Y.unop, ⟨e.unop.symm⟩⟩, fun ⟨Y, ⟨e⟩⟩ => ⟨op Y, ⟨e.symm.op⟩⟩⟩

/-- A morphism of the shape is inert exactly when its monotone map preserves successors: it keeps an
interval of the steps. -/
theorem isInertEdge_mk₁_iff {X Y : ModuleShape.{u}} (f : X ⟶ Y) :
    NDelta.IsInertEdge ((NDelta.cellOverProj DeltaN.two).app _ (ComposableArrows.mk₁ f)) ↔
      ∀ i : Fin (Y.unop.obj.left.shape 0).len, ((f.unop.hom.left 0).toOrderHom i.succ : ℕ) =
        (f.unop.hom.left 0).toOrderHom i.castSucc + 1 :=
  (Fin.forall_fin_one (p := fun k => IsInertMap (f.unop.hom.left k))).trans (isInertMap_iff _)

/-- Every monotone map to `[2]` without jumps is the map of a row of intervals, so the intervals of
a row lie side by side in the order of the steps. -/
theorem exists_toCells_eq (X : ModuleShape.{u + 1}) :
    ∃ r : IntervalRow.{u}, IntervalRow.toCells.obj r = X :=
  (IntervalRow.exists_cells_eq X.unop).imp fun _ h => congrArg op h

/-! ### Existence and uniqueness -/

/-- The shape is the localization of the rows at the morphisms that only enlarge the intervals. -/
theorem isLocalizationAt_toCells : IsLocalizationAt (nerveEdges IntervalRow.keepsCells)
    (nerveMap IntervalRow.toCells.{u}) :=
  isLocalizationAt_iso_comp (FurtherTheory.nerveLiftIso IntervalRow.{u}).symm
    (fun e => (IntervalRow.keepsCells_iff (ComposableArrows.hom e)).symm)
    (isLocalizationAt_comp_of_isEquivalence
      (FurtherNotions.GluedExcision.isLocalizationAt_nerveMap_of_chainLift
        IntervalRow.isContractible_nerve_chainLift)
      (isEquivalence_of_isIso (FurtherTheory.nerveLiftIso _).hom))

section General

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {T T' : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V} {E E' : assocRL.{u + 1}.1 ⟶ V}
  {B B' : nerve ModuleShape.{u + 1} ⟶ associativeMonoidalTotal q}

/-- A functor and an algebra over `AssocRL` are related, by some triple, exactly when the functor is
the locally constant algebra on `[-1, 1]` that the algebra over `AssocRL` gives. -/
theorem exists_isModulesOf_iff :
    (∃ B, IsModulesOf q T E B) ↔ IsAlgebraOf (Icc (-1 : ℝ) 1) q E T :=
  ⟨fun ⟨_, _, hT, hT', hE, h, _⟩ => ⟨hE, hT, hT', h⟩,
    IntervalModules.exists_isModulesOf isLocalizationAt_toCells⟩

/-- Some functor yields a given algebra over `AssocRL`, an associative algebra with a unital module
at each side. -/
theorem exists_isModulesOf (hE : IsOperadMap assocRL.2 q E) : ∃ T B, IsModulesOf q T E B :=
  (exists_isAlgebraOf _ hE).imp fun _ => exists_isModulesOf_iff.2

/-- The algebra over `AssocRL` determines the functor and the triple up to equivalence. -/
theorem areNaturallyEquivalentOver_of_isModulesOf (h : IsModulesOf q T E B)
    (h' : IsModulesOf q T' E' B') (e : AreNaturallyEquivalentOver q E E') :
    AreNaturallyEquivalentOver q T T' ∧
      AreNaturallyEquivalentOver (associativeMonoidal q) B B' := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have hT := areNaturallyEquivalentOver_of_isAlgebraOf (exists_isModulesOf_iff.1 ⟨B, h⟩)
    (exists_isModulesOf_iff.1 ⟨B', h'⟩) e
  obtain ⟨hq', h₁, h₂, h₃, h₄, -, -⟩ := id h
  obtain ⟨-, -, -, -, -, hB', h₅⟩ := h'
  exact ⟨hT, h.areNaturallyEquivalentOver isLocalizationAt_toCells ⟨hq', h₁, h₂, h₃, h₄, hB',
    CatTransfer.areNaturallyEquivalentOver_trans hq h₅
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_symm hq hT))⟩⟩

end General

/-! ### The values on the intervals -/

section Values

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
  {E : assocRL.{u + 1}.1 ⟶ V} {B : nerve ModuleShape.{u + 1} ⟶ associativeMonoidalTotal q}

/-- The value of an algebra of the shape of two modules at the step from `i` to `j`. -/
noncomputable def value (B : nerve ModuleShape.{u + 1} ⟶ associativeMonoidalTotal q) (i j : Fin 3)
    (hij : i ≤ j) (hij' : (j : ℕ) ≤ i + 1) : V _⦋0⦌ :=
  (B ≫ pullback.fst q (NDelta.cut 1)).app _
    (nerveEquiv.symm (op (IntervalRow.stepCells i j hij hij')))

/-- The value of the triple at a step is the value of the functor on every part for this step. -/
theorem areEquivalentObjects_part (h : IsModulesOf q T E B) {i j : Fin 3} (hij : i ≤ j)
    (hij' : (j : ℕ) ≤ i + 1) {U : Set ℝ} (hU : IntervalRow.IsPart i j U)
    (hU' : IntervalOp.IsDiscLike (Icc (-1) 1) U) :
    AreEquivalentObjects q (value B i j hij hij') (T.app _ (IntervalOp.pt hU')) := by
  let k : (nerve IntervalRow.{u}) _⦋0⦌ := nerveEquiv.symm (IntervalRow.one i j hij hij' U hU)
  have hB : (nerveMap IntervalRow.toCells ≫ B ≫ pullback.fst q (NDelta.cut 1)) ≫ q =
      nerveMap IntervalRow.toCells ≫ NDelta.cellOverProj DeltaN.two ≫ NDelta.cut 1 :=
    congrArg (nerveMap IntervalRow.toCells ≫ ·) ((congrArg (B ≫ ·) pullback.condition).trans
      (congrArg (· ≫ NDelta.cut 1) h.2.2.2.2.2.1.1))
  have hk : (NDelta.cellOverProj DeltaN.two ≫ NDelta.cut 1).app _
      ((nerveMap IntervalRow.toCells).app _ k) = NFin.pt 1 :=
    (congrArg ((NDelta.cut 1).app _) (ComposableArrows.ext₀ rfl)).trans (NDelta.cut_corolla 1)
  have hs : (nerveMap IntervalRow.toCells ≫ B ≫ pullback.fst q (NDelta.cut 1)).app (op ⦋0⦌) k =
      value B i j hij hij' :=
    congrArg ((B ≫ pullback.fst q (NDelta.cut 1)).app _) (ComposableArrows.ext₀ rfl)
  have ht : (IntervalRow.famMap ≫ T).app (op ⦋0⦌) k = T.app _ (IntervalOp.pt hU') :=
    congrArg (T.app _) (ComposableArrows.ext₀ rfl)
  exact hs ▸ ht ▸ areEquivalentObjects_app h.2.2.2.2.2.2
    ((congrArg (fun F => F.app _ k) hB).trans hk)

variable [IsSymmetricMonoidal q]

/-- The algebra `A` is the value of the functor on every open interval. -/
theorem areEquivalentObjects_algebra (h : IsModulesOf q T E B) {x y : ℝ} (hx : -1 ≤ x)
    (hxy : x < y) (hy : y ≤ 1) (hU : IntervalOp.IsDiscLike (Icc (-1) 1) (Ioo x y)) :
    AreEquivalentObjects q (valueAt E .M) (T.app _ (IntervalOp.pt hU)) ∧
      AreEquivalentObjects q (value B 1 1 le_rfl (by decide)) (T.app _ (IntervalOp.pt hU)) :=
  ⟨(values_of_isAlgebraOf (exists_isModulesOf_iff.1 ⟨B, h⟩)).1 x y
      (IntervalOp.isBasic_Icc_iff.2 (.inr (.inl ⟨x, y, hx, hxy, hy, rfl⟩))),
    areEquivalentObjects_part h _ _ (IntervalRow.isPart_one_one_iff.2 ⟨x, y, hx, hxy, hy, rfl⟩) _⟩

/-- The right module `M` is the value of the functor on every interval `[-1, x)`. -/
theorem areEquivalentObjects_rightModule (h : IsModulesOf q T E B) {x : ℝ} (hx : -1 < x)
    (hx' : x ≤ 1) (hU : IntervalOp.IsDiscLike (Icc (-1) 1) (Ico (-1) x)) :
    AreEquivalentObjects q (valueAt E .L) (T.app _ (IntervalOp.pt hU)) ∧
      AreEquivalentObjects q (value B 0 1 (by decide) (by decide)) (T.app _ (IntervalOp.pt hU)) :=
  ⟨(values_of_isAlgebraOf (exists_isModulesOf_iff.1 ⟨B, h⟩)).2.1 x
      (IntervalOp.isBasic_Icc_iff.2 (.inl ⟨x, hx, hx', rfl⟩)),
    areEquivalentObjects_part h _ _ (IntervalRow.isPart_zero_one_iff.2 ⟨x, hx, hx', rfl⟩) _⟩

/-- The left module `N` is the value of the functor on every interval `(x, 1]`. -/
theorem areEquivalentObjects_leftModule (h : IsModulesOf q T E B) {x : ℝ} (hx : -1 ≤ x)
    (hx' : x < 1) (hU : IntervalOp.IsDiscLike (Icc (-1) 1) (Ioc x 1)) :
    AreEquivalentObjects q (valueAt E .R) (T.app _ (IntervalOp.pt hU)) ∧
      AreEquivalentObjects q (value B 1 2 (by decide) (by decide)) (T.app _ (IntervalOp.pt hU)) :=
  ⟨(values_of_isAlgebraOf (exists_isModulesOf_iff.1 ⟨B, h⟩)).2.2.1 x
      (IntervalOp.isBasic_Icc_iff.2 (.inr (.inr ⟨x, hx, hx', rfl⟩))),
    areEquivalentObjects_part h _ _ (IntervalRow.isPart_one_two_iff.2 ⟨x, hx, hx', rfl⟩) _⟩

/-- The two outer algebras of the triple are the value of the functor on the empty set, which is a
unit object. -/
theorem areEquivalentObjects_outer (h : IsModulesOf q T E B)
    (hU : IntervalOp.IsDiscLike (Icc (-1) 1) ∅) :
    IsUnitVertex q (T.app _ (IntervalOp.pt hU)) ∧
      AreEquivalentObjects q (value B 0 0 le_rfl (by decide)) (T.app _ (IntervalOp.pt hU)) ∧
      AreEquivalentObjects q (value B 2 2 le_rfl (by decide)) (T.app _ (IntervalOp.pt hU)) :=
  ⟨(values_of_isAlgebraOf (exists_isModulesOf_iff.1 ⟨B, h⟩)).2.2.2,
    areEquivalentObjects_part h _ _ (IntervalRow.isPart_zero_zero_iff.2 rfl) _,
    areEquivalentObjects_part h _ _ (IntervalRow.isPart_two_two_iff.2 rfl) _⟩

end Values

/-! ### Monoids with two modules -/

/-- The functor of first labels sends an interval to the set of the labels that it may carry, and
the inclusion of intervals side by side to the first label that occurs.  It yields the monoid of
first labels, which is not commutative, with itself as right and as left module. -/
theorem isModulesOf_firstLabel (S : Type) :
    IsModulesOf TypeProd.proj (IntervalOp.firstLabel S (Icc (-1) 1))
      (nerveMap (AssocRL.firstLabels S)) (Chain.alg (sides (Labels S))) := by
  obtain ⟨hE, hT, hT', h⟩ := ModulePairsSanity.isAlgebraOf_firstLabel S (Icc (-1) 1)
  exact ⟨inferInstance, hT, hT', hE, h, Chain.isDeltaAlg_alg _,
    areNaturallyEquivalentOver_firstLabel S⟩

/-- An augmented monoid `A`, with one element as right and as left module, is yielded by a functor
with the value `A` on the open intervals and one element on the intervals `[-1, x)` and `(x, 1]`. -/
theorem exists_isModulesOf_augmented (A : Type) [Monoid A] :
    ∃ (F : IntervalOp.Fam.{0} (Icc (-1) 1) ⥤ TypeProd) (B : _),
      IsModulesOf TypeProd.proj (nerveMap F)
        (nerveMap (AssocRL.Triples.functor (A := A) PUnit.unit PUnit.unit)) B ∧
      ∀ U (hU : IntervalOp.IsBasic (Icc (-1) 1) U),
        (-1 ∉ U → 1 ∉ U →
          Nonempty ((TypeProd.noMember ⟶ F.obj (IntervalOp.Fam.single hU.isDiscLike)) ≃ A)) ∧
        (-1 ∈ U ∨ 1 ∈ U →
          Nonempty ((TypeProd.noMember ⟶ F.obj (IntervalOp.Fam.single hU.isDiscLike)) ≃ Unit)) := by
  obtain ⟨F, hF, h⟩ := exists_isAlgebraOf_augmented A (Icc (-1) 1)
  obtain ⟨B, hB⟩ := exists_isModulesOf_iff.2 hF
  refine ⟨F, B, hB, fun U hU => ⟨fun h₁ h₂ => (h U hU).1 ?_, fun h' => (h U hU).2 fun h₀ => ?_⟩⟩
  · exact (colour_cases _).resolve_right fun h' => h'.elim (fun h' => h₁ (colour_Icc_eq_L_iff.1 h'))
      fun h' => h₂ ((colour_Icc_eq_R_iff hU).1 h')
  · exact h'.elim (fun h' => nomatch h₀.symm.trans (colour_Icc_eq_L_iff.2 h'))
      fun h' => nomatch h₀.symm.trans ((colour_Icc_eq_R_iff hU).2 h')

/-- The functor of first labels does not yield the opposite monoid, that of last labels: the left
one of two intervals side by side gives the first factor. -/
theorem not_exists_isModulesOf_opposite :
    ¬ ∃ E, IsModulesOf TypeProd.proj (IntervalOp.firstLabel Bool (Icc (-1) 1)) E
      (Chain.alg (sides (Labels Bool)ᵐᵒᵖ)) :=
  fun ⟨_, h⟩ => not_areNaturallyEquivalentOver_opposite h.2.2.2.2.2.2

/-! ### Truth values -/

/-- In truth values, with the disjunction as tensor product, let a functor have the value `M ∨ A` on
the intervals `[-1, x)`, the value `A` on the open intervals, and the value `A ∨ N` on the intervals
`(x, 1]`.  It yields exactly the algebras and the triples with these values. -/
theorem isModulesOf_truthTriple_iff (M A N M₁ A₁ N₁ M₂ A₂ N₂ : Prop) :
    IsModulesOf proj.{1} (truthFunctor M A N) (truthAlgebra M₁ A₁ N₁) (truthTriple M₂ A₂ N₂) ↔
      ((M ∨ A ↔ M₁ ∨ A₁) ∧ (A ↔ A₁) ∧ (A ∨ N ↔ A₁ ∨ N₁)) ∧
        (M ∨ A ↔ M₂ ∨ A₂) ∧ (A ↔ A₂) ∧ (A ∨ N ↔ A₂ ∨ N₂) :=
  ⟨fun h => ⟨areNaturallyEquivalentOver_truthAlgebra_truthFunctor_iff.1 h.2.2.2.2.1,
      areNaturallyEquivalentOver_truthTriple_iff.1 h.2.2.2.2.2.2⟩,
    fun h => ⟨isSymmetricMonoidal_proj, isSymMonFunctor_truthFunctor _ _ _,
      isLocallyConstant_truthFunctor _ _ _, isOperadMap_truthAlgebra _ _ _,
      areNaturallyEquivalentOver_truthAlgebra_truthFunctor_iff.2 h.1, isDeltaAlg_stepAlg _,
      areNaturallyEquivalentOver_truthTriple_iff.2 h.2⟩⟩

/-- The functor with the value `True` everywhere yields nothing: it does not send the empty set to
the unit, and so it is not symmetric monoidal. -/
theorem not_exists_isModulesOf_true : ¬ ∃ E B, IsModulesOf proj.{1}
    (IntervalOp.ofPred (J := Icc (-1) 1) (fun _ => True) fun _ _ _ h => h) E B := by
  rintro ⟨E, B, -, hT, -⟩
  let f : IntervalOp.Fam.of.{0} (fun i : Fin 0 => i.elim0) ⟶
      IntervalOp.Fam.single (IntervalOp.isDiscLike_empty (Icc (-1) 1)) :=
    IntervalOp.Fam.homMk (fun i => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hf := hT.2 (ComposableArrows.mk₁ f) ((IntervalOp.Fam.isCoCartesianEdge_mk₁_iff f).2
    fun _ => (iUnion_of_empty (ι := Fin 0) _).symm)
  obtain ⟨a, -⟩ := ((isCoCartesianEdge_iff _).1 ((congrArg (IsCoCartesianEdge proj.{1})
    (nerveMap_app_mk₁ (IntervalOp.Fam.predFunctor (fun _ => True) fun _ _ _ h => h) f)).mp hf)
      (0 : Fin 1)).1 trivial
  exact a.elim0

end ComparisonTheorems.IntervalModules.Sanity
