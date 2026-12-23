/-
Base change of fibrations along weak equivalences.
-/
import Canon.Lemmas.ComplementaryLemmas.FibrationsOver
import Canon.Lemmas.ComplementaryLemmas.LocalizedEquivalence
import Canon.Topology.Category.DeltaGenerated.ModelCategory

/-!
# Base change of fibrations along weak equivalences

Base change of levelwise fibrations along a levelwise weak equivalence induces an equivalence of the
homotopy categories, if all objects are fibrant. So the sections up to homotopy do not change.

## Main definitions

* `ComplementaryLemmas.FibrationsOver.baseChange`: base change of levelwise fibrations.
* `ComplementaryLemmas.FibrationsOver.sectionsMulEquiv`: the monoids of sections up to homotopy of a monoid
  over `C` and of its base change.

## Main results

* `ComplementaryLemmas.FibrationsOver.isLocalizedEquivalence_baseChange`: base change along a levelwise
  weak equivalence induces an equivalence of the homotopy categories.
-/

universe u

open CategoryTheory Limits HomotopicalAlgebra

namespace ComplementaryLemmas.FibrationsOver

open LocalizedEquivalence

variable {M J : Type*} [Category* M] [ModelCategory M] [Category* J] {A B C D : J ⥤ M}

/-- The base change of levelwise fibrations along a map `w : D ⟶ C`. It preserves levelwise weak
equivalences. -/
noncomputable def baseChange (w : D ⟶ C) :
    LocalizerMorphism (weakEquivalences C) (weakEquivalences D) where
  functor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.pullback w) fun X j =>
    (fibrations M).of_isPullback
      ((IsPullback.of_hasPullback X.obj.hom w).map ((evaluation J M).obj j)) (X.property j)
  map X Y f hf j := by
    have h (X : FibrationsOver C) :=
      (IsPullback.of_hasPullback X.obj.hom w).map ((evaluation J M).obj j)
    have fib (X : FibrationsOver C) : Fibration (((evaluation J M).obj j).map X.obj.hom) :=
      (fibration_iff _).2 (X.property j)
    have := fib X
    have := fib Y
    have : WeakEquivalence (f.hom.left.app j) := (weakEquivalence_iff _).2 (hf j)
    exact (weakEquivalence_iff _).1 (weakEquivalence_of_isPullback (h X) (h Y) (f.hom.left.app j)
      (congr_app (Over.w f.hom) j) _
      (congr_app (show ((Over.pullback w).map f.hom).left ≫ pullback.fst Y.obj.hom w =
        pullback.fst X.obj.hom w ≫ f.hom.left from pullback.lift_fst _ _ _) j)
      (congr_app (Over.w ((Over.pullback w).map f.hom)) j))

/-- Base change along a composite is the composite of the base changes. -/
noncomputable def baseChangeComp (i : A ⟶ B) (q : B ⟶ C) :
    (baseChange (i ≫ q)).functor ≅ ((baseChange q).comp (baseChange i)).functor :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((Over.pullbackComp i q).app X.obj))
    fun f => ObjectProperty.hom_ext _ ((Over.pullbackComp i q).hom.naturality f.hom)

/-- Base change along the identity changes nothing. -/
noncomputable def baseChangeId : (baseChange (𝟙 C)).functor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (Over.pullbackId.app X.obj))
    fun f => ObjectProperty.hom_ext _ (Over.pullbackId.hom.naturality f.hom)

/-- Composition of levelwise fibrations with a levelwise fibration `q : D ⟶ C`. -/
def postcomp (q : D ⟶ C) (hq : (fibrations M).functorCategory J q) :
    LocalizerMorphism (weakEquivalences D) (weakEquivalences C) where
  functor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.map q) fun X j =>
    (fibrations M).comp_mem _ _ (X.property j) (hq j)
  map _ _ _ hf := hf

/-- Base change along a levelwise trivial fibration induces an equivalence of the homotopy
categories. -/
theorem isLocalizedEquivalence_baseChange_of_trivialFibration (q : D ⟶ C)
    (hq : (trivialFibrations M).functorCategory J q) :
    (baseChange q).IsLocalizedEquivalence := by
  have h (X : Over C) (j : J) :
      HomotopicalAlgebra.weakEquivalences M ((pullback.fst X.hom q).app j) :=
    ((trivialFibrations M).of_isPullback
      ((IsPullback.of_hasPullback X.hom q).map ((evaluation J M).obj j)).flip (hq j)).2
  let adj := Over.mapPullbackAdj q
  refine isLocalizedEquivalence_of_natTrans (postcomp q fun j => (hq j).1)
    { app X := ObjectProperty.homMk (adj.unit.app X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (adj.unit.naturality f.hom) }
    { app X := ObjectProperty.homMk (adj.counit.app X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (adj.counit.naturality f.hom) }
    (fun X j => ?_) fun Y j => ?_
  · have e : (adj.unit.app X.obj).left ≫ pullback.fst (X.obj.hom ≫ q) q = 𝟙 X.obj.left := by
      rw [Over.mapPullbackAdj_unit_app]
      exact pullback.lift_fst _ _ _
    refine MorphismProperty.of_postcomp _ _ _ (h ((Over.map q).obj X.obj) j) ?_
    exact (congrArg (fun f => HomotopicalAlgebra.weakEquivalences M (f.app j)) e).mpr
      (MorphismProperty.id_mem _ _)
  · have e : (adj.counit.app Y.obj).left = pullback.fst Y.obj.hom q := by simp [adj]
    exact (congrArg (fun f => HomotopicalAlgebra.weakEquivalences M (f.app j)) e).mpr (h Y.obj j)

/-- Base change along a section of a map induces an equivalence of the homotopy categories, if base
change along the map does. -/
theorem isLocalizedEquivalence_baseChange_of_section {i : D ⟶ C} {r : C ⟶ D} (h : i ≫ r = 𝟙 D)
    [(baseChange r).IsLocalizedEquivalence] : (baseChange i).IsLocalizedEquivalence := by
  have : ((baseChange r).comp (baseChange i)).IsLocalizedEquivalence :=
    isLocalizedEquivalence_of_iso (Φ := .id _)
      (baseChangeId.symm ≪≫ eqToIso (by rw [h]) ≪≫ baseChangeComp i r)
  exact isLocalizedEquivalence_of_comp (baseChange r) (baseChange i)

/-- Let all objects of `M` be fibrant. Then base change along a levelwise weak equivalence induces
an equivalence of the homotopy categories of levelwise fibrations. -/
theorem isLocalizedEquivalence_baseChange [∀ X : M, IsFibrant X]
    [(trivialCofibrations M).HasFunctorialFactorization (fibrations M)] (w : D ⟶ C)
    (hw : (HomotopicalAlgebra.weakEquivalences M).functorCategory J w) :
    (baseChange w).IsLocalizedEquivalence := by
  let F := MorphismProperty.factorizationData ((trivialCofibrations M).functorCategory J)
    ((fibrations M).functorCategory J) (prod.lift (𝟙 D) w)
  have h : IsPullback (prod.fst : D ⨯ C ⟶ D) prod.snd (terminal.from D) (terminal.from C) :=
    .of_hasBinaryProduct' D C
  have fib (X : J ⥤ M) (j : J) : fibrations M (((evaluation J M).obj j).map (terminal.from X)) :=
    (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _
      (terminalIsTerminal.isTerminalObj ((evaluation J M).obj j) _)).1 inferInstance)
  have h₁ : (fibrations M).functorCategory J (prod.fst : D ⨯ C ⟶ D) := fun j =>
    (fibrations M).of_isPullback (h.map ((evaluation J M).obj j)).flip (fib C j)
  have h₂ : (fibrations M).functorCategory J (prod.snd : D ⨯ C ⟶ C) := fun j =>
    (fibrations M).of_isPullback (h.map ((evaluation J M).obj j)) (fib D j)
  have hr : F.i ≫ F.p ≫ prod.fst = 𝟙 D := by rw [← Category.assoc, F.fac, prod.lift_fst]
  have hq : F.i ≫ F.p ≫ prod.snd = w := by rw [← Category.assoc, F.fac, prod.lift_snd]
  have := isLocalizedEquivalence_baseChange_of_trivialFibration (F.p ≫ prod.fst) fun j =>
    ⟨(fibrations M).comp_mem _ _ (F.hp j) (h₁ j), MorphismProperty.of_precomp _ _ _ (F.hi j).2
      ((congrArg (fun f => HomotopicalAlgebra.weakEquivalences M (f.app j)) hr).mpr
        (MorphismProperty.id_mem _ _))⟩
  have := isLocalizedEquivalence_baseChange_of_trivialFibration (F.p ≫ prod.snd) fun j =>
    ⟨(fibrations M).comp_mem _ _ (F.hp j) (h₂ j), MorphismProperty.of_precomp _ _ _ (F.hi j).2
      ((congrArg (fun f => HomotopicalAlgebra.weakEquivalences M (f.app j)) hq).mpr (hw j))⟩
  have := isLocalizedEquivalence_baseChange_of_section hr
  have := isLocalizedEquivalence_of_iso
    (Φ := (baseChange (F.p ≫ prod.snd)).comp (baseChange F.i)) (baseChangeComp F.i _).symm
  exact hq ▸ this

/-- Base change of levelwise fibrations preserves fibre products. -/
instance preservesFiniteProducts_baseChange (w : D ⟶ C) :
    PreservesFiniteProducts (baseChange w).functor := by
  have (A : J ⥤ M) : HasBinaryProducts (Over A) :=
    Over.ConstructProducts.over_binaryProduct_of_pullback
  have (K : Type) [SmallCategory K] [HasLimitsOfShape K (Over C)]
      [(((fibrations M).functorCategory J).overObj (X := C)).IsClosedUnderLimitsOfShape K] :
      PreservesLimitsOfShape K (baseChange w).functor :=
    have : PreservesLimitsOfShape K ((baseChange w).functor ⋙ ObjectProperty.ι _) :=
      inferInstanceAs (PreservesLimitsOfShape K
        (ObjectProperty.ι ((fibrations M).functorCategory J).overObj ⋙ Over.pullback w))
    preservesLimitsOfShape_of_reflects_of_preserves _
      (((fibrations M).functorCategory J).overObj (X := D)).ι
  exact .of_preserves_binary_and_terminal _

section Sections

open MonoidalCategory MonObj
open scoped Obj

variable [CartesianMonoidalCategory (FibrationsOver C)]
  [CartesianMonoidalCategory (FibrationsOver D)]
  [CartesianMonoidalCategory (weakEquivalences C).Localization]
  [CartesianMonoidalCategory (weakEquivalences D).Localization] [(weakEquivalences C).Q.Monoidal]
  [(weakEquivalences D).Q.Monoidal] (w : D ⟶ C) [(baseChange w).functor.Monoidal]
  [(baseChange w).IsLocalizedEquivalence]

/-- The sections up to homotopy of a monoid `X` over `C` and of its base change along `w`. -/
noncomputable def sectionsMulEquiv (X : FibrationsOver C) [MonObj X] :
    ((weakEquivalences C).Q.obj (𝟙_ _) ⟶ (weakEquivalences C).Q.obj X) ≃*
      ((weakEquivalences D).Q.obj (𝟙_ _) ⟶
        (weakEquivalences D).Q.obj ((baseChange w).functor.obj X)) :=
  (homMulEquiv (weakEquivalences C).Q (baseChange w) (weakEquivalences D).Q (𝟙_ _) X).trans
    { toEquiv := ((weakEquivalences D).Q.mapIso
        (Functor.Monoidal.εIso (baseChange w).functor)).homFromEquiv.symm
      map_mul' f g := comp_mul _ f g }

end Sections

section DeltaGenerated

open DeltaGeneratedQuillen
open scoped DeltaGenerated.modelCategoryQuillen

/-- Every delta-generated space is fibrant. -/
instance isFibrant_deltaGenerated (X : DeltaGenerated.{u}) : IsFibrant X := by
  refine (isFibrant_iff_of_isTerminal (terminal.from X) terminalIsTerminal).2
    ((fibration_iff _).2 fun n g H _ => ⟨g.comp .fst, fun _ => rfl, ContinuousMap.ext fun z => ?_⟩)
  let c : X ⟶ ⊤_ DeltaGenerated := ObjectProperty.homMk (TopCat.ofHom (.const X (H z)))
  exact congr($(terminalIsTerminal.hom_ext (terminal.from X) c).hom.hom (g z.1))

/-- Maps of delta-generated spaces have functorial factorisations into a trivial cofibration and a
fibration. -/
instance hasFunctorialFactorization_deltaGenerated :
    (trivialCofibrations DeltaGenerated.{u}).HasFunctorialFactorization
      (fibrations DeltaGenerated.{u}) := by
  have h : trivialCofibrations DeltaGenerated.{u} = _ := h6_of_header h2 h3_soa_J h4 h5
  have h' : fibrations DeltaGenerated.{u} = _ := h1.symm
  rw [h, h']
  exact hasFunctorialFactorization_Jgen

end DeltaGenerated

end ComplementaryLemmas.FibrationsOver
