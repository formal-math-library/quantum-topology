import Canon.InfinityCat.LeftModules.Statements
import Canon.Lemmas.StatementNotions.LeftModules.CartesianRestriction
import Canon.Lemmas.StatementNotions.ModulesPresentable.Proofs.Algebras
import Canon.Lemmas.StatementNotions.ModulesPresentable.Proofs.Modules

/-!
# Algebras and modules are presentable

The forgetful maps of algebras and of modules have left adjoints, are conservative and preserve
sifted, respectively small, colimits, so their sources are presentable with the base; restriction
of scalars then preserves limits and colimits by conservativity, so has a left adjoint, and the
projection to the algebras is a presentable fibration.  For modules the monoidal
infinity-category is arbitrary.

## Main results

* `InfinityCat.StatementNotions.algebras_and_modules_are_presentable_proved`
* `InfinityCat.algebras_and_modules_are_presentable_proved`: the case of a presentably
  left-tensored infinity-category over a presentably symmetric monoidal one.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace StatementNotions

/-- Algebras in presentably symmetric monoidal infinity-categories, and modules in presentable
infinity-categories that monoidal ones act on, form presentable infinity-categories.

Route: Lurie's, each result by the lemma of this library that stands for it.
* Free algebras (Corollary 3.1.3.5): `exists_adjunction_commutativeAlgebraForget` and
  `exists_adjunction_associativeAlgebraForget`; a departure, relative left Kan extensions of
  sections through the semi-inert, respectively cellular, maps replace operadic ones.
* Free modules (Corollary 4.2.4.8): `SectionKan.exists_adjunction_leftModulesForget`; a departure,
  transport along the last vertex replaces free operadic algebras.
* Sifted colimits of algebras (Proposition 3.2.3.1): `associativeAlgebras_siftedColimits`,
  `commutativeAlgebras_siftedColimits`; colimits of modules (Corollary 4.2.3.5):
  `ModulesPresentable.leftModulesOver_colimits`.
* Conservativity (Lemma 3.2.2.6, Corollary 4.2.3.2): `isConservative_associativeAlgebraForget`,
  `isConservative_commutativeAlgebraForget` and `isConservative_leftModulesForget`.
* Small limits (Corollaries 3.2.2.5 and 4.2.3.3): a departure, `Adjunction.preservesSmallLimits`
  takes them from the left adjoints.
* Presentability (Corollary 3.2.3.5, Proposition 4.2.3.4): a departure,
  `Adjunction.isPresentable_of_conservative` takes accessibility from the free objects, and local
  smallness of modules, with none asked of the monoidal infinity-category, is
  `ModulesPresentable.hasSmallFillers_leftModulesOver`.
* Restriction of scalars (Corollary 4.2.3.7 (2)): `ModulesPresentable.restriction`, from
  `IsRestrictionOfScalars.preservesSmallLimits_and_preservesSmallColimits`.
* The Cartesian edges of the projection (Corollary 4.2.3.2):
  `isCartesianAssociatedFunctor_iff`, restriction being the associated functor.
* The presentable fibration (Corollary 4.2.3.7 (3)): Cartesian by
  `IsLeftTensored.isCoCartesianFibration_op_leftModulesToAlgebras` (Corollary 4.2.3.2), coCartesian
  by `IsLeftTensored.isCoCartesianFibration_leftModulesToAlgebras`, which takes the left adjoint of
  each restriction from the adjoint functor theorem; a departure, fibrewise adjoints replace the
  classifying functor of Proposition HTT.5.5.3.3. -/
theorem algebras_and_modules_are_presentable_proved :
    (∀ C : SymmetricMonoidalInfinityCategory.{max u (w + 1)},
      C.IsPresentablySymmetricMonoidal.{w} →
      (∃ (hX : Quasicategory (algebraObjects (associativeMonoidal C.proj)))
          (hC' : Quasicategory (underlying C.proj : SSet.{max u (w + 1)}))
          (F : (⟨_, hC'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
        IsPresentable.{w} (algebraObjects (associativeMonoidal C.proj)) ∧
          IsConservative (associativeAlgebraForget C.proj) ∧
          PreservesSmallLimits.{w} (associativeAlgebraForget C.proj) ∧
          PreservesSiftedColimits.{w} (associativeAlgebraForget C.proj) ∧
          Nonempty (Adjunction F (ObjectProperty.homMk (associativeAlgebraForget C.proj)))) ∧
      ∃ (hX : Quasicategory (commutativeAlgebras C.proj))
          (hC' : Quasicategory (underlying C.proj : SSet.{max u (w + 1)}))
          (F : (⟨_, hC'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
        IsPresentable.{w} (commutativeAlgebras C.proj) ∧
          IsConservative (commutativeAlgebraForget C.proj) ∧
          PreservesSmallLimits.{w} (commutativeAlgebraForget C.proj) ∧
          PreservesSiftedColimits.{w} (commutativeAlgebraForget C.proj) ∧
          Nonempty (Adjunction F (ObjectProperty.homMk (commutativeAlgebraForget C.proj)))) ∧
    ∀ {A M : SSet.{max u (w + 1)}} (p : A ⟶ nerve (DeltaCat.{max u (w + 1)} 1)ᵒᵖ) (r : M ⟶ A),
      IsLeftTensored p r →
      (∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{max u (w + 1)}),
        IsPresentable.{w} (tensoredUnderlying p r : SSet.{max u (w + 1)})) →
      (∀ T, IsActionFunctor p r T →
        ∀ c : (deltaUnderlying 1 p : SSet.{max u (w + 1)}) _⦋0⦌,
          PreservesSmallColimits.{w}
            (lift (SSet.const c) (𝟙 (tensoredUnderlying p r : SSet.{max u (w + 1)})) ≫ T)) →
      (∀ a : (algebraObjects p) _⦋0⦌,
        ∃ (hX : Quasicategory (leftModulesOver p r a))
          (hM' : Quasicategory (tensoredUnderlying p r : SSet.{max u (w + 1)}))
          (F : (⟨_, hM'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
          IsPresentable.{w} (leftModulesOver p r a) ∧
            IsConservative (leftModulesForget p r a) ∧
            PreservesSmallLimits.{w} (leftModulesForget p r a) ∧
            PreservesSmallColimits.{w} (leftModulesForget p r a) ∧
            Nonempty (Adjunction F (ObjectProperty.homMk (leftModulesForget p r a))) ∧
            IsTensoringBy p r a (F.hom ≫ leftModulesForget p r a)) ∧
      (∀ (a b : (algebraObjects p) _⦋0⦌) (f : Edge a b),
        (∃ G : leftModulesOver p r b ⟶ leftModulesOver p r a,
          IsCartesianAssociatedFunctor (X := leftModuleObjects p r)
            (leftModulesToAlgebras p r) f G) ∧
          ∀ G : leftModulesOver p r b ⟶ leftModulesOver p r a,
            IsCartesianAssociatedFunctor (X := leftModuleObjects p r)
              (leftModulesToAlgebras p r) f G →
              PreservesSmallLimits.{w} G ∧ PreservesSmallColimits.{w} G) ∧
      IsPresentableFibration.{w} (X := leftModuleObjects p r) (leftModulesToAlgebras p r) := by
  refine ⟨fun C hC => ⟨ModulesPresentable.associativeAlgebras C hC,
    ModulesPresentable.commutativeAlgebras C hC⟩, fun p r hr hU hact => ?_⟩
  refine ⟨ModulesPresentable.leftModulesOver hr hU hact, fun a b f => ?_,
    ModulesPresentable.isPresentableFibration hr hU hact⟩
  obtain ⟨⟨G, hG⟩, hres⟩ := ModulesPresentable.restriction hr hU hact f
  exact ⟨⟨G, (isCartesianAssociatedFunctor_iff hr).2 hG⟩,
    fun G hG => hres G ((isCartesianAssociatedFunctor_iff hr).1 hG)⟩

end StatementNotions

/-- Algebras in a presentably symmetric monoidal infinity-category and modules in a presentably
left-tensored one over it form presentable infinity-categories, restriction being read off on
underlying objects: the special case of the theorem for that monoidal base. -/
theorem algebras_and_modules_are_presentable_proved
    (C : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {M : SSet.{max u (w + 1)}}
    (r : M ⟶ associativeMonoidalTotal C.proj)
    (hM : IsPresentablyLeftTensored.{w} (associativeMonoidal C.proj) r) :
    (∃ (hX : Quasicategory (algebraObjects (associativeMonoidal C.proj)))
        (hC' : Quasicategory (underlying C.proj : SSet.{max u (w + 1)}))
        (F : (⟨_, hC'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
      IsPresentable.{w} (algebraObjects (associativeMonoidal C.proj)) ∧
        IsConservative (associativeAlgebraForget C.proj) ∧
        PreservesSmallLimits.{w} (associativeAlgebraForget C.proj) ∧
        PreservesSiftedColimits.{w} (associativeAlgebraForget C.proj) ∧
        Nonempty (Adjunction F (ObjectProperty.homMk (associativeAlgebraForget C.proj)))) ∧
    (∃ (hX : Quasicategory (commutativeAlgebras C.proj))
        (hC' : Quasicategory (underlying C.proj : SSet.{max u (w + 1)}))
        (F : (⟨_, hC'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
      IsPresentable.{w} (commutativeAlgebras C.proj) ∧
        IsConservative (commutativeAlgebraForget C.proj) ∧
        PreservesSmallLimits.{w} (commutativeAlgebraForget C.proj) ∧
        PreservesSiftedColimits.{w} (commutativeAlgebraForget C.proj) ∧
        Nonempty (Adjunction F (ObjectProperty.homMk (commutativeAlgebraForget C.proj)))) ∧
    (∀ a : (algebraObjects (associativeMonoidal C.proj)) _⦋0⦌,
      ∃ (hX : Quasicategory (leftModulesOver (associativeMonoidal C.proj) r a))
        (hM' : Quasicategory (tensoredUnderlying (associativeMonoidal C.proj) r :
            SSet.{max u (w + 1)}))
        (F : (⟨_, hM'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
      IsPresentable.{w} (leftModulesOver (associativeMonoidal C.proj) r a) ∧
        IsConservative (leftModulesForget (associativeMonoidal C.proj) r a) ∧
        PreservesSmallLimits.{w} (leftModulesForget (associativeMonoidal C.proj) r a) ∧
        PreservesSmallColimits.{w} (leftModulesForget (associativeMonoidal C.proj) r a) ∧
        Nonempty (Adjunction F
          (ObjectProperty.homMk (leftModulesForget (associativeMonoidal C.proj) r a))) ∧
        IsTensoringBy (associativeMonoidal C.proj) r a
          (F.hom ≫ leftModulesForget (associativeMonoidal C.proj) r a)) ∧
    (∀ (a b : (algebraObjects (associativeMonoidal C.proj)) _⦋0⦌)
      (f : Edge a b),
      (∃ G : leftModulesOver (associativeMonoidal C.proj) r b ⟶
          leftModulesOver (associativeMonoidal C.proj) r a, IsRestrictionOfScalars f G) ∧
        ∀ G : leftModulesOver (associativeMonoidal C.proj) r b ⟶
            leftModulesOver (associativeMonoidal C.proj) r a,
          IsRestrictionOfScalars f G →
            PreservesSmallLimits.{w} G ∧ PreservesSmallColimits.{w} G) ∧
    IsPresentableFibration.{w} (X := leftModuleObjects (associativeMonoidal C.proj) r)
      (S := algebraObjects (associativeMonoidal C.proj))
      (leftModulesToAlgebras (associativeMonoidal C.proj) r) := by
  obtain ⟨hr, hU, -⟩ := id hM
  have hact : ∀ T, IsActionFunctor (associativeMonoidal C.proj) r T →
      ∀ c, SSet.PreservesSmallColimits.{w} (lift (SSet.const c) (𝟙 _) ≫ T) := fun T hT =>
    (hM.2.2 T hT).2
  exact ⟨ModulesPresentable.associativeAlgebras C hC, ModulesPresentable.commutativeAlgebras C hC,
    ModulesPresentable.leftModulesOver hr hU hact,
    fun a b f => ModulesPresentable.restriction hr hU hact f,
    ModulesPresentable.isPresentableFibration hr hU hact⟩

end InfinityCat
