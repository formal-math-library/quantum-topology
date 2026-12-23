import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.AlgebraicGeometry.Spectral.CartierDuality.Witnesses.Existence
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.DiscreteGroup
import Canon.Lemmas.ComplementaryLemmas.Spectral.ContractibleGroup
import Canon.Lemmas.ComplementaryLemmas.Spectral.InitialAlgebra
import Canon.Lemmas.ComplementaryLemmas.Spectral.ModulePoints
import Canon.Lemmas.ComplementaryLemmas.Spectral.TerminalAlgebra
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.DiagramUnique
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.DiscreteMonoid
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroPairing
import Canon.Lemmas.FurtherTheory.InfinityCat.GeneratorEquivalence
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesInvariance
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointValues
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingUnique
import Canon.Lemmas.FurtherNotions.MappingSpectrum.CorepresentedExact
import Canon.Lemmas.Quasicategory.LeftExactTerminal
import Canon.Lemmas.Quasicategory.ReducedPointwise
import Canon.Lemmas.SSet.NerveRightKanExtension
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.NumberTheory.Padics.RingHoms

namespace AlgebraicGeometry.Spectral.AlgebrasOver

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open InfinityCat InfinityFoundations FurtherNotions.MappingSpectrum ComplementaryLemmas.CartierDuality

/-- **A real example**: every commutative ring, and every simplicial commutative algebra over a
ring, is an `E∞`-ring with its modules. -/
theorem exists_simplicialAlgebra {k : Type w} [CommRing k]
    (A : SimplicialObject (CommAlgCat.{w} k)) :
    ∃ (h : IsSymmetricMonoidal (DerivedGeometry.algebraModulesProj A)) (C : AlgebrasOver.{w}),
      C.modules = ⟨_, DerivedGeometry.algebraModulesProj A, h⟩ :=
  have ⟨h, hA⟩ := exists_isModuleCategory A
  ⟨h, exists_algebrasOver hA⟩

variable (C : AlgebrasOver.{w})

/-- As a functor, `Map(B, -)` is `mapping` with the first variable fixed at `B`. -/
theorem homOfVertex_corepresented (B : C.algebras _⦋0⦌) :
    SSet.homOfVertex (C.corepresented B) =
      lift (SSet.const (SSet.opObjEquiv.symm B)) (𝟙 C.algebras) ≫ C.mapping := by
  rw [corepresented, SSet.homOfVertex_curry_app, lift_braiding_hom_assoc]

/-- `A` is the initial `E∞`-algebra over `A`. -/
theorem isHomInitial_base : SSet.IsHomInitial C.algebras C.base :=
  (ComplementaryLemmas.isStronglyInitial_of_isCoCartesianEdge
    (FurtherNotions.exists_trivialAlgebra C.modules).choose_spec).isHomInitial

/-- The value of an algebra at a finite set is that of its section. -/
theorem algebraSection_app (B : C.algebras _⦋0⦌) (s : NFin.{w + 1} _⦋0⦌) :
    (algebraSection C.modules.proj B).app _ s = (evalVertex C.modules.total s).app _ B.1 :=
  (evalVertex_homVertexEquiv _ _).symm.trans
    (congrArg ((evalVertex _ _).app _) ((homVertexEquiv _ _).apply_symm_apply _))

/-- As a module, `A` is the unit of the tensor product. -/
theorem isUnitObject_base :
    C.modules.IsUnitObject ((commutativeAlgebraForget C.modules.proj).app _ C.base) :=
  IsUnitVertex.isUnitObject C.modules.isSymmetricMonoidal
    ⟨(algebraSection C.modules.proj C.base).app _ (NFin.fold 0).edge,
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (isOperadMap_algebraSection C.modules.proj C.base).1 _) _,
      (FurtherNotions.exists_trivialAlgebra C.modules).choose_spec _,
      ((NFin.fold 0).map (algebraSection C.modules.proj C.base)).tgt_eq.trans
        (C.algebraSection_app C.base (NFin.pt 1))⟩

instance : (underlying C.modules.proj : SSet.{w + 1}).Quasicategory :=
  have := C.modules.isSymmetricMonoidal.isCoCartesianFibration.1
  quasicategory_fibre C.modules.proj _

/-- The module `A` is a compact generator of `Mod_A`. -/
theorem isCompactGenerator_base :
    IsCompactGenerator.{w} ((commutativeAlgebraForget C.modules.proj).app _ C.base) := by
  obtain ⟨-, A, hA, hA'⟩ := C.isModuleCategory
  obtain ⟨i⟩ := hA.nonempty_iso C.isUnitObject_base
  exact FurtherTheory.isCompactGenerator_of_isEquivalence (isEquivalence_identity _) i hA'

/-- `Mod_A` has a zero object. -/
theorem exists_isZeroVertex_modules :
    ∃ z, SSet.IsZeroVertex (underlying C.modules.proj : SSet.{w + 1}) z :=
  C.isModuleCategory.1.2.exists_zero

/-- The zero algebra is terminal. -/
theorem exists_isHomTerminal_algebras : ∃ Z, SSet.IsHomTerminal C.algebras Z := by
  obtain ⟨z, hz⟩ := C.exists_isZeroVertex_modules
  obtain ⟨Z, hZ⟩ := ComplementaryLemmas.exists_isStronglyFinal_algebra C.isModuleCategory.1.1.2 hz
  exact ⟨Z, (isStronglyFinal_iff_isHomTerminal _).1 hZ⟩

/-- `Map(B, -)` has a universal element over B -/
theorem exists_isStronglyInitial_corepresented (B : C.algebras _⦋0⦌) :
    ∃ v, (classifiedFibration.proj (SSet.homOfVertex (C.corepresented B))).app _ v = B ∧
      IsStronglyInitial v := by
  rw [homOfVertex_corepresented]
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_mapsFrom C.isClassified_mapping
    (SSet.opObjEquiv.symm B)
  exact ⟨v, hv.trans (Equiv.apply_symm_apply _ _), hv'⟩

/-- `Map(B, -)` preserves finite limits. -/
theorem isLeftExact_corepresented (B : C.algebras _⦋0⦌) :
    SSet.IsLeftExact (SSet.homOfVertex (C.corepresented B)) := by
  rw [homOfVertex_corepresented]
  exact isLeftExact_mapsFrom C.isClassified_mapping _

/-- The mapping spaces of `CAlg_A` are determined up to equivalence by its arrows. -/
theorem areNaturallyEquivalent_mapping {F} (hF : IsClassifiedBySpaces
    (SSet.twistedDiagonal C.algebras) F) : AreNaturallyEquivalent C.mapping F :=
  have : C.algebras.op.Quasicategory := SSet.JoyalHorn.quasicategory_op
  have : (C.algebras.op ⊗ C.algebras).Quasicategory := quasicategory_tensorObj _ _
  areNaturallyEquivalent_of_isClassifiedBySpaces C.isClassified_mapping hF

/-- Algebras that corepresent the same functor are equivalent. -/
theorem nonempty_iso_of_corepresented {B B' : C.algebras _⦋0⦌}
    (i : SSet.hoObj (C.corepresented B) ≅ SSet.hoObj (C.corepresented B')) :
    Nonempty (SSet.hoObj B ≅ SSet.hoObj B') := by
  let F := SSet.homOfVertex (C.corepresented B)
  let F' := SSet.homOfVertex (C.corepresented B')
  have h : AreNaturallyEquivalent F F' := areNaturallyEquivalent_iff_vertexIso.2 (by
    have h (x : ((ihom C.algebras).obj C.spaces) _⦋0⦌) :
      homVertexEquiv _ _ (SSet.homOfVertex x) = x := (homVertexEquiv _ _).apply_symm_apply x
    rw [h, h]
    exact ⟨i⟩)
  have hq (F : C.algebras ⟶ C.spaces) : (classifiedFibration F).Quasicategory :=
    have := (SatakeTheory.ClassifiedFibration.leftFibrations_proj F).innerFibration
    SSet.quasicategory_of_innerFibration (classifiedFibration.proj F)
  obtain ⟨f, hf⟩ := exists_isEquivalenceOver_proj h
  obtain ⟨v, hv, hv'⟩ := C.exists_isStronglyInitial_corepresented B
  obtain ⟨w, hw, hw'⟩ := C.exists_isStronglyInitial_corepresented B'
  have hfv := hf.isEquivalence.isStronglyInitial_app hv'
  obtain ⟨e⟩ := hfv.nonempty_edge w
  have he := (hfv.isInvertibleEdge hw' e).map (classifiedFibration.proj F')
  have j : Nonempty (SSet.hoObj ((classifiedFibration.proj F').app _ (f.app _ v)) ≅
      SSet.hoObj ((classifiedFibration.proj F').app _ w)) :=
    ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class _).1 he)⟩
  have h₁ : (f ≫ classifiedFibration.proj F').app _ v = B :=
    (congrArg (fun φ : classifiedFibration F ⟶ _ => φ.app _ v) hf.1).trans hv
  rw [NatTrans.comp_app_apply] at h₁
  rw [h₁] at j
  rw [hw] at j
  exact j

/-- `GL₁` and the modules: the space `Ω^∞M` of a module is the space of maps from `A`. -/
theorem areNaturallyEquivalent_points {F} (hF : IsClassifiedBySpaces
    (altSlice.forget (SSet.const ((evalVertex C.modules.total (NFin.pt 0)).app _ C.base.1) :
      Δ[0] ⟶ C.modules.total)) F) : AreNaturallyEquivalent C.points F :=
  have := C.modules.isSymmetricMonoidal.isCoCartesianFibration.1
  have : C.modules.total.Quasicategory := inferInstance
  areNaturallyEquivalent_of_isClassifiedBySpaces C.isClassified_points hF

/-- The points of `Ω^∞M` are the maps of modules from `A` to `M`. -/
theorem nonempty_points_equiv (M : (underlying C.modules.proj : SSet.{w + 1}) _⦋0⦌) :
    Nonempty ((SSet.hoObj SSet.kanComplexNerve.point.{w} ⟶ SSet.hoObj (C.points.app _ M.1)) ≃
      (SSet.hoObj ((commutativeAlgebraForget C.modules.proj).app _ C.base) ⟶ SSet.hoObj M)) := by
  have := C.modules.isSymmetricMonoidal.isCoCartesianFibration.1
  have : C.modules.total.Quasicategory := inferInstance
  exact ComplementaryLemmas.ModulePoints.nonempty_equiv_points
    (b := (evalVertex C.modules.total (NFin.pt 0)).app _ C.base.1)
    (by
      rw [← algebraSection_app]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (isOperadMap_algebraSection C.modules.proj C.base).1 _) _)
    (e := ((NFin.fold 0).map (algebraSection C.modules.proj C.base)).ofEq
      (C.algebraSection_app _ _) (C.algebraSection_app _ _))
    ((FurtherNotions.exists_trivialAlgebra C.modules).choose_spec _) C.isClassified_points

/-- `Ω^∞B` with its multiplication is a commutative monoid in spaces. -/
theorem isSegalCommMonoid_algebraMonoid (B : C.algebras _⦋0⦌) : SSet.IsSegalCommMonoid
    (SSet.homOfVertex ((algebraMonoid C.modules.proj C.points).app _ B)) :=
  have := C.modules.isSymmetricMonoidal
  ComplementaryLemmas.isSegalCommMonoid_commutativeAlgebras C.isClassified_points
    (fun _ => ComposableArrows.ext₀ rfl) (fun _ _ => ComposableArrows.ext₁ rfl rfl
      (((Category.id_comp _).trans (Category.comp_id _)).symm)) B

/-- The functor `GL₁` is determined up to equivalence by being the invertible part of `Ω^∞`. -/
theorem nonempty_iso_units {U : C.functors _⦋0⦌} (j : SSet.Edge
    (((ihom C.algebras).map (SSet.commGroupObjects C.spaces).ι).app _ U)
    (SSet.diagramVertex (algebraMonoid C.modules.proj C.points)))
    (hj : ∀ B, IsUnits (j.map (SSet.evalAt _ B))) :
    Nonempty (SSet.hoObj C.units ≅ SSet.hoObj U) := by
  have hM (B : C.algebras _⦋0⦌) := (ComplementaryLemmas.SpecialFunctor.isSegalCommMonoid_iff _).1
    ((SSet.evalAt_app_diagramVertex (algebraMonoid C.modules.proj C.points) B).symm ▸
      C.isSegalCommMonoid_algebraMonoid B)
  exact ComplementaryLemmas.SpecialFunctor.nonempty_iso_unitsDiagram C.isSegalCommMonoid_algebraMonoid
    (fun B => (ComplementaryLemmas.SpecialFunctor.isUnits_iff_bijOn (hM B)).2 (C.isUnits_unitsInclusion B))
    fun B => (ComplementaryLemmas.SpecialFunctor.isUnits_iff_bijOn (hM B)).2 (hj B)

/-- The invertible points of a discrete commutative monoid are its invertible elements. -/
theorem nonempty_isInvertible_equiv_addUnits (A : Type w) [AddCommMonoid A] :
    Nonempty ({f : ComplementaryLemmas.homotopyType.obj ComplementaryLemmas.pointKan ⟶ _ //
      IsInvertible (ComplementaryLemmas.discreteGroup A) f} ≃ AddUnits A) := by
  obtain ⟨e, he⟩ := ComplementaryLemmas.SpecialFunctor.exists_equiv_points_discreteGroup A
  exact ⟨(e.subtypeEquiv fun a => (he a).symm).symm.trans
    (AddSubmonoid.addUnitsTypeEquivIsAddUnitAddSubmonoid (M := A)).toEquiv.symm⟩

/-- An object is a retract of the coproduct of one copy of itself. -/
theorem exists_retract_cofan {D : Type*} [Category* D] (X : D) : ∃ (n : ℕ)
    (F : Cofan fun _ : Fin n => X), Nonempty (IsColimit F) ∧ Nonempty (Retract X F.pt) :=
  ⟨1, Cofan.mk X fun _ => 𝟙 X, ⟨Cofan.IsColimit.mk _ (fun s => s.inj 0)
    (fun s j => by fin_cases j; exact Category.id_comp _)
    fun s m hm => (Category.id_comp m).symm.trans (hm 0)⟩, ⟨Retract.refl X⟩⟩

/-- `A` is finite flat over `A`. -/
theorem isFiniteFlat_base : C.IsFiniteFlat C.base :=
  exists_retract_cofan _

/-- Finite flatness is invariant under equivalence. -/
theorem isFiniteFlat_of_iso {B B' : C.algebras _⦋0⦌} (i : SSet.hoObj B ≅ SSet.hoObj B')
    (hB : C.IsFiniteFlat B) : C.IsFiniteFlat B' := by
  obtain ⟨n, F, hF, ⟨r⟩⟩ := hB
  let j := (SSet.hoFunctor.map (commutativeAlgebraForget C.modules.proj)).toFunctor.mapIso i
  exact ⟨n, F, hF, ⟨(Retract.ofIso j.symm).trans r⟩⟩

/-- The space `Map(A, B)` is contractible. -/
theorem isHomTerminal_mapping_base (B : C.algebras _⦋0⦌) :
    SSet.IsHomTerminal C.spaces (C.mapping.app _ (SSet.opObjEquiv.symm C.base, B)) :=
  (congrArg (fun b => SSet.IsHomTerminal C.spaces (C.mapping.app _ (_, b)))
    (SSet.InitialVertex.const_app_zero B (SSet.opObjEquiv.symm C.base))).mp
      ((isLeftExact_mapsInto C.isClassified_mapping B).isHomTerminal_app
        ((isHomInitial_iff_isHomTerminal_op _).1 C.isHomInitial_base))

/-- The functor corepresented by `A` is terminal. -/
theorem isHomTerminal_corepresented_base :
    SSet.IsHomTerminal ((ihom C.algebras).obj C.spaces) (C.corepresented C.base) :=
  (SSet.isHomTerminal_ihom_iff SSet.isHomTerminal_pt _).2 fun B => by
    rw [homOfVertex_corepresented]
    exact (congrArg (fun b => SSet.IsHomTerminal C.spaces (C.mapping.app _ (b, B)))
      (SSet.InitialVertex.const_app_zero _ B)).mpr (C.isHomTerminal_mapping_base B)

/-- `Ω^∞ ∘ G` as a functor. -/
theorem homOfVertex_omegaInfinityComp (G : C.functors _⦋0⦌) :
    SSet.homOfVertex (C.omegaInfinityComp G) = SSet.homOfVertex G ≫ C.omegaInfinity :=
  homOfVertex_map _ _

/-- A functor `G` with `Ω^∞ ∘ G ≃ Map(B, -)` for a finite flat algebra `B` is a finite flat group
scheme; for `B = A` it is the trivial one. -/
theorem isFiniteFlatGroupScheme_of_iso_base (G : C.functors _⦋0⦌)
    (e : SSet.hoObj (C.omegaInfinityComp G) ≅ SSet.hoObj (C.corepresented C.base)) :
    C.IsFiniteFlatGroupScheme G :=
  ⟨C.base, C.isFiniteFlat_base, ⟨e⟩⟩

/-- If `Ω^∞ ∘ G` is corepresented by an algebra that is not finite flat, then `G ∉ FF_A`. -/
theorem not_isFiniteFlatGroupScheme_of_iso (G : C.functors _⦋0⦌) (B : C.algebras _⦋0⦌)
    (hB : ¬ C.IsFiniteFlat B)
    (e : SSet.hoObj (C.omegaInfinityComp G) ≅ SSet.hoObj (C.corepresented B)) :
    ¬ C.IsFiniteFlatGroupScheme G := by
  rintro ⟨B', hB', ⟨e'⟩⟩
  obtain ⟨i⟩ := C.nonempty_iso_of_corepresented (e'.symm ≪≫ e)
  exact hB (C.isFiniteFlat_of_iso i hB')

/-- A finite flat group scheme is trivial over the zero algebra. -/
theorem isHomTerminal_omegaInfinity_app {G : C.functors _⦋0⦌} (hG : C.IsFiniteFlatGroupScheme G)
    {Z : C.algebras _⦋0⦌} (hZ : SSet.IsHomTerminal C.algebras Z) :
    SSet.IsHomTerminal C.spaces (C.omegaInfinity.app _ ((SSet.homOfVertex G).app _ Z)) := by
  obtain ⟨B, -, ⟨i⟩⟩ := hG
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i.symm
  have h := (C.isLeftExact_corepresented B).isHomTerminal_app hZ
  rw [← SSet.evalAt_app_eq_homOfVertex_app, ← isStronglyFinal_iff_isHomTerminal] at h
  have h' := isStronglyFinal_of_isInvertibleEdge h (he.map (SSet.evalAt C.spaces Z))
  rw [isStronglyFinal_iff_isHomTerminal, SSet.evalAt_app_eq_homOfVertex_app,
    homOfVertex_omegaInfinityComp] at h'
  exact h'

/-- The constant functor at a connective spectrum. -/
noncomputable def constantGroup (X : C.connective _⦋0⦌) : C.functors _⦋0⦌ :=
  SSet.diagramVertex (SSet.const X)

/-- The underlying spaces of a constant functor. -/
theorem homOfVertex_constantGroup (X : C.connective _⦋0⦌) :
    SSet.homOfVertex (C.omegaInfinityComp (C.constantGroup X)) =
      SSet.const (C.omegaInfinity.app _ X) := by
  rw [homOfVertex_omegaInfinityComp, constantGroup, SSet.homOfVertex_diagramVertex_eq,
    SSet.const_comp]

/-- The underlying space of a group in spaces is its value at `⟨1⟩`. -/
theorem omegaInfinity_app_diagramVertex {M : finPointed ⟶ C.spaces}
    (hM : SSet.diagramVertex M ∈ (SSet.commGroupObjects C.spaces).obj _) :
    C.omegaInfinity.app _ ⟨SSet.diagramVertex M, hM⟩ = M.app _ (SSet.finPointedVertex 1) :=
  SSet.evalAt_app_diagramVertex M (SSet.finPointedVertex 1)

/-- The trivial group in spaces. -/
noncomputable def zeroSpectrum : C.connective _⦋0⦌ :=
  ⟨SSet.diagramVertex (SSet.const SSet.kanComplexNerve.point), by
    refine (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).2 ?_
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact ComplementaryLemmas.isSegalCommGroup_of_isHomTerminal fun v =>
      (SSet.InitialVertex.const_app_zero SSet.kanComplexNerve.point v).symm ▸ SSet.isHomTerminal_pt⟩

/-- The trivial group scheme is a finite flat group scheme. -/
theorem isFiniteFlatGroupScheme_zero :
    C.IsFiniteFlatGroupScheme (C.constantGroup C.zeroSpectrum) := by
  have h₀ : C.omegaInfinity.app _ C.zeroSpectrum = SSet.kanComplexNerve.point :=
    (C.omegaInfinity_app_diagramVertex _).trans
      (SSet.InitialVertex.const_app_zero _ (SSet.finPointedVertex 1))
  have h : SSet.IsHomTerminal ((ihom C.algebras).obj C.spaces)
      (C.omegaInfinityComp (C.constantGroup C.zeroSpectrum)) :=
    (SSet.isHomTerminal_ihom_iff SSet.isHomTerminal_pt _).2 fun B => by
      rw [homOfVertex_constantGroup, SSet.InitialVertex.const_app_zero, h₀]
      exact SSet.isHomTerminal_pt
  obtain ⟨i⟩ := ComplementaryLemmas.nonempty_isTerminal_hoObj h
  obtain ⟨j⟩ := ComplementaryLemmas.nonempty_isTerminal_hoObj C.isHomTerminal_corepresented_base
  exact C.isFiniteFlatGroupScheme_of_iso_base _ (i.uniqueUpToIso j)

/-- The trivial group scheme is its own Cartier dual. -/
theorem isCartierDual_zero :
    C.IsCartierDual (C.constantGroup C.zeroSpectrum) (C.constantGroup C.zeroSpectrum) :=
  isCartierDual_self C (fun B m => by
    rw [constantGroup, SSet.homOfVertex_diagramVertex_eq, SSet.InitialVertex.const_app_zero,
      zeroSpectrum, SSet.homOfVertex_diagramVertex_eq, SSet.InitialVertex.const_app_zero,
      isStronglyFinal_iff_isHomTerminal]
    exact SSet.isHomTerminal_pt) C.isFiniteFlatGroupScheme_zero

/-- A constant functor at a nontrivial group is not a finite flat group scheme. -/
theorem not_isFiniteFlatGroupScheme_constantGroup {X : C.connective _⦋0⦌}
    (hX : ¬ SSet.IsHomTerminal C.spaces (C.omegaInfinity.app _ X)) :
    ¬ C.IsFiniteFlatGroupScheme (C.constantGroup X) := fun h => by
  obtain ⟨Z, hZ⟩ := C.exists_isHomTerminal_algebras
  have := C.isHomTerminal_omegaInfinity_app h hZ
  rw [constantGroup, SSet.homOfVertex_diagramVertex_eq, SSet.InitialVertex.const_app_zero] at this
  exact hX this

/-- An abelian group as a connective spectrum. -/
noncomputable def discreteSpectrum (A : Type w) [AddCommGroup A] : C.connective _⦋0⦌ :=
  ⟨SSet.diagramVertex (ComplementaryLemmas.discreteGroup A),
    (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).2
      ((SSet.homOfVertex_diagramVertex_eq _).symm ▸ ComplementaryLemmas.isSegalCommGroup_discreteGroup)⟩

/-- A discrete space with a contraction has one point. -/
theorem eq_of_homotopy_discrete {T : Type w}
    {x : ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{w}) _⦋0⦌}
    (H : SSet.Homotopy (SSet.const x) (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj T))) (a : T) :
    x = a := by
  let X : SSet.{w} := (Functor.const SimplexCategoryᵒᵖ).obj T
  let s : (X ⊗ Δ[1]) _⦋1⦌ := (a, SSet.yonedaEquiv (𝟙 Δ[1]))
  have h := (SSet.δ_naturality_apply H.h 1 s).trans (SSet.δ_naturality_apply H.h 0 s).symm
  have h₀ : (X ⊗ Δ[1]).δ 1 s = (SSet.ι₀ : X ⟶ _).app _ a :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have h₁ : (X ⊗ Δ[1]).δ 0 s = (SSet.ι₁ : X ⟶ _).app _ a :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  rw [h₀, h₁] at h
  exact ((SSet.InitialVertex.const_app_zero (X := X) x a).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ _) a).symm).trans
      (h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ _) a))

/-- The constant functor at a nontrivial abelian group is not a finite flat group scheme. -/
theorem not_isFiniteFlatGroupScheme_discreteSpectrum (A : Type w) [AddCommGroup A] [Nontrivial A] :
    ¬ C.IsFiniteFlatGroupScheme (C.constantGroup (C.discreteSpectrum A)) := by
  refine C.not_isFiniteFlatGroupScheme_constantGroup fun h => ?_
  have e : C.omegaInfinity.app _ (C.discreteSpectrum A) =
      (ComplementaryLemmas.discreteGroup A).app _ (SSet.finPointedVertex 1) :=
    C.omegaInfinity_app_diagramVertex _
  rw [e] at h
  obtain ⟨x, ⟨H⟩⟩ := (FoundationalLemmas.SigmaInfinity.isHomTerminal_iff_exists_contraction _).1 h
  obtain ⟨a, ha⟩ := exists_ne (α := Fin 1 → A) x
  exact ha (eq_of_homotopy_discrete (T := Fin 1 → A) H a).symm

/-- A Cartier pairing of `G` and `H` is an edge from `G ⊗ H` to `GL₁` (not the reverse).
Catalogue: ht-def-cartier-pairing. -/
theorem cartierPairing_src_tgt {G H : C.functors _⦋0⦌} (β : C.CartierPairing G H) :
    (biFunctors C).δ 1 β.edge = C.tensor.app _ (G, H) ∧
      (biFunctors C).δ 0 β.edge = (onSmash C).app _ C.units :=
  ⟨β.src_eq, β.tgt_eq⟩

/-- The value of a functor at an object, by the evaluation map. -/
theorem lift_const_ev {K X : SSet.{u}} (F : ((ihom K).obj X) _⦋0⦌) :
    lift (𝟙 K) (SSet.const F) ≫ (ihom.ev K).app X = SSet.homOfVertex F := by
  have h := SSet.homOfVertex_curry_app ((ihom.ev K).app X) F
  rw [← h, ← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry]
  rfl

/-- A functor of a pair of functors, at a pair. -/
theorem homOfVertex_curry_pair {K X Y Z : SSet.{u}} (g : X ⊗ Y ⟶ Z) (F : ((ihom K).obj X) _⦋0⦌)
    (F' : ((ihom K).obj Y) _⦋0⦌) :
    SSet.homOfVertex ((curry (lift (K ◁ fst _ _ ≫ (ihom.ev K).app X)
      (K ◁ snd _ _ ≫ (ihom.ev K).app Y) ≫ g)).app _ ((F, F') : (_ ⊗ _ : SSet.{u}) _⦋0⦌)) =
      lift (SSet.homOfVertex F) (SSet.homOfVertex F') ≫ g := by
  refine (SSet.homOfVertex_curry_app _ _).trans ?_
  rw [comp_lift_assoc, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, ← lift_const_ev F,
    ← lift_const_ev F']
  exact congrArg₂ (fun a b => lift (lift (𝟙 K) a ≫ (ihom.ev K).app X)
    (lift (𝟙 K) b ≫ (ihom.ev K).app Y) ≫ g) (SSet.const_comp _ _) (SSet.const_comp _ _)

/-- `G ⊗ H` is the pointwise smash product: as a functor it is `B ↦ G(B) ⊗ H(B)`.
Catalogue: ht-def-cartier-pairing. -/
theorem homOfVertex_tensor (G H : C.functors _⦋0⦌) :
    SSet.homOfVertex (C.tensor.app _ (G, H)) =
      lift (SSet.homOfVertex G) (SSet.homOfVertex H) ≫ C.smash :=
  homOfVertex_curry_pair C.smash G H

/-- The value of `X ⊗ Y` at `⟨m⟩`, `⟨n⟩` is `X⟨m⟩ × Y⟨n⟩`.
Catalogue: ht-def-cartier-pairing. -/
theorem homOfVertex_smash (X Y : C.connective _⦋0⦌) :
    SSet.homOfVertex (C.smash.app _ (X, Y)) =
      (SSet.homOfVertex X.1 ⊗ₘ SSet.homOfVertex Y.1) ≫ SpacesProduct.map :=
  ComplementaryLemmas.CartierDuality.homOfVertex_externalProduct SpacesProduct.map X.1 Y.1

/-- Every map `G ⊗ H → GL₁` in the homotopy category is the class of a Cartier pairing.
Catalogue: ht-def-cartier-pairing. -/
theorem exists_cartierPairing_homMk_eq {G H : C.functors _⦋0⦌}
    (f : SSet.hoObj (C.tensor.app _ (G, H)) ⟶ SSet.hoObj ((onSmash C).app _ C.units)) :
    ∃ β : C.CartierPairing G H, SSet.Truncated.HomotopyCategory.homMk β.toTruncated = f :=
  TwoCells.exists_homMk_eq f

/-- The last vertex `⦋0⦌ → ⦋1⦌` is the face map `δ 0`. -/
theorem const_last_eq_δ_zero :
    SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ (Fin.last _) = SimplexCategory.δ 0 := by
  ext i; fin_cases i; rfl

/-- The vertices of `Cart(G, H) = Hom^R(G ⊗ H, GL₁)` are exactly the Cartier pairings of `G` with
`H`, through their underlying edge.
Catalogue: ht-def-cartier-pairing. -/
noncomputable def cartierPairingSpaceVertexEquiv (G H : C.functors _⦋0⦌) :
    (C.cartierPairingSpace G H) _⦋0⦌ ≃ C.CartierPairing G H where
  toFun σ := SSet.Edge.mk σ.1
    (by
      have h : (biFunctors C).map (SimplexCategory.δ (Fin.last 1)).op σ.1 =
          (biFunctors C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (C.tensor.app _ (G, H)) := σ.2.2
      rwa [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply] at h)
    (by
      have h : (biFunctors C).map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ (Fin.last _)).op σ.1 =
          (onSmash C).app _ C.units := σ.2.1
      rwa [const_last_eq_δ_zero] at h)
  invFun β := ⟨β.edge, by
      change (biFunctors C).map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ (Fin.last _)).op β.edge =
        (onSmash C).app _ C.units
      rw [const_last_eq_δ_zero]
      exact β.tgt_eq, by
      change (biFunctors C).map (SimplexCategory.δ (Fin.last 1)).op β.edge =
        (biFunctors C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (C.tensor.app _ (G, H))
      rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
      exact β.src_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Cartier pairing attached to a vertex of `Cart(G, H)` has that vertex as its edge.
-/
theorem cartierPairingSpaceVertexEquiv_edge {G H : C.functors _⦋0⦌}
    (σ : (C.cartierPairingSpace G H) _⦋0⦌) :
    (C.cartierPairingSpaceVertexEquiv G H σ).edge = σ.1 :=
  rfl

/-- Objects with universal arrows from the same object, in the opposite infinity-category, are
equivalent. -/
theorem nonempty_iso_of_isUniversalArrow_op {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    {F : D ⟶ E} {x : E _⦋0⦌} {d d' : D _⦋0⦌} {e : SSet.Edge (F.app _ d) x}
    {e' : SSet.Edge (F.app _ d') x}
    (he : IsUniversalArrow (d := SSet.opObjEquiv.symm d) (SSet.opFunctor.map F) (opEdge e))
    (he' : IsUniversalArrow (d := SSet.opObjEquiv.symm d') (SSet.opFunctor.map F) (opEdge e')) :
    Nonempty (SSet.hoObj d ≅ SSet.hoObj d') := by
  have : D.op.Quasicategory := SSet.JoyalHorn.quasicategory_op
  have : E.op.Quasicategory := SSet.JoyalHorn.quasicategory_op
  obtain ⟨g, hg⟩ := he'.exists_isInvertibleEdge he
  obtain ⟨f, rfl⟩ := exists_opEdge_eq g
  exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class f).1
    ((isInvertibleEdge_opEdge_iff f).1 hg))⟩

instance : (C.connective : SSet.{w + 1}).Quasicategory :=
  quasicategory_fullSubcomplex {F | SSet.IsSegalCommGroup (SSet.homOfVertex F)}

instance : (C.finiteFlatGroupSchemes : SSet.{w + 1}).Quasicategory :=
  quasicategory_fullSubcomplex {G | C.IsFiniteFlatGroupScheme G}

/-- Two group schemes with left universal Cartier pairings with `G` are equivalent. -/
theorem nonempty_iso_of_isLeftUniversal {G H H' : C.functors _⦋0⦌} {β : C.CartierPairing G H}
    {β' : C.CartierPairing G H'} (h : C.IsLeftUniversal β) (h' : C.IsLeftUniversal β') :
    Nonempty (SSet.hoObj H ≅ SSet.hoObj H') := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrow_op h h'
  exact ⟨(SSet.hoFunctor.map C.finiteFlatGroupSchemes.ι).toFunctor.mapIso i⟩

/-- Two group schemes with right universal Cartier pairings with `H` are equivalent. -/
theorem nonempty_iso_of_isRightUniversal {G G' H : C.functors _⦋0⦌} {β : C.CartierPairing G H}
    {β' : C.CartierPairing G' H} (h : C.IsRightUniversal β) (h' : C.IsRightUniversal β') :
    Nonempty (SSet.hoObj G ≅ SSet.hoObj G') := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrow_op h h'
  exact ⟨(SSet.hoFunctor.map C.finiteFlatGroupSchemes.ι).toFunctor.mapIso i⟩

/-- The Cartier dual is unique up to equivalence. -/
theorem nonempty_iso_of_isCartierDual {G H H' : C.functors _⦋0⦌} (h : C.IsCartierDual G H)
    (h' : C.IsCartierDual G H') : Nonempty (SSet.hoObj H ≅ SSet.hoObj H') :=
  let ⟨_, _, _, h⟩ := h
  let ⟨_, _, _, h'⟩ := h'
  C.nonempty_iso_of_isLeftUniversal h h'

end AlgebraicGeometry.Spectral.AlgebrasOver

namespace DerivedCategory.PFiniteSanity

open CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

/-- The complex `A[0]`, the abelian group `A` concentrated in degree `0`. -/
noncomputable abbrev single0 (A : AddCommGrpCat.{0}) : CochainComplex AddCommGrpCat.{0} ℤ :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj A

/-- The complex with `ℤ/p` in every degree and zero differentials, `⊕ₙ (ℤ/p)[n]`. -/
noncomputable def periodicZMod (p : ℕ) : CochainComplex AddCommGrpCat.{0} ℤ :=
  CochainComplex.of (fun _ ↦ AddCommGrpCat.of (ZMod p)) (fun _ ↦ 0) (fun _ ↦ zero_comp)

/-- `p`-finiteness of `Q(K)` read off the cohomology of the complex `K`. -/
theorem isPFinite_Q_obj_iff (p : ℕ) (K : CochainComplex AddCommGrpCat.{0} ℤ) :
    IsPFinite p (Q.obj K) ↔
      (∀ m : ℤ, Finite (K.homology (-m)) ∧ ∃ k : ℕ, Nat.card (K.homology (-m)) = p ^ k) ∧
        ∃ N : ℕ, ∀ m : ℤ, (N : ℤ) < |m| → Subsingleton (K.homology m) := by
  have e : ∀ n, (homologyFunctor AddCommGrpCat.{0} n).obj (Q.obj K) ≃ K.homology n := fun n ↦
    ((homologyFunctorFactors AddCommGrpCat.{0} n).app K).addCommGroupIsoToAddEquiv.toEquiv
  unfold IsPFinite
  refine and_congr (forall_congr' fun m ↦ and_congr (e _).finite_iff ?_)
    (exists_congr fun N ↦ forall_congr' fun m ↦ imp_congr_right fun _ ↦ (e _).subsingleton_congr)
  rw [Nat.card_congr (e _)]

/-- `A[0]` is `p`-finite iff `A` is a finite group of order a power of `p`. -/
theorem isPFinite_single_iff (p : ℕ) (A : AddCommGrpCat.{0}) :
    IsPFinite p (Q.obj (single0 A)) ↔ Finite A ∧ ∃ k : ℕ, Nat.card A = p ^ k := by
  rw [isPFinite_Q_obj_iff]
  have hz : ∀ m : ℤ, m ≠ 0 → Subsingleton ((single0 A).homology m) := fun m hm ↦
    AddCommGrpCat.isZero_iff_subsingleton.1
      (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hm)
  have eA : (single0 A).homology 0 ≃ A :=
    (HomologicalComplex.singleObjHomologySelfIso _ _ _).addCommGroupIsoToAddEquiv.toEquiv
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨h1, k, hk⟩ := h 0
    exact ⟨eA.finite_iff.1 h1, k, (Nat.card_congr eA).symm.trans hk⟩
  · rintro ⟨hA, k, hk⟩
    refine ⟨fun m ↦ ?_, 0, fun m hm ↦
      hz m (by simpa only [ne_eq, CharP.cast_eq_zero, abs_pos] using hm)⟩
    by_cases hm : m = 0
    · subst hm
      exact ⟨eA.finite_iff.2 hA, k, (Nat.card_congr eA).trans hk⟩
    · have := hz (-m) (neg_ne_zero.2 hm)
      exact ⟨Finite.of_subsingleton, 0, by rw [pow_zero]; exact Nat.card_of_subsingleton 0⟩

/-- `H(ℤ/p^t)`, concentrated in degree `0`, is `p`-finite.
Catalogue: ht-def-p-finite-z-module-spectra. -/
theorem isPFinite_single_zmod_pow (p t : ℕ) [Fact p.Prime] :
    IsPFinite p (Q.obj (single0 (AddCommGrpCat.of (ZMod (p ^ t))))) := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact (isPFinite_single_iff _ _).2
    ⟨(inferInstance : Finite (ZMod (p ^ t))), t, Nat.card_zmod _⟩

/-- Test (non-instance): `Hℤ` is not `p`-finite, since `π₀ = ℤ` is infinite.
Catalogue: ht-def-p-finite-z-module-spectra. -/
theorem not_isPFinite_single_int (p : ℕ) :
    ¬ IsPFinite p (Q.obj (single0 (AddCommGrpCat.of ℤ))) := by
  rw [isPFinite_single_iff]
  rintro ⟨h, -⟩
  have : Finite ℤ := h
  exact not_finite ℤ

/-- Non-instance: for primes `q ≠ p`, `H(ℤ/q)` is finite but not `p`-finite.
Catalogue: ht-def-p-finite-z-module-spectra. -/
theorem not_isPFinite_single_zmod_of_ne (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ¬ IsPFinite p (Q.obj (single0 (AddCommGrpCat.of (ZMod q)))) := by
  rw [isPFinite_single_iff]
  rintro ⟨-, k, hk⟩
  have hk : q = p ^ k := (Nat.card_zmod q).symm.trans hk
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  rcases k with _ | k
  · exact hq.one_lt.ne' (by simpa only [pow_zero] using hk)
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 ⟨p ^ k, by rw [hk, pow_succ, mul_comm]⟩)

/-- Non-instance: `⊕ₙ (ℤ/p)[n]` has finite `p`-groups as homotopy groups but is unbounded, so it is
not `p`-finite.
Catalogue: ht-def-p-finite-z-module-spectra. -/
theorem not_isPFinite_periodicZMod (p : ℕ) [Fact p.Prime] :
    ¬ IsPFinite p (Q.obj (periodicZMod p)) := by
  rw [isPFinite_Q_obj_iff]
  rintro ⟨-, N, hN⟩
  have hd : ∀ i j : ℤ, (periodicZMod p).d i j = 0 := fun i j ↦ by
    change CochainComplex.of.d (fun _ : ℤ ↦ AddCommGrpCat.of (ZMod p)) (fun _ ↦ 0) i j = 0
    unfold CochainComplex.of.d
    split_ifs <;> simp only [eqToHom_refl, Category.comp_id]
  have e : (periodicZMod p).X (N + 1) ≅ (periodicZMod p).homology (N + 1) :=
    ((periodicZMod p).iCyclesIso (N + 1) (N + 1 + 1) (CochainComplex.next ℤ _) (hd _ _)).symm ≪≫
      (periodicZMod p).isoHomologyπ (N + 1 - 1) (N + 1) (CochainComplex.prev ℤ _) (hd _ _)
  have := hN (N + 1) (lt_of_lt_of_le (lt_add_one _) (le_abs_self _))
  have : Subsingleton (ZMod p) := e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  exact not_subsingleton (ZMod p) ‹_›

end DerivedCategory.PFiniteSanity

namespace Padic.QuotPadicInt

/-- For `q` prime to `p`, multiplication by `q` on `ℚ_p/ℤ_p` is injective. -/
theorem eq_zero_of_nsmul_eq_zero (p q : ℕ) [Fact p.Prime] (hq : p.Coprime q)
    (x : Padic.QuotPadicInt p) (h : q • x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, Subring.mem_toAddSubgroup,
    PadicInt.mem_subring_iff, nsmul_eq_mul, norm_mul, Padic.norm_natCast_eq_one_iff.2 hq,
    one_mul] at h
  rwa [QuotientAddGroup.eq_zero_iff, Subring.mem_toAddSubgroup, PadicInt.mem_subring_iff]

/-- `ℚ_p/ℤ_p` has a nonzero element killed by `p`, the class of `1/p`. -/
theorem exists_ne_zero_zsmul_eq_zero (p : ℕ) [Fact p.Prime] :
    ∃ x : Padic.QuotPadicInt p, x ≠ 0 ∧ (p : ℤ) • x = 0 := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine ⟨QuotientAddGroup.mk (p : ℚ_[p])⁻¹, fun h ↦ ?_, ?_⟩
  · rw [QuotientAddGroup.eq_zero_iff, Subring.mem_toAddSubgroup, PadicInt.mem_subring_iff,
      norm_inv, Padic.norm_p, inv_inv] at h
    exact absurd h (not_le.2 (Nat.one_lt_cast.2 hp.one_lt))
  · rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, zsmul_eq_mul, Int.cast_natCast,
      mul_inv_cancel₀ hp0]
    exact (PadicInt.subring p).one_mem

/-- Multiplication by `p` is onto `ℚ_p/ℤ_p`. -/
theorem exists_zsmul_eq (p : ℕ) [Fact p.Prime] (x : Padic.QuotPadicInt p) :
    ∃ y : Padic.QuotPadicInt p, (p : ℤ) • y = x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨QuotientAddGroup.mk (z / p), ?_⟩
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hp0]

/-- `k ↦ k/p`, the map `ℤ/p → ℚ_p/ℤ_p` onto the `p`-torsion. -/
noncomputable def ofZModInvP (p : ℕ) [Fact p.Prime] : ZMod p →+ Padic.QuotPadicInt p :=
  ZMod.lift p ⟨zmultiplesHom _ (QuotientAddGroup.mk (p : ℚ_[p])⁻¹), by
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [zmultiplesHom_apply, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
      zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hp0]
    exact (PadicInt.subring p).one_mem⟩

/-- `ofZModInvP p n` is the class of `n/p`. -/
theorem ofZModInvP_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ofZModInvP p n = QuotientAddGroup.mk ((n : ℚ_[p]) * (p : ℚ_[p])⁻¹) := by
  rw [← Int.cast_natCast, ofZModInvP, ZMod.lift_coe, zmultiplesHom_apply,
    ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast]

/-- `ofZModInvP p` is injective. -/
theorem ofZModInvP_injective (p : ℕ) [Fact p.Prime] : Function.Injective (ofZModInvP p) := by
  have hp : p.Prime := Fact.out
  refine (injective_iff_map_eq_zero _).2 fun k hk ↦ ?_
  rw [← ZMod.natCast_zmod_val k, ofZModInvP_natCast, QuotientAddGroup.eq_zero_iff,
    Subring.mem_toAddSubgroup, PadicInt.mem_subring_iff, norm_mul, norm_inv, Padic.norm_p,
    inv_inv] at hk
  rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
  refine (Nat.coprime_or_dvd_of_prime hp k.val).resolve_left fun hc ↦ ?_
  rw [Padic.norm_natCast_eq_one_iff.2 hc, one_mul] at hk
  exact absurd hk (not_le.2 (Nat.one_lt_cast.2 hp.one_lt))

/-- Every element of `ℚ_p/ℤ_p` killed by `p` is `k/p` for some `k : ℤ/p`. -/
theorem exists_ofZModInvP_eq (p : ℕ) [Fact p.Prime] (x : Padic.QuotPadicInt p)
    (hx : (p : ℤ) • x = 0) : ∃ k : ZMod p, ofZModInvP p k = x := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, Subring.mem_toAddSubgroup,
    PadicInt.mem_subring_iff, zsmul_eq_mul, Int.cast_natCast] at hx
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = p * y := ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range z
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
  obtain ⟨w, hw⟩ := hn
  have hw' : (p : ℚ_[p]) * y - n = p * w := by
    rw [← hz, ← PadicInt.coe_natCast, ← PadicInt.coe_sub, hw, PadicInt.coe_mul,
      PadicInt.coe_natCast]
  refine ⟨n, ?_⟩
  rw [ofZModInvP_natCast, QuotientAddGroup.eq, Subring.mem_toAddSubgroup,
    PadicInt.mem_subring_iff]
  have : -((n : ℚ_[p]) * (p : ℚ_[p])⁻¹) + y = w := by
    rw [← mul_right_inj' hp0, mul_add, ← hw', mul_neg, mul_comm (n : ℚ_[p]), ← mul_assoc,
      mul_inv_cancel₀ hp0, one_mul]
    ring
  rw [this]
  exact w.norm_le_one

/-- `k ↦ (a ↦ (k a)/p)`, an isomorphism `ℤ/p ≅ Hom(ℤ/p, ℚ_p/ℤ_p)`. -/
noncomputable def homZModEquiv (p : ℕ) [Fact p.Prime] :
    ZMod p ≃+ (ZMod p →+ Padic.QuotPadicInt p) :=
  AddEquiv.ofBijective ((AddMonoidHom.compHom (ofZModInvP p)).comp AddMonoidHom.mul) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun k hk ↦ ofZModInvP_injective p ?_, fun f ↦ ?_⟩
    · simpa only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.compHom_apply_apply,
        AddMonoidHom.mul_apply, mul_one, AddMonoidHom.zero_apply, map_zero] using
        DFunLike.congr_fun hk 1
    · have h1 : (p : ℤ) • f 1 = 0 := by
        rw [← map_zsmul, zsmul_one, Int.cast_natCast, ZMod.natCast_self, map_zero]
      obtain ⟨k, hk⟩ := exists_ofZModInvP_eq p (f 1) h1
      refine ⟨k, AddMonoidHom.ext fun a ↦ ?_⟩
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
      have hm : (m : ZMod p) = m • (1 : ZMod p) := (zsmul_one m).symm
      change ofZModInvP p (k * m) = f m
      rw [hm, mul_smul_comm, mul_one, map_zsmul, map_zsmul, hk]

end Padic.QuotPadicInt

namespace CochainComplex.PontryaginDualSanity

open CategoryTheory Limits

open DerivedCategory.PFiniteSanity in
/-- `(ℤ/p)* = Hom(ℤ/p, ℚ_p/ℤ_p)` is nonzero in degree `0`.
Catalogue: ht-def-pontryagin-dual. -/
theorem exists_ne_zero_pontryaginDual_single_zmod (p : ℕ) [Fact p.Prime] :
    ∃ f : (pontryaginDual p (single0 (AddCommGrpCat.of (ZMod p)))).X 0, f ≠ 0 := by
  obtain ⟨x, hx0, hpx⟩ := Padic.QuotPadicInt.exists_ne_zero_zsmul_eq_zero p
  let g : ZMod p →+ Padic.QuotPadicInt p := ZMod.lift p ⟨zmultiplesHom _ x,
    by simpa only [zmultiplesHom_apply, natCast_zsmul] using hpx⟩
  have hg : g ((1 : ℤ) : ZMod p) = x := by
    change ZMod.lift p _ ((1 : ℤ) : ZMod p) = x
    rw [ZMod.lift_coe]
    simp only [zmultiplesHom_apply, one_smul]
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (AddCommGrpCat.of (ZMod p))
  refine ⟨s.hom ≫ AddCommGrpCat.ofHom g, fun h ↦ hx0 ?_⟩
  have h' : (s.inv ≫ s.hom ≫ AddCommGrpCat.ofHom g).hom ((1 : ℤ) : ZMod p) =
      (s.inv ≫ (0 : (single0 (AddCommGrpCat.of (ZMod p))).X 0 ⟶ _)).hom ((1 : ℤ) : ZMod p) := by
    rw [h]; rfl
  rw [← hg]
  simpa only [Int.cast_one, Iso.inv_hom_id_assoc, ConcreteCategory.hom_ofHom, comp_zero,
    AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using h'

open DerivedCategory.PFiniteSanity in
/-- `(ℤ/p)* = Hom(ℤ/p, ℚ_p/ℤ_p) ≅ ℤ/p`, the classical Pontryagin dual of `ℤ/p`.
Catalogue: ht-def-pontryagin-dual. -/
theorem nonempty_pontryaginDual_single_zmod_iso (p : ℕ) [Fact p.Prime] :
    Nonempty ((pontryaginDual p (single0 (AddCommGrpCat.of (ZMod p)))).X 0 ≅
      AddCommGrpCat.of (ZMod p)) := by
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (AddCommGrpCat.of (ZMod p))
  let e : ((single0 (AddCommGrpCat.of (ZMod p))).X 0 ⟶
      AddCommGrpCat.of (Padic.QuotPadicInt p)) ≃+ ZMod p :=
    ({ toFun f := s.inv ≫ f
       invFun g := s.hom ≫ g
       left_inv f := s.hom_inv_id_assoc f
       right_inv g := s.inv_hom_id_assoc g
       map_add' f g := Preadditive.comp_add _ _ _ _ _ _ } :
      _ ≃+ (AddCommGrpCat.of (ZMod p) ⟶ AddCommGrpCat.of (Padic.QuotPadicInt p))).trans
      (AddCommGrpCat.homAddEquiv.trans (Padic.QuotPadicInt.homZModEquiv p).symm)
  exact ⟨e.toAddCommGrpIso⟩

open DerivedCategory.PFiniteSanity in
/-- For a prime `q ≠ p`, `Hom(ℤ/q, ℚ_p/ℤ_p) = 0`: the target is `ℚ_p/ℤ_p`, not `ℚ/ℤ`.
Catalogue: ht-def-pontryagin-dual. -/
theorem subsingleton_pontryaginDual_single_zmod_of_ne (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) :
    Subsingleton ((pontryaginDual p (single0 (AddCommGrpCat.of (ZMod q)))).X 0) := by
  have hcop : p.Coprime q := (Nat.coprime_primes Fact.out Fact.out).2 hpq
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (AddCommGrpCat.of (ZMod q))
  suffices h : ∀ f : (single0 (AddCommGrpCat.of (ZMod q))).X 0 ⟶
      AddCommGrpCat.of (Padic.QuotPadicInt p), f = 0 from ⟨fun f g ↦ (h f).trans (h g).symm⟩
  intro f
  have h0 : s.inv ≫ f = 0 := by
    ext b
    apply Padic.QuotPadicInt.eq_zero_of_nsmul_eq_zero p q hcop
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  rw [← Iso.hom_inv_id_assoc s f, h0, comp_zero]

/-- `ℤ` in every degree, with differential `p` out of odd degrees and `0` out of even
ones; a non-minimal representative of `⊕ₖ (ℤ/p)[2k]`. -/
noncomputable def oddMulP (p : ℕ) : CochainComplex AddCommGrpCat.{0} ℤ :=
  CochainComplex.of (fun _ ↦ AddCommGrpCat.of ℤ)
    (fun n ↦ if Odd n then AddCommGrpCat.ofHom (zmultiplesHom ℤ (p : ℤ)) else 0)
    (fun n ↦ by
      by_cases hn : Odd n
      · have h : ¬ Odd (n + 1) := by rw [odd_add_one, Int.not_even_iff_odd]; exact hn
        rw [if_neg h, comp_zero]
      · rw [if_neg hn, zero_comp])

/-- The differential is `f ↦ d ≫ f`: `H¹` of the dual of `oddMulP p` vanishes, since
`d⁰ = Hom(p, ℚ_p/ℤ_p)` is multiplication by `p`, which is onto `ℚ_p/ℤ_p`. With the zero
differential `H¹` would be `ℚ_p/ℤ_p ≠ 0`.
Catalogue: ht-def-pontryagin-dual. -/
theorem subsingleton_homology_one_pontryaginDual_oddMulP (p : ℕ) [Fact p.Prime] :
    Subsingleton ((pontryaginDual p (oddMulP p)).homology 1) := by
  refine AddCommGrpCat.isZero_iff_subsingleton.1 ?_
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 0 1 2 ((CochainComplex.prev ℤ 1).trans rfl)
      ((CochainComplex.next ℤ 1).trans rfl), ShortComplex.ab_exact_iff]
  intro (x : (oddMulP p).X (-1) ⟶ AddCommGrpCat.of (Padic.QuotPadicInt p)) _
  have hM : (oddMulP p).d (-(0 + 1)) (-0) = AddCommGrpCat.ofHom (zmultiplesHom ℤ (p : ℤ)) := by
    change CochainComplex.of.d (fun _ : ℤ ↦ AddCommGrpCat.of ℤ)
      (fun n ↦ if Odd n then AddCommGrpCat.ofHom (zmultiplesHom ℤ (p : ℤ)) else 0)
      (-1) (-1 + 1) = _
    rw [CochainComplex.of_d, if_pos ⟨-1, rfl⟩]
  have hd : (pontryaginDual p (oddMulP p)).d 0 (0 + 1) = AddCommGrpCat.ofHom
      (Preadditive.leftComp _ ((oddMulP p).d (-(0 + 1)) (-0))) :=
    CochainComplex.of_d
      (fun n ↦ AddCommGrpCat.of ((oddMulP p).X (-n) ⟶ AddCommGrpCat.of (Padic.QuotPadicInt p)))
      (fun n ↦ AddCommGrpCat.ofHom (Preadditive.leftComp _ ((oddMulP p).d (-(n + 1)) (-n)))) 0
  obtain ⟨y, hy⟩ := Padic.QuotPadicInt.exists_zsmul_eq p (x.hom (1 : ℤ))
  refine ⟨AddCommGrpCat.ofHom (zmultiplesHom _ y), ?_⟩
  change ((pontryaginDual p (oddMulP p)).d 0 (0 + 1)).hom _ = x
  rw [hd, hM]
  refine AddCommGrpCat.ext fun (k : ℤ) ↦ ?_
  change zmultiplesHom _ y (zmultiplesHom ℤ (p : ℤ) k) = x.hom k
  have : x.hom k = k • x.hom (1 : ℤ) :=
    AddMonoidHom.apply_int (β := Padic.QuotPadicInt p) x.hom k
  rw [this, ← hy, zmultiplesHom_apply, zmultiplesHom_apply, smul_eq_mul, mul_smul]

end CochainComplex.PontryaginDualSanity
