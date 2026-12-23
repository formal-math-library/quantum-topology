import Canon.FurtherTheorems.PerfectStacks.PerfectTransform
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Sanity
import Canon.DerivedGeometry.IntegralTransforms.Sanity
import Canon.InfinityCat.LeftModules
import Canon.Lemmas.FurtherTheory.BalancedTensorProduct.MonoidalFunctor
import Canon.FurtherTheorems.PerfectStacks.PerfectComplexes.Sanity
import Canon.Models.FurtherTheorems.PerfectStacks.NotLinear
import Canon.Models.FurtherTheorems.PerfectStacks.TransformPoint
import Canon.Models.FurtherTheorems.PerfectStacks.TransformUnique
import Canon.Models.FurtherTheorems.PerfectStacks.TransformValues

/-!
# Tests for integral transforms between perfect complexes

* `mem_perfFunctors_iff`: the objects of `Fun_Y(Perf(X), Perf(X'))` are the functors that are linear
  over the perfect complexes on `Y` and preserve finite colimits.  Among them are identities,
  composites and pullbacks along all maps over `Y`, `exists_pullback_mem_perfFunctors`.  They carry
  left modules over every algebra to such, `isLeftModule_comp`.  Constant maps are not among them,
  `const_notMem_perfFunctors`, nor are all exact functors that keep the acting complexes,
  `exists_exact_notMem_perfFunctors`.
* `existsUnique_isModuleInclusion`: the inclusion of perfect complexes in sheaves, with the actions
  of those on `Y`, exists uniquely.
* `areNaturallyEquivalent_formula`: a perfect transform sends `K` to `F ↦ q_* (p^* F ⊗ K)`, so the
  structure sheaf goes to `q_* K`, `nonempty_value_iso`; it is unique up to natural equivalence,
  `areNaturallyEquivalent_of_isPerfectTransform`.
* `isPerfectTransform_toPoint_iff`: over the point it is the transform of the product, formed with
  the strictly commutative square of its projections.
* `exists_transform`: on perfect stacks it exists if direct image keeps perfect complexes.
* `exists_transform_base`: from the base to every prestack over it the transform exists and is
  `F ↦ g^* F ⊗ K`.
* `exists_transform_toPoint`: to the point it is `F ↦ Γ(X, F ⊗ K)`, if global sections of perfect
  complexes are perfect.
* `not_isPerfectTransform_const_id`: the family constant at the identity is no transform.
-/

namespace FurtherTheorems.PerfectStacks.PerfectTransformSanity

universe u

open CategoryTheory Simplicial MonoidalCategory SSet Opposite InfinityCat DerivedGeometry
open DerivedGeometry.Prestack IntegralKernel IntegralKernel.IntegralTransformsSanity
open FurtherTheory.IntegralTransform (marked marked_ι underlyingFunctor)
open FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k] {X X' X'' Y : Prestack k} {f : X ⟶ Y} {g : X' ⟶ Y} {h : X'' ⟶ Y}

/-! ### Exact functors -/

/-- The objects are the exact linear functors: they are linear over the perfect complexes on `Y` and
preserve finite colimits of perfect complexes on `X`. -/
theorem mem_perfFunctors_iff (F : perfModule f ⟶ perfModule g) :
    homVertexEquiv _ _ F ∈ (perfFunctors f g).obj (op ⦋0⦌) ↔
      ∃ h : IsLinearFunctor (associativeMonoidal (perfProj Y)) (perfActing f) (perfActing g) F,
        SSet.IsRightExact h.underlying := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ : ∃ x : perfModule f ⟶ perfModule g,
        (∃ h : IsLinearFunctor (associativeMonoidal (perfProj Y)) (perfActing f) (perfActing g) x,
          ∀ K ∈ ({K | K.Finite} : Set SSet.{u + 1}), ∀ (d : K ⟶ perfUnderlying f)
            (c : (SSet.coconeSpace d) _⦋0⦌), SSet.IsColimitCocone c →
              SSet.MapsToColimit h.underlying c) ∧ x = F :=
      ⟨_, (vertex_mem_fullSubcomplex_iff _).1 h, Equiv.symm_apply_apply _ _⟩
    exact ⟨hx, fun K hK p c hc => hx' K hK p c hc⟩
  · intro ⟨h, h'⟩
    refine ⟨(LinearFunctorsSanity.vertex_mem_linearFunctors_iff F).2 h,
      (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact ⟨h, fun K hK p c hc => @h' K hK p c hc⟩

/-- The identity is exact and linear. -/
theorem id_mem_perfFunctors :
    homVertexEquiv _ _ (𝟙 (perfModule f)) ∈ (perfFunctors f f).obj (op ⦋0⦌) := by
  have h : IsLinearFunctor (associativeMonoidal (perfProj Y)) (perfActing f) (perfActing f)
      (𝟙 (perfModule f)) := ⟨Category.id_comp _, fun _ he => he⟩
  exact (mem_perfFunctors_iff _).2 ⟨h, (show h.underlying = 𝟙 _ from rfl) ▸
    SSet.isRightExact_id _⟩

/-- Exact linear functors compose. -/
theorem comp_mem_perfFunctors {F : perfModule f ⟶ perfModule g} {G : perfModule g ⟶ perfModule h}
    (hF : homVertexEquiv _ _ F ∈ (perfFunctors f g).obj (op ⦋0⦌))
    (hG : homVertexEquiv _ _ G ∈ (perfFunctors g h).obj (op ⦋0⦌)) :
    homVertexEquiv _ _ (F ≫ G) ∈ (perfFunctors f h).obj (op ⦋0⦌) := by
  obtain ⟨h, he⟩ := (mem_perfFunctors_iff F).1 hF
  obtain ⟨h', he'⟩ := (mem_perfFunctors_iff G).1 hG
  have key : SSet.IsRightExact (h.underlying ≫ h'.underlying) := fun K _ p c hc =>
    (he K p c hc).comp fun c' hc' => he' K _ c' hc'
  exact (mem_perfFunctors_iff _).2 ⟨h.comp h', h.underlying_comp h' ▸ key⟩

/-- **Pullback is exact and linear.**  Along any map `v : X ⟶ X'` over `Y` the pullback of perfect
complexes, with its action of the perfect complexes on `Y`, is an exact linear functor. -/
theorem exists_pullback_mem_perfFunctors (v : X ⟶ X') (hv : v ≫ g = f) :
    ∃ F, IsInducedModuleMap _ _ _ _ (perfMonoidalPullback v) F ∧
      homVertexEquiv _ _ F ∈ (perfFunctors g f).obj (op ⦋0⦌) := by
  subst hv
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hm := fun {Y Z : Prestack k} (e : Y ⟶ Z) => isMonoidalFunctor_qcMonoidalPullback hq e
  have hd := fun Y : Prestack k => (isDeltaMonoidal_qc Y).isCoCartesianFibration
  obtain ⟨F, hF⟩ := InducedModuleMapSanity.exists_isInducedModuleMap
    (g := perfMonoidalPullback g) (isMonoidalFunctor_perfMonoidalPullback v)
    (perfMonoidalPullback_comp v g).symm
  obtain ⟨F', hF'⟩ := InducedModuleMapSanity.exists_isInducedModuleMap
    (g := qcMonoidalPullback g) (hm v) (qcMonoidalPullback_comp v g).symm
  obtain ⟨S, hS⟩ := exists_isModuleInclusion g
  obtain ⟨R, hR⟩ := exists_isModuleInclusion (v ≫ g)
  have hl := InducedModuleMapSanity.isLinearFunctor_of_isInducedModuleMap (hd Y) (hd X')
    (hd X) (hm _) (hm _) (hm v) hF'
  refine ⟨F, hF, (mem_perfFunctors_iff F).2 (exists_isLinearFunctor_restricted hS hR hl ?_ ?_)⟩
  · have he := fun {Z : Prestack k} (e : Z ⟶ Y) =>
      FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero (isDeltaMonoidal_qc Y)
        (isDeltaMonoidal_qc Z) (qcMonoidalPullback_proj e)
    have hι : hl.underlying ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ F' := rfl
    have h : hl.underlying ≫ sheaf (v ≫ g) = sheaf g ≫ kernelPullback v := by
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, kernelPullback_ι,
        marked_ι, reassoc_of% marked_ι (qcMonoidalPullback_proj g),
        reassoc_of% hι, InducedModuleMapSanity.source_of_isInducedModuleMap hF']
    obtain ⟨_, _, -⟩ := id (he g)
    have hc := FurtherTheory.ModuleAlong.preservesSmallColimits_of_comp.{u} (he (v ≫ g))
      (F := hl.underlying) ((congrArg _ h).mpr (PresentableObj.preservesSmallColimits_comp
        (he g).preservesSmallColimits
          (IntegralTransformsSanity.preservesSmallColimits_kernelPullback v)))
    exact fun K _ p c h => hc K (fun _ => inferInstance) p c h
  · refine FurtherTheory.moduleMap_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hR.1, reassoc_of% hF.1, hF'.1, hS.1]
    · rw [Category.assoc, Category.assoc, hR.2, reassoc_of% hF.2, hF'.2, reassoc_of% hS.2,
        ← Functor.map_comp, ← Functor.map_comp, perfMonoidalPullback_inclusion]

/-- **Modules go to modules.**  An exact linear functor sends every left module in the perfect
complexes on `X`, over any algebra in those on `Y`, to a left module over that algebra in the
perfect complexes on `X'`. -/
theorem isLeftModule_comp {F : perfModule f ⟶ perfModule g}
    (hF : homVertexEquiv _ _ F ∈ (perfFunctors f g).obj (op ⦋0⦌))
    {μ : NDelta.{u + 1} 1 ⟶ perfModule f}
    (hμ : IsLeftModule (associativeMonoidal (perfProj Y)) (perfActing f) μ) :
    IsLeftModule (associativeMonoidal (perfProj Y)) (perfActing g) (μ ≫ F) ∧
      (μ ≫ F) ≫ perfActing g = μ ≫ perfActing f := by
  obtain ⟨⟨hp, hc⟩, -⟩ := (mem_perfFunctors_iff F).1 hF
  have h : (μ ≫ F) ≫ perfActing g = μ ≫ perfActing f := by rw [Category.assoc, hp]
  exact ⟨⟨h ▸ hμ.1, fun e he => hc _ (hμ.2 e he)⟩, h⟩

/-- A linear functor keeps the acting families of complexes on `Y`, so no constant map is one. -/
theorem const_notMem_perfFunctors (m : (perfModule g) _⦋0⦌) :
    homVertexEquiv (perfModule f) _ (SSet.const m) ∉ (perfFunctors f g).obj (op ⦋0⦌) := by
  intro h
  have := isSymmetricMonoidal_perfProj Y
  have := isSymmetricMonoidal_perfProj X
  obtain ⟨-, -, U, y, -⟩ := FurtherTheory.UnitValue.exists_unit
    (isDeltaMonoidal_associativeMonoidal (perfProj Y))
  have key : ∀ (n : ℕ) (a : (associativeMonoidalTotal (perfProj Y)) _⦋0⦌),
      (associativeMonoidal (perfProj Y)).app _ a = NDelta.pt (fun _ => ⦋n⦌) →
        (associativeMonoidal (perfProj Y)).app _ ((perfActing g).app _ m) =
          NDelta.pt (fun _ => ⦋n⦌) := fun n a ha => by
    obtain ⟨b, hb⟩ := FurtherTheory.IntegralKernel.exists_module_vertex
      (isDeltaMonoidal_associativeMonoidal (perfProj X)).isCoCartesianFibration
      (perfMonoidalPullback_proj f) a ha
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) b) ((mem_perfFunctors_iff _).1 h).1.1
    rw [← ha, ← hb]
    refine congrArg _ (Eq.trans ?_ e)
    exact congrArg _ (SSet.const_app_vertex m b).symm
  have e := (key 1 _ ((vertex_mem_fibre_iff _ _ _).1 (U.app _ y).2)).symm.trans
    (key 0 _ ((vertex_mem_fibre_iff _ _ _).1 y.2))
  exact absurd (congrArg SimplexCategory.len (congrFun (NDeltaSanity.pt_injective e) 0)) (by simp)

/-- **Linearity is a condition.**  Over a nonzero ring the perfect complexes on the point have an
endomorphism that keeps the acting complexes and is exact on the others, but is not linear. -/
theorem exists_exact_notMem_perfFunctors (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (F : perfModule (𝟙 (point k)) ⟶ perfModule (𝟙 (point k)))
      (h : F ≫ leftModuleOfFunctor.toAlgebra _ _ ≫ associativeMonoidal (perfProj (point k)) =
        leftModuleOfFunctor.toAlgebra _ _ ≫ associativeMonoidal (perfProj (point k))),
      F ≫ leftModuleOfFunctor.toAlgebra _ _ = leftModuleOfFunctor.toAlgebra _ _ ∧
      SSet.IsRightExact (fibreMap F h (NDelta.pt fun _ => ⦋0⦌)) ∧
      homVertexEquiv _ _ F ∉ (perfFunctors (𝟙 (point k)) (𝟙 (point k))).obj (op ⦋0⦌) := by
  obtain ⟨F, h, hF, hn⟩ := exists_exact_over_base_not_linear k
  exact ⟨F, _, h, hF, fun hl => hn ((mem_perfFunctors_iff F).1 hl).1⟩

/-! ### Transforms -/

/-- The inclusion of the perfect complexes on `X` in the sheaves, with the actions of those on `Y`,
exists and is unique. -/
theorem existsUnique_isModuleInclusion (f : X ⟶ Y) : ∃! S, IsModuleInclusion f S :=
  have ⟨S, hS⟩ := exists_isModuleInclusion f
  ⟨S, hS, fun _ h => isModuleInclusion_unique h hS⟩

/-- **Uniqueness.**  Two perfect transforms are naturally equivalent, and so are the transforms of
all sheaves from which they are restricted. -/
theorem areNaturallyEquivalent_of_isPerfectTransform {Φ Φ' Ψ Ψ'} (h : IsPerfectTransform f g Φ Ψ)
    (h' : IsPerfectTransform f g Φ' Ψ') :
    AreNaturallyEquivalent Φ Φ' ∧ AreNaturallyEquivalent Ψ Ψ' :=
  ⟨areNaturallyEquivalent_sheaves h h',
    PerfectStacks.areNaturallyEquivalent_of_isPerfectTransform h h'⟩

/-- **The formula.**  A perfect transform sends `K` to the functor `F ↦ q_* (p^* F ⊗ K)`, naturally
in the perfect complexes `F` and `K`, where `p` and `q` are the projections of the fibre product. -/
theorem areNaturallyEquivalent_formula {Φ Ψ} (h : IsPerfectTransform f g Φ Ψ)
    {P : sheaves (fibreProduct f g) ⊗ sheaves (fibreProduct f g) ⟶ sheaves (fibreProduct f g)}
    (hP : IsMonoidalProduct (associativeMonoidal (qcProj _)) P) {R}
    (hR : IsPushforward (fibreProduct.snd f g) R) :
    AreNaturallyEquivalent (perfForget Ψ ≫ perfSheaf g)
      (((perfSheaf f ≫ kernelPullback (fibreProduct.fst f g)) ⊗ₘ perfKernels f g) ≫ P ≫ R) := by
  obtain ⟨⟨Φ₀, T, hΦ₀, hT, hΦ⟩, S, S', hS, hS', hΨ⟩ := h
  have e := (areNaturallyEquivalent_sheaf_formula hΦ₀ hT hΦ hP hR).comp_left
    (underlyingInclusion hS ⊗ₘ perfKernels f g)
  have hu : perfForget Ψ ≫ underlyingInclusion hS' =
      (underlyingInclusion hS ⊗ₘ perfKernels f g) ≫ underlyingFunctor Φ := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    exact (perfForget_underlyingInclusion hS hS' hΨ).trans (congrArg (_ ≫ ·)
      ((congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
        (MonoidalClosed.uncurry_natural_left _ _)))
  rw [← underlyingInclusion_marked hS', reassoc_of% hu, ← underlyingInclusion_marked hS,
    Category.assoc]
  rw [tensorHom_comp_whiskerRight_assoc] at e
  exact e

/-- The sheaf `a` is a structure sheaf. -/
def IsStructureSheaf (a : (sheaves Y) _⦋0⦌) : Prop :=
  IsUnitVertex (qcProj Y) ((associativeUnderlying (qcProj Y)).app _ a).1

/-- Tensor products with the structure sheaf change nothing. -/
theorem IsStructureSheaf.nonempty_iso {P : sheaves Y ⊗ sheaves Y ⟶ sheaves Y}
    (hP : IsMonoidalProduct (associativeMonoidal (qcProj Y)) P) {a b : (sheaves Y) _⦋0⦌}
    (ha : IsStructureSheaf a) : Nonempty (hoObj (P.app _ (a, b)) ≅ hoObj b) := by
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcMonoidal Y)
  have := (qcMonoidal Y).isSymmetricMonoidal
  have := (isStableCategory_qc Y).quasicategory
  have := quasicategory_qc Y
  have := isIso_associativeUnderlying (qcProj Y)
  let U := associativeUnderlying (qcProj Y)
  have := Operators.isEquivalence_underlyingToColours (C := qcMonoidal Y)
  obtain ⟨e⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hP
      hT.isMonoidalProduct) (a, b)
  obtain ⟨i⟩ := Operators.nonempty_tensor_objColour_iso hT
    (CartesianMonoidalCategory.fst _ _ ≫ U) (CartesianMonoidalCategory.snd _ _ ≫ U) (a, b)
  obtain ⟨j⟩ := Operators.nonempty_objColour_iso_unit
    (ha.isUnitObject (qcMonoidal Y).isSymmetricMonoidal)
  exact ⟨e ≪≫ (hoFunctor.map (inv U)).toFunctor.mapIso
    ((Operators.underlyingToColours (qcMonoidal Y)).preimageIso
      (i.symm ≪≫ (j ⊗ᵢ Iso.refl _) ≪≫ λ_ _)) ≪≫
        eqToIso (congrArg hoObj (show (U ≫ inv U).app (op ⦋0⦌) b = b by simp))⟩

/-- Pullback of the structure sheaf is the structure sheaf. -/
theorem IsStructureSheaf.kernelPullback (f : X ⟶ Y) {a : (sheaves Y) _⦋0⦌}
    (ha : IsStructureSheaf a) : IsStructureSheaf ((kernelPullback f).app _ a) := by
  have h := IsUnitVertex.map (isSymMonFunctor_qcPullback
    (isCoCartesianFamily_simplicialModuleFamilyProj k) f) ha
  exact (congrArg (IsUnitVertex (qcProj X))
    (congrArg (fun φ => φ.app (op ⦋0⦌) a) (kernelPullback_qcPullback f))).mpr h

/-- **The value at the structure sheaf.**  The transform given by `K` sends the structure sheaf to
the direct image of `K`. -/
theorem nonempty_value_iso {Φ Ψ} (h : IsPerfectTransform f g Φ Ψ) {R}
    (hR : IsPushforward (fibreProduct.snd f g) R) {m : (perfUnderlying f) _⦋0⦌}
    (hm : IsStructureSheaf ((perfSheaf f).app _ m)) (K) :
    Nonempty (hoObj ((perfForget Ψ ≫ perfSheaf g).app _ (m, K)) ≅
      hoObj (R.app _ ((perfKernels f g).app _ K))) := by
  obtain ⟨P, hP⟩ := (isDeltaMonoidal_qc (Prestack.fibreProduct f g)).exists_isMonoidalProduct
  have := quasicategory_qc X'
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (areNaturallyEquivalent_formula h hP hR) (m, K)
  obtain ⟨j⟩ := (hm.kernelPullback (fibreProduct.fst f g)).nonempty_iso hP
    (b := (perfKernels f g).app _ K)
  exact ⟨i ≪≫ (hoFunctor.map R).toFunctor.mapIso j⟩

/-- **Over the point** perfect transforms are restrictions of the transform formed directly with the
strictly commutative square of the product and its projections. -/
theorem isPerfectTransform_toPoint_iff {Φ Ψ} : IsPerfectTransform (toPoint X) (toPoint X') Φ Ψ ↔
    IsIntegralTransform.{u} (associativeMonoidal (qcProj (point k)))
        (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X))
        (qcMonoidalPullback (toPoint X')) (qcMonoidalPullback (fibreProduct.fst _ (toPoint X')))
        (qcMonoidalPullback (fibreProduct.snd (toPoint X) _)) (qcMonoidalPullback_proj _) Φ ∧
      ∃ S R, IsModuleInclusion (toPoint X) S ∧ IsModuleInclusion (toPoint X') R ∧
        IsRestrictedFamily S R (perfKernels _ _ ≫ Φ) Ψ :=
  PerfectStacks.isPerfectTransform_toPoint_iff

/-! ### Existence -/

/-- The path replacement has as many perfect complexes as the prestack. -/
theorem hasPerfectGenerators_pathReplacement (g : X' ⟶ Y) (h : HasPerfectGenerators X') :
    HasPerfectGenerators (pathReplacement g) := by
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})
    NFin.{u + 1}
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  exact (DerivedGeometry.FurtherTheory.compactlyGenerated_iff_of_isEquivalence
    (C := qcMonoidal (pathReplacement g)) (D := qcMonoidal X')
    (isEquivalence_qcPullback_of_fibrewise _ (pathReplacement.isWeakEquivalence_fibre_incl g)).1
    (qcPullback_proj _)).2 h

/-- **Existence on perfect stacks.**  If `Y`, `X'` and the fibre product of `X` and `X'` over `Y`
are perfect stacks, or their sheaves are generated like those on one, and direct image from the
fibre product to `X'` keeps perfect complexes, then the perfect transform exists. -/
theorem exists_transform (hY : HasPerfectGenerators Y) (hX' : HasPerfectGenerators X')
    (hW : HasPerfectGenerators (Prestack.fibreProduct f g)) {R}
    (hR : IsPushforward (fibreProduct.snd f g) R)
    (h : ∀ F, IsPerfectSheaf F → IsPerfectSheaf (Y := X') (R.app _ F)) :
    ∃ Φ Ψ, IsPerfectTransform f g Φ Ψ :=
  have ⟨_, hΦ⟩ := FurtherTheory.SimplicialModules.exists_isKernelTransform f g hY
    (hasPerfectGenerators_pathReplacement g hX') hW
  exists_isPerfectTransform_of_isPushforward hΦ hR h

/-- Direct image from the path replacement is restriction to constant paths. -/
theorem exists_isPushforward_snd (g : X' ⟶ Y) : ∃ R, IsPushforward (fibreProduct.snd (𝟙 Y) g) R ∧
    AreNaturallyEquivalent R (kernelPullback (pathReplacement.incl g)) := by
  have hP := quasicategory_qc (pathReplacement g)
  have hU := quasicategory_qc X'
  let i : (⟨_, hP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hU⟩ :=
    ObjectProperty.homMk (IntegralKernel.kernelPullback (pathReplacement.incl g))
  let s : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hP⟩ :=
    ObjectProperty.homMk (IntegralKernel.kernelPullback (fibreProduct.snd (𝟙 Y) g))
  obtain ⟨G, ⟨adj⟩, hG⟩ := exists_rightAdjoint_square s (AdjunctionSanity.refl _) (ΦC := 𝟙 _)
    (ΦD := i) (isEquivalence_of_isIso (𝟙 _)) (FurtherTheory.isEquivalence_sheafPullback_incl g)
    (by
      have e : s.hom ≫ i.hom = 𝟙 _ := (kernelPullback_comp _ _).symm.trans
        ((congrArg _ (pathReplacement.incl_snd g)).trans kernelPullback_id)
      rw [e]
      exact areNaturallyEquivalent_refl _)
  exact ⟨G.hom, ⟨hP, hU, ⟨adj⟩⟩, hG⟩

/-- **Tensor products with a kernel.**  From the base to every prestack `g : X' ⟶ Y` over it the
transform exists.  The one given by `K` sends `F` to the tensor product of its pullback with `K`,
both taken on `X'`. -/
theorem exists_transform_base (g : X' ⟶ Y) : ∃ Φ Ψ, IsPerfectTransform (𝟙 Y) g Φ Ψ ∧
    ∀ T : sheaves X' ⊗ sheaves X' ⟶ sheaves X',
      IsMonoidalProduct (associativeMonoidal (qcProj X')) T →
        AreNaturallyEquivalent (perfForget Ψ ≫ perfSheaf g)
          (((perfSheaf (𝟙 Y) ≫ kernelPullback g) ⊗ₘ
            (perfKernels (𝟙 Y) g ≫ kernelPullback (pathReplacement.incl g))) ≫ T) := by
  obtain ⟨Φ₀, hΦ₀, -⟩ := IntegralTransformsSanity.exists_isKernelTransform g
  obtain ⟨R, hR, e⟩ := exists_isPushforward_snd g
  have := (isStableCategory_qc X').quasicategory
  have := quasicategory_qc X'
  obtain ⟨Φ, Ψ, h⟩ := exists_isPerfectTransform_of_isPushforward hΦ₀ hR fun F hF => by
    obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
      (e.comp_right (associativeUnderlying (qcProj X'))) F
    exact Operators.isDualisable_of_iso (C := qcMonoidal X') i (hF.kernelPullback _)
  refine ⟨Φ, Ψ, h, fun T hT => ?_⟩
  obtain ⟨P, hP⟩ := (isDeltaMonoidal_qc (pathReplacement g)).exists_isMonoidalProduct
  have hP' := FurtherTheory.areNaturallyEquivalent_tensor_map
    (isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
      (pathReplacement.incl g)) hP hT (kernelPullback_ι _)
  have key := (areNaturallyEquivalent_formula h hP hR).trans
    (((e.comp_left P).trans hP').comp_left _)
  have hg : kernelPullback (fibreProduct.fst (𝟙 Y) g) ≫ kernelPullback (pathReplacement.incl g) =
      kernelPullback g :=
    (kernelPullback_comp _ _).symm.trans (congrArg kernelPullback (pathReplacement.incl_proj g))
  rwa [tensorHom_comp_tensorHom_assoc, Category.assoc, hg] at key

/-- The product with the point is the other factor. -/
theorem isIso_fst_toPoint (X : Prestack k) :
    IsIso (fibreProduct.fst (toPoint X) (toPoint (point k))) :=
  ⟨fibreProduct.lift (𝟙 X) (toPoint X) (eq_of_toPoint _ _), FurtherTheory.fibreProduct_hom_ext_point
    (by rw [Category.assoc, fibreProduct.lift_fst]; simp) (eq_of_toPoint _ _),
    fibreProduct.lift_fst _ _ _⟩

/-- **Global sections.**  Let `X` be a perfect stack, or one with sheaves generated like those on
one, whose perfect complexes have perfect complexes `Γ` of global sections.  Then the transform from
`X` to the point exists, and the one given by `K` sends `F` to `Γ(X, F ⊗ K)`. -/
theorem exists_transform_toPoint (hX : HasPerfectGenerators X) {Γ}
    (hΓ : IsPushforward (toPoint X) Γ)
    (h : ∀ F, IsPerfectSheaf F → IsPerfectSheaf (Y := point k) (Γ.app _ F)) :
    ∃ Φ Ψ, IsPerfectTransform (toPoint X) (toPoint (point k)) Φ Ψ ∧
      ∀ T : sheaves X ⊗ sheaves X ⟶ sheaves X,
        IsMonoidalProduct (associativeMonoidal (qcProj X)) T →
          AreNaturallyEquivalent (perfForget Ψ ≫ perfSheaf (toPoint (point k)))
            ((perfSheaf (toPoint X) ⊗ₘ (perfKernels (toPoint X) (toPoint (point k)) ≫ kernelPullback
              (fibreProduct.lift (𝟙 X) (toPoint X) (eq_of_toPoint _ _)))) ≫ T ≫ Γ) := by
  have := isIso_fst_toPoint X
  let e := asIso (fibreProduct.fst (toPoint X) (toPoint (point k)))
  have hi : fibreProduct.lift (𝟙 X) (toPoint X) (eq_of_toPoint _ _) = e.inv :=
    (cancel_mono e.hom).1 ((fibreProduct.lift_fst _ _ _).trans e.inv_hom_id.symm)
  have he : kernelPullback (fibreProduct.fst (toPoint X) (toPoint (point k))) ≫
      kernelPullback e.inv = 𝟙 _ := by
    rw [← kernelPullback_comp]
    exact (congrArg kernelPullback e.inv_hom_id).trans kernelPullback_id
  have hR : IsPushforward (fibreProduct.snd (toPoint X) (toPoint (point k)))
      (kernelPullback e.inv ≫ Γ) := by
    have := isPushforward_comp (isPushforward_kernelPullback_inv e) hΓ
    rwa [eq_of_toPoint (e.hom ≫ toPoint X)] at this
  have hk := FurtherTheory.compactlyGenerated_qc_point k
  obtain ⟨Φ, Ψ, hΨ⟩ := exists_transform hk hk (hasPerfectGenerators_of_isIso e.hom hX) hR
    fun F hF => h _ (hF.kernelPullback e.inv)
  refine ⟨Φ, Ψ, hΨ, fun T hT => ?_⟩
  have h := areNaturallyEquivalent_formula hΨ (isMonoidalProduct_of_iso e hT) hR
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, he, Category.comp_id] at h
  erw [reassoc_of% he] at h
  rwa [hi]

/-! ### A family that is no transform -/

/-- Every perfect complex is the sheaf of an object of the module. -/
theorem exists_perfSheaf_iso (f : X ⟶ Y) {a : (sheaves X) _⦋0⦌} (ha : IsPerfectSheaf a) :
    ∃ m, Nonempty (hoObj ((perfSheaf f).app _ m) ≅ hoObj a) := by
  obtain ⟨S, hS⟩ := exists_isModuleInclusion f
  have := (isStableCategory_qc X).quasicategory
  obtain ⟨_, _, s, -, hs⟩ := FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero
    (isDeltaMonoidal_qc Y) (isDeltaMonoidal_qc X) (qcMonoidalPullback_proj f)
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hs a
  obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (hs.comp_right (associativeUnderlying (qcProj X))) a
  obtain ⟨m, hm⟩ := (exists_underlyingInclusion_iff hS).2
    (Operators.isDualisable_of_iso (C := qcMonoidal X) j ha)
  refine ⟨m, ⟨eqToIso (congrArg hoObj ?_) ≪≫ i⟩⟩
  rw [← underlyingInclusion_marked hS, NatTrans.comp_app_apply, hm]
  rfl

/-- Every perfect complex on the fibre product is a perfect kernel. -/
theorem exists_perfKernels_eq {a : (sheaves (Prestack.fibreProduct f g)) _⦋0⦌}
    (ha : IsPerfectSheaf a) : ∃ K, (perfKernels f g).app _ K = a := by
  obtain ⟨b, hb⟩ := isPerfectSheaf_iff.1 ha
  refine ⟨⟨b, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, Subtype.ext hb⟩
  rw [← perfInclusion_proj, NatTrans.comp_app_apply, hb]
  exact (vertex_mem_fibre_iff _ _ _).1 a.2

/-- The functors of the family that is constant at the identity are the identity. -/
theorem perfForget_const_id {T : SSet.{u + 1}} :
    perfForget (SSet.const (X := T) ⟨_, id_mem_perfFunctors (f := f)⟩) =
      CartesianMonoidalCategory.fst _ _ := by
  rw [← cancel_mono (Subcomplex.ι _), perfForget_ι]
  exact (congrArg (_ ≫ ·)
    (IntegralTransformSanity.uncurry_const_vertex _ id_mem_perfFunctors)).trans (by simp)

/-- The zero sheaf is a perfect complex. -/
theorem isDualisable_zero (Y : Prestack k) :
    IsDualisable (qcProj Y) (SimplicialModuleTuple.freeSheaf PEmpty.{u + 1} Y) :=
  (DerivedGeometry.FurtherTheory.isDualisable_iff_forall_isDualisable_qcValue Y _).2 fun y =>
    isDualisable_of_retract (nonempty_retract_qcValue y).some (isDualisable_qcValue_punit y)

/-- **Not every family is a transform.**  Over a nonzero ring the family on the point that sends
every kernel to the identity is none: it sends the zero kernel to a functor that is not zero. -/
theorem not_isPerfectTransform_const_id [Nontrivial k] (Φ) : ¬ IsPerfectTransform
    (toPoint (point k)) (toPoint (point k)) Φ (SSet.const ⟨_, id_mem_perfFunctors⟩) := fun h => by
  have := isIso_fst_toPoint (point k)
  let e := asIso (fibreProduct.fst (toPoint (point k)) (toPoint (point k)))
  have he : fibreProduct.snd (toPoint (point k)) (toPoint (point k)) = e.hom := eq_of_toPoint _ _
  obtain ⟨a, ha⟩ := FurtherTheory.IntegralKernel.exists_freeKernel PEmpty.{u + 1} (point k)
  obtain ⟨b, hb⟩ := FurtherTheory.IntegralKernel.exists_freeKernel PUnit.{u + 1} (point k)
  have ha' : IsPerfectSheaf a :=
    (congrArg (IsDualisable (qcProj (point k))) (Subtype.ext ha)).mpr (isDualisable_zero _)
  have hb' : IsStructureSheaf b := (congrArg (IsUnitVertex (qcProj (point k))) hb).mpr
    (SimplicialModuleTuple.isUnitVertex_freeSheaves _)
  obtain ⟨m, ⟨i⟩⟩ := exists_perfSheaf_iso (toPoint (point k))
    (mem_perfTensor_iff.1 (PerfectComplexesSanity.structureSheaf_mem hb'))
  have hm : IsStructureSheaf ((perfSheaf (toPoint (point k))).app _ m) :=
    FurtherTheory.IntegralKernel.isUnitVertex_of_iso i hb'
  obtain ⟨K, hK⟩ := exists_perfKernels_eq (ha'.kernelPullback e.hom)
  obtain ⟨j⟩ := nonempty_value_iso h (he ▸ isPushforward_kernelPullback_inv e) hm K
  rw [perfForget_const_id, hK, ← NatTrans.comp_app_apply, ← kernelPullback_comp, e.inv_hom_id,
    kernelPullback_id] at j
  exact FurtherTheory.IntegralKernel.not_isUnitVertex_zero_point (k := k)
    (ha ▸ FurtherTheory.IntegralKernel.isUnitVertex_of_iso j.symm hm)

/-! ### Functors that move the structure sheaf -/

/-- The perfect complex of the object `m` of the module is a structure sheaf. -/
def IsUnitObject {f : X ⟶ Y} (m : (perfModule f) _⦋0⦌) : Prop :=
  IsUnitVertex (qcProj X) ((leftModuleOfFunctor.source (associativeMonoidal (perfProj X))
    (perfMonoidalPullback f) ≫ Limits.pullback.fst _ _ ≫ (perfTensor X).ι).app _ m)

/-- It is one exactly when its sheaf is. -/
theorem isUnitObject_iff (m : (perfUnderlying f) _⦋0⦌) :
    IsUnitObject m.1 ↔ IsStructureSheaf ((perfSheaf f).app _ m) := by
  have h : Subcomplex.ι _ ≫ leftModuleOfFunctor.source (associativeMonoidal (perfProj X))
      (perfMonoidalPullback f) ≫ Limits.pullback.fst _ _ ≫ (perfTensor X).ι =
        perfSheaf f ≫ associativeUnderlying (qcProj X) ≫ Subcomplex.ι _ := by
    have hi : perfInclusion X ≫ Limits.pullback.fst _ _ =
        Limits.pullback.fst _ _ ≫ (perfTensor X).ι := Limits.pullback.lift_fst _ _ _
    have ha : associativeUnderlying (qcProj X) ≫ Subcomplex.ι _ =
        (deltaUnderlying 1 (associativeMonoidal (qcProj X))).ι ≫ Limits.pullback.fst _ _ :=
      Subcomplex.lift_ι _ _
    have hf : fibreMap (perfInclusion X) (perfInclusion_proj X) (NDelta.corolla 1) ≫
        Subcomplex.ι _ = Subcomplex.ι _ ≫ perfInclusion X := Subcomplex.lift_ι _ _
    rw [ha, perfSheaf, Category.assoc, reassoc_of% hf, hi,
      reassoc_of% marked_ι (perfMonoidalPullback_proj f)]
  exact iff_of_eq (congrArg (IsUnitVertex (qcProj X)) (congrArg (fun φ => φ.app (op ⦋0⦌) m) h))

/-- The values of the functor that a family sends to a given object. -/
theorem perfForget_app {T : SSet.{u + 1}} (Ψ : T ⟶ (perfFunctors f g : SSet.{u + 1}))
    (m : (perfUnderlying f) _⦋0⦌) (K : T _⦋0⦌) :
    ((perfForget Ψ).app _ (m, K)).1 = ((homVertexEquiv _ _).symm (Ψ.app _ K).1).app _ m.1 := by
  have hF : homVertexEquiv _ _ ((homVertexEquiv _ _).symm (Ψ.app _ K).1) ∈
      (perfFunctors f g).obj (op ⦋0⦌) := (Equiv.apply_symm_apply _ _) ▸ (Ψ.app _ K).2
  have h := IntegralTransformSanity.uncurry_const_vertex (T := Δ[0]) _ hF
  rw [show (⟨_, hF⟩ : (perfFunctors f g : SSet.{u + 1}) _⦋0⦌) = Ψ.app _ K from
    Subtype.ext (Equiv.apply_symm_apply _ _), ← const_comp, Category.assoc,
    MonoidalClosed.uncurry_natural_left] at h
  have h' := congrArg (fun φ => φ.app (op ⦋0⦌) (m.1, stdSimplex.obj₀Equiv.symm 0)) h
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (m, K)) (perfForget_ι Ψ)).trans (Eq.trans ?_ h')
  exact congrArg (fun y => (MonoidalClosed.uncurry (Ψ ≫ (perfFunctors f g).ι)).app (op ⦋0⦌)
    (m.1, y)) (InfinityCat.const_app_vertex (X := Δ[0]) K (stdSimplex.obj₀Equiv.symm 0)).symm

/-- **Exact linear functors need not keep the structure sheaf**: over a nonzero ring tensor products
with the zero complex do not. -/
theorem exists_mem_perfFunctors_not_isUnitObject [Nontrivial k] :
    ∃ (F : perfModule (𝟙 (point k)) ⟶ perfModule (𝟙 (point k)))
      (m : (perfModule (𝟙 (point k))) _⦋0⦌),
      homVertexEquiv _ _ F ∈ (perfFunctors (𝟙 (point k)) (𝟙 (point k))).obj (op ⦋0⦌) ∧
        IsUnitObject m ∧ ¬ IsUnitObject (F.app _ m) := by
  obtain ⟨Φ, Ψ, h, -⟩ := exists_transform_base (𝟙 (point k))
  obtain ⟨R, hR, e⟩ := exists_isPushforward_snd (𝟙 (point k))
  obtain ⟨a, ha⟩ := FurtherTheory.IntegralKernel.exists_freeKernel PEmpty.{u + 1} (point k)
  obtain ⟨b, hb⟩ := FurtherTheory.IntegralKernel.exists_freeKernel PUnit.{u + 1} (point k)
  have ha' : IsPerfectSheaf a :=
    (congrArg (IsDualisable (qcProj (point k))) (Subtype.ext ha)).mpr (isDualisable_zero _)
  have hb' : IsStructureSheaf b := (congrArg (IsUnitVertex (qcProj (point k))) hb).mpr
    (SimplicialModuleTuple.isUnitVertex_freeSheaves _)
  obtain ⟨m, ⟨i⟩⟩ := exists_perfSheaf_iso (𝟙 (point k))
    (mem_perfTensor_iff.1 (PerfectComplexesSanity.structureSheaf_mem hb'))
  have hm : IsStructureSheaf ((perfSheaf (𝟙 (point k))).app _ m) :=
    FurtherTheory.IntegralKernel.isUnitVertex_of_iso i hb'
  obtain ⟨K, hK⟩ := exists_perfKernels_eq
    (ha'.kernelPullback (fibreProduct.snd (𝟙 (point k)) (𝟙 (point k))))
  have := (isStableCategory_qc (point k)).quasicategory
  have := quasicategory_qc (point k)
  obtain ⟨j⟩ := nonempty_value_iso h hR hm K
  obtain ⟨l⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent e
    ((perfKernels (𝟙 (point k)) (𝟙 (point k))).app _ K)
  have hl : (kernelPullback (pathReplacement.incl (𝟙 (point k)))).app _
      ((perfKernels (𝟙 (point k)) (𝟙 (point k))).app _ K) = a := by
    rw [hK, ← NatTrans.comp_app_apply, ← kernelPullback_comp]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) a)
      ((congrArg kernelPullback (pathReplacement.incl_snd _)).trans kernelPullback_id)
  refine ⟨(homVertexEquiv _ _).symm (Ψ.app _ K).1, m.1, ?_, (isUnitObject_iff m).2 hm, fun h0 => ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact (Ψ.app _ K).2
  · rw [← perfForget_app, isUnitObject_iff] at h0
    exact FurtherTheory.IntegralKernel.not_isUnitVertex_zero_point (k := k)
      (ha ▸ FurtherTheory.IntegralKernel.isUnitVertex_of_iso
        (eqToIso (congrArg hoObj hl.symm) ≪≫ l.symm ≪≫ j.symm) h0)

end FurtherTheorems.PerfectStacks.PerfectTransformSanity
