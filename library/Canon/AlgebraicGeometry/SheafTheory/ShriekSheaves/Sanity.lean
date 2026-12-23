import Canon.AlgebraicGeometry.SheafTheory.ShriekSheaves
import Canon.DerivedGeometry.DGCategory.Continuous.Sanity
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaves.EndObjects
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaves.IsoSquares
import Canon.Lemmas.InfinityCat.ApexSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.ColimitTransformation
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.UnderNerve
import Canon.Lemmas.FurtherNotions.MathlibLinks.InfinityCatEquivalence
import Canon.Lemmas.FurtherNotions.ModuleUnit.ZeroTensor
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Tests for sheaves on schemes and prestacks of infinite type

* The sheaves on every scheme have all colimits, and theories that agree on the schemes of finite
  type agree on all schemes.  At the schemes of finite type nothing is asked.
* A theory in which the sheaves on every nonempty scheme are the complexes, and the empty scheme has
  no sheaves but zero.
* The sheaves on the prestack of an affine scheme are those on the scheme.
* Finite sheaves are stable under pullback, and on an affine scheme they are the pullbacks of finite
  sheaves on schemes of finite type.
* Isomorphisms have pushforwards, and pushforward along an embedding followed by pullback is the
  identity.  In a theory where only the empty scheme has sheaves other than zero, the map of the
  empty scheme to the point has no pushforward.
-/

namespace ComplementaryLemmas.SheafTheory.ShriekSheavesSanity

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open AlgebraicGeometry InfinityCat DerivedGeometry

variable {F k : Type u} [Field F] [Field k] (T T' : ShriekSheafTheory F k)

/-! ### Sheaves on schemes -/

/-- The DG category of sheaves on a scheme. -/
noncomputable abbrev onScheme (S : SchemesOp F) : (DGCatCont k) _⦋0⦌ :=
  T.functor.app _ ⟨nerveEquiv.symm S⟩

/-- **The sheaves on every scheme have all colimits**, also if the scheme is not of finite type. -/
theorem hasSmallColimits (S : SchemesOp F) : HasSmallColimits.{u}
    (CatInfty.obj (T.underlying.app _ ⟨nerveEquiv.symm S⟩)).obj := by
  obtain ⟨C, hC⟩ := DGCatContSanity.bijective_object.2 (onScheme T S)
  exact (congrArg (fun z => HasSmallColimits.{u}
    (CatInfty.obj ((DGCatCont.underlying k).app _ z)).obj) hC).mp C.hasSmallColimits

/-- **At a scheme of finite type nothing is asked**: the colimit is the category of sheaves that is
already given. -/
theorem isColimitCocone_of_finiteType
    (Φ : SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve (SchemesOp F)) ⟶ DGCatCont k)
    {S : SchemesOp F} (hS : finiteTypeSchemes F S) : IsColimitCocone
      (CatTransfer.uliftTransformation.{u + 2} (nerveCocone (finiteTypeQuotients S)) ≫ Φ)
      (Φ.app _ ⟨nerveEquiv.symm S⟩) := by
  have := DGCatContSanity.quasicategory (k := k)
  let S' : (finiteTypeSchemes F).FullSubcategory := ⟨S, hS⟩
  exact isColimitCocone_of_isTerminal (c := finiteTypeQuotients S)
    (CostructuredArrow.mkIdTerminal (S := (finiteTypeSchemes F).ι) (Y := S')) rfl rfl Φ

/-- **Theories that agree on the schemes of finite type agree on all schemes.** -/
theorem exists_isInvertibleEdge (h : AreNaturallyEquivalent
      (SSet.uliftFunctor.{u + 2, u + 1}.map (nerveMap (finiteTypeSchemes F).ι) ≫ T.functor)
      (SSet.uliftFunctor.{u + 2, u + 1}.map (nerveMap (finiteTypeSchemes F).ι) ≫ T'.functor))
    (S : SchemesOp F) : ∃ e : Edge (onScheme T S) (onScheme T' S), IsInvertibleEdge e := by
  have := DGCatContSanity.quasicategory (k := k)
  have hd (Φ : SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve (SchemesOp F)) ⟶ DGCatCont k) :
      ι₀ ≫ CatTransfer.uliftTransformation.{u + 2} (nerveCocone (finiteTypeQuotients S)) ≫ Φ =
        SSet.uliftFunctor.{u + 2, u + 1}.map
          (nerveMap (CostructuredArrow.proj (finiteTypeSchemes F).ι S)) ≫
            SSet.uliftFunctor.{u + 2, u + 1}.map (nerveMap (finiteTypeSchemes F).ι) ≫ Φ := by
    rw [← Category.assoc, CatTransfer.ι₀_uliftTransformation, ι₀_nerveCocone]
    rfl
  obtain ⟨W, hW₀, hW₁, hW⟩ := h.comp_left (SSet.uliftFunctor.{u + 2, u + 1}.map
    (nerveMap (CostructuredArrow.proj (finiteTypeSchemes F).ι S)))
  obtain ⟨H, hH₀, -, -, hH⟩ := (T'.isColimitCocone S).exists_of_isInvertibleTransformation hW
    ((hd _).trans hW₁.symm)
  exact (T.isColimitCocone S).exists_isInvertibleEdge hH
    ((hd _).trans (hW₀.symm.trans ((congrArg (ι₀ ≫ ·) hH₀.symm).trans (ι₀_comp_assoc _ _).symm)))

/-! ### Examples -/

/-- The point, as a scheme of finite type to which `S` maps. -/
noncomputable def point (S : SchemesOp F) : CostructuredArrow (finiteTypeSchemes F).ι S :=
  let pt : (finiteTypeSchemes F).FullSubcategory :=
    ⟨op (Over.mk (𝟙 _)), ⟨inferInstanceAs (LocallyOfFiniteType (𝟙 _)),
      inferInstanceAs (QuasiCompact (𝟙 _))⟩⟩
  CostructuredArrow.mk (Y := pt) (Over.mkIdTerminal.from S.unop).op

/-- Every scheme of finite type maps to the point. -/
noncomputable def isInitialPoint (S : SchemesOp F) : IsInitial (point S) :=
  IsInitial.ofUniqueHom (fun _ => CostructuredArrow.homMk
      (ObjectProperty.homMk (Over.mkIdTerminal.from _).op)
      (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _)))
    fun _ _ => CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _)))

open Classical in
/-- `1` for the empty scheme and `0` for the others. -/
noncomputable def emptiness (S : SchemesOp F) : Fin 2 :=
  if IsEmpty S.unop.left then 1 else 0

theorem emptiness_le {S S' : SchemesOp F} (f : S ⟶ S') : emptiness S ≤ emptiness S' := by
  unfold emptiness
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (Function.isEmpty f.unop.left.base)).elim
  · exact Fin.zero_le _
  · exact le_rfl

/-- The empty scheme is sent to `1` and the others to `0`. -/
noncomputable def toInterval :
    SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve (SchemesOp F)) ⟶ Δ[1] where
  app _ := ↾fun σ => stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i => emptiness (σ.down.obj i), fun _ _ h => emptiness_le (σ.down.map (homOfLE h))⟩)
  naturality _ _ _ := rfl

theorem toInterval_of_not_isEmpty {S : SchemesOp F} (hS : ¬ IsEmpty S.unop.left) :
    CatTransfer.uliftTransformation.{u + 2} (nerveCocone (finiteTypeQuotients S)) ≫ toInterval =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  have h (i : Fin 2) (U : CostructuredArrow (finiteTypeSchemes F).ι S) :
      emptiness ((transformationFunctor (finiteTypeQuotients S).ι).obj (i, U)) = 0 := by
    refine if_neg fun h => hS ?_
    fin_cases i
    · exact @Function.isEmpty _ _ h U.hom.unop.left.base
    · exact h
  ext ⟨⟨n⟩⟩ ⟨a, b⟩
  exact congrArg Fin.val (h _ _)

theorem toInterval_app {S : SchemesOp F} {i : Fin 2} (h : emptiness S = i) :
    (toInterval (F := F)).app (op ⦋0⦌) ⟨nerveEquiv.symm S⟩ = stdSimplex.obj₀Equiv.symm i :=
  SSet.stdSimplex.ext _ _ fun _ => h

variable {x y : (DGCatCont k) _⦋0⦌} (e : Edge x y)

/-- The theory given by a morphism of DG categories: the sheaves on the empty scheme are the objects
of its target, those on any other scheme the objects of its source. -/
noncomputable def ofEdge : ShriekSheafTheory F k where
  functor := toInterval ≫ SSet.yonedaEquiv.symm e.edge
  isColimitCocone S := by
    have := DGCatContSanity.quasicategory (k := k)
    by_cases h : IsEmpty S.unop.left
    · exact isColimitCocone_of_finiteType _ ⟨inferInstance, inferInstance⟩
    · rw [← Category.assoc, toInterval_of_not_isEmpty h]
      exact (congrArg₂ IsColimitCocone (const_comp _ _) ((NatTrans.comp_app_apply _ _ _ _).trans
        (congrArg _ (toInterval_app (if_neg h))))).mpr
          (isColimitCocone_const_of_isInitial (isInitialPoint S) _)

theorem onScheme_ofEdge (S : SchemesOp F) : (IsEmpty S.unop.left → onScheme (ofEdge e) S = y) ∧
    (¬ IsEmpty S.unop.left → onScheme (ofEdge e) S = x) :=
  ⟨fun h => (NatTrans.comp_app_apply _ _ _ _).trans ((congrArg _ (toInterval_app (if_pos h))).trans
      ((yonedaEquiv_symm_app_one _).trans e.tgt_eq)),
    fun h => (NatTrans.comp_app_apply _ _ _ _).trans ((congrArg _ (toInterval_app (if_neg h))).trans
      ((yonedaEquiv_symm_app_zero _).trans e.src_eq))⟩

/-- **There is a theory in which the sheaves on every nonempty scheme are the complexes, and the
empty scheme has no sheaves but zero.** -/
theorem exists_onScheme_eq [Algebra ℚ k] : ∃ T : ShriekSheafTheory F k, ∀ S,
    (IsEmpty S.unop.left → onScheme T S = DGCatContSanity.object (.zero k)) ∧
      (¬ IsEmpty S.unop.left → onScheme T S = DGCatContSanity.object (DGCatContSanity.vect k)) :=
  ⟨ofEdge (CocompleteDGCategory.isStronglyFinal_zero.nonempty_edge _).some, onScheme_ofEdge _⟩

/-! ### Sheaves on prestacks -/

/-- The prestack of an affine scheme. -/
noncomputable def affine (S : (affineSchemes F).FullSubcategoryᵒᵖ) : Prestack F :=
  ⟨Over.mk (nerveMap (Under.forget S)), leftFibrations_nerveMap_under S⟩

/-- The vertex of an initial object in the nerve of a category. -/
theorem leftAnodyne_const {C : Type (u + 1)} [Category.{u} C] {i : C} (hi : IsInitial i) :
    leftAnodyne (SSet.const (nerveEquiv.symm i) : Δ[0] ⟶ nerve C) :=
  (congrArg (leftAnodyne ·) (yonedaEquiv_symm_zero _)).mp
    (sectionArrows.leftAnodyne_vertex_of_isInitial hi)

/-- The sheaves on a prestack with an initial point are those on the scheme of this point. -/
theorem exists_isEquivalence_eval (Z : Prestack F) (z : Z.obj.left _⦋0⦌)
    (hz : leftAnodyne (SSet.const z : Δ[0] ⟶ Z.obj.left)) :
    ∃ E : (T.sheaves Z).obj ⟶
        (CatInfty.obj (T.underlying.app _ ⟨Z.toSchemes.app _ z⟩)).obj, IsEquivalence E := by
  obtain ⟨ev, hev, -⟩ := exists_isEquivalence_eval_of_leftAnodyne
    (isCoCartesianFibration_catElementsProj T.underlying) Z.toSchemes z hz
  obtain ⟨_, _, G, h₁, h₂⟩ := isEquivalence_fibreInclusion T.underlying (Z.toSchemes.app _ z)
  exact ⟨ev ≫ G, hev.comp ⟨‹_›, ‹_›, _, h₂.symm, h₁.symm⟩⟩

/-- **The sheaves on the prestack of an affine scheme** are the sheaves on this scheme. -/
theorem exists_isEquivalence_affine (S : (affineSchemes F).FullSubcategoryᵒᵖ) :
    ∃ E : (T.sheaves (affine S)).obj ⟶
        (CatInfty.obj (T.underlying.app _ ⟨nerveEquiv.symm (op S.unop.obj)⟩)).obj,
      IsEquivalence E :=
  exists_isEquivalence_eval T (affine S) (nerveEquiv.symm (Under.mk (𝟙 S)))
    (leftAnodyne_const Under.mkIdInitial)

/-- The `!`-pullback of a sheaf along a map of prestacks has the values of the sheaf. -/
theorem pullback_eval {Z Z' : Prestack F} (f : Z' ⟶ Z) (z : Z'.obj.left _⦋0⦌) :
    (T.pullback f).hom ≫ coCartesianSectionsEval T.proj _ z =
      coCartesianSectionsEval T.proj _ (f.hom.left.app _ z) := by
  have key {g g' : Z'.obj.left ⊗ Δ[0] ⟶ nerve (SchemesOp F)} (h : g = g')
      (h' : coCartesianSections T.proj g ≤ coCartesianSections T.proj g') :
      Subcomplex.homOfLE h' ≫ coCartesianSectionsEval T.proj g' z =
        coCartesianSectionsEval T.proj g z := by
    subst h
    rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (key ?_ _)).trans
    (coCartesianSectionsRestrict_comp_eval T.proj (fst _ _ ≫ Z.toSchemes) f.hom.left z))
  rw [whiskerRight_fst_assoc, Prestack.left_comp_toSchemes]

variable {fin : Set ((catElements T.underlying) _⦋0⦌)}

/-- Pullbacks of finite sheaves along maps of prestacks are finite. -/
theorem isFinite_pullback {Z Z' : Prestack F} (f : Z' ⟶ Z) {M : (T.sheaves Z).obj _⦋0⦌}
    (hM : T.IsFinite fin Z M) : T.IsFinite fin Z' ((T.pullback f).hom.app _ M) := fun z => by
  have h := hM (f.hom.left.app _ z)
  rwa [← pullback_eval] at h

/-- **A sheaf on an affine scheme is finite** exactly when it is the pullback of a finite sheaf on a
scheme of finite type. -/
theorem isFinite_affine_iff {S : (affineSchemes F).FullSubcategoryᵒᵖ}
    {M : (T.sheaves (affine S)).obj _⦋0⦌} :
    T.IsFinite fin (affine S) M ↔ ∃ N ∈ fin, finiteTypeSchemes F (nerveEquiv (T.proj.app _ N)) ∧
      ∃ e : Edge N ((coCartesianSectionsEval T.proj _ (nerveEquiv.symm (Under.mk (𝟙 S)))).app _ M),
        IsCoCartesianEdge T.proj e.edge := by
  refine ⟨fun h => h _, fun ⟨N, hN, hf, e, he⟩ z => ⟨N, hN, hf, ?_⟩⟩
  obtain ⟨w, hw⟩ := nerveEquiv.symm.surjective z
  have := (isCoCartesianFibration_catElementsProj T.underlying).1
  have := quasicategory_of_innerFibration T.proj
  let f := nerve.edgeMk (Under.mkIdInitial.to w)
  let g := fst _ (Δ[0] : SSet.{u + 1}) ≫ (affine S).toSchemes
  let v := MonoidalClosed.uncurry ((coCartesianSections T.proj g).ι ≫ fst _ _)
  let s := (T.sheaves (affine S)).obj.σ 0 M
  let z₀ : (affine S).obj.left _⦋0⦌ := nerveEquiv.symm (Under.mk (𝟙 S))
  let e' : Edge ((coCartesianSectionsEval T.proj g z₀).app _ M)
      ((coCartesianSectionsEval T.proj g z).app _ M) :=
    Edge.mk (v.app _ (f.edge, s))
      ((δ_naturality_apply v 1 _).symm.trans (congrArg (v.app _) (Prod.ext
        (f.src_eq.trans (SSet.const_app_vertex z₀ M).symm) (δ_comp_σ_succ_apply (0 : Fin 1) M))))
      ((δ_naturality_apply v 0 _).symm.trans (congrArg (v.app _) (Prod.ext
        ((f.tgt_eq.trans hw).trans (SSet.const_app_vertex z M).symm)
        (δ_comp_σ_self_apply (0 : Fin 1) M))))
  obtain ⟨c, ⟨h⟩⟩ := exists_compStruct e e'
  refine ⟨c, h.d₁ ▸ IsCoCartesianEdge.long_of_triangle inferInstance h.simplex (h.d₂.symm ▸ he)
    (h.d₀.symm ▸ isCoCartesianEdge_uncurry_coCartesianSections_ι f.edge M)⟩

/-- Pullback along the identity changes nothing. -/
theorem pullback_id (Z : Prestack F) : T.pullback (𝟙 Z) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  refine (cancel_mono (coCartesianSections T.proj (fst _ Δ[0] ≫ Z.toSchemes)).ι).1 ?_
  change (coCartesianSections T.proj (fst _ Δ[0] ≫ Z.toSchemes)).ι ≫
    (MonoidalClosed.pre (𝟙 Z.obj.left)).app _ ▷ Δ[0] = _
  rw [MonoidalClosed.pre_id]
  rfl

/-- **Isomorphisms have pushforwards** in every theory. -/
theorem hasProperPushforward_isomorphisms :
    T.HasProperPushforward (MorphismProperty.isomorphisms _) := by
  have h {X Y : Prestack F} (f : X ⟶ Y) (hf : IsIso f) : IsIso (T.pullback f) :=
    ⟨T.pullback (inv f), (T.pullback_comp (inv f) f).symm.trans
        ((congrArg T.pullback (IsIso.inv_hom_id f)).trans (pullback_id T Y)),
      (T.pullback_comp f (inv f)).symm.trans
        ((congrArg T.pullback (IsIso.hom_inv_id f)).trans (pullback_id T X))⟩
  intro X Y X' Y' g' f' f g sq hf _
  have := h f hf
  have := h f' ((MorphismProperty.isomorphisms _).of_isPullback sq hf)
  exact isLeftAdjointable_of_isIso _

attribute [local instance] Bicategory.homCategory

/-- **Sheaves are not changed by pushforward along an embedding and pullback**: base change for the
square of two copies of a monomorphism `f` says that `f^! f_*` is the identity. -/
theorem exists_comp_pullback_iso {proper : MorphismProperty (Prestack F)}
    (h : T.HasProperPushforward proper) {X Y : Prestack F} (f : X ⟶ Y) [Mono f] (hf : proper f)
    (hl : leftFibrations f.hom.left) :
    ∃ P : T.sheaves X ⟶ T.sheaves Y, Nonempty (Bicategory.Adjunction P (T.pullback f)) ∧
      Nonempty (P ≫ T.pullback f ≅ 𝟙 _) := by
  obtain ⟨P, _, adj, _, hi⟩ := h (IsKernelPair.id_of_mono f) hf hl
  exact ⟨P, ⟨adj⟩, nonempty_comp_iso_id (pullback_id T X) hi⟩

/-- The point, as a prestack. -/
noncomputable def terminal : Prestack F :=
  ⟨Over.mk (𝟙 _), MorphismProperty.id_mem leftHornInclusions.rlp _⟩

/-- The map from an affine scheme to the point. -/
noncomputable def toTerminal (S : (affineSchemes F).FullSubcategoryᵒᵖ) : affine S ⟶ terminal :=
  ObjectProperty.homMk (Over.homMk (nerveMap (Under.forget S)))

theorem subsingleton_hom {S : (affineSchemes F).FullSubcategoryᵒᵖ}
    (hS : IsEmpty S.unop.obj.left) (S' : (affineSchemes F).FullSubcategoryᵒᵖ) :
    Subsingleton (S ⟶ S') := ⟨fun f g => by
  have : IsEmpty S'.unop.obj.left := Function.isEmpty f.unop.hom.left.base
  exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isInitialOfIsEmpty (X := S'.unop.obj.left)).hom_ext _ _)))⟩

/-- The empty scheme is embedded in the point. -/
theorem mono_toTerminal {S : (affineSchemes F).FullSubcategoryᵒᵖ}
    (hS : IsEmpty S.unop.obj.left) : Mono (toTerminal S) := by
  have h : ∀ d, Mono ((nerveMap (Under.forget S)).app d) := fun d => (mono_iff_injective _).2 <|
    nerveMap_app_injective (Under.forget S) (fun a b h => by
      obtain ⟨⟨⟨⟩⟩, a, f⟩ := a
      obtain ⟨⟨⟨⟩⟩, b, g⟩ := b
      obtain rfl : a = b := h
      exact congrArg Under.mk ((subsingleton_hom hS a).elim f g)) d
  have : Mono (nerveMap (Under.forget S)) := NatTrans.mono_of_mono_app _
  exact Functor.mono_of_mono_map (ObjectProperty.ι _ ⋙ Over.forget _) this

/-- An infinity-category whose identity factors through a point is a point. -/
theorem isEquivalence_toPoint {C D : SSet.{u}} (hC : Quasicategory C) {P : C ⟶ D} {Q : D ⟶ C}
    (h : AreNaturallyEquivalent (P ≫ Q) (𝟙 C))
    (hD : IsEquivalence (stdSimplex.isTerminalObj₀.from D)) :
    IsEquivalence (stdSimplex.isTerminalObj₀.from C) := by
  obtain ⟨_, hp, g, h₁, h₂⟩ := hD
  have h₃ := (h₁.comp_left P).comp_right Q
  rw [Category.comp_id, Category.assoc, Category.assoc, ← Category.assoc P,
    stdSimplex.isTerminalObj₀.hom_ext (P ≫ _) (stdSimplex.isTerminalObj₀.from C)] at h₃
  exact ⟨hC, hp, g ≫ Q, h.symm.trans h₃,
    stdSimplex.isTerminalObj₀.hom_ext (𝟙 Δ[0]) _ ▸ areNaturallyEquivalent_refl (𝟙 Δ[0])⟩

/-- **Not every theory has pushforwards.**  If the sheaves on the empty scheme are the complexes,
and the other schemes have no sheaves but zero, then base change fails for the map of the empty
scheme to the point. -/
theorem exists_not_hasProperPushforward [Algebra ℚ k] :
    ∃ T : ShriekSheafTheory F k, ¬ T.HasProperPushforward ⊤ := by
  obtain ⟨G, hG, -⟩ := IsPresentableCommutativeModule.exists_isCocontinuousModuleFunctor_initial
    (CocompleteDGCategory.zero k).isCommutativeModule
    (FurtherNotions.PerfectModules.isDGCategory_selfModule (k := k)).1
  let e : Edge (X := DGCatCont k) (DGCatContSanity.object (.zero k))
    (DGCatContSanity.object (DGCatContSanity.vect k)) := DGCatContSanity.morphism hG
  refine ⟨ofEdge e, fun h => ?_⟩
  have := DGCatContSanity.quasicategory (k := k)
  let S : (affineSchemes F).FullSubcategoryᵒᵖ :=
    op ⟨Over.mk (Scheme.emptyTo _), inferInstanceAs (IsAffine ∅)⟩
  have hS : IsEmpty S.unop.obj.left := inferInstanceAs (IsEmpty (∅ : Scheme))
  let pt : (affineSchemes F).FullSubcategoryᵒᵖ :=
    op ⟨Over.mk (𝟙 _), inferInstanceAs (IsAffine (Spec _))⟩
  have hpt : IsInitial pt := IsInitial.ofUniqueHom
    (fun S => (ObjectProperty.homMk (Over.mkIdTerminal.from S.unop.obj)).op)
    fun S f => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.mkIdTerminal.hom_ext _ _))
  have := mono_toTerminal hS
  obtain ⟨P, -, i⟩ := exists_comp_pullback_iso (ofEdge e) h (toTerminal S) trivial
    (leftFibrations_nerveMap_under S)
  obtain ⟨E₀, hE₀⟩ := exists_isEquivalence_eval (ofEdge e) terminal (nerveEquiv.symm pt)
    (leftAnodyne_const hpt)
  obtain ⟨E, hE⟩ := exists_isEquivalence_affine (ofEdge e) S
  have hz : IsHomTerminal (DGCatCont k) (onScheme (ofEdge e) (op pt.unop.obj)) :=
    (congrArg (IsHomTerminal _) ((onScheme_ofEdge e _).2 (not_isEmpty_iff.2
      (inferInstanceAs (Nonempty (PrimeSpectrum F)))))).mpr
        ((isStronglyFinal_iff_isHomTerminal _).1 CocompleteDGCategory.isStronglyFinal_zero)
  have h₀ : IsEquivalence (stdSimplex.isTerminalObj₀.from ((ofEdge e).sheaves terminal).obj) :=
    (congrArg IsEquivalence (stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
      (hE₀.comp (DGCatContSanity.isHomTerminal_iff.1 hz))
  have h₁ := isEquivalence_toPoint hE.1
    ((FurtherNotions.MathlibLinks.areNaturallyEquivalent_iff _ _).2 i) h₀
  exact DGCatContSanity.not_isHomTerminal_vect ((congrArg (IsHomTerminal _)
    ((onScheme_ofEdge e _).1 hS)).mp (DGCatContSanity.isHomTerminal_iff.2 (hE.of_comp_left
      ((congrArg IsEquivalence (stdSimplex.isTerminalObj₀.hom_ext _ _)).mp h₁))))

end ComplementaryLemmas.SheafTheory.ShriekSheavesSanity
