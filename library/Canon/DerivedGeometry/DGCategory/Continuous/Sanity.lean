import Canon.DerivedGeometry.DGCategory.Continuous
import Canon.DerivedGeometry.QCohFunctor
import Canon.DerivedGeometry.SheafModule.Sanity
import Canon.InfinityCat.CatInfty.Sanity
import Canon.InfinityCat.LeftTensored.Sanity
import Canon.Lemmas.DerivedGeometry.DGCatCont.Equivalences
import Canon.Lemmas.DerivedGeometry.DGCatCont.Presentable
import Canon.Lemmas.DerivedGeometry.DGCatCont.Zero
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Nonzero
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.FunctorModule.TrivialAction
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.RightAdjointValueExists
import Canon.Lemmas.FurtherNotions.PerfectStacks.DGCategories

/-!
# Tests for the infinity-category of DG categories

* The objects are the DG categories, the morphisms are the linear functors that preserve small
  colimits, and the spaces of maps are the largest spaces in the infinity-categories of these.
* The underlying infinity-category of a DG category and the underlying functor of a morphism.
* A morphism is invertible exactly when its underlying functor is an equivalence.
* The homotopy category of a DG category has all sums.
* The complexes act by a functor that is unique up to equivalence.  A zero complex acts by zero, so
  complexes act by the identity on zero only.
* The maps between two objects of a presentable DG category form a complex.
* Complexes, modules over an algebra and sheaves on a prestack are DG categories.  So is the point,
  which is the terminal one.
-/

namespace DerivedGeometry.DGCatContSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SimplicialCategory (sHom homEquiv')

variable {k : Type u} [CommRing k] {C D E : CocompleteDGCategory k}

/-! ### Objects and maps -/

/-- A DG category, as an object of the infinity-category of DG categories. -/
noncomputable abbrev object (C : CocompleteDGCategory k) : (DGCatCont k) _⦋0⦌ :=
  CoherentNerve.objVertex (C := (CocompleteDGCategory.subcategory k).Obj) C

/-- The objects of `DGCatCont k` are the DG categories. -/
theorem bijective_object :
    Function.Bijective (object : CocompleteDGCategory k → (DGCatCont k) _⦋0⦌) := by
  refine ⟨fun C D h => ?_, fun v => ?_⟩
  · exact congrArg (fun v : (DGCatCont k) _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ :
      (CocompleteDGCategory.subcategory k).Obj)) h
  · obtain ⟨C, rfl⟩ := CoherentNerve.exists_eq_vertexOf
      (C := (CocompleteDGCategory.subcategory k).Obj) v
    exact ⟨C, rfl⟩

/-- `DGCatCont k` is an infinity-category. -/
theorem quasicategory : Quasicategory (DGCatCont k) :=
  CoherentNerve.quasicategory_simplicialNerve (C := (CocompleteDGCategory.subcategory k).Obj)

/-- The linear functors that preserve small colimits. -/
abbrev IsMap (F : C.total ⟶ D.total) : Prop :=
  IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect F

/-- A linear functor that preserves small colimits, in the simplicial category. -/
noncomputable def toHom {F : C.total ⟶ D.total} (hF : IsMap F) :
    @Quiver.Hom (CocompleteDGCategory.subcategory k).Obj _ C D :=
  ⟨(Over.homMk F ((comp_lift _ _ _).trans (congrArg₂ lift hF.2.1 hF.1)) : C.toOver ⟶ D.toOver),
    (CocompleteDGCategory.homEquiv'_mem_mappingSpace_iff _).2 hF⟩

/-- The morphism of a linear functor that preserves small colimits. -/
noncomputable def morphism {F : C.total ⟶ D.total} (hF : IsMap F) :
    Edge (X := DGCatCont k) (object C) (object D) :=
  CoherentNerve.nerveEdge (toHom hF)

/-- The morphisms from `C` to `D` are the linear functors that preserve small colimits. -/
theorem bijective_morphism (C D : CocompleteDGCategory k) :
    Function.Bijective (fun F : {F : C.total ⟶ D.total // IsMap F} =>
      (morphism F.2 : Edge (X := DGCatCont k) (object C) (object D))) := by
  refine ⟨fun F G h => ?_, fun e => ?_⟩
  · have h' := CoherentNerve.nerveEdge_injective (congrArg Edge.edge h)
    exact Subtype.ext (congrArg
      (fun f : @Quiver.Hom (CocompleteDGCategory.subcategory k).Obj _ C D => f.1.left) h')
  · obtain ⟨f, hf⟩ := CoherentNerve.exists_nerveEdge_eq
      (C := (CocompleteDGCategory.subcategory k).Obj) e
    exact ⟨⟨f.1.left, (CocompleteDGCategory.homEquiv'_mem_mappingSpace_iff f.1).1 f.2⟩,
      Edge.ext hf⟩

/-- **The space of maps** from `C` to `D` is the largest space in the infinity-category of the
linear functors from `C` to `D` that preserve small colimits. -/
theorem exists_isWeakEquivalence_mapSpace (C D : CocompleteDGCategory k) :
    ∃ ν : SSet.uliftFunctor.{u + 2, u + 1}.obj (core (cocontinuousModuleFunctors.{u} C.toBase
        C.toVect D.toBase D.toVect : SSet.{u + 1})) ⟶
        SSet.mapSpace (DGCatCont k) (object C) (object D), HigherCat.IsWeakEquivalence ν :=
  CocompleteDGCategory.exists_isWeakEquivalence_mapSpace C D

/-! ### The underlying infinity-category -/

/-- The infinity-category underlying a DG category. -/
theorem obj_underlying (C : CocompleteDGCategory k) :
    (CatInfty.obj ((DGCatCont.underlying k).app _ (object C))).obj =
      fibre C.toBase (NMarked.pt 0) := rfl

/-- **A DG category has all sums**: its homotopy category has small coproducts. -/
theorem hasCoproducts (C : CocompleteDGCategory k) :
    Limits.HasCoproducts.{u} ((truncation 2).obj C.underlying.carrier).HomotopyCategory :=
  have := C.isStableCategory.quasicategory
  DiscreteDiagram.hasCoproducts.{u} (C := fibre C.toBase (NMarked.pt 0)) C.hasSmallColimits

/-- The functor underlying a linear functor. -/
noncomputable def underlyingHom {F : C.total ⟶ D.total} (hF : IsMap F) :
    C.underlying.toQCat ⟶ D.underlying.toQCat :=
  ObjectProperty.homMk (fibreMap F hF.2.1 (NMarked.pt 0))

theorem edge_underlying {F : C.total ⟶ D.total} (hF : IsMap F) :
    ((morphism hF).map (DGCatCont.underlying k)).edge =
      (CatInftySanity.edge (underlyingHom hF)).edge := by
  refine (CoherentNerve.nerveEdge_map DGCatCont.underlyingFunctor (toHom hF)).trans ?_
  have h : (CoherentNerve.underlying (DGCatCont.underlyingFunctor (k := k))).map (toHom hF) =
      CatInftySanity.toHom (underlyingHom hF) :=
    (homEquiv' (C := CatObj.{u + 1}) C.underlying D.underlying).injective
      ((CoherentNerve.map_app_homEquiv' DGCatCont.underlyingFunctor (toHom hF)).symm.trans
        (Subtype.ext (Functor.HomObj.ext rfl)))
  exact congrArg (fun f : @Quiver.Hom CatObj.{u + 1} _ C.underlying D.underlying =>
    (CoherentNerve.nerveEdge f).edge) h

/-- The functor underlying a linear functor. -/
theorem functor_underlying {F : C.total ⟶ D.total} (hF : IsMap F) :
    (CatInfty.functor ((morphism hF).map (DGCatCont.underlying k))).hom =
      fibreMap F hF.2.1 (NMarked.pt 0) :=
  Arrow.mk_injective (T := CatObj.{u + 1}) _ _ (((CatTransfer.arrowOfEdge_edge _).symm.trans
    (congrArg Straightening.arrowOfEdge (edge_underlying hF))).trans
      ((CatTransfer.arrowOfEdge_edge _).trans (congrArg
        (fun f : C.underlying.toQCat ⟶ D.underlying.toQCat => Arrow.mk
          (show @Quiver.Hom CatObj.{u + 1} _ C.underlying D.underlying from f.hom))
        (CatInftySanity.functor_edge (underlyingHom hF)))))

/-- **A morphism of DG categories is invertible** exactly when it is an equivalence of the
underlying infinity-categories. -/
theorem isInvertibleEdge_morphism_iff {F : C.total ⟶ D.total} (hF : IsMap F) :
    IsInvertibleEdge (morphism hF) ↔ IsEquivalence (fibreMap F hF.2.1 (NMarked.pt 0)) :=
  ⟨fun h => functor_underlying hF ▸
      CatTransfer.isEquivalence_functor (h.map (DGCatCont.underlying k)),
    fun h => CocompleteDGCategory.isInvertibleEdge_nerveEdge _ hF h⟩

/-- The functor that forgets the action inverts no other morphisms. -/
theorem isInvertibleEdge_map_underlying_iff {F : C.total ⟶ D.total} (hF : IsMap F) :
    IsInvertibleEdge ((morphism hF).map (DGCatCont.underlying k)) ↔
      IsInvertibleEdge (morphism hF) :=
  ⟨fun h => (isInvertibleEdge_morphism_iff hF).2
      (functor_underlying hF ▸ CatTransfer.isEquivalence_functor h),
    fun h => h.map (DGCatCont.underlying k)⟩

/-- Morphisms compose as functors. -/
theorem nonempty_compStruct {F : C.total ⟶ D.total} {G : D.total ⟶ E.total} (hF : IsMap F)
    (hG : IsMap G) :
    Nonempty (Edge.CompStruct (morphism hF) (morphism hG) (morphism (hF.comp hG))) := by
  let N := CoherentNerve.ofNerve (CocompleteDGCategory.subcategory k).Obj
  exact ⟨Edge.CompStruct.mk (N.app _ (ComposableArrows.mk₂ (toHom hF) (toHom hG)))
    ((δ_naturality_apply N 2 _).symm.trans
      (congrArg (N.app _) (nerve.δ₂_mk₂_eq (toHom hF) (toHom hG))))
    ((δ_naturality_apply N 0 _).symm.trans
      (congrArg (N.app _) (nerve.δ₀_mk₂_eq (toHom hF) (toHom hG))))
    ((δ_naturality_apply N 1 _).symm.trans
      (congrArg (N.app _) (nerve.δ₁_mk₂_eq (toHom hF) (toHom hG))))⟩

/-! ### The action of the complexes -/

/-- **The complexes act on every DG category**, by a functor that is unique up to natural
equivalence and preserves small colimits in each variable. -/
theorem exists_isActionFunctor_iff (C : CocompleteDGCategory k) :
    ∃ T, PreservesColimitsInEachVariable.{u} T ∧ ∀ T', IsActionFunctor
      (associativeMonoidal (vectProj k)) (commutativeModuleRestrictionToMonoidal (vectProj k)
        C.toBase C.toVect C.isCommutativeModule.comp_eq) T' ↔ AreNaturallyEquivalent T T' := by
  obtain ⟨T, hT⟩ := LeftTensoredSanity.exists_isActionFunctor_iff
    C.isCommutativeModule.isLeftTensored
  exact ⟨T, C.preservesColimits T ((hT T).2 (areNaturallyEquivalent_refl T)), hT⟩

/-- **The zero complex acts by zero.** -/
theorem isHomInitial_action (C : CocompleteDGCategory k) {T} (hT : IsActionFunctor
      (associativeMonoidal (vectProj k)) (commutativeModuleRestrictionToMonoidal (vectProj k)
        C.toBase C.toVect C.isCommutativeModule.comp_eq) T)
    {V : (deltaUnderlying 1 (associativeMonoidal (vectProj k)) : SSet.{u + 1}) _⦋0⦌}
    (hV : IsHomInitial _ V) (x) : IsHomInitial _ (T.app _ (V, x)) := by
  have h := isHomInitial_app_of_preservesSmallColimits ((C.preservesColimits T hT).1 x) hV
  rw [show (lift (𝟙 _) (SSet.const x) ≫ T).app _ V = T.app _ (V, x) from
    congrArg (T.app _) (Prod.ext rfl (SSet.const_app_vertex x V))] at h
  exact h

/-- A DG category, as a left module over the complexes. -/
noncomputable abbrev leftModule (C : CocompleteDGCategory k) :
    commutativeModuleRestriction C.toBase ⟶ associativeMonoidalTotal (vectProj k) :=
  commutativeModuleRestrictionToMonoidal (vectProj k) C.toBase C.toVect
    C.isCommutativeModule.comp_eq

/-- `V ⊗ x` is a zero object when `V` is one. -/
theorem isHomInitial_tensor (C : CocompleteDGCategory k) {T}
    (hT : IsActionFunctor (associativeMonoidal (vectProj k)) (leftModule C) T) {V}
    (hV : IsHomInitial _ V) (x) : IsHomInitial _ (T.app (op ⦋0⦌) (V, x)) :=
  isHomInitial_action C hT hV x

/-- **The presentable DG categories** are the modules over `Vect` in presentable infinity-categories
that are stable. -/
theorem isDGCategory_iff (C : CocompleteDGCategory k) :
    IsDGCategory k C.toBase C.toVect ↔ ∃ _ : Quasicategory C.underlying.carrier,
      InfinityCat.IsPresentable.{u} C.underlying.carrier :=
  C.isDGCategory_iff

variable [Algebra ℚ k]

/-- **If all complexes act by the identity, the DG category is zero.**  On every infinity-category
they act in this way (`InfinityCat.isActionFunctor_snd_trivialModule`). -/
theorem isEquivalence_toPoint_of_snd (C : CocompleteDGCategory k) (h : IsActionFunctor
      (associativeMonoidal (vectProj k)) (commutativeModuleRestrictionToMonoidal (vectProj k)
        C.toBase C.toVect C.isCommutativeModule.comp_eq) (snd _ _)) :
    IsEquivalence (stdSimplex.isTerminalObj₀.from C.underlying.carrier) :=
  isEquivalence_toPoint_iff.2 (C.isCommutativeModule.isEquivalence_toPoint_of_snd
    (FurtherNotions.PerfectModules.isPresentablySymmetricMonoidal_modTensorCategory
      (groundSemifree k)).1.2.1 C.hasSmallColimits (C.preservesColimits _ h))

/-- **The complex of maps** from an object `x` of a presentable DG category to an object `y`: the
maps to it from a complex `V` are the maps from `V ⊗ x` to `y`. -/
theorem exists_isRightAdjointValueAt (C : CocompleteDGCategory k) {T} (hT : IsActionFunctor
      (associativeMonoidal (vectProj k)) (commutativeModuleRestrictionToMonoidal (vectProj k)
        C.toBase C.toVect C.isCommutativeModule.comp_eq) T)
    (hC : IsDGCategory k C.toBase C.toVect) (x y) :
    ∃ H, IsRightAdjointValueAt (lift (𝟙 _) (SSet.const x) ≫ T) y H := by
  obtain ⟨⟨h, -, ⟨_, hp⟩, -⟩, -⟩ := hC
  obtain ⟨_, hV⟩ := (FurtherNotions.PerfectModules.isPresentablySymmetricMonoidal_modTensorCategory
    (groundSemifree k)).1
  obtain ⟨c, -⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (vectProj k) (NDelta.cut.{u + 1} 1))
    (s := NDelta.pt fun _ : Fin 1 => ⦋1⦌) (v := NFin.pt 1) (ComposableArrows.ext₀ rfl)
  have hc := @isEquivalence_of_isIso _ _ c.inv inferInstance ‹_›
  have := hc.2.1
  exact InfinityCat.exists_isRightAdjointValueAt (hc.isPresentable_iff.1 hV)
    (hasSmallFillers_of_locallySmall hp.2.1) ((C.preservesColimits T hT).1 x) y

/-- For objects `x`, `y` of a presentable DG category a complex represents the maps `V ⊗ x ⟶ y`. -/
theorem exists_complexOfMaps (C : CocompleteDGCategory k) {T}
    (hT : IsActionFunctor (associativeMonoidal (vectProj k)) (leftModule C) T)
    (hC : IsDGCategory k C.toBase C.toVect) (x y) :
    ∃ H, IsRightAdjointValueAt (lift (𝟙 _) (SSet.const x) ≫ T) y H :=
  exists_isRightAdjointValueAt C hT hC x y

/-! ### Examples -/

/-- Complexes, on which the complexes act by the tensor product. -/
noncomputable def vect (k : Type u) [CommRing k] [Algebra ℚ k] : CocompleteDGCategory k :=
  .ofIsDGCategory FurtherNotions.PerfectModules.isDGCategory_selfModule

/-- Its underlying infinity-category is that of complexes. -/
theorem exists_isEquivalence_vect : ∃ S : (vect k).underlying.carrier ⟶ underlying (vectProj k),
    IsEquivalence S := by
  obtain ⟨S, hS, -⟩ := FurtherNotions.exists_isEquivalence_sources
    (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration 0
  exact ⟨S, hS⟩

/-- **The modules over an algebra** are a DG category. -/
theorem exists_isEquivalence_modules (R : (DGAlgebra k) _⦋0⦌) :
    ∃ (C : CocompleteDGCategory k) (E : C.underlying.carrier ⟶ underlying (modProj R)),
      IsEquivalence E :=
  ⟨Prestack.sheafCategory (Prestack.Spec ((toAnimated k).app _ R)), _,
    SheafModuleSanity.isEquivalence_modules R⟩

/-- **The quasi-coherent sheaves** on a prestack are a DG category. -/
theorem exists_isEquivalence_sheaves (Y : Prestack k) :
    ∃ (C : CocompleteDGCategory k) (E : C.underlying.carrier ⟶ (Prestack.QCoh Y : SSet.{u + 1})),
      IsEquivalence E :=
  ⟨Prestack.sheafCategory Y, _, LinearSheaves.isEquivalence_functorModuleFamily Y⟩

/-- **Complexes, on which the complexes act by the identity**, are not a DG category. -/
theorem not_exists_toOver_eq [Nontrivial k] : ¬ ∃ C : CocompleteDGCategory k,
    C.toOver = Over.mk (lift (trivialModule.toBase (vectProj k) (underlying (vectProj k)))
      (trivialModule.toAlgebra (vectProj k) (underlying (vectProj k)))) := by
  rintro ⟨⟨M, s, r, hm, hs, hc, hp⟩, h⟩
  obtain rfl : M = trivialModule (vectProj k) (underlying (vectProj k)) := congrArg (·.left) h
  have h' : lift s r = lift _ _ := eq_of_heq (congr_arg_heq Comma.hom h)
  obtain rfl : s = trivialModule.toBase (vectProj k) (underlying (vectProj k)) := by
    simpa only [lift_fst] using congrArg (· ≫ fst _ _) h'
  obtain rfl : r = trivialModule.toAlgebra (vectProj k) (underlying (vectProj k)) := by
    simpa only [lift_snd] using congrArg (· ≫ snd _ _) h'
  have hq := isSymmetricMonoidal_modProj (groundSemifree k)
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre (vectProj k) (NFin.pt.{u + 1} 1)
  exact LinearSheaves.not_isEquivalence_toPoint_vect
    ((isEquivalence_fibre_trivialModule (underlying (vectProj k) : SSet.{u + 1}) hq).of_comp_left
      ((congrArg IsEquivalence (ZeroCategory.isTerminalPoint.hom_ext _ _)).mp
        (isEquivalence_toPoint_iff.1 (isEquivalence_toPoint_of_snd ⟨_, _, _, hm, hs, hc, hp⟩
          (isActionFunctor_snd_trivialModule (underlying (vectProj k)) hq)))))

/-! ### Terminal objects -/

/-- **A DG category is terminal** exactly when its underlying infinity-category is a point. -/
theorem isHomTerminal_iff {z : (DGCatCont k) _⦋0⦌} : IsHomTerminal (DGCatCont k) z ↔ IsEquivalence
    (stdSimplex.isTerminalObj₀.from (CatInfty.obj ((DGCatCont.underlying k).app _ z)).obj) := by
  obtain ⟨C, rfl⟩ := bijective_object.2 z
  have := quasicategory (k := k)
  have hz : IsStronglyFinal (object (.zero k)) := CocompleteDGCategory.isStronglyFinal_zero
  have hp := isEquivalence_toPoint_functorModule (isSymmetricMonoidal_modProj (groundSemifree k))
  rw [← isStronglyFinal_iff_isHomTerminal, isEquivalence_toPoint_iff]
  refine ⟨fun hC => ?_, fun hC => ?_⟩
  · obtain ⟨e⟩ := hz.nonempty_edge (object C)
    obtain ⟨F, rfl⟩ := (bijective_morphism C (.zero k)).2 e
    exact (congrArg IsEquivalence (ZeroCategory.isTerminalPoint.hom_ext _ _)).mp
      (((isInvertibleEdge_morphism_iff F.2).1 (hC.isInvertibleEdge hz _)).comp hp)
  · obtain ⟨F, hF⟩ :=
      C.isCommutativeModule.exists_isCocontinuousModuleFunctor_zeroModule.{u}
    have he := (isInvertibleEdge_morphism_iff (D := .zero k) hF).2 (hp.of_comp_right
      ((congrArg IsEquivalence (ZeroCategory.isTerminalPoint.hom_ext _ _)).mp hC))
    exact isStronglyFinal_of_isInvertibleEdge hz
      (CoreKan.isInvertibleEdge_of_invStruct he.nonempty_invStruct.some.invStructInv)

/-- There is a terminal object: the complexes act on the point. -/
theorem exists_isHomTerminal : ∃ z : (DGCatCont k) _⦋0⦌, IsHomTerminal (DGCatCont k) z :=
  ⟨object (.zero k), isHomTerminal_iff.2 (isEquivalence_toPoint_iff.2
    (isEquivalence_toPoint_functorModule (isSymmetricMonoidal_modProj (groundSemifree k))))⟩

/-- Complexes over a nonzero ring are not terminal. -/
theorem not_isHomTerminal_vect [Nontrivial k] :
    ¬ IsHomTerminal (DGCatCont k) (object (vect k)) := by
  intro h
  obtain ⟨S, hS⟩ := exists_isEquivalence_vect (k := k)
  exact LinearSheaves.not_isEquivalence_toPoint_vect (hS.of_comp_left
    ((congrArg IsEquivalence (ZeroCategory.isTerminalPoint.hom_ext _ _)).mp
      (isEquivalence_toPoint_iff.1 (isHomTerminal_iff.1 h))))

end DerivedGeometry.DGCatContSanity
