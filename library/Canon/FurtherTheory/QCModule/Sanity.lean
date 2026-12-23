import Canon.FurtherTheory.QCModule
import Canon.InfinityCat.InducedModuleMap
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafBasics
import Canon.Lemmas.FurtherTheory.IntegralKernel.ModuleVertices
import Canon.Lemmas.FurtherTheory.IntegralKernel.PointKernels
import Canon.Lemmas.FurtherTheory.ModuleAlong.MonoidHom
import Canon.Lemmas.FurtherTheory.ModuleAlong.RightAction
import Canon.Lemmas.FurtherTheory.QCModule.ModulePullback
import Canon.Lemmas.FurtherTheory.QCModule.Sides

/-!
# Tests of module categories of sheaves

For a map `f : X ⟶ Y` the objects of both module categories are the sheaves on `X`.  A sheaf `V` on
`Y` acts from the left by `f^* V ⊗ F` and from the right by `F ⊗ f^* V`, so that free sheaves act by
products of sets.  On a point neither action is one from the other side.  For the identity of `X`
one finds the regular module category, and for monoids the action through a homomorphism.

A pullback functor for a square of maps exists when the square commutes, and it is unique; pullback
functors compose.  Over the identity they are linear, and along the identity they restrict the
action.  The exchange of two points has no pullback functor over the identity, and the two points
have different ones over the point.
-/

namespace FurtherTheory.QCModuleSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet Opposite
open InfinityCat DerivedGeometry DerivedGeometry.Prestack QCModule IntegralKernel

variable {k : Type u} [CommRing k] {X Y Z U U' U'' V V' V'' : Prestack k}

/-! ### The left module category -/

/-- Sheaves on `X` are left tensored over sheaves on `Y`. -/
theorem isLeftTensored_qcModule (f : X ⟶ Y) :
    IsLeftTensored (associativeMonoidal (qcProj Y)) (qcModule f).hom :=
  have h := isMonoidalFunctor_associativeFunctor_qcPullback f
  LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor h.1 h.2.1 h.2.2

/-- The objects acted on are the sheaves on `X`. -/
theorem exists_underlying_qcModule (f : X ⟶ Y) :
    ∃ E : (tensoredUnderlying (associativeMonoidal (qcProj Y)) (qcModule f).hom : SSet.{u + 1}) ⟶
      QC X, InfinityCat.IsEquivalence E :=
  have h := isMonoidalFunctor_associativeFunctor_qcPullback f
  exists_isEquivalence_underlying f isReading_id h.1 h.2.1 h.2.2 (Category.comp_id _)
    (Category.comp_id _)

/-- **A sheaf `V` on `Y` acts on a sheaf `F` on `X` by `f^* V ⊗ F`.** -/
theorem exists_action_qcModule (f : X ⟶ Y) :
    ∃ (P : (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) ⟶
        deltaUnderlying 1 (associativeMonoidal (qcProj X)))
      (E : (tensoredUnderlying (associativeMonoidal (qcProj Y)) (qcModule f).hom :
        SSet.{u + 1}) ⟶ deltaUnderlying 1 (associativeMonoidal (qcProj X))),
      P ≫ (deltaUnderlying 1 (associativeMonoidal (qcProj X))).ι =
          (deltaUnderlying 1 (associativeMonoidal (qcProj Y))).ι ≫ pullbackFunctor f ∧
        InfinityCat.IsEquivalence E ∧
        ∀ T T', IsActionFunctor (associativeMonoidal (qcProj Y)) (qcModule f).hom T →
          IsMonoidalProduct (associativeMonoidal (qcProj X)) T' →
            AreNaturallyEquivalent (T ≫ E) ((P ⊗ₘ E) ≫ T') :=
  have h := isMonoidalFunctor_associativeFunctor_qcPullback f
  ModuleAlong.exists_action h.1 h.2.1 h.2.2

/-- **The action on free sheaves**: the free sheaf on a set `σ` takes the free sheaf on `τ` to the
free sheaf on `σ × τ`. -/
theorem exists_freeSheaf_action_qcModule (f : X ⟶ Y) {T}
    (hT : IsActionFunctor (associativeMonoidal (qcProj Y)) (qcModule f).hom T) :
    ∃ E : (tensoredUnderlying (associativeMonoidal (qcProj Y)) (qcModule f).hom : SSet.{u + 1}) ⟶
      QC X, InfinityCat.IsEquivalence E ∧ ∀ (σ τ : Type u) a x,
        (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)).app _ a.1 =
            (SimplicialModuleTuple.freeSheaf σ Y).1 →
          (QC X : SSet.{u + 1}).VertexIso (E.app _ x) (SimplicialModuleTuple.freeSheaf τ X) →
            (QC X : SSet.{u + 1}).VertexIso (E.app _ (T.app _ (a, x)))
              (SimplicialModuleTuple.freeSheaf (σ × τ) X) :=
  have h := isMonoidalFunctor_associativeFunctor_qcPullback f
  exists_freeSheaf_action f isReading_id h.1 h.2.1 h.2.2 (Category.comp_id _) (Category.comp_id _)
    hT

/-- **The side matters**: on a point the left action is no right action. -/
theorem not_isLeftTensored_reversed_qcModule [Nontrivial k] (f : point k ⟶ Y) :
    ¬ IsLeftTensored (reversedMonoidal (associativeMonoidal (qcProj Y))) (qcModule f).hom :=
  not_isLeftTensored_left f

/-- **The sheaves acted on are those on the source**: over a nonzero ring the sheaves on the point
are not the ones on a prestack without points, as a module category over them. -/
theorem not_isEquivalence_underlying_qcModule [Nontrivial k] (f : X ⟶ point k)
    (hX : ∀ n, IsEmpty (X.points _⦋n⦌))
    (E : (tensoredUnderlying (associativeMonoidal (qcProj (point k))) (qcModule f).hom :
      SSet.{u + 1}) ⟶ QC (point k)) : ¬ InfinityCat.IsEquivalence E := fun hE =>
  have ⟨E', hE'⟩ := exists_underlying_qcModule f
  not_isEquivalence_of_isEmpty hX hE E' hE'

/-- Sheaves on `X` as a module category over themselves are the regular module category. -/
theorem nonempty_qcModule_id_iso (X : Prestack k) :
    Nonempty (qcModule (𝟙 X) ≅ Over.mk (selfTensored.toOperad (associativeMonoidal (qcProj X)))) := by
  have h : pullbackFunctor (𝟙 X) = 𝟙 _ := associativeFunctor_qcPullback_id X
  have hI : IsIso (pullback.snd (pullbackFunctor (𝟙 X))
      (selfTensored.toOperad (associativeMonoidal (qcProj X)))) := by
    rw [h]
    infer_instance
  exact ⟨Over.isoMk (@asIso _ _ _ _ _ hI) (pullback.condition.symm.trans
    ((congrArg (pullback.fst (pullbackFunctor (𝟙 X)) _ ≫ ·) h).trans (Category.comp_id _)))⟩

/-- **The general case on monoids**: through a homomorphism `φ` of monoids, `a` acts on `x` by
`φ a * x`. -/
theorem element_moduleAlong {N M : Type u} [Monoid N] [Monoid M] (φ : N →* M) {T}
    (hT : IsActionFunctor (MonoidNerve.proj N) (moduleAlong (MonoidNerve.proj N)
      (MonoidNerve.proj M) ⟨ModuleAlong.homMap φ, ModuleAlong.isMonoidalFunctor_homMap φ⟩).hom T)
    (a : N) (x) :
    MonoidNerve.element M ((ModuleAlong.fibreSource rfl 0).app _
        (T.app _ (MonoidNerve.object N a, x))) =
      φ a * MonoidNerve.element M ((ModuleAlong.fibreSource rfl 0).app _ x) :=
  ModuleAlong.element_action φ hT a x

/-! ### The right module category -/

/-- Sheaves on `X` are tensored over sheaves on `Y` from the right. -/
theorem isLeftTensored_qcRightModule (f : X ⟶ Y) :
    IsLeftTensored (reversedMonoidal (associativeMonoidal (qcProj Y))) (qcRightModule f).hom :=
  have h := isMonoidalFunctor_associativeFunctor_qcPullback f
  LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor h.1.reversedMonoidal
    h.2.1.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed h.2.2)

/-- The objects acted on from the right are the sheaves on `X`. -/
theorem exists_underlying_qcRightModule (f : X ⟶ Y) :
    ∃ E : (tensoredUnderlying (reversedMonoidal (associativeMonoidal (qcProj Y)))
      (qcRightModule f).hom : SSet.{u + 1}) ⟶ QC X, InfinityCat.IsEquivalence E :=
  have h := isMonoidalFunctor_associativeFunctor_qcPullback f
  exists_isEquivalence_underlying f isReading_reverse h.1.reversedMonoidal h.2.1.reversedMonoidal
    (ModuleReversal.isMonoidalFunctor_reversed h.2.2) rfl rfl

/-- **A sheaf `V` on `Y` acts on a sheaf `F` on `X` from the right by `F ⊗ f^* V`.** -/
theorem exists_action_qcRightModule (f : X ⟶ Y) :
    ∃ (P : (deltaUnderlying 1 (reversedMonoidal (associativeMonoidal (qcProj Y))) :
        SSet.{u + 1}) ⟶ deltaUnderlying 1 (associativeMonoidal (qcProj X)))
      (E : (tensoredUnderlying (reversedMonoidal (associativeMonoidal (qcProj Y)))
        (qcRightModule f).hom : SSet.{u + 1}) ⟶
          deltaUnderlying 1 (associativeMonoidal (qcProj X))),
      P ≫ (deltaUnderlying 1 (associativeMonoidal (qcProj X))).ι =
          (deltaUnderlying 1 (reversedMonoidal (associativeMonoidal (qcProj Y)))).ι ≫
            pullbackFunctor f ∧
        InfinityCat.IsEquivalence E ∧
        ∀ T T', IsActionFunctor (reversedMonoidal (associativeMonoidal (qcProj Y)))
            (qcRightModule f).hom T →
          IsMonoidalProduct (associativeMonoidal (qcProj X)) T' →
            AreNaturallyEquivalent (T ≫ E) (lift (snd _ _ ≫ E) (fst _ _ ≫ P) ≫ T') :=
  have h := isMonoidalFunctor_associativeFunctor_qcPullback f
  ModuleAlong.exists_right_action h.1 h.2.1 h.2.2

/-- **The right action on free sheaves**: the free sheaf on a set `τ` takes the free sheaf on `σ`
to the free sheaf on `σ × τ`. -/
theorem exists_freeSheaf_action_qcRightModule (f : X ⟶ Y) {T}
    (hT : IsActionFunctor (reversedMonoidal (associativeMonoidal (qcProj Y)))
      (qcRightModule f).hom T) :
    ∃ E : (tensoredUnderlying (reversedMonoidal (associativeMonoidal (qcProj Y)))
        (qcRightModule f).hom : SSet.{u + 1}) ⟶ QC X,
      InfinityCat.IsEquivalence E ∧ ∀ (σ τ : Type u) a x,
        (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)).app _ a.1 =
            (SimplicialModuleTuple.freeSheaf τ Y).1 →
          (QC X : SSet.{u + 1}).VertexIso (E.app _ x) (SimplicialModuleTuple.freeSheaf σ X) →
            (QC X : SSet.{u + 1}).VertexIso (E.app _ (T.app _ (a, x)))
              (SimplicialModuleTuple.freeSheaf (σ × τ) X) :=
  have h := isMonoidalFunctor_associativeFunctor_qcPullback f
  exists_freeSheaf_action f isReading_reverse h.1.reversedMonoidal h.2.1.reversedMonoidal
    (ModuleReversal.isMonoidalFunctor_reversed h.2.2) rfl rfl hT

/-- **The side matters**: on a point the right action is no left action. -/
theorem not_isLeftTensored_qcRightModule [Nontrivial k] (f : point k ⟶ Y) :
    ¬ IsLeftTensored (associativeMonoidal (qcProj Y)) (qcRightModule f).hom :=
  not_isLeftTensored_right f

/-! ### Pullback of module categories -/

section Pullback

variable {g : U ⟶ V} {g' : U' ⟶ V'} {g'' : U'' ⟶ V''} {v : U' ⟶ U} {w : V' ⟶ V} {v' : U'' ⟶ U'}
  {w' : V'' ⟶ V'} {S S₁ : (qcModule g).left ⟶ (qcModule g').left}

/-- **A commuting square of maps of prestacks has exactly one pullback functor.** -/
theorem existsUnique_isModulePullback (h : v ≫ g = g' ≫ w) :
    ∃! S : (qcModule g).left ⟶ (qcModule g').left, IsModulePullback v w S :=
  have ⟨S, hS⟩ := exists_isModulePullback h
  ⟨S, hS, fun _ hS' => hS'.eq hS⟩

/-- Pullback functors compose. -/
theorem isModulePullback_comp (h : IsModulePullback v w S)
    {S' : (qcModule g').left ⟶ (qcModule g'').left} (h' : IsModulePullback v' w' S') :
    IsModulePullback (v' ≫ v) (w' ≫ w) (S ≫ S') :=
  h.comp h'

/-- The identity is pullback along identities. -/
theorem isModulePullback_id (g : U ⟶ V) : IsModulePullback (𝟙 U) (𝟙 V) (𝟙 (qcModule g).left) :=
  IsModulePullback.refl g

/-- The sheaf acted on is pulled back along `v`. -/
theorem source_isModulePullback (h : IsModulePullback v w S) :
    S ≫ markedEdge g' ≫ arrowEnd _ 0 = (markedEdge g ≫ arrowEnd _ 0) ≫ pullbackFunctor v :=
  h.source

/-- The marked edge ends at the pullback of the acting family. -/
theorem markedEdge_target (g : U ⟶ V) :
    markedEdge g ≫ arrowEnd _ 1 = (qcModule g).hom ≫ pullbackFunctor g :=
  (Category.assoc _ _ _).trans pullback.condition.symm

/-- **The square commutes on acting sheaves** if there is a pullback functor. -/
theorem comm_isModulePullback (h : IsModulePullback v w S) :
    (qcModule g).hom ≫ pullbackFunctor (v ≫ g) = (qcModule g).hom ≫ pullbackFunctor (g' ≫ w) := by
  have e := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowEnd _ 1) h.2)
  have e₁ : S ≫ markedEdge g' ≫ arrowEnd _ 1 =
      (qcModule g).hom ≫ pullbackFunctor w ≫ pullbackFunctor g' :=
    (congrArg (S ≫ ·) (markedEdge_target g')).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h.1).trans (Category.assoc _ _ _)))
  have e₂ : (markedEdge g ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pullbackFunctor v)) ≫ arrowEnd _ 1 =
      (qcModule g).hom ≫ pullbackFunctor g ≫ pullbackFunctor v :=
    (Category.assoc _ _ _).trans ((congrArg (markedEdge g ≫ ·) (map_arrowEnd _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (markedEdge_target g)).trans
        (Category.assoc _ _ _))))
  exact (congrArg (_ ≫ ·) (qcMonoidalPullback_comp v g)).trans (e₂.symm.trans (e.symm.trans
    (e₁.trans (congrArg (_ ≫ ·) (qcMonoidalPullback_comp g' w).symm))))

/-- **The square must commute**: the exchange of two points is no map over the identity. -/
theorem not_isModulePullback_swap [Nontrivial k]
    (S : (qcModule (𝟙 (twoPoints k))).left ⟶
      (qcModule (𝟙 (twoPoints k))).left) :
    ¬ IsModulePullback (swap k) (𝟙 _) S := fun h => by
  obtain ⟨a, ha, ha'⟩ := exists_twisted_kernel k
  have hI := isMonoidalFunctor_associativeFunctor_qcPullback (𝟙 (twoPoints k))
  obtain ⟨m, hm⟩ := exists_module_vertex hI.2.1.isCoCartesianFibration hI.2.2.1 a.1
    ((vertex_mem_fibre_iff _ _ _).1 a.2)
  refine ha' ?_
  have e := congrArg (fun F => (pullbackFunctor (atPoint k false)).app _ (F.app (op ⦋0⦌) m))
    (comm_isModulePullback h)
  have e₁ (f : twoPoints k ⟶ twoPoints k) :
      (pullbackFunctor (atPoint k false)).app _
        (((qcModule (𝟙 (twoPoints k))).hom ≫ pullbackFunctor f).app (op ⦋0⦌) m) =
      (pullbackFunctor (atPoint k false ≫ f)).app _ a.1 := by
    rw [show pullbackFunctor (atPoint k false ≫ f) = pullbackFunctor f ≫
      pullbackFunctor (atPoint k false) from qcMonoidalPullback_comp _ _]
    exact congrArg (fun x => (pullbackFunctor (atPoint k false)).app _
      ((pullbackFunctor f).app _ x)) hm
  have e₂ := (e₁ _).symm.trans (e.trans (e₁ _))
  rw [Category.comp_id, Category.comp_id, Category.comp_id, atPoint_swap] at e₂
  exact e₂ ▸ ha

/-- **The map of sources matters**: over the point, the pullbacks to the two points of a prestack
with two points differ. -/
theorem ne_isModulePullback_atPoint [Nontrivial k]
    {S S' : (qcModule (toPoint (twoPoints k))).left ⟶
      (qcModule (𝟙 (point k))).left}
    (h : IsModulePullback (atPoint k true) (𝟙 _) S)
    (h' : IsModulePullback (atPoint k false) (𝟙 _) S') : S ≠ S' := by
  rintro rfl
  obtain ⟨a, ha, ha'⟩ := exists_twisted_kernel k
  have hI := isMonoidalFunctor_associativeFunctor_qcPullback (toPoint (twoPoints k))
  have e := (source_isModulePullback h).symm.trans (source_isModulePullback h')
  have hE := ModuleAlong.isEquivalence_fibreSource_zero hI.1 hI.2.1 hI.2.2.1
  obtain ⟨h₁, h₂, G, h₃, h₄⟩ := id hE
  let P (b : Bool) := fibreMap (pullbackFunctor (atPoint k b))
    (isMonoidalFunctor_associativeFunctor_qcPullback (atPoint k b)).2.2.1 (NDelta.corolla 1)
  have e' (b : Bool) : (ModuleAlong.fibreSource hI.2.2.1 0 ≫ P b) ≫ Subcomplex.ι _ =
      Subcomplex.ι _ ≫ (markedEdge (toPoint (twoPoints k)) ≫ arrowEnd _ 0) ≫
        pullbackFunctor (atPoint k b) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ModuleAlong.fibreSource_ι _ 0)).trans
        (Category.assoc _ _ _))))
  have e₁ : ModuleAlong.fibreSource hI.2.2.1 0 ≫ P true =
      ModuleAlong.fibreSource hI.2.2.1 0 ≫ P false :=
    (cancel_mono (Subcomplex.ι _)).1 ((e' true).trans ((congrArg (_ ≫ ·) e).trans (e' false).symm))
  have hp := (isMonoidalFunctor_associativeFunctor_qcPullback (𝟙 (point k))).1
  have := hp.isCoCartesianFibration.1
  have := quasicategory_fibre (associativeMonoidal (qcProj (point k))) (NDelta.corolla 1)
  have t (b : Bool) : AreNaturallyEquivalent (G ≫ ModuleAlong.fibreSource hI.2.2.1 0 ≫ P b) (P b) :=
    h₄.comp_right (P b)
  have e₂ : AreNaturallyEquivalent (P false) (P true) := (t false).symm.trans (e₁ ▸ t true)
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent e₂ a
  exact ha' (isUnitVertex_of_iso i ha)

/-- Over the identity it is the map of tensored infinity-categories induced by `v^*`. -/
theorem isModulePullback_id_iff {g' : U' ⟶ V} {S : (qcModule g).left ⟶ (qcModule g').left} :
    IsModulePullback v (𝟙 V) S ↔ IsInducedModuleMap (associativeMonoidal (qcProj U))
      (associativeMonoidal (qcProj U')) (pullbackFunctor g) (pullbackFunctor g')
      (pullbackFunctor v) S := by
  have e : (qcModule g).hom ≫ pullbackFunctor (𝟙 V) = (qcModule g).hom :=
    (congrArg (_ ≫ ·) (associativeFunctor_qcPullback_id V)).trans
      (Category.comp_id _)
  exact ⟨fun h => ⟨h.1.trans e, h.2⟩, fun h => ⟨h.1.trans e.symm, h.2⟩⟩

/-- **Over the identity it is linear.** -/
theorem isLinearFunctor_of_isModulePullback {g' : U' ⟶ V}
    {S : (qcModule g).left ⟶ (qcModule g').left} (h : IsModulePullback v (𝟙 V) S) :
    IsLinearFunctor (associativeMonoidal (qcProj V)) (qcModule g).hom (qcModule g').hom S :=
  h.isLinearFunctor

/-- **Along the identity it restricts the action**: sheaves on `U` over those on `V` are the base
change along `w^*` of sheaves on `U` over those on `V'`. -/
theorem isPullback_of_isModulePullback {g' : U ⟶ V'}
    {S : (qcModule (g' ≫ w)).left ⟶ (qcModule g').left} (h : IsModulePullback (𝟙 U) w S) :
    IsPullback S (qcModule (g' ≫ w)).hom (qcModule g').hom (pullbackFunctor w) :=
  h.isPullback rfl

end Pullback

end FurtherTheory.QCModuleSanity
