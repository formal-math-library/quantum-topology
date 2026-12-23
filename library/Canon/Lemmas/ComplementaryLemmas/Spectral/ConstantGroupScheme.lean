import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.FiniteGroups
import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.PowerFunctor
import Canon.Lemmas.ComplementaryLemmas.CartierDuality.Corepresented
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.ForgetLimits

/-!
# Constant finite group schemes over an `E∞`-ring

Let `M` be a finite abelian group and `A` an `E∞`-ring. For finite sets `S` and `T` the algebra
`A^{S × T}` is the tensor product of `A^S` and `A^T`, so the operations of `M` make `A^M` a
commutative cogroup in `A`-algebras. It corepresents the constant group scheme of `M`, which is
finite flat (Hopkins–Lurie, *Ambidexterity in K(n)-local stable homotopy theory*, Definition 5.3.8).

## Main definitions and results

* `ComplementaryLemmas.ConstantGroupScheme.functions`: the algebra `A^T` of functions on a set `T`.
* `ComplementaryLemmas.ConstantGroupScheme.groupScheme`: the constant group scheme.
* `ComplementaryLemmas.ConstantGroupScheme.isFiniteFlatGroupScheme_groupScheme`: it is finite flat.
* `ComplementaryLemmas.ConstantGroupScheme.not_vertexIso_groupScheme`: it is not trivial.
* `ComplementaryLemmas.ConstantGroupScheme.exists_injective_points`: `M` embeds in the group of its points.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits
open InfinityCat InfinityCat.DiscreteDiagram InfinityFoundations AlgebraicGeometry.Spectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.ConstantGroupScheme

open AlgebraCoproducts

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Maps from the powers of an object to another form a commutative group. -/
theorem isSegalCommGroup_of_isLeftAdjoint {M : Type w} [AddCommGroup M] [Finite M]
    {D : SSet.{w + 1}} [Quasicategory D] {F F' : infinityCategoryOfSpaces.{w} ⟶ D.op}
    {R : D.op ⟶ infinityCategoryOfSpaces.{w}}
    [Limits.PreservesFiniteProducts (FintypeCat.incl ⋙ hoPowers F)] (h : IsLeftAdjoint F' R) :
    IsSegalCommGroup (segalNerve (powers M) ≫ discreteMap ≫ F ≫ R) := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  obtain ⟨a⟩ := nonempty_adjunction_hoFunctor h
  let E : ((truncation 2).obj D.op).HomotopyCategory ⥤
      ((truncation 2).obj infinityCategoryOfSpaces.{w}).HomotopyCategory :=
    (hoFunctor.map R).toFunctor
  have : Limits.PreservesFiniteProducts E :=
    ⟨fun _ => a.rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
  have : Limits.PreservesFiniteProducts (FintypeCat.incl ⋙ nerveToHomotopyCategory _ ⋙
      (hoFunctor.map (discreteMap ≫ F ≫ R)).toFunctor) := by
    rw [Functor.map_comp, Functor.map_comp]
    exact Limits.comp_preservesFiniteProducts (FintypeCat.incl ⋙ hoPowers F) E
  exact isSegalCommGroup_finitePowers

variable (C : AlgebrasOver.{w})

/-- The functor of maps into an algebra has a left adjoint. -/
theorem exists_isLeftAdjoint (B : C.algebras _⦋0⦌) :
    ∃ F : infinityCategoryOfSpaces.{w} ⟶ SSet.op C.algebras,
      IsLeftAdjoint F (lift (𝟙 _) (SSet.const B) ≫ C.mapping) := by
  obtain ⟨⟨⟨_, hC⟩, -⟩, -⟩ := C.isModuleCategory.1
  obtain ⟨c, η, h⟩ := CochainAlgebras.exists_isUnitTransformation_mapsInto
    (CochainAlgebras.hasSmallLimits_commutativeAlgebras C.modules.isSymmetricMonoidal
      hC.hasSmallLimits) C.isClassified_mapping B
  exact ⟨_, η, h⟩

/-- The algebra `A^X` of cochains on a space `X`, the limit over `X` of the constant diagram `A`. -/
def cochains : infinityCategoryOfSpaces.{w} ⟶ SSet.op C.algebras :=
  (exists_isLeftAdjoint C C.base).choose

theorem isLeftAdjoint_cochains :
    IsLeftAdjoint (cochains C) (lift (𝟙 _) (SSet.const C.base) ≫ C.mapping) :=
  (exists_isLeftAdjoint C C.base).choose_spec

theorem vertexIso_cochains :
    VertexIso _ ((cochains C).app _ kanComplexNerve.point.{w}) (opObjEquiv.symm C.base) :=
  (CochainAlgebras.isColimitExtensionOfPoint_of_isLeftAdjoint C.isClassified_mapping
    (isLeftAdjoint_cochains C)).2

/-- The algebra `A^T` of functions on a set `T`. -/
def functions (T : Type w) : C.algebras _⦋0⦌ :=
  opObjEquiv ((cochains C).app _ (discreteMap.app _ (nerveEquiv.symm T)))

/-- The algebra `A^T` is the product of copies of `A` indexed by `T`. -/
theorem exists_isHomotopyProduct_functions (T : Type w) :
    ∃ e : ULift.{w + 1} T → Edge (functions C T) C.base, DiscreteDiagram.IsHomotopyProduct e :=
  exists_isHomotopyProduct (isLeftAdjoint_cochains C) (vertexIso_cochains C) T

/-- The algebra of functions on a finite set is finite flat. -/
theorem isFiniteFlat_functions (T : Type w) [Finite T] : C.IsFiniteFlat (functions C T) := by
  obtain ⟨e, he⟩ := exists_isHomotopyProduct_functions C T
  exact FinitePowers.isFiniteFlat C he

/-- For finite sets `S` and `T` the algebra `A^{S × T}` is the coproduct of `A^S` and `A^T`. -/
instance preservesFiniteProducts_cochains :
    Limits.PreservesFiniteProducts (FintypeCat.incl ⋙ hoPowers (cochains C)) := by
  obtain ⟨⟨⟨_, hC⟩, hT⟩, hst⟩ := C.isModuleCategory.1
  exact preservesFiniteProducts_hoPowers hst hC.1 hC.hasSmallLimits hT
    (FurtherNotions.exists_trivialAlgebra C.modules).choose_spec (isLeftAdjoint_cochains C)
    (vertexIso_cochains C)

variable (M : Type w) [AddCommGroup M]

/-- The functor `(B, ⟨n⟩) ↦ Map(A^{M^n}, B)`. -/
def points : C.algebras ⟶ (ihom CartierDuality.finPointed.{w + 1}).obj C.spaces :=
  curry ((segalNerve (powers M) ≫ discreteMap ≫ cochains C) ▷ C.algebras ≫ C.mapping)

theorem homOfVertex_points (B : C.algebras _⦋0⦌) :
    homOfVertex ((points C M).app _ B) = segalNerve (powers M) ≫ discreteMap ≫ cochains C ≫
      lift (𝟙 _) (SSet.const B) ≫ C.mapping := by
  let c : CartierDuality.finPointed.{w + 1} ⟶ SSet.op C.algebras :=
    segalNerve (powers M) ≫ discreteMap ≫ cochains C
  refine (LocalizationExistence.homOfVertex_curry_app _ _).trans ?_
  have h : c ≫ lift (𝟙 _) (SSet.const B) = lift c (SSet.const B) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
  rw [lift_whiskerRight_assoc, Category.id_comp, ← h]
  simp only [c, Category.assoc]

variable [Finite M]

/-- **The constant group scheme** of a finite abelian group `M`, the functor
`B ↦ Map(A^M, B)`. -/
def groupScheme : C.functors _⦋0⦌ :=
  diagramVertex (Subcomplex.lift (points C M) (by
    rintro n _ ⟨x, rfl⟩ f
    rw [← NatTrans.naturality_apply]
    obtain ⟨F, hF⟩ := exists_isLeftAdjoint C ((commutativeAlgebras C.modules.proj).map f.op x)
    exact (congrArg IsSegalCommGroup (homOfVertex_points C M _)).mpr
      (isSegalCommGroup_of_isLeftAdjoint hF)))

theorem omegaInfinityComp_groupScheme :
    C.omegaInfinityComp (groupScheme C M) = C.corepresented (functions C (Fin 1 → M)) := by
  have hv : (segalNerve (powers M)).app _ (finPointedVertex 1) =
      nerveEquiv.symm (Fin 1 → M) := ComposableArrows.ext₀ rfl
  refine (ihom_map_app_diagramVertex _ _).trans (Eq.trans (congrArg diagramVertex ?_)
    (diagramVertex_homOfVertex_eq (C.corepresented _)))
  rw [CartierDuality.homOfVertex_corepresented, functions, Equiv.symm_apply_apply, ← hv]
  refine (SSet.curry_comp_evalAt
    ((segalNerve (powers M) ≫ discreteMap ≫ cochains C) ▷ C.algebras ≫ C.mapping) _).trans ?_
  rw [lift_whiskerRight_assoc, SSet.const_comp]
  rfl

/-- **The constant group scheme is a finite flat group scheme.** -/
theorem isFiniteFlatGroupScheme_groupScheme : C.IsFiniteFlatGroupScheme (groupScheme C M) :=
  ⟨_, isFiniteFlat_functions C _,
    ⟨eqToIso (congrArg hoObj (omegaInfinityComp_groupScheme C M))⟩⟩

/-! ### The points of the constant group scheme -/

/-- If two projections of a power of an object agree, the object is zero. -/
theorem isZero_of_proj_eq {V : Type*} [Category* V] [HasZeroMorphisms V] {S : Type*} {X A : V}
    {p : S → (X ⟶ A)} (h : IsLimit (Fan.mk X p)) {s t : S} (hne : s ≠ t) (hp : p s = p t) :
    IsZero A := by
  classical
  let v : A ⟶ X := Fan.IsLimit.lift h fun r => if r = s then 𝟙 A else 0
  have h₁ : v ≫ p s = 𝟙 A := (Fan.IsLimit.fac h _ s).trans (if_pos rfl)
  have h₂ : v ≫ p t = 0 := (Fan.IsLimit.fac h _ t).trans (if_neg hne.symm)
  exact (IsZero.iff_id_eq_zero A).2 (h₁.symm.trans (hp ▸ h₂))

/-- The points of a finite set `T` are different maps from `A^T` to `A`, if `A` is not zero. -/
theorem injective_hoPowers_map (T : Type w) [Finite T]
    (hA : ¬ IsZero (hoObj ((commutativeAlgebraForget C.modules.proj).app _ C.base))) :
    Function.Injective fun t : T => (hoPowers (cochains C)).map (↾fun _ : PUnit.{w + 1} => t) := by
  obtain ⟨⟨⟨_, hC⟩, -⟩, hst⟩ := C.isModuleCategory.1
  let := hoPreadditive hst
  obtain ⟨α⟩ := nonempty_iso_hoPowers (vertexIso_cochains C)
  obtain ⟨l⟩ := nonempty_isLimit_hoPowers (isLeftAdjoint_cochains C) T
  obtain ⟨l'⟩ := nonempty_isLimit_hoForget hC.hasSmallLimits l
  intro s t h
  by_contra hne
  refine hA (IsZero.of_iso (isZero_of_proj_eq l' hne ?_) ((hoForget C.modules).mapIso α.symm))
  exact congrArg (fun g => (hoForget C.modules).map ((hoOp C.algebras).inv.map (Quiver.Hom.op g))) h

/-- **The constant group scheme is not trivial** if `M` and `A` are not: it is not corepresented by
`A`. -/
theorem not_vertexIso_groupScheme [Nontrivial M]
    (hA : ¬ IsZero (hoObj ((commutativeAlgebraForget C.modules.proj).app _ C.base))) :
    ¬ VertexIso _ (C.omegaInfinityComp (groupScheme C M)) (C.corepresented C.base) := by
  rw [omegaInfinityComp_groupScheme, CartierDuality.vertexIso_corepresented_iff]
  rintro ⟨i⟩
  obtain ⟨j⟩ := CartierDuality.vertexIso_op_iff.2 ⟨i⟩
  obtain ⟨k⟩ := vertexIso_cochains C
  obtain ⟨l⟩ := nonempty_iso_point.{w}
  obtain ⟨t⟩ := nonempty_isTerminal_hoPowers
    (FurtherNotions.exists_trivialAlgebra C.modules).choose_spec (vertexIso_cochains C)
  obtain ⟨m, m', h⟩ := exists_pair_ne M
  refine h (congrFun (injective_hoPowers_map C (Fin 1 → M) hA (a₁ := fun _ => m)
    (a₂ := fun _ => m') ?_) 0)
  exact (t.ofIso ((hoFunctor.map (cochains C)).toFunctor.mapIso l ≪≫ k ≪≫ j)).hom_ext _ _

/-- The value of the constant group scheme at an algebra. -/
theorem evalAt_groupScheme (B : C.algebras _⦋0⦌) :
    ((SSet.evalAt _ B).app _ (groupScheme C M)).1 = (points C M).app _ B :=
  congrArg (fun v : (C.connective : SSet.{w + 1}) _⦋0⦌ => v.1) (evalAt_app_diagramVertex _ B)

/-- If a left adjoint `L` is faithful on the points of the values of a functor `P` to sets, these
embed in the points of its values under the adjunction. -/
theorem exists_injective_natTrans {J B D : Type*} [Category* J] [Category.{w + 1} B] [Category* D]
    {L : B ⥤ D} {R : D ⥤ B} (a : L ⊣ R) (K : Type w ⥤ B) {c : B} (i : K.obj PUnit.{w + 1} ≅ c)
    (P : J ⥤ Type w) (h : ∀ n, Function.Injective fun t : P.obj n =>
      L.map (K.map (↾fun _ : PUnit.{w + 1} => t))) :
    ∃ τ : P ⋙ uliftFunctor.{w + 1} ⟶ (P ⋙ K ⋙ L ⋙ R) ⋙ coyoneda.obj (op c),
      ∀ n, Function.Injective (τ.app n) := by
  refine ⟨{
    app n := ↾fun x => i.inv ≫ a.homEquiv _ _ (L.map (K.map (↾fun _ : PUnit.{w + 1} => x.down)))
    naturality m n f := ?_ }, fun n x y hxy => ULift.ext _ _ (h n ((a.homEquiv _ _).injective
      ((cancel_epi i.inv).1 hxy)))⟩
  ext x
  refine (congrArg (i.inv ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (a.homEquiv_naturality_right _ _)
  exact congrArg (a.homEquiv _ _) ((congrArg L.map
    (K.map_comp (↾fun _ : PUnit.{w + 1} => x.down) (P.map f))).trans (L.map_comp _ _))

/-- **The group `M` embeds in the points of its constant group scheme** over `A`, if `A` is not
zero. -/
theorem exists_injective_points
    (hA : ¬ IsZero (hoObj ((commutativeAlgebraForget C.modules.proj).app _ C.base))) :
    ∃ τ : powers M ⋙ uliftFunctor.{w + 1} ⟶ segalHomFunctor
        (homOfVertex ((SSet.evalAt _ C.base).app _ (groupScheme C M)).1)
        (hoObj kanComplexNerve.point.{w}), ∀ n, Function.Injective (τ.app n) := by
  have : Quasicategory (SSet.op C.algebras) := JoyalHorn.quasicategory_op
  obtain ⟨a⟩ := nonempty_adjunction_hoFunctor (isLeftAdjoint_cochains C)
  obtain ⟨i⟩ := nonempty_iso_point.{w}
  have h : segalDiagram (homOfVertex ((SSet.evalAt _ C.base).app _ (groupScheme C M)).1) =
      powers M ⋙ hoDiscrete ⋙ (hoFunctor.map (cochains C)).toFunctor ⋙
        (hoFunctor.map (lift (𝟙 _) (SSet.const C.base) ≫ C.mapping)).toFunctor := by
    rw [evalAt_groupScheme, homOfVertex_points]
    refine (segalDiagram_segalNerve_comp.{w, w + 1} (powers M) _).trans ?_
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  rw [segalHomFunctor, h]
  exact exists_injective_natTrans a hoDiscrete i (powers M) fun n =>
    injective_hoPowers_map C (Fin n → M) hA

end ComplementaryLemmas.ConstantGroupScheme
