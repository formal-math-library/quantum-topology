import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic.FreeCategory
import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic.Sanity

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {N V : SSet.{u}}

/-- The empty simplicial set has no simplices. -/
lemma FreeCategorySanity.emptySSet_isEmpty (n : SimplexCategoryᵒᵖ) :
    IsEmpty (enrichedBasicEmptySSet.{u}.obj n) :=
  ⟨fun x => by simpa only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] using x.2⟩

/-- Over the identity, `Fun_S(A, S)` has at most one simplex in each degree. -/
lemma FreeCategorySanity.subsingleton_relativeFunctorSpace_id {A S : SSet.{u}} (f : A ⟶ S)
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((relativeFunctorSpace f (𝟙 S)).obj n) := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨n⟩ := n
  refine ⟨fun x y => yonedaEquiv.symm.injective ?_⟩
  have key : ∀ z : (relativeFunctorSpace f (𝟙 S)) _⦋n⦌, yonedaEquiv.symm z ≫ pullback.fst _ _ =
      yonedaEquiv.symm z ≫ pullback.snd _ _ ≫ const (yonedaEquiv (curry (fst A Δ[0] ≫ f))) :=
    fun z => by
      rw [← pullback.condition, ((congrArg (pullback.fst ((ihom A).map (𝟙 S))
        (const (yonedaEquiv (curry (fst A Δ[0] ≫ f)))) ≫ ·)
          (CategoryTheory.Functor.map_id (ihom A) S)).trans (Category.comp_id _))]
  have hs : yonedaEquiv.symm x ≫ pullback.snd _ _ = yonedaEquiv.symm y ≫ pullback.snd _ _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  apply pullback.hom_ext
  · rw [key, key, ← Category.assoc, hs, Category.assoc]
  · exact hs

/-- If every set of `n`-simplices of `X` has at most one element, then so does every set
of `n`-simplices of a simplicial subset `A` of `X`. -/
lemma FreeCategorySanity.subsingleton_subcomplex {X : SSet.{u}} (A : X.Subcomplex)
    (h : ∀ n, Subsingleton (X.obj n)) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((A : SSet.{u}).obj n) :=
  ⟨fun a b => Subtype.ext ((h n).elim _ _)⟩

/-- `Alg_{Δ_Sᵒᵖ}(Δᵒᵖ)` has at most one simplex in each degree. -/
lemma FreeCategorySanity.subsingleton_categories (S : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((enrichedCategoriesOn S (𝟙 deltaOpNerve.{u})).obj n) :=
  SSet.FreeCategorySanity.subsingleton_subcomplex _
    (SSet.FreeCategorySanity.subsingleton_relativeFunctorSpace_id _) n

/-- `Graph∞(*)_S` has at most one simplex in each degree. -/
lemma FreeCategorySanity.subsingleton_graphs (S : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((enrichedGraphsOn S (𝟙 deltaOpNerve.{u})).obj n) :=
  SSet.FreeCategorySanity.subsingleton_subcomplex _
    (SSet.FreeCategorySanity.subsingleton_relativeFunctorSpace_id _) n

/-- The fibre of the identity has at most one simplex in each degree. -/
lemma FreeCategorySanity.subsingleton_fiber_id {X : SSet.{u}} (x : X _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((fiber (𝟙 X) x).obj n) := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨n⟩ := n
  refine ⟨fun a b => yonedaEquiv.symm.injective ?_⟩
  have key : ∀ z : (fiber (𝟙 X) x) _⦋n⦌, yonedaEquiv.symm z ≫ pullback.fst _ _ =
      yonedaEquiv.symm z ≫ pullback.snd _ _ ≫ const x :=
    fun z => by rw [← pullback.condition, Category.comp_id]
  have hs : yonedaEquiv.symm a ≫ pullback.snd _ _ = yonedaEquiv.symm b ≫ pullback.snd _ _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  apply pullback.hom_ext
  · rw [key, key, ← Category.assoc, hs, Category.assoc]
  · exact hs

/-- A simplicial set with a vertex and at most one simplex in each degree is a
quasicategory. -/
lemma FreeCategorySanity.quasicategory_of_subsingleton {X : SSet.{u}} (x : X _⦋0⦌)
    (h : ∀ n, Subsingleton (X.obj n)) : X.Quasicategory :=
  ⟨fun _ _ σ₀ _ _ => ⟨stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm x, by
    ext n t; exact (h n).elim _ _⟩⟩

/-- Two maps into a simplicial set with at most one simplex in each degree agree. -/
lemma FreeCategorySanity.hom_ext_of_subsingleton {X Y : SSet.{u}} (h : ∀ n, Subsingleton (Y.obj n))
    (f g : X ⟶ Y) : f = g := by
  ext n t; exact (h n).elim _ _

/-- An adjunction of quasicategories from 2-isomorphisms `𝟙 ≅ f ≫ g`, `g ≫ f ≅ 𝟙`. -/
def FreeCategorySanity.adjunctionOfIso {A B : QCat.{u}} {f : A ⟶ B} {g : B ⟶ A} (η : 𝟙 A ≅ f ≫ g)
    (ε : g ≫ f ≅ 𝟙 B) : Bicategory.Adjunction f g :=
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  { unit := e.unit.hom
    counit := e.counit.hom
    left_triangle := e.left_triangle_hom
    right_triangle := e.right_triangle_hom }

/-- Every vertex of the fibre of the identity over `x` lies over `x`. -/
lemma FreeCategorySanity.fiber_id_fst {X : SSet.{u}} (x : X _⦋0⦌) (w : (fiber (𝟙 X) x) _⦋0⦌) :
    (pullback.fst (𝟙 X) (const (X := Δ[0]) x)).app _ w = x := by
  have := congrArg (fun φ => φ.app _ w) (pullback.condition (f := 𝟙 X) (g := const (X := Δ[0]) x))
  simpa only [Category.comp_id, comp_const, const_app, Fin.isValue, SimplexCategory.const_eq_id,
    op_id, CategoryTheory.Functor.map_id, id_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    using this

/-- Maps into fibres of the identity over equal vertices agree after the inclusion. -/
lemma FreeCategorySanity.fiber_id_comp_fst {X A : SSet.{u}} {x x' : X _⦋0⦌} (hx : x = x')
    (g : A ⟶ fiber (𝟙 X) x) (g' : A ⟶ fiber (𝟙 X) x') :
    g ≫ pullback.fst (𝟙 X) (const (X := Δ[0]) x) =
      g' ≫ pullback.fst (𝟙 X) (const (X := Δ[0]) x') := by
  subst hx
  have k : ∀ h : A ⟶ fiber (𝟙 X) x, h ≫ pullback.fst (𝟙 X) (const (X := Δ[0]) x) =
      (h ≫ pullback.snd _ _) ≫ const x :=
    fun h => by rw [Category.assoc, ← pullback.condition, Category.comp_id]
  rw [k, k, stdSimplex.isTerminalObj₀.hom_ext (g ≫ _) (g' ≫ _)]

/-- The fibre of `V^⊗ = Δᵒᵖ` over `[1]`, as a quasicategory (a point). -/
lemma FreeCategorySanity.quasicategory_fiber_id_one :
    (fiber (𝟙 deltaOpNerve.{u}) (deltaOpVertex 1)).Quasicategory :=
  SSet.FreeCategorySanity.quasicategory_of_subsingleton (fiberIdVertex _)
    (SSet.FreeCategorySanity.subsingleton_fiber_id _)

/-- Any two free V-∞-category adjunctions on `S` have the same forgetful functor: `U = τ*` is
pinned; fails if `U` is any functor.
Catalogue: ht-con-free-v-category-on-a-graph. -/
theorem FreeEnrichedCategoryAdjunction.forget_eq_forget {S : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}
    (F G : FreeEnrichedCategoryAdjunction S q) : F.forget = G.forget :=
  ObjectProperty.hom_ext _
    ((cancel_mono (Subcomplex.ι _)).1 (F.forget_spec.trans G.forget_spec.symm))

/-- The free V-∞-category functor is unique up to isomorphism (uniqueness of LEFT adjoints of
`τ*`); fails if `F` is a right adjoint, or if `U` is not pinned.
Catalogue: ht-con-free-v-category-on-a-graph. -/
theorem FreeEnrichedCategoryAdjunction.nonempty_free_iso {S : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}
    (F G : FreeEnrichedCategoryAdjunction S q) :
    Nonempty (@Iso (_ ⟶ _) (Bicategory.homCategory _ _) F.free G.free) :=
  ⟨((Bicategory.conjugateIsoEquiv F.adj G.adj).symm (eqToIso (forget_eq_forget F G))).symm⟩

/-- Evaluation at `(a, b)` is pinned as a functor (on all simplices, not only on vertices): any
two single-morphism data at `(a, b)` have the same `eval`, given a vertex over the pair.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem SingleMorphismFunctor.eval_eq_eval {S : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}
    {a b : S _⦋0⦌} (F G : SingleMorphismFunctor S q a b)
    (y : (trivialGeneralizedOperad (operatorsOnSpace S)) _⦋0⦌)
    (hy : IsObjectPair ((trivialGeneralizedOperadι (operatorsOnSpace S)).app _ y) a b) :
    F.eval = G.eval :=
  ObjectProperty.hom_ext _ (pullback.hom_ext ((F.eval_spec y hy).trans (G.eval_spec y hy).symm)
    (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- `single` is unique up to isomorphism (uniqueness of LEFT adjoints of evaluation); fails if
`single` is a right adjoint, or if `eval` is pinned on vertices only.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem SingleMorphismFunctor.nonempty_single_iso {S : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}
    {a b : S _⦋0⦌} (F G : SingleMorphismFunctor S q a b)
    (y : (trivialGeneralizedOperad (operatorsOnSpace S)) _⦋0⦌)
    (hy : IsObjectPair ((trivialGeneralizedOperadι (operatorsOnSpace S)).app _ y) a b) :
    Nonempty (@Iso (_ ⟶ _) (Bicategory.homCategory _ _) F.single G.single) :=
  ⟨((Bicategory.conjugateIsoEquiv F.adj G.adj).symm (eqToIso (eval_eq_eval F G y hy))).symm⟩

/-- The free V-∞-category adjunction for `V = *` on any space `S`: both sides are points.
Degenerate. -/
def terminalFreeEnrichedCategoryAdjunction (S : SSet.{u}) :
    FreeEnrichedCategoryAdjunction S (𝟙 deltaOpNerve.{u}) where
  qcGraphs := (terminalGraphsQCat S).2
  qcCategories := (terminalCategoriesQCat S).2
  free := terminalFree S
  forget := terminalForget S
  forget_spec := SSet.FreeCategorySanity.hom_ext_of_subsingleton
    (SSet.FreeCategorySanity.subsingleton_relativeFunctorSpace_id _) _ _
  adj := SSet.FreeCategorySanity.adjunctionOfIso
    (eqToIso (ObjectProperty.hom_ext _ (SSet.FreeCategorySanity.hom_ext_of_subsingleton
      (SSet.FreeCategorySanity.subsingleton_graphs _) _ _)))
    (eqToIso (ObjectProperty.hom_ext _ (SSet.FreeCategorySanity.hom_ext_of_subsingleton
      (SSet.FreeCategorySanity.subsingleton_categories _) _ _)))

/-- The free V-∞-category adjunction for `V = *` on the point: both sides are points.
Degenerate. -/
def pointFreeEnrichedCategoryAdjunction :
    FreeEnrichedCategoryAdjunction (Δ[0] : SSet.{u}) (𝟙 deltaOpNerve.{u}) :=
  terminalFreeEnrichedCategoryAdjunction Δ[0]

/-- For `V = *` the free and forgetful functors of any free V-∞-category adjunction are mutually
inverse (both sides are points), on every space `S`.
Catalogue: ht-con-free-v-category-on-a-graph. -/
theorem FreeEnrichedCategoryAdjunction.free_forget_terminal {S : SSet.{u}}
    (F : FreeEnrichedCategoryAdjunction S (𝟙 deltaOpNerve.{u})) :
    F.free ≫ F.forget = 𝟙 _ ∧ F.forget ≫ F.free = 𝟙 _ :=
  ⟨ObjectProperty.hom_ext _ (SSet.FreeCategorySanity.hom_ext_of_subsingleton
      (SSet.FreeCategorySanity.subsingleton_graphs _) _ _),
    ObjectProperty.hom_ext _ (SSet.FreeCategorySanity.hom_ext_of_subsingleton
      (SSet.FreeCategorySanity.subsingleton_categories _) _ _)⟩

/-- Single-morphism data for `V = *` on a space `S`, at a pair `(a, b)`: all ∞-categories are
points.
Degenerate. -/
def terminalSingleMorphismFunctor (S : SSet.{u}) (a b : S _⦋0⦌) :
    SingleMorphismFunctor S (𝟙 deltaOpNerve.{u}) a b where
  free := terminalFreeEnrichedCategoryAdjunction S
  qcFibre := SSet.FreeCategorySanity.quasicategory_fiber_id_one
  eval := ObjectProperty.homMk (const (fiberIdVertex _))
  eval_spec y h := by
    have hv : (trivialGeneralizedOperadProj (operatorsOnSpace S)).app _ y = deltaOpVertex 1 := by
      change (pullback.snd _ _ ≫ inertDeltaOpInclusion).app _ y = _
      rw [← pullback.condition]
      exact h.1
    rw [← Category.assoc]
    exact SSet.FreeCategorySanity.fiber_id_comp_fst hv.symm _ _
  single := ObjectProperty.homMk (const (terminalGraph S))
  adj := SSet.FreeCategorySanity.adjunctionOfIso
    (eqToIso (ObjectProperty.hom_ext _ (SSet.FreeCategorySanity.hom_ext_of_subsingleton
      (SSet.FreeCategorySanity.subsingleton_fiber_id _) _ _)))
    (eqToIso (ObjectProperty.hom_ext _ (SSet.FreeCategorySanity.hom_ext_of_subsingleton
      (SSet.FreeCategorySanity.subsingleton_graphs _) _ _)))

/-- Single-morphism data for `V = *` on the two-point set `{a, b}`. Degenerate. -/
def twoPointSingleMorphismFunctor :
    SingleMorphismFunctor enrichedBasicTwoPoint.{u} (𝟙 deltaOpNerve.{u}) twoPointA twoPointB :=
  terminalSingleMorphismFunctor _ _ _

/-- The identity morphism of `[1]_V = Σ(I_V)` for `V = *` on the two-point set `{a, b}` (the unit
`[1]`). Degenerate. -/
def twoPointMorphism : CategoricalAlgebraOnSpace.Morphism isSetOfObjects_twoPoint twoPoint_ne
    twoPoint_cases twoPointSingleMorphismFunctor.{u}
    ⟨enrichedBasicTwoPoint, inferInstance, (twoPointSingleMorphismFunctor.single ≫
      twoPointSingleMorphismFunctor.free.free).hom.app _ (fiberIdVertex (deltaOpVertex 1))⟩ where
  unit := fiberIdVertex (deltaOpVertex 1)
  isUnit := by rw [SSet.FreeCategorySanity.fiber_id_fst]; exact isMonoidalUnit_id
  hom := CategoricalAlgebraOnSpace.idHom _

/-- For `V = *` and `[1]_V` on the two-point set, a V-∞-category `C` has a morphism iff it has an
object (identities are morphisms); fails if the label need not be a unit of `V`.
Catalogue: ht-def-morphism-hom-in-an-enriched-category. -/
theorem nonempty_morphism_terminal_iff
    (F : SingleMorphismFunctor enrichedBasicTwoPoint.{u} (𝟙 deltaOpNerve.{u}) twoPointA twoPointB)
    (C : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) :
    Nonempty (CategoricalAlgebraOnSpace.Morphism isSetOfObjects_twoPoint twoPoint_ne
      twoPoint_cases F C) ↔ Nonempty (C.obj _⦋0⦌) := by
  constructor
  · rintro ⟨m⟩
    exact ⟨m.hom.map.app _ twoPointA⟩
  · rintro ⟨x⟩
    exact ⟨⟨fiberIdVertex (deltaOpVertex 1),
      by rw [SSet.FreeCategorySanity.fiber_id_fst]; exact isMonoidalUnit_id,
      terminalHomOf _ C (const x)⟩⟩

/-- Non-instance: the V-∞-category with no objects has no morphisms (`V = *`).
Catalogue: ht-def-morphism-hom-in-an-enriched-category. -/
theorem isEmpty_morphism_terminalCategoricalAlgebra_empty
    (F : SingleMorphismFunctor enrichedBasicTwoPoint.{u} (𝟙 deltaOpNerve.{u}) twoPointA twoPointB) :
    IsEmpty (CategoricalAlgebraOnSpace.Morphism isSetOfObjects_twoPoint twoPoint_ne twoPoint_cases F
      (terminalCategoricalAlgebra enrichedBasicEmptySSet.{u})) :=
  ⟨fun m => (SSet.FreeCategorySanity.emptySSet_isEmpty _).false (m.hom.map.app _ twoPointA)⟩

/-- `Δ[1]` is not a set (its nondegenerate edge is not constant). -/
theorem FreeCategorySanity.not_isSetOfObjects_stdSimplex_one :
    ¬ IsSetOfObjects (Δ[1] : SSet.{u}) := by
  intro h
  obtain ⟨y, hy⟩ := h 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have h0 := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) hy
  have h1 := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 1) hy
  exact absurd (h0.symm.trans h1) (by decide)

/-- The two vertices of `Δ[1]` are distinct. -/
theorem FreeCategorySanity.stdSimplex_one_vertex_ne :
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) ≠ stdSimplex.obj₀Equiv.symm 1 :=
  stdSimplex.obj₀Equiv.symm.injective.ne (by decide)

/-- Every vertex of `Δ[1]` is one of its two vertices. -/
theorem FreeCategorySanity.stdSimplex_one_vertex_cases (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    x = stdSimplex.obj₀Equiv.symm 0 ∨ x = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  exacts [Or.inl rfl, Or.inr rfl]

/-- `ULift.up` of distinct elements of `Fin 3` are distinct. -/
theorem FreeCategorySanity.ulift_up_ne {i j : Fin 3} (h : i ≠ j) :
    (ULift.up i : ULift.{u} (Fin 3)) ≠ ULift.up j :=
  fun e => h (congrArg ULift.down e)

/-- There are a set `S` and vertices `a = b` covering it with single-morphism data at `(a, b)`
but no `Σ`-datum at `(a, b)`: `Σ` needs two distinct objects; fails if `a = b` is allowed (as in
`SingleMorphismFunctor`, where `S = *` gives the free associative algebra).
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem SigmaFunctor.exists_isEmpty_of_eq :
    ∃ (S : SSet.{u}) (a b : S _⦋0⦌), a = b ∧ IsSetOfObjects S ∧ (∀ x : S _⦋0⦌, x = a ∨ x = b) ∧
      Nonempty (SingleMorphismFunctor S (𝟙 deltaOpNerve.{u}) a b) ∧
      IsEmpty (SigmaFunctor S (𝟙 deltaOpNerve.{u}) a b) :=
  ⟨(Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Unit), ULift.up (), ULift.up (), rfl,
    fun _ x => ⟨x, rfl⟩, fun _ => Or.inl rfl, ⟨terminalSingleMorphismFunctor _ _ _⟩,
    ⟨fun F => F.ne rfl⟩⟩

/-- There are a space `S` that is not a set and vertices `a ≠ b` covering it with single-morphism
data at `(a, b)` but no `Σ`-datum: `Σ` needs a discrete space of objects; fails if `S` may be
any simplicial set (`S = Δ[1]`).
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem SigmaFunctor.exists_isEmpty_of_not_isSetOfObjects :
    ∃ (S : SSet.{u}) (a b : S _⦋0⦌), ¬ IsSetOfObjects S ∧ a ≠ b ∧
      (∀ x : S _⦋0⦌, x = a ∨ x = b) ∧
      Nonempty (SingleMorphismFunctor S (𝟙 deltaOpNerve.{u}) a b) ∧
      IsEmpty (SigmaFunctor S (𝟙 deltaOpNerve.{u}) a b) :=
  ⟨Δ[1], stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1,
    SSet.FreeCategorySanity.not_isSetOfObjects_stdSimplex_one,
    SSet.FreeCategorySanity.stdSimplex_one_vertex_ne,
    SSet.FreeCategorySanity.stdSimplex_one_vertex_cases, ⟨terminalSingleMorphismFunctor _ _ _⟩,
    ⟨fun F => SSet.FreeCategorySanity.not_isSetOfObjects_stdSimplex_one F.isSetOfObjects⟩⟩

/-- There are a set `S` with a vertex other than `a ≠ b` and single-morphism data at `(a, b)` but
no `Σ`-datum: `Σ` needs exactly two objects; fails if `S` may have a third vertex.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem SigmaFunctor.exists_isEmpty_of_third_vertex :
    ∃ (S : SSet.{u}) (a b : S _⦋0⦌), IsSetOfObjects S ∧ a ≠ b ∧ (∃ x : S _⦋0⦌, x ≠ a ∧ x ≠ b) ∧
      Nonempty (SingleMorphismFunctor S (𝟙 deltaOpNerve.{u}) a b) ∧
      IsEmpty (SigmaFunctor S (𝟙 deltaOpNerve.{u}) a b) :=
  ⟨(Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin 3)), ULift.up 0, ULift.up 1,
    fun _ x => ⟨x, rfl⟩, SSet.FreeCategorySanity.ulift_up_ne (by decide),
    ⟨ULift.up 2, SSet.FreeCategorySanity.ulift_up_ne (by decide),
      SSet.FreeCategorySanity.ulift_up_ne (by decide)⟩,
    ⟨terminalSingleMorphismFunctor _ _ _⟩,
    ⟨fun F => (F.eq_or_eq (ULift.up 2)).elim (SSet.FreeCategorySanity.ulift_up_ne (by decide))
      (SSet.FreeCategorySanity.ulift_up_ne (by decide))⟩⟩

/-- `Σ = single ≫ τ_!` is unique up to isomorphism (left adjoints of evaluation at `(a, b)` and
of `τ*` are), given a vertex over the pair; fails if `single` or `τ_!` is a right adjoint.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem SigmaFunctor.nonempty_sigma_iso {S : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}
    {a b : S _⦋0⦌} (F G : SigmaFunctor S q a b)
    (y : (trivialGeneralizedOperad (operatorsOnSpace S)) _⦋0⦌)
    (hy : IsObjectPair ((trivialGeneralizedOperadι (operatorsOnSpace S)).app _ y) a b) :
    Nonempty (@Iso (_ ⟶ _) (Bicategory.homCategory _ _) F.sigma G.sigma) :=
  ⟨Bicategory.whiskerRightIso
      (SingleMorphismFunctor.nonempty_single_iso F.toSingleMorphismFunctor
        G.toSingleMorphismFunctor y hy).some F.free.free ≪≫
    Bicategory.whiskerLeftIso G.single
      (FreeEnrichedCategoryAdjunction.nonempty_free_iso F.free G.free).some⟩

/-- `ΣV ∈ Algcat(V)` has exactly two objects; fails if `a = b` or a third vertex is allowed.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem SigmaFunctor.exists_sigmaObj_two_objects {S : SSet.{u}} [S.KanComplex]
    {q : V ⟶ deltaOpNerve.{u}} {a b : S _⦋0⦌} (F : SigmaFunctor S q a b)
    (v : (fiber q (deltaOpVertex 1)) _⦋0⦌) :
    ∃ x y : (F.sigmaObj v).obj _⦋0⦌, x ≠ y ∧ ∀ z, z = x ∨ z = y :=
  ⟨a, b, F.ne, F.eq_or_eq⟩

/-- `Σ` for `V = *` on the two-point set `{a, b}`. Degenerate. -/
def twoPointSigmaFunctor :
    SigmaFunctor enrichedBasicTwoPoint.{u} (𝟙 deltaOpNerve.{u}) twoPointA twoPointB :=
  { toSingleMorphismFunctor := terminalSingleMorphismFunctor _ _ _
    isSetOfObjects := isSetOfObjects_twoPoint
    ne := twoPoint_ne
    eq_or_eq := twoPoint_cases }

end SSet
