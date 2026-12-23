import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Basic
import Canon.CategoryTheory.Localization.RelativeCategory
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Topology.Homotopy.Equiv

universe w v u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace SimplexCategory

/-- The category `Δ_S = (Δ ↓ S)`: objects are `[n]` with a labelling `Fin (n + 1) → S`,
morphisms are maps of `Δ` over `S`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8.
Catalogue: qt-def-the-category-s-over-a-set-s. -/
abbrev OverSet (S : Type w) :=
  CostructuredArrow (forget SimplexCategory ⋙ uliftFunctor.{w}) S

/-- The object `(s₀, …, sₙ)` of `Δ_S`, with vertex `i` labelled `φ i`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8.
Catalogue: qt-def-the-category-s-over-a-set-s. -/
abbrev OverSet.mk {S : Type w} (n : ℕ) (φ : Fin (n + 1) → S) : OverSet S :=
  CostructuredArrow.mk (Y := ⦋n⦌) (TypeCat.ofHom fun i => φ i.down)

end SimplexCategory

namespace CategoryTheory

variable (M : Type u) [Category.{v} M]

/-- An `M`-enriched precategory `(S, X)`: a set `S` of objects and `X : Δ_Sᵒᵖ ⥤ M` with every
`X(s)` terminal.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
structure EnrichedPrecategory where
  /-- The set `S` of objects. -/
  Obj : Type w
  /-- The functor `X : Δ_Sᵒᵖ ⥤ M`. -/
  X : (SimplexCategory.OverSet Obj)ᵒᵖ ⥤ M
  /-- `X(s) = 1` for every object `s`. -/
  isTerminal : ∀ s : Obj, Nonempty (IsTerminal (X.obj (op (.mk 0 fun _ => s))))

namespace EnrichedPrecategory

variable {M}

/-- A morphism `(S, X) → (T, Y)`: a map `f : S → T` and `X ⟶ f*Y` over `Δ_Sᵒᵖ`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
structure Hom (A B : EnrichedPrecategory.{w} M) where
  /-- The map on objects. -/
  onObj : A.Obj → B.Obj
  /-- The natural transformation `X → f*Y`. -/
  app : A.X ⟶ (CostructuredArrow.map (TypeCat.ofHom onObj)).op ⋙ B.X

/-- `M`-enriched precategories and their morphisms.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
instance : Category (EnrichedPrecategory.{w} M) where
  Hom := Hom
  id A := ⟨id, 𝟙 A.X⟩
  comp f g := ⟨g.onObj ∘ f.onObj,
    f.app ≫ Functor.whiskerLeft (CostructuredArrow.map (TypeCat.ofHom f.onObj)).op g.app⟩
  id_comp f := by
    cases f; exact congrArg (Hom.mk _) (NatTrans.ext (funext fun _ => Category.id_comp _))
  comp_id f := by
    cases f; exact congrArg (Hom.mk _) (NatTrans.ext (funext fun _ => Category.comp_id _))
  assoc f g h := congrArg (Hom.mk _) (NatTrans.ext (funext fun _ => Category.assoc _ _ _))

/-- The Segal map `X(s₀,…,sₙ) → X(s₀,s₁) × ⋯ × X(sₙ₋₁,sₙ)`, restriction along the edges.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
noncomputable def segalMap [HasFiniteProducts M] (A : EnrichedPrecategory.{w} M)
    (x : SimplexCategory.OverSet A.Obj) : A.X.obj (op x) ⟶ ∏ᶜ fun i : Fin x.left.len =>
      A.X.obj (op (CostructuredArrow.mk
        ((forget SimplexCategory ⋙ uliftFunctor).map (mkOfSucc i) ≫ x.hom))) :=
  Pi.lift fun i => A.X.map (CostructuredArrow.homMk (mkOfSucc i) rfl).op

/-- The Segal condition: every Segal map with `n ≥ 2` is a weak equivalence.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
def IsSegal [HasFiniteProducts M] (W : MorphismProperty M) (A : EnrichedPrecategory.{w} M) :
    Prop :=
  ∀ x : SimplexCategory.OverSet A.Obj, 2 ≤ x.left.len → W (A.segalMap x)

/-- The simplicial set `[n] ↦ Σ_{φ : [n] → S} F(X(φ))`, levelwise `F` then `Seg(Set) → sSet`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.11.
Catalogue: qt-def-homotopy-category-functor-on-seg-m. -/
def nerve (F : M ⥤ Type w) : EnrichedPrecategory.{w} M ⥤ SSet.{w} where
  obj A :=
    { obj n := Σ φ : (forget SimplexCategory ⋙ uliftFunctor.{w}).obj n.unop ⟶ A.Obj,
        F.obj (A.X.obj (op (CostructuredArrow.mk φ)))
      map g := TypeCat.ofHom fun x => ⟨(forget SimplexCategory ⋙ uliftFunctor).map g.unop ≫ x.1,
        F.map (A.X.map (CostructuredArrow.homMk g.unop rfl).op) x.2⟩
      map_id _ := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨φ, x⟩ => ?_
        exact Sigma.ext rfl (heq_of_eq ((congrArg (fun h => F.map h x) (A.X.map_id _)).trans
          (Functor.map_id_apply F _ x)))
      map_comp g g' := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨φ, x⟩ => Sigma.ext rfl (heq_of_eq ?_)
        let φ' := (forget SimplexCategory ⋙ uliftFunctor).map g.unop ≫ φ
        exact Functor.map_comp_apply (A.X ⋙ F)
          (CostructuredArrow.homMk (f := .mk φ') (f' := .mk φ) g.unop rfl).op
          (CostructuredArrow.homMk (f := .mk ((forget SimplexCategory ⋙ uliftFunctor).map g'.unop ≫
            φ')) (f' := .mk φ') g'.unop rfl).op x }
  map {A B} f :=
    { app _ := TypeCat.ofHom fun x => ⟨x.1 ≫ TypeCat.ofHom f.onObj,
        F.map (f.app.app (op (CostructuredArrow.mk x.1))) x.2⟩
      naturality _ _ g := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨φ, x⟩ => Sigma.ext rfl (heq_of_eq ?_)
        let hA := (CostructuredArrow.homMk (f := .mk ((forget SimplexCategory ⋙
          uliftFunctor).map g.unop ≫ φ)) (f' := .mk φ) g.unop rfl).op
        exact (Functor.map_comp_apply F (A.X.map hA) _ x).symm.trans
          ((congrArg (fun h => F.map h x) (f.app.naturality hA)).trans
            (Functor.map_comp_apply F _ _ x)) }
  map_id _ := by
    ext1 n; refine ConcreteCategory.hom_ext _ _ fun ⟨φ, x⟩ => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_id_apply F _ x))
  map_comp _ _ := by
    ext1 n; refine ConcreteCategory.hom_ext _ _ fun ⟨φ, x⟩ => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_comp_apply F _ _ x))

end EnrichedPrecategory

/-- The category `Seg(M)` of `M`-enriched Segal categories (full subcategory).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
abbrev EnrichedSegalCategory {M : Type u} [Category.{v} M] [HasFiniteProducts M]
    (W : MorphismProperty M) :=
  ObjectProperty.FullSubcategory (EnrichedPrecategory.IsSegal.{w} W)

namespace EnrichedSegalCategory

variable {M : Type u} [Category.{v} M] [HasFiniteProducts M] {W : MorphismProperty M}

/-- The homotopy category functor `h : Seg(M) → Cat`: `π₀` levelwise, then the homotopy category
of the resulting simplicial set (objects `S`, morphisms `a → b` the set `π₀ X(a,b)`).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.11.
Catalogue: qt-def-homotopy-category-functor-on-seg-m. -/
def homotopyCategoryFunctor (S : SegalicRelativeCategory.{w} W) :
    EnrichedSegalCategory.{w} W ⥤ Cat.{w, w} :=
  ObjectProperty.ι _ ⋙ EnrichedPrecategory.nerve S.π₀ ⋙ SSet.hoFunctor

/-- Weak equivalences of `Seg(M)`: `hf` is an equivalence and each `X(a,b) → Y(fa,fb)` is in `W`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.12.
Catalogue: qt-def-weak-equivalence-of-m-enriched-segal-categories. -/
def weakEquivalences (S : SegalicRelativeCategory.{w} W) :
    MorphismProperty (EnrichedSegalCategory.{w} W) := fun A _ f =>
  ((homotopyCategoryFunctor S).map f).toFunctor.IsEquivalence ∧
    ∀ a b : A.obj.Obj, W (f.hom.app.app (op (.mk 1 ![a, b])))

/-- `π₀ : Seg(M) → Set`, the isomorphism classes of objects of `hX`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.12.
Catalogue: qt-def-weak-equivalence-of-m-enriched-segal-categories. -/
def π₀ (S : SegalicRelativeCategory.{w} W) : EnrichedSegalCategory.{w} W ⥤ Type w :=
  homotopyCategoryFunctor S ⋙ isomorphismClasses

end EnrichedSegalCategory

namespace EnrichedPrecategory

open HomotopicalAlgebra

variable (M : Type u) [Category.{v} M] [ModelCategory M]

/-- The cofibrations of `Seg^inj_M`: maps `f : (S, X) → (T, Y)` with `S → T` injective that are
cofibrations of `M` over every tuple `(t₀, …, tₙ)` of objects of `T`, where `X` is first extended to
`T` by new objects without maps to or from the others. In other words:
* `X(s₀, …, sₙ) → Y(fs₀, …, fsₙ)` is a cofibration for all `sᵢ ∈ S`;
* `Y(t₀, …, tₙ)` is cofibrant if the `tᵢ` are not all equal and not all in the image of `S`;
* the degeneracy `Y(t) → Y(t, …, t)`, whose source is terminal, is a cofibration if `t` is not in
  the image of `S`.
The source only names `Seg^inj_M` and leaves the formula to the literature; in its theorems every
monomorphism of `M` is a cofibration.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
def injectiveCofibrations : MorphismProperty (EnrichedPrecategory.{w} M) := fun _ B f =>
  Function.Injective f.onObj ∧ (∀ x, cofibrations M (f.app.app x)) ∧
    (∀ (n : ℕ) (t : Fin (n + 1) → B.Obj), (∃ i, t i ∉ Set.range f.onObj) → (∃ i, t i ≠ t 0) →
      IsCofibrant (B.X.obj (op (.mk n t)))) ∧
    ∀ t ∉ Set.range f.onObj, ∀ n : ℕ, cofibrations M (B.X.map (CostructuredArrow.homMk
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) : OverSet.mk n (fun _ => t) ⟶ .mk 0 fun _ => t).op)

/-- The trivial fibrations of `Seg^proj_M`: maps `f : (S, X) → (T, Y)` with `S → T` surjective and
every `X(s₀, …, sₙ) → Y(fs₀, …, fsₙ)` a trivial fibration of `M`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
def projectiveTrivialFibrations : MorphismProperty (EnrichedPrecategory.{w} M) := fun _ _ f =>
  Function.Surjective f.onObj ∧ ∀ x, trivialFibrations M (f.app.app x)

/-- The cofibrations of `Seg^proj_M`: the left lifting property against
`projectiveTrivialFibrations`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
def projectiveCofibrations : MorphismProperty (EnrichedPrecategory.{w} M) :=
  (projectiveTrivialFibrations.{w} M).llp

/-- `Seg^inj_M`: `M`-enriched precategories with the injective cofibrations.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
def Inj : Type _ := EnrichedPrecategory.{w} M

/-- `Seg^proj_M`: `M`-enriched precategories with the projective cofibrations.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
def Proj : Type _ := EnrichedPrecategory.{w} M

/-- The category of `Seg^inj_M` is that of `M`-enriched precategories.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
instance : Category (Inj.{w} M) := inferInstanceAs (Category (EnrichedPrecategory.{w} M))

/-- The category of `Seg^proj_M` is that of `M`-enriched precategories.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
instance : Category (Proj.{w} M) := inferInstanceAs (Category (EnrichedPrecategory.{w} M))

/-- The cofibrations of `Seg^inj_M`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
instance : CategoryWithCofibrations (Inj.{w} M) := ⟨injectiveCofibrations.{w} M⟩

/-- The cofibrations of `Seg^proj_M`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
instance : CategoryWithCofibrations (Proj.{w} M) := ⟨projectiveCofibrations.{w} M⟩

end EnrichedPrecategory

/-- The Segal categories enriched in a model category `M`: `Seg(M)` for the weak equivalences of
`M`. They form the full subcategory of `EnrichedPrecategory M` (the underlying category of
`Seg^inj_M` and `Seg^proj_M`) in which the fibrant objects of those two lie; it is neither of them.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
abbrev ModelEnrichedSegalCategory (M : Type u) [Category.{v} M]
    [HomotopicalAlgebra.ModelCategory M] :=
  EnrichedSegalCategory.{w} (HomotopicalAlgebra.weakEquivalences M)

namespace SimplicialObject

variable {X Y : SimplicialObject DeltaGenerated.{u}}

/-- The map `π₀X → π₀Y` of levelwise path components induced by `f : X → Y`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 4.4.
Catalogue: qt-def-dk-equivalence-of-segal-categories. -/
def pathComponentsMap (f : X ⟶ Y) : X.pathComponents ⟶ Y.pathComponents where
  app n := TypeCat.ofHom (ZerothHomotopy.lift (fun x => ZerothHomotopy.mk ((f.app n).hom.hom x))
    fun _ _ p => ZerothHomotopy.sound (p.map (f.app n).hom.hom.continuous))
  naturality _ _ g := by
    ext x
    revert x
    refine Quot.ind fun x => ?_
    exact congrArg (fun h => ZerothHomotopy.mk (h.hom.hom x)) (f.naturality g)

/-- The map of mapping spaces `X(a, b) → Y(fa, fb)` induced by `f : X → Y`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 4.4.
Catalogue: qt-def-dk-equivalence-of-segal-categories. -/
def homFiberMap (f : X ⟶ Y) (a b : X _⦋0⦌) : C(X.homFiber a b,
    Y.homFiber ((f.app (op ⦋0⦌)).hom.hom a) ((f.app (op ⦋0⦌)).hom.hom b)) where
  toFun e := ⟨(f.app (op ⦋1⦌)).hom.hom e.1,
    (congrArg (fun h => h.hom.hom e.1) (f.naturality (SimplexCategory.δ 1).op)).symm.trans
      (congrArg (f.app (op ⦋0⦌)).hom.hom e.2.1),
    (congrArg (fun h => h.hom.hom e.1) (f.naturality (SimplexCategory.δ 0).op)).symm.trans
      (congrArg (f.app (op ⦋0⦌)).hom.hom e.2.2)⟩
  continuous_toFun := ((f.app (op ⦋1⦌)).hom.hom.continuous.comp continuous_subtype_val).subtype_mk _

/-- A map of Segal categories is an equivalence (DK-equivalence) if `hf` is an equivalence of
categories and every `X(a, b) → Y(fa, fb)` is a weak homotopy equivalence, like the Segal maps in
`IsSegalCategory`. (The source writes "homotopy equivalence" in both places; for spaces with the
homotopy type of a CW complex the two agree.)
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 4.4.
Catalogue: qt-def-dk-equivalence-of-segal-categories. -/
def IsDKEquivalence (f : X ⟶ Y) : Prop :=
  (SSet.hoFunctor.map (pathComponentsMap f)).toFunctor.IsEquivalence ∧
    ∀ a b : X _⦋0⦌, DeltaGenerated.weakHomotopyEquivalences
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (homFiberMap f a b)))

end SimplicialObject

/-- Rezk's classification diagram of a homotopy theory `(C, W)`: in degree `n` the nerve of
`we(C^[n])`, whose `m`-simplices are functors `[m] → C^[n]` with levelwise-`W` arrows.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.3, p. 49,
prose.
Catalogue: qt-con-rezk-s-classifying-simplicial-space-and-model-category-of-si. -/
def MorphismProperty.classificationDiagram {C : Type u} [Category.{v} C] (W : MorphismProperty C) :
    SimplicialObject SSet.{max u v} where
  obj n :=
    { obj m := {F : Fin (m.unop.len + 1) ⥤ Fin (n.unop.len + 1) ⥤ C //
        ∀ ⦃i j⦄ (h : i ≤ j), W.functorCategory _ (F.map (homOfLE h))}
      map g := TypeCat.ofHom fun F =>
        ⟨g.unop.toOrderHom.monotone.functor ⋙ F.1, fun _ _ h => F.2 (g.unop.toOrderHom.monotone h)⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  map g :=
    { app _ := TypeCat.ofHom fun F =>
        ⟨F.1 ⋙ (Functor.whiskeringLeft _ _ C).obj g.unop.toOrderHom.monotone.functor,
          fun _ _ h _ => F.2 h _⟩
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Rezk's classification diagram as a simplicial space: the levelwise geometric realization
`|N(we C^[n])|` of `classificationDiagram W`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.3, p. 49,
prose.
Catalogue: qt-con-rezk-s-classifying-simplicial-space-and-model-category-of-si. -/
noncomputable def MorphismProperty.classificationSimplicialSpace {C : Type u} [Category.{v} C]
    (W : MorphismProperty C) : SimplicialObject TopCat.{max u v} :=
  W.classificationDiagram ⋙ SSet.toTop

end CategoryTheory
