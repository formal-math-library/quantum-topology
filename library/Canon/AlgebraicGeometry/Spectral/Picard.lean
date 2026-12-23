import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.AlgebraicTopology.Quasicategory.FormalModuli.Tangent
import Canon.AlgebraicTopology.Quasicategory.HomotopyType
import Canon.AlgebraicTopology.Quasicategory.Isomorphism
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.SSet.ComponentSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Op

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

/-- Two vertices of a simplicial set are *equivalent*: they are isomorphic in the homotopy category.
An alias of the library's `SSet.IsIsomorphic` (an edge `x ⟶ y` that is an isomorphism), with which
it agrees on a quasi-category.
See more: Lurie, Elliptic Cohomology I, Definition 4.1.1.
Original citation: Riehl, Categorical Homotopy Theory, §17.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.4, prose.
Catalogue: ht-def-isomorphic-objects-in-a-quasi-category. -/
def AreEquivalent {X : SSet.{w}} (x y : X _⦋0⦌) : Prop :=
  Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x ≅
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) y)

/-- A map of simplicial sets carries equivalent vertices to equivalent vertices. -/
theorem _root_.ComplementaryLemmas.Spectral.areEquivalent_map {X Y : SSet.{w}} (F : X ⟶ Y) {x x' : X _⦋0⦌}
    (h : AreEquivalent x x') : AreEquivalent (F.app _ x) (F.app _ x') := by
  obtain ⟨e⟩ := h
  exact ⟨(Truncated.mapHomotopyCategory ((truncation 2).map F)).mapIso e⟩

/-- Pairs of equivalent vertices are equivalent in the product. -/
theorem _root_.ComplementaryLemmas.Spectral.areEquivalent_prodMk {X Y : SSet.{w}} {x x' : X _⦋0⦌}
    {y y' : Y _⦋0⦌} (h : AreEquivalent x x') (h' : AreEquivalent y y') :
    AreEquivalent (X := X ⊗ Y) (x, y) (x', y') := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨(Truncated.HomotopyCategory.BinaryProduct.inverse ((truncation 2).obj X)
    ((truncation 2).obj Y)).mapIso (Iso.prod e e')⟩

/-- The subcategory of `X` on the vertices satisfying `S` whose morphisms are the equivalences: the
simplices all of whose vertices satisfy `S` and all of whose edges are invertible. An alias of the
library's `SSet.invEdgeCore` (`Canon.AlgebraicTopology.SimplicialSpace.SemiSegal`) cut down to the
vertices in `S`, with which it agrees (`equivalenceCore_eq_invEdgeCore_inf`);
the coherent-isomorphism core `SSet.coherentCore` is in
`Canon.AlgebraicTopology.Quasicategory.TwoCategory`.
See more: Lurie, Elliptic Cohomology I, Definition 4.1.1.
Catalogue: ht-def-invertible-sheaf. -/
def equivalenceCore (X : SSet.{w}) (S : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj n := {σ | (∀ f : ⦋0⦌ ⟶ n.unop, S (X.map f.op σ)) ∧
    ∀ f : ⦋1⦌ ⟶ n.unop, Nonempty (Edge.InvStruct (Edge.mk' (X.map f.op σ)))}
  map {n m} θ σ hσ := by
    refine ⟨fun f => ?_, fun f => ?_⟩
    · have := hσ.1 (f ≫ θ.unop)
      rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this
    · have := hσ.2 (f ≫ θ.unop)
      rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this

/-- The vertices of a simplex all of whose edges are invertible are equivalent. -/
theorem _root_.ComplementaryLemmas.areEquivalent_vertices {X : SSet.{w}} [X.Quasicategory]
    {d : SimplexCategoryᵒᵖ} {σ : X.obj d}
    (h : ∀ f : ⦋1⦌ ⟶ d.unop, Nonempty (Edge.InvStruct (Edge.mk' (X.map f.op σ))))
    (f g : ⦋0⦌ ⟶ d.unop) : AreEquivalent (X.map f.op σ) (X.map g.op σ) := by
  have key (f g : ⦋0⦌ ⟶ d.unop) (hfg : f.toOrderHom 0 ≤ g.toOrderHom 0) :
      AreEquivalent (X.map f.op σ) (X.map g.op σ) := by
    let e := SimplexCategory.mkOfLe _ _ hfg
    obtain ⟨I⟩ := h e
    have hf : f = SimplexCategory.δ 1 ≫ e := SimplexCategory.Hom.ext_zero_left _ _ rfl
    have hg : g = SimplexCategory.δ 0 ≫ e := SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [hf, hg, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact ⟨@asIso _ _ _ _ _ (isIso_homMk_of_invStruct I)⟩
  rcases le_total (f.toOrderHom 0) (g.toOrderHom 0) with hfg | hfg
  · exact key f g hfg
  · exact (key g f hfg).map Iso.symm

open scoped modelCategoryQuillen in
/-- For a quasi-category and a class of objects stable under equivalence, the subcategory on this
class whose morphisms are the equivalences is a Kan complex. -/
theorem _root_.ComplementaryLemmas.kanComplex_equivalenceCore {X : SSet.{w}} [X.Quasicategory]
    {S : X _⦋0⦌ → Prop} (hS : ∀ x y, AreEquivalent x y → S x → S y) :
    KanComplex (X.equivalenceCore S : SSet.{w}) := by
  have := InfinityCat.kanComplex_core_of_innerHorns X
  let C : (InfinityCat.core X : SSet.{w}).Subcomplex :=
    (X.equivalenceCore S).preimage (InfinityCat.core X).ι
  have hC : C.IsComponentwise := by
    intro d σ θ h
    have h' : ∀ f : ⦋1⦌ ⟶ d.unop, Nonempty (Edge.InvStruct (Edge.mk' (X.map f.op σ.1))) :=
      fun f => (σ.2 f).nonempty_invStruct
    refine ⟨fun f => ?_, h'⟩
    have h₀ := h.1 (𝟙 _)
    rw [op_id, X.map_id] at h₀
    exact hS _ _ (ComplementaryLemmas.areEquivalent_vertices h' θ.unop f) h₀
  have := hC.kanComplex
  let e : (X.equivalenceCore S : SSet.{w}) ⟶ (C : SSet.{w}) :=
    Subcomplex.lift (Subcomplex.homOfLE (show X.equivalenceCore S ≤ InfinityCat.core X from
      fun _ _ hx f => InfinityCat.CoreKan.isInvertibleEdge_of_invStruct (hx.2 f).some)) (by
        rintro _ _ ⟨x, rfl⟩
        exact x.2)
  let e' : (C : SSet.{w}) ⟶ (X.equivalenceCore S : SSet.{w}) :=
    Subcomplex.lift (C.ι ≫ (InfinityCat.core X).ι) (by
      rintro _ _ ⟨x, rfl⟩
      exact x.2)
  have : IsIso e := ⟨e', rfl, rfl⟩
  exact HomotopicalAlgebra.isFibrant_of_fibration e

end SSet

namespace AlgebraicGeometry.Spectral

/-- The ambient data of Definition 4.1.1 and Remark 4.1.2: the ∞-category `SpDM` of spectral
Deligne–Mumford stacks; for each `X` the ∞-category `QCoh(X)`, its tensor product `⊗` and unit
`O_X`, with `L ⊗ O_X ≃ L`, `(L ⊗ M) ⊗ N ≃ L ⊗ (M ⊗ N)` and `L ⊗ M ≃ M ⊗ L`; for each `f : U → X`
the pullback `f^* : QCoh(X) → QCoh(U)`, with `f^* O_X ≃ O_U`, `f^*(L ⊗ M) ≃ f^*L ⊗ f^*M` and
`(f ∘ g)^* L ≃ g^*(f^* L)` for every 2-simplex witnessing a composite `f ∘ g` and `id^* L ≃ L`
(`f^*` is compatible with composition and identities up to equivalence); the étale
surjections, among which are the identities, closed under composition and base change, along which
`f^*` reflects equivalences; and the dual `L^∨ = Hom(L, O_X)` with evaluation
`ev : L ⊗ L^∨ → O_X`, an equivalence when `L ≃ O_X`, and carried by `f^*` to `ev` of `f^*L` when
`f` is an étale surjection with `f^*L ≃ O_U` (dualizability is étale local).
See more: Lurie, Elliptic Cohomology I, Definition 4.1.1.
See more: Lurie, Elliptic Cohomology I, Remark 4.1.2.
Catalogue: ht-def-invertible-sheaf, ht-def-line-bundle. -/
structure QCohStacks where
  /-- The ∞-category `SpDM`. -/
  dmStacks : SSet.{w}
  [dmStacks_quasicategory : dmStacks.Quasicategory]
  /-- `QCoh(X)`. -/
  qcoh : dmStacks _⦋0⦌ → SSet.{w}
  [qcoh_quasicategory : ∀ X : dmStacks _⦋0⦌, (qcoh X).Quasicategory]
  /-- `⊗ : QCoh(X) × QCoh(X) → QCoh(X)`. -/
  tensor (X : dmStacks _⦋0⦌) : qcoh X ⊗ qcoh X ⟶ qcoh X
  /-- The structure sheaf `O_X`. -/
  structureSheaf (X : dmStacks _⦋0⦌) : qcoh X _⦋0⦌
  tensor_structureSheaf (X : dmStacks _⦋0⦌) (L : qcoh X _⦋0⦌) :
    SSet.AreEquivalent ((tensor X).app _ (L, structureSheaf X)) L
  tensor_assoc (X : dmStacks _⦋0⦌) (L M N : qcoh X _⦋0⦌) :
    SSet.AreEquivalent ((tensor X).app _ ((tensor X).app _ (L, M), N))
      ((tensor X).app _ (L, (tensor X).app _ (M, N)))
  tensor_comm (X : dmStacks _⦋0⦌) (L M : qcoh X _⦋0⦌) :
    SSet.AreEquivalent ((tensor X).app _ (L, M)) ((tensor X).app _ (M, L))
  /-- The pullback `f^*` along `f : U → X`. -/
  pullback {U X : dmStacks _⦋0⦌} (f : SSet.Edge U X) : qcoh X ⟶ qcoh U
  pullback_structureSheaf {U X : dmStacks _⦋0⦌} (f : SSet.Edge U X) :
    SSet.AreEquivalent ((pullback f).app _ (structureSheaf X)) (structureSheaf U)
  pullback_tensor {U X : dmStacks _⦋0⦌} (f : SSet.Edge U X) (L M : qcoh X _⦋0⦌) :
    SSet.AreEquivalent ((pullback f).app _ ((tensor X).app _ (L, M)))
      ((tensor U).app _ ((pullback f).app _ L, (pullback f).app _ M))
  pullback_comp {V U X : dmStacks _⦋0⦌} {g : SSet.Edge V U} {f : SSet.Edge U X}
    {h : SSet.Edge V X} (_ : SSet.Edge.CompStruct g f h) (L : qcoh X _⦋0⦌) :
    SSet.AreEquivalent ((pullback h).app _ L) ((pullback g).app _ ((pullback f).app _ L))
  pullback_id (X : dmStacks _⦋0⦌) (L : qcoh X _⦋0⦌) :
    SSet.AreEquivalent ((pullback (SSet.Edge.id X)).app _ L) L
  /-- `f : U → X` is an étale surjection. -/
  IsEtaleSurjection {U X : dmStacks _⦋0⦌} : SSet.Edge U X → Prop
  isEtaleSurjection_id (X : dmStacks _⦋0⦌) : IsEtaleSurjection (SSet.Edge.id X)
  isEtaleSurjection_comp {V U X : dmStacks _⦋0⦌} {g : SSet.Edge V U} {f : SSet.Edge U X}
    {h : SSet.Edge V X} (_ : SSet.Edge.CompStruct g f h) :
    IsEtaleSurjection f → IsEtaleSurjection g → IsEtaleSurjection h
  /-- A base change `f' : V → Y` of an étale surjection `f : U → X` along `g : Y → X`. -/
  exists_baseChange {U X Y : dmStacks _⦋0⦌} (f : SSet.Edge U X) (g : SSet.Edge Y X) :
    IsEtaleSurjection f → ∃ (V : dmStacks _⦋0⦌) (f' : SSet.Edge V Y) (g' : SSet.Edge V U)
      (h : SSet.Edge V X), IsEtaleSurjection f' ∧ Nonempty (SSet.Edge.CompStruct f' g h) ∧
        Nonempty (SSet.Edge.CompStruct g' f h)
  isIso_of_isIso_pullback {U X : dmStacks _⦋0⦌} (f : SSet.Edge U X) (_ : IsEtaleSurjection f)
    {L M : qcoh X _⦋0⦌} (e : SSet.Edge L M) :
    (e.map (pullback f)).IsEquivalence → e.IsEquivalence
  /-- The dual `L^∨ = Hom(L, O_X)`. -/
  dual (X : dmStacks _⦋0⦌) : qcoh X _⦋0⦌ → qcoh X _⦋0⦌
  /-- The evaluation `L ⊗ L^∨ → O_X`. -/
  ev (X : dmStacks _⦋0⦌) (L : qcoh X _⦋0⦌) :
    SSet.Edge ((tensor X).app _ (L, dual X L)) (structureSheaf X)
  isIso_ev (X : dmStacks _⦋0⦌) (L : qcoh X _⦋0⦌) : SSet.AreEquivalent L (structureSheaf X) →
    (ev X L).IsEquivalence
  pullback_ev {U X : dmStacks _⦋0⦌} (f : SSet.Edge U X) (L : qcoh X _⦋0⦌) :
    IsEtaleSurjection f → SSet.AreEquivalent ((pullback f).app _ L) (structureSheaf U) →
    ∃ (α : SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj (qcoh U))
          ((pullback f).app _ ((tensor X).app _ (L, dual X L))) ≅
        SSet.Truncated.HomotopyCategory.mk
          ((tensor U).app _ ((pullback f).app _ L, dual U ((pullback f).app _ L))))
      (β : SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj (qcoh U))
          ((pullback f).app _ (structureSheaf X)) ≅
        SSet.Truncated.HomotopyCategory.mk (structureSheaf U)),
      SSet.Truncated.HomotopyCategory.homMk ((ev X L).map (pullback f)).toTruncated ≫ β.hom =
        α.hom ≫ SSet.Truncated.HomotopyCategory.homMk (ev U ((pullback f).app _ L)).toTruncated

namespace QCohStacks

variable (C : QCohStacks.{w})

/-- `L ∈ QCoh(X)` is an *invertible sheaf*: there are `L⁻¹ ∈ QCoh(X)` and `L ⊗ L⁻¹ ≃ O_X`.
See more: Lurie, Elliptic Cohomology I, Definition 4.1.1.
Catalogue: ht-def-invertible-sheaf. -/
def IsInvertibleSheaf (X : C.dmStacks _⦋0⦌) (L : C.qcoh X _⦋0⦌) : Prop :=
  ∃ L' : C.qcoh X _⦋0⦌, SSet.AreEquivalent ((C.tensor X).app _ (L, L')) (C.structureSheaf X)

/-- `Pic^♮(X) ⊆ QCoh(X)`: the invertible sheaves and the equivalences between them.
See more: Lurie, Elliptic Cohomology I, Definition 4.1.1.
Catalogue: ht-def-invertible-sheaf. -/
def invertibleSheaves (X : C.dmStacks _⦋0⦌) : (C.qcoh X).Subcomplex :=
  (C.qcoh X).equivalenceCore (C.IsInvertibleSheaf X)

/-- `L ∈ QCoh(X)` is a *line bundle*: some étale surjection `f : U → X` has `f^* L ≃ O_U`.
See more: Lurie, Elliptic Cohomology I, Definition 4.1.1.
Catalogue: ht-def-line-bundle. -/
def IsLineBundle (X : C.dmStacks _⦋0⦌) (L : C.qcoh X _⦋0⦌) : Prop :=
  ∃ (U : C.dmStacks _⦋0⦌) (f : SSet.Edge U X), C.IsEtaleSurjection f ∧
    SSet.AreEquivalent ((C.pullback f).app _ L) (C.structureSheaf U)

/-- `Pic(X) ⊆ QCoh(X)`: the line bundles and the equivalences between them.
See more: Lurie, Elliptic Cohomology I, Definition 4.1.1.
Catalogue: ht-def-line-bundle. -/
def lineBundles (X : C.dmStacks _⦋0⦌) : (C.qcoh X).Subcomplex :=
  (C.qcoh X).equivalenceCore (C.IsLineBundle X)

/-- The property to be an invertible sheaf passes along equivalences. -/
theorem _root_.ComplementaryLemmas.isInvertibleSheaf_of_areEquivalent {X : C.dmStacks _⦋0⦌}
    {L M : C.qcoh X _⦋0⦌} (e : SSet.AreEquivalent L M) (h : C.IsInvertibleSheaf X L) :
    C.IsInvertibleSheaf X M :=
  h.imp fun _ h => (ComplementaryLemmas.Spectral.areEquivalent_map (C.tensor X)
    (ComplementaryLemmas.Spectral.areEquivalent_prodMk (e.map Iso.symm) ⟨Iso.refl _⟩)).map2 Iso.trans h

/-- The property to be a line bundle passes along equivalences. -/
theorem _root_.ComplementaryLemmas.isLineBundle_of_areEquivalent {X : C.dmStacks _⦋0⦌}
    {L M : C.qcoh X _⦋0⦌} (e : SSet.AreEquivalent L M) (h : C.IsLineBundle X L) :
    C.IsLineBundle X M := by
  obtain ⟨U, f, hf, h⟩ := h
  exact ⟨U, f, hf, (ComplementaryLemmas.Spectral.areEquivalent_map (C.pullback f)
    (e.map Iso.symm)).map2 Iso.trans h⟩

/-- `Pic^♮(X)` is a Kan complex. -/
instance (X : C.dmStacks _⦋0⦌) : SSet.KanComplex (C.invertibleSheaves X : SSet.{w}) :=
  have := C.qcoh_quasicategory X
  ComplementaryLemmas.kanComplex_equivalenceCore fun _ _ e h =>
    ComplementaryLemmas.isInvertibleSheaf_of_areEquivalent C e h

/-- `Pic(X)` is a Kan complex. -/
instance (X : C.dmStacks _⦋0⦌) : SSet.KanComplex (C.lineBundles X : SSet.{w}) :=
  have := C.qcoh_quasicategory X
  ComplementaryLemmas.kanComplex_equivalenceCore fun _ _ e h =>
    ComplementaryLemmas.isLineBundle_of_areEquivalent C e h

/-- The Segal object `Fin_* → hS` of the E∞-group that `G : SpDM^op → Grp_{E∞}(S)` assigns to `X`.
See more: Lurie, Elliptic Cohomology I, Remark 4.1.3.
Catalogue: ht-con-picard-group-picard-space. -/
abbrev segalAt {S : SSet.{w + 1}}
    (G : SSet.uliftFunctor.{w + 1}.obj C.dmStacks.op ⟶ (SSet.commGroupObjects S : SSet.{w + 1}))
    (X : C.dmStacks _⦋0⦌) : FinBasedSet.Skel ⥤ SSet.hoFunctor.obj S :=
  SSet.segalDiagram (SSet.homOfVertex (G.app _ (ULift.up (SSet.opObjEquiv.symm X))).1)

open ComplementaryLemmas (homotopyType) in
/-- An `E∞`-group structure by tensor product on spaces `K(X)` of sheaves, functorial in `X` through
pullback: a functor `SpDM^op → Grp_{E∞}(S)` to the grouplike commutative monoids in the ∞-category
`S` of spaces whose value `M` at `X` has the space `K(X)` as `M⟨1⟩`, such that

* `K(X)` is closed under tensor products, and the sum of two families `a, b : T → K(X)` of sheaves
  over a space `T` is the family of their tensor products, up to homotopy;
* pullbacks along `f : U → X` carry `K(X)` into `K(U)`, and the map `K(X) → K(U)` given by the
  functor is the pullback, up to homotopy.

Here `K(X)` is a simplicial subset of `QCoh(X)` that is a Kan complex.

Convention: `QCohStacks` has `⊗` as a functor of two variables, without its coherences, so only the sum of the `E∞`-group is compared with `⊗`, for families over any space `T` and up to homotopy; the coherences of the group are compared with none.

See more: lurie-ec1 p.57 -/
structure TensorGroup (K : ∀ X, (C.qcoh X).Subcomplex) [∀ X, SSet.KanComplex (K X : SSet.{w})]
    where
  /-- The functor `X ↦ K(X)`, `SpDM^op → Grp_{E∞}(S)`. -/
  group : SSet.uliftFunctor.{w + 1}.obj C.dmStacks.op ⟶
    (SSet.commGroupObjects SSet.kanComplexNerve.{w} : SSet.{w + 1})
  /-- `M⟨1⟩ ≃ K(X)`. -/
  underlying (X : C.dmStacks _⦋0⦌) :
    (C.segalAt group X).obj (show FinBasedSet.Skel from (1 : ℕ)) ≅
      homotopyType.obj ⟨K X, inferInstance⟩
  /-- `K(X)` is closed under `⊗`. -/
  range_tensor_le (X : C.dmStacks _⦋0⦌) :
    SSet.Subcomplex.range (((K X).ι ⊗ₘ (K X).ι) ≫ C.tensor X) ≤ K X
  /-- The sum of two families of sheaves is their tensor product. -/
  mul (X : C.dmStacks _⦋0⦌) (T : SSet.kanComplexNerve.KanCat.{w}) (a b : T.obj ⟶ (K X : SSet.{w}))
    (m : homotopyType.obj T ⟶ (C.segalAt group X).obj (show FinBasedSet.Skel from (2 : ℕ))) :
    m ≫ (C.segalAt group X).map (FinBasedSet.rho 2 0) ≫ (underlying X).hom =
        homotopyType.map (ObjectProperty.homMk a) →
      m ≫ (C.segalAt group X).map (FinBasedSet.rho 2 1) ≫ (underlying X).hom =
        homotopyType.map (ObjectProperty.homMk b) →
      m ≫ (C.segalAt group X).map (FinBasedSet.fold 2) ≫ (underlying X).hom =
        homotopyType.map (ObjectProperty.homMk
          (lift a b ≫ SSet.Subcomplex.lift _ (range_tensor_le X)))
  /-- `f^*` carries `K(X)` into `K(U)`. -/
  le_preimage_pullback {U X : C.dmStacks _⦋0⦌} (f : SSet.Edge U X) :
    K X ≤ (K U).preimage (C.pullback f)
  /-- The transition map `M_X⟨1⟩ → M_U⟨1⟩` along `f : U → X` is `f^*`. -/
  map_pullback {U X : C.dmStacks _⦋0⦌} (f : SSet.Edge U X)
    (g : SSet.Edge
      (SSet.segalUnderlying (SSet.homOfVertex (group.app _ (ULift.up (SSet.opObjEquiv.symm X))).1))
      (SSet.segalUnderlying (SSet.homOfVertex (group.app _ (ULift.up (SSet.opObjEquiv.symm U))).1)))
    (_ : g.edge = (group ≫ (SSet.commGroupObjects _).ι ≫ SSet.evalAt _
      (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))).app _
        (ULift.up (SSet.opObjEquiv.symm f.edge))) :
    SSet.Truncated.HomotopyCategory.homMk g.toTruncated ≫ (underlying U).hom =
      (underlying X).hom ≫ homotopyType.map (ObjectProperty.homMk
        (SSet.Subcomplex.homOfLE (le_preimage_pullback f) ≫
          SSet.Subcomplex.fromPreimage _ (C.pullback f)))

/-- The *Picard spaces*: for every `X` the spaces `Pic(X)` of line bundles and `Pic^♮(X)` of
invertible sheaves, as `E∞`-groups (infinite loop spaces) under the tensor product, functorial in
`X` through pullback.

See more: lurie-ec1 p.57 -/
structure PicardSpaces where
  /-- `Pic(X)` with its `E∞`-group structure. -/
  pic : C.TensorGroup C.lineBundles
  /-- `Pic^♮(X)` with its `E∞`-group structure. -/
  picNatural : C.TensorGroup C.invertibleSheaves

end QCohStacks

namespace QCohStacks.PicardSpaces

/-- The ∞-category `S` of spaces in which the Picard spaces lie. -/
abbrev spaces {C : QCohStacks.{w}} (_ : C.PicardSpaces) : SSet.{w + 1} :=
  SSet.kanComplexNerve.{w}

variable {V : SSet.{w}} {q : V ⟶ InfinityCat.NFin.{w}} {C : QCohStacks.{w}} (Q : C.PicardSpaces)
  (spet : (ComplementaryLemmas.connectiveEInfinityRings q : SSet.{w}) ⟶ C.dmStacks.op)

/-- `BGL₁ : CAlg^cn → CMon(S)`, `A ↦ Pic(Spét A)`, the classifying stack of line bundles. It is a
functor on the ∞-category `CAlg^cn` of connective `E∞`-rings (lifted by `SSet.uliftFunctor` to the
universe of `S`), so that equivalent rings have equivalent values. Here `q` is the symmetric
monoidal ∞-category of spectra, and the functor `A ↦ Spét A`, which is not built here, is the
argument `spet`.
See more: Lurie, Elliptic Cohomology I, Construction 4.1.5.
Catalogue: ht-con-classifying-stack-of-line-bundles-bgl-1. -/
def classifyingStack :
    SSet.uliftFunctor.{w + 1}.obj (ComplementaryLemmas.connectiveEInfinityRings q : SSet.{w}) ⟶
      (SSet.commMonoidObjects Q.spaces : SSet) :=
  SSet.uliftFunctor.map spet ≫ Q.pic.group ≫ SSet.Subcomplex.homOfLE fun _ _ hx i => (hx i).1

/-- `BGL₁^♮ : CAlg^cn → CMon(S)`, `A ↦ Pic^♮(Spét A)`, the classifying stack of invertible sheaves,
with the same conventions as `classifyingStack`.
See more: Lurie, Elliptic Cohomology I, Construction 4.1.5.
Catalogue: ht-con-classifying-stack-of-line-bundles-bgl-1. -/
def classifyingStackNatural :
    SSet.uliftFunctor.{w + 1}.obj (ComplementaryLemmas.connectiveEInfinityRings q : SSet.{w}) ⟶
      (SSet.commMonoidObjects Q.spaces : SSet) :=
  SSet.uliftFunctor.map spet ≫ Q.picNatural.group ≫
    SSet.Subcomplex.homOfLE fun _ _ hx i => (hx i).1

/-- `BGL₁ : CAlg_R → CAlg → CMon(S)` over a fixed `E∞`-ring `R`, the forgetful functor followed by
`BGL₁`, on the ∞-category of connective algebras over the connective ring `R`.
See more: Lurie, Elliptic Cohomology I, Variant 4.1.9.
Catalogue: ht-not-relative-classifying-stacks-bgl-1-and-bgl-1-over-a-fixed-e-i. -/
def relativeClassifyingStack
    (R : (ComplementaryLemmas.connectiveEInfinityRings q : SSet.{w}) _⦋0⦌) :
    SSet.uliftFunctor.{w + 1}.obj (InfinityCat.altSliceUnder R) ⟶
      (SSet.commMonoidObjects Q.spaces : SSet) :=
  SSet.uliftFunctor.map (InfinityCat.altSlice.forget _) ≫ Q.classifyingStack spet

/-- `BGL₁^♮ : CAlg_R → CAlg → CMon(S)` over a fixed `E∞`-ring `R`, on the ∞-category of connective
algebras over the connective ring `R`.
See more: Lurie, Elliptic Cohomology I, Variant 4.1.9.
Catalogue: ht-not-relative-classifying-stacks-bgl-1-and-bgl-1-over-a-fixed-e-i. -/
def relativeClassifyingStackNatural
    (R : (ComplementaryLemmas.connectiveEInfinityRings q : SSet.{w}) _⦋0⦌) :
    SSet.uliftFunctor.{w + 1}.obj (InfinityCat.altSliceUnder R) ⟶
      (SSet.commMonoidObjects Q.spaces : SSet) :=
  SSet.uliftFunctor.map (InfinityCat.altSlice.forget _) ≫ Q.classifyingStackNatural spet

end QCohStacks.PicardSpaces

end AlgebraicGeometry.Spectral
