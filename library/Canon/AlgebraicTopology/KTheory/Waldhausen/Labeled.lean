import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.AlgebraicTopology.KTheory.Waldhausen.SConstruction
import Canon.AlgebraicTopology.KTheory.Waldhausen.Basic
/-!
# Labeled Waldhausen ∞-categories

Pair structures, Waldhausen ∞-categories with a labeling, filtered objects and the functors that
they give, and the K-theory space of a Waldhausen ∞-category with the levels of its relative form.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

noncomputable section

namespace SSet

/-- A pair structure `C† ⊆ C`: a class of edges containing the equivalences and closed
under composition (if `d₂σ, d₀σ ∈ C†` then `d₁σ ∈ C†`), i.e. a subcategory containing `ιC`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 1.11. Catalogue: ht-def-pair-of-categories -/
structure PairStructure (C : SSet.{u}) where
  /-- the ingressive (or labeled) edges -/
  mem : C _⦋1⦌ → Prop
  equivalence_mem (e : C _⦋1⦌) : IsEquivalenceEdge e → mem e
  comp_mem (σ : C _⦋2⦌) : mem (C.δ 2 σ) → mem (C.δ 0 σ) → mem (C.δ 1 σ)

/-- The smallest pair structure containing the edges `S`: the edges lying in every pair
structure that contains `S`.
See more: Barwick, On the algebraic K-theory of higher categories, 9.7.
Catalogue: ht-con-pair-structure-on-b-c-wc. -/
def PairStructure.generatedBy {C : SSet.{u}} (S : C _⦋1⦌ → Prop) : PairStructure C where
  mem e := ∀ P : PairStructure C, (∀ e', S e' → P.mem e') → P.mem e
  equivalence_mem e h P _ := P.equivalence_mem e h
  comp_mem σ h₁ h₂ P hP := P.comp_mem σ (h₁ P hP) (h₂ P hP)

/-- A Waldhausen ∞-category: a quasi-category with ingressives, a zero object, every
`0 ⟶ X` ingressive, pushouts of ingressives `f''` existing and ingressive (`f`).
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.7. Catalogue: ht-def-waldhausen-category -/
structure WaldhausenQCat where
  /-- the underlying quasi-category -/
  carrier : SSet.{u}
  quasicategory : carrier.Quasicategory
  /-- the ingressive edges -/
  ingressive : PairStructure carrier
  exists_zero : ∃ z, IsZeroVertex carrier z
  zero_ingressive ⦃z x : carrier _⦋0⦌⦄ (e : Edge z x) :
    IsZeroVertex carrier z → ingressive.mem e.edge
  exists_pushout ⦃x'' x y'' : carrier _⦋0⦌⦄ (f'' : Edge x'' y'') (g'' : Edge x'' x) :
    ingressive.mem f''.edge → ∃ (y : carrier _⦋0⦌) (g : Edge y'' y) (f : Edge x y)
      (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      IsPushoutSquare τ₁ τ₂
  pushout_ingressive ⦃x'' x y'' y : carrier _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
    ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) :
    IsPushoutSquare τ₁ τ₂ → ingressive.mem f''.edge → ingressive.mem f.edge

/-- `F` is exact: it preserves ingressives, zero objects and pushouts along ingressives.
See more: Barwick, On the algebraic K-theory of higher categories, §2 (the exact functors of
Definition 2.7 / Notation 2.13).
Catalogue: ht-def-labeled-exact-functor. -/
def WaldhausenQCat.IsExact (C D : WaldhausenQCat.{u}) (F : C.carrier ⟶ D.carrier) : Prop :=
  (∀ e, C.ingressive.mem e → D.ingressive.mem (F.app _ e)) ∧
    (∀ z, IsZeroVertex C.carrier z → IsZeroVertex D.carrier (F.app _ z)) ∧
    ∀ σ₁ σ₂ : C.carrier _⦋2⦌, IsPushoutTriangles σ₁ σ₂ → C.ingressive.mem (C.carrier.δ 2 σ₁) →
      IsPushoutTriangles (F.app _ σ₁) (F.app _ σ₂)

/-- The cube `Q² × Δ¹ = N((Fin 2)³)`; `(a, b, c)` with `(0,0), (0,1), (1,0), (1,1)` the
vertices `0, 1, 2, ∞` of `Q²` (ingressive edges `0 ⟶ 1`, `2 ⟶ ∞`), `b` its ingressive direction,
`c` the `Δ¹` direction.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.1.
Catalogue: ht-def-gluing-diagram. -/
abbrev Cube : Type u := ULift.{u} (Fin 2 × Fin 2 × Fin 2)

/-- The edge `p ⟶ q` of `N(Cube)`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.1.
Catalogue: ht-def-gluing-diagram. -/
def cubeEdge (p q : Fin 2 × Fin 2 × Fin 2) (h : p ≤ q) : (nerve Cube.{u}) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h : (⟨p⟩ : Cube.{u}) ≤ ⟨q⟩))

/-- The triangle `p ⟶ q ⟶ r` of `N(Cube)`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.1.
Catalogue: ht-def-gluing-diagram. -/
def cubeTriangle (p q r : Fin 2 × Fin 2 × Fin 2) (h₁ : p ≤ q) (h₂ : q ≤ r) :
    (nerve Cube.{u}) _⦋2⦌ :=
  ComposableArrows.mk₂ (homOfLE (ULift.up_le.2 h₁ : (⟨p⟩ : Cube.{u}) ≤ ⟨q⟩))
    (homOfLE (ULift.up_le.2 h₂ : (⟨q⟩ : Cube.{u}) ≤ ⟨r⟩))

/-- The vertical edge `X_{ab,0} ⟶ X_{ab,1}` of the cube, `(a, b)` the vertex of `Q²`
(`(0,0), (0,1), (1,0), (1,1)` = `0, 1, 2, ∞`): Barwick's `X₁₀ ⟶ X₁₁` is `cubeVertical 0 1` and
`X₂₀ ⟶ X₂₁` is `cubeVertical 1 0`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.2.
Catalogue: ht-def-labeling-of-a-waldhausen-category-labeled-waldhausen-categor. -/
def cubeVertical (a b : Fin 2) : (nerve Cube.{u}) _⦋1⦌ :=
  cubeEdge (a, b, 0) (a, b, 1) ⟨le_rfl, le_rfl, Fin.zero_le _⟩

/-- A gluing diagram: a functor of pairs `X : Q² × (Δ¹)^♭ ⟶ C` (the edges `0 ⟶ 1`, `2 ⟶ ∞` of
both faces ingressive; `(0,0), (0,1), (1,0), (1,1)` are `0, 1, 2, ∞` and `b` is the ingressive
direction) whose top and bottom faces are pushout squares.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.1.
Catalogue: ht-def-gluing-diagram. -/
def IsGluingDiagram (W : WaldhausenQCat.{u}) (G : nerve Cube.{u} ⟶ W.carrier) : Prop :=
  (∀ a c : Fin 2, W.ingressive.mem
    (G.app _ (cubeEdge (a, 0, c) (a, 1, c) ⟨le_rfl, Fin.zero_le _, le_rfl⟩))) ∧
  ∀ c : Fin 2, IsPushoutTriangles
    (G.app _ (cubeTriangle (0, 0, c) (1, 0, c) (1, 1, c) ⟨Fin.zero_le _, le_rfl, le_rfl⟩
      ⟨le_rfl, Fin.zero_le _, le_rfl⟩))
    (G.app _ (cubeTriangle (0, 0, c) (0, 1, c) (1, 1, c) ⟨le_rfl, Fin.zero_le _, le_rfl⟩
      ⟨Fin.zero_le _, le_rfl, le_rfl⟩))

/-- A labeling `wC` of `C`: a pair structure such that for every gluing diagram with
`X₀₀ ⟶ X₀₁`, `X₁₀ ⟶ X₁₁`, `X₂₀ ⟶ X₂₁` labeled (`cubeVertical 0 0`, `0 1`, `1 0`; the vertices
`(0,0), (0,1), (1,0), (1,1)` are `0, 1, 2, ∞`), `X_{∞0} ⟶ X_{∞1}` (`cubeVertical 1 1`) is
labeled.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.2.
Catalogue: ht-def-labeling-of-a-waldhausen-category-labeled-waldhausen-categor. -/
def IsLabeling (W : WaldhausenQCat.{u}) (w : PairStructure W.carrier) : Prop :=
  ∀ G : nerve Cube.{u} ⟶ W.carrier, IsGluingDiagram W G → w.mem (G.app _ (cubeVertical 0 0)) →
    w.mem (G.app _ (cubeVertical 1 0)) → w.mem (G.app _ (cubeVertical 0 1)) →
      w.mem (G.app _ (cubeVertical 1 1))

/-- A labeled Waldhausen ∞-category `(C, wC)`: a Waldhausen ∞-category with a labeling.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.2.
Catalogue: ht-def-labeling-of-a-waldhausen-category-labeled-waldhausen-categor. -/
structure LabeledWaldhausenQCat extends WaldhausenQCat.{u} where
  /-- the labeled edges `wC` -/
  labeled : PairStructure carrier
  isLabeling : IsLabeling toWaldhausenQCat labeled

/-- A labeled exact functor: an exact functor carrying labeled edges to labeled edges.
See more: Barwick, On the algebraic K-theory of higher categories, p. 78, prose.
Catalogue: ht-def-labeled-exact-functor. -/
@[ext] structure LabeledExactFunctor (C D : LabeledWaldhausenQCat.{u}) where
  /-- the underlying functor -/
  functor : C.carrier ⟶ D.carrier
  isExact : WaldhausenQCat.IsExact C.toWaldhausenQCat D.toWaldhausenQCat functor
  map_labeled (e : C.carrier _⦋1⦌) : C.labeled.mem e → D.labeled.mem (functor.app _ e)

/-- `ℓWald∞`: labeled Waldhausen ∞-categories and labeled exact functors (strict category).
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.4.
Catalogue: ht-not-wald-the-category-of-labeled-waldhausen-categories. -/
instance : Category LabeledWaldhausenQCat.{u} where
  Hom := LabeledExactFunctor
  id C := ⟨𝟙 _, ⟨fun _ h => h, fun _ h => h, fun _ _ h _ => h⟩, fun _ h => h⟩
  comp F G := ⟨F.functor ≫ G.functor, ⟨fun e h => G.isExact.1 _ (F.isExact.1 e h),
    fun z h => G.isExact.2.1 _ (F.isExact.2.1 z h), fun σ₁ σ₂ h hi => G.isExact.2.2 _ _
      (F.isExact.2.2 σ₁ σ₂ h hi) (by
        have := F.isExact.1 _ hi
        simp only [SimplicialObject.δ] at this ⊢
        rwa [NatTrans.naturality_apply] at this)⟩,
    fun e h => G.map_labeled _ (F.map_labeled e h)⟩
  id_comp F := LabeledExactFunctor.ext (Category.id_comp F.functor)
  comp_id F := LabeledExactFunctor.ext (Category.comp_id F.functor)
  assoc F G H := LabeledExactFunctor.ext (Category.assoc F.functor G.functor H.functor)

/-- The full simplicial sub-∞-category of `X` on the vertices `S n`, stable under `X`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 9.6.
Catalogue: ht-con-the-cocartesian-fibration-b-c-wc-attached-to-a-labeled-waldh. -/
def _root_.CategoryTheory.SimplicialObject.fullSub (X : SimplicialObject SSet.{u})
    (S : ∀ n, (X.obj n) _⦋0⦌ → Prop) (hS : ∀ ⦃n m⦄ (θ : n ⟶ m) x, S n x → S m ((X.map θ).app _ x)) :
    SimplicialObject SSet.{u} where
  obj n := fullSubcomplex (X.obj n) (S n)
  map θ := Subcomplex.lift (Subcomplex.ι _ ≫ X.map θ) (by
    rintro U _ ⟨x, rfl⟩ f
    convert hS θ _ (x.2 f) using 1
    rw [NatTrans.naturality_apply]
    rfl)
  map_id n := by
    apply (cancel_mono (Subcomplex.ι _)).1
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Subcomplex.lift_ι,
      Category.id_comp]
  map_comp θ θ' := by
    apply (cancel_mono (Subcomplex.ι _)).1
    simp only [Subcomplex.lift_ι, Functor.map_comp]
    rfl

/-- The edge of `C` named by a vertex `G` of `Fun(Δ¹, C)`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 9.6.
Catalogue: ht-con-the-cocartesian-fibration-b-c-wc-attached-to-a-labeled-waldh. -/
def vertexEdge {C : SSet.{u}} (G : ((ihom Δ[1]).obj C) _⦋0⦌) : C _⦋1⦌ :=
  yonedaEquiv (homOfVertex G)

/-- The component `η_a : Δ¹ ⟶ C` of an edge `η` of `Fun(A, C)` at a vertex `a`.
See more: Barwick, On the algebraic K-theory of higher categories, 9.7.
Catalogue: ht-con-pair-structure-on-b-c-wc. -/
def componentEdge {A C : SSet.{u}} (η : ((ihom A).obj C) _⦋1⦌) (a : A _⦋0⦌) : C _⦋1⦌ :=
  yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ uncurry (yonedaEquiv.symm η))

/-- `m ↦ Fun_Pair((Δ^m)^♯, (C, P))`: the functors `Δ^m ⟶ C` all of whose edges are in `P`
(all natural transformations), with restriction along `Δ^θ`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 9.6.
Catalogue: ht-con-the-cocartesian-fibration-b-c-wc-attached-to-a-labeled-waldh. -/
def filteredObjects (C : SSet.{u}) (P : C _⦋1⦌ → Prop) : SimplicialObject SSet.{u} :=
  SimplicialObject.fullSub (SSet.stdSimplex.op ⋙ internalHom.flip.obj C)
    (fun m F => ∀ e : Δ[1] ⟶ SSet.stdSimplex.obj m.unop, P (vertexEdge (((pre e).app C).app _ F)))
    fun _ _ θ x hx e => by
      have := hx (e ≫ SSet.stdSimplex.map θ.unop)
      simp only [pre_map, NatTrans.comp_app] at this
      exact this

/-- `B∗(C, wC)`, the simplicial ∞-category classifying `B(C, wC) ⟶ NΔᵒᵖ`: `B_m(C, wC)` is the part
of `Fun(Δ^m, C)` on the sequences of labeled edges `X₀ ⟶ ⋯ ⟶ X_m`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 9.6.
Catalogue: ht-con-the-cocartesian-fibration-b-c-wc-attached-to-a-labeled-waldh. -/
def labeledB (C : LabeledWaldhausenQCat.{u}) : SimplicialObject SSet.{u} :=
  filteredObjects C.carrier C.labeled.mem

/-- `B†(C, wC)` on the fibre `B_m(C, wC)`: the smallest pair structure containing the morphisms
`ψ : Y ⟶ X` with every `Y_k ⟶ X_k` ingressive.
See more: Barwick, On the algebraic K-theory of higher categories, 9.7.
Catalogue: ht-con-pair-structure-on-b-c-wc. -/
def labeledIngressive (C : LabeledWaldhausenQCat.{u}) (m : SimplexCategoryᵒᵖ) :
    PairStructure ((labeledB C).obj m) :=
  PairStructure.generatedBy fun e => ∀ k : (SSet.stdSimplex.obj m.unop) _⦋0⦌,
    C.ingressive.mem (componentEdge (A := SSet.stdSimplex.obj m.unop) e.1 k)

/-- `B : ℓWald∞ ⟶ D(Wald∞)` on a labeled exact functor `F`: the morphism of simplicial
∞-categories `B∗(C, wC) ⟶ B∗(D, wD)`, `X ↦ F ∘ X` on each `B_m` (it lands in `B_m(D, wD)`
because `F` carries labeled edges to labeled edges); the virtual Waldhausen ∞-category is
presented by the simplicial ∞-category `B∗(C, wC)`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.9.
Catalogue: ht-not-b-wald-d-wald-the-virtual-waldhausen-category-of-a-labeled-w. -/
def labeledBMap {C D : LabeledWaldhausenQCat.{u}} (F : C ⟶ D) : labeledB C ⟶ labeledB D where
  app m := Subcomplex.lift (Subcomplex.ι _ ≫ (ihom (SSet.stdSimplex.obj m.unop)).map F.functor) (by
    have key (G : ((ihom (SSet.stdSimplex.obj m.unop)).obj C.carrier) _⦋0⦌)
        (e : Δ[1] ⟶ SSet.stdSimplex.obj m.unop) : vertexEdge (((pre e).app D.carrier).app _
          (((ihom _).map F.functor).app _ G)) =
            F.functor.app _ (vertexEdge (((pre e).app C.carrier).app _ G)) := by
      rw [← NatTrans.comp_app_apply, (pre e).naturality, NatTrans.comp_app_apply]
      have h : yonedaEquiv.symm (((ihom Δ[1]).map F.functor).app _
          (((pre e).app C.carrier).app _ G)) =
            yonedaEquiv.symm (((pre e).app C.carrier).app _ G) ≫ (ihom Δ[1]).map F.functor :=
        yonedaEquiv.symm_apply_eq.2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply])
      simp only [vertexEdge, homOfVertex, h, uncurry_natural_right, ← Category.assoc]
      rfl
    rintro U _ ⟨x, rfl⟩ f e
    have nat : ((ihom (SSet.stdSimplex.obj m.unop)).obj D.carrier).map f.op
        (((ihom _).map F.functor).app U x.1) = ((ihom _).map F.functor).app _
          (((ihom (SSet.stdSimplex.obj m.unop)).obj C.carrier).map f.op x.1) :=
      (NatTrans.naturality_apply _ _ _).symm
    change D.labeled.mem (vertexEdge (((pre e).app D.carrier).app _
      (((ihom (SSet.stdSimplex.obj m.unop)).obj D.carrier).map f.op
        (((ihom _).map F.functor).app U x.1))))
    rw [nat, key]
    exact F.map_labeled _ (x.2 f e))
  naturality m k θ := by
    apply (cancel_mono (Subcomplex.ι _)).1
    simp only [labeledB, filteredObjects, SimplicialObject.fullSub]
    congr 1

/-- `B : ℓWald∞ ⟶ D(Wald∞)` as a functor `ℓWald∞ ⥤ sSet∞^{Δᵒᵖ}`, `(C, wC) ↦ B∗(C, wC)`, the
virtual Waldhausen ∞-category `B(C, wC)` given by the simplicial ∞-category presenting it.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.9.
Catalogue: ht-not-b-wald-d-wald-the-virtual-waldhausen-category-of-a-labeled-w. -/
def labeledBFunctor : LabeledWaldhausenQCat.{u} ⥤ SimplicialObject SSet.{u} where
  obj := labeledB
  map := labeledBMap
  map_id C := by
    refine NatTrans.ext (funext fun m => ?_)
    ext n x
    apply Subtype.ext
    change ((ihom (SSet.stdSimplex.obj m.unop)).map (𝟙 C.carrier)).app n x.1 = x.1
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp F G := by
    refine NatTrans.ext (funext fun m => ?_)
    ext n x
    apply Subtype.ext
    change ((ihom (SSet.stdSimplex.obj m.unop)).map (F.functor ≫ G.functor)).app n x.1 =
      ((ihom _).map G.functor).app n (((ihom _).map F.functor).app n x.1)
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- `σ*_{(C,wC)}` on the fibre over `m`: `(m, X) ↦ X₀`, evaluation at the vertex `0`. The map
`H(D, B(C, wC)) ⟶ w Fun_{Wald∞}(D, C)` needs `H(D, -)` (§5), not defined here.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.11.
Catalogue: ht-not-the-section-and-the-map-h-d-b-c-wc-w-funwald-d-c. -/
def sectionEval (C : LabeledWaldhausenQCat.{u}) (m : SimplexCategoryᵒᵖ) :
    ((labeledB C).obj m : SSet.{u}) ⟶ C.carrier :=
  Subcomplex.ι _ ≫ evalAt C.carrier (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m.unop.len + 1)))

/-- The simplices of `X` whose vertices satisfy `V` and whose edges satisfy `E`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.11.
Catalogue: ht-not-the-section-and-the-map-h-d-b-c-wc-w-funwald-d-c. -/
def edgeSubcomplex (X : SSet.{u}) (V : X _⦋0⦌ → Prop) (E : X _⦋1⦌ → Prop) : X.Subcomplex where
  obj U := {σ | (∀ f : ⦋0⦌ ⟶ U.unop, V (X.map f.op σ)) ∧ ∀ f : ⦋1⦌ ⟶ U.unop, E (X.map f.op σ)}
  map i σ hσ := ⟨fun f => by
      have := hσ.1 (f ≫ i.unop)
      rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this,
    fun f => by
      have := hσ.2 (f ≫ i.unop)
      rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this⟩

/-- `w Fun_{Wald∞}(D, C)`: exact functors `D ⟶ C` and pointwise labeled transformations.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.11.
Catalogue: ht-not-the-section-and-the-map-h-d-b-c-wc-w-funwald-d-c. -/
def wFunWald (D : WaldhausenQCat.{u}) (C : LabeledWaldhausenQCat.{u}) :
    ((ihom D.carrier).obj C.carrier).Subcomplex :=
  edgeSubcomplex _ (fun F => WaldhausenQCat.IsExact D C.toWaldhausenQCat (homOfVertex F))
    fun η => ∀ d, C.labeled.mem (componentEdge η d)

/-- `s` is a coproduct `x ∨ y`: a pushout of `x ⟵ o ⟶ y` with `o` a zero object.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.16.
Catalogue: ht-def-cofinal-subcategory. -/
def IsCoproductVertex (C : SSet.{u}) (x y s : C _⦋0⦌) : Prop :=
  ∃ (o : C _⦋0⦌) (f'' : Edge o y) (g : Edge y s) (g'' : Edge o x) (f : Edge x s) (h : Edge o s)
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    IsZeroVertex C o ∧ IsPushoutSquare τ₁ τ₂

/-- The full Waldhausen subcategory on `S` (a standing hypothesis) is strongly cofinal: every `X`
has a `Y` with `X ∨ Y` in `S`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.16.
Catalogue: ht-def-cofinal-subcategory. -/
def IsStronglyCofinal (W : WaldhausenQCat.{u}) (S : W.carrier _⦋0⦌ → Prop) : Prop :=
  ∀ x, ∃ y s, IsCoproductVertex W.carrier x y s ∧ S s

/-- `w†A = wA ∩ A†`, the labeled ingressive edges (a pair structure, not a labeling).
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.19.
Catalogue: ht-not-the-w-pair-structure-its-filtered-object-subpair-and-the-ind. -/
def daggerLabeled (A : LabeledWaldhausenQCat.{u}) : PairStructure A.carrier :=
  ⟨fun e => A.labeled.mem e ∧ A.ingressive.mem e,
    fun e h => ⟨A.labeled.equivalence_mem e h, A.ingressive.equivalence_mem e h⟩,
    fun σ h₁ h₂ => ⟨A.labeled.comp_mem σ h₁.1 h₂.1, A.ingressive.comp_mem σ h₁.2 h₂.2⟩⟩

/-- `B(A, w†A) ⊆ F(A)`: filtered objects all of whose (ingressive) steps are labeled.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.19.
Catalogue: ht-not-the-w-pair-structure-its-filtered-object-subpair-and-the-ind. -/
def daggerLabeledB (A : LabeledWaldhausenQCat.{u}) : SimplicialObject SSet.{u} :=
  filteredObjects A.carrier (daggerLabeled A).mem

/-- The square `(σ₁, σ₂)` (`σ₁ : x'' ⟶ y'' ⟶ y`, `σ₂ : x'' ⟶ x ⟶ y`) is an ingressive
morphism `(x'' ⟶ y'') ⟶ (x ⟶ y)` of `F₁`: `x'' ⟶ x` and the corner map `x ⊔_{x''} y'' ⟶ y`
(the apex of the edge from a colimit cocone to the square's cocone) are ingressive.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.19.
Catalogue: ht-not-the-w-pair-structure-its-filtered-object-subpair-and-the-ind. -/
def IsIngressiveSquare {X : SSet.{u}} (I : PairStructure X) (σ₁ σ₂ : X _⦋2⦌) : Prop :=
  ∃ (x'' x y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
    (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h)
    (c d : (coconeSpace (hornSpan g'' f'')) _⦋0⦌) (ε : Edge c d),
    τ₁.simplex = σ₁ ∧ τ₂.simplex = σ₂ ∧ IsColimitCocone c ∧
    squareTriangle (coconeSquare d horn₂₀.ι₀₁) 1 = τ₂.simplex ∧
    squareTriangle (coconeSquare d horn₂₀.ι₀₁) 0 = X.σ 1 h.edge ∧
    squareTriangle (coconeSquare d horn₂₀.ι₀₂) 1 = τ₁.simplex ∧
    squareTriangle (coconeSquare d horn₂₀.ι₀₂) 0 = X.σ 1 h.edge ∧ I.mem g''.edge ∧
    I.mem ((pullback.snd _ _ : coconeSpace (hornSpan g'' f'') ⟶ X).app _ ε.edge)

/-- `η ∈ w†Fun_Pair(D, A)`: every `η_X` is ingressive and labeled, and for every ingressive
`f : X ⟶ Y` of `D` the square `η|_{f × Δ¹}` is an ingressive edge of `F₁(A)`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.19.
Catalogue: ht-not-the-w-pair-structure-its-filtered-object-subpair-and-the-ind. -/
def IsDaggerLabeledTransformation {D : SSet.{u}} (ID : PairStructure D)
    (A : LabeledWaldhausenQCat.{u}) (η : ((ihom D).obj A.carrier) _⦋1⦌) : Prop :=
  (∀ d, (daggerLabeled A).mem (componentEdge η d)) ∧ ∀ f : D _⦋1⦌, ID.mem f →
    IsIngressiveSquare A.ingressive
      (squareTriangle ((yonedaEquiv.symm f ▷ Δ[1]) ≫ uncurry (yonedaEquiv.symm η)) 0)
      (squareTriangle ((yonedaEquiv.symm f ▷ Δ[1]) ≫ uncurry (yonedaEquiv.symm η)) 1)

/-- `wFun_Pair(D, A)` (`dagger = false`) and `w†Fun_Pair(D, A)` (`dagger = true`): functors of
pairs `D ⟶ A` with pointwise labeled, resp. `w†`, natural transformations.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.19.
Catalogue: ht-not-the-w-pair-structure-its-filtered-object-subpair-and-the-ind. -/
def labeledFunPair {D : SSet.{u}} (ID : PairStructure D) (A : LabeledWaldhausenQCat.{u})
    (dagger : Bool) : ((ihom D).obj A.carrier).Subcomplex :=
  edgeSubcomplex _ (fun F => ∀ e, ID.mem e → A.ingressive.mem ((homOfVertex F).app _ e))
    fun η => if dagger then IsDaggerLabeledTransformation ID A η
      else ∀ d, A.labeled.mem (componentEdge η d)

/-- `w†Fun_{Wald∞}(D, A) ⊆ w†Fun_{Pair∞}(D, A)` for a Waldhausen `D`: exact functors `D ⟶ A` and
`w†`-transformations (every `η_X` labeled and ingressive, ingressive squares over ingressives).
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.19.
Catalogue: ht-not-the-w-pair-structure-its-filtered-object-subpair-and-the-ind. -/
def daggerFunWald (D : WaldhausenQCat.{u}) (A : LabeledWaldhausenQCat.{u}) :
    ((ihom D.carrier).obj A.carrier).Subcomplex :=
  edgeSubcomplex _ (fun F => WaldhausenQCat.IsExact D A.toWaldhausenQCat (homOfVertex F))
    (IsDaggerLabeledTransformation D.ingressive A)

/-- `(A, wA)` has enough cofibrations: for every small pair `D`, `w†Fun_Pair(D, A) ↪
wFun_Pair(D, A)` is a weak homotopy equivalence.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 9.21.
Catalogue: ht-def-enough-cofibrations. -/
def HasEnoughCofibrations (A : LabeledWaldhausenQCat.{u}) : Prop :=
  ∀ (D : SSet.{u}) (ID : PairStructure D), D.Quasicategory →
    IsWeakEquivalence (Subcomplex.homOfLE (show labeledFunPair ID A true ≤ labeledFunPair ID A false
      from fun _ _ hσ => ⟨hσ.1, fun f d => ((hσ.2 f).1 d).1⟩))

/-- `e : Δ¹ ⟶ N(Ar[n])` is a row edge `(i, j) ⟶ (i, k)`.
See more: Barwick, On the algebraic K-theory of higher categories, p. 51, prose.
Catalogue: ht-con-waldhausen-s-construction-2. -/
def IsRowEdge {n : ℕ} (e : Δ[1] ⟶ nerve (ULift.{u} (SimplexCategory.Ar n))) : Prop :=
  ((yonedaEquiv e).obj 0).down.1.1 = ((yonedaEquiv e).obj 1).down.1.1

/-- `S∗(C) : NΔᵒᵖ ⟶ Wald∞` for a pair `(C, I)`: `S_m(C)` is `Gap([m], C)` with ingressive rows
`A(i,j) ⟶ A(i,k)` (the totally filtered objects `0 ↪ A(0,1) ↪ ⋯ ↪ A(0,m)` with chosen quotients
`A(i,j) = A(0,j)/A(0,i)`), and `η^*A = A ∘ Ar[η]`, `(η^*A)(0,j) = X_{η(j)}/X_{η(0)}`. The levels
are quasi-categories only: the ingressive pair structure on `S_m(C)` (corner maps
`X_j ⊔_{X_{j-1}} Y_{j-1} ⟶ Y_j` ingressive) is not given, so `S∗` is not `Wald∞`-valued here.
See more: Barwick, On the algebraic K-theory of higher categories, p. 51, prose.
Catalogue: ht-con-waldhausen-s-construction-2. -/
def waldhausenS (C : SSet.{u}) (I : PairStructure C) : SimplicialObject SSet.{u} :=
  SimplicialObject.fullSub (sInfty C)
    (fun n F => ∀ e, IsRowEdge e → I.mem (vertexEdge (((pre e).app C).app _ F.1)))
    fun _ _ θ x hx e he => by
      have := hx (e ≫ nerveMap (SimplexCategory.Ar.map.{u} θ.unop.toOrderHom).monotone.functor)
        (congrArg θ.unop.toOrderHom he)
      simp only [pre_map, NatTrans.comp_app, CategoryTheory.comp_apply] at this
      exact this

/-- The algebraic K-theory space by Waldhausen's formula `K(C) = Ω|ιS∗(C)|` (loops at `x`),
`ι = coreFunctor`;
See more: Barwick, On the algebraic K-theory of higher categories, Definition 10.1.
Catalogue: ht-def-algebraic-k-theory-waldhausen-k-theory. -/
abbrev waldhausenK (W : WaldhausenQCat.{u})
    (x : toTop.obj (realizationH (waldhausenS W.carrier W.ingressive ⋙ coreFunctor))) : Type u :=
  LoopSpace (toTop.obj (realizationH (waldhausenS W.carrier W.ingressive ⋙ coreFunctor))) x

/-- `(i, j) ↦ (i + 1, j + 1)`, identifying `F_m(A)` with `S_{m+1}(A)`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 8.8.
Catalogue: ht-not-k-the-virtual-waldhausen-category-attached-to-an-exact-funct. -/
def decalage (m : ℕ) : Fin (m + 1) →o Fin (m + 2) := ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

/-- `K(ψ)_m = F_m(A) ×_{S_m(A)} S_m(B)` for `ψ : B ⟶ A` (exact): `G ∈ S_{m+1}(A)` (rows `X`,
`X/X₀`) and `U ∈ S_m(B)` with `G(i+1, j+1) = ψ(U(i, j))`; the realization is not in Canon.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 8.8.
Catalogue: ht-not-k-the-virtual-waldhausen-category-attached-to-an-exact-funct. -/
def relativeKLevel (A B : WaldhausenQCat.{u}) (ψ : B.carrier ⟶ A.carrier) (m : ℕ) : SSet.{u} :=
  pullback (Subcomplex.ι _ ≫ Subcomplex.ι _ ≫ (pre (nerveMap
      (SimplexCategory.Ar.map.{u} (decalage m)).monotone.functor)).app A.carrier :
        ((waldhausenS A.carrier A.ingressive).obj (op ⦋m + 1⦌) : SSet.{u}) ⟶ _)
    (Subcomplex.ι _ ≫ Subcomplex.ι _ ≫ (ihom _).map ψ :
      ((waldhausenS B.carrier B.ingressive).obj (op ⦋m⦌) : SSet.{u}) ⟶ _)

end SSet
