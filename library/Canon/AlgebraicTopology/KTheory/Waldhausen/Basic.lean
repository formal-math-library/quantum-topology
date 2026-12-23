import Canon.AlgebraicTopology.CofibrationCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Topology.Homotopy.HomotopyGroup
/-!
# Waldhausen categories

Categories with w-cofibrations and Waldhausen categories, the exact functors between them, and the
arrow category of a Waldhausen category.

Waldhausen's construction takes `[n]` to the category of diagrams on the pairs `i ≤ j` in `[n]`
whose diagonal entries are zero objects, whose maps in the second index are w-cofibrations and whose
squares are pushouts. Its weak equivalences form a simplicial category, and the homotopy groups of
the realisation of that category are the algebraic K-groups.
-/

universe v u v' u'

open CategoryTheory Limits ZeroObject Simplicial Opposite Topology

local notation "Ar[" n "]" => {p : Fin (n + 1) × Fin (n + 1) // Prod.fst p ≤ Prod.snd p}
local notation "arLE(" a ", " b ")" =>
  Iff.mpr Subtype.mk_le_mk (Iff.mpr Prod.mk_le_mk (And.intro a b))

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [CategoryWithCofibrations C] [HasZeroObject C]

/-- A category with w-cofibrations: the w-cofibrations form a subcategory containing the
isomorphisms; `* → A` is a w-cofibration; pushouts along w-cofibrations exist, and the cobase change
of a w-cofibration is one.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Blumberg–Mandell, Localization for THH(ku) and the topological Hochschild and cyclic
homology of Waldhausen categories, arXiv:1111.4003, Chapter 2, opening definition, (i)–(iii) (Cof
1–3); Weibel, The K-book, Chapter IV, Definition 8.1.
Catalogue: ht-def-waldhausen-s-category-with-cofibrations. -/
class IsCategoryWithWCofibrations : Prop where
  /-- the w-cofibrations form a subcategory -/
  isMultiplicative : (cofibrations C).IsMultiplicative
  /-- every isomorphism is a w-cofibration -/
  isomorphisms_le : MorphismProperty.isomorphisms C ≤ cofibrations C
  /-- the map `* → A` is a w-cofibration -/
  cofibrations_from_zero (A : C) : cofibrations C ((isZero_zero C).to_ A)
  /-- pushouts along w-cofibrations exist -/
  hasPushout {A B B' : C} (i : A ⟶ B) (f : A ⟶ B') : cofibrations C i → HasPushout i f
  /-- w-cofibrations are stable under cobase change -/
  isStableUnderCobaseChange : (cofibrations C).IsStableUnderCobaseChange

variable [CategoryWithWeakEquivalences C]

/-- A Waldhausen category: a category with w-cofibrations whose weak equivalences form a
subcategory containing the isomorphisms, with the gluing axiom: given pushouts of `B ↢ A → B'` and
`B₁ ↢ A₁ → B₁'` (the w-cofibrations are `i : A ↣ B` and `i₁ : A₁ ↣ B₁`) and weak equivalences
`a, b, c` between them, the map of pushouts is a weak equivalence.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, opening definition
(WC-1)–(WC-4); Saturation Axiom after Proposition 1; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009.
Catalogue: ht-def-waldhausen-category-2. -/
class IsWaldhausenCategory : Prop extends IsCategoryWithWCofibrations C where
  /-- the weak equivalences form a subcategory -/
  isMultiplicative_weakEquivalences : (weakEquivalences C).IsMultiplicative
  /-- every isomorphism is a weak equivalence -/
  isomorphisms_le_weakEquivalences : MorphismProperty.isomorphisms C ≤ weakEquivalences C
  /-- the gluing axiom -/
  gluing {A B B' P A₁ B₁ B₁' P₁ : C} {i : A ⟶ B} {f : A ⟶ B'} {u : B ⟶ P} {u' : B' ⟶ P}
    {i₁ : A₁ ⟶ B₁} {f₁ : A₁ ⟶ B₁'} {v : B₁ ⟶ P₁} {v' : B₁' ⟶ P₁}
    (sq : IsPushout f i u' u) (sq₁ : IsPushout f₁ i₁ v' v) (a : A ⟶ A₁) (b : B ⟶ B₁)
    (c : B' ⟶ B₁') (hb : i ≫ b = a ≫ i₁) (hc : f ≫ c = a ≫ f₁) (hi : cofibrations C i)
    (hi₁ : cofibrations C i₁) (wa : weakEquivalences C a) (wb : weakEquivalences C b)
    (wc : weakEquivalences C c) : weakEquivalences C
      (sq.desc (c ≫ v') (b ≫ v) (by rw [reassoc_of% hc, sq₁.w, reassoc_of% hb]))

/-- A saturated Waldhausen category: its weak equivalences satisfy two-out-of-three.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, opening definition
(WC-1)–(WC-4); Saturation Axiom after Proposition 1; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009.
Catalogue: ht-def-waldhausen-category-2. -/
class IsSaturatedWaldhausenCategory : Prop extends IsWaldhausenCategory C where
  /-- two-out-of-three for weak equivalences -/
  twoOutOfThree : (weakEquivalences C).HasTwoOutOfThreeProperty

attribute [instance] IsCategoryWithWCofibrations.isMultiplicative
  IsWaldhausenCategory.isMultiplicative_weakEquivalences

variable {C} in
/-- *Exact functors* of Waldhausen categories: w-cofibrations, weak equivalences and pushouts along
w-cofibrations go to w-cofibrations, weak equivalences and pushouts, and `0` to a zero object.
Wider than EKMM VI.1.3: the print sends the preferred zero `∗` to `∗`; here `F` need only send `0`
to some zero object (`isZero_obj_zero`), so on a category with two zero objects the functor that
swaps them counts as exact, though it moves `∗`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, 'model functor', p.
18-8 (before Proposition 5).
Catalogue: ht-def-exact-functor-waldhausen-category. -/
class IsWaldhausenExact {D : Type u'} [Category.{v'} D] [CategoryWithCofibrations D]
    [CategoryWithWeakEquivalences D] [HasZeroObject D] (F : C ⥤ D) : Prop where
  /-- `F` preserves w-cofibrations -/
  map_cofibrations ⦃X Y : C⦄ (f : X ⟶ Y) : cofibrations C f → cofibrations D (F.map f)
  /-- `F` preserves weak equivalences -/
  map_weakEquivalences ⦃X Y : C⦄ (f : X ⟶ Y) : weakEquivalences C f → weakEquivalences D (F.map f)
  /-- `F` sends the zero object to a zero object -/
  isZero_obj_zero : IsZero (F.obj 0)
  /-- `F` preserves pushouts along w-cofibrations -/
  isPushout_map {A B B' P : C} {i : A ⟶ B} {f : A ⟶ B'} {u : B ⟶ P} {u' : B' ⟶ P}
    (sq : IsPushout f i u' u) (hi : cofibrations C i) :
    IsPushout (F.map f) (F.map i) (F.map u') (F.map u)

/-- `MOR V`: a square `(f, f')` is a w-cofibration when `f` and `f'` are (Mathlib's
`MorphismProperty.arrow`). A scoped instance (`HomotopicalAlgebra.Waldhausen`): globally it would
give the full subcategory `CofibrationArrow C` a second class through Mathlib's `FullSubcategory`
instances.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, Observation after
Proposition 1.
Catalogue: ht-def-arrow-category. -/
@[reducible] def Arrow.categoryWithCofibrations : CategoryWithCofibrations (Arrow C) :=
  ⟨(cofibrations C).arrow⟩

/-- `MOR V`: a square `(f, f')` is a weak equivalence when `f` and `f'` are (Mathlib's
`MorphismProperty.arrow`). A scoped instance (`HomotopicalAlgebra.Waldhausen`): globally it would
give the full subcategory `CofibrationArrow C` a second, not reducibly equal, class through
Mathlib's `FullSubcategory` instance.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, Observation after
Proposition 1.
Catalogue: ht-def-arrow-category. -/
@[reducible] def Arrow.categoryWithWeakEquivalences : CategoryWithWeakEquivalences (Arrow C) :=
  ⟨(weakEquivalences C).arrow⟩

namespace Waldhausen

attribute [scoped instance] Arrow.categoryWithCofibrations Arrow.categoryWithWeakEquivalences

end Waldhausen

/-- `S_nV`: diagrams `A : Ar[n] ⥤ V` with each `A_{i,i}` a zero object, every `A_{i,j} → A_{i,k}`
a w-cofibration and every square `A_{i,j} → A_{i,k}, A_{j,j} → A_{j,k}` a pushout; morphisms are
natural maps.
Wider than usual (EKMM; BGT p. 44), where `A_{i,i} = ∗`: here `A_{i,i}` is any zero object
(`IsZero`), so `S_0V` is the full subcategory of zero objects, not a single object, and `S_1V` is
equivalent, not isomorphic, to `V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, definition of S_nC
and Lemma before Proposition 5; Proposition 5; Blumberg–Mandell, The localization sequence for the
algebraic K-theory of topological K-theory, arXiv:math/0606513 (Waldhausen's S_bullet construction).
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
p. 43–44, unnumbered (recalled at the start of §7.1).
Catalogue: ht-con-waldhausen-s-construction-3. -/
abbrev SCategory (n : ℕ) := ObjectProperty.FullSubcategory fun A : Ar[n] ⥤ C ↦
  (∀ i, IsZero (A.obj ⟨(i, i), le_rfl⟩)) ∧ ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
    cofibrations C (A.map (homOfLE (x := (⟨(i, j), hij⟩ : Ar[n]))
      (y := ⟨(i, k), hij.trans hjk⟩) arLE(le_rfl, hjk))) ∧
    IsPushout (A.map (homOfLE (x := (⟨(i, j), hij⟩ : Ar[n])) (y := ⟨(j, j), le_rfl⟩)
        arLE(hij, le_rfl)))
      (A.map (homOfLE (x := (⟨(i, j), hij⟩ : Ar[n])) (y := ⟨(i, k), hij.trans hjk⟩)
        arLE(le_rfl, hjk)))
      (A.map (homOfLE (x := (⟨(j, j), le_rfl⟩ : Ar[n])) (y := ⟨(j, k), hjk⟩) arLE(le_rfl, hjk)))
      (A.map (homOfLE (x := (⟨(i, k), hij.trans hjk⟩ : Ar[n])) (y := ⟨(j, k), hjk⟩)
        arLE(hij, le_rfl)))

/-- A map `f : A ⟶ B` of `S_nV` is a w-cofibration when, for all `i ≤ j ≤ k`, the corner map
`A_{i,k} ⊔_{A_{i,j}} B_{i,j} → B_{i,k}` is a w-cofibration of `V` (for `i = j` it is the component
`f_{i,k}`); the pushout is any pushout square, as for `CofibrationArrow`. Asking only that each `f_{0,j}` be a w-cofibration is not enough: the other `f_{i,j}` need not then be w-cofibrations.
Original citation: Waldhausen, Algebraic K-theory of spaces.
See more: Blumberg–Mandell, The localization sequence for the algebraic K-theory of topological
K-theory, arXiv:math/0606513, §2, before Definition 2.7 (after Waldhausen, 1985).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, definition of S_nC
and Lemma before Proposition 5; Proposition 5 (Waldhausen's S_bullet construction).
Catalogue: ht-con-waldhausen-s-construction-3. -/
instance SCategory.categoryWithCofibrations (n : ℕ) :
    CategoryWithCofibrations (SCategory C n) where
  cofibrations A B f := ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
    ∃ (P : C) (inl : A.obj.obj ⟨(i, k), hij.trans hjk⟩ ⟶ P) (inr : B.obj.obj ⟨(i, j), hij⟩ ⟶ P)
      (sq : IsPushout (A.obj.map (homOfLE (x := (⟨(i, j), hij⟩ : Ar[n]))
        (y := ⟨(i, k), hij.trans hjk⟩) arLE(le_rfl, hjk))) (f.hom.app ⟨(i, j), hij⟩) inl inr),
      cofibrations C (sq.desc (f.hom.app ⟨(i, k), hij.trans hjk⟩)
        (B.obj.map (homOfLE (x := (⟨(i, j), hij⟩ : Ar[n])) (y := ⟨(i, k), hij.trans hjk⟩)
          arLE(le_rfl, hjk))) (f.hom.naturality _))

/-- A map of `S_nV` is a weak equivalence when each component `A_{i,j} → B_{i,j}` is: Mathlib's
objectwise class `MorphismProperty.functorCategory` on `Ar[n] ⥤ V`, restricted to `S_nV`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, definition of S_nC
and Lemma before Proposition 5; Proposition 5; Blumberg–Mandell, The localization sequence for the
algebraic K-theory of topological K-theory, arXiv:math/0606513 (Waldhausen's S_bullet construction).
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
p. 43–44, unnumbered (recalled at the start of §7.1).
Catalogue: ht-con-waldhausen-s-construction-3. -/
instance SCategory.categoryWithWeakEquivalences (n : ℕ) :
    CategoryWithWeakEquivalences (SCategory C n) :=
  ⟨((weakEquivalences C).functorCategory Ar[n]).inverseImage (ObjectProperty.ι _)⟩

/-- Waldhausen's `S•V`: `[n] ↦ S_nV`, with `θ^* : S_nV ⥤ S_mV`, `(θ^*A)_{i,j} = A_{θi,θj}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, definition of S_nC
and Lemma before Proposition 5; Proposition 5; Blumberg–Mandell, The localization sequence for the
algebraic K-theory of topological K-theory, arXiv:math/0606513 (Waldhausen's S_bullet construction).
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
p. 43–44, unnumbered (recalled at the start of §7.1).
Catalogue: ht-con-waldhausen-s-construction-3. -/
def sConstruction : SimplicialObject Cat.{v, max u v} where
  obj n := Cat.of (SCategory C n.unop.len)
  map {n m} θ := Functor.toCatHom (C := SCategory C n.unop.len) (D := SCategory C m.unop.len) <|
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ C).obj (Monotone.functor
      (f := fun p : Ar[m.unop.len] ↦ (⟨(θ.unop.toOrderHom p.1.1, θ.unop.toOrderHom p.1.2),
        θ.unop.toOrderHom.monotone p.2⟩ : Ar[n.unop.len]))
      fun _ _ h ↦ arLE(θ.unop.toOrderHom.monotone (Prod.le_def.1 (Subtype.coe_le_coe.2 h)).1,
        θ.unop.toOrderHom.monotone (Prod.le_def.1 (Subtype.coe_le_coe.2 h)).2)))
    fun A ↦ ⟨fun _ ↦ A.2.1 _, fun _ _ _ _ _ ↦ A.2.2 _ _ _ _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

section NotationPlumbing

/-- The objectwise class `W.functorCategory J` is multiplicative when `W` is.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, definition of S_nC
and Lemma before Proposition 5; Proposition 5; Blumberg–Mandell, The localization sequence for the
algebraic K-theory of topological K-theory, arXiv:math/0606513 (Waldhausen's S_bullet construction).
Catalogue: ht-con-waldhausen-s-construction-3. -/
instance isMultiplicative_functorCategory {D : Type u'} [Category.{v'} D]
    (W : MorphismProperty D) [W.IsMultiplicative] (J : Type*) [Category J] :
    (W.functorCategory J).IsMultiplicative where
  id_mem _ _ := W.id_mem _
  comp_mem _ _ hf hg j := W.comp_mem _ _ (hf j) (hg j)

/-- The weak equivalences of `S_nV` form a subcategory when those of `V` do (the generic
`functorCategory` instance and Mathlib's `inverseImage` instance).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, definition of S_nC
and Lemma before Proposition 5; Proposition 5; Blumberg–Mandell, The localization sequence for the
algebraic K-theory of topological K-theory, arXiv:math/0606513 (Waldhausen's S_bullet construction).
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
p. 43–44, unnumbered (recalled at the start of §7.1).
Catalogue: ht-con-waldhausen-s-construction-3. -/
instance SCategory.isMultiplicative [(weakEquivalences C).IsMultiplicative] (n : ℕ) :
    (weakEquivalences (SCategory C n)).IsMultiplicative :=
  inferInstanceAs (MorphismProperty.IsMultiplicative
    (((weakEquivalences C).functorCategory Ar[n]).inverseImage (ObjectProperty.ι _)))

end NotationPlumbing

/-- `wS•V`: the simplicial category `[n] ↦ wS_nV` of weak equivalences in `S_nV`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §18, definition of S_nC
and Lemma before Proposition 5; Proposition 5; Blumberg–Mandell, The localization sequence for the
algebraic K-theory of topological K-theory, arXiv:math/0606513 (Waldhausen's S_bullet construction).
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
p. 43–44, unnumbered (recalled at the start of §7.1).
Catalogue: ht-con-waldhausen-s-construction-3. -/
def wSConstruction [(weakEquivalences C).IsMultiplicative] : SimplicialObject Cat.{v, max u v} where
  obj n := Cat.of (WideSubcategory (weakEquivalences (SCategory C n.unop.len)))
  map {n m} θ := Functor.toCatHom (C := WideSubcategory (weakEquivalences (SCategory C n.unop.len)))
    (D := WideSubcategory (weakEquivalences (SCategory C m.unop.len)))
    { obj X := ⟨((sConstruction C).map θ).toFunctor.obj X.obj⟩
      map f := ⟨((sConstruction C).map θ).toFunctor.map f.hom, fun _ ↦ f.property _⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Waldhausen

/-- The algebraic K-groups of a Waldhausen category: `K_nV = π_{n+1}(|wS•V|, *)` for `n ≥ 0`,
based at the vertex `* ∈ wS_0V`, where `|wS•V|` realises the diagonal of the nerve of `wS•V`;
`K_nV` is a point for `n < 0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Weibel, The K-book, Chapter IV, Definition 8.5.
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
p. 44, unnumbered.
Catalogue: ht-def-algebraic-k-theory-of-a-waldhausen-category. -/
noncomputable def KGroup [IsWaldhausenCategory C] (n : ℤ) : Type (max u v) :=
  match n with
  | .ofNat n =>
    let X : SSet.{max u v} :=
      Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj (wSConstruction C ⋙ nerveFunctor)
    let z : WideSubcategory (weakEquivalences (SCategory C 0)) :=
      ⟨⟨(Functor.const _).obj 0, fun _ ↦ isZero_zero C, fun _ _ _ _ _ ↦
        ⟨(cofibrations C).id_mem _, IsPushout.id_vert (𝟙 _)⟩⟩⟩
    π_ (n + 1) (SSet.toTop.obj X) (TopCat.toSSetObjEquiv _ _
      ((sSetTopAdj.unit.app X).app (op ⦋0⦌) (ComposableArrows.mk₀ z))
        (default : stdSimplex ℝ (Fin 1)))
  | .negSucc _ => PUnit

/-- `K_nV` is a group: the homotopy group `π_{n+1}(|wS•V|, *)` for `n ≥ 0`, trivial for `n < 0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Weibel, The K-book, Chapter IV, Definition 8.5; Asok–Østvær, A^1-homotopy theory and
contractible varieties: a survey, arXiv:1903.07851, Ch. IV, Definition 8.5.
Catalogue: ht-def-algebraic-k-theory-of-a-waldhausen-category. -/
noncomputable instance KGroup.instGroup [IsWaldhausenCategory C] (n : ℤ) : Group (KGroup C n) :=
  match n with
  | .ofNat n => by dsimp only [KGroup]; infer_instance
  | .negSucc _ => by dsimp only [KGroup]; infer_instance

end Waldhausen

end HomotopicalAlgebra
