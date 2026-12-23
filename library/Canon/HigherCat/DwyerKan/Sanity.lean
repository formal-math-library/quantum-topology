import Canon.HigherCat.DwyerKan
import Canon.HigherCat.CompleteSegalSpace.Sanity
import Canon.HigherCat.SegalSpace.Sanity
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.BoundaryInclusion
import Canon.Lemmas.HigherCat.ChaoticNerve
import Canon.Lemmas.HigherCat.IsoNerveArrows
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Order.Antisymmetrization

/-!
# Tests of equivalent objects, Dwyer–Kan equivalences and completions

The recursive notions of `Canon.HigherCat.DwyerKan` are tested on their formal properties and
on four families of examples. The predicate `IsHomotopyCategory X ob e` says that bijections `e`
identify the homotopy category of `X` with a given category: arrows up to equivalence are its
morphisms, and composition is given by the composition witnesses. Whenever it holds,
equivalence of objects is isomorphism in that category. For a simplicial space the classes of
arrows are the path components of the spaces of arrows, and two objects are equivalent exactly
when two classes of arrows between them compose to the identity classes in both orders, for
the composition relation `IsComposite` of the simplicial space. Maps of n-uple simplicial
spaces preserve equivalence of objects, a Dwyer–Kan equivalence is surjective on classes of
objects up to equivalence, and Dwyer–Kan equivalences and completions are stable under
composition with isomorphisms.

* Without any direction an n-uple simplicial space is a single space. There equivalence of
  objects is lying in one path component, a Dwyer–Kan equivalence is a weak homotopy equivalence,
  and a completion is a weak homotopy equivalence into a Kan complex, unique up to a weak
  homotopy equivalence compatible with the completion maps up to homotopy. Between the nerves of two
  groupoids, a functor induces a Dwyer–Kan equivalence exactly when it is an equivalence of
  categories; so a homomorphism of groups, which always induces a bijection on path components
  of the nerves, induces a Dwyer–Kan equivalence only when it is bijective.
* In any number of directions, two objects joined by an edge of the space of objects are
  equivalent, and every isomorphism is a Dwyer–Kan equivalence; so is every levelwise weak
  homotopy equivalence between n-uple simplicial spaces whose levels are Kan complexes. In the
  constant n-uple simplicial space on a Kan complex, equivalence of objects is lying in one
  path component, and two objects with an arrow from one to the other are equivalent; a map
  into a Kan complex that induces a Dwyer–Kan equivalence of constant n-uple simplicial spaces
  is bijective on path components, and a map of discrete spaces does so exactly when it is
  bijective.
* A simplicial space whose space of objects is a point has its level `1` as the space of
  arrows, and a map of such simplicial spaces is a Dwyer–Kan equivalence exactly when it is a
  weak homotopy equivalence on the levels `1`. A homomorphism of groups induces a map of
  simplicial spaces of this kind whose spaces of arrows are the nerves of the groups: it is
  bijective on the path components of the spaces of arrows, but a Dwyer–Kan equivalence only
  when the homomorphism is bijective.
* In a levelwise product of two n-uple simplicial spaces the space of arrows between two objects
  is the product of the spaces of arrows between their components. So two objects of the product
  are equivalent exactly when their components are, and Dwyer–Kan equivalences are closed under
  products: the levelwise product of two Dwyer–Kan equivalences of n-uple simplicial spaces is
  a Dwyer–Kan equivalence. A levelwise product of two complete n-fold Segal spaces is complete,
  so the levelwise product of two completions is a completion: the completion of a product is
  the product of the completions.
* A Segal space, regarded as a 1-uple simplicial space, has a homotopy category: composition of
  classes of arrows is an operation on classes, unital and associative. So equivalence of
  objects is transitive there, and the composite of two Dwyer–Kan equivalences of simplicial
  spaces into a Segal space is a Dwyer–Kan equivalence. A map of simplicial spaces is a
  Dwyer–Kan equivalence exactly when it is essentially surjective and a weak homotopy
  equivalence on all spaces of arrows `mapSpace`; between Segal spaces such a map reflects
  equivalence of objects, so it is a Dwyer–Kan equivalence exactly when it is bijective on the
  classes of objects up to equivalence and a weak homotopy equivalence on all spaces of arrows,
  and a map whose composite with a Dwyer–Kan equivalence is a Dwyer–Kan equivalence is one; so
  is the first of three composable maps when the composite of the first two and the composite of
  the last two are Dwyer–Kan equivalences. In a Segal space two objects are equivalent exactly
  when an invertible arrow, in the sense of `IsInvertible`, joins their path components; in a
  complete Segal space exactly when they lie in one path component of the space of objects. So
  the path components of the space of objects of a completion are the classes of objects up to
  equivalence.
* A simplicial set `N` gives the 1-uple simplicial space `discreteSpace.obj N` with discrete
  levels. For the nerve of a category, the homotopy category is the category itself: classes of
  arrows are its morphisms, with its identities and its composition. So equivalence of objects is
  isomorphism in the category, a functor induces a Dwyer–Kan equivalence exactly when it is an
  equivalence of categories, and it induces a completion exactly when moreover the only
  isomorphisms of its target are the identity arrows; two such completions of one nerve are
  isomorphic, by an isomorphism that carries one completion map to the other. So the nerve of a
  preordered set is completed by the nerve of its partially ordered quotient, and the nerve of the
  category with two isomorphic objects by the point, through a map that is no weak homotopy
  equivalence on the spaces of objects, while its identity map, a Dwyer–Kan equivalence of a Segal
  space that is not complete, is no completion. The boundary of the 2-simplex, which is not a
  Segal space, maps to the nerve of the ordered set `0 < 1 < 2` by a Dwyer–Kan equivalence that is
  no completion. The nerve of `Fin 2` maps to the point by a Dwyer–Kan equivalence when both are
  regarded as single spaces, but not when they are regarded as simplicial spaces with discrete
  levels.
* In two directions, the nerve of a category `C` gives the 2-uple simplicial space
  `chaoticNerve.obj (nerve C)` of tuples of simplices with common vertices: the double nerve of
  the 2-category with the objects and morphisms of `C` and exactly one 2-morphism between any
  two parallel morphisms. Its spaces of arrows are nerves of codiscrete categories and not
  constant diagrams: any two arrows between the same objects are equivalent, although they lie
  in different path components. There two objects are equivalent exactly when there are
  morphisms between them in both directions, as for the simplices `⦋0⦌` and `⦋1⦌`, which are
  not isomorphic; up to path components of the spaces of arrows, composition is that of `C`,
  and only isomorphic objects have arrows inverse to each other. A functor induces a Dwyer–Kan
  equivalence exactly when every object of its target has morphisms to and from the image of an
  object and it reflects the existence of morphisms; the functor from a monoid to the point
  does, although on spaces of arrows it is a weak homotopy equivalence at the level `(0)` only
  for the trivial monoid. The nerve of a nontrivial monoid, placed in the second of two directions,
  is a 2-uple but not a 2-fold Segal space: it maps to the point by a Dwyer–Kan equivalence that
  is no completion.
* The nerve of a category `C`, with discrete levels, maps to the classification diagram
  `N(C, Iso C)` of `C`, whose level `n` is the nerve of the groupoid of the chains of `n` arrows
  of `C` and their isomorphisms: a chain is a vertex of that level. This map is a Dwyer–Kan
  equivalence for every category: it is a bijection on objects, and the space of arrows of the
  classification diagram between two objects is weakly equivalent to the discrete set of the
  arrows of `C` between them. The classification diagram is a complete Segal space, so that it
  is a completion of the nerve of `C`, for every category `C` (Example 1.23 of the source); its
  levels are not discrete. For a group, viewed as a category with one object, this completion
  is the constant simplicial space on the classifying space of the group, up to weak homotopy
  equivalence of the levels (Remark 1.19 of the source).
-/

namespace HigherCat

universe w v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Equivalent objects -/

/-- Every object is equivalent to itself: the identity arrow is its own inverse, as witnessed
by the degenerate composition witness. -/
theorem IsEquivalentObj.refl : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj),
    IsEquivalentObj X x x
  | 0, _, _ => rfl
  | _ + 1, X, x =>
    ⟨Quot.mk _ (X.idHom x), Quot.mk _ (X.idHom x),
      ⟨X.idComp x, congrArg (Quot.mk _) (compFirst_idComp X x),
        congrArg (Quot.mk _) (compSecond_idComp X x),
        congrArg (Quot.mk _) (compComposite_idComp X x)⟩,
      ⟨X.idComp x, congrArg (Quot.mk _) (compFirst_idComp X x),
        congrArg (Quot.mk _) (compSecond_idComp X x),
        congrArg (Quot.mk _) (compComposite_idComp X x)⟩⟩

/-- Equivalence of objects is symmetric: the two arrows and the two composition witnesses
exchange their roles. -/
theorem IsEquivalentObj.symm : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n} {x y : X.Obj},
    IsEquivalentObj X x y → IsEquivalentObj X y x
  | 0, _, _, _, h => Eq.symm h
  | _ + 1, _, _, _, ⟨u, v, h₁, h₂⟩ => ⟨v, u, h₂, h₁⟩

/-- A map of n-uple simplicial spaces carries equivalent objects to equivalent objects: the
induced maps on the spaces of arrows and of composition witnesses carry morphisms of the
homotopy category, identities and composition witnesses to such. -/
theorem IsEquivalentObj.map : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    {x y : X.Obj}, IsEquivalentObj X x y → IsEquivalentObj Y (objMap f x) (objMap f y)
  | 0, _, _, f, _, _, h => congrArg (SSet.mapπ₀ (f.app (op (zeroIndex 0)))) h
  | n + 1, X, Y, f, x, y, ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ => by
    let F : ∀ a b : X.Obj, Quot (IsEquivalentObj (X.homSpace a b)) →
        Quot (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f b))) := fun a b =>
      Quot.map (objMap (homSpaceMap f a b)) fun _ _ h => IsEquivalentObj.map (homSpaceMap f a b) h
    have c1 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compFirst _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f a b) (objMap (X.compFirst a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compFirst f a b c)
    have c2 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compSecond _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f b c) (objMap (X.compSecond a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compSecond f a b c)
    have c3 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compComposite _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f a c) (objMap (X.compComposite a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compComposite f a b c)
    refine ⟨F x y u, F y x v, ⟨objMap (compSpaceMap f x y x) t, ?_, ?_, ?_⟩,
      ⟨objMap (compSpaceMap f y x y) t', ?_, ?_, ?_⟩⟩
    · exact (congrArg (Quot.mk _) (c1 x y x t)).trans (congrArg (F x y) h1)
    · exact (congrArg (Quot.mk _) (c2 x y x t)).trans (congrArg (F y x) h2)
    · exact (congrArg (Quot.mk _) (c3 x y x t)).trans ((congrArg (F x x) h3).trans
        (congrArg (Quot.mk _) (objMap_homSpaceMap_idHom f x)))
    · exact (congrArg (Quot.mk _) (c1 y x y t')).trans (congrArg (F y x) h1')
    · exact (congrArg (Quot.mk _) (c2 y x y t')).trans (congrArg (F x y) h2')
    · exact (congrArg (Quot.mk _) (c3 y x y t')).trans ((congrArg (F y y) h3').trans
        (congrArg (Quot.mk _) (objMap_homSpaceMap_idHom f y)))

/-- For a simplicial space `X`, the morphisms of the homotopy category from `x` to `y` are the
path components of the space of arrows from `x` to `y`: the class of an arrow corresponds to
its path component. -/
theorem exists_quot_homSpace_equiv_π₀ (X : NUpleSimplicialSpace.{u} 1) (x y : X.Obj) :
    ∃ e : Quot (IsEquivalentObj (X.homSpace x y)) ≃
        SSet.π₀ ((X.homSpace x y).obj (op (zeroIndex 0))),
      ∀ a : (X.homSpace x y).Obj, e (Quot.mk _ a) = SSet.π₀.mk a :=
  ⟨{ toFun := Quot.lift SSet.π₀.mk fun _ _ h => h
     invFun := SSet.π₀.lift (Quot.mk _) fun _ _ h => Quot.sound (SSet.π₀.sound h)
     left_inv := fun q => Quot.inductionOn q fun _ => rfl
     right_inv := fun c => by
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
      rfl }, fun _ => rfl⟩

/-- In a simplicial space `Z`, viewed as a 1-uple simplicial space, two objects `x` and `y` are
equivalent exactly when there are a class `u` of arrows from `x` to `y` and a class `v` of
arrows from `y` to `x` such that the class of the identity of `x` is a composite of `u` and `v`
and the class of the identity of `y` is a composite of `v` and `u`, for the composition relation
`IsComposite` of `Z`. -/
theorem isEquivalentObj_ofSimplicial_iff (Z : SimplicialObject SSet.{u}) (x y : (Z _⦋0⦌) _⦋0⦌) :
    IsEquivalentObj (ofSimplicial.obj Z) x y ↔
      ∃ (u : SSet.π₀ (mapSpace Z x y)) (v : SSet.π₀ (mapSpace Z y x)),
        IsComposite Z u v (SSet.π₀.mk (mapSpace.idPoint Z x)) ∧
          IsComposite Z v u (SSet.π₀.mk (mapSpace.idPoint Z y)) := by
  have hq : ∀ (W : NUpleSimplicialSpace.{u} 0) (a b : W.Obj),
      Quot.mk (IsEquivalentObj W) a = Quot.mk _ b ↔ SSet.π₀.mk a = SSet.π₀.mk b := fun W a b =>
    (⟨fun _ => rfl, Eq.symm, Eq.trans⟩ : Equivalence (IsEquivalentObj W)).quot_mk_eq_iff a b
  have main : ∀ (X : NUpleSimplicialSpace.{u} 1) (a b : X.Obj), IsEquivalentObj X a b ↔
      ∃ (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b)))
        (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero b) (X.objZero a))),
        IsComposite X.zeroSlice u v (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero a))) ∧
          IsComposite X.zeroSlice v u
            (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero b))) := by
    intro X a b
    constructor
    · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
      obtain ⟨f, rfl⟩ := Quot.exists_rep u
      obtain ⟨g, rfl⟩ := Quot.exists_rep v
      refine ⟨SSet.π₀.mk f, SSet.π₀.mk g, ⟨t, (hq _ _ _).1 h1, (hq _ _ _).1 h2, ?_⟩,
        ⟨t', (hq _ _ _).1 h1', (hq _ _ _).1 h2', ?_⟩⟩
      · exact ((hq _ _ _).1 h3).trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint a))
      · exact ((hq _ _ _).1 h3').trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint b))
    · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
      obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective u
      obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective v
      refine ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, (hq _ _ _).2 h1, (hq _ _ _).2 h2, ?_⟩,
        ⟨t', (hq _ _ _).2 h1', (hq _ _ _).2 h2', ?_⟩⟩
      · exact (hq _ _ _).2 (h3.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint a)).symm)
      · exact (hq _ _ _).2 (h3'.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint b)).symm)
  have key : ∀ a b : (Z _⦋0⦌) _⦋0⦌, a = x → b = y →
      ((∃ (u : SSet.π₀ (mapSpace Z a b)) (v : SSet.π₀ (mapSpace Z b a)),
        IsComposite Z u v (SSet.π₀.mk (mapSpace.idPoint Z a)) ∧
          IsComposite Z v u (SSet.π₀.mk (mapSpace.idPoint Z b))) ↔
        ∃ (u : SSet.π₀ (mapSpace Z x y)) (v : SSet.π₀ (mapSpace Z y x)),
          IsComposite Z u v (SSet.π₀.mk (mapSpace.idPoint Z x)) ∧
            IsComposite Z v u (SSet.π₀.mk (mapSpace.idPoint Z y))) := by
    rintro a b rfl rfl
    exact Iff.rfl
  exact (main (ofSimplicial.obj Z) x y).trans
    (key _ _ (ofSimplicial_objZero Z x) (ofSimplicial_objZero Z y))

/-- The bijections `e` identify the homotopy category of the (n+1)-uple simplicial space `X`,
on the objects `ob x`, with the category `C`. The morphisms of the homotopy category from `ob x`
to `ob y`, the classes of arrows up to equivalence one level down, correspond through `e x y` to
the morphisms from `x` to `y` in `C`; the class of the identity arrow corresponds to the
identity morphism; every composition witness composes the morphisms of its two sides to the
morphism of its composite; and any two composable morphisms of `C` are the two sides of a
composition witness. -/
def IsHomotopyCategory {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) {C : Type w}
    [Category.{v} C] (ob : C → X.Obj)
    (e : ∀ x y : C, Quot (IsEquivalentObj (X.homSpace (ob x) (ob y))) ≃ (x ⟶ y)) : Prop :=
  (∀ x : C, e x x (Quot.mk _ (X.idHom (ob x))) = 𝟙 x) ∧
    (∀ (x y z : C) (t : (X.compSpace (ob x) (ob y) (ob z)).Obj),
      e x y (Quot.mk _ (objMap (X.compFirst _ _ _) t)) ≫
          e y z (Quot.mk _ (objMap (X.compSecond _ _ _) t)) =
        e x z (Quot.mk _ (objMap (X.compComposite _ _ _) t))) ∧
      ∀ (x y z : C) (f : x ⟶ y) (g : y ⟶ z),
        ∃ t : (X.compSpace (ob x) (ob y) (ob z)).Obj,
          e x y (Quot.mk _ (objMap (X.compFirst _ _ _) t)) = f ∧
            e y z (Quot.mk _ (objMap (X.compSecond _ _ _) t)) = g

/-- Equivalence of objects is isomorphism in the homotopy category, whenever that category
exists: if bijections `e` identify the homotopy category of `X`, on the objects `ob x`, with a
category `C`, then `ob x` and `ob y` are equivalent exactly when `x` and `y` are isomorphic in
`C`. -/
theorem IsHomotopyCategory.isEquivalentObj_iff {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    {C : Type w} [Category.{v} C] {ob : C → X.Obj}
    {e : ∀ x y : C, Quot (IsEquivalentObj (X.homSpace (ob x) (ob y))) ≃ (x ⟶ y)}
    (h : IsHomotopyCategory X ob e) (x y : C) :
    IsEquivalentObj X (ob x) (ob y) ↔ Nonempty (x ≅ y) := by
  obtain ⟨hid, hcomp, hex⟩ := h
  constructor
  · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
    refine ⟨⟨e x y u, e y x v, ?_, ?_⟩⟩
    · rw [← h1, ← h2, hcomp, h3, hid]
    · rw [← h1', ← h2', hcomp, h3', hid]
  · rintro ⟨i⟩
    obtain ⟨t, ht1, ht2⟩ := hex x y x i.hom i.inv
    obtain ⟨t', ht1', ht2'⟩ := hex y x y i.inv i.hom
    refine ⟨(e x y).symm i.hom, (e y x).symm i.inv,
      ⟨t, (e x y).injective ?_, (e y x).injective ?_, (e x x).injective ?_⟩,
      ⟨t', (e y x).injective ?_, (e x y).injective ?_, (e y y).injective ?_⟩⟩
    · rw [ht1, Equiv.apply_symm_apply]
    · rw [ht2, Equiv.apply_symm_apply]
    · rw [← hcomp, ht1, ht2, i.hom_inv_id, hid]
    · rw [ht1', Equiv.apply_symm_apply]
    · rw [ht2', Equiv.apply_symm_apply]
    · rw [← hcomp, ht1', ht2', i.inv_hom_id, hid]

/-- Two objects of an n-uple simplicial space that are joined by an edge of the space of
objects, the level `(0, …, 0)`, are equivalent: the degenerate arrow on the first object,
moved along the edge at one of its two ends, is an arrow in either direction, and the two
composites are joined to the identity arrows by edges of the spaces of arrows, one level
down. -/
theorem isEquivalentObj_of_edge : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) {x y : X.Obj},
    SSet.Edge x y → IsEquivalentObj X x y
  | 0, _, _, _, e => SSet.π₀.sound e
  | n + 1, X, x, y, e => by
    obtain ⟨f, g, t, t', h1, h2, h3, h4, h5, ⟨e'⟩⟩ := exists_inverse_arrows_of_edge X.zeroSlice
      (e.map (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))
    refine ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, ?_, ?_, ?_⟩, ⟨t', ?_, ?_, ?_⟩⟩
    · exact congrArg (Quot.mk _) h1
    · exact congrArg (Quot.mk _) h2
    · exact congrArg (Quot.mk _) (h3.trans (X.idHom_eq_idPoint x).symm)
    · exact congrArg (Quot.mk _) h4
    · exact congrArg (Quot.mk _) h5
    · exact Quot.sound (isEquivalentObj_of_edge (X.homSpace y y) ((X.idHom_eq_idPoint y) ▸ e'))

/-- In the constant n-uple simplicial space on a simplicial set `K`, equivalent objects lie in
the same path component of `K`: an arrow between them is a vertex joined to both by edges. -/
theorem IsEquivalentObj.π₀_mk_eq_of_const : ∀ (n : ℕ) (K : SSet.{u}) {x y : K _⦋0⦌},
    IsEquivalentObj (const n K) x y → SSet.π₀.mk x = SSet.π₀.mk y
  | 0, _, _, _, h => h
  | n + 1, K, x, y, ⟨u, _⟩ => by
    obtain ⟨f, -⟩ := Quot.exists_rep u
    obtain ⟨a, ⟨e₁⟩, ⟨e₂⟩⟩ := mapSpace.exists_edges (const (n + 1) K).zeroSlice f
    exact (SSet.π₀.sound e₁).symm.trans (SSet.π₀.sound e₂)

/-- In the constant n-uple simplicial space on a Kan complex `K`, two vertices are equivalent
objects exactly when they lie in the same path component of `K`. -/
theorem isEquivalentObj_const_iff (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] (x y : K _⦋0⦌) :
    IsEquivalentObj (const n K) x y ↔ SSet.π₀.mk x = SSet.π₀.mk y :=
  ⟨IsEquivalentObj.π₀_mk_eq_of_const n K, fun h => by
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq K h
    exact isEquivalentObj_of_edge _ e⟩

/-- In the constant simplicial space on a Kan complex `K`, in any positive number of
directions, two objects with an arrow from one to the other are equivalent: the arrows are the
paths of `K`, and all of them are invertible. -/
theorem isEquivalentObj_const_of_homSpace (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K]
    {x y : K _⦋0⦌} (f : ((const (n + 1) K).homSpace x y).Obj) :
    IsEquivalentObj (const (n + 1) K) x y := by
  obtain ⟨a, ⟨e₁⟩, ⟨e₂⟩⟩ := mapSpace.exists_edges (const (n + 1) K).zeroSlice f
  exact (isEquivalentObj_const_iff (n + 1) K x y).2
    ((SSet.π₀.sound e₁).symm.trans (SSet.π₀.sound e₂))

/-- In the constant n-uple simplicial space on a discrete space, two points are equivalent
objects only when they are equal. -/
theorem isEquivalentObj_const_discrete_iff (n : ℕ) (S : Type u) (s t : S) :
    IsEquivalentObj (const n (discrete.obj S)) s t ↔ s = t :=
  ⟨fun h => congrArg (π₀DiscreteEquiv S) (IsEquivalentObj.π₀_mk_eq_of_const n _ h),
    fun h => h ▸ IsEquivalentObj.refl _ _⟩

/-- In the 1-uple simplicial space with discrete levels of a simplicial set `N`, two vertices
`x` and `y` are equivalent objects exactly when there are edges `f` from `x` to `y` and `g`
from `y` to `x` and two triangles of `N`, one with edges `f`, `g` and the degenerate edge on
`x`, the other with edges `g`, `f` and the degenerate edge on `y`. -/
theorem isEquivalentObj_discreteSpace_iff (N : SSet.{u}) (x y : N _⦋0⦌) :
    IsEquivalentObj (discreteSpace.obj N) x y ↔
      ∃ (f : N.Edge x y) (g : N.Edge y x),
        Nonempty (SSet.Edge.CompStruct f g (SSet.Edge.id x)) ∧
          Nonempty (SSet.Edge.CompStruct g f (SSet.Edge.id y)) := by
  have hq : ∀ (W : NUpleSimplicialSpace.{u} 0) (a b : W.Obj),
      Quot.mk (IsEquivalentObj W) a = Quot.mk _ b ↔ SSet.π₀.mk a = SSet.π₀.mk b := fun W a b =>
    (⟨fun _ => rfl, Eq.symm, Eq.trans⟩ : Equivalence (IsEquivalentObj W)).quot_mk_eq_iff a b
  have key : ∀ (x y z : N _⦋0⦌) (f : ((discreteSpace.obj N).homSpace x y).Obj)
      (g : ((discreteSpace.obj N).homSpace y z).Obj)
      (h : ((discreteSpace.obj N).homSpace x z).Obj),
      (∃ t : ((discreteSpace.obj N).compSpace x y z).Obj,
        Quot.mk (IsEquivalentObj _) (objMap ((discreteSpace.obj N).compFirst x y z) t) =
            Quot.mk _ f ∧
          Quot.mk (IsEquivalentObj _) (objMap ((discreteSpace.obj N).compSecond x y z) t) =
            Quot.mk _ g ∧
          Quot.mk (IsEquivalentObj _) (objMap ((discreteSpace.obj N).compComposite x y z) t) =
            Quot.mk _ h) ↔
        Nonempty (SSet.Edge.CompStruct (discreteSpace.homObjEquiv N x y f)
          (discreteSpace.homObjEquiv N y z g) (discreteSpace.homObjEquiv N x z h)) :=
    fun x y z f g h => (exists_congr fun t =>
      and_congr (hq _ _ _) (and_congr (hq _ _ _) (hq _ _ _))).trans
        (discreteSpace.exists_comp_iff N x y z f g h)
  constructor
  · rintro ⟨u, v, h₁, h₂⟩
    obtain ⟨f, rfl⟩ := Quot.exists_rep u
    obtain ⟨g, rfl⟩ := Quot.exists_rep v
    refine ⟨discreteSpace.homObjEquiv N x y f, discreteSpace.homObjEquiv N y x g, ?_, ?_⟩
    · rw [← discreteSpace.homObjEquiv_idHom]
      exact (key x y x f g _).1 h₁
    · rw [← discreteSpace.homObjEquiv_idHom]
      exact (key y x y g f _).1 h₂
  · rintro ⟨f, g, h₁, h₂⟩
    refine ⟨Quot.mk _ ((discreteSpace.homObjEquiv N x y).symm f),
      Quot.mk _ ((discreteSpace.homObjEquiv N y x).symm g), ?_, ?_⟩
    · refine (key x y x _ _ _).2 ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, discreteSpace.homObjEquiv_idHom]
      exact h₁
    · refine (key y x y _ _ _).2 ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, discreteSpace.homObjEquiv_idHom]
      exact h₂

/-- The homotopy category of the nerve of a category `C`, viewed as a 1-uple simplicial space
with discrete levels, is `C`: the classes of arrows between two objects correspond bijectively
to the morphisms of `C` between them, compatibly with identities and composition. -/
theorem exists_isHomotopyCategory_nerve (C : Type u) [Category.{v} C] :
    ∃ e, IsHomotopyCategory (discreteSpace.obj (nerve C)) (nerveEquiv.symm : C → _) e := by
  let e : ∀ x y : C, Quot (IsEquivalentObj ((discreteSpace.obj (nerve C)).homSpace
      (nerveEquiv.symm x) (nerveEquiv.symm y))) ≃ (x ⟶ y) := fun x y =>
    { toFun := Quot.lift (discreteSpace.nerveHomEquiv x y)
        (fun a b h => (discreteSpace.nerve_π₀_mk_eq_iff a b).1 h)
      invFun := fun f => Quot.mk _ ((discreteSpace.nerveHomEquiv x y).symm f)
      left_inv := fun q => Quot.inductionOn q fun a =>
        congrArg (Quot.mk _) ((discreteSpace.nerveHomEquiv x y).symm_apply_apply a)
      right_inv := fun f => (discreteSpace.nerveHomEquiv x y).apply_symm_apply f }
  refine ⟨e, fun x => discreteSpace.nerveHomEquiv_idHom x, fun x y z t => ?_, fun x y z f g => ?_⟩
  · exact (discreteSpace.nerve_exists_comp_iff _ _ _).1 ⟨t, rfl, rfl, rfl⟩
  · obtain ⟨t, h₁, h₂, -⟩ := (discreteSpace.nerve_exists_comp_iff
      ((discreteSpace.nerveHomEquiv x y).symm f) ((discreteSpace.nerveHomEquiv y z).symm g)
      ((discreteSpace.nerveHomEquiv x z).symm (f ≫ g))).2 (by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    exact ⟨t, ((discreteSpace.nerve_π₀_mk_eq_iff _ _).1 h₁).trans (Equiv.apply_symm_apply _ f),
      ((discreteSpace.nerve_π₀_mk_eq_iff _ _).1 h₂).trans (Equiv.apply_symm_apply _ g)⟩

/-- In the nerve of a category, viewed as a 1-uple simplicial space with discrete levels, two
objects are equivalent exactly when they are isomorphic in the category. -/
theorem isEquivalentObj_nerve_iff {C : Type u} [Category.{v} C] (x y : C) :
    IsEquivalentObj (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔
      Nonempty (x ≅ y) := by
  refine (isEquivalentObj_discreteSpace_iff (nerve C) _ _).trans ?_
  constructor
  · rintro ⟨f, g, h₁, h₂⟩
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    rw [← nerve.edgeMk_id, nerve.nonempty_compStruct_iff] at h₁ h₂
    exact ⟨⟨f, g, h₁, h₂⟩⟩
  · rintro ⟨e⟩
    refine ⟨nerve.edgeMk e.hom, nerve.edgeMk e.inv, ?_, ?_⟩
    · rw [← nerve.edgeMk_id, nerve.nonempty_compStruct_iff]
      exact e.hom_inv_id
    · rw [← nerve.edgeMk_id, nerve.nonempty_compStruct_iff]
      exact e.inv_hom_id

/-- In the nerve of a partially ordered set, viewed as a 1-uple simplicial space with discrete
levels, distinct elements are never equivalent objects. -/
theorem isEquivalentObj_nerve_partialOrder_iff {P : Type u} [PartialOrder P] (x y : P) :
    IsEquivalentObj (discreteSpace.obj (nerve P)) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔
      x = y := by
  refine (isEquivalentObj_nerve_iff x y).trans ⟨?_, ?_⟩
  · rintro ⟨e⟩
    exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- The two elements of the ordered set `Fin 2` are joined by an edge of its nerve, so they are
equivalent objects of the constant n-uple simplicial space on the nerve, for every `n`, but
they are not equivalent objects of the nerve regarded as a simplicial space with discrete
levels: the arrow `0 ⟶ 1` has no inverse. -/
theorem isEquivalentObj_nerve_fin_two (n : ℕ) :
    IsEquivalentObj (const n (nerve (Fin 2))) (nerveEquiv.symm 0) (nerveEquiv.symm 1) ∧
      ¬ IsEquivalentObj (discreteSpace.obj (nerve (Fin 2))) (nerveEquiv.symm 0)
        (nerveEquiv.symm 1) :=
  ⟨isEquivalentObj_of_edge _ (nerve.edgeMk (homOfLE (Fin.zero_le 1))),
    fun h => absurd ((isEquivalentObj_nerve_partialOrder_iff (0 : Fin 2) 1).1 h) (by decide)⟩

/-- In a Segal space, viewed as a 1-uple simplicial space, equivalence of objects is
transitive: the classes of arrows compose, the composites of the two pairs of mutually inverse
classes are again mutually inverse, by associativity and the unit law. -/
theorem IsEquivalentObj.trans_of_isSegalSpace (Z : SimplicialObject SSet.{u})
    (h : IsSegalSpace Z) {x y z : (Z _⦋0⦌) _⦋0⦌}
    (hxy : IsEquivalentObj (ofSimplicial.obj Z) x y)
    (hyz : IsEquivalentObj (ofSimplicial.obj Z) y z) :
    IsEquivalentObj (ofSimplicial.obj Z) x z := by
  obtain ⟨f, g, hfg, hgf⟩ := (isEquivalentObj_ofSimplicial_iff Z x y).1 hxy
  obtain ⟨f', g', hfg', hgf'⟩ := (isEquivalentObj_ofSimplicial_iff Z y z).1 hyz
  have ex := fun {a b c : (Z _⦋0⦌) _⦋0⦌} (p : SSet.π₀ (mapSpace Z a b))
    (q : SSet.π₀ (mapSpace Z b c)) => existsUnique_isComposite_of_isSegalSpace Z h p q
  have assoc := fun {a b c d : (Z _⦋0⦌) _⦋0⦌} {p : SSet.π₀ (mapSpace Z a b)}
    {q : SSet.π₀ (mapSpace Z b c)} {r : SSet.π₀ (mapSpace Z c d)}
    {pq : SSet.π₀ (mapSpace Z a c)} {pqr : SSet.π₀ (mapSpace Z a d)}
    {qr : SSet.π₀ (mapSpace Z b d)} (h₁ : IsComposite Z p q pq) (h₂ : IsComposite Z pq r pqr)
    (h₃ : IsComposite Z q r qr) => isComposite_assoc_of_isSegalSpace Z h h₁ h₂ h₃
  obtain ⟨F, hF, -⟩ := ex f f'
  obtain ⟨G, hG, -⟩ := ex g' g
  obtain ⟨FG, hFG, -⟩ := ex F G
  obtain ⟨GF, hGF, -⟩ := ex G F
  refine (isEquivalentObj_ofSimplicial_iff Z x z).2 ⟨F, G, ?_, ?_⟩
  · -- `f' (g' g) = (f' g') g = g`, hence `(f f') (g' g) = f (f' (g' g)) = f g = 1`
    have h₁ : IsComposite Z f' G g :=
      assoc hfg' (isComposite_idPoint_left Z (h.1 0) g) hG
    have h₂ : IsComposite Z f g FG := assoc hF hFG h₁
    rwa [(ex f g).unique hfg h₂]
  · have h₁ : IsComposite Z g F f' :=
      assoc hgf (isComposite_idPoint_left Z (h.1 0) f') hF
    have h₂ : IsComposite Z g' f' GF := assoc hG hGF h₁
    rwa [(ex g' f').unique hgf' h₂]

/-- The homotopy category of a Segal space exists. Let `Z` be a Segal space, viewed as a 1-uple
simplicial space. Then its objects carry a category structure whose morphisms are the classes
of arrows, in which the identity of an object is the class of its identity arrow and every
composition witness composes the classes of its two sides to the class of its composite:
composition of classes is an operation, unital and associative. -/
theorem exists_isHomotopyCategory_of_isSegalSpace (Z : SimplicialObject SSet.{u})
    (h : IsSegalSpace Z) :
    ∃ (_ : Category.{u} (ofSimplicial.obj Z).Obj)
      (e : ∀ x y : (ofSimplicial.obj Z).Obj,
        Quot (IsEquivalentObj ((ofSimplicial.obj Z).homSpace x y)) ≃ (x ⟶ y)),
      IsHomotopyCategory (ofSimplicial.obj Z) (fun x => x) e := by
  have main : ∀ (X : NUpleSimplicialSpace.{u} 1) (_ : IsSegalSpace X.zeroSlice),
      ∃ (_ : Category.{u} X.Obj)
        (e : ∀ x y : X.Obj, Quot (IsEquivalentObj (X.homSpace x y)) ≃ (x ⟶ y)),
        IsHomotopyCategory X (fun x => x) e := by
    intro X hS
    have hK := hS.1
    have hq : ∀ (W : NUpleSimplicialSpace.{u} 0) (a b : W.Obj),
        Quot.mk (IsEquivalentObj W) a = Quot.mk _ b ↔ SSet.π₀.mk a = SSet.π₀.mk b := fun W a b =>
      (⟨fun _ => rfl, Eq.symm, Eq.trans⟩ : Equivalence (IsEquivalentObj W)).quot_mk_eq_iff a b
    -- composition of classes, as a relation
    let R : ∀ {x y z : X.Obj}, Quot (IsEquivalentObj (X.homSpace x y)) →
        Quot (IsEquivalentObj (X.homSpace y z)) → Quot (IsEquivalentObj (X.homSpace x z)) → Prop :=
      fun {x y z} u v w => ∃ t : (X.compSpace x y z).Obj,
        Quot.mk _ (objMap (X.compFirst x y z) t) = u ∧
          Quot.mk _ (objMap (X.compSecond x y z) t) = v ∧
            Quot.mk _ (objMap (X.compComposite x y z) t) = w
    have hR : ∀ {x y z : X.Obj} (a : (X.homSpace x y).Obj) (b : (X.homSpace y z).Obj)
        (c : (X.homSpace x z).Obj), R (Quot.mk _ a) (Quot.mk _ b) (Quot.mk _ c) ↔
          IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
            (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c) := fun a b c =>
      exists_congr fun t => and_congr (hq _ _ _) (and_congr (hq _ _ _) (hq _ _ _))
    have hex : ∀ {x y z : X.Obj} (u : Quot (IsEquivalentObj (X.homSpace x y)))
        (v : Quot (IsEquivalentObj (X.homSpace y z))), ∃ w, R u v w := by
      intro x y z u v
      obtain ⟨a, rfl⟩ := Quot.exists_rep u
      obtain ⟨b, rfl⟩ := Quot.exists_rep v
      obtain ⟨w, hw, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice hS
        (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
      obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective w
      exact ⟨Quot.mk _ c, (hR a b c).2 hw⟩
    have huniq : ∀ {x y z : X.Obj} {u : Quot (IsEquivalentObj (X.homSpace x y))}
        {v : Quot (IsEquivalentObj (X.homSpace y z))} {w w' : _}, R u v w → R u v w' → w = w' := by
      intro x y z u v w w' hw hw'
      obtain ⟨a, rfl⟩ := Quot.exists_rep u
      obtain ⟨b, rfl⟩ := Quot.exists_rep v
      obtain ⟨c, rfl⟩ := Quot.exists_rep w
      obtain ⟨c', rfl⟩ := Quot.exists_rep w'
      exact (hq _ _ _).2 ((existsUnique_isComposite_of_isSegalSpace X.zeroSlice hS _ _).unique
        ((hR a b c).1 hw) ((hR a b c').1 hw'))
    have hleft : ∀ {x y : X.Obj} (u : Quot (IsEquivalentObj (X.homSpace x y))),
        R (Quot.mk _ (X.idHom x)) u u := by
      intro x y u
      obtain ⟨a, rfl⟩ := Quot.exists_rep u
      refine (hR _ a a).2 ?_
      rw [X.idHom_eq_idPoint x]
      exact isComposite_idPoint_left X.zeroSlice (hK 0) _
    have hright : ∀ {x y : X.Obj} (u : Quot (IsEquivalentObj (X.homSpace x y))),
        R u (Quot.mk _ (X.idHom y)) u := by
      intro x y u
      obtain ⟨a, rfl⟩ := Quot.exists_rep u
      refine (hR a _ a).2 ?_
      rw [X.idHom_eq_idPoint y]
      exact isComposite_idPoint_right X.zeroSlice (hK 0) _
    have hassoc : ∀ {x y z t : X.Obj} {u : Quot (IsEquivalentObj (X.homSpace x y))}
        {v : Quot (IsEquivalentObj (X.homSpace y z))} {w : Quot (IsEquivalentObj (X.homSpace z t))}
        {p : _} {q : _} {r : _}, R u v p → R p w q → R v w r → R u r q := by
      intro x y z t u v w p q r hp hq' hr
      obtain ⟨a, rfl⟩ := Quot.exists_rep u
      obtain ⟨b, rfl⟩ := Quot.exists_rep v
      obtain ⟨c, rfl⟩ := Quot.exists_rep w
      obtain ⟨d, rfl⟩ := Quot.exists_rep p
      obtain ⟨e, rfl⟩ := Quot.exists_rep q
      obtain ⟨f, rfl⟩ := Quot.exists_rep r
      exact (hR a f e).2 (isComposite_assoc_of_isSegalSpace X.zeroSlice hS
        ((hR a b d).1 hp) ((hR d c e).1 hq') ((hR b c f).1 hr))
    let cat : Category.{u} X.Obj :=
      { Hom := fun x y => Quot (IsEquivalentObj (X.homSpace x y))
        id := fun x => Quot.mk _ (X.idHom x)
        comp := fun u v => (hex u v).choose
        id_comp := fun u => huniq (hex _ u).choose_spec (hleft u)
        comp_id := fun u => huniq (hex u _).choose_spec (hright u)
        assoc := fun u v w => huniq
          (hassoc (hex u v).choose_spec (hex _ w).choose_spec (hex v w).choose_spec)
          (hex u _).choose_spec }
    refine ⟨cat, fun x y => Equiv.refl _, fun x => rfl, fun x y z t => ?_, fun x y z f g => ?_⟩
    · exact huniq (hex _ _).choose_spec ⟨t, rfl, rfl, rfl⟩
    · obtain ⟨w, t, h₁, h₂, -⟩ := hex f g
      exact ⟨t, h₁, h₂⟩
  exact main (ofSimplicial.obj Z) h

/-- Equivalence of objects is the existence of an invertible arrow. In a Segal space `Z`, two
objects `x` and `y` are equivalent exactly when there is an invertible arrow, in the sense of
`IsInvertible`, whose source lies in the path component of `x` and whose target lies in the
path component of `y`. -/
theorem isEquivalentObj_ofSimplicial_iff_exists_isInvertible (Z : SimplicialObject SSet.{u})
    (h : IsSegalSpace Z) (x y : (Z _⦋0⦌) _⦋0⦌) :
    IsEquivalentObj (ofSimplicial.obj Z) x y ↔
      ∃ a : (Z _⦋1⦌) _⦋0⦌, IsInvertible Z a ∧ SSet.π₀.mk (edgeSource Z a) = SSet.π₀.mk x ∧
        SSet.π₀.mk (edgeTarget Z a) = SSet.π₀.mk y := by
  have hZ := h.1
  have := hZ 0
  rw [isEquivalentObj_ofSimplicial_iff]
  constructor
  · rintro ⟨u, v, huv, hvu⟩
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, hf⟩ :=
      mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm f)
    obtain rfl : f = SSet.yonedaEquiv (mapSpace.pathPoint Z a p q hp₀ hp₁ hq₀ hq₁) := by
      rw [← hf, Equiv.apply_symm_apply]
    refine ⟨a, (isInvertible_iff_pathPoint Z hZ a p q hp₀ hp₁ hq₀ hq₁).2 ⟨⟨v, huv⟩, ⟨v, hvu⟩⟩,
      ?_, ?_⟩
    · have e := edgeOfEndpoints p hp₀ hp₁
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
      exact SSet.π₀.sound e
    · have e := edgeOfEndpoints q hq₀ hq₁
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
      exact SSet.π₀.sound e
  · rintro ⟨a, ha, hx, hy⟩
    obtain ⟨ex⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) hx
    obtain ⟨ey⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) hy
    obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := (isInvertible_iff_pathPoint Z hZ a _ _
      (intervalVertex_zero_comp_edge ex) (intervalVertex_one_comp_edge ex)
      (intervalVertex_zero_comp_edge ey) (intervalVertex_one_comp_edge ey)).1 ha
    -- the left inverse `k` and the right inverse `g` agree: `k = k (u g) = (k u) g = g`
    have h₁ := isComposite_assoc_of_isSegalSpace Z h hk (isComposite_idPoint_left Z (hZ 0) g) hg
    obtain rfl := (existsUnique_isComposite_of_isSegalSpace Z h _ _).unique h₁
      (isComposite_idPoint_right Z (hZ 0) k)
    exact ⟨_, g, hg, hk⟩

/-- In a complete Segal space, two objects are equivalent exactly when they lie in the same path
component of the space of objects: an invertible arrow between them lies in the path component
of a degenerate arrow, because the degeneracy map is a weak homotopy equivalence onto the space
of invertible arrows. -/
theorem isEquivalentObj_ofSimplicial_iff_of_isCompleteSegalSpace (Z : SimplicialObject SSet.{u})
    (h : IsCompleteSegalSpace Z) (x y : (Z _⦋0⦌) _⦋0⦌) :
    IsEquivalentObj (ofSimplicial.obj Z) x y ↔ SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨hS, φ, hφ, hw⟩ := (isCompleteSegalSpace_iff_exists Z).1 h
  have hZ := hS.1
  have := hZ 0
  constructor
  · intro hxy
    obtain ⟨a, ha, hx, hy⟩ :=
      (isEquivalentObj_ofSimplicial_iff_exists_isInvertible Z hS x y).1 hxy
    obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2
      (SSet.π₀.mk (⟨a, (mem_invSpace_obj_zero_iff Z a).2 ha⟩ : (invSpace Z : SSet.{u}) _⦋0⦌))
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    have key : ∀ j : Fin 2, SSet.π₀.mk z =
        SSet.π₀.mk ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) a) := by
      intro j
      have h₁ := congrArg (SSet.mapπ₀ ((invSpace Z).ι ≫
        Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)) hc
      rw [← SSet.mapπ₀_comp_apply, ← Category.assoc, hφ, σ_comp_map_const] at h₁
      exact h₁
    exact hx.symm.trans ((key 0).symm.trans ((key 1).trans hy))
  · intro hxy
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) hxy
    exact isEquivalentObj_of_edge _ e

/-! ### Dwyer–Kan equivalences -/

/-- The identity map of an n-uple simplicial space is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_id : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n),
    IsDwyerKanEquivalence (𝟙 X)
  | 0, _ => isWeakEquivalence_id _
  | _ + 1, _ => ⟨fun y => ⟨y, IsEquivalentObj.refl _ _⟩, fun x x' => by
      rw [homSpaceMap_id]
      exact isDwyerKanEquivalence_id _⟩

/-- Every isomorphism of n-uple simplicial spaces is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_isIso : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    (f : X ⟶ Y) [IsIso f], IsDwyerKanEquivalence f
  | 0, _, _, f, _ => isWeakEquivalence_of_isIso (f.app (op (zeroIndex 0)))
  | n + 1, X, Y, f, _ => by
    refine ⟨fun y => ⟨objMap (inv f) y, ?_⟩, fun x x' => ?_⟩
    · have h : objMap f (objMap (inv f) y) = y :=
        congrArg (fun t : Y ⟶ Y => objMap t y) (IsIso.inv_hom_id f)
      exact h.symm ▸ IsEquivalentObj.refl Y y
    · have := isIso_homSpaceMap f x x'
      exact isDwyerKanEquivalence_of_isIso (homSpaceMap f x x')

/-- A levelwise weak homotopy equivalence between n-uple simplicial spaces whose levels are Kan
complexes is a Dwyer–Kan equivalence: it is surjective on path components of the spaces of
objects, and on the spaces of arrows it induces levelwise weak homotopy equivalences between
n-uple simplicial spaces whose levels are Kan complexes. -/
theorem isDwyerKanEquivalence_of_forall_isWeakEquivalence :
    ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y),
      (∀ K, SSet.KanComplex (X.obj K)) → (∀ K, SSet.KanComplex (Y.obj K)) →
      (∀ K, IsWeakEquivalence (f.app K)) → IsDwyerKanEquivalence f
  | 0, _, _, _, _, _, h => h _
  | n + 1, X, Y, f, kX, kY, h => by
    refine ⟨fun y => ?_, fun x x' =>
      isDwyerKanEquivalence_of_forall_isWeakEquivalence (homSpaceMap f x x')
        (kanComplex_homSpace_obj kX x x') (kanComplex_homSpace_obj kY _ _)
        (fun K => isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl kX kY h K)⟩
    obtain ⟨c, hc⟩ := (h (op (zeroIndex (n + 1)))).bijective_mapπ₀.surjective (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    have := kY (op (zeroIndex (n + 1)))
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hc
    exact ⟨x, isEquivalentObj_of_edge Y e⟩

/-- A Dwyer–Kan equivalence is essentially surjective: the map that it induces on the classes
of objects up to equivalence, the isomorphism classes of the homotopy categories, is
surjective. -/
theorem IsDwyerKanEquivalence.surjective_quot_map : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    {f : X ⟶ Y}, IsDwyerKanEquivalence f →
      Function.Surjective (Quot.map (objMap f) fun _ _ h => IsEquivalentObj.map f h)
  | 0, _, _, f, h, q => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ h).2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨Quot.mk _ x, Quot.sound hc⟩
  | _ + 1, _, _, _, h, q => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    obtain ⟨x, hx⟩ := h.1 y
    exact ⟨Quot.mk _ x, Quot.sound hx⟩

/-- A Dwyer–Kan equivalence followed by an isomorphism is a Dwyer–Kan equivalence. -/
theorem IsDwyerKanEquivalence.comp_isIso : ∀ {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n}
    {f : X ⟶ Y} (g : Y ⟶ Z) [IsIso g], IsDwyerKanEquivalence f → IsDwyerKanEquivalence (f ≫ g)
  | 0, _, _, _, _, g, _, h =>
    IsWeakEquivalence.comp h (isWeakEquivalence_of_isIso (g.app (op (zeroIndex 0))))
  | n + 1, X, Y, Z, f, g, _, h => by
    refine ⟨fun z => ?_, fun x x' => ?_⟩
    · obtain ⟨x, hx⟩ := h.1 (objMap (inv g) z)
      have hz : objMap g (objMap (inv g) z) = z :=
        congrArg (fun t : Z ⟶ Z => objMap t z) (IsIso.inv_hom_id g)
      exact ⟨x, hz ▸ IsEquivalentObj.map g hx⟩
    · have := isIso_homSpaceMap g (objMap f x) (objMap f x')
      rw [homSpaceMap_comp]
      exact IsDwyerKanEquivalence.comp_isIso (homSpaceMap g (objMap f x) (objMap f x')) (h.2 x x')

/-- An isomorphism followed by a Dwyer–Kan equivalence is a Dwyer–Kan equivalence. -/
theorem IsDwyerKanEquivalence.isIso_comp : ∀ {n : ℕ} {W X Y : NUpleSimplicialSpace.{u} n}
    (g : W ⟶ X) [IsIso g] {f : X ⟶ Y}, IsDwyerKanEquivalence f → IsDwyerKanEquivalence (g ≫ f)
  | 0, _, _, _, g, _, _, h =>
    IsWeakEquivalence.comp (isWeakEquivalence_of_isIso (g.app (op (zeroIndex 0)))) h
  | n + 1, W, X, Y, g, _, f, h => by
    refine ⟨fun y => ?_, fun w w' => ?_⟩
    · obtain ⟨x, hx⟩ := h.1 y
      have hx' : objMap g (objMap (inv g) x) = x :=
        congrArg (fun t : X ⟶ X => objMap t x) (IsIso.inv_hom_id g)
      exact ⟨objMap (inv g) x, (congrArg (objMap f) hx') ▸ hx⟩
    · have := isIso_homSpaceMap g w w'
      rw [homSpaceMap_comp]
      exact IsDwyerKanEquivalence.isIso_comp (homSpaceMap g w w') (h.2 _ _)

/-- A map whose composite with an isomorphism after it is a Dwyer–Kan equivalence is one. -/
theorem IsDwyerKanEquivalence.of_comp_isIso {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n}
    {f : X ⟶ Y} (g : Y ⟶ Z) [IsIso g] (h : IsDwyerKanEquivalence (f ≫ g)) :
    IsDwyerKanEquivalence f := by
  have h' := h.comp_isIso (inv g)
  rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h'

/-- A map whose composite with an isomorphism before it is a Dwyer–Kan equivalence is one. -/
theorem IsDwyerKanEquivalence.of_isIso_comp {n : ℕ} {W X Y : NUpleSimplicialSpace.{u} n}
    (g : W ⟶ X) [IsIso g] {f : X ⟶ Y} (h : IsDwyerKanEquivalence (g ≫ f)) :
    IsDwyerKanEquivalence f := by
  have h' := h.isIso_comp (inv g)
  rwa [IsIso.inv_hom_id_assoc] at h'

/-- A Dwyer–Kan equivalence into an n-uple simplicial space that has an object has a source
with an object. -/
theorem IsDwyerKanEquivalence.nonempty_obj : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    {f : X ⟶ Y}, IsDwyerKanEquivalence f → Nonempty Y.Obj → Nonempty X.Obj
  | 0, _, _, _, h, ⟨y⟩ => by
    obtain ⟨c, -⟩ := (IsWeakEquivalence.bijective_mapπ₀ h).2 (SSet.π₀.mk y)
    obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
    exact ⟨x⟩
  | _ + 1, _, _, _, h, ⟨y⟩ => by
    obtain ⟨x, -⟩ := h.1 y
    exact ⟨x⟩

/-- A map into a Kan complex that induces a Dwyer–Kan equivalence of the constant n-uple
simplicial spaces is bijective on path components. -/
theorem IsDwyerKanEquivalence.bijective_mapπ₀_of_const : ∀ (n : ℕ) {K L : SSet.{u}}
    [SSet.KanComplex L] (φ : K ⟶ L),
    IsDwyerKanEquivalence ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map φ) →
      Function.Bijective (SSet.mapπ₀ φ)
  | 0, _, _, _, _, h => IsWeakEquivalence.bijective_mapπ₀ h
  | n + 1, K, L, _, φ, h => by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hab
      obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq L hab
      obtain ⟨u, -⟩ := isEquivalentObj_of_edge (const (n + 1) L) e
      obtain ⟨f, -⟩ := Quot.exists_rep u
      obtain ⟨f'⟩ := (h.2 x y).nonempty_obj ⟨f⟩
      obtain ⟨a, ⟨e₁⟩, ⟨e₂⟩⟩ := mapSpace.exists_edges (const (n + 1) K).zeroSlice f'
      exact (SSet.π₀.sound e₁).symm.trans (SSet.π₀.sound e₂)
    · intro b
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
      obtain ⟨x, hx⟩ := h.1 y
      exact ⟨SSet.π₀.mk x, (SSet.mapπ₀_mk φ x).trans
        (IsEquivalentObj.π₀_mk_eq_of_const (n + 1) L hx)⟩

/-- A map between the constant n-uple simplicial spaces on two discrete spaces is a Dwyer–Kan
equivalence exactly when the underlying function is bijective, for every `n`. -/
theorem isDwyerKanEquivalence_const_discrete_iff (n : ℕ) {S T : Type u} (f : S → T) :
    IsDwyerKanEquivalence ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      (discrete.map (↾f))) ↔ Function.Bijective f := by
  constructor
  · intro h
    have := discrete_kanComplex T
    have hb := h.bijective_mapπ₀_of_const n
    have hc : ∀ c, π₀DiscreteEquiv T (SSet.mapπ₀ (discrete.map (↾f)) c) =
        f (π₀DiscreteEquiv S c) := π₀DiscreteEquiv_mapπ₀ f
    have : f = π₀DiscreteEquiv T ∘ SSet.mapπ₀ (discrete.map (↾f)) ∘ (π₀DiscreteEquiv S).symm := by
      funext s
      simp [hc]
    rw [this]
    exact (π₀DiscreteEquiv T).bijective.comp (hb.comp (π₀DiscreteEquiv S).symm.bijective)
  · intro h
    have : IsIso ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map (discrete.map (↾f))) :=
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).mapIso
        (discrete.mapIso (Equiv.toIso (Equiv.ofBijective f h)))).isIso_hom
    exact isDwyerKanEquivalence_of_isIso _

/-- An equivalence of categories induces a Dwyer–Kan equivalence between their nerves regarded
as single spaces. Such a map need not be an isomorphism. -/
theorem isDwyerKanEquivalence_const_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) [F.IsEquivalence] :
    IsDwyerKanEquivalence ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map (nerveMap F)) :=
  isWeakEquivalence_nerveMap_of_isEquivalence F

/-- A functor between groupoids induces a Dwyer–Kan equivalence between their nerves regarded
as single spaces exactly when it is an equivalence of categories. -/
theorem isDwyerKanEquivalence_const_nerveMap_iff {C D : Type u} [Groupoid.{v} C]
    [Groupoid.{v} D] (F : C ⥤ D) :
    IsDwyerKanEquivalence ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map (nerveMap F)) ↔
      F.IsEquivalence :=
  isWeakEquivalence_nerveMap_iff_of_groupoid F

/-- A homomorphism of groups `f` induces a map between the nerves of the two groups, regarded
as single spaces. This map is always bijective on path components, but it is a Dwyer–Kan
equivalence only when `f` is bijective: a weak homotopy equivalence is more than a bijection on
path components. -/
theorem isDwyerKanEquivalence_const_nerveMap_mapHom_iff {G H : Type u} [Group G] [Group H]
    (f : G →* H) :
    Function.Bijective (SSet.mapπ₀ (nerveMap (SingleObj.mapHom G H f))) ∧
      (IsDwyerKanEquivalence ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map
        (nerveMap (SingleObj.mapHom G H f))) ↔ Function.Bijective f) :=
  ⟨bijective_mapπ₀_nerveMap_mapHom f, isWeakEquivalence_nerveMap_mapHom_iff f⟩

/-- A map `φ` of simplicial sets induces a Dwyer–Kan equivalence of the 1-uple simplicial
spaces with discrete levels exactly when every vertex of the target is an equivalent object to
the image of a vertex of the source and `φ` is bijective on the edges between any two vertices
of the source. -/
theorem isDwyerKanEquivalence_discreteSpace_iff {N M : SSet.{u}} (φ : N ⟶ M) :
    IsDwyerKanEquivalence (discreteSpace.map φ) ↔
      (∀ y : M _⦋0⦌, ∃ x : N _⦋0⦌,
          IsEquivalentObj (discreteSpace.obj M) (φ.app (op ⦋0⦌) x) y) ∧
        ∀ x x' : N _⦋0⦌, Function.Bijective (fun e : N.Edge x x' => e.map φ) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun x x' => (discreteSpace.isWeakEquivalence_homSpaceMap_iff x x' φ).1 (h₂ x x')⟩
  · rintro ⟨h₁, h₂⟩
    have key : ∀ x x' : N _⦋0⦌,
        IsDwyerKanEquivalence (homSpaceMap (discreteSpace.map φ) x x') :=
      fun x x' => (discreteSpace.isWeakEquivalence_homSpaceMap_iff x x' φ).2 (h₂ x x')
    exact ⟨h₁, key⟩

/-- A functor induces a Dwyer–Kan equivalence between the nerves of its source and target,
viewed as 1-uple simplicial spaces with discrete levels, exactly when it is an equivalence of
categories. -/
theorem isDwyerKanEquivalence_nerveMap_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) :
    IsDwyerKanEquivalence (discreteSpace.map (nerveMap F)) ↔ F.IsEquivalence := by
  refine (isDwyerKanEquivalence_discreteSpace_iff (nerveMap F)).trans ?_
  refine Iff.trans ?_ (isEquivalence_iff_essSurj_and_bijective F).symm
  have key : ∀ (c : C) (d : D),
      IsEquivalentObj (discreteSpace.obj (nerve D))
        ((nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm c)) (nerveEquiv.symm d) ↔
      Nonempty (F.obj c ≅ d) := fun c d =>
    (iff_of_eq (congrArg (fun v => IsEquivalentObj (discreteSpace.obj (nerve D)) v
      (nerveEquiv.symm d)) (nerveMap_app_nerveEquiv_symm F c))).trans
      (isEquivalentObj_nerve_iff (F.obj c) d)
  refine Iff.and ?_ ?_
  · constructor
    · intro h d
      obtain ⟨x, hx⟩ := h (nerveEquiv.symm d)
      obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective x
      exact ⟨c, (key c d).1 hx⟩
    · intro h y
      obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective y
      obtain ⟨c, hc⟩ := h d
      exact ⟨nerveEquiv.symm c, (key c d).2 hc⟩
  · constructor
    · intro h c c'
      exact (bijective_edge_map_nerveMap_iff F _ _).1 (h (nerveEquiv.symm c) (nerveEquiv.symm c'))
    · intro h x x'
      exact (bijective_edge_map_nerveMap_iff F x x').2 (h _ _)

/-- The functor from the ordered set `Fin 2` to the one-point category induces a Dwyer–Kan
equivalence between the nerves regarded as single spaces, the functor having a right adjoint,
but not between the nerves regarded as 1-uple simplicial spaces with discrete levels, the
functor being no equivalence of categories. -/
theorem isDwyerKanEquivalence_nerveMap_star_fin_two :
    IsDwyerKanEquivalence ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map
        (nerveMap (Functor.star (Fin 2)))) ∧
      ¬ IsDwyerKanEquivalence (discreteSpace.map (nerveMap (Functor.star (Fin 2)))) := by
  constructor
  · exact isWeakEquivalence_nerveMap_of_adjunction (G := Functor.fromPUnit (1 : Fin 2))
      (Adjunction.mkOfHomEquiv
        { homEquiv := fun c _ =>
            { toFun := fun _ => homOfLE (Fin.le_last c)
              invFun := fun _ => 𝟙 _
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => Subsingleton.elim _ _ } })
  · intro h
    have hF := (isDwyerKanEquivalence_nerveMap_iff _).1 h
    have : (1 : Fin 2) ≤ 0 := leOfHom ((Functor.star (Fin 2)).preimage (X := 1) (Y := 0) (𝟙 _))
    exact absurd this (by decide)

/-- A map of simplicial spaces whose spaces of objects have one simplex in each dimension, the
source having an object, induces a Dwyer–Kan equivalence of 1-uple simplicial spaces exactly
when it is a weak homotopy equivalence on the spaces of arrows, the levels `1`. -/
theorem isDwyerKanEquivalence_ofSimplicial_map_iff_of_subsingleton
    {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z')
    (hZ : ∀ n, Subsingleton ((Z _⦋0⦌).obj n)) (hZ' : ∀ n, Subsingleton ((Z' _⦋0⦌).obj n))
    (z : (Z _⦋0⦌) _⦋0⦌) :
    IsDwyerKanEquivalence (ofSimplicial.map φ) ↔ IsWeakEquivalence (φ.app (op ⦋1⦌)) := by
  have key : ∀ x x' : (ofSimplicial.obj Z).Obj,
      IsDwyerKanEquivalence (homSpaceMap (ofSimplicial.map φ) x x') ↔
        IsWeakEquivalence (φ.app (op ⦋1⦌)) := by
    intro x x'
    obtain ⟨e, e', sq⟩ := ofSimplicial_exists_homSpace_iso φ hZ hZ' x x'
    have w := isWeakEquivalence_of_isIso e.hom
    have w' := isWeakEquivalence_of_isIso e'.hom
    exact ⟨fun h => IsWeakEquivalence.of_comp_left w
        ((congrArg (fun t => IsWeakEquivalence t) sq).mp (IsWeakEquivalence.comp h w')),
      fun h => IsWeakEquivalence.of_comp_right w'
        ((congrArg (fun t => IsWeakEquivalence t) sq).mpr (w.comp h))⟩
  constructor
  · intro h
    exact (key z z).1 (h.2 z z)
  · intro h
    refine ⟨fun y => ⟨z, ?_⟩, fun x x' => (key x x').2 h⟩
    have : objMap (ofSimplicial.map φ) z = y := (hZ' (op ⦋0⦌)).elim _ _
    exact this ▸ IsEquivalentObj.refl _ _

/-- For a group `G`, level `0` of the simplicial space `edgeCochainNerve G` has one simplex in
each dimension and level `1` is the nerve of the group of `G`-valued functions on one edge. A
homomorphism of groups `f` induces a map between these simplicial spaces, regarded as 1-uple
simplicial spaces, that is bijective on the path components of all spaces of arrows, but it is a
Dwyer–Kan equivalence only when `f` is bijective. -/
theorem isDwyerKanEquivalence_edgeCochainNerveMap_iff {G H : Type u} [Group G] [Group H]
    (f : G →* H) :
    (∀ x x' : (ofSimplicial.obj (edgeCochainNerve G)).Obj, Function.Bijective (SSet.mapπ₀
        ((homSpaceMap (ofSimplicial.map (edgeCochainNerveMap f)) x x').app (op (zeroIndex 0))))) ∧
      (IsDwyerKanEquivalence (ofSimplicial.map (edgeCochainNerveMap f)) ↔
        Function.Bijective f) := by
  constructor
  · intro x x'
    obtain ⟨e, e', sq⟩ := ofSimplicial_exists_homSpace_iso (edgeCochainNerveMap f)
      (edgeCochainNerve_zero_subsingleton G) (edgeCochainNerve_zero_subsingleton H) x x'
    have b := (isWeakEquivalence_of_isIso e.hom).bijective_mapπ₀
    have b' := (isWeakEquivalence_of_isIso e'.hom).bijective_mapπ₀
    have b₁ : Function.Bijective (SSet.mapπ₀ ((edgeCochainNerveMap f).app (op ⦋1⦌))) :=
      bijective_mapπ₀_nerveMap_mapHom (f.compLeft (EdgePair 1))
    have hc : SSet.mapπ₀ e'.hom ∘ SSet.mapπ₀ ((homSpaceMap (ofSimplicial.map
        (edgeCochainNerveMap f)) x x').app (op (zeroIndex 0))) =
        SSet.mapπ₀ ((edgeCochainNerveMap f).app (op ⦋1⦌)) ∘ SSet.mapπ₀ e.hom := by
      funext c
      exact (SSet.mapπ₀_comp_apply _ _ c).symm.trans
        ((congrArg (fun t => SSet.mapπ₀ t c) sq).trans (SSet.mapπ₀_comp_apply _ _ c))
    exact (Function.Bijective.of_comp_iff' b' _).1 (hc ▸ b₁.comp b)
  · refine (isDwyerKanEquivalence_ofSimplicial_map_iff_of_subsingleton (edgeCochainNerveMap f)
      (edgeCochainNerve_zero_subsingleton G) (edgeCochainNerve_zero_subsingleton H)
      (nerveEquiv.symm (SingleObj.star (EdgePair 0 → G)))).trans ?_
    rw [edgeCochainNerveMap_app_one]
    exact (isWeakEquivalence_nerveMap_mapHom_iff _).trans (bijective_compLeft_edgePair_one_iff f)

/-- Dwyer–Kan equivalences compose: if `φ : Z₁ ⟶ Z₂` and `ψ : Z₂ ⟶ Z₃` are maps of simplicial
spaces that are Dwyer–Kan equivalences, and `Z₃` is a Segal space, then the composite of `φ`
and `ψ` is a Dwyer–Kan equivalence. -/
theorem IsDwyerKanEquivalence.comp_of_isSegalSpace {Z₁ Z₂ Z₃ : SimplicialObject SSet.{u}}
    (h : IsSegalSpace Z₃) {φ : Z₁ ⟶ Z₂} {ψ : Z₂ ⟶ Z₃}
    (hφ : IsDwyerKanEquivalence (ofSimplicial.map φ))
    (hψ : IsDwyerKanEquivalence (ofSimplicial.map ψ)) :
    IsDwyerKanEquivalence (ofSimplicial.map (φ ≫ ψ)) := by
  rw [Functor.map_comp]
  refine ⟨fun z => ?_, fun x x' => ?_⟩
  · obtain ⟨y, hy⟩ := hψ.1 z
    obtain ⟨x, hx⟩ := hφ.1 y
    exact ⟨x, IsEquivalentObj.trans_of_isSegalSpace Z₃ h
      (IsEquivalentObj.map (ofSimplicial.map ψ) hx) hy⟩
  · rw [homSpaceMap_comp]
    exact IsWeakEquivalence.comp (hφ.2 x x') (hψ.2 _ _)

/-- A map `φ` of simplicial spaces, viewed as a map of 1-uple simplicial spaces, is a Dwyer–Kan
equivalence exactly when every object of the target is equivalent to the image of an object
and the maps induced by `φ` on the spaces of arrows `mapSpace` are weak homotopy
equivalences. -/
theorem isDwyerKanEquivalence_ofSimplicial_map_iff {Z Z' : SimplicialObject SSet.{u}}
    (φ : Z ⟶ Z') :
    IsDwyerKanEquivalence (ofSimplicial.map φ) ↔
      (∀ z : (Z' _⦋0⦌) _⦋0⦌, ∃ x : (Z _⦋0⦌) _⦋0⦌,
        IsEquivalentObj (ofSimplicial.obj Z') ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) z) ∧
        ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y) :=
  and_congr Iff.rfl
    (forall₂_congr fun x y => isWeakEquivalence_homSpaceMap_ofSimplicial_iff φ x y)

/-- A map of Segal spaces that induces weak homotopy equivalences on all spaces of arrows
reflects equivalence of objects: two objects with equivalent images are equivalent. The two
mutually inverse classes of arrows between the images come from classes between the objects,
whose composites are the identity classes because their images are. -/
theorem IsEquivalentObj.of_map_of_isSegalSpace {Z Z' : SimplicialObject SSet.{u}}
    (h : IsSegalSpace Z) (h' : IsSegalSpace Z') (φ : Z ⟶ Z')
    (hφ : ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y)) {x y : (Z _⦋0⦌) _⦋0⦌}
    (hxy : IsEquivalentObj (ofSimplicial.obj Z') ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)) :
    IsEquivalentObj (ofSimplicial.obj Z) x y := by
  obtain ⟨u', v', huv, hvu⟩ := (isEquivalentObj_ofSimplicial_iff Z' _ _).1 hxy
  obtain ⟨u, rfl⟩ := (hφ x y).bijective_mapπ₀.2 u'
  obtain ⟨v, rfl⟩ := (hφ y x).bijective_mapπ₀.2 v'
  have key : ∀ {a b : (Z _⦋0⦌) _⦋0⦌} (p : SSet.π₀ (mapSpace Z a b))
      (q : SSet.π₀ (mapSpace Z b a)),
      IsComposite Z' (SSet.mapπ₀ (mapSpace.map φ a b) p) (SSet.mapπ₀ (mapSpace.map φ b a) q)
        (SSet.π₀.mk (mapSpace.idPoint Z' ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) a))) →
      IsComposite Z p q (SSet.π₀.mk (mapSpace.idPoint Z a)) := by
    intro a b p q hpq
    obtain ⟨w, hw, -⟩ := existsUnique_isComposite_of_isSegalSpace Z h p q
    have h₁ := (existsUnique_isComposite_of_isSegalSpace Z' h' _ _).unique (hw.map φ) hpq
    rwa [← (hφ a a).bijective_mapπ₀.1 (h₁.trans (mapSpace.mapπ₀_map_idPoint φ a).symm)]
  exact (isEquivalentObj_ofSimplicial_iff Z x y).2 ⟨u, v, key u v huv, key v u hvu⟩

/-- Between Segal spaces, a map `φ` is a Dwyer–Kan equivalence exactly when the map that it
induces on the classes of objects up to equivalence, the isomorphism classes of the homotopy
categories, is a bijection and it induces weak homotopy equivalences on all spaces of arrows. -/
theorem isDwyerKanEquivalence_ofSimplicial_map_iff_of_isSegalSpace
    {Z Z' : SimplicialObject SSet.{u}} (h : IsSegalSpace Z) (h' : IsSegalSpace Z') (φ : Z ⟶ Z') :
    IsDwyerKanEquivalence (ofSimplicial.map φ) ↔
      (∃ g : Quot (IsEquivalentObj (ofSimplicial.obj Z)) →
          Quot (IsEquivalentObj (ofSimplicial.obj Z')),
        (∀ x : (Z _⦋0⦌) _⦋0⦌, g (Quot.mk _ x) = Quot.mk _ ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)) ∧
          Function.Bijective g) ∧
        ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y) := by
  have hq : ∀ a b : (Z' _⦋0⦌) _⦋0⦌, Quot.mk (IsEquivalentObj (ofSimplicial.obj Z')) a =
      Quot.mk _ b ↔ IsEquivalentObj (ofSimplicial.obj Z') a b := fun a b =>
    (⟨IsEquivalentObj.refl _, IsEquivalentObj.symm,
      IsEquivalentObj.trans_of_isSegalSpace Z' h'⟩ :
        Equivalence (IsEquivalentObj (ofSimplicial.obj Z'))).quot_mk_eq_iff a b
  constructor
  · intro hDK
    have hw := ((isDwyerKanEquivalence_ofSimplicial_map_iff φ).1 hDK).2
    refine ⟨⟨Quot.map (objMap (ofSimplicial.map φ))
      fun _ _ hxy => IsEquivalentObj.map (ofSimplicial.map φ) hxy, fun x => rfl,
      fun a b hab => ?_, hDK.surjective_quot_map⟩, hw⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact Quot.sound (IsEquivalentObj.of_map_of_isSegalSpace h h' φ hw ((hq _ _).1 hab))
  · rintro ⟨⟨g, hg, hb⟩, hw⟩
    refine (isDwyerKanEquivalence_ofSimplicial_map_iff φ).2 ⟨fun z => ?_, hw⟩
    obtain ⟨a, ha⟩ := hb.2 (Quot.mk _ z)
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    exact ⟨x, (hq _ _).1 ((hg x).symm.trans ha)⟩

/-- Two out of three for Dwyer–Kan equivalences: let `φ : Z₁ ⟶ Z₂` and `ψ : Z₂ ⟶ Z₃` be maps of
simplicial spaces, where `Z₂` and `Z₃` are Segal spaces. If `ψ` and the composite of `φ` and
`ψ` are Dwyer–Kan equivalences, then so is `φ`. -/
theorem IsDwyerKanEquivalence.of_comp_of_isSegalSpace {Z₁ Z₂ Z₃ : SimplicialObject SSet.{u}}
    (h₂ : IsSegalSpace Z₂) (h₃ : IsSegalSpace Z₃) {φ : Z₁ ⟶ Z₂}
    {ψ : Z₂ ⟶ Z₃} (hψ : IsDwyerKanEquivalence (ofSimplicial.map ψ))
    (hφψ : IsDwyerKanEquivalence (ofSimplicial.map (φ ≫ ψ))) :
    IsDwyerKanEquivalence (ofSimplicial.map φ) := by
  obtain ⟨-, hw⟩ := (isDwyerKanEquivalence_ofSimplicial_map_iff ψ).1 hψ
  obtain ⟨hs, hw'⟩ := (isDwyerKanEquivalence_ofSimplicial_map_iff (φ ≫ ψ)).1 hφψ
  refine (isDwyerKanEquivalence_ofSimplicial_map_iff φ).2 ⟨fun y => ?_, fun x x' => ?_⟩
  · obtain ⟨x, hx⟩ := hs ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    exact ⟨x, IsEquivalentObj.of_map_of_isSegalSpace h₂ h₃ ψ hw hx⟩
  · exact IsWeakEquivalence.of_comp_right (hw _ _)
      ((mapSpace.map_comp φ ψ x x').symm ▸ hw' x x')

/-- The first map in two out of six for Dwyer–Kan equivalences: let `φ : Z₁ ⟶ Z₂`,
`ψ : Z₂ ⟶ Z₃` and `χ : Z₃ ⟶ Z₄` be maps of simplicial spaces, where `Z₂` and `Z₄` are Segal
spaces. If the composite of `φ` and `ψ` and the composite of `ψ` and `χ` are Dwyer–Kan
equivalences, then so is `φ`. -/
theorem IsDwyerKanEquivalence.of_comp_of_comp_of_isSegalSpace
    {Z₁ Z₂ Z₃ Z₄ : SimplicialObject SSet.{u}} (h₂ : IsSegalSpace Z₂) (h₄ : IsSegalSpace Z₄)
    {φ : Z₁ ⟶ Z₂} {ψ : Z₂ ⟶ Z₃} {χ : Z₃ ⟶ Z₄}
    (hφψ : IsDwyerKanEquivalence (ofSimplicial.map (φ ≫ ψ)))
    (hψχ : IsDwyerKanEquivalence (ofSimplicial.map (ψ ≫ χ))) :
    IsDwyerKanEquivalence (ofSimplicial.map φ) := by
  obtain ⟨hs, hw⟩ := (isDwyerKanEquivalence_ofSimplicial_map_iff (φ ≫ ψ)).1 hφψ
  obtain ⟨-, hw'⟩ := (isDwyerKanEquivalence_ofSimplicial_map_iff (ψ ≫ χ)).1 hψχ
  refine (isDwyerKanEquivalence_ofSimplicial_map_iff φ).2 ⟨fun y => ?_, fun x x' => ?_⟩
  · obtain ⟨x, hx⟩ := hs ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    exact ⟨x, IsEquivalentObj.of_map_of_isSegalSpace h₂ h₄ (ψ ≫ χ) hw'
      (IsEquivalentObj.map (ofSimplicial.map χ) hx)⟩
  · have h₁ : IsWeakEquivalence (mapSpace.map φ x x' ≫ mapSpace.map ψ _ _) :=
      (mapSpace.map_comp φ ψ x x').symm ▸ hw x x'
    have h₃ : IsWeakEquivalence (mapSpace.map ψ ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
        ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x') ≫ mapSpace.map χ _ _) :=
      (mapSpace.map_comp ψ χ _ _).symm ▸ hw' _ _
    exact IsWeakEquivalence.of_comp_right (IsWeakEquivalence.of_comp_of_comp h₁ h₃) h₁

/-! ### Products -/

section Products

open MonoidalCategory CartesianMonoidalCategory

/-- In a product cone of n-uple simplicial spaces, a cone `p : C ⟶ A`, `q : C ⟶ B` whose
pairing `C ⟶ A ⊗ B` is an isomorphism at every level, two objects are equivalent as soon as
their components in the two factors are equivalent: the spaces of arrows and of composition
witnesses of `C` are the products of those of `A` and `B`, so that inverse arrows and their
composition witnesses are found factor by factor. -/
theorem IsEquivalentObj.of_isIso_lift : ∀ {n : ℕ} {C A B : NUpleSimplicialSpace.{u} n}
    (p : C ⟶ A) (q : C ⟶ B), (∀ k, IsIso (lift (p.app k) (q.app k))) → ∀ {x y : C.Obj},
    IsEquivalentObj A (objMap p x) (objMap p y) → IsEquivalentObj B (objMap q x) (objMap q y) →
    IsEquivalentObj C x y
  | 0, C, A, B, p, q, h, x, y, hA, hB => by
    have hφ := h (op (zeroIndex 0))
    have hb := (isWeakEquivalence_of_isIso
      (lift (p.app (op (zeroIndex 0))) (q.app (op (zeroIndex 0))))).bijective_mapπ₀.1
    have key : SSet.π₀.mk ((lift (p.app (op (zeroIndex 0))) (q.app (op (zeroIndex 0)))).app
        (op ⦋0⦌) x) = SSet.π₀.mk ((lift (p.app (op (zeroIndex 0)))
          (q.app (op (zeroIndex 0)))).app (op ⦋0⦌) y) :=
      π₀_mk_prod_eq hA hB
    exact hb ((SSet.mapπ₀_mk _ _).trans (key.trans (SSet.mapπ₀_mk _ _).symm))
  | n + 1, C, A, B, p, q, h, x, y, ⟨u₁, v₁, ⟨t₁, a1, a2, a3⟩, ⟨t₁', a1', a2', a3'⟩⟩,
      ⟨u₂, v₂, ⟨t₂, b1, b2, b3⟩, ⟨t₂', b1', b2', b3'⟩⟩ => by
    have hC := isIso_lift_homSpaceMap_app p q h
    have hT := fun a b c => isIso_lift_compSpaceMap_app p q h a b c (op (zeroIndex n))
    have E' : ∀ (a b : C.Obj) {f g : (C.homSpace a b).Obj},
        Quot.mk (IsEquivalentObj (A.homSpace _ _)) (objMap (homSpaceMap p a b) f) =
          Quot.mk _ (objMap (homSpaceMap p a b) g) →
        Quot.mk (IsEquivalentObj (B.homSpace _ _)) (objMap (homSpaceMap q a b) f) =
          Quot.mk _ (objMap (homSpaceMap q a b) g) →
        Quot.mk (IsEquivalentObj (C.homSpace a b)) f = Quot.mk _ g := by
      intro a b f g hA hB
      have hk := hC a b (op (zeroIndex n))
      have E : ∀ {f g : (C.homSpace a b).Obj},
          IsEquivalentObj (A.homSpace _ _) (objMap (homSpaceMap p a b) f)
            (objMap (homSpaceMap p a b) g) →
          IsEquivalentObj (B.homSpace _ _) (objMap (homSpaceMap q a b) f)
            (objMap (homSpaceMap q a b) g) → IsEquivalentObj (C.homSpace a b) f g :=
        IsEquivalentObj.of_isIso_lift (homSpaceMap p a b) (homSpaceMap q a b) (hC a b)
      have stepA : ∀ a₁ a₂ : (A.homSpace (objMap p a) (objMap p b)).Obj,
          Relation.EqvGen (IsEquivalentObj _) a₁ a₂ → ∀ c c' : (C.homSpace a b).Obj,
          objMap (homSpaceMap p a b) c = a₁ → objMap (homSpaceMap p a b) c' = a₂ →
          objMap (homSpaceMap q a b) c = objMap (homSpaceMap q a b) c' →
          Relation.EqvGen (IsEquivalentObj (C.homSpace a b)) c c' := by
        intro a₁ a₂ hgen
        induction hgen with
        | rel a₁ a₂ r =>
          intro c c' h1 h2 h3
          subst h1 h2
          exact Relation.EqvGen.rel _ _ (E r (h3 ▸ IsEquivalentObj.refl _ _))
        | refl a₁ =>
          intro c c' h1 h2 h3
          rw [eq_of_objMap_eq_of_isIso_lift _ _ hk (h1.trans h2.symm) h3]
          exact Relation.EqvGen.refl _
        | symm a₁ a₂ _ ih =>
          intro c c' h1 h2 h3
          exact Relation.EqvGen.symm _ _ (ih c' c h2 h1 h3.symm)
        | trans a₁ a₂ a₃ _ _ ih₁ ih₂ =>
          intro c c' h1 h2 h3
          obtain ⟨m, hm1, hm2⟩ := exists_objMap_eq_of_isIso_lift _ _ hk a₂
            (objMap (homSpaceMap q a b) c)
          exact Relation.EqvGen.trans _ _ _ (ih₁ c m h1 hm1 hm2.symm)
            (ih₂ m c' hm1 h2 (hm2.trans h3))
      have stepB : ∀ b₁ b₂ : (B.homSpace (objMap q a) (objMap q b)).Obj,
          Relation.EqvGen (IsEquivalentObj _) b₁ b₂ → ∀ c c' : (C.homSpace a b).Obj,
          objMap (homSpaceMap q a b) c = b₁ → objMap (homSpaceMap q a b) c' = b₂ →
          objMap (homSpaceMap p a b) c = objMap (homSpaceMap p a b) c' →
          Relation.EqvGen (IsEquivalentObj (C.homSpace a b)) c c' := by
        intro b₁ b₂ hgen
        induction hgen with
        | rel b₁ b₂ r =>
          intro c c' h1 h2 h3
          subst h1 h2
          exact Relation.EqvGen.rel _ _ (E (h3 ▸ IsEquivalentObj.refl _ _) r)
        | refl b₁ =>
          intro c c' h1 h2 h3
          rw [eq_of_objMap_eq_of_isIso_lift _ _ hk h3 (h1.trans h2.symm)]
          exact Relation.EqvGen.refl _
        | symm b₁ b₂ _ ih =>
          intro c c' h1 h2 h3
          exact Relation.EqvGen.symm _ _ (ih c' c h2 h1 h3.symm)
        | trans b₁ b₂ b₃ _ _ ih₁ ih₂ =>
          intro c c' h1 h2 h3
          obtain ⟨m, hm1, hm2⟩ := exists_objMap_eq_of_isIso_lift _ _ hk
            (objMap (homSpaceMap p a b) c) b₂
          exact Relation.EqvGen.trans _ _ _ (ih₁ c m h1 hm2 hm1.symm)
            (ih₂ m c' hm2 h2 (hm1.trans h3))
      obtain ⟨m, hm1, hm2⟩ := exists_objMap_eq_of_isIso_lift _ _ hk
        (objMap (homSpaceMap p a b) g) (objMap (homSpaceMap q a b) f)
      exact Quot.eqvGen_sound (Relation.EqvGen.trans _ _ _
        (stepA _ _ (Quot.eqvGen_exact hA) f m rfl hm1 hm2.symm)
        (stepB _ _ (Quot.eqvGen_exact hB) m g hm2 rfl hm1))
    have cA1 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap p a b) (objMap (C.compFirst a b c) s) =
          objMap (A.compFirst _ _ _) (objMap (compSpaceMap p a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compFirst p a b c)).symm
    have cA2 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap p b c) (objMap (C.compSecond a b c) s) =
          objMap (A.compSecond _ _ _) (objMap (compSpaceMap p a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compSecond p a b c)).symm
    have cA3 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap p a c) (objMap (C.compComposite a b c) s) =
          objMap (A.compComposite _ _ _) (objMap (compSpaceMap p a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compComposite p a b c)).symm
    have cB1 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap q a b) (objMap (C.compFirst a b c) s) =
          objMap (B.compFirst _ _ _) (objMap (compSpaceMap q a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compFirst q a b c)).symm
    have cB2 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap q b c) (objMap (C.compSecond a b c) s) =
          objMap (B.compSecond _ _ _) (objMap (compSpaceMap q a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compSecond q a b c)).symm
    have cB3 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap q a c) (objMap (C.compComposite a b c) s) =
          objMap (B.compComposite _ _ _) (objMap (compSpaceMap q a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compComposite q a b c)).symm
    obtain ⟨T, hT1, hT2⟩ := exists_objMap_eq_of_isIso_lift (compSpaceMap p x y x)
      (compSpaceMap q x y x) (hT x y x) t₁ t₂
    obtain ⟨T', hT1', hT2'⟩ := exists_objMap_eq_of_isIso_lift (compSpaceMap p y x y)
      (compSpaceMap q y x y) (hT y x y) t₁' t₂'
    refine ⟨Quot.mk _ (objMap (C.compFirst x y x) T), Quot.mk _ (objMap (C.compSecond x y x) T),
      ⟨T, rfl, rfl, E' x x ?_ ?_⟩, ⟨T', E' y x ?_ ?_, E' x y ?_ ?_, E' y y ?_ ?_⟩⟩
    · rw [cA3, hT1, objMap_homSpaceMap_idHom]
      exact a3
    · rw [cB3, hT2, objMap_homSpaceMap_idHom]
      exact b3
    · rw [cA1, hT1', cA2, hT1]
      exact a1'.trans a2.symm
    · rw [cB1, hT2', cB2, hT2]
      exact b1'.trans b2.symm
    · rw [cA2, hT1', cA1, hT1]
      exact a2'.trans a1.symm
    · rw [cB2, hT2', cB1, hT2]
      exact b2'.trans b1.symm
    · rw [cA3, hT1', objMap_homSpaceMap_idHom]
      exact a3'
    · rw [cB3, hT2', objMap_homSpaceMap_idHom]
      exact b3'

/-- Two objects of a levelwise product of n-uple simplicial spaces are equivalent exactly when
their components are equivalent. -/
theorem isEquivalentObj_tensor_iff {n : ℕ} (A B : NUpleSimplicialSpace.{u} n) (a a' : A.Obj)
    (b b' : B.Obj) :
    IsEquivalentObj (A ⊗ B) ((a, b) : (A.obj (op (zeroIndex n)) ⊗ B.obj (op (zeroIndex n))) _⦋0⦌)
      ((a', b') : (A.obj (op (zeroIndex n)) ⊗ B.obj (op (zeroIndex n))) _⦋0⦌) ↔
      IsEquivalentObj A a a' ∧ IsEquivalentObj B b b' :=
  ⟨fun h => ⟨IsEquivalentObj.map (fst A B) h, IsEquivalentObj.map (snd A B) h⟩,
    fun h => IsEquivalentObj.of_isIso_lift (fst A B) (snd A B) (isIso_lift_fst_snd_app A B)
      h.1 h.2⟩

/-- A map between product cones of n-uple simplicial spaces whose components in the two
factors are Dwyer–Kan equivalences is a Dwyer–Kan equivalence: an object of the target is
equivalent to the image of the pair of objects found in the two factors, and the maps induced
on the spaces of arrows are again maps between product cones. -/
theorem IsDwyerKanEquivalence.of_isIso_lift : ∀ {n : ℕ}
    {C A B C' A' B' : NUpleSimplicialSpace.{u} n} (p : C ⟶ A) (q : C ⟶ B) (p' : C' ⟶ A')
    (q' : C' ⟶ B') (F : C ⟶ C') (f : A ⟶ A') (g : B ⟶ B'),
    (∀ k, IsIso (lift (p.app k) (q.app k))) → (∀ k, IsIso (lift (p'.app k) (q'.app k))) →
    F ≫ p' = p ≫ f → F ≫ q' = q ≫ g → IsDwyerKanEquivalence f → IsDwyerKanEquivalence g →
    IsDwyerKanEquivalence F
  | 0, C, A, B, C', A', B', p, q, p', q', F, f, g, h, h', e₁, e₂, hf, hg => by
    have := h (op (zeroIndex 0))
    have := h' (op (zeroIndex 0))
    have sq : F.app (op (zeroIndex 0)) ≫ lift (p'.app (op (zeroIndex 0)))
        (q'.app (op (zeroIndex 0))) = lift (p.app (op (zeroIndex 0))) (q.app (op (zeroIndex 0))) ≫
        (f.app (op (zeroIndex 0)) ⊗ₘ g.app (op (zeroIndex 0))) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, lift_fst_assoc,
          ← NatTrans.comp_app, e₁, NatTrans.comp_app]
      · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, lift_snd_assoc,
          ← NatTrans.comp_app, e₂, NatTrans.comp_app]
    have hw : IsWeakEquivalence (F.app (op (zeroIndex 0)) ≫ lift (p'.app (op (zeroIndex 0)))
        (q'.app (op (zeroIndex 0)))) := by
      rw [sq]
      exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_tensorHom hf hg)
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) hw
  | n + 1, C, A, B, C', A', B', p, q, p', q', F, f, g, h, h', e₁, e₂, hf, hg => by
    have o₁ : ∀ c : C.Obj, objMap f (objMap p c) = objMap p' (objMap F c) := fun c =>
      (congrArg (fun φ => objMap φ c) e₁).symm
    have o₂ : ∀ c : C.Obj, objMap g (objMap q c) = objMap q' (objMap F c) := fun c =>
      (congrArg (fun φ => objMap φ c) e₂).symm
    have hOfEq : ∀ {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y) {x y : X.Obj}
        {x' y' : Y.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y'),
        IsDwyerKanEquivalence (homSpaceMap φ x y) →
        IsDwyerKanEquivalence (homSpaceMapOfEq φ hx hy) := by
      intro X Y φ x y x' y' hx hy hφ
      subst hx hy
      exact hφ
    refine ⟨fun y => ?_, fun c c' => ?_⟩
    · obtain ⟨a, ha⟩ := hf.1 (objMap p' y)
      obtain ⟨b, hb⟩ := hg.1 (objMap q' y)
      obtain ⟨c, rfl, rfl⟩ := exists_objMap_eq_of_isIso_lift p q (h _) a b
      refine ⟨c, IsEquivalentObj.of_isIso_lift p' q' h' ?_ ?_⟩
      · rw [← o₁]
        exact ha
      · rw [← o₂]
        exact hb
    · refine IsDwyerKanEquivalence.of_isIso_lift (homSpaceMap p c c') (homSpaceMap q c c')
        (homSpaceMap p' _ _) (homSpaceMap q' _ _) (homSpaceMap F c c')
        (homSpaceMapOfEq f (o₁ c) (o₁ c')) (homSpaceMapOfEq g (o₂ c) (o₂ c'))
        (isIso_lift_homSpaceMap_app p q h c c') (isIso_lift_homSpaceMap_app p' q' h' _ _) ?_ ?_
        (hOfEq f _ _ (hf.2 _ _)) (hOfEq g _ _ (hg.2 _ _))
      · refine (homSpaceMap_comp F p' c c').symm.trans ?_
        refine (homSpaceMapOfEq_congr e₁ rfl rfl (o₁ c) (o₁ c')).trans ?_
        exact homSpaceMapOfEq_comp p f rfl rfl (o₁ c) (o₁ c') _ _
      · refine (homSpaceMap_comp F q' c c').symm.trans ?_
        refine (homSpaceMapOfEq_congr e₂ rfl rfl (o₂ c) (o₂ c')).trans ?_
        exact homSpaceMapOfEq_comp q g rfl rfl (o₂ c) (o₂ c') _ _

/-- Dwyer–Kan equivalences are closed under products: the levelwise product of two Dwyer–Kan
equivalences of n-uple simplicial spaces is a Dwyer–Kan equivalence. -/
theorem IsDwyerKanEquivalence.tensorHom {n : ℕ} {A A' B B' : NUpleSimplicialSpace.{u} n}
    {f : A ⟶ A'} {g : B ⟶ B'} (hf : IsDwyerKanEquivalence f) (hg : IsDwyerKanEquivalence g) :
    IsDwyerKanEquivalence (f ⊗ₘ g) :=
  IsDwyerKanEquivalence.of_isIso_lift (fst A B) (snd A B) (fst A' B') (snd A' B') (f ⊗ₘ g) f g
    (isIso_lift_fst_snd_app A B) (isIso_lift_fst_snd_app A' B') (tensorHom_fst f g)
    (tensorHom_snd f g) hf hg

/-- A levelwise product of two complete n-fold Segal spaces is a complete n-fold Segal space:
the product is an n-fold Segal space, its levels are products of Kan complexes, and in each
direction the completeness condition passes to products. -/
theorem isCompleteNFoldSegal_tensor {n : ℕ} {A B : NUpleSimplicialSpace.{u} n}
    (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B) :
    IsCompleteNFoldSegal (A ⊗ B) := by
  refine ⟨isNFoldSegal_tensor hA.1 hB.1, fun k => ?_, fun i => (hA.2.2 i).tensor (hB.2.2 i)⟩
  have := hA.2.1 k
  have := hB.2.1 k
  exact kanComplex_tensor _ _

/-- The completion of a product is the product of the completions: the levelwise product of
two completion maps of n-fold Segal spaces is a completion map. -/
theorem IsCompletion.tensorHom {n : ℕ} {X X' Y Y' : NUpleSimplicialSpace.{u} n} {i : X ⟶ Y}
    {j : X' ⟶ Y'} (hi : IsCompletion i) (hj : IsCompletion j) : IsCompletion (i ⊗ₘ j) :=
  ⟨isNFoldSegal_tensor hi.1 hj.1, isCompleteNFoldSegal_tensor hi.2.1 hj.2.1,
    IsDwyerKanEquivalence.tensorHom hi.2.2 hj.2.2⟩

end Products

/-! ### Completions -/

/-- The identity map of an n-uple simplicial space is a completion exactly when the space is a
complete n-fold Segal space: a complete n-fold Segal space is its own completion. -/
theorem isCompletion_id_iff {n : ℕ} (X : NUpleSimplicialSpace.{u} n) :
    IsCompletion (𝟙 X) ↔ IsCompleteNFoldSegal X :=
  ⟨fun h => h.2.1, fun h => ⟨h.1, h, isDwyerKanEquivalence_id X⟩⟩

/-- A completion stays a completion when an isomorphism from an n-fold Segal space is put
before it: isomorphic n-fold Segal spaces have the same completions. -/
theorem IsCompletion.isIso_comp {n : ℕ} {W X Y : NUpleSimplicialSpace.{u} n} (g : W ⟶ X)
    [IsIso g] (hW : IsNFoldSegal W) {i : X ⟶ Y} (h : IsCompletion i) : IsCompletion (g ≫ i) :=
  ⟨hW, h.2.1, h.2.2.isIso_comp g⟩

/-- Every object of the target of a completion is equivalent to the image of an object of the
source. -/
theorem IsCompletion.exists_isEquivalentObj {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {i : X ⟶ Y} (h : IsCompletion i) (y : Y.Obj) :
    ∃ x : X.Obj, IsEquivalentObj Y (objMap i x) y :=
  h.2.2.1 y

/-- Without any direction, a completion of a single space is a weak homotopy equivalence into a
Kan complex. -/
theorem isCompletion_zero_iff {X Y : NUpleSimplicialSpace.{u} 0} (i : X ⟶ Y) :
    IsCompletion i ↔
      SSet.KanComplex (Y.obj (op (zeroIndex 0))) ∧
        IsWeakEquivalence (i.app (op (zeroIndex 0))) := by
  have hS : ∀ Z : NUpleSimplicialSpace.{u} 0, IsNFoldSegal Z :=
    fun Z => ⟨fun j => j.elim0, fun j => j.elim0⟩
  constructor
  · rintro ⟨-, ⟨-, hK, -⟩, hW⟩
    exact ⟨hK _, hW⟩
  · rintro ⟨hK, hW⟩
    refine ⟨hS X, ⟨hS Y, fun k => ?_, fun j => j.elim0⟩, hW⟩
    obtain rfl : k = zeroIndex 0 := Subsingleton.elim _ _
    exact hK

/-- Without any direction the completion of a space is unique up to weak homotopy equivalence:
between two completions of the same space there is a weak homotopy equivalence that carries
one completion map to the other up to homotopy. -/
theorem IsCompletion.exists_isWeakEquivalence_of_zero {X Y Y' : NUpleSimplicialSpace.{u} 0}
    {i : X ⟶ Y} {i' : X ⟶ Y'} (hi : IsCompletion i) (hi' : IsCompletion i') :
    ∃ g : Y.obj (op (zeroIndex 0)) ⟶ Y'.obj (op (zeroIndex 0)),
      HomotopyClass.mk (i.app (op (zeroIndex 0)) ≫ g) =
        HomotopyClass.mk (i'.app (op (zeroIndex 0))) ∧ IsWeakEquivalence g := by
  obtain ⟨-, wi⟩ := (isCompletion_zero_iff i).1 hi
  obtain ⟨kY', wi'⟩ := (isCompletion_zero_iff i').1 hi'
  obtain ⟨c, hc⟩ := (wi (Y'.obj (op (zeroIndex 0)))).2
    (HomotopyClass.mk (i'.app (op (zeroIndex 0))))
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  refine ⟨g, hc, ?_⟩
  have h₁ : IsWeakEquivalence (i.app (op (zeroIndex 0)) ≫ g) := fun W _ => by
    rw [HomotopyClass.precomp_eq_of_mk_eq hc]
    exact wi' W
  exact IsWeakEquivalence.of_comp_left wi h₁

/-- In the source's range `n ≥ 1` every level of the source and of the target of a completion is
a Kan complex, and so is every level of all their spaces of arrows: the Dwyer–Kan condition in
the definition compares homotopy fibres of Kan complexes. -/
theorem IsCompletion.kanComplex_levels {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {i : X ⟶ Y} (h : IsCompletion i) :
    (∀ M, SSet.KanComplex (X.obj M)) ∧ (∀ M, SSet.KanComplex (Y.obj M)) ∧
      (∀ (x x' : X.Obj) K, SSet.KanComplex ((X.homSpace x x').obj K)) ∧
      ∀ (y y' : Y.Obj) K, SSet.KanComplex ((Y.homSpace y y').obj K) :=
  ⟨fun M => h.1.1.kanComplex_obj 0 M.unop, fun M => h.2.1.1.1.kanComplex_obj 0 M.unop,
    fun x x' => kanComplex_homSpace_obj (fun M => h.1.1.kanComplex_obj 0 M.unop) x x',
    fun y y' => kanComplex_homSpace_obj (fun M => h.2.1.1.1.kanComplex_obj 0 M.unop) y y'⟩

/-- A constant diagram on a simplicial set that is not a Kan complex has no completion: the
interval `Δ[1]`, in any positive number of directions, is not the source of a completion map. -/
theorem not_isCompletion_const_stdSimplex_one (n : ℕ) {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (i : NUpleSimplicialSpace.const (n + 1) (Δ[1] : SSet.{u}) ⟶ Y) : ¬ IsCompletion i :=
  fun h => not_kanComplex_stdSimplex_one (h.kanComplex_levels.1 (op (zeroIndex (n + 1))))

/-- An equivalence from a category to a groupoid induces a completion between their nerves
regarded as single spaces: the nerve of a groupoid is a Kan complex. -/
theorem isCompletion_const_nerveMap {C G : Type u} [Category.{v} C] [Groupoid.{v} G]
    (F : C ⥤ G) [F.IsEquivalence] :
    IsCompletion ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map (nerveMap F)) :=
  (isCompletion_zero_iff _).2
    ⟨kanComplex_nerve_of_groupoid G, isWeakEquivalence_nerveMap_of_isEquivalence F⟩

/-- The nerve of a category, with discrete levels, is a 1-fold Segal space, so that the
completions of nerves below are completions of Segal spaces, as in the source. -/
theorem isNFoldSegal_discreteSpace_nerve (C : Type u) [Category.{v} C] :
    IsNFoldSegal (discreteSpace.obj (nerve C)) :=
  (isNFoldSegal_ofSimplicial_iff (nerve C ⋙ discrete)).2
    (isSegalSpace_comp_discrete_of_isStrictSegal (nerve C))

/-- A functor induces a completion between the nerves of its source and target, viewed as
1-uple simplicial spaces with discrete levels, exactly when it is an equivalence of categories
and every isomorphism of the target is an identity arrow. -/
theorem isCompletion_nerveMap_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) :
    IsCompletion (discreteSpace.map (nerveMap F)) ↔
      F.IsEquivalence ∧ ∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h := by
  have hD : IsCompleteNFoldSegal (discreteSpace.obj (nerve D)) ↔
      ∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h :=
    (isCompleteNFoldSegal_ofSimplicial_iff (nerve D ⋙ discrete)).trans
      (isCompleteSegalSpace_nerve_comp_discrete_iff D)
  constructor
  · rintro ⟨-, h₂, h₃⟩
    exact ⟨(isDwyerKanEquivalence_nerveMap_iff F).1 h₃, hD.1 h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨isNFoldSegal_discreteSpace_nerve C, hD.2 h₂,
      (isDwyerKanEquivalence_nerveMap_iff F).2 h₁⟩

/-- A completion of the nerve of a category by the nerve of a category is unique up to
isomorphism: if two functors out of `C` induce completions of the nerve of `C`, the nerves of
their targets are isomorphic, by an isomorphism that carries one completion map to the other.
Both functors are equivalences onto categories whose only isomorphisms are identity arrows, and
naturally isomorphic functors into such a category are equal. -/
theorem IsCompletion.exists_iso_of_nerveMap {C D D' : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} D'] {F : C ⥤ D} {F' : C ⥤ D'}
    (hF : IsCompletion (discreteSpace.map (nerveMap F)))
    (hF' : IsCompletion (discreteSpace.map (nerveMap F'))) :
    ∃ e : discreteSpace.obj (nerve D) ≅ discreteSpace.obj (nerve D'),
      discreteSpace.map (nerveMap F) ≫ e.hom = discreteSpace.map (nerveMap F') := by
  obtain ⟨hE, hD⟩ := (isCompletion_nerveMap_iff F).1 hF
  obtain ⟨hE', hD'⟩ := (isCompletion_nerveMap_iff F').1 hF'
  have key : ∀ {X T : Type u} [Category.{v} X] [Category.{v} T],
      (∀ (a b : T) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) →
      ∀ {G G' : X ⥤ T}, (G ≅ G') → G = G' := by
    intro X T _ _ hT G G' α
    have ho : ∀ x, G.obj x = G'.obj x := fun x => (hT _ _ (α.hom.app x) inferInstance).1
    have hm : ∀ x, α.hom.app x = eqToHom (ho x) := fun x => by
      obtain ⟨_, h⟩ := hT _ _ (α.hom.app x) inferInstance
      exact h
    refine CategoryTheory.Functor.ext ho fun x y f => ?_
    have hn := α.hom.naturality f
    rw [hm x, hm y] at hn
    rw [← Category.assoc, ← hn, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  let E : D ≌ D' := F.asEquivalence.symm.trans F'.asEquivalence
  have e₁ : F ⋙ E.functor = F' :=
    key hD' ((Functor.associator F F.inv F').symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.unitIso.symm F' ≪≫ F'.leftUnitor)
  have e₂ : E.functor ⋙ E.inverse = 𝟭 D := key hD E.unitIso.symm
  have e₃ : E.inverse ⋙ E.functor = 𝟭 D' := key hD' E.counitIso
  refine ⟨⟨discreteSpace.map (nerveMap E.functor), discreteSpace.map (nerveMap E.inverse),
    ?_, ?_⟩, ?_⟩
  · rw [← CategoryTheory.Functor.map_comp, ← nerveMap_comp, e₂, nerveMap_id,
      CategoryTheory.Functor.map_id]
  · rw [← CategoryTheory.Functor.map_comp, ← nerveMap_comp, e₃, nerveMap_id,
      CategoryTheory.Functor.map_id]
  · rw [← CategoryTheory.Functor.map_comp, ← nerveMap_comp, e₁]

/-- The category with two objects and exactly one morphism between any two of them has a nerve
that is a Segal space but not a complete one, so that its identity map is a Dwyer–Kan
equivalence that is no completion; the functor to the one-point category induces a completion
of it. -/
theorem isCompletion_nerveMap_codiscrete_bool :
    IsCompletion (discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool)))) ∧
      ¬ IsCompletion (𝟙 (discreteSpace.obj (nerve (Codiscrete Bool)))) := by
  constructor
  · refine (isCompletion_nerveMap_iff _).2 ⟨?_, ?_⟩
    · exact
        { faithful := ⟨fun _ => rfl⟩
          full := ⟨fun _ => ⟨(), Subsingleton.elim _ _⟩⟩
          essSurj := ⟨fun _ => ⟨⟨true⟩, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ }
    · intro a b f _
      exact ⟨Subsingleton.elim a b, Subsingleton.elim _ _⟩
  · intro h
    exact not_isCompleteSegalSpace_nerve_comp_discrete_codiscrete_bool
      ((isCompleteNFoldSegal_ofSimplicial_iff _).1 ((isCompletion_id_iff _).1 h))

/-- The target of a completion must be complete, and not only a Segal space: the nerve of the
category with two objects and exactly one morphism between any two of them is a Segal space,
and its identity map is a Dwyer–Kan equivalence, but no completion. -/
theorem isDwyerKanEquivalence_id_and_not_isCompletion_codiscrete_bool :
    IsNFoldSegal (discreteSpace.obj (nerve (Codiscrete Bool))) ∧
      IsDwyerKanEquivalence (𝟙 (discreteSpace.obj (nerve (Codiscrete Bool)))) ∧
        ¬ IsCompletion (𝟙 (discreteSpace.obj (nerve (Codiscrete Bool)))) :=
  ⟨isNFoldSegal_discreteSpace_nerve _, isDwyerKanEquivalence_id _,
    isCompletion_nerveMap_codiscrete_bool.2⟩

/-- There are more Dwyer–Kan equivalences than levelwise weak homotopy equivalences. The
completion map of the nerve of the category with two objects and exactly one morphism between
any two of them is a Dwyer–Kan equivalence; on the spaces of objects it is the map from two
points to one point, which is no weak homotopy equivalence. -/
theorem not_isWeakEquivalence_nerveMap_codiscrete_bool_app :
    IsDwyerKanEquivalence (discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool)))) ∧
      ¬ IsWeakEquivalence ((discreteSpace.map
        (nerveMap (Functor.star (Codiscrete Bool)))).app (op (zeroIndex 1))) := by
  refine ⟨isCompletion_nerveMap_codiscrete_bool.1.2.2, fun h => ?_⟩
  have hb := (IsWeakEquivalence.bijective_mapπ₀ h).1
  have h₁ : SSet.π₀.mk (X := discrete.obj ((nerve (Codiscrete Bool)) _⦋0⦌))
      (nerveEquiv.symm ⟨true⟩) = SSet.π₀.mk (nerveEquiv.symm ⟨false⟩) :=
    hb ((SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk
      (nerveEquiv.injective (Subsingleton.elim _ _))).trans (SSet.mapπ₀_mk _ _).symm))
  have h₂ : (nerveEquiv.symm ⟨true⟩ : (nerve (Codiscrete Bool)) _⦋0⦌) = nerveEquiv.symm ⟨false⟩ :=
    (π₀DiscreteEquiv_mk _).symm.trans ((congrArg (π₀DiscreteEquiv _) h₁).trans
      (π₀DiscreteEquiv_mk _))
  exact Bool.noConfusion (congrArg Codiscrete.as (nerveEquiv.symm.injective h₂))

/-- The nerve of a preordered set is completed by the nerve of its partially ordered quotient:
the quotient map, which identifies two elements when each is at most the other, induces a
completion between the nerves viewed as 1-uple simplicial spaces with discrete levels. -/
theorem isCompletion_nerveMap_toAntisymmetrization (P : Type u) [Preorder P] :
    IsCompletion (discreteSpace.map (nerveMap
      (toAntisymmetrization_mono (α := P)).functor)) := by
  refine (isCompletion_nerveMap_iff _).2 ⟨?_, ?_⟩
  · exact
      { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
        full := ⟨fun {a b} f => ⟨homOfLE (toAntisymmetrization_le_toAntisymmetrization_iff.1
          (leOfHom f)), Subsingleton.elim _ _⟩⟩
        essSurj := ⟨fun y => ⟨ofAntisymmetrization (· ≤ ·) y,
          ⟨eqToIso (toAntisymmetrization_ofAntisymmetrization (· ≤ ·) y)⟩⟩⟩ }
  · intro a b f hf
    exact ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩

/-- The Segal condition on the source of a completion cannot be dropped. The boundary of the
2-simplex, viewed as a simplicial space with discrete levels, maps to the nerve of the ordered
set `0 < 1 < 2`, a complete Segal space, by a Dwyer–Kan equivalence: the inclusion into the
2-simplex is bijective on objects and on arrows. It is not a completion, because the boundary
is not a Segal space. -/
theorem isDwyerKanEquivalence_boundary_ι_and_not_isCompletion :
    IsDwyerKanEquivalence (discreteSpace.map
        ((SSet.boundary.{u} 2).ι ≫ (SSet.stdSimplex.isoNerve 2).hom)) ∧
      IsCompleteNFoldSegal (discreteSpace.obj (nerve (ULift.{u} (Fin 3)))) ∧
        ¬ IsCompletion (discreteSpace.map
          ((SSet.boundary.{u} 2).ι ≫ (SSet.stdSimplex.isoNerve 2).hom)) := by
  have hb : ∀ m : ℕ, m < 2 → Function.Bijective
      (((SSet.boundary.{u} 2).ι ≫ (SSet.stdSimplex.isoNerve 2).hom).app (op ⦋m⦌)) := by
    intro m hm
    have h₁ := bijective_boundary_ι_app.{u} m 2 hm
    have h₂ : Function.Bijective ((SSet.stdSimplex.isoNerve.{u} 2).hom.app (op ⦋m⦌)) :=
      (isIso_iff_bijective _).1 inferInstance
    exact h₂.comp h₁
  refine ⟨(isDwyerKanEquivalence_discreteSpace_iff _).2 ⟨fun y => ?_,
    bijective_edge_map_of_bijective _ (hb 0 (by omega)).1 (hb 1 (by omega))⟩, ?_, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ := (hb 0 (by omega)).2 y
    exact ⟨x, IsEquivalentObj.refl _ _⟩
  · exact (isCompleteNFoldSegal_ofSimplicial_iff _).2
      (isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder (ULift.{u} (Fin 3)))
  · exact not_isSegalSpace_boundary_two_comp_discrete ((isNFoldSegal_ofSimplicial_iff _).1 h.1)

/-- A map between the homotopy fibres of two maps of discrete simplicial sets, each over a vertex
with exactly one preimage, is a weak homotopy equivalence: both fibres are points. -/
theorem isWeakEquivalence_of_existsUnique {A A' : Type u} {Z Z' : SSet.{u}}
    (hZ : HasConstantPaths Z) (hZ' : HasConstantPaths Z') {F : discrete.obj A ⟶ Z} {g : Δ[0] ⟶ Z}
    {F' : discrete.obj A' ⟶ Z'} {g' : Δ[0] ⟶ Z'}
    (h : ∃! a : A, F.app (op ⦋0⦌) a = g.app (op ⦋0⦌) pointVertex)
    (h' : ∃! a : A', F'.app (op ⦋0⦌) a = g'.app (op ⦋0⦌) pointVertex)
    (φ : hoPullback F g ⟶ hoPullback F' g') : IsWeakEquivalence φ := by
  obtain ⟨a, ha, hu⟩ := h
  obtain ⟨a', ha', hu'⟩ := h'
  have e : φ = (discreteFibreIso hZ F g).hom ≫ discrete.map (↾(fun _ => ⟨a', ha'⟩)) ≫
      (discreteFibreIso hZ' F' g').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact discrete_hom_ext fun s => Subtype.ext (hu' _
      (show discreteFibre F' g' from
        (φ ≫ (discreteFibreIso hZ' F' g').hom).app (op ⦋0⦌) s).2)
  rw [e]
  refine (isWeakEquivalence_of_isIso _).comp (((isWeakEquivalence_discrete_map_iff _).2 ?_).comp
    (isWeakEquivalence_of_isIso _))
  exact ⟨fun s t _ => Subtype.ext ((hu _ s.2).trans (hu _ t.2).symm),
    fun t => ⟨⟨a, ha⟩, Subtype.ext (hu' _ t.2).symm⟩⟩

/-- In its constant first direction the 2-uple space `(k, l) ↦ N_l` of a simplicial set `N` with
one vertex has only identity arrows: its map to the point is a weak homotopy equivalence on every
level of the spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMap_vertical {N : SSet.{u}} [Subsingleton (N _⦋0⦌)]
    (i : vertical (N ⋙ discrete) ⟶ NUpleSimplicialSpace.const 2 (discrete.obj PUnit))
    (x x' : (vertical (N ⋙ discrete)).Obj) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap i x x').app K) := by
  obtain rfl : x = x' := Subsingleton.elim (α := N _⦋0⦌) x x'
  refine isWeakEquivalence_of_existsUnique (A := N.obj (op (K.unop 0))) (A' := PUnit.{u + 1})
    (discreteSpace.hasConstantPaths₂ (N.obj (op (K.unop 0))) (N.obj (op (K.unop 0))))
    (discreteSpace.hasConstantPaths₂ PUnit.{u + 1} PUnit.{u + 1}) ?_ ?_ _
  · have key : ∀ y : N.obj (op (K.unop 0)), (N.map (𝟙 _) y, N.map (𝟙 _) y) = (y, y) :=
      fun y => by
        rw [N.map_id]
        rfl
    refine ⟨N.map (toZero ((consFunctor 1).obj (⦋0⦌, K.unop)) 1).op x, key _, fun y hy => ?_⟩
    exact (Prod.mk.inj ((key y).symm.trans hy)).1
  · exact ⟨PUnit.unit, Subsingleton.elim (α := PUnit × PUnit) _ _, fun _ _ => rfl⟩

/-- The source of a completion has to be globular. The 2-uple space `(k, l) ↦ N(M)_l` of the nerve
of a nontrivial monoid `M` is a 2-uple Segal space, and maps to the point, a complete 2-fold Segal
space, by a Dwyer–Kan equivalence, since in its first direction it has only identity arrows. But
over its one object it has all elements of `M` as arrows of the second direction, so that it is no
2-fold Segal space and the map is no completion. -/
theorem isDwyerKanEquivalence_vertical_and_not_isCompletion (M : Type) [Monoid M] [Nontrivial M]
    (i : vertical (nerve (SingleObj M) ⋙ discrete) ⟶
      NUpleSimplicialSpace.const 2 (discrete.obj PUnit)) :
    IsNUpleSegal (vertical (nerve (SingleObj M) ⋙ discrete)) ∧
      IsCompleteNFoldSegal (NUpleSimplicialSpace.const 2 (discrete.obj PUnit.{1})) ∧
        IsDwyerKanEquivalence i ∧ ¬ IsCompletion i := by
  have : Subsingleton ((nerve (SingleObj M)) _⦋0⦌) := nerveEquiv.subsingleton
  refine ⟨fun j k => ?_,
    ⟨⟨fun _ _ => isSegalSpace_const (discrete.obj PUnit), fun _ _ _ => isWeakEquivalence_id _⟩,
      fun _ => discrete_kanComplex _,
      fun _ _ => (isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex _)⟩,
    ⟨fun y => ⟨nerveEquiv.symm (SingleObj.star M), IsEquivalentObj.refl _ _⟩, fun x x' => ?_⟩,
    fun h => ?_⟩
  · fin_cases j
    · exact (vertical_slice_zero _ k).symm ▸ isSegalSpace_const (discrete.obj _)
    · exact isSegalSpace_comp_discrete_of_isStrictSegal (nerve (SingleObj M))
  · exact isDwyerKanEquivalence_of_forall_isWeakEquivalence (homSpaceMap i x x')
      (kanComplex_homSpace_obj (fun _ => discrete_kanComplex _) x x')
      (kanComplex_homSpace_obj (fun _ => discrete_kanComplex _) _ _)
      (isWeakEquivalence_homSpaceMap_vertical i x x')
  · have h₁ := ((isWeakEquivalence_discrete_map_iff _).1 (h.1.2 0 (zeroIndex 2) fun _ => ⦋1⦌)).2
    obtain ⟨m, m', hm⟩ := exists_pair_ne M
    let e : M → (nerve (SingleObj M)).Edge (nerveEquiv.symm (SingleObj.star M))
      (nerveEquiv.symm (SingleObj.star M)) := fun m =>
        nerve.homEquiv.symm (show (SingleObj.star M ⟶ SingleObj.star M) from m)
    obtain ⟨v, hv⟩ := h₁ (e m).edge
    obtain ⟨v', hv'⟩ := h₁ (e m').edge
    obtain rfl : v = v' := this.elim v v'
    exact hm (nerve.homEquiv.symm.injective (SSet.Edge.ext (hv.symm.trans hv')))

/-- The path components of the space of objects of a completion are the classes of objects up
to equivalence. Let `φ : Z ⟶ Z'` be a map of simplicial spaces that exhibits `Z'` as a
completion of the Segal space `Z`. Then sending an object of `Z` to the path component of its
image is a bijection from the set of objects of `Z` up to equivalence, the isomorphism classes
of its homotopy category, to the set of path components of the space of objects of `Z'`. -/
theorem IsCompletion.exists_quot_equiv_π₀ {Z Z' : SimplicialObject SSet.{u}} {φ : Z ⟶ Z'}
    (hφ : IsCompletion (ofSimplicial.map φ)) :
    ∃ e : Quot (IsEquivalentObj (ofSimplicial.obj Z)) ≃ SSet.π₀ (Z' _⦋0⦌),
      ∀ x : (Z _⦋0⦌) _⦋0⦌, e (Quot.mk _ x) = SSet.π₀.mk ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) := by
  have h := (isNFoldSegal_ofSimplicial_iff Z).1 hφ.1
  have hc := (isCompleteNFoldSegal_ofSimplicial_iff Z').1 hφ.2.1
  obtain ⟨hs, hw⟩ := (isDwyerKanEquivalence_ofSimplicial_map_iff φ).1 hφ.2.2
  have h65 := isEquivalentObj_ofSimplicial_iff_of_isCompleteSegalSpace Z' hc
  refine ⟨Equiv.ofBijective (Quot.lift (fun x => SSet.π₀.mk ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x))
    fun x y hxy => (h65 _ _).1 (IsEquivalentObj.map (ofSimplicial.map φ) hxy)) ⟨?_, ?_⟩,
    fun x => rfl⟩
  · intro a b hab
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact Quot.sound (IsEquivalentObj.of_map_of_isSegalSpace h hc.1 φ hw ((h65 _ _).2 hab))
  · intro c
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨x, hx⟩ := hs z
    exact ⟨Quot.mk _ x, (h65 _ _).1 hx⟩

/-! ### Two directions: spaces of arrows that are not constant -/

/-- When any two arrows between the same objects are equivalent, two objects are equivalent
exactly when there are composition witnesses from the first to itself through the second and
from the second to itself through the first: all arrows are then inverse to each other up to
equivalence. -/
theorem isEquivalentObj_iff_nonempty_compSpace {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))
    (h : ∀ (a b : X.Obj) (p q : (X.homSpace a b).Obj), IsEquivalentObj (X.homSpace a b) p q)
    (x y : X.Obj) :
    IsEquivalentObj X x y ↔
      Nonempty (X.compSpace x y x).Obj ∧ Nonempty (X.compSpace y x y).Obj := by
  constructor
  · rintro ⟨u, v, ⟨t, -⟩, ⟨t', -⟩⟩
    exact ⟨⟨t⟩, ⟨t'⟩⟩
  · rintro ⟨⟨t⟩, ⟨t'⟩⟩
    exact ⟨Quot.mk _ (objMap (X.compFirst x y x) t), Quot.mk _ (objMap (X.compSecond x y x) t),
      ⟨t, rfl, rfl, Quot.sound (h _ _ _ _)⟩,
      ⟨t', Quot.sound (h _ _ _ _), Quot.sound (h _ _ _ _), Quot.sound (h _ _ _ _)⟩⟩

/-- In the 2-uple simplicial space of tuples of simplices with common vertices, any two arrows
between the same objects are equivalent, although they lie in different path components of the
space of arrows unless they are equal: the space of arrows is the nerve of a codiscrete
category, in which any two objects are isomorphic. -/
theorem isEquivalentObj_homSpace_chaoticNerve (N : SSet.{u}) (a b : (chaoticNerve.obj N).Obj)
    (p q : ((chaoticNerve.obj N).homSpace a b).Obj) :
    IsEquivalentObj ((chaoticNerve.obj N).homSpace a b) p q := by
  obtain ⟨x, rfl⟩ : ∃ x, chaoticNerve.vertex N x = a := ⟨_, chaoticNerve.vertex_objVertex N a⟩
  obtain ⟨y, rfl⟩ : ∃ y, chaoticNerve.vertex N y = b := ⟨_, chaoticNerve.vertex_objVertex N b⟩
  have key : ∀ r : ((chaoticNerve.obj N).homSpace (chaoticNerve.vertex N x)
      (chaoticNerve.vertex N y)).Obj,
      objMap (chaoticNerve.homComparison N x y) (objMap (inv (chaoticNerve.homComparison N x y)) r)
        = r := fun r =>
    congrArg (fun t : (chaoticNerve.obj N).homSpace (chaoticNerve.vertex N x)
      (chaoticNerve.vertex N y) ⟶ _ => objMap t r)
      (IsIso.inv_hom_id (chaoticNerve.homComparison N x y))
  rw [← key p, ← key q]
  apply IsEquivalentObj.map
  have e : ∀ r : (discreteSpace.obj (nerve (Codiscrete (N.Edge x y)))).Obj,
      r = nerveEquiv.symm (nerveEquiv r) := fun r => (Equiv.symm_apply_apply _ _).symm
  rw [e (objMap (inv (chaoticNerve.homComparison N x y)) p),
    e (objMap (inv (chaoticNerve.homComparison N x y)) q), isEquivalentObj_nerve_iff]
  exact ⟨Codiscrete.iso _ _⟩


/-- Two objects of the 2-uple simplicial space of tuples of simplices of the nerve of a category
are equivalent exactly when there are morphisms between them in both directions: the two
composites are joined to the identities by the unique 2-morphisms, which are invertible. With
path components of the spaces of arrows in place of classes of arrows up to equivalence, the
objects would have to be isomorphic in the category. -/
theorem isEquivalentObj_chaoticNerve_iff {C : Type u} [Category.{v} C] (a c : C) :
    IsEquivalentObj (chaoticNerve.obj (nerve C)) (chaoticNerve.vertex _ (nerveEquiv.symm a))
        (chaoticNerve.vertex _ (nerveEquiv.symm c)) ↔
      Nonempty (a ⟶ c) ∧ Nonempty (c ⟶ a) := by
  refine (isEquivalentObj_iff_nonempty_compSpace _
    (isEquivalentObj_homSpace_chaoticNerve _) _ _).trans ?_
  refine (and_congr (chaoticNerve.nonempty_compSpace_obj_iff _ _ _ _)
    (chaoticNerve.nonempty_compSpace_obj_iff _ _ _ _)).trans ?_
  refine (and_congr (nerve_exists_triangle_iff a c a) (nerve_exists_triangle_iff c a c)).trans ?_
  exact ⟨fun h => h.1, fun h => ⟨h, h.2, h.1⟩⟩

/-- The simplices `⦋0⦌` and `⦋1⦌` are equivalent objects of the 2-uple simplicial space of tuples
of simplices of the nerve of the simplex category, since there are maps between them in both
directions; they are not equivalent in the nerve itself, where equivalent objects are
isomorphic. So equivalence of objects in two directions takes arrows up to equivalence, one
level down, and not up to path components. -/
theorem isEquivalentObj_chaoticNerve_simplexCategory :
    IsEquivalentObj (chaoticNerve.obj (nerve SimplexCategory))
        (chaoticNerve.vertex _ (nerveEquiv.symm ⦋0⦌))
        (chaoticNerve.vertex _ (nerveEquiv.symm ⦋1⦌)) ∧
      ¬ IsEquivalentObj (discreteSpace.obj (nerve SimplexCategory)) (nerveEquiv.symm ⦋0⦌)
        (nerveEquiv.symm ⦋1⦌) := by
  refine ⟨(isEquivalentObj_chaoticNerve_iff _ _).2
    ⟨⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 0⟩, ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0⟩⟩, ?_⟩
  rw [isEquivalentObj_nerve_iff]
  rintro ⟨e⟩
  have := SimplexCategory.len_le_of_mono e.inv
  simp at this

/-- Up to path components of the spaces of arrows, composition in the 2-uple simplicial space of
tuples of simplices of the nerve of a category is the composition of the category: two objects
have arrows in both directions whose two composites lie in the path components of the identity
arrows exactly when the underlying objects of the category are isomorphic. So the simplices
`⦋0⦌` and `⦋1⦌`, which are equivalent, have no arrows that are inverse to each other up to path
components: their equivalence uses arrows up to equivalence one level down. -/
theorem exists_π₀_mk_inverse_chaoticNerve_iff {C : Type u} [Category.{v} C]
    (x y : (chaoticNerve.obj (nerve C)).Obj) :
    (∃ (u : SSet.π₀ (((chaoticNerve.obj (nerve C)).homSpace x y).obj (op (zeroIndex 1))))
        (v : SSet.π₀ (((chaoticNerve.obj (nerve C)).homSpace y x).obj (op (zeroIndex 1)))),
        (∃ t : ((chaoticNerve.obj (nerve C)).compSpace x y x).Obj,
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compFirst x y x) t) = u ∧
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compSecond x y x) t) = v ∧
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compComposite x y x) t) =
            SSet.π₀.mk ((chaoticNerve.obj (nerve C)).idHom x)) ∧
        ∃ t : ((chaoticNerve.obj (nerve C)).compSpace y x y).Obj,
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compFirst y x y) t) = v ∧
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compSecond y x y) t) = u ∧
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compComposite y x y) t) =
            SSet.π₀.mk ((chaoticNerve.obj (nerve C)).idHom y)) ↔
      Nonempty (nerveEquiv (chaoticNerve.objVertex _ x) ≅
        nerveEquiv (chaoticNerve.objVertex _ y)) := by
  have hv : ∀ z : (chaoticNerve.obj (nerve C)).Obj,
      chaoticNerve.vertex _ (nerveEquiv.symm (nerveEquiv (chaoticNerve.objVertex _ z))) = z :=
    fun z => (congrArg (chaoticNerve.vertex (nerve C)) (nerveEquiv.symm_apply_apply _)).trans
      (chaoticNerve.vertex_objVertex _ z)
  have key := chaoticNerve.exists_π₀_inverse_iff (nerveEquiv (chaoticNerve.objVertex _ x))
    (nerveEquiv (chaoticNerve.objVertex _ y))
  rw [hv x, hv y] at key
  exact key

/-- On the spaces of arrows of the 2-uple simplicial spaces of tuples of simplices, a map of
simplicial sets induces a Dwyer–Kan equivalence exactly when an edge between the images of two
vertices exists only if an edge between the vertices does: the induced map is the functor
between the codiscrete categories on the edges, which is an equivalence of categories exactly
then. It need not be bijective on edges. -/
theorem isDwyerKanEquivalence_homSpaceMap_chaoticNerve_iff {N M : SSet.{u}} (φ : N ⟶ M)
    (x y : N _⦋0⦌) :
    IsDwyerKanEquivalence (homSpaceMap (chaoticNerve.map φ) (chaoticNerve.vertex N x)
        (chaoticNerve.vertex N y)) ↔
      (Nonempty (M.Edge (φ.app _ x) (φ.app _ y)) → Nonempty (N.Edge x y)) := by
  have h := chaoticNerve.homComparison_comp_homSpaceMap φ x y
  rw [← isEquivalence_functorOfFun_iff (fun e : N.Edge x y => e.map φ),
    ← isDwyerKanEquivalence_nerveMap_iff]
  constructor
  · intro hd
    exact IsDwyerKanEquivalence.of_comp_isIso
      (chaoticNerve.homComparison M (φ.app _ x) (φ.app _ y))
      ((congrArg IsDwyerKanEquivalence h).mp (hd.isIso_comp (chaoticNerve.homComparison N x y)))
  · intro hd
    exact IsDwyerKanEquivalence.of_isIso_comp (chaoticNerve.homComparison N x y)
      ((congrArg IsDwyerKanEquivalence h).mpr
        (hd.comp_isIso (chaoticNerve.homComparison M (φ.app _ x) (φ.app _ y))))

/-- A functor induces a Dwyer–Kan equivalence of the 2-uple simplicial spaces of tuples of
simplices of the nerves exactly when every object of the target has morphisms to and from the
image of an object, and a morphism between the images of two objects exists only if a morphism
between the objects does. The functor need not be full or faithful: the spaces of arrows are
compared up to Dwyer–Kan equivalence, one level down, and not level by level. -/
theorem isDwyerKanEquivalence_chaoticNerve_map_iff {C D : Type u} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) :
    IsDwyerKanEquivalence (chaoticNerve.map (nerveMap F)) ↔
      (∀ d : D, ∃ c : C, Nonempty (F.obj c ⟶ d) ∧ Nonempty (d ⟶ F.obj c)) ∧
        ∀ c c' : C, Nonempty (F.obj c ⟶ F.obj c') → Nonempty (c ⟶ c') := by
  have hv : ∀ c : C, objMap (chaoticNerve.map (nerveMap F))
      (chaoticNerve.vertex _ (nerveEquiv.symm c)) =
      chaoticNerve.vertex _ (nerveEquiv.symm (F.obj c)) := fun c =>
    congrArg (chaoticNerve.vertex _) (nerveMap_app_nerveEquiv_symm F c)
  have hs : ∀ {E : Type u} [Category.{v} E] (x : (chaoticNerve.obj (nerve E)).Obj),
      ∃ e : E, chaoticNerve.vertex _ (nerveEquiv.symm e) = x := fun x =>
    ⟨nerveEquiv (chaoticNerve.objVertex _ x),
      (congrArg (chaoticNerve.vertex _) (Equiv.symm_apply_apply nerveEquiv _)).trans
        (chaoticNerve.vertex_objVertex _ x)⟩
  refine and_congr ⟨fun h d => ?_, fun h y => ?_⟩ ⟨fun h c c' => ?_, fun h x x' => ?_⟩
  · obtain ⟨x, hx⟩ := h (chaoticNerve.vertex _ (nerveEquiv.symm d))
    obtain ⟨c, rfl⟩ := hs x
    rw [hv] at hx
    exact ⟨c, (isEquivalentObj_chaoticNerve_iff _ _).1 hx⟩
  · obtain ⟨d, rfl⟩ := hs y
    obtain ⟨c, hc⟩ := h d
    refine ⟨chaoticNerve.vertex _ (nerveEquiv.symm c), ?_⟩
    rw [hv]
    exact (isEquivalentObj_chaoticNerve_iff _ _).2 hc
  · have h' := (isDwyerKanEquivalence_homSpaceMap_chaoticNerve_iff (nerveMap F)
      (nerveEquiv.symm c) (nerveEquiv.symm c')).1 (h _ _)
    rw [nerveMap_app_nerveEquiv_symm, nerveMap_app_nerveEquiv_symm] at h'
    rintro ⟨f⟩
    obtain ⟨e⟩ := h' ⟨nerve.edgeMk f⟩
    exact ⟨nerve.homEquiv e⟩
  · obtain ⟨c, rfl⟩ := hs x
    obtain ⟨c', rfl⟩ := hs x'
    refine (isDwyerKanEquivalence_homSpaceMap_chaoticNerve_iff (nerveMap F)
      (nerveEquiv.symm c) (nerveEquiv.symm c')).2 ?_
    rw [nerveMap_app_nerveEquiv_symm, nerveMap_app_nerveEquiv_symm]
    rintro ⟨e⟩
    obtain ⟨f⟩ := h c c' ⟨nerve.homEquiv e⟩
    exact ⟨nerve.edgeMk f⟩

/-- On the level `(0)` of the spaces of arrows of the 2-uple simplicial spaces of tuples of
simplices of the nerves, a functor induces a weak homotopy equivalence exactly when it is
bijective on the morphisms between the two objects: that level is the discrete space of these
morphisms. -/
theorem isWeakEquivalence_homSpaceMap_chaoticNerve_app_iff {C D : Type u} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) (c c' : C) :
    IsWeakEquivalence ((homSpaceMap (chaoticNerve.map (nerveMap F))
        (chaoticNerve.vertex _ (nerveEquiv.symm c))
        (chaoticNerve.vertex _ (nerveEquiv.symm c'))).app (op (zeroIndex 1))) ↔
      Function.Bijective (F.map : (c ⟶ c') → (F.obj c ⟶ F.obj c')) :=
  (chaoticNerve.isWeakEquivalence_homSpaceMap_app_iff (nerveMap F) _ _).trans
    (bijective_edge_map_nerveMap_iff F _ _)

/-- The functor from a monoid, as a category with one object, to the point induces a Dwyer–Kan
equivalence of the 2-uple simplicial spaces of tuples of simplices of the nerves: all elements
of the monoid are joined by invertible 2-morphisms. On the spaces of arrows it is a weak
homotopy equivalence at the level `(0)` only when the monoid is trivial. So a Dwyer–Kan
equivalence in two directions need not be a levelwise weak equivalence on spaces of arrows. -/
theorem isDwyerKanEquivalence_chaoticNerve_map_star (M : Type) [Monoid M] :
    IsDwyerKanEquivalence (chaoticNerve.map (nerveMap (Functor.star (SingleObj M)))) ∧
      (IsWeakEquivalence ((homSpaceMap (chaoticNerve.map (nerveMap (Functor.star (SingleObj M))))
          (chaoticNerve.vertex _ (nerveEquiv.symm (SingleObj.star M)))
          (chaoticNerve.vertex _ (nerveEquiv.symm (SingleObj.star M)))).app (op (zeroIndex 1))) ↔
        Subsingleton M) := by
  refine ⟨(isDwyerKanEquivalence_chaoticNerve_map_iff _).2
    ⟨fun d => ⟨SingleObj.star M, ⟨eqToHom (Subsingleton.elim _ _)⟩,
      ⟨eqToHom (Subsingleton.elim _ _)⟩⟩, fun c c' _ => ⟨𝟙 c⟩⟩, ?_⟩
  rw [isWeakEquivalence_homSpaceMap_chaoticNerve_app_iff]
  constructor
  · intro h
    exact ⟨fun a b => h.1 (Subsingleton.elim _ _)⟩
  · intro h
    exact ⟨fun a b _ => h.elim a b, fun g => ⟨𝟙 _, Subsingleton.elim _ _⟩⟩

/-! ### The classification diagram -/

/-- The natural map from the nerve of a category `C`, with discrete levels, to its
classification diagram `N(C, Iso C)` is a Dwyer–Kan equivalence: it is a bijection on objects,
and a weak homotopy equivalence on all spaces of arrows. -/
theorem isDwyerKanEquivalence_isoNerveIncl (C : Type u) [Category.{v} C] :
    IsDwyerKanEquivalence (ofSimplicial.map (isoNerveIncl C)) := by
  refine (isDwyerKanEquivalence_ofSimplicial_map_iff _).2
    ⟨fun z => ⟨(z.obj 0).of, ?_⟩, isWeakEquivalence_mapSpace_map_isoNerveIncl C⟩
  have hz : ((isoNerveIncl C).app (op ⦋0⦌)).app (op ⦋0⦌) (z.obj 0).of = z :=
    ComposableArrows.ext₀ rfl
  rw [hz]
  exact IsEquivalentObj.refl _ _

/-- The classification diagram `N(C, Iso C)` of a category `C` is a completion of the nerve of
`C`, through the natural map: the nerve with discrete levels is a Segal space, the
classification diagram is a complete Segal space, and the natural map is a Dwyer–Kan
equivalence. This is Example 1.23 of the source. -/
theorem isCompletion_isoNerveIncl (C : Type u) [Category.{v} C] :
    IsCompletion (ofSimplicial.map (isoNerveIncl C)) :=
  ⟨isNFoldSegal_discreteSpace_nerve C,
    (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_isoNerve C),
    isDwyerKanEquivalence_isoNerveIncl C⟩

/-- The completion of the nerve of a group `G`, viewed as a category with one object, is the
constant simplicial space on the classifying space of `G`, up to weak homotopy equivalence of
the levels: the classification diagram of `G` is a completion of the nerve of `G`, and the
constant simplicial space on the nerve of `G` maps to it by a weak homotopy equivalence at
every level. -/
theorem isCompletion_isoNerveIncl_singleObj (G : Type u) [Group G] :
    IsCompletion (ofSimplicial.map (isoNerveIncl (SingleObj G))) ∧
      ∀ n, IsWeakEquivalence ((isoNerveConst (SingleObj G)).app n) :=
  ⟨isCompletion_isoNerveIncl _, isWeakEquivalence_isoNerveConst_app _⟩

end HigherCat
