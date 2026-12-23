import Canon.HigherCat.HoCat
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.SegalSpace.Sanity
import Canon.Lemmas.Checks.HigherCatHomotopy.SimplicialSet
import Canon.Lemmas.HigherCat.ChaoticNerveSegal
import Canon.Lemmas.HigherCat.OrderedBarComplete
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of the homotopy category of an n-uple simplicial space

The homotopy category `hoCat X` is presented by generators and relations. These tests check
the presentation, characterise the category by a universal property, and compute it.

* Presentation. The objects of `hoCat X` are the objects of `X`. Equivalent arrows give the
  same morphism, the class of an identity arrow is an identity, every composition witness
  composes the classes of its two sides, in their order, to the class of its composite, and
  every morphism is a composite of classes of arrows.
* Universal property. An assignment on objects and on classes of arrows that respects identity
  arrows and composition witnesses extends to a functor on `hoCat X`, and two functors that
  agree on objects and on classes of arrows are equal.
* Composites. When any two composable classes of arrows are the two sides of a composition
  witness, every morphism of `hoCat X` is the class of a single arrow. When moreover the
  classes of arrows are the morphisms of a category in which the witnesses compose, the functor
  from `hoCat X` to that category is full and faithful: the homotopy category is the category
  whose morphisms are the classes of arrows. Objects that are equivalent in the recursive sense
  of `IsEquivalentObj` are isomorphic in `hoCat X`, and in this situation the converse holds.
* Nerves. For the nerve of a category `C`, regarded as a simplicial space with discrete levels,
  the homotopy category is `C`: a functor to `C` is an equivalence, bijective on objects, and
  the classes of arrows are the morphisms of `C`, with the identities and the composition of
  `C`. So composition keeps its order, as two permutations of three letters that do not commute
  show, and arrows keep their direction: for the ordered set `Fin 2` there is a morphism from
  `0` to `1` and none back. The homotopy category depends on the spaces and not only on their
  points: in the constant simplicial space on the nerve of `Fin 2` the two objects are
  isomorphic.
* Simplicial sets. With discrete levels, the homotopy category of a simplicial set is
  Mathlib's, naturally.
* Sets. For the simplicial space with all levels the discrete space on a set, the homotopy
  category is the discrete category on the set: there are no morphisms besides identities.
* Two directions. The 2-uple simplicial space of tuples of simplices of the nerve of a
  category `C`, the double nerve of the 2-category with the objects and morphisms of `C` and
  exactly one 2-morphism between any two parallel morphisms, is a 2-fold Segal space, and its
  homotopy category is the preorder of `C`: any two parallel morphisms are equal, and there is
  a morphism from `x` to `y` exactly when `C` has one. So arrows are taken up to equivalence
  in the second direction and run in the first: for the ordered set `Fin 2` there is a
  morphism from `0` to `1` and none back.
* Induced functors. The functor induced by a map sends objects and classes of arrows to their
  images, so that arrows with equivalent images go to the same morphism; the identity map
  induces the identity functor, composites induce composites, an isomorphism induces an
  isomorphism of categories, and on nerves the functor induced by the nerve of a functor `F`
  is `F`.
* Values of induced functors. The induced functor is the only functor with its values on
  objects and on classes of arrows. The morphism of an edge goes to the morphism of the image of the
  edge; a functor that is not faithful, or not full, induces on nerves a functor that is not
  faithful, or not full.
* Segal spaces. For an (n+1)-uple simplicial space `X` the composition relation `IsComposite`
  between path components of spaces of arrows, in the simplicial space of the levels
  `X_{m, 0, …, 0}`, gives the composition of `hoCat X`. When these levels form a Segal space,
  as in an (n+1)-fold Segal space, any two composable classes of arrows are the two sides of a
  composition witness, so every morphism of `hoCat X` is the class of a single arrow. In a
  Segal space itself two arrows give the same morphism exactly when they lie in the same path
  component of the space of arrows, and classes compose as the Segal condition prescribes: the
  homotopy category is the category of path components of the spaces of arrows.
* Fold Segal spaces. In an (n+1)-fold Segal space two arrows give the same morphism exactly
  when they are equivalent objects of their space of arrows, so the morphisms are, bijectively,
  the classes of arrows, composed through any witness.
* Two-cells. In the 2-fold Segal space of an ordered monoid, such as the natural numbers,
  different elements give different endomorphisms, though two-cells join their arrows.
* Dwyer–Kan equivalences. The functor induced by a Dwyer–Kan equivalence is essentially
  surjective, and between Segal spaces it is an equivalence of categories.
-/

namespace HigherCat.HoCatSanity

universe w v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-! ### Generators and relations -/

/-- The objects of the homotopy category are the objects of the space. -/
theorem hoCat.mk_bijective : Function.Bijective (hoCat.mk : X.Obj → hoCat X) :=
  ⟨fun _ _ h => congrArg (CategoryTheory.Quotient.as (r := hoRel X)) h, fun x => ⟨x.as, rfl⟩⟩

/-- Two arrows in the same class up to equivalence give the same morphism of the homotopy
category. -/
theorem hoCat.homMk_congr {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (h : Quot.mk (IsEquivalentObj (X.homSpace x y)) a = Quot.mk _ b) :
    hoCat.homMk a = hoCat.homMk b := by
  unfold hoCat.homMk
  rw [h]

/-- Equivalent arrows give the same morphism of the homotopy category. -/
theorem hoCat.homMk_eq_of_isEquivalentObj {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (h : IsEquivalentObj (X.homSpace x y) a b) : hoCat.homMk a = hoCat.homMk b :=
  hoCat.homMk_congr (Quot.sound h)

/-- The class of the identity arrow of `x` is the identity of `x`. -/
theorem hoCat.homMk_idHom (x : X.Obj) : hoCat.homMk (X.idHom x) = 𝟙 (hoCat.mk x) :=
  (CategoryTheory.Quotient.sound _ (hoRel.id x)).symm.trans
    ((CategoryTheory.Quotient.functor (hoRel X)).map_id _)

/-- For every composition witness, the class of its composite arrow is the composite of the
classes of its first and second arrows, in this order. -/
theorem hoCat.homMk_comp {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    hoCat.homMk (objMap (X.compFirst x y z) t) ≫ hoCat.homMk (objMap (X.compSecond x y z) t) =
      hoCat.homMk (objMap (X.compComposite x y z) t) :=
  ((CategoryTheory.Quotient.functor (hoRel X)).map_comp _ _).symm.trans
    (CategoryTheory.Quotient.sound _ (hoRel.comp t))

/-- The morphisms of the homotopy category are generated by the classes of arrows: a property
of morphisms that holds for the identities and passes from a morphism to its composite with the
class of an arrow holds for every morphism. -/
theorem hoCat.hom_induction {P : ∀ {x y : X.Obj}, (hoCat.mk x ⟶ hoCat.mk y) → Prop}
    (id : ∀ x : X.Obj, P (𝟙 (hoCat.mk x)))
    (comp : ∀ {x y z : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) (a : (X.homSpace y z).Obj),
      P f → P (f ≫ hoCat.homMk a))
    {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) : P f := by
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (hoRel X)).map_surjective f
  have key : ∀ {b : Paths (HoQuiver X)} (p : @Quiver.Hom (Paths (HoQuiver X)) _ x b),
      @P x b ((CategoryTheory.Quotient.functor (hoRel X)).map p) := by
    refine Paths.induction_fixed_source (V := HoQuiver X) (a := x)
      (fun {b} p => @P x b ((CategoryTheory.Quotient.functor (hoRel X)).map p)) (id x) ?_
    intro y z p q hp
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    exact comp _ a hp
  exact key p

/-! ### The universal property -/

/-- The classes of the arrows from `x` to `y` up to equivalence. -/
abbrev ArrowClass (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) : Type u :=
  Quot (IsEquivalentObj (X.homSpace x y))

/-- An assignment `ψ` of morphisms of `D` to the classes of arrows respects identities when it
sends the class of the identity arrow of every object `x` to the identity of `φ x`. -/
abbrev RespectsIdentities {D : Type w} [Category.{v} D] (φ : X.Obj → D)
    (ψ : ∀ x y : X.Obj, ArrowClass X x y → (φ x ⟶ φ y)) : Prop :=
  ∀ x : X.Obj, ψ x x (Quot.mk _ (X.idHom x)) = 𝟙 (φ x)

/-- An assignment `ψ` of morphisms of `D` to the classes of arrows respects composition
witnesses when, for every composition witness, it sends the class of the composite arrow to the
composite of the images of the classes of the first and second arrows. -/
abbrev RespectsWitnesses {D : Type w} [Category.{v} D] (φ : X.Obj → D)
    (ψ : ∀ x y : X.Obj, ArrowClass X x y → (φ x ⟶ φ y)) : Prop :=
  ∀ (x y z : X.Obj) (t : (X.compSpace x y z).Obj),
    ψ x y (Quot.mk _ (objMap (X.compFirst x y z) t)) ≫
        ψ y z (Quot.mk _ (objMap (X.compSecond x y z) t)) =
      ψ x z (Quot.mk _ (objMap (X.compComposite x y z) t))

/-- The functor out of the homotopy category given by its universal property. Let `φ` send the
objects of `X` to objects of a category `D` and let `ψ` send the classes of arrows from `x` to
`y` to morphisms from `φ x` to `φ y`, in such a way that the class of every identity arrow goes
to an identity and, for every composition witness, the class of its composite arrow goes to the
composite of the images of the classes of its first and second arrows. Then there is a functor
from the homotopy category of `X` to `D` acting as `φ` on objects and as `ψ` on classes of
arrows. -/
def hoCat.lift {D : Type w} [Category.{v} D] (φ : X.Obj → D)
    (ψ : ∀ x y : X.Obj, ArrowClass X x y → (φ x ⟶ φ y))
    (hid : RespectsIdentities φ ψ) (hcomp : RespectsWitnesses φ ψ) :
    hoCat X ⥤ D :=
  CategoryTheory.Quotient.lift (hoRel X)
    (Paths.lift (V := HoQuiver X) { obj := φ, map := fun {x y} q => ψ x y q })
    (fun a b p q h => by
      refine hoRel.induction (motive := fun _ _ p q =>
        (Paths.lift (V := HoQuiver X) { obj := φ, map := fun {x y} q => ψ x y q }).map p =
          (Paths.lift (V := HoQuiver X) { obj := φ, map := fun {x y} q => ψ x y q }).map q)
        (fun x => ?_) (fun x y z t => ?_) h
      · exact (CategoryTheory.Functor.map_id _ _).trans ((hid x).symm.trans
          (Paths.lift_toPath (V := HoQuiver X) { obj := φ, map := fun {x y} q => ψ x y q }
            _).symm)
      · refine (CategoryTheory.Functor.map_comp _ _ _).trans ?_
        refine (congrArg₂ (· ≫ ·)
          (Paths.lift_toPath (V := HoQuiver X) { obj := φ, map := fun {x y} q => ψ x y q } _)
          (Paths.lift_toPath (V := HoQuiver X) { obj := φ, map := fun {x y} q => ψ x y q }
            _)).trans ?_
        exact (hcomp x y z t).trans
          (Paths.lift_toPath (V := HoQuiver X) { obj := φ, map := fun {x y} q => ψ x y q }
            _).symm)

/-- The functor given by the universal property acts as `φ` on objects. -/
theorem hoCat.lift_obj_mk {D : Type w} [Category.{v} D] (φ : X.Obj → D)
    (ψ : ∀ x y : X.Obj, ArrowClass X x y → (φ x ⟶ φ y))
    (hid : RespectsIdentities φ ψ) (hcomp : RespectsWitnesses φ ψ) (x : X.Obj) :
    (hoCat.lift φ ψ hid hcomp).obj (hoCat.mk x) = φ x :=
  rfl

/-- The functor given by the universal property acts as `ψ` on classes of arrows. -/
theorem hoCat.lift_map_homMk {D : Type w} [Category.{v} D] (φ : X.Obj → D)
    (ψ : ∀ x y : X.Obj, ArrowClass X x y → (φ x ⟶ φ y))
    (hid : RespectsIdentities φ ψ) (hcomp : RespectsWitnesses φ ψ)
    {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    (hoCat.lift φ ψ hid hcomp).map (hoCat.homMk a) = ψ x y (Quot.mk _ a) :=
  Paths.lift_toPath (V := HoQuiver X) { obj := φ, map := fun {x y} q => ψ x y q } _

/-- A functor out of the homotopy category is determined by its values on the objects and on
the classes of arrows. -/
theorem hoCat.functor_ext {D : Type w} [Category.{v} D] {F G : hoCat X ⥤ D}
    (hobj : ∀ x : X.Obj, F.obj (hoCat.mk x) = G.obj (hoCat.mk x))
    (hmap : ∀ (x y : X.Obj) (a : (X.homSpace x y).Obj),
      HEq (F.map (hoCat.homMk a)) (G.map (hoCat.homMk a))) :
    F = G := by
  apply CategoryTheory.Quotient.lift_unique'
  refine Paths.ext_functor (V := HoQuiver X) (funext fun x => hobj x) ?_
  intro x y q
  obtain ⟨a, rfl⟩ := Quot.exists_rep q
  exact (CategoryTheory.conj_eqToHom_iff_heq _ _ (hobj x) (hobj y)).2 (hmap x y a)

/-! ### When composable classes of arrows have composites -/

section Composites

/-- Any two composable classes of arrows of `X` are the two sides of a composition witness, as
in a Segal space. -/
abbrev HasComposites (X : NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  ∀ (x y z : X.Obj) (u : ArrowClass X x y) (v : ArrowClass X y z),
    ∃ t : (X.compSpace x y z).Obj, Quot.mk _ (objMap (X.compFirst x y z) t) = u ∧
      Quot.mk _ (objMap (X.compSecond x y z) t) = v

variable (hex : HasComposites X)

include hex

/-- If any two composable classes of arrows are the two sides of a composition witness, as in
a Segal space, then every morphism of the homotopy category is the class of an arrow. -/
theorem hoCat.exists_eq_homMk {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) :
    ∃ a : (X.homSpace x y).Obj, f = hoCat.homMk a := by
  refine hoCat.hom_induction
    (P := fun {x y} f => ∃ a : (X.homSpace x y).Obj, f = hoCat.homMk a) ?_ ?_ f
  · intro x
    exact ⟨X.idHom x, (hoCat.homMk_idHom x).symm⟩
  · rintro x y z f b ⟨a, rfl⟩
    obtain ⟨t, h1, h2⟩ := hex x y z (Quot.mk _ a) (Quot.mk _ b)
    exact ⟨objMap (X.compComposite x y z) t, by
      rw [← hoCat.homMk_comp, hoCat.homMk_congr h1, hoCat.homMk_congr h2]⟩

variable {D : Type w} [Category.{v} D] (φ : X.Obj → D)
  (ψ : ∀ x y : X.Obj, ArrowClass X x y → (φ x ⟶ φ y))
  (hid : RespectsIdentities φ ψ) (hcomp : RespectsWitnesses φ ψ)

/-- The homotopy category is the category that the classes of arrows form, whenever they form
one. Let `D` be a category with a map `φ` from the objects of `X` to those of `D` and
bijections `ψ` from the classes of arrows from `x` to `y` to the morphisms from `φ x` to `φ y`,
such that the class of an identity arrow goes to the identity, every composition witness
composes the morphisms of its two sides to the morphism of its composite, and any two
composable classes are the sides of a witness. Then the functor from the homotopy category of
`X` to `D` acting as `φ` on objects and as `ψ` on classes of arrows is full and faithful. -/
theorem hoCat.lift_full_and_faithful (hψ : ∀ x y : X.Obj, Function.Bijective (ψ x y)) :
    (hoCat.lift φ ψ hid hcomp).Full ∧ (hoCat.lift φ ψ hid hcomp).Faithful := by
  refine ⟨⟨fun {p q} f => ?_⟩, ⟨fun {p q} f g h => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨u, rfl⟩ := (hψ x y).2 f
    obtain ⟨a, rfl⟩ := Quot.exists_rep u
    exact ⟨hoCat.homMk a, hoCat.lift_map_homMk φ ψ hid hcomp a⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk hex f
    obtain ⟨b, rfl⟩ := hoCat.exists_eq_homMk hex g
    exact hoCat.homMk_congr ((hψ x y).1 ((hoCat.lift_map_homMk φ ψ hid hcomp a).symm.trans
      (h.trans (hoCat.lift_map_homMk φ ψ hid hcomp b))))

omit hex in
/-- Equivalent objects are isomorphic in the homotopy category. -/
theorem nonempty_hoCat_iso_of_isEquivalentObj {x y : X.Obj} (h : IsEquivalentObj X x y) :
    Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  refine ⟨⟨hoCat.homMk (objMap (X.compFirst x y x) t),
    hoCat.homMk (objMap (X.compSecond x y x) t), ?_, ?_⟩⟩
  · rw [hoCat.homMk_comp, hoCat.homMk_congr h3, hoCat.homMk_idHom]
  · rw [hoCat.homMk_congr (h2.trans h1'.symm), hoCat.homMk_congr (h1.trans h2'.symm),
      hoCat.homMk_comp, hoCat.homMk_congr h3', hoCat.homMk_idHom]

include hid hcomp in
/-- In the situation where the classes of arrows form a category, two objects are equivalent,
in the recursive sense, exactly when they are isomorphic in the homotopy category. -/
theorem isEquivalentObj_iff_nonempty_hoCat_iso
    (hψ : ∀ x y : X.Obj, Function.Injective (ψ x y)) (x y : X.Obj) :
    IsEquivalentObj X x y ↔ Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  refine ⟨nonempty_hoCat_iso_of_isEquivalentObj, ?_⟩
  rintro ⟨i⟩
  obtain ⟨a, ha⟩ := hoCat.exists_eq_homMk hex i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_eq_homMk hex i.inv
  obtain ⟨t, h1, h2⟩ := hex x y x (Quot.mk _ a) (Quot.mk _ b)
  obtain ⟨t', h1', h2'⟩ := hex y x y (Quot.mk _ b) (Quot.mk _ a)
  refine ⟨Quot.mk _ a, Quot.mk _ b, ⟨t, h1, h2, hψ x x ?_⟩, ⟨t', h1', h2', hψ y y ?_⟩⟩
  · rw [← hoCat.lift_map_homMk φ ψ hid hcomp, ← hoCat.lift_map_homMk φ ψ hid hcomp,
      ← hoCat.homMk_comp, hoCat.homMk_congr h1, hoCat.homMk_congr h2, ← ha, ← hb, i.hom_inv_id,
      hoCat.homMk_idHom]
  · rw [← hoCat.lift_map_homMk φ ψ hid hcomp, ← hoCat.lift_map_homMk φ ψ hid hcomp,
      ← hoCat.homMk_comp, hoCat.homMk_congr h1', hoCat.homMk_congr h2', ← ha, ← hb,
      i.inv_hom_id, hoCat.homMk_idHom]

end Composites

/-! ### The nerve of a category -/

section Nerve

variable (C : Type u) [Category.{v} C]

/-- In the nerve of a category `C`, viewed as a simplicial space with discrete levels, the
classes of arrows between two objects are the morphisms of `C` between them. -/
noncomputable def nerveClassEquiv (x y : (nerve C) _⦋0⦌) :
    ArrowClass (discreteSpace.obj (nerve C)) x y ≃ (nerveEquiv x ⟶ nerveEquiv y) where
  toFun := Quot.lift (fun a => nerve.homEquiv (discreteSpace.homObjEquiv (nerve C) x y a))
    (fun a b h => congrArg nerve.homEquiv ((discreteSpace.π₀_mk_eq_iff (nerve C) x y a b).1 h))
  invFun f := Quot.mk _ ((discreteSpace.homObjEquiv (nerve C) x y).symm (nerve.homEquiv.symm f))
  left_inv q := Quot.inductionOn q fun a => by
    simp
  right_inv f := by
    simp

/-- The class of the identity arrow of an object of the nerve is the identity morphism. -/
theorem nerveClassEquiv_idHom :
    RespectsIdentities (X := discreteSpace.obj (nerve C)) (fun x => nerveEquiv x)
      (fun x y => nerveClassEquiv C x y) := fun x =>
  (congrArg nerve.homEquiv (discreteSpace.homObjEquiv_idHom (nerve C) x)).trans
    (nerve.homEquiv_id x)

/-- Every composition witness of the nerve composes the morphisms of its two sides to the
morphism of its composite. -/
theorem nerveClassEquiv_comp :
    RespectsWitnesses (X := discreteSpace.obj (nerve C)) (fun x => nerveEquiv x)
      (fun x y => nerveClassEquiv C x y) := fun x y z t => by
  obtain ⟨c⟩ := (discreteSpace.exists_comp_iff (nerve C) x y z _ _ _).1 ⟨t, rfl, rfl, rfl⟩
  exact nerve.homEquiv_comp c

/-- In the nerve of a category any two composable classes of arrows are the two sides of a
composition witness. -/
theorem nerve_exists_comp : HasComposites (discreteSpace.obj (nerve C)) := fun x y z u v => by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  obtain ⟨b, rfl⟩ := Quot.exists_rep v
  obtain ⟨t, h₁, h₂, -⟩ := (discreteSpace.nerve_exists_comp_iff a b
    ((discreteSpace.nerveHomEquiv x z).symm
      (discreteSpace.nerveHomEquiv x y a ≫ discreteSpace.nerveHomEquiv y z b))).2
    (by rw [Equiv.apply_symm_apply])
  exact ⟨t, Quot.sound h₁, Quot.sound h₂⟩

/-- The functor from the homotopy category of the nerve of a category `C`, viewed as a
simplicial space with discrete levels, to `C`: an object of the nerve goes to the object of `C`
that it is, and the class of an arrow to the morphism of `C` that it is. -/
noncomputable def hoCat.ofNerve : hoCat (discreteSpace.obj (nerve C)) ⥤ C :=
  hoCat.lift (X := discreteSpace.obj (nerve C)) (fun x => nerveEquiv x)
    (fun x y => nerveClassEquiv C x y) (nerveClassEquiv_idHom C) (nerveClassEquiv_comp C)

/-- The homotopy category of the nerve of a category `C`, viewed as a simplicial space with
discrete levels, is `C`: the functor to `C` is bijective on objects, full and faithful, so it
is an equivalence of categories. -/
theorem hoCat.ofNerve_isEquivalence :
    (hoCat.ofNerve C).IsEquivalence ∧ Function.Bijective (hoCat.ofNerve C).obj := by
  obtain ⟨hfull, hfaithful⟩ := hoCat.lift_full_and_faithful (X := discreteSpace.obj (nerve C))
    (nerve_exists_comp C) (fun x => nerveEquiv x) (fun x y => nerveClassEquiv C x y)
    (nerveClassEquiv_idHom C) (nerveClassEquiv_comp C)
    (fun x y => (nerveClassEquiv C x y).bijective)
  have hbij : Function.Bijective (hoCat.ofNerve C).obj := by
    refine ⟨fun p q h => ?_, fun c => ⟨hoCat.mk (nerveEquiv.symm c), rfl⟩⟩
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    exact congrArg hoCat.mk (nerveEquiv.injective h)
  exact ⟨{ faithful := hfaithful, full := hfull, essSurj := ⟨fun c => by
    obtain ⟨p, rfl⟩ := hbij.2 c
    exact ⟨p, ⟨Iso.refl _⟩⟩⟩ }, hbij⟩

variable {C}

/-- The functor to `C` sends the object of the nerve given by an object of `C` to it. -/
theorem hoCat.ofNerve_obj_mk (x : C) :
    (hoCat.ofNerve C).obj (hoCat.mk (nerveEquiv.symm x)) = x :=
  rfl

/-- The functor to `C` sends the class of an arrow of the nerve to the morphism of `C` that the
arrow is. -/
theorem hoCat.ofNerve_map_homMk {x y : C}
    (a : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj) :
    (hoCat.ofNerve C).map (hoCat.homMk a) = discreteSpace.nerveHomEquiv x y a :=
  hoCat.lift_map_homMk (X := discreteSpace.obj (nerve C)) (fun x => nerveEquiv x)
    (fun x y => nerveClassEquiv C x y) (nerveClassEquiv_idHom C) (nerveClassEquiv_comp C) a

/-- The morphisms of the homotopy category of the nerve of `C` between two objects of `C` are
the morphisms of `C`: sending a morphism of `C` to the class of the arrow of the nerve that it
is, is a bijection. -/
theorem hoCat.nerve_homMk_bijective (x y : C) :
    Function.Bijective (fun f : x ⟶ y =>
      (hoCat.homMk ((discreteSpace.nerveHomEquiv x y).symm f) :
        hoCat.mk (X := discreteSpace.obj (nerve C)) (nerveEquiv.symm x) ⟶
          hoCat.mk (nerveEquiv.symm y))) := by
  have := (hoCat.ofNerve_isEquivalence C).1.faithful
  have := (hoCat.ofNerve_isEquivalence C).1.full
  refine ⟨fun f g h => ?_, fun φ => ?_⟩
  · have h' := congrArg (hoCat.ofNerve C).map h
    rw [hoCat.ofNerve_map_homMk, hoCat.ofNerve_map_homMk, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h'
    exact h'
  · exact ⟨(hoCat.ofNerve C).map φ, (hoCat.ofNerve C).map_injective
      ((hoCat.ofNerve_map_homMk _).trans (Equiv.apply_symm_apply _ _))⟩

/-- In the homotopy category of the nerve of `C` the identity of an object is the class of
the arrow that the identity morphism of `C` is. -/
theorem hoCat.nerve_homMk_id (x : C) :
    hoCat.homMk ((discreteSpace.nerveHomEquiv x x).symm (𝟙 x)) =
      𝟙 (hoCat.mk (X := discreteSpace.obj (nerve C)) (nerveEquiv.symm x)) := by
  have := (hoCat.ofNerve_isEquivalence C).1.faithful
  apply (hoCat.ofNerve C).map_injective
  rw [hoCat.ofNerve_map_homMk, Equiv.apply_symm_apply, CategoryTheory.Functor.map_id]
  rfl

/-- In the homotopy category of the nerve of `C` the classes of arrows compose as the
morphisms of `C` do, in the same order: the class of `f` followed by the class of `g` is the
class of `f ≫ g`. -/
theorem hoCat.nerve_homMk_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (hoCat.homMk ((discreteSpace.nerveHomEquiv x y).symm f) :
        hoCat.mk (X := discreteSpace.obj (nerve C)) (nerveEquiv.symm x) ⟶ _) ≫
      hoCat.homMk ((discreteSpace.nerveHomEquiv y z).symm g) =
      hoCat.homMk ((discreteSpace.nerveHomEquiv x z).symm (f ≫ g)) := by
  have := (hoCat.ofNerve_isEquivalence C).1.faithful
  apply (hoCat.ofNerve C).map_injective
  rw [CategoryTheory.Functor.map_comp, hoCat.ofNerve_map_homMk, hoCat.ofNerve_map_homMk,
    hoCat.ofNerve_map_homMk, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

/-- Endomorphisms that do not commute in `C` give classes of arrows that do not commute in
the homotopy category of the nerve: the order of composition is not lost. -/
theorem hoCat.nerve_homMk_comp_ne {x : C} {f g : x ⟶ x} (h : f ≫ g ≠ g ≫ f) :
    (hoCat.homMk ((discreteSpace.nerveHomEquiv x x).symm f) :
        hoCat.mk (X := discreteSpace.obj (nerve C)) (nerveEquiv.symm x) ⟶ _) ≫
      hoCat.homMk ((discreteSpace.nerveHomEquiv x x).symm g) ≠
      hoCat.homMk ((discreteSpace.nerveHomEquiv x x).symm g) ≫
        hoCat.homMk ((discreteSpace.nerveHomEquiv x x).symm f) := by
  rw [hoCat.nerve_homMk_comp, hoCat.nerve_homMk_comp]
  exact fun h' => h ((hoCat.nerve_homMk_bijective x x).1 h')

end Nerve

/-- The homotopy category of the nerve of the group of permutations of three letters, a
category with one object, has two endomorphisms that do not commute. -/
theorem hoCat.exists_comp_ne_comp :
    ∃ φ ψ : hoCat.mk (X := discreteSpace.obj (nerve (SingleObj (Equiv.Perm (Fin 3)))))
        (nerveEquiv.symm (SingleObj.star _)) ⟶ hoCat.mk (nerveEquiv.symm (SingleObj.star _)),
      φ ≫ ψ ≠ ψ ≫ φ :=
  ⟨_, _, hoCat.nerve_homMk_comp_ne (C := SingleObj (Equiv.Perm (Fin 3)))
    (x := SingleObj.star _)
    (f := show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from
      Equiv.swap (0 : Fin 3) 1)
    (g := show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from
      Equiv.swap (1 : Fin 3) 2)
    (fun h => absurd (show Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 from h) (by decide))⟩

/-- In the homotopy category of the nerve of the ordered set `Fin 2` there is a morphism from
`0` to `1` and none from `1` to `0`: arrows keep their direction. -/
theorem hoCat.nerve_fin_two :
    Nonempty (hoCat.mk (X := discreteSpace.obj (nerve (Fin 2))) (nerveEquiv.symm 0) ⟶
        hoCat.mk (nerveEquiv.symm 1)) ∧
      IsEmpty (hoCat.mk (X := discreteSpace.obj (nerve (Fin 2))) (nerveEquiv.symm 1) ⟶
        hoCat.mk (nerveEquiv.symm 0)) :=
  ⟨⟨hoCat.homMk ((discreteSpace.nerveHomEquiv (0 : Fin 2) 1).symm (homOfLE (Fin.zero_le 1)))⟩,
    ⟨fun φ => absurd (leOfHom ((hoCat.ofNerve (Fin 2)).map φ) : (1 : Fin 2) ≤ 0) (by decide)⟩⟩

/-- The homotopy category sees the spaces and not only their points. The two elements of the
ordered set `Fin 2` are joined by an edge of its nerve. In the homotopy category of the
constant simplicial space on the nerve they are isomorphic objects; in the homotopy category of
the nerve with discrete levels, the category `Fin 2` itself, they are not. -/
theorem hoCat.nerve_fin_two_iso (n : ℕ) :
    Nonempty (hoCat.mk (X := const (n + 1) (nerve (Fin 2))) (nerveEquiv.symm 0) ≅
        hoCat.mk (nerveEquiv.symm 1)) ∧
      IsEmpty (hoCat.mk (X := discreteSpace.obj (nerve (Fin 2))) (nerveEquiv.symm 0) ≅
        hoCat.mk (nerveEquiv.symm 1)) :=
  ⟨nonempty_hoCat_iso_of_isEquivalentObj (isEquivalentObj_nerve_fin_two (n + 1)).1,
    ⟨fun i => hoCat.nerve_fin_two.2.false i.inv⟩⟩

/-! ### Simplicial sets -/

/-- For a simplicial set, taken as a simplicial space with discrete levels, the homotopy category
is Mathlib's, naturally in the simplicial set: vertices go to themselves and the classes of edges
to the classes of the same edges. -/
theorem hoCat.exists_hoFunctor_iso :
    ∃ e : SSet.hoFunctor.{u} ≅ Checks.HomotopyCategory.hoCatFunctor.{u}, ∀ N : SSet.{u},
      (∀ x : N _⦋0⦌, (e.hom.app N).toFunctor.obj
        (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj N) x) = hoCat.mk x) ∧
      ∀ (x y : N _⦋0⦌) (a : N.Edge x y),
        (e.hom.app N).toFunctor.map (SSet.Truncated.HomotopyCategory.homMk a.toTruncated) ≍
          hoCat.homMk ((discreteSpace.homObjEquiv N x y).symm a) :=
  ⟨Checks.HomotopyCategory.hoFunctorIso, fun N => ⟨fun _ => rfl, fun _ _ a =>
    heq_of_eq (Checks.HomotopyCategory.toHoCat_map_homMk N a)⟩⟩

/-! ### Simplicial spaces with discrete levels on a set -/

section DiscreteSet

variable (S : Type u)

/-- In the simplicial space all of whose levels are the discrete space on a set `S`, there is
an arrow from `x` to `y` only when `x = y`, and then there is only one. -/
theorem subsingleton_homSpace_discrete_and_nonempty_iff (x y : S) :
    Subsingleton ((discreteSpace.obj (discrete.obj S)).homSpace x y).Obj ∧
      (Nonempty ((discreteSpace.obj (discrete.obj S)).homSpace x y).Obj ↔ x = y) := by
  have hsub : Subsingleton ((discrete.obj S).Edge x y) :=
    ⟨fun e e' => SSet.Edge.ext (e.src_eq.trans e'.src_eq.symm)⟩
  refine ⟨(discreteSpace.homObjEquiv (discrete.obj S) x y).subsingleton, ⟨?_, ?_⟩⟩
  · rintro ⟨a⟩
    exact ((discreteSpace.homObjEquiv (discrete.obj S) x y a).src_eq.symm.trans
      (discreteSpace.homObjEquiv (discrete.obj S) x y a).tgt_eq)
  · rintro rfl
    exact ⟨(discreteSpace.obj (discrete.obj S)).idHom x⟩

/-- The functor from the homotopy category of the simplicial space with all levels the discrete
space on a set `S` to the discrete category on `S`: an object goes to the element of `S` that it
is. -/
noncomputable def hoCat.toDiscrete : hoCat (discreteSpace.obj (discrete.obj S)) ⥤ Discrete S :=
  hoCat.lift (X := discreteSpace.obj (discrete.obj S)) (fun x => Discrete.mk x)
    (fun x y q => Discrete.eqToHom (by
      obtain ⟨a, -⟩ := Quot.exists_rep q
      exact (subsingleton_homSpace_discrete_and_nonempty_iff S x y).2.1 ⟨a⟩))
    (fun _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _)

/-- The homotopy category of the simplicial space with all levels the discrete space on a set
`S` is the discrete category on `S`: the functor to it is an equivalence and is bijective on
objects. -/
theorem hoCat.toDiscrete_isEquivalence :
    (hoCat.toDiscrete S).IsEquivalence ∧ Function.Bijective (hoCat.toDiscrete S).obj := by
  have hsub : ∀ x y : S, Subsingleton
      (Quot (IsEquivalentObj ((discreteSpace.obj (discrete.obj S)).homSpace x y))) := fun x y =>
    ⟨fun q q' => by
      obtain ⟨a, rfl⟩ := Quot.exists_rep q
      obtain ⟨b, rfl⟩ := Quot.exists_rep q'
      rw [(subsingleton_homSpace_discrete_and_nonempty_iff S x y).1.elim a b]⟩
  obtain ⟨hfull, hfaithful⟩ := hoCat.lift_full_and_faithful
    (X := discreteSpace.obj (discrete.obj S))
    (fun x y z u v => by
      obtain ⟨a, rfl⟩ := Quot.exists_rep u
      obtain ⟨b, rfl⟩ := Quot.exists_rep v
      obtain rfl := (subsingleton_homSpace_discrete_and_nonempty_iff S x y).2.1 ⟨a⟩
      obtain rfl := (subsingleton_homSpace_discrete_and_nonempty_iff S x z).2.1 ⟨b⟩
      exact ⟨(discreteSpace.obj (discrete.obj S)).idComp x, (hsub x x).elim _ _,
        (hsub x x).elim _ _⟩)
    (fun x => Discrete.mk x)
    (fun x y q => Discrete.eqToHom (by
      obtain ⟨a, -⟩ := Quot.exists_rep q
      exact (subsingleton_homSpace_discrete_and_nonempty_iff S x y).2.1 ⟨a⟩))
    (fun _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _)
    (fun x y => ⟨fun _ _ _ => (hsub x y).elim _ _, fun f => by
      obtain rfl : x = y := Discrete.eq_of_hom f
      exact ⟨Quot.mk _ ((discreteSpace.obj (discrete.obj S)).idHom x), Subsingleton.elim _ _⟩⟩)
  have hbij : Function.Bijective (hoCat.toDiscrete S).obj := by
    refine ⟨fun p q h => ?_, fun c => ⟨hoCat.mk c.as, rfl⟩⟩
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    exact congrArg hoCat.mk (congrArg Discrete.as h)
  exact ⟨{ faithful := hfaithful, full := hfull, essSurj := ⟨fun c => by
    obtain ⟨p, rfl⟩ := hbij.2 c
    exact ⟨p, ⟨Iso.refl _⟩⟩⟩ }, hbij⟩

/-- In the homotopy category of the simplicial space with all levels the discrete space on a
set, there is at most one morphism between two objects, and objects joined by a morphism are
equal. -/
theorem hoCat.subsingleton_hom_discrete_and_eq
    (p q : hoCat (discreteSpace.obj (discrete.obj S))) :
    Subsingleton (p ⟶ q) ∧ ((p ⟶ q) → p = q) := by
  obtain ⟨he, hbij⟩ := hoCat.toDiscrete_isEquivalence S
  have := he.faithful
  exact ⟨⟨fun f g => (hoCat.toDiscrete S).map_injective (Subsingleton.elim _ _)⟩,
    fun f => hbij.1 (Discrete.ext (Discrete.eq_of_hom ((hoCat.toDiscrete S).map f)))⟩

end DiscreteSet

/-! ### Two directions -/

section TwoDirections

/-- Every arrow of the 2-uple simplicial space of tuples of simplices of a simplicial set `N`
lies over an edge of `N` between the same vertices. -/
theorem chaoticNerve_nonempty_edge {N : SSet.{u}} {x y : N _⦋0⦌}
    (a : ((chaoticNerve.obj N).homSpace (chaoticNerve.vertex N x)
      (chaoticNerve.vertex N y)).Obj) : Nonempty (N.Edge x y) :=
  ⟨(nerveEquiv (objMap (inv (chaoticNerve.homComparison N x y)) a)).as⟩

variable (C : Type u) [Category.{v} C]

/-- In the 2-uple simplicial space of tuples of simplices of the nerve of a category any two
composable classes of arrows are the two sides of a composition witness. -/
theorem chaoticNerve_exists_comp : HasComposites (chaoticNerve.obj (nerve C)) := by
  have hs : ∀ x : (chaoticNerve.obj (nerve C)).Obj,
      ∃ e : C, chaoticNerve.vertex _ (nerveEquiv.symm e) = x := fun x =>
    ⟨nerveEquiv (chaoticNerve.objVertex _ x),
      (congrArg (chaoticNerve.vertex _) (Equiv.symm_apply_apply nerveEquiv _)).trans
        (chaoticNerve.vertex_objVertex _ x)⟩
  intro x y z u v
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  obtain ⟨z, rfl⟩ := hs z
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  obtain ⟨b, rfl⟩ := Quot.exists_rep v
  obtain ⟨e₁⟩ := chaoticNerve_nonempty_edge a
  obtain ⟨e₂⟩ := chaoticNerve_nonempty_edge b
  obtain ⟨t⟩ := (chaoticNerve.nonempty_compSpace_obj_iff (nerve C) _ _ _).2
    ((nerve_exists_triangle_iff x y z).2 ⟨⟨nerve.homEquiv e₁⟩, ⟨nerve.homEquiv e₂⟩⟩)
  exact ⟨t, Quot.sound (isEquivalentObj_homSpace_chaoticNerve _ _ _ _ _),
    Quot.sound (isEquivalentObj_homSpace_chaoticNerve _ _ _ _ _)⟩

/-- The homotopy category of a 2-fold Segal space. Let `C` be a category and take the 2-uple
simplicial space of tuples of simplices of its nerve: the double nerve of the 2-category with
the objects and morphisms of `C` and exactly one 2-morphism between any two parallel morphisms.
It is a 2-fold Segal space. In its homotopy category any two parallel morphisms are equal,
since arrows are taken up to equivalence in the second direction, and there is a morphism from
`x` to `y` exactly when `C` has one, since arrows run in the first direction. -/
theorem hoCat.chaoticNerve_hom :
    IsNFoldSegal (chaoticNerve.obj (nerve C)) ∧
      ∀ x y : C,
        Subsingleton (hoCat.mk (X := chaoticNerve.obj (nerve C))
            (chaoticNerve.vertex _ (nerveEquiv.symm x)) ⟶
              hoCat.mk (chaoticNerve.vertex _ (nerveEquiv.symm y))) ∧
          (Nonempty (hoCat.mk (X := chaoticNerve.obj (nerve C))
            (chaoticNerve.vertex _ (nerveEquiv.symm x)) ⟶
              hoCat.mk (chaoticNerve.vertex _ (nerveEquiv.symm y))) ↔ Nonempty (x ⟶ y)) := by
  refine ⟨chaoticNerve.isNFoldSegal (nerve C), fun x y => ⟨⟨fun f g => ?_⟩, ⟨?_, ?_⟩⟩⟩
  · obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk (chaoticNerve_exists_comp C) f
    obtain ⟨b, rfl⟩ := hoCat.exists_eq_homMk (chaoticNerve_exists_comp C) g
    exact hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_homSpace_chaoticNerve _ _ _ a b)
  · rintro ⟨f⟩
    obtain ⟨a, -⟩ := hoCat.exists_eq_homMk (chaoticNerve_exists_comp C) f
    obtain ⟨e⟩ := chaoticNerve_nonempty_edge a
    exact ⟨nerve.homEquiv e⟩
  · rintro ⟨f⟩
    exact ⟨hoCat.homMk (objMap (chaoticNerve.homComparison (nerve C) (nerveEquiv.symm x)
      (nerveEquiv.symm y)) (nerveEquiv.symm (Codiscrete.mk (nerve.edgeMk f))))⟩

end TwoDirections

/-- In the homotopy category of the 2-uple simplicial space of tuples of simplices of the nerve
of the ordered set `Fin 2` there is a morphism from `0` to `1` and none from `1` to `0`: the
arrows are those of the first direction. -/
theorem hoCat.chaoticNerve_fin_two :
    Nonempty (hoCat.mk (X := chaoticNerve.obj (nerve (Fin 2)))
        (chaoticNerve.vertex _ (nerveEquiv.symm 0)) ⟶
          hoCat.mk (chaoticNerve.vertex _ (nerveEquiv.symm 1))) ∧
      IsEmpty (hoCat.mk (X := chaoticNerve.obj (nerve (Fin 2)))
        (chaoticNerve.vertex _ (nerveEquiv.symm 1)) ⟶
          hoCat.mk (chaoticNerve.vertex _ (nerveEquiv.symm 0))) :=
  ⟨((hoCat.chaoticNerve_hom (Fin 2)).2 0 1).2.2 ⟨homOfLE (Fin.zero_le 1)⟩,
    ⟨fun φ => absurd (leOfHom (((hoCat.chaoticNerve_hom (Fin 2)).2 1 0).2.1 ⟨φ⟩).some :
      (1 : Fin 2) ≤ 0) (by decide)⟩⟩

/-! ### The functor induced by a map -/

section Map

variable {Y Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- The functor induced by a map sends an object to its image. -/
theorem hoCat.map_obj_mk (f : X ⟶ Y) (x : X.Obj) :
    (hoCat.map f).obj (hoCat.mk x) = hoCat.mk (objMap f x) :=
  rfl

/-- The functor induced by a map sends the class of an arrow to the class of its image. -/
theorem hoCat.map_map_homMk (f : X ⟶ Y) {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    (hoCat.map f).map (hoCat.homMk a) = hoCat.homMk (objMap (homSpaceMap f x y) a) :=
  have hs := (hoCat.exists_actsAs f).choose_spec
  eq_of_heq (((eqToHom_comp_heq ((hoCat.exists_actsAs f).choose.map (hoCat.homMk a) ≫
    eqToHom (hs.1 y)) (hs.1 x).symm).trans (comp_eqToHom_heq _ (hs.1 y))).trans
      (hs.2 x y a))

/-- The induced functor is the only functor that sends every object to its image and the class
of every arrow to the class of its image. -/
theorem hoCat.map_unique (f : X ⟶ Y) {F : hoCat X ⥤ hoCat Y}
    (hobj : ∀ x : X.Obj, F.obj (hoCat.mk x) = hoCat.mk (objMap f x))
    (hmap : ∀ (x y : X.Obj) (a : (X.homSpace x y).Obj),
      HEq (F.map (hoCat.homMk a)) (hoCat.homMk (objMap (homSpaceMap f x y) a))) :
    F = hoCat.map f :=
  hoCat.functor_ext hobj fun x y a =>
    (hmap x y a).trans (heq_of_eq (hoCat.map_map_homMk f a).symm)

/-- The functor induced by a map sends the classes of two arrows with equivalent images to the
same morphism. -/
theorem hoCat.map_map_homMk_eq_of_isEquivalentObj (f : X ⟶ Y) {x y : X.Obj}
    {a b : (X.homSpace x y).Obj}
    (h : IsEquivalentObj (Y.homSpace (objMap f x) (objMap f y)) (objMap (homSpaceMap f x y) a)
      (objMap (homSpaceMap f x y) b)) :
    (hoCat.map f).map (hoCat.homMk a) = (hoCat.map f).map (hoCat.homMk b) :=
  ((hoCat.map_map_homMk f a).trans (hoCat.homMk_eq_of_isEquivalentObj h)).trans
    (hoCat.map_map_homMk f b).symm

/-- The functor induced by the identity map is the identity functor. -/
theorem hoCat.map_id (X : NUpleSimplicialSpace.{u} (n + 1)) : hoCat.map (𝟙 X) = 𝟭 (hoCat X) := by
  refine hoCat.functor_ext (fun x => rfl) fun x y a => heq_of_eq ?_
  refine (hoCat.map_map_homMk (𝟙 X) a).trans ?_
  exact congrArg (fun φ : X.homSpace x y ⟶ X.homSpace x y => hoCat.homMk (objMap φ a))
    (homSpaceMap_id X x y)

/-- The functor induced by a composite of two maps is the composite of the induced
functors. -/
theorem hoCat.map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    hoCat.map (f ≫ g) = hoCat.map f ⋙ hoCat.map g := by
  refine hoCat.functor_ext (fun x => rfl) fun x y a => heq_of_eq ?_
  refine (hoCat.map_map_homMk (f ≫ g) a).trans ?_
  refine Eq.trans ?_ ((congrArg (hoCat.map g).map (hoCat.map_map_homMk f a)).trans
    (hoCat.map_map_homMk g _)).symm
  exact congrArg (fun φ : X.homSpace x y ⟶ Z.homSpace _ _ => hoCat.homMk (objMap φ a))
    (homSpaceMap_comp f g x y)

/-- The functor induced by an isomorphism is an isomorphism of categories: the functor induced
by the inverse map is inverse to it. -/
theorem hoCat.map_comp_map_inv (f : X ⟶ Y) [IsIso f] :
    hoCat.map f ⋙ hoCat.map (inv f) = 𝟭 (hoCat X) ∧
      hoCat.map (inv f) ⋙ hoCat.map f = 𝟭 (hoCat Y) := by
  rw [← hoCat.map_comp, ← hoCat.map_comp, IsIso.hom_inv_id, IsIso.inv_hom_id, hoCat.map_id,
    hoCat.map_id]
  exact ⟨rfl, rfl⟩

/-- On nerves, the functor induced by the map of nerves of a functor `F` is `F`: under the
identifications of the homotopy categories of the nerves with the categories, the two
agree. -/
theorem hoCat.map_nerveMap_comp_ofNerve {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) :
    hoCat.map (discreteSpace.map (nerveMap F)) ⋙ hoCat.ofNerve D = hoCat.ofNerve C ⋙ F := by
  refine hoCat.functor_ext (fun x => rfl) fun x y a => heq_of_eq ?_
  change (hoCat.ofNerve D).map ((hoCat.map (discreteSpace.map (nerveMap F))).map
    (hoCat.homMk a)) = F.map ((hoCat.ofNerve C).map (hoCat.homMk a))
  refine ((congrArg (hoCat.ofNerve D).map (hoCat.map_map_homMk _ a)).trans
    (hoCat.lift_map_homMk (X := discreteSpace.obj (nerve D)) (fun x => nerveEquiv x)
      (fun x y => nerveClassEquiv D x y) (nerveClassEquiv_idHom D) (nerveClassEquiv_comp D)
      _)).trans ?_
  refine Eq.trans ?_ (congrArg F.map
    (hoCat.lift_map_homMk (X := discreteSpace.obj (nerve C)) (fun x => nerveEquiv x)
      (fun x y => nerveClassEquiv C x y) (nerveClassEquiv_idHom C) (nerveClassEquiv_comp C)
      a)).symm
  exact (congrArg nerve.homEquiv
    (discreteSpace.homObjEquiv_homSpaceMap (N := nerve C) x y (nerveMap F) a)).trans
      (homEquiv_map_nerveMap F _)

/-- On nerves no functor is lost: two functors whose maps of nerves induce the same functor of
homotopy categories are equal. -/
theorem hoCat.map_nerveMap_injective {C D : Type u} [Category.{v} C] [Category.{v} D] :
    Function.Injective fun F : C ⥤ D => hoCat.map (discreteSpace.map (nerveMap F)) := by
  intro F G h
  have e : hoCat.ofNerve C ⋙ F = hoCat.ofNerve C ⋙ G :=
    (hoCat.map_nerveMap_comp_ofNerve F).symm.trans
      ((congrArg (· ⋙ hoCat.ofNerve D) h).trans (hoCat.map_nerveMap_comp_ofNerve G))
  refine CategoryTheory.Functor.ext (fun x => Functor.congr_obj e (hoCat.mk (nerveEquiv.symm x))) fun x y g => ?_
  have h' := Functor.congr_hom e (hoCat.homMk ((discreteSpace.nerveHomEquiv x y).symm g))
  rwa [Functor.comp_map, Functor.comp_map, hoCat.ofNerve_map_homMk, Equiv.apply_symm_apply] at h'

/-- A map of (n+1)-uple simplicial spaces, on the levels `(m, 0, …, 0)`. -/
abbrev zeroSliceHom (f : X ⟶ Y) : X.zeroSlice ⟶ Y.zeroSlice :=
  Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex n)))

/-- The degenerate image of an object on the levels `(m, 0, …, 0)` is carried to that of the
image of the object. -/
theorem zeroSliceHom_objZero (f : X ⟶ Y) (x : X.Obj) :
    ((zeroSliceHom f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) = Y.objZero (objMap f x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) (op ⦋0⦌)) x

/-- The functor induced by a map sends the morphism of an edge to the morphism of the image of
the edge: a vertex `e` of `X_{1, 0, …, 0}` from `x` to `y` gives, on the one hand, a morphism of
`hoCat X` and, on the other, the vertex `f e` of `Y_{1, 0, …, 0}` from `f x` to `f y`. -/
theorem hoCat.map_homOfEdge (f : X ⟶ Y) {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    (hoCat.map f).map (hoCat.homOfEdge e hs ht) =
      hoCat.homOfEdge (x := objMap f x) (y := objMap f y)
        (((zeroSliceHom f).app (op ⦋1⦌)).app (op ⦋0⦌) e)
        ((edgeSource_map (zeroSliceHom f) e).trans
          ((congrArg _ hs).trans (zeroSliceHom_objZero f x)))
        ((edgeTarget_map (zeroSliceHom f) e).trans
          ((congrArg _ ht).trans (zeroSliceHom_objZero f y))) := by
  refine (hoCat.map_map_homMk f _).trans
    (congrArg (fun t => hoCat.homMk (x := objMap f x) (y := objMap f y) t) ?_)
  dsimp only [objMap, homSpaceMap, hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

/-- The functor induced by the map of nerves of a functor `F` sends the class of the arrow that
a morphism `g` is to the class of the arrow that `F.map g` is. -/
theorem hoCat.map_nerveMap_homMk {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {x y : C} (g : x ⟶ y) :
    (hoCat.ofNerve D).map ((hoCat.map (discreteSpace.map (nerveMap F))).map
      (hoCat.homMk ((discreteSpace.nerveHomEquiv x y).symm g))) = F.map g := by
  have h := Functor.congr_hom (hoCat.map_nerveMap_comp_ofNerve F)
    (hoCat.homMk ((discreteSpace.nerveHomEquiv x y).symm g))
  refine h.trans ((Category.id_comp _).trans ((Category.comp_id _).trans (congrArg F.map ?_)))
  exact (hoCat.ofNerve_map_homMk _).trans (Equiv.apply_symm_apply _ _)

/-- The homotopy categories of nerves detect a functor that is not faithful: if `F` identifies
two different parallel morphisms, so does the functor that its map of nerves induces, on two
different morphisms of the homotopy category. -/
theorem hoCat.map_nerveMap_not_faithful {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) {x y : C} {g g' : x ⟶ y} (hne : g ≠ g') (hF : F.map g = F.map g') :
    ¬ (hoCat.map (discreteSpace.map (nerveMap F))).Faithful := by
  intro h
  refine hne ((hoCat.nerve_homMk_bijective x y).1 ?_)
  have := (hoCat.ofNerve_isEquivalence D).1.faithful
  exact (hoCat.map (discreteSpace.map (nerveMap F))).map_injective ((hoCat.ofNerve D).map_injective
    ((hoCat.map_nerveMap_homMk F g).trans (hF.trans (hoCat.map_nerveMap_homMk F g').symm)))

/-- The homotopy categories of nerves detect a functor that is not full: if a morphism from
`F x` to `F y` is the image of no morphism from `x` to `y`, the functor that the map of nerves of
`F` induces is not full. -/
theorem hoCat.map_nerveMap_not_full {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) {x y : C} {d : F.obj x ⟶ F.obj y} (hd : ∀ g : x ⟶ y, F.map g ≠ d) :
    ¬ (hoCat.map (discreteSpace.map (nerveMap F))).Full := by
  intro h
  obtain ⟨φ, hφ⟩ := (hoCat.ofNerve_isEquivalence D).1.full.map_surjective
    (X := (hoCat.map (discreteSpace.map (nerveMap F))).obj (hoCat.mk (nerveEquiv.symm x)))
    (Y := (hoCat.map (discreteSpace.map (nerveMap F))).obj (hoCat.mk (nerveEquiv.symm y))) d
  obtain ⟨ψ, rfl⟩ := (hoCat.map (discreteSpace.map (nerveMap F))).map_surjective φ
  obtain ⟨g, rfl⟩ := (hoCat.nerve_homMk_bijective x y).2 ψ
  exact hd g ((hoCat.map_nerveMap_homMk F g).symm.trans hφ)

/-- Two values: the homomorphism of the monoid of natural numbers to the trivial monoid induces a
functor of homotopy categories that is not faithful, and the doubling homomorphism of the monoid
of natural numbers induces one that is not full. -/
theorem hoCat.map_nerveMap_singleObj_nat :
    ¬ (hoCat.map (discreteSpace.map (nerveMap
        ((1 : Multiplicative ℕ →* Unit).toFunctor)))).Faithful ∧
      ¬ (hoCat.map (discreteSpace.map (nerveMap
        ((powMonoidHom 2 : Multiplicative ℕ →* Multiplicative ℕ).toFunctor)))).Full := by
  refine ⟨hoCat.map_nerveMap_not_faithful _
    (x := SingleObj.star _) (y := SingleObj.star _) (g := Multiplicative.ofAdd (0 : ℕ))
    (g' := Multiplicative.ofAdd 1) ?_ rfl, hoCat.map_nerveMap_not_full _
    (x := SingleObj.star _) (y := SingleObj.star _) (d := Multiplicative.ofAdd (1 : ℕ)) ?_⟩
  · exact fun h => absurd (congrArg Multiplicative.toAdd h) Nat.zero_ne_one
  · intro g hg
    have h2 : 2 * Multiplicative.toAdd g = 1 := congrArg Multiplicative.toAdd hg
    omega

/-- The induced functor depends on more than the action on objects: the identity and the doubling
homomorphism of the monoid of natural numbers both fix the one object, and induce different
functors. -/
theorem hoCat.map_nerveMap_ne :
    hoCat.map (discreteSpace.map (nerveMap
        ((MonoidHom.id (Multiplicative ℕ)).toFunctor))) ≠
      hoCat.map (discreteSpace.map (nerveMap
        ((powMonoidHom 2 : Multiplicative ℕ →* Multiplicative ℕ).toFunctor))) := by
  intro h
  have e : discreteSpace.map (nerveMap ((MonoidHom.id (Multiplicative ℕ)).toFunctor)) = 𝟙 _ :=
    discreteSpace.map_id _
  have hfull : (hoCat.map (discreteSpace.map (nerveMap
      ((MonoidHom.id (Multiplicative ℕ)).toFunctor)))).Full := by
    rw [e, hoCat.map_id]
    infer_instance
  exact hoCat.map_nerveMap_singleObj_nat.2 (h ▸ hfull)

/-- In two directions too the induced functor follows the map on objects: for the 2-fold Segal
spaces of tuples of simplices of nerves it sends the object given by `c` to the one given by
`F c`. -/
theorem hoCat.map_chaoticNerve_vertex {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (c : C) :
    (hoCat.map (chaoticNerve.map (nerveMap F))).obj
        (hoCat.mk (chaoticNerve.vertex _ (nerveEquiv.symm c))) =
      hoCat.mk (chaoticNerve.vertex _ (nerveEquiv.symm (F.obj c))) := by
  refine (hoCat.map_obj_mk _ _).trans ((congrArg hoCat.mk (chaoticNerve.objMap_vertex _ _)).trans ?_)
  exact congrArg (fun v => hoCat.mk (chaoticNerve.vertex _ v)) (nerveMap_app_mk₀ _ _)

end Map

/-! ### Segal spaces -/

section Segal

/-- Two arrows in the same path component of the level `(0, …, 0)` of the space of arrows have
the same class up to equivalence: arrows joined by an edge are equivalent. For an (n+1)-uple
simplicial space `X` the simplicial space `X.zeroSlice` has the levels `X_{m, 0, …, 0}`, and
its spaces of arrows are the levels `(0, …, 0)` of the spaces of arrows of `X`. -/
theorem arrowClass_eq_of_π₀_mk_eq {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) {x y : X.Obj}
    {a b : (X.homSpace x y).Obj}
    (h : (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) =
      SSet.π₀.mk b) :
    (Quot.mk _ a : ArrowClass X x y) = Quot.mk _ b :=
  congrArg (SSet.π₀.lift (fun c : (X.homSpace x y).Obj => (Quot.mk _ c : ArrowClass X x y))
    (fun _ _ e => Quot.sound (isEquivalentObj_of_edge (X.homSpace x y) e))) h

/-- Composition in the homotopy category is the composition relation of simplicial spaces. For
arrows `a`, `b` and `c` of an (n+1)-uple simplicial space `X`, if the path component of `c` is a
composite of the path components of `a` and `b` in the sense of `IsComposite`, in the simplicial
space of the levels `X_{m, 0, …, 0}`, then the morphism given by `c` is the composite of the
morphisms given by `a` and `b`. -/
theorem hoCat.homMk_comp_of_isComposite {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))
    {x y z : X.Obj} (a : (X.homSpace x y).Obj)
    (b : (X.homSpace y z).Obj) (c : (X.homSpace x z).Obj)
    (h : IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
      (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c)) :
    hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c := by
  obtain ⟨t, h1, h2, h3⟩ := h
  have e1 : (Quot.mk _ (objMap (X.compFirst x y z) t) : ArrowClass X x y) = Quot.mk _ a :=
    arrowClass_eq_of_π₀_mk_eq X h1
  have e2 : (Quot.mk _ (objMap (X.compSecond x y z) t) : ArrowClass X y z) = Quot.mk _ b :=
    arrowClass_eq_of_π₀_mk_eq X h2
  have e3 : (Quot.mk _ (objMap (X.compComposite x y z) t) : ArrowClass X x z) = Quot.mk _ c :=
    arrowClass_eq_of_π₀_mk_eq X h3
  have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) t
  rw [hoCat.homMk_congr e1, hoCat.homMk_congr e2, hoCat.homMk_congr e3] at k
  exact k

/-- In an (n+1)-uple simplicial space whose levels `X_{m, 0, …, 0}` form a Segal space, as in
an (n+1)-fold Segal space, any two composable classes of arrows are the two sides of a
composition witness. -/
theorem hasComposites_of_isSegalSpace {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))
    (h : IsSegalSpace X.zeroSlice) : HasComposites X := fun x y z u v => by
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  obtain ⟨b, rfl⟩ := Quot.exists_rep v
  obtain ⟨w, ⟨t, h1, h2, -⟩, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice h
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
  exact ⟨t, arrowClass_eq_of_π₀_mk_eq X h1, arrowClass_eq_of_π₀_mk_eq X h2⟩

/-- In an (n+1)-uple simplicial space whose levels `X_{m, 0, …, 0}` form a Segal space, as in
an (n+1)-fold Segal space, every morphism of the homotopy category is the class of an arrow:
any two composable classes of arrows have a composite, so that a composite of classes of arrows
is again the class of an arrow. -/
theorem hoCat.exists_eq_homMk_of_isSegalSpace {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))
    (h : IsSegalSpace X.zeroSlice) {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) :
    ∃ a : (X.homSpace x y).Obj, f = hoCat.homMk a :=
  hoCat.exists_eq_homMk (hasComposites_of_isSegalSpace X h) f

variable (X : NUpleSimplicialSpace.{u} 1)

/-- The composite of two classes of arrows of a Segal space: the class that the
Segal condition gives. -/
noncomputable def segalComp (h : IsSegalSpace X.zeroSlice) {x y z : X.Obj}
    (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)))
    (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z))) :
    SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero z)) :=
  Classical.choose (existsUnique_isComposite_of_isSegalSpace X.zeroSlice h u v).exists

/-- The class given by the Segal condition is a composite. -/
theorem isComposite_segalComp (h : IsSegalSpace X.zeroSlice) {x y z : X.Obj}
    (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)))
    (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z))) :
    IsComposite X.zeroSlice u v (segalComp X h u v) :=
  Classical.choose_spec (existsUnique_isComposite_of_isSegalSpace X.zeroSlice h u v).exists

/-- Every composite of two classes of arrows of a Segal space is the class
given by the Segal condition. -/
theorem eq_segalComp_of_isComposite (h : IsSegalSpace X.zeroSlice) {x y z : X.Obj}
    {u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))}
    {v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z))}
    {w : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero z))}
    (hw : IsComposite X.zeroSlice u v w) : w = segalComp X h u v :=
  (existsUnique_isComposite_of_isSegalSpace X.zeroSlice h u v).unique hw
    (isComposite_segalComp X h u v)

/-- A class of arrows up to equivalence, as a path component of the space of arrows. -/
noncomputable def classπ₀ {x y : X.Obj} (q : Quot (IsEquivalentObj (X.homSpace x y))) :
    SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) :=
  Quot.lift (fun a => SSet.π₀.mk a) (fun _ _ hab => hab) q

/-- Composition with a class of arrows from `y` to `z`, as a map from the classes of arrows
from `x₀` to `y` to the classes of arrows from `x₀` to `z`. -/
noncomputable def segalActionMap (h : IsSegalSpace X.zeroSlice) (x₀ y z : X.Obj)
    (q : Quot (IsEquivalentObj (X.homSpace y z))) :
    SSet.π₀ (mapSpace X.zeroSlice (X.objZero x₀) (X.objZero y)) ⟶
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero x₀) (X.objZero z)) :=
  ↾(fun w => segalComp X h w (classπ₀ X q))

/-- The homotopy category of a Segal space acts on the classes of arrows out of
a fixed object `x₀`: an object `y` goes to the set of classes of arrows from `x₀` to `y`, and
the class of an arrow from `y` to `z` acts by composition. The identity arrows act trivially
and composition witnesses act compatibly because composition of classes is unital and
associative. -/
noncomputable def segalAction (h : IsSegalSpace X.zeroSlice) (x₀ : X.Obj) : hoCat X ⥤ Type u :=
  hoCat.lift (fun y => SSet.π₀ (mapSpace X.zeroSlice (X.objZero x₀) (X.objZero y)))
    (segalActionMap X h x₀)
    (fun y => by
      refine ConcreteCategory.hom_ext _ _ fun w => ?_
      have hw := isComposite_idPoint_right X.zeroSlice (h.1 0) w
      rw [← idHom_eq_idPoint] at hw
      exact (eq_segalComp_of_isComposite X h hw).symm)
    (fun x y z t => by
      refine ConcreteCategory.hom_ext _ _ fun w => ?_
      exact eq_segalComp_of_isComposite X h
        (isComposite_assoc_of_isSegalSpace X.zeroSlice h
          (isComposite_segalComp X h w _) (isComposite_segalComp X h _ _)
          ⟨t, rfl, rfl, rfl⟩))

/-- The class of an arrow acts on the classes of arrows out of `x₀` by composition. -/
theorem segalAction_map_homMk (h : IsSegalSpace X.zeroSlice) (x₀ : X.Obj) {y z : X.Obj}
    (a : (X.homSpace y z).Obj) :
    (segalAction X h x₀).map (hoCat.homMk a) = segalActionMap X h x₀ y z (Quot.mk _ a) :=
  hoCat.lift_map_homMk _ (segalActionMap X h x₀) _ _ a

/-- In a Segal space two arrows give the same morphism of the homotopy category
exactly when they lie in the same path component of the space of arrows. With
`hoCat.exists_eq_homMk_of_isSegalSpace` this says that the morphisms of the homotopy category
from `x` to `y` are the path components of the space of arrows from `x` to `y`, as in the
definition of the homotopy category of a Segal space. -/
theorem hoCat.homMk_eq_iff_of_isSegalSpace (h : IsSegalSpace X.zeroSlice) {x y : X.Obj}
    (a b : (X.homSpace x y).Obj) :
    hoCat.homMk a = hoCat.homMk b ↔
      (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) =
        SSet.π₀.mk b := by
  refine ⟨fun hab => ?_, fun hab => hoCat.homMk_congr (Quot.sound hab)⟩
  have key : ∀ c : (X.homSpace x y).Obj,
      segalActionMap X h x x y (Quot.mk _ c)
        (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))) =
          (SSet.π₀.mk c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) := fun c =>
    (eq_segalComp_of_isComposite X h
      (isComposite_idPoint_left X.zeroSlice (h.1 0) (SSet.π₀.mk c))).symm
  have hab' : segalActionMap X h x x y (Quot.mk _ a) =
      segalActionMap X h x x y (Quot.mk _ b) :=
    (segalAction_map_homMk X h x a).symm.trans
      ((congrArg (segalAction X h x).map hab).trans (segalAction_map_homMk X h x b))
  exact (key a).symm.trans ((types_congr_hom hab' _).trans (key b))

/-- In a Segal space the composition of the homotopy category is the
composition of classes of arrows that the Segal condition gives: the morphism given by `c` is
the composite of the morphisms given by `a` and `b` exactly when the class of `c` is a
composite of the classes of `a` and `b`. -/
theorem hoCat.homMk_comp_eq_iff_isComposite (h : IsSegalSpace X.zeroSlice) {x y z : X.Obj}
    (a : (X.homSpace x y).Obj)
    (b : (X.homSpace y z).Obj) (c : (X.homSpace x z).Obj) :
    hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c ↔
      IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
        (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c) := by
  refine ⟨fun hc => ?_, hoCat.homMk_comp_of_isComposite X a b c⟩
  obtain ⟨w, hw, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice h
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
  obtain ⟨c', rfl⟩ := SSet.π₀.mk_surjective w
  have hc' := hoCat.homMk_comp_of_isComposite X a b c' hw
  exact (hoCat.homMk_eq_iff_of_isSegalSpace X h c' c).1 (hc'.symm.trans hc) ▸ hw

end Segal

/-! ### Fold Segal spaces -/

section FoldSegal

variable (hX : IsNFoldSegal X)

/-- The composite of two classes of arrows of an (n+1)-fold Segal space: the class of the
composite arrow of a witness with sides in the two classes. It does not depend on the witness
(`classComp_eq`). -/
noncomputable def classComp {x y z : X.Obj} (u : ArrowClass X x y) (v : ArrowClass X y z) :
    ArrowClass X x z :=
  Quot.mk _ (objMap (X.compComposite x y z)
    (hasComposites_of_isSegalSpace X hX.isSegalSpace_zeroSlice x y z u v).choose)

/-- The composite of the classes of the two sides of any composition witness is the class of
its composite arrow. -/
theorem classComp_eq {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    classComp hX (Quot.mk _ (objMap (X.compFirst x y z) t))
        (Quot.mk _ (objMap (X.compSecond x y z) t)) =
      Quot.mk _ (objMap (X.compComposite x y z) t) :=
  quot_mk_compComposite_eq_of (isEquivalentObj_trans_and_of_map n).1
    (isEquivalentObj_trans_and_of_map n).2 hX _ t
    (hasComposites_of_isSegalSpace X hX.isSegalSpace_zeroSlice x y z _ _).choose_spec.1
    (hasComposites_of_isSegalSpace X hX.isSegalSpace_zeroSlice x y z _ _).choose_spec.2

/-- The class of an identity arrow is a left unit for the composite of classes. -/
theorem classComp_idHom_left {x y : X.Obj} (v : ArrowClass X x y) :
    classComp hX (Quot.mk _ (X.idHom x)) v = v := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep v
  obtain ⟨t, e₁, e₂, e₃⟩ := exists_compSpace_idHom_left hX a
  rw [← quot_mk_homSpace_eq_of_π₀_mk_eq hX e₁, ← quot_mk_homSpace_eq_of_π₀_mk_eq hX e₂,
    classComp_eq, quot_mk_homSpace_eq_of_π₀_mk_eq hX e₃, quot_mk_homSpace_eq_of_π₀_mk_eq hX e₂]

/-- The class of an identity arrow is a right unit for the composite of classes. -/
theorem classComp_idHom_right {x y : X.Obj} (u : ArrowClass X x y) :
    classComp hX u (Quot.mk _ (X.idHom y)) = u := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  have h := isComposite_idPoint_right X.zeroSlice (hX.isSegalSpace_zeroSlice.1 0)
    (x := X.objZero x) (y := X.objZero y) (SSet.π₀.mk a)
  rw [← idHom_eq_idPoint] at h
  obtain ⟨t, e₁, e₂, e₃⟩ : ∃ t : (X.compSpace x y y).Obj,
      (SSet.π₀.mk (objMap (X.compFirst x y y) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) = SSet.π₀.mk a ∧
      (SSet.π₀.mk (objMap (X.compSecond x y y) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero y))) = SSet.π₀.mk (X.idHom y) ∧
      (SSet.π₀.mk (objMap (X.compComposite x y y) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) = SSet.π₀.mk a := h
  rw [← quot_mk_homSpace_eq_of_π₀_mk_eq hX e₁, ← quot_mk_homSpace_eq_of_π₀_mk_eq hX e₂,
    classComp_eq, quot_mk_homSpace_eq_of_π₀_mk_eq hX e₃, quot_mk_homSpace_eq_of_π₀_mk_eq hX e₁]

/-- Composing a class with the two sides of a witness, one after the other, is composing it with
the composite of the witness. -/
theorem classComp_assoc {o x y z : X.Obj} (u : ArrowClass X o x)
    (t : (X.compSpace x y z).Obj) :
    classComp hX (classComp hX u (Quot.mk _ (objMap (X.compFirst x y z) t)))
        (Quot.mk _ (objMap (X.compSecond x y z) t)) =
      classComp hX u (Quot.mk _ (objMap (X.compComposite x y z) t)) := by
  have hs := fun {p q : X.Obj} {a b : (X.homSpace p q).Obj} =>
    quot_mk_homSpace_eq_of_π₀_mk_eq hX (x := p) (y := q) (p := a) (q := b)
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  obtain ⟨tP, p₁, p₂⟩ := exists_compSpace_π₀_mk_eq hX a (objMap (X.compFirst x y z) t)
  obtain ⟨tQ, q₁, q₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite o x y) tP)
    (objMap (X.compSecond x y z) t)
  obtain ⟨tS, s₁, s₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compFirst o x y) tP)
    (objMap (X.compComposite x y z) t)
  have h := π₀_mk_compComposite_assoc hX tP tQ t tS q₁ p₂ q₂ s₁ s₂
  rw [← hs p₁, ← hs p₂, classComp_eq, ← hs q₁, ← hs q₂, classComp_eq, ← hs s₁, ← hs s₂,
    classComp_eq, hs h]

/-- The homotopy category of an (n+1)-fold Segal space acts on the classes of arrows out of an
object `o` by composition. -/
noncomputable def classAction (o : X.Obj) : hoCat X ⥤ Type u :=
  hoCat.lift (fun p => ArrowClass X o p) (fun _ _ c => ↾(fun w => classComp hX w c))
    (fun _ => ConcreteCategory.hom_ext _ _ fun w => classComp_idHom_right hX w)
    (fun _ _ _ t => ConcreteCategory.hom_ext _ _ fun w => classComp_assoc hX w t)

include hX

/-- In an (n+1)-fold Segal space two arrows give the same morphism of the homotopy category
exactly when they are equivalent objects of the space of arrows, in the recursive sense. -/
theorem hoCat.homMk_eq_iff_of_isNFoldSegal {x y : X.Obj} (a b : (X.homSpace x y).Obj) :
    hoCat.homMk a = hoCat.homMk b ↔ IsEquivalentObj (X.homSpace x y) a b := by
  refine ⟨fun h => ?_, hoCat.homMk_eq_of_isEquivalentObj⟩
  have key : ∀ c : (X.homSpace x y).Obj, (classAction hX x).map (hoCat.homMk c) =
      ↾(fun w => classComp hX w (Quot.mk _ c)) := fun c =>
    hoCat.lift_map_homMk (X := X) (D := Type u) _ _ _ _ c
  have h' := types_congr_hom ((key a).symm.trans
    ((congrArg (classAction hX x).map h).trans (key b))) (Quot.mk _ (X.idHom x))
  exact ((equivalence_isEquivalentObj (hX.homSpace x y)).quot_mk_eq_iff a b).1
    ((classComp_idHom_left hX _).symm.trans (h'.trans (classComp_idHom_left hX _)))

/-- The homotopy category of an (n+1)-fold Segal space is that of the source: its morphisms from
`x` to `y` are, bijectively, the classes of arrows from `x` to `y` up to equivalence, composed
by `classComp`. -/
theorem hoCat.classes_bijective_and_comp :
    (∀ x y : X.Obj, Function.Bijective (Quot.lift (fun a : (X.homSpace x y).Obj => hoCat.homMk a)
      fun _ _ h => hoCat.homMk_eq_of_isEquivalentObj h)) ∧
    ∀ {x y z : X.Obj} (a : (X.homSpace x y).Obj) (b : (X.homSpace y z).Obj)
      (c : (X.homSpace x z).Obj), hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c ↔
        classComp hX (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ c := by
  refine ⟨fun x y => ⟨?_, fun f => ?_⟩, fun {x y z} a b c => ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quot.sound ((hoCat.homMk_eq_iff_of_isNFoldSegal hX a b).1 h)
  · obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hX.isSegalSpace_zeroSlice f
    exact ⟨Quot.mk _ a, rfl⟩
  · obtain ⟨t, h₁, h₂⟩ := hasComposites_of_isSegalSpace X hX.isSegalSpace_zeroSlice x y z
      (Quot.mk _ a) (Quot.mk _ b)
    rw [← hoCat.homMk_congr h₁, ← hoCat.homMk_congr h₂, hoCat.homMk_comp,
      hoCat.homMk_eq_iff_of_isNFoldSegal hX, ← h₁, ← h₂, classComp_eq,
      (equivalence_isEquivalentObj (hX.homSpace x z)).quot_mk_eq_iff]

omit hX in
/-- A Dwyer–Kan equivalence between (n+1)-fold Segal spaces induces an equivalence of homotopy
categories. -/
theorem hoCat.map_isEquivalence_of_isNFoldSegal {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (f : X ⟶ Y) (hf : IsDwyerKanEquivalence f) :
    (hoCat.map f).IsEquivalence := by
  have hbij : ∀ x y : X.Obj, Function.Bijective (Quot.map (objMap (homSpaceMap f x y))
      fun _ _ h => IsEquivalentObj.map (homSpaceMap f x y) h) := fun x y =>
    (hf.2 x y).bijective_quot_map (hX.homSpace x y) (hY.homSpace _ _)
  have : (hoCat.map f).EssSurj := ⟨fun q => by
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨x, hx⟩ := hf.1 y
    obtain ⟨i⟩ := nonempty_hoCat_iso_of_isEquivalentObj hx
    exact ⟨hoCat.mk x, ⟨i⟩⟩⟩
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hX.isSegalSpace_zeroSlice g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hX.isSegalSpace_zeroSlice g₂
    replace hg := (hoCat.map_map_homMk f a).symm.trans (hg.trans (hoCat.map_map_homMk f b))
    exact hoCat.homMk_congr ((hbij x y).1 (Quot.sound
      ((hoCat.homMk_eq_iff_of_isNFoldSegal hY _ _).1 hg)))
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace Y hY.isSegalSpace_zeroSlice φ
    obtain ⟨v, hv⟩ := (hbij x y).2 (Quot.mk _ c)
    obtain ⟨a, rfl⟩ := Quot.exists_rep v
    exact ⟨hoCat.homMk a, (hoCat.map_map_homMk f a).trans (hoCat.homMk_congr hv)⟩

end FoldSegal

/-! ### Parallel arrows joined by a 2-cell that is not invertible -/

section OrderedBar

variable (P : Type u) [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The ordered bar construction in two directions is a complete 2-fold Segal space when a sum
in `P` vanishes only with its terms. -/
theorem orderedBar_one_isCompleteNFoldSegal (hP : ∀ a b : P, a + b = 0 → a = 0) :
    IsCompleteNFoldSegal (orderedBar 1 P) :=
  ⟨orderedBar_isNFoldSegal P, fun k => orderedBar_kanComplex P k, fun i => by
    induction i using Fin.lastCases with
    | last => exact orderedBar_satisfiesCSS_last P
    | cast i =>
      exact fun x => orderedBar_slice_castSucc_isCompleteSegalSpace P hP i (zeroAfter i.castSucc x)⟩

/-- The identification of a one-entry multi-index that equals `⦋1⦌` with `⦋1⦌`. -/
abbrev toCube {m : Fin 1 → SimplexCategory} (e : m = fun _ => ⦋1⦌) :
    m ⟶ (fun _ => ⦋1⦌ : Fin 1 → SimplexCategory) :=
  fun i => eqToHom (congrFun e i)

/-- The first entry of the multi-index `(1, 0)` is `⦋1⦌`. -/
theorem initFunctor_cons_one :
    (initFunctor 1).obj ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)) = fun _ => ⦋1⦌ := by
  funext i
  fin_cases i
  rfl

/-- The edge of the ordered bar construction labelled by `a`: the arrow that `a` is. -/
noncomputable def orderedBarEdge (a : P) : ((orderedBar 1 P).zeroSlice _⦋1⦌) _⦋0⦌ :=
  (Functor.const (Fin 1)).obj
    ((barSet 1 P).map (toCube initFunctor_cons_one).op (barSet.ofCube P a))

omit [IsOrderedAddMonoid P] in
/-- Different labels give different edges. -/
theorem orderedBarEdge_injective : Function.Injective (orderedBarEdge P) := by
  intro a b h
  have h' := congrArg (fun c : ComposableArrows ((barSet 1 P).obj (op ((initFunctor 1).obj ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))) 0 => c.obj 0) h
  have inj : ∀ {m : Fin 1 → SimplexCategory} (e : m = fun _ => ⦋1⦌),
      Function.Injective ((barSet 1 P).map (toCube e).op) := by
    rintro m rfl x y hxy
    have h1 : (toCube (rfl : (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) = fun _ => ⦋1⦌)).op = 𝟙 _ := rfl
    rw [h1, CategoryTheory.Functor.map_id] at hxy
    exact hxy
  exact (barSet.cubeEquiv (k := 1) P).symm.injective (inj _ h')

omit [IsOrderedAddMonoid P] in
/-- The ordered bar construction has one object. -/
theorem subsingleton_orderedBar_zeroSlice : Subsingleton (((orderedBar 1 P).zeroSlice _⦋0⦌) _⦋0⦌) :=
  ⟨fun a b => orderedBarSet.eq_of_len_eq_zero P (i := 0) rfl _ a b⟩

/-- Different elements give different endomorphisms in the homotopy category, although the
edges of comparable elements are joined by a 2-cell (`orderedBar_exists_twoCell`): arrows are
identified when they are equivalent in the second direction, and not whenever a 2-cell joins
them. -/
theorem hoCat.orderedBar_homOfEdge_injective (hP : ∀ a b : P, a + b = 0 → a = 0) (x : (orderedBar 1 P).Obj) :
    Function.Injective (fun a : P => hoCat.homOfEdge (x := x) (y := x) (orderedBarEdge P a)
      ((subsingleton_orderedBar_zeroSlice P).elim _ _)
      ((subsingleton_orderedBar_zeroSlice P).elim _ _)) := by
  intro a b h
  apply orderedBarEdge_injective P
  have hC := orderedBar_one_isCompleteNFoldSegal P hP
  have h' := (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hC x x) _ _).1
    ((hoCat.homMk_eq_iff_of_isNFoldSegal hC.1 _ _).1 h)
  have key : ∀ c : P, (hoPullback.fst _ _).app (op ⦋0⦌)
      (mapSpace.point (orderedBar 1 P).zeroSlice (orderedBarEdge P c)
        (x := (orderedBar 1 P).objZero x) (y := (orderedBar 1 P).objZero x)
        ((subsingleton_orderedBar_zeroSlice P).elim _ _)
        ((subsingleton_orderedBar_zeroSlice P).elim _ _)) = orderedBarEdge P c := fun c => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.lift_fst _)).trans ?_)
    exact SSet.yonedaEquiv_const _
  refine (key a).symm.trans (Eq.trans ?_ (key b))
  exact congrArg (π₀DiscreteEquiv _)
    (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h')

omit [IsOrderedAddMonoid P] in
/-- For `a ≤ b` there is a 2-cell from the edge labelled by `a` to the edge labelled by `b`. -/
theorem orderedBar_exists_twoCell {a b : P} (h : a ≤ b) :
    ∃ c : ((orderedBar 1 P).obj (op ((consFunctor 1).obj (⦋1⦌, fun _ => ⦋1⦌)))) _⦋0⦌,
      ((orderedBar 1 P).map ((consFunctor 1).map (X := (⦋1⦌, zeroIndex 1)) (Y := (⦋1⦌, fun _ => ⦋1⦌))
        (𝟙 ⦋1⦌, fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) c = orderedBarEdge P a ∧
      ((orderedBar 1 P).map ((consFunctor 1).map (X := (⦋1⦌, zeroIndex 1)) (Y := (⦋1⦌, fun _ => ⦋1⦌))
        (𝟙 ⦋1⦌, fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op).app (op ⦋0⦌) c = orderedBarEdge P b := by
  have e : (initFunctor 1).obj ((consFunctor 1).obj (⦋1⦌, fun _ => ⦋1⦌)) = fun _ => ⦋1⦌ := by
    funext i
    fin_cases i
    rfl
  let L : P → (barSet 1 P).obj (op ((initFunctor 1).obj ((consFunctor 1).obj (⦋1⦌, fun _ => ⦋1⦌)))) :=
    fun a => (barSet 1 P).map (toCube e).op (barSet.ofCube P a)
  have hL : L a ≤ L b := barSet.map_monotone (P := P) (toCube e).op fun p q => by
    show (if ∀ i, p i < q i then a else 0) ≤ (if ∀ i, p i < q i then b else 0)
    split
    · exact h
    · exact le_rfl
  refine ⟨ComposableArrows.mk₁ (homOfLE hL), ?_, ?_⟩
  all_goals
    refine functor_ext_of_preorder fun t => ?_
    show (barSet 1 P).map _ ((barSet 1 P).map (toCube e).op (barSet.ofCube P _)) = _
    refine (CategoryTheory.Functor.map_comp_apply (barSet 1 P) (toCube e).op _ _).symm.trans
      (congrArg (fun φ => (barSet 1 P).map φ _) (Quiver.Hom.unop_inj ?_))
    funext j
    fin_cases j
    ext x
    fin_cases x <;> rfl

/-- For the natural numbers with addition and their order the object has infinitely many
endomorphisms in the homotopy category, while any two of the arrows that give them are joined
by a 2-cell in one of the two directions. -/
theorem hoCat.orderedBar_nat (x : (orderedBar 1 ℕ).Obj) :
    Infinite (hoCat.mk x ⟶ hoCat.mk x) :=
  Infinite.of_injective _ (hoCat.orderedBar_homOfEdge_injective ℕ (fun _ _ h => by omega) x)

end OrderedBar

/-! ### Dwyer–Kan equivalences -/

section DwyerKan

variable {Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- A Dwyer–Kan equivalence induces an essentially surjective functor between homotopy
categories: every object of the target is equivalent, hence isomorphic in the homotopy
category, to the image of an object of the source. -/
theorem hoCat.map_essSurj_of_isDwyerKanEquivalence (f : X ⟶ Y) (hf : IsDwyerKanEquivalence f) :
    (hoCat.map f).EssSurj :=
  ⟨fun q => by
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨x, hx⟩ := hf.1 y
    obtain ⟨i⟩ := nonempty_hoCat_iso_of_isEquivalentObj hx
    exact ⟨hoCat.mk x, ⟨i⟩⟩⟩

/-- A Dwyer–Kan equivalence between Segal spaces induces an equivalence of
homotopy categories: the induced functor is essentially surjective, and it is full and faithful
because the maps between spaces of arrows are weak equivalences, hence bijective on path
components, which are the morphisms of the homotopy categories. -/
theorem hoCat.map_isEquivalence_of_isDwyerKanEquivalence {X Y : NUpleSimplicialSpace.{u} 1}
    (hXS : IsSegalSpace X.zeroSlice) (hYS : IsSegalSpace Y.zeroSlice)
    (f : X ⟶ Y) (hf : IsDwyerKanEquivalence f) : (hoCat.map f).IsEquivalence := by
  have hbij : ∀ x y : X.Obj, Function.Bijective
      (SSet.mapπ₀ ((homSpaceMap f x y).app (op (zeroIndex 0)))) := fun x y =>
    IsWeakEquivalence.bijective_mapπ₀ (hf.2 x y)
  have := hoCat.map_essSurj_of_isDwyerKanEquivalence f hf
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hXS g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hXS g₂
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at hg
    have h1 := (hoCat.homMk_eq_iff_of_isSegalSpace Y hYS _ _).1 hg
    exact (hoCat.homMk_eq_iff_of_isSegalSpace X hXS a b).2 ((hbij x y).1 h1)
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace Y hYS φ
    obtain ⟨u, hu⟩ := (hbij x y).2 (SSet.π₀.mk c)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    exact ⟨hoCat.homMk a, (hoCat.map_map_homMk f a).trans
      ((hoCat.homMk_eq_iff_of_isSegalSpace Y hYS _ _).2 hu)⟩

end DwyerKan

end HigherCat.HoCatSanity
