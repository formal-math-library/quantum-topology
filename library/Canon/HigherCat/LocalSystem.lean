import Canon.HigherCat.Core
import Canon.Lemmas.CategoryTheory.CatValuedPullback
import Canon.Lemmas.HigherCat.TripleSpace
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Local systems of abelian groups on (∞,n)-categories

A local system of abelian groups on an (∞,n)-category is defined by induction on `n`, together
with its maps and its pullback along functors. On an ∞-groupoid it is a functor to abelian
groups, which is a functor on the homotopy category. On an (∞,n+1)-category it is a local system
on every (∞,n)-category of arrows with multiplication maps over the spaces of composition
witnesses, associative over the spaces of composable triples.

A map out of a direct sum of two local systems is the same as a pair of maps, so the
multiplication is recorded by its two components.

## Main definitions

* `HigherCat.LocalSystemStep L X`: the induction step, with its maps and pullback.
* `HigherCat.localSystemFunctor n`: local systems, their maps and pullback, as a functor on the
  opposite of n-uple simplicial spaces.
* `HigherCat.LocalSystem X`: the category of local systems of abelian groups on `X`.
* `HigherCat.LocalSystem.pullback F`: pullback along a functor.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

section Succ

variable {n : ℕ} (L : (NUpleSimplicialSpace.{u} n)ᵒᵖ ⥤ Cat.{u, u + 1})

/-- The induction step of the definition of local systems: given local systems `L` on n-uple
simplicial spaces, a local system on an (n+1)-uple one `X` is a local system on each space of
arrows, with multiplication over composition witnesses, given by its two components on the
summands, which is associative over composable triples.  As in the source no unit law is asked:
multiplication along an identity arrow need not be the identity, and may be zero.

See more: lurie-classification-tft-cobordism-hypothesis p.82
Convention: generalises Definition 3.5.10 for n > 0, whose notion is the case `L = localSystemFunctor n`, abelian local systems one level down; a map out of a sum of two pullbacks is its pair of components, which makes sense for every `L`; products and composition are read on composition witnesses. -/
structure LocalSystemStep (X : NUpleSimplicialSpace.{u} (n + 1)) : Type (u + 1) where
  /-- The local system on the arrows from `x` to `y`. -/
  hom (x y : X.Obj) : L.obj (op (X.homSpace x y))
  /-- The multiplication on the summand of the first arrow. -/
  mulFirst (x y z : X.Obj) :
    L.pullObj (X.compFirst x y z) (hom x y) ⟶ L.pullObj (X.compComposite x y z) (hom x z)
  /-- The multiplication on the summand of the second arrow. -/
  mulSecond (x y z : X.Obj) :
    L.pullObj (X.compSecond x y z) (hom y z) ⟶ L.pullObj (X.compComposite x y z) (hom x z)
  /-- Associativity on the summand of the first of three arrows. -/
  assoc_first (x y z w : X.Obj) :
    L.pullHom (X.tripleFace₃ x y z w) (mulFirst x y z) rfl
        (L.pullObj_congr (X.tripleFace_left x y z w) _) ≫
      L.pullHom (X.tripleFace₁ x y z w) (mulFirst x z w) rfl
        (L.pullObj_congr (X.tripleFace_total x y z w) _) =
    L.pullHom (X.tripleFace₂ x y z w) (mulFirst x y w)
      (L.pullObj_congr (X.tripleFace_first x y z w).symm _) rfl
  /-- Associativity on the summand of the middle of three arrows. -/
  assoc_middle (x y z w : X.Obj) :
    L.pullHom (X.tripleFace₃ x y z w) (mulSecond x y z) rfl
        (L.pullObj_congr (X.tripleFace_left x y z w) _) ≫
      L.pullHom (X.tripleFace₁ x y z w) (mulFirst x z w) rfl
        (L.pullObj_congr (X.tripleFace_total x y z w) _) =
    L.pullHom (X.tripleFace₀ x y z w) (mulFirst y z w)
        (L.pullObj_congr (X.tripleFace_second x y z w).symm _)
        (L.pullObj_congr (X.tripleFace_right x y z w) _) ≫
      L.pullHom (X.tripleFace₂ x y z w) (mulSecond x y w) rfl rfl
  /-- Associativity on the summand of the last of three arrows. -/
  assoc_last (x y z w : X.Obj) :
    L.pullHom (X.tripleFace₁ x y z w) (mulSecond x z w) rfl
        (L.pullObj_congr (X.tripleFace_total x y z w) _) =
    L.pullHom (X.tripleFace₀ x y z w) (mulSecond y z w)
        (L.pullObj_congr (X.tripleFace_third x y z w).symm _)
        (L.pullObj_congr (X.tripleFace_right x y z w) _) ≫
      L.pullHom (X.tripleFace₂ x y z w) (mulSecond x y w) rfl rfl

namespace LocalSystemStep

variable {L} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- A map of local systems: a map on every space of arrows, commuting with multiplication.

See more: lurie-classification-tft-cobordism-hypothesis p.82
Convention: for `L = localSystemFunctor n` these are the morphisms of the category of abelian local systems for n + 1; commuting with a map out of a sum is commuting with both of its components, which is what is asked for every `L`. -/
@[ext]
structure Hom (A B : LocalSystemStep L X) : Type u where
  /-- The map on the arrows from `x` to `y`. -/
  app (x y : X.Obj) : A.hom x y ⟶ B.hom x y
  mulFirst_app (x y z : X.Obj) :
    A.mulFirst x y z ≫ L.pullMap (X.compComposite x y z) (app x z) =
      L.pullMap (X.compFirst x y z) (app x y) ≫ B.mulFirst x y z
  mulSecond_app (x y z : X.Obj) :
    A.mulSecond x y z ≫ L.pullMap (X.compComposite x y z) (app x z) =
      L.pullMap (X.compSecond x y z) (app y z) ≫ B.mulSecond x y z

noncomputable instance : Category (LocalSystemStep L X) where
  Hom := Hom
  id A :=
    { app := fun x y => 𝟙 (A.hom x y)
      mulFirst_app := fun x y z => by simp
      mulSecond_app := fun x y z => by simp }
  comp φ ψ :=
    { app := fun x y => φ.app x y ≫ ψ.app x y
      mulFirst_app := fun x y z => by
        simp only [Functor.pullMap, CategoryTheory.Functor.map_comp]
        rw [← Category.assoc, φ.mulFirst_app, Category.assoc, ψ.mulFirst_app, ← Category.assoc]
      mulSecond_app := fun x y z => by
        simp only [Functor.pullMap, CategoryTheory.Functor.map_comp]
        rw [← Category.assoc, φ.mulSecond_app, Category.assoc, ψ.mulSecond_app,
          ← Category.assoc] }

@[ext]
theorem hom_ext {A B : LocalSystemStep L X} {φ ψ : A ⟶ B}
    (h : ∀ x y, φ.app x y = ψ.app x y) : φ = ψ :=
  Hom.ext (funext fun x => funext (h x))

@[simp]
theorem id_app (A : LocalSystemStep L X) (x y : X.Obj) : Hom.app (𝟙 A) x y = 𝟙 (A.hom x y) :=
  rfl

@[simp]
theorem comp_app {A B C : LocalSystemStep L X} (φ : A ⟶ B) (ψ : B ⟶ C) (x y : X.Obj) :
    Hom.app (φ ≫ ψ) x y = φ.app x y ≫ ψ.app x y :=
  rfl

theorem eqToHom_app {A B : LocalSystemStep L X} (h : A = B) (x y : X.Obj) :
    Hom.app (eqToHom h) x y = eqToHom (congrArg (fun C => hom C x y) h) := by
  subst h; rfl

/-- Two local systems are equal when their parts on the spaces of arrows are and their
multiplications agree under these equalities. -/
theorem ext' {A B : LocalSystemStep L X} (h : ∀ x y, A.hom x y = B.hom x y)
    (h₁ : ∀ x y z, A.mulFirst x y z = eqToHom (by rw [h]) ≫ B.mulFirst x y z ≫ eqToHom (by rw [h]))
    (h₂ : ∀ x y z,
      A.mulSecond x y z = eqToHom (by rw [h]) ≫ B.mulSecond x y z ≫ eqToHom (by rw [h])) :
    A = B := by
  obtain ⟨a, m, m', _, _, _⟩ := A
  obtain ⟨b, k, k', _, _, _⟩ := B
  obtain rfl : a = b := funext fun x => funext (h x)
  obtain rfl : m = k := funext fun x => funext fun y => funext fun z => by simpa using h₁ x y z
  obtain rfl : m' = k' := funext fun x => funext fun y => funext fun z => by simpa using h₂ x y z
  rfl

variable {Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The pullback of a local system along a map of (n+1)-uple simplicial spaces: its part on the
arrows from `x` to `y` is pulled back along the induced map of spaces of arrows, and its
multiplication along the induced maps of composition witnesses. -/
noncomputable def pullback (f : X ⟶ Y) (A : LocalSystemStep L Y) : LocalSystemStep L X where
  hom x y := L.pullObj (homSpaceMap f x y) (A.hom (objMap f x) (objMap f y))
  mulFirst x y z :=
    L.pullHom (compSpaceMap f x y z) (A.mulFirst _ _ _)
      ((L.pullObj_congr (compSpaceMap_comp_compFirst f x y z) _).trans (L.pullObj_comp _ _ _))
      ((L.pullObj_congr (compSpaceMap_comp_compComposite f x y z) _).trans (L.pullObj_comp _ _ _))
  mulSecond x y z :=
    L.pullHom (compSpaceMap f x y z) (A.mulSecond _ _ _)
      ((L.pullObj_congr (compSpaceMap_comp_compSecond f x y z) _).trans (L.pullObj_comp _ _ _))
      ((L.pullObj_congr (compSpaceMap_comp_compComposite f x y z) _).trans (L.pullObj_comp _ _ _))
  assoc_first x y z w := by
    have h := congrArg (fun m => L.pullHom (tripleSpaceMap x y z w f) m
      (L.pullObj_square (tripleSpaceMap_comp_tripleFace₃ x y z w f)
        (compSpaceMap_comp_compFirst f _ _ _) _)
      (L.pullObj_square (tripleSpaceMap_comp_tripleFace₂ x y z w f)
        (compSpaceMap_comp_compComposite f _ _ _) _)) (A.assoc_first _ _ _ _)
    simp only [L.pullHom_comp, L.pullHom_pullHom,
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₃ x y z w f),
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₂ x y z w f),
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₁ x y z w f)] at h ⊢
    exact (L.pullHom_comp_congr _ _ _ _ _ _ _ _ _ _).trans h
  assoc_middle x y z w := by
    have h := congrArg (fun m => L.pullHom (tripleSpaceMap x y z w f) m
      (L.pullObj_square (tripleSpaceMap_comp_tripleFace₃ x y z w f)
        (compSpaceMap_comp_compSecond f _ _ _) _)
      (L.pullObj_square (tripleSpaceMap_comp_tripleFace₂ x y z w f)
        (compSpaceMap_comp_compComposite f _ _ _) _)) (A.assoc_middle _ _ _ _)
    simp only [L.pullHom_comp, L.pullHom_pullHom,
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₃ x y z w f),
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₂ x y z w f),
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₁ x y z w f),
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₀ x y z w f)] at h ⊢
    exact (L.pullHom_comp_congr _ _ _ _ _ _ _ _ _ _).trans (h.trans (L.pullHom_comp_congr _ _ _ _ _ _ _ _ _ _))
  assoc_last x y z w := by
    have h := congrArg (fun m => L.pullHom (tripleSpaceMap x y z w f) m
      (L.pullObj_square (tripleSpaceMap_comp_tripleFace₁ x y z w f)
        (compSpaceMap_comp_compSecond f _ _ _) _)
      (L.pullObj_square (tripleSpaceMap_comp_tripleFace₂ x y z w f)
        (compSpaceMap_comp_compComposite f _ _ _) _)) (A.assoc_last _ _ _ _)
    simp only [L.pullHom_comp, L.pullHom_pullHom,
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₂ x y z w f),
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₁ x y z w f),
      L.pullHom_congr (tripleSpaceMap_comp_tripleFace₀ x y z w f)] at h ⊢
    exact h.trans (L.pullHom_comp_congr _ _ _ _ _ _ _ _ _ _)

/-- The pullback of a map of local systems. -/
noncomputable def pullbackMap (f : X ⟶ Y) {A B : LocalSystemStep L Y} (φ : A ⟶ B) :
    pullback f A ⟶ pullback f B where
  app x y := L.pullMap (homSpaceMap f x y) (φ.app _ _)
  mulFirst_app x y z :=
    L.pullHom_natural (compSpaceMap f x y z) (φ.mulFirst_app _ _ _)
      (compSpaceMap_comp_compFirst f x y z) (compSpaceMap_comp_compComposite f x y z)
  mulSecond_app x y z :=
    L.pullHom_natural (compSpaceMap f x y z) (φ.mulSecond_app _ _ _)
      (compSpaceMap_comp_compSecond f x y z) (compSpaceMap_comp_compComposite f x y z)

theorem pullback_id (A : LocalSystemStep L X) : pullback (𝟙 X) A = A :=
  ext' (fun x y => (L.pullObj_congr (homSpaceMap_id X x y) _).trans (L.pullObj_id _))
    (fun x y z => by
      dsimp only [pullback]
      exact L.pullHom_of_eq_id (compSpaceMap_id x y z) _ _ _)
    (fun x y z => by
      dsimp only [pullback]
      exact L.pullHom_of_eq_id (compSpaceMap_id x y z) _ _ _)

theorem pullback_comp {Z : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : LocalSystemStep L Z) : pullback (f ≫ g) A = pullback f (pullback g A) :=
  ext' (fun x y => (L.pullObj_congr (homSpaceMap_comp f g x y) _).trans (L.pullObj_comp _ _ _))
    (fun x y z => by
      dsimp only [pullback]
      rw [L.pullHom_pullHom]
      exact L.pullHom_eq_conj (compSpaceMap_comp x y z f g) _ _ _ _ _)
    (fun x y z => by
      dsimp only [pullback]
      rw [L.pullHom_pullHom]
      exact L.pullHom_eq_conj (compSpaceMap_comp x y z f g) _ _ _ _ _)

theorem pullbackMap_id {A B : LocalSystemStep L X} (φ : A ⟶ B) :
    pullbackMap (𝟙 X) φ =
      eqToHom (pullback_id A) ≫ φ ≫ eqToHom (pullback_id B).symm := by
  refine hom_ext fun x y => ?_
  simp only [comp_app, eqToHom_app]
  exact L.pullMap_of_eq_id (homSpaceMap_id X x y) (φ.app x y)

theorem pullbackMap_comp {Z : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (g : Y ⟶ Z)
    {A B : LocalSystemStep L Z} (φ : A ⟶ B) :
    pullbackMap (f ≫ g) φ = eqToHom (pullback_comp f g A) ≫ pullbackMap f (pullbackMap g φ) ≫
      eqToHom (pullback_comp f g B).symm := by
  refine hom_ext fun x y => ?_
  simp only [comp_app, eqToHom_app]
  exact L.pullMap_of_eq_comp (homSpaceMap_comp f g x y) (φ.app _ _)

end LocalSystemStep

/-- The induction step as a functor: local systems on (n+1)-uple simplicial spaces, their maps
and pullback along maps of (n+1)-uple simplicial spaces. -/
noncomputable def localSystemStepFunctor :
    (NUpleSimplicialSpace.{u} (n + 1))ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj X := Cat.of (LocalSystemStep L X.unop)
  map f :=
    ({ obj := LocalSystemStep.pullback f.unop
       map := LocalSystemStep.pullbackMap f.unop
       map_id := fun A => by ext x y; exact CategoryTheory.Functor.map_id _ _
       map_comp := fun φ ψ => by ext x y; exact CategoryTheory.Functor.map_comp _ _ _ } : _ ⥤ _).toCatHom
  map_id X := Cat.Hom.ext (CategoryTheory.Functor.ext LocalSystemStep.pullback_id
    fun _ _ φ => LocalSystemStep.pullbackMap_id φ)
  map_comp f g := Cat.Hom.ext (CategoryTheory.Functor.ext
    (fun A => LocalSystemStep.pullback_comp g.unop f.unop A)
    fun _ _ φ => LocalSystemStep.pullbackMap_comp g.unop f.unop φ)

end Succ

/-- Functors to abelian groups, with restriction, as a functor on the opposite of categories. -/
def functorsToAddCommGrp : Cat.{u, u}ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj C := Cat.of (C.unop ⥤ AddCommGrpCat.{u})
  map F := ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj F.unop.toFunctor).toCatHom

/-- Local systems of abelian groups on n-uple simplicial spaces with their maps and pullback,
by induction on `n`: for `n = 0` functors on the homotopy category of the space to abelian
groups, and then the step `HigherCat.LocalSystemStep`. -/
noncomputable def localSystemFunctor :
    (n : ℕ) → (NUpleSimplicialSpace.{u} n)ᵒᵖ ⥤ Cat.{u, u + 1}
  | 0 => ((evaluation _ _).obj (op (zeroIndex 0)) ⋙ SSet.hoFunctor).op ⋙ functorsToAddCommGrp
  | n + 1 => localSystemStepFunctor (localSystemFunctor n)

/-- The category of local systems of abelian groups on an (∞,n)-category `X`. For `n = 0` a
local system is a functor from the ∞-groupoid `X` to abelian groups, that is a functor on its
homotopy category. For `n + 1` it consists of a local system `A x y` on every (∞,n)-category of
arrows `X.homSpace x y` and of maps `p₀* (A x y) ⊕ p₁* (A y z) ⟶ c* (A x z)`, subject to
associativity.  As in the source no unit law is asked, so these maps may be zero.

See more: standard textbooks
See more: lurie-classification-tft-cobordism-hypothesis p.82
Convention: any n-uple space (the source: complete n-fold Segal); products and `c` are read on composition witnesses; maps out of a sum by components; associativity: the two composites over composable triples agree; functors to Ab factor through the homotopy category; groups in the universe of `X`. -/
noncomputable abbrev LocalSystem {n : ℕ} (X : NUpleSimplicialSpace.{u} n) : Cat.{u, u + 1} :=
  (localSystemFunctor n).obj (op X)

/-- The pullback of local systems and of their maps along a functor `F`, by induction on `n`:
precomposition for `n = 0`; for `n + 1` the part on the arrows from `x` to `y` is the pullback
of the part at `F x`, `F y` along `F` on arrows, and multiplication is pulled back along `F` on
composition witnesses.

See more: standard textbooks
See more: lurie-classification-tft-cobordism-hypothesis p.82
Convention: functors are maps of n-uple simplicial spaces, so compatibility with composition is an equality of maps on composition witnesses; local systems are those of `LocalSystem`, whose only datum on objects for `n + 1` is the indexing of their parts by pairs of objects, which `F` on objects re-indexes. -/
noncomputable abbrev LocalSystem.pullback {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (F : X ⟶ Y) :
    LocalSystem Y ⥤ LocalSystem X :=
  ((localSystemFunctor n).map F.op).toFunctor

end HigherCat
