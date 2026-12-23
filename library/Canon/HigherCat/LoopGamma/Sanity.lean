import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.LoopGamma.Sanity.Witnesses.HybridCompletion
import Canon.HigherCat.Looping.Sanity
import Canon.Lemmas.HigherCat.BarGamma
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherCat.LoopingBasedPart
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Tests for loopings of Γ-objects
-/

namespace HigherCat

namespace LoopGammaSanity

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace LoopingSanity

/-! ### The map induced on loopings -/

section Map

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map induced on loopings by a map `f` acts on objects as the map that `f` induces on the
arrows from the base object to itself. -/
theorem loopingObjEquiv_iteratedLoopingMap (f : X ⟶ Y) {x : X.Obj} {y : Y.Obj}
    (h : objMap f x = y) (u : (iteratedLooping 1 X x).Obj) :
    loopingObjEquiv Y y (objMap (iteratedLoopingMap 1 f h) u) =
      objMap (homSpaceMapOfEq f h h) (loopingObjEquiv X x u) :=
  rfl

end Map

/-- The cell under the image of a point of an iterated looping under the induced map is the
image of the cell under the point. -/
theorem iteratedLoopingMap_toCell :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) {x : X.Obj}
      {y : Y.Obj} (h : objMap f x = y) (K : Fin n → SimplexCategory),
      (iteratedLoopingMap k f h).app (op K) ≫ iteratedLooping.toCell k Y y K =
        iteratedLooping.toCell k X x K ≫ f.app (op (loopIndex k K))
  | 0, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, X, Y, f, x, y, h, K => by
      have ih := iteratedLoopingMap_toCell k (homSpaceMapOfEq f h h)
        (objMap_homSpaceMapOfEq_idHom f h) K
      have hfst : (homSpaceMapOfEq f h h).app (op (loopIndex k K)) ≫ hoPullback.fst _ _ =
          hoPullback.fst _ _ ≫ f.app (op (loopIndex (k + 1) K)) := by
        dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
        exact hoPullback.map_fst _ _ _ _ _
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hoPullback.fst _ _) ih)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (iteratedLooping.toCell k (X.homSpace x x) (X.idHom x) K ≫ ·) hfst).trans
            (Category.assoc _ _ _).symm))

section Nerve

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- The map induced on spaces of arrows of nerves by a functor `F`, between the arrows from `x`
to `y` and the arrows between any two names `x'`, `y'` of the images of `x` and `y`, acts on the
corresponding morphisms as `F`. -/
theorem homEquiv_homObjEquiv_homSpaceMapOfEq (F : C ⥤ D) {x y : (nerve C) _⦋0⦌}
    {x' y' : (nerve D) _⦋0⦌} (hx : (nerveMap F).app (op ⦋0⦌) x = x')
    (hy : (nerveMap F).app (op ⦋0⦌) y = y')
    (u : ((discreteSpace.obj (nerve C)).homSpace x y).Obj) :
    nerve.homEquiv (discreteSpace.homObjEquiv (nerve D) x' y'
        (objMap (homSpaceMapOfEq (discreteSpace.map (nerveMap F)) hx hy) u)) =
      eqToHom (by rw [← hx]; rfl) ≫
        F.map (nerve.homEquiv (discreteSpace.homObjEquiv (nerve C) x y u)) ≫
          eqToHom (by rw [← hy]; rfl) := by
  subst hx hy
  have h := (congrArg nerve.homEquiv
    (discreteSpace.homObjEquiv_homSpaceMap x y (nerveMap F) u)).trans
      (homEquiv_map_nerveMap F _)
  exact h.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- The map induced on loopings by a functor acts on the objects of the looping of the nerve as
the functor acts on endomorphisms. -/
theorem loopingNerveEquiv_iteratedLoopingMap (F : C ⥤ D) (x : C)
    (u : (iteratedLooping 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)).Obj) :
    loopingNerveEquiv (F.obj x)
        (objMap (iteratedLoopingMap 1 (n := 0) (discreteSpace.map (nerveMap F))
          (x := nerveEquiv.symm x) (y := nerveEquiv.symm (F.obj x))
          (nerveMap_app_nerveEquiv_symm F x)) u) =
      F.map (loopingNerveEquiv x u) := by
  have h := homEquiv_homObjEquiv_homSpaceMapOfEq F (nerveMap_app_nerveEquiv_symm F x)
    (nerveMap_app_nerveEquiv_symm F x)
    (loopingObjEquiv (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) u)
  have h' := loopingObjEquiv_iteratedLoopingMap (n := 0) (discreteSpace.map (nerveMap F))
    (x := nerveEquiv.symm x) (y := nerveEquiv.symm (F.obj x))
    (nerveMap_app_nerveEquiv_symm F x) u
  exact (congrArg (discreteSpace.nerveHomEquiv (F.obj x) (F.obj x)) h').trans
    (h.trans ((Category.id_comp _).trans (Category.comp_id _)))

end Nerve

/-! ### Loopings of `Γ`-objects -/

section Gamma

variable {n : ℕ}

/-- Without loopings the `Γ`-object is unchanged. -/
theorem loopGamma_zero (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (e : (A.obj (0 : ℕ)).Obj) :
    loopGamma 0 A e = A :=
  rfl

/-- The value at `⟨m⟩` of the looping of a `Γ`-object `A` is the space of arrows of `A⟨m⟩` from
the image of the base object to itself. -/
theorem loopGamma_one_obj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    (loopGamma 1 A e).obj m = (A.obj m).homSpace (gammaBase A e m) (gammaBase A e m) :=
  rfl

/-- The looping of a `Γ`-object sends a morphism of `Γ` to the map that its image under the
`Γ`-object induces on the spaces of arrows. -/
theorem loopGamma_one_map (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) {m m' : SegalGamma} (f : m ⟶ m') :
    (loopGamma 1 A e).map f =
      homSpaceMapOfEq (A.map f) (objMap_map_gammaBase A e f) (objMap_map_gammaBase A e f) :=
  rfl

/-- The looping of a constant `Γ`-object is constant at the looping. -/
theorem loopGamma_const_obj (k : ℕ) (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj)
    (m : SegalGamma) :
    (loopGamma k ((Functor.const SegalGamma).obj X) x).obj m = iteratedLooping k X x :=
  rfl

/-- The base object of a looping of a `Γ`-object matters: for the constant `Γ`-object on the
disjoint union of the group `ℤˣ` and a point, the looping at the object of the group has two
objects in every value. -/
theorem card_obj_loopGamma_const_sum_inl (m : SegalGamma) :
    Nat.card ((loopGamma 1 (n := 0) ((Functor.const SegalGamma).obj
      (discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1}))))
      (nerveEquiv.symm (Sum.inl (SingleObj.star ℤˣ)))).obj m).Obj = 2 :=
  (congrArg (fun Y : NUpleSimplicialSpace.{0} 0 => Nat.card Y.Obj)
    (loopGamma_const_obj (n := 0) 1
      (discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1})))
      (nerveEquiv.symm (Sum.inl (SingleObj.star ℤˣ))) m)).trans card_obj_looping_nerve_sum_inl

/-- The base object of a looping of a `Γ`-object matters: for the constant `Γ`-object on the
disjoint union of the group `ℤˣ` and a point, the looping at the point has one object in every
value. -/
theorem card_obj_loopGamma_const_sum_inr (m : SegalGamma) :
    Nat.card ((loopGamma 1 (n := 0) ((Functor.const SegalGamma).obj
      (discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1}))))
      (nerveEquiv.symm (Sum.inr (Discrete.mk PUnit.unit)))).obj m).Obj = 1 :=
  (congrArg (fun Y : NUpleSimplicialSpace.{0} 0 => Nat.card Y.Obj)
    (loopGamma_const_obj (n := 0) 1
      (discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1})))
      (nerveEquiv.symm (Sum.inr (Discrete.mk PUnit.unit))) m)).trans
    card_obj_looping_nerve_sum_inr

variable {k : ℕ} {A A' A'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- Without loopings the induced map of loopings is the map. -/
theorem loopGammaMap_zero {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : A ⟶ A')
    {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin n => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    loopGammaMap 0 Z h = Z :=
  rfl

/-- The identity map of a `Γ`-object induces the identity map of its looping. -/
theorem loopGammaMap_id (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (e : (A.obj (0 : ℕ)).Obj) :
    loopGammaMap k (𝟙 A) (e := e) rfl = 𝟙 (loopGamma k A e) := by
  apply NatTrans.ext
  funext m
  exact iteratedLoopingMap_id k (A.obj m) (gammaBase A e m) _

/-- The map of loopings induced by a composite is the composite of the induced maps. -/
theorem loopGammaMap_comp (Z : A ⟶ A') (Z' : A' ⟶ A'') {e : (A.obj (0 : ℕ)).Obj}
    {e' : (A'.obj (0 : ℕ)).Obj} {e'' : (A''.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (h' : ((Z'.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e' = e'')
    (h'' : (((Z ≫ Z').app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e'') :
    loopGammaMap k (Z ≫ Z') h'' = loopGammaMap k Z h ≫ loopGammaMap k Z' h' := by
  apply NatTrans.ext
  funext m
  exact iteratedLoopingMap_comp k (Z.app m) (Z'.app m) _ _ _

/-- The cell under the image of a point of the looping of a `Γ`-object under the induced map of
loopings is the image under the map of `Γ`-objects of the cell under the point. -/
theorem loopGammaMap_toCell (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (m : SegalGamma) (K : Fin n → SimplexCategory) :
    ((loopGammaMap k Z h).app m).app (op K) ≫
        iteratedLooping.toCell k (A'.obj m) (gammaBase A' e' m) K =
      iteratedLooping.toCell k (A.obj m) (gammaBase A e m) K ≫
        (Z.app m).app (op (loopIndex k K)) :=
  iteratedLoopingMap_toCell k (Z.app m) _ K

/-- An isomorphism of `Γ`-objects induces an isomorphism of their loopings. -/
theorem isIso_loopGammaMap (Z : A ⟶ A') [IsIso Z] {e : (A.obj (0 : ℕ)).Obj}
    {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    IsIso (loopGammaMap k Z h) := by
  have hcongr : ∀ {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} {W W' : B ⟶ B'}
      (_ : W = W') {b : (B.obj (0 : ℕ)).Obj} {b' : (B'.obj (0 : ℕ)).Obj}
      (hW : ((W.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) b = b')
      (hW' : ((W'.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) b = b'),
      loopGammaMap k W hW = loopGammaMap k W' hW' := by
    intro B B' W W' hWW' b b' hW hW'
    subst hWW'
    rfl
  have h' : (((inv Z).app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e' =
      e := by
    subst h
    exact congrArg (fun W : A ⟶ A =>
      ((W.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e) (IsIso.hom_inv_id Z)
  have h1 : (((Z ≫ inv Z).app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e =
      e := by
    rw [IsIso.hom_inv_id]
    rfl
  have h2 : (((inv Z ≫ Z).app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e' =
      e' := by
    rw [IsIso.inv_hom_id]
    rfl
  refine ⟨loopGammaMap k (inv Z) h', ?_, ?_⟩
  · rw [← loopGammaMap_comp Z (inv Z) h h' h1, hcongr (IsIso.hom_inv_id Z) h1 rfl]
    exact loopGammaMap_id k A e
  · rw [← loopGammaMap_comp (inv Z) Z h' h h2, hcongr (IsIso.inv_hom_id Z) h2 rfl]
    exact loopGammaMap_id k A' e'

end Gamma

/-! ### The looping of a commutative monoid regarded as a category with one object -/

section Deloop

variable (M : Type u) [AddCommMonoid M] {N : Type u} [AddCommMonoid N]

/-- The objects of the value at `⟨m⟩` of the looping of a `Γ`-object are the arrows of `A⟨m⟩`
from the image of the base object to itself: the identity bijection. -/
def loopGammaObjEquiv {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    ((loopGamma 1 A e).obj m).Obj ≃
      ((A.obj m).homSpace (gammaBase A e m) (gammaBase A e m)).Obj :=
  Equiv.refl _

/-- A morphism of `Γ` acts on the objects of the looping of a `Γ`-object as the map that its
image induces on the arrows from the base object to itself. -/
theorem loopGammaObjEquiv_map {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) {m m' : SegalGamma} (f : m ⟶ m')
    (u : ((loopGamma 1 A e).obj m).Obj) :
    loopGammaObjEquiv A e m' (objMap ((loopGamma 1 A e).map f) u) =
      objMap (homSpaceMapOfEq (A.map f) (objMap_map_gammaBase A e f)
        (objMap_map_gammaBase A e f)) (loopGammaObjEquiv A e m u) :=
  rfl

/-- The map of loopings induced by a map `Z` of `Γ`-objects acts on objects as the map that the
component of `Z` induces on the arrows from the base object to itself. -/
theorem loopGammaObjEquiv_loopGammaMap {n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (Z : A ⟶ A')
    {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (m : SegalGamma) (u : ((loopGamma 1 A e).obj m).Obj) :
    loopGammaObjEquiv A' e' m (objMap ((loopGammaMap 1 Z h).app m) u) =
      objMap (homSpaceMapOfEq (Z.app m) (objMap_app_gammaBase_of_eq Z h m)
        (objMap_app_gammaBase_of_eq Z h m)) (loopGammaObjEquiv A e m u) :=
  rfl

/-- The value at `⟨m⟩` of the looping of the `Γ`-object of a commutative monoid `M`, regarded as
a symmetric monoidal category with one object, is the looping of the nerve of the category with
one object whose endomorphisms are the `m`-tuples of elements of `M`. -/
theorem loopGamma_deloop_obj (e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj)
    (m : ℕ) :
    (loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj m =
      iteratedLooping 1 (n := 0)
        (discreteSpace.obj (nerve (SingleObj (Multiplicative (Fin m → M)))))
        (gammaBase (deloopGamma.obj (AddCommMonCat.of M)) e m) :=
  rfl

/-- A morphism `f` of `Γ` acts on the looping of the `Γ`-object of a commutative monoid as the
map induced on loopings by the map of nerves that sums tuples over the fibres of `f`. -/
theorem loopGamma_deloop_map (e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj)
    {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    (loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).map f =
      iteratedLoopingMap 1 (n := 0)
        (discreteSpace.map (nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M))
          (Multiplicative (Fin k → M)) (gammaPushHom f.hom.toFun))))
        (objMap_map_gammaBase (deloopGamma.obj (AddCommMonCat.of M)) e f) :=
  rfl

/-- The bijection between the objects of the value at `⟨m⟩` of the looping of the `Γ`-object of
a commutative monoid `M`, regarded as a category with one object, and the `m`-tuples of elements
of `M`: the looping of this category is the monoid itself. -/
noncomputable def loopDeloopEquiv
    (e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj) (m : ℕ) :
    ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj m).Obj ≃ (Fin m → M) :=
  (loopGammaObjEquiv (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e m).trans
    (deloopGamma.homEquiv M m _ _)

/-- The bijection with the tuples is the bijection of the spaces of arrows. -/
theorem loopDeloopEquiv_apply (e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj)
    (m : ℕ) (u : ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj m).Obj) :
    loopDeloopEquiv M e m u =
      deloopGamma.homEquiv M m _ _
        (loopGammaObjEquiv (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e m u) :=
  rfl

/-- A morphism `f` of `Γ` acts on the arrows between any two names of the images of two objects
by pushing tuples forward along `f`. -/
theorem homEquiv_homSpaceMapOfEq_map {m k : SegalGamma} (f : m ⟶ k)
    {x y : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj}
    {x' y' : ((deloopGamma.obj (AddCommMonCat.of M)).obj k).Obj}
    (hx : objMap ((deloopGamma.obj (AddCommMonCat.of M)).map f) x = x')
    (hy : objMap ((deloopGamma.obj (AddCommMonCat.of M)).map f) y = y')
    (u : (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x y).Obj) :
    deloopGamma.homEquiv M k x' y'
        (objMap (homSpaceMapOfEq ((deloopGamma.obj (AddCommMonCat.of M)).map f) hx hy) u) =
      gammaPush f.hom.toFun (deloopGamma.homEquiv M m x y u) := by
  subst hx hy
  exact deloopGamma.homEquiv_map M f x y u

/-- In the looping of a commutative monoid regarded as a category with one object, a morphism
`f` of `Γ` acts on objects by pushing tuples forward along `f`: the entry at `j` of the image is
the sum of the entries over the fibre of `f` at `j`. -/
theorem loopDeloopEquiv_map (e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj)
    {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (u : ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj m).Obj) :
    loopDeloopEquiv M e k
        (objMap ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).map f) u) =
      gammaPush f.hom.toFun (loopDeloopEquiv M e m u) :=
  (congrArg (deloopGamma.homEquiv M k _ _)
    (loopGammaObjEquiv_map (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e f u)).trans
    (homEquiv_homSpaceMapOfEq_map M f _ _
      (loopGammaObjEquiv (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e m u))

/-- In the looping of a commutative monoid regarded as a category with one object, the fold map
`⟨2⟩ ⟶ ⟨1⟩` adds the two entries of a pair: the symmetric monoidal structure of the looping is
the addition of the monoid. -/
theorem loopDeloopEquiv_map_fold (e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj)
    (u : ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj (2 : ℕ)).Obj) :
    loopDeloopEquiv M e 1
        (objMap ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).map
          SegalGamma.fold) u) =
      fun _ => loopDeloopEquiv M e 2 u 0 + loopDeloopEquiv M e 2 u 1 := by
  rw [loopDeloopEquiv_map]
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [gammaPush, Fin.sum_univ_two, SegalGamma.fold]

/-- In the looping of a commutative monoid regarded as a category with one object, the Segal
morphism `γ_β` picks the entry number `β` of a tuple: the objects of the value at `⟨m⟩` are the
`m`-tuples of objects of the value at `⟨1⟩`. -/
theorem loopDeloopEquiv_map_segalMorphism
    (e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj) (m : ℕ) (β : Fin m)
    (u : ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj m).Obj) :
    loopDeloopEquiv M e 1
        (objMap ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).map
          (SegalGamma.segalMorphism m β)) u) =
      fun _ => loopDeloopEquiv M e m u β := by
  rw [loopDeloopEquiv_map]
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [gammaPush, SegalGamma.segalMorphism]
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    have : ¬ (b : ℕ) = β := fun h => hb (Fin.ext h)
    simp [this]
  · intro h0
    exact absurd (Finset.mem_univ β) h0

/-- The looping of a finite commutative monoid regarded as a category with one object has, in
its value at `⟨m⟩`, as many objects as there are `m`-tuples of elements of the monoid. -/
theorem card_obj_loopGamma_deloop [Finite M]
    (e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj) (m : ℕ) :
    Nat.card ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj m).Obj =
      Nat.card M ^ m :=
  (Nat.card_congr (loopDeloopEquiv M e m)).trans (by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin])

variable {M}

/-- A homomorphism `φ` of monoids acts on the arrows between any two names of the images of two
objects by applying `φ` to every entry. -/
theorem homEquiv_homSpaceMapOfEq_app (φ : M →+ N) (m : ℕ)
    {x y : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj}
    {x' y' : ((deloopGamma.obj (AddCommMonCat.of N)).obj m).Obj}
    (hx : objMap ((deloopGamma.map (AddCommMonCat.ofHom φ)).app m) x = x')
    (hy : objMap ((deloopGamma.map (AddCommMonCat.ofHom φ)).app m) y = y')
    (u : (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x y).Obj) :
    deloopGamma.homEquiv N m x' y'
        (objMap (homSpaceMapOfEq ((deloopGamma.map (AddCommMonCat.ofHom φ)).app m) hx hy) u) =
      φ ∘ deloopGamma.homEquiv M m x y u := by
  subst hx hy
  exact deloopGamma.homEquiv_app φ m x y u

/-- The map of loopings induced by a homomorphism `φ` of commutative monoids, regarded as a
symmetric monoidal functor between categories with one object, acts on the objects of the
loopings by applying `φ` to every entry of a tuple. -/
theorem loopDeloopEquiv_loopGammaMap (φ : M →+ N)
    {e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj}
    {e' : ((deloopGamma.obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj}
    (h : (((deloopGamma.map (AddCommMonCat.ofHom φ)).app (0 : ℕ)).app
      (op fun _ : Fin (0 + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e') (m : ℕ)
    (u : ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj m).Obj) :
    loopDeloopEquiv N e' m
        (objMap ((loopGammaMap 1 (n := 0) (deloopGamma.map (AddCommMonCat.ofHom φ)) h).app m)
          u) =
      φ ∘ loopDeloopEquiv M e m u :=
  (congrArg (deloopGamma.homEquiv N m _ _)
    (loopGammaObjEquiv_loopGammaMap (n := 0) (deloopGamma.map (AddCommMonCat.ofHom φ)) h m
      u)).trans
    (homEquiv_homSpaceMapOfEq_app φ m _ _
      (loopGammaObjEquiv (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e m u))

end Deloop

/-! ### Iterated loopings of the `Γ`-object of an iterated bar construction -/

section Bar

variable (A : Type u) [AddCommMonoid A] {B : Type u} [AddCommMonoid B]

/-- The cell under an object of the value at `⟨m⟩` of the `k`-fold looping of the `Γ`-object of
the `k`-fold bar construction of a commutative monoid: an `m`-tuple of box functions on the grid
`(1, …, 1)` with one cell. -/
noncomputable def loopBarCell (k : ℕ)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj (0 : ℕ)).Obj) (m : ℕ)
    (u : ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).obj m).Obj) :
    Fin m → boxSubmonoid A (loopIndex k (zeroIndex 0)) :=
  (iteratedLooping.toCell k (n := 0) (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj m)
    (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e m) (zeroIndex 0)).app (op ⦋0⦌) u

/-- The labels of an object of the value at `⟨m⟩` of the `k`-fold looping of the `Γ`-object of
the `k`-fold bar construction: the `m`-tuple of the labels of the cell under it, the values of
its box functions on the pair of opposite corners of the cube. -/
noncomputable def loopBarLabel (k : ℕ)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj (0 : ℕ)).Obj) (m : ℕ)
    (u : ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).obj m).Obj) :
    Fin m → A :=
  boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) ∘ loopBarCell A k e m u

/-- The `k`-fold looping of the `k`-fold delooping of a commutative monoid `A` is the `Γ`-set of
`A`, for every `k`: the objects of its value at `⟨m⟩` correspond to the `m`-tuples of elements
of `A` by their labels. -/
theorem loopBarLabel_bijective (k : ℕ)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj (0 : ℕ)).Obj) (m : ℕ) :
    Function.Bijective (loopBarLabel A k e m) := by
  have h₁ : Function.Bijective (loopBarCell A k e m) :=
    ⟨toCell_app_injective k (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj m)
      (fun _ => hasConstantPaths_discrete _) _ (zeroIndex 0),
    toCell_app_surjective k (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj m)
      (fun _ => hasConstantPaths_discrete _)
      (fun _ ⟨_, _, hi⟩ => ⟨fun a b => funext fun j =>
        (boxSubmonoid.eq_zero_of_len_eq_zero hi (a j)).trans
          (boxSubmonoid.eq_zero_of_len_eq_zero hi (b j)).symm⟩) _ (zeroIndex 0)⟩
  have h₂ : Function.Bijective
      (boxSubmonoid.eval (A := A) (m := loopIndex k (zeroIndex 0)) (fun _ => 0)
        fun _ => Fin.last _) :=
    boxSubmonoid.eval_corner_bijective (loopIndex_eq_one k (zeroIndex 0) fun j => j.elim0)
  exact (Function.Bijective.comp_left h₂).comp h₁

/-- The `k`-fold looping of the `k`-fold delooping of a finite commutative monoid has, in its
value at `⟨m⟩`, as many objects as there are `m`-tuples of elements of the monoid. -/
theorem card_obj_loopGamma_bar [Finite A] (k : ℕ)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj (0 : ℕ)).Obj) (m : ℕ) :
    Nat.card ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).obj m).Obj =
      Nat.card A ^ m :=
  (Nat.card_eq_of_bijective _ (loopBarLabel_bijective A k e m)).trans (by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin])

/-- The value at `⟨2⟩` of the `2`-fold looping of the `2`-fold delooping of the cyclic group of
order `3` has exactly nine objects. -/
theorem card_obj_loopGamma_two_bar_zmod_three
    (e : (((barGamma (0 + 2)).obj (AddCommMonCat.of (ZMod 3))).obj (0 : ℕ)).Obj) :
    Nat.card ((loopGamma 2 (n := 0) ((barGamma (0 + 2)).obj (AddCommMonCat.of (ZMod 3)))
      e).obj (2 : ℕ)).Obj = 9 :=
  (card_obj_loopGamma_bar (ZMod 3) 2 e 2).trans (by rw [Nat.card_zmod]; rfl)

/-- In the `k`-fold looping of the `k`-fold delooping of a commutative monoid, a morphism `f` of
`Γ` acts on objects by pushing their tuples of labels forward along `f`: the entry at `j` of the
image is the sum of the entries over the fibre of `f` at `j`. -/
theorem loopBarLabel_map (k : ℕ)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj (0 : ℕ)).Obj) {m m' : ℕ}
    (f : @Quiver.Hom SegalGamma _ m m')
    (u : ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).obj m).Obj) :
    loopBarLabel A k e m'
        (objMap ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).map f)
          u) =
      gammaPush f.hom.toFun (loopBarLabel A k e m u) := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) u)
    (iteratedLoopingMap_toCell k (((barGamma (0 + k)).obj (AddCommMonCat.of A)).map f)
      (objMap_map_gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e f) (zeroIndex 0))
  have h' : loopBarCell A k e m'
      (objMap ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).map f)
        u) = gammaPush f.hom.toFun (loopBarCell A k e m u) :=
    h.trans (barGamma.obj_map_app A f _ _)
  unfold loopBarLabel
  rw [h']
  exact gammaPush_map _ _ _

/-- In the `k`-fold looping of the `k`-fold delooping of a commutative monoid, the fold map
`⟨2⟩ ⟶ ⟨1⟩` adds the two labels of an object: the symmetric monoidal structure of the looping is
the addition of the monoid, for every `k`. -/
theorem loopBarLabel_map_fold (k : ℕ)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj (0 : ℕ)).Obj)
    (u : ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).obj
      (2 : ℕ)).Obj) :
    loopBarLabel A k e 1
        (objMap ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).map
          SegalGamma.fold) u) =
      fun _ => loopBarLabel A k e 2 u 0 + loopBarLabel A k e 2 u 1 := by
  rw [loopBarLabel_map]
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [gammaPush, Fin.sum_univ_two, SegalGamma.fold]

variable {A}

/-- The map of `k`-fold loopings induced by a homomorphism `φ` of commutative monoids, regarded
as a symmetric monoidal functor between their `k`-fold deloopings, acts on the objects of the
loopings by applying `φ` to every label. -/
theorem loopBarLabel_loopGammaMap (φ : A →+ B) (k : ℕ)
    {e : (((barGamma (0 + k)).obj (AddCommMonCat.of A)).obj (0 : ℕ)).Obj}
    {e' : (((barGamma (0 + k)).obj (AddCommMonCat.of B)).obj (0 : ℕ)).Obj}
    (h : ((((barGamma (0 + k)).map (AddCommMonCat.ofHom φ)).app (0 : ℕ)).app
      (op fun _ : Fin (0 + k) => ⦋0⦌)).app (op ⦋0⦌) e = e') (m : ℕ)
    (u : ((loopGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of A)) e).obj m).Obj) :
    loopBarLabel B k e' m
        (objMap ((loopGammaMap k (n := 0) ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ))
          h).app m) u) =
      φ ∘ loopBarLabel A k e m u := by
  have h₁ := congrArg (fun ψ => ψ.app (op ⦋0⦌) u)
    (iteratedLoopingMap_toCell k (((barGamma (0 + k)).map (AddCommMonCat.ofHom φ)).app m)
      (objMap_app_gammaBase_of_eq ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ)) h m)
      (zeroIndex 0))
  have h' : loopBarCell B k e' m
      (objMap ((loopGammaMap k (n := 0) ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ))
        h).app m) u) = boxSubmonoid.map φ _ ∘ loopBarCell A k e m u :=
    h₁.trans (barGamma.map_app_app φ m _ _)
  unfold loopBarLabel
  rw [h']
  rfl

/-- The map of 2-fold loopings induced by the reduction `ℤ/4 → ℤ/2`, regarded as a symmetric
monoidal functor between the 2-fold deloopings, sends the pairs of loops with labels `(3, 2)` and
`(2, 2)` to pairs with labels `(1, 0)` and `(0, 0)`: it is neither constant at the unit nor
injective, and it respects the fold, since the labels of the folded pairs are `1` and `0`. -/
theorem loopBarLabel_loopGammaMap_two_zmod_four
    {e : (((barGamma (0 + 2)).obj (AddCommMonCat.of (ZMod 4))).obj (0 : ℕ)).Obj}
    {e' : (((barGamma (0 + 2)).obj (AddCommMonCat.of (ZMod 2))).obj (0 : ℕ)).Obj}
    (h : ((((barGamma (0 + 2)).map (AddCommMonCat.ofHom
      (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom)).app (0 : ℕ)).app
        (op fun _ : Fin (0 + 2) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    ∃ u v, loopBarLabel (ZMod 4) 2 e 2 u = ![3, 2] ∧ loopBarLabel (ZMod 4) 2 e 2 v = ![2, 2] ∧
      let Φ := (loopGammaMap 2 (n := 0) ((barGamma (0 + 2)).map (AddCommMonCat.ofHom
        (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom)) h).app (2 : ℕ)
      let fold := (loopGamma 2 (n := 0) ((barGamma (0 + 2)).obj
        (AddCommMonCat.of (ZMod 2))) e').map SegalGamma.fold
      loopBarLabel (ZMod 2) 2 e' 2 (objMap Φ u) = ![1, 0] ∧
        loopBarLabel (ZMod 2) 2 e' 2 (objMap Φ v) = ![0, 0] ∧
        loopBarLabel (ZMod 2) 2 e' 1 (objMap fold (objMap Φ u)) = ![1] ∧
        loopBarLabel (ZMod 2) 2 e' 1 (objMap fold (objMap Φ v)) = ![0] := by
  obtain ⟨u, hu⟩ := (loopBarLabel_bijective (ZMod 4) 2 e 2).2 ![3, 2]
  obtain ⟨v, hv⟩ := (loopBarLabel_bijective (ZMod 4) 2 e 2).2 ![2, 2]
  refine ⟨u, v, hu, hv, ?_⟩
  intro Φ fold
  have hΦ : ∀ w, loopBarLabel (ZMod 2) 2 e' 2 (objMap Φ w) =
      (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom ∘
        loopBarLabel (ZMod 4) 2 e 2 w :=
    fun w => loopBarLabel_loopGammaMap _ 2 h 2 w
  have hfold : ∀ w, loopBarLabel (ZMod 2) 2 e' 1 (objMap fold w) =
      fun _ => loopBarLabel (ZMod 2) 2 e' 2 w 0 + loopBarLabel (ZMod 2) 2 e' 2 w 1 :=
    fun w => loopBarLabel_map_fold (ZMod 2) 2 e' w
  rw [hfold, hfold, hΦ, hΦ, hu, hv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Bar

/-! ### The Segal maps of a looping -/

section Segal

variable {n : ℕ}

/-- Looping respects the Segal maps. Let `A` be a functor from `Γ` to (n+k)-uple simplicial
spaces with Kan levels. If in every level the map from `A⟨m⟩` to the `m`-fold product of `A⟨1⟩`
induced by the `m` Segal morphisms is a weak homotopy equivalence, then so is, in every level,
the corresponding map of the `k`-fold looping of `A` at any object of `A⟨0⟩`. -/
theorem isWeakEquivalence_pi_lift_loopGamma_map_segalMorphism (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (m : ℕ)
    (h : ∀ M, IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Limits.Pi.lift fun β : Fin m =>
      ((loopGamma k A e).map (SegalGamma.segalMorphism m β)).app K) :=
  isWeakEquivalence_pi_lift_iteratedLoopingMap_app k
    (fun β => A.map (SegalGamma.segalMorphism m β)) (fun _ => objMap_map_gammaBase A e _)
    (kA _) (fun _ => kA _) h K

/-- The looping of a symmetric monoidal fold Segal space is symmetric monoidal (Example 3.10 of
Calaque and Scheimbauer): the `k`-fold looping of a symmetric monoidal (n+k)-fold Segal space
`A`, at the images of any object `e` of `A⟨0⟩`, is a symmetric monoidal n-fold Segal space. -/
theorem isSymmetricMonoidal_loopGamma {k : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) : IsSymmetricMonoidal (loopGamma k A e) :=
  hA.loopGamma e

/-- A real example: the `k`-fold looping of the `Γ`-object of the (n+k)-fold bar construction of
a commutative monoid, a symmetric monoidal (n+k)-fold Segal space, is a symmetric monoidal
n-fold Segal space. -/
theorem isSymmetricMonoidal_loopGamma_bar (A : Type u) [AddCommMonoid A] (k : ℕ)
    (e : (((barGamma (n + k)).obj (AddCommMonCat.of A)).obj (0 : ℕ)).Obj) :
    IsSymmetricMonoidal (loopGamma k ((barGamma (n + k)).obj (AddCommMonCat.of A)) e) :=
  (isSymmetricMonoidal_barGamma A).loopGamma e

/-- Remark 2.18 of the source for loopings of `Γ`-objects: if a value `A⟨m⟩` is an m'-hybrid
(n+k)-fold Segal space, then the value at `⟨m⟩` of the `k`-fold looping of `A` is an
(m'-k)-hybrid n-fold Segal space; if `A⟨m⟩` is complete, the case `m' = 0`, so is the value of
the looping. -/
theorem isHybrid_loopGamma_obj (k : ℕ) {m' : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (hA : IsHybrid m' (A.obj m)) :
    IsHybrid (m' - k) ((loopGamma k A e).obj m) :=
  isHybrid_iteratedLooping k hA _

/-- Remark 3.16 of the source for loopings of `Γ`-objects: if the levels of a value `A⟨m⟩` are
Kan complexes and `A⟨m⟩` is `j`-connected for every `j < k`, then the cell map `c` from each
level `K` of the value at `⟨m⟩` of the `k`-fold looping of `A` to the level
`(A⟨m⟩)_{1, …, 1, K}` with `k` entries `1` is a weak homotopy equivalence. -/
theorem exists_isWeakEquivalence_loopGamma_obj_toCell (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (kA : ∀ M, SSet.KanComplex ((A.obj m).obj M))
    (hA : ∀ j < k, IsJConnected j (A.obj m)) (K : Fin n → SimplexCategory) :
    ∃ c : ((loopGamma k A e).obj m).obj (op K) ⟶ (A.obj m).obj (op (loopIndex k K)),
      c = iteratedLooping.toCell k (A.obj m) (gammaBase A e m) K ∧ IsWeakEquivalence c :=
  ⟨_, rfl, isWeakEquivalence_toCell_of_isJConnected k (A.obj m) kA hA _ K⟩

/-- Example 2.19 of the source for loopings of `Γ`-objects: every value of the looping of the
constant `Γ`-object on a Kan complex `S`, viewed as a constant diagram in `n + 1` directions, is
the space of loops of `S` at the base point `x`, the homotopy fibre product of the point `x`
with itself. There is a map from the constant diagram on that space to the value at `⟨m⟩` that
is a weak homotopy equivalence in every level. -/
theorem exists_isWeakEquivalence_loops_to_loopGamma_const_obj (n : ℕ) (S : SSet.{u})
    [SSet.KanComplex S] (x : S _⦋0⦌) (m : SegalGamma) :
    ∃ φ : NUpleSimplicialSpace.const n
          (hoPullback (SSet.const x : Δ[0] ⟶ S) (SSet.const x : Δ[0] ⟶ S)) ⟶
        (loopGamma 1 ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const (n + 1) S))
          x).obj m,
      ∀ k : Fin n → SimplexCategory, IsWeakEquivalence (φ.app (op k)) :=
  let ⟨φ, h⟩ := exists_isWeakEquivalence_loops_to_looping_const n S x
  ⟨φ, fun k => (h k).1⟩

end Segal

/-! ### Equivalences and completions of loopings -/

section Equiv

variable {n k : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- Loopings of equivalent `Γ`-objects are equivalent: a map of `Γ`-objects with Kan levels that
is a weak homotopy equivalence in every level of every value induces one on loopings. -/
theorem isWeakEquivalence_loopGammaMap (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj}
    {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (kA : ∀ m M, SSet.KanComplex ((A.obj m).obj M))
    (kA' : ∀ m M, SSet.KanComplex ((A'.obj m).obj M))
    (hZ : ∀ m M, IsWeakEquivalence ((Z.app m).app M)) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((loopGammaMap k Z h).app m).app K) :=
  isWeakEquivalence_iteratedLoopingMap_app k (Z.app m) _ (kA m) (kA' m) (hZ m) K

/-- Looping commutes with completion (Lemma 2.22 of the source): where a map of `Γ`-objects
exhibits a completion of a value, the induced map of loopings exhibits a completion of the value
of the looping. -/
theorem isCompletion_loopGammaMap_app (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj}
    {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (m : SegalGamma) (hZ : IsCompletion (Z.app m)) :
    IsCompletion ((loopGammaMap k Z h).app m) :=
  hZ.iteratedLoopingMap k _

/-- Looping commutes with hybrid completion (Lemma 2.22 of the source): where a map of `Γ`-objects
exhibits the `k`-hybrid completion of a value, the completion in the directions that are not looped,
the induced map of `k`-fold loopings exhibits a completion of the value of the looping. -/
theorem isCompletion_loopGammaMap_app_of_isHybridCompletion (Z : A ⟶ A')
    {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (m : SegalGamma) (hZ : FurtherTheorems.MonoidalTower.IsHybridCompletion k (Z.app m)) :
    IsCompletion ((loopGammaMap k Z h).app m) :=
  isCompletion_iteratedLoopingMap_of_forall_isCompletion k hZ.1.1 hZ.2.1 hZ.2.2 _

end Equiv

section Component

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Looping at an object sees only the arrows from that object to itself (compare Lemma 3.31 of
the source): a fully faithful functor induces a bijection of the objects of the loopings of the
constant `Γ`-objects on the nerves. -/
theorem bijective_loopGammaMap_const_of_fullyFaithful (F : C ⥤ D) [F.Full] [F.Faithful] (x : C)
    (m : SegalGamma) :
    Function.Bijective (objMap
      ((loopGammaMap 1 (n := 0)
        (A := (Functor.const SegalGamma).obj (discreteSpace.obj (nerve C)))
        (A' := (Functor.const SegalGamma).obj (discreteSpace.obj (nerve D)))
        ((Functor.const SegalGamma).map (discreteSpace.map (nerveMap F)))
        (e := nerveEquiv.symm x) (e' := nerveEquiv.symm (F.obj x))
        (nerveMap_app_nerveEquiv_symm F x)).app m)) := by
  have key : Function.Bijective (objMap (iteratedLoopingMap 1 (n := 0)
      (discreteSpace.map (nerveMap F)) (x := nerveEquiv.symm x)
      (y := nerveEquiv.symm (F.obj x)) (nerveMap_app_nerveEquiv_symm F x))) := by
    refine ⟨fun u v huv => (loopingNerveEquiv x).injective (F.map_injective ?_), fun w => ?_⟩
    · rw [← loopingNerveEquiv_iteratedLoopingMap, ← loopingNerveEquiv_iteratedLoopingMap, huv]
    · obtain ⟨f, hf⟩ := F.map_surjective (loopingNerveEquiv (F.obj x) w)
      refine ⟨(loopingNerveEquiv x).symm f, (loopingNerveEquiv (F.obj x)).injective ?_⟩
      rw [loopingNerveEquiv_iteratedLoopingMap, Equiv.apply_symm_apply, hf]
  exact key

/-- Value. The inclusion of the group `ℤˣ` into its disjoint union with a point induces a
bijection of the loopings at the object of the group, although it is not a bijection on
arrows. -/
theorem bijective_loopGammaMap_const_sum_inl (m : SegalGamma) :
    Function.Bijective (objMap
      ((loopGammaMap 1 (n := 0)
        (A := (Functor.const SegalGamma).obj (discreteSpace.obj (nerve (SingleObj ℤˣ))))
        (A' := (Functor.const SegalGamma).obj
          (discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1}))))
        ((Functor.const SegalGamma).map (discreteSpace.map (nerveMap
          (Sum.inl_ (SingleObj ℤˣ) (Discrete PUnit.{1})))))
        (e := nerveEquiv.symm (SingleObj.star ℤˣ))
        (e' := nerveEquiv.symm (Sum.inl (SingleObj.star ℤˣ)))
        (nerveMap_app_nerveEquiv_symm _ _)).app m)) :=
  have : (Sum.inl_ (SingleObj ℤˣ) (Discrete PUnit.{1})).Full := ⟨fun f => ⟨f.down, rfl⟩⟩
  have : (Sum.inl_ (SingleObj ℤˣ) (Discrete PUnit.{1})).Faithful :=
    ⟨fun h => congrArg ULift.down h⟩
  bijective_loopGammaMap_const_of_fullyFaithful _ _ m

end Component

/-! ### The first direction is looped -/

section Direction

/-- Value. Looping uses the first of the directions: for the constant `Γ`-object on the group
`ℤˣ` placed in the first of two directions and constant in the second, the looping at the
object of the group has two objects in every value. -/
theorem card_obj_loopGamma_const_extension_units (m : SegalGamma) :
    Nat.card ((loopGamma 1 (n := 1) ((Functor.const SegalGamma).obj
      (discreteSpace.obj (nerve (SingleObj ℤˣ))).extension)
      (nerveEquiv.symm (SingleObj.star ℤˣ))).obj m).Obj = 2 :=
  card_looping_extension_nerve_units (zeroIndex 1)

/-- Value. A map of `Γ`-objects that acts only in the first direction is seen by looping: the
homomorphism from `ℤˣ` to the trivial group, placed in the first of two directions, induces a map
of loopings that identifies the two objects. -/
theorem not_injective_loopGammaMap_const_extension_units (m : SegalGamma) :
    ¬ Function.Injective (objMap
      ((loopGammaMap 1 (n := 1)
        (A := (Functor.const SegalGamma).obj (discreteSpace.obj (nerve (SingleObj ℤˣ))).extension)
        (A' := (Functor.const SegalGamma).obj
          (discreteSpace.obj (nerve (Discrete PUnit.{1}))).extension)
        ((Functor.const SegalGamma).map (Functor.whiskerLeft (initFunctor 1).op
          (discreteSpace.map (nerveMap ((Functor.const (SingleObj ℤˣ)).obj
            (Discrete.mk PUnit.unit))))))
        (e := nerveEquiv.symm (SingleObj.star ℤˣ))
        (e' := nerveEquiv.symm (Discrete.mk PUnit.unit))
        (nerveMap_app_nerveEquiv_symm _ _)).app m)) := by
  intro h
  let E := loopingExtensionNerveEquiv (SingleObj.star ℤˣ) (zeroIndex 1)
  have : Subsingleton (iteratedLooping 1 (n := 1)
      (discreteSpace.obj (nerve (Discrete PUnit.{1}))).extension
      (nerveEquiv.symm (Discrete.mk PUnit.unit))).Obj :=
    (loopingExtensionNerveEquiv (Discrete.mk PUnit.unit) (zeroIndex 1)).subsingleton
  have h1 := congrArg E (h (a₁ := E.symm (1 : ℤˣ)) (a₂ := E.symm (-1 : ℤˣ))
    (this.elim _ _))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  exact absurd h1 (show ¬ ((1 : ℤˣ) = -1) by decide)

end Direction

/-! ### Looping sees what lies over the base object -/

section Part

variable {n : ℕ}

/-- Lemma 3.31 of the source: looping sees only the part over the base object. For a functor `A`
out of `Γ` with Kan levels, `basedPartGamma A e` is valued in the homotopy fibres of the vertices
of `A⟨m⟩` over the image of `e`; its projection to `A` sends the chosen object to `e` and induces
a weak homotopy equivalence on every level of every `(k+1)`-fold looping. -/
theorem isWeakEquivalence_loopGammaMap_part (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + (k + 1))) (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((loopGammaMap (k + 1) (basedPartGammaι (n := n + k) A e)
      (objMap_basedPartGammaι_basedPartGammaPt (n := n + k) A e)).app m).app K) :=
  isWeakEquivalence_loopGammaMap_basedPartGammaι k A e kA m K

/-- The part over the base object is connected: the projection of each of its levels with first
index `0` to the point is a weak homotopy equivalence. -/
theorem isWeakEquivalence_basedPartGamma_zero_snd
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : (A.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (hoPullback.snd
      ((coskVertices (A.obj m)).app (op ((consFunctor n).obj (⦋0⦌, K))))
      ((coskPoint (A.obj m) (gammaBase A e m)).app (op ((consFunctor n).obj (⦋0⦌, K))))) :=
  isWeakEquivalence_basedPart_zero_snd (gammaBase A e m) K

end Part

/-! ### The functor of homotopy categories of a map of loopings -/

section HoFunctor

variable {k : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + k)}

/-- A map of symmetric monoidal (1+k)-fold Segal spaces induces a symmetric monoidal functor
between the homotopy categories of their `k`-fold loopings: after one takes homotopy categories
at `⟨1⟩`, the map of loopings is braided monoidal for their symmetric monoidal structures. -/
theorem nonempty_braided_hoCat_map_loopGammaMap (hA : IsSymmetricMonoidal A)
    (hA' : IsSymmetricMonoidal A') (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj}
    {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (0 + 1 + k) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    let _ := (hoSymmMonoidal (hA.loopGamma (k := k) e)).1
    let _ := (hoSymmMonoidal (hA.loopGamma (k := k) e)).2
    let _ := (hoSymmMonoidal (hA'.loopGamma (k := k) e')).1
    let _ := (hoSymmMonoidal (hA'.loopGamma (k := k) e')).2
    Nonempty (hoCat.map ((loopGammaMap k (n := 0 + 1) Z h).app (1 : ℕ))).Braided :=
  @InducedComparisons.nonempty_braided_map _ _
    (hoSymmMonoidal (hA.loopGamma (k := k) e)).1 (hoSymmMonoidal (hA.loopGamma (k := k) e)).2
    (hoSymmMonoidal_nonempty_comparisons _) (hA.loopGamma (k := k) e)
    (hoSymmMonoidal (hA'.loopGamma (k := k) e')).1 (hoSymmMonoidal (hA'.loopGamma (k := k) e')).2
    (hoSymmMonoidal_nonempty_comparisons _) (loopGammaMap k (n := 0 + 1) Z h)

end HoFunctor

/-! ### The choice of the base object -/

section Choice

variable {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- The looping does not depend on the base object within its path component. Let `A` be a
functor from `Γ` to (n+k)-uple simplicial spaces with Kan levels, and let `e`, `e'` be two
objects of `A⟨0⟩` in the same path component of the space of objects. Then the `k`-fold
loopings of `A` at `e` and at `e'` are joined by a span of maps of functors out of `Γ` that are
weak homotopy equivalences in every level of every value. -/
theorem exists_loopGamma_span_of_π₀_mk_eq
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) {e e' : (A.obj (0 : ℕ)).Obj}
    (h : SSet.π₀.mk e = SSet.π₀.mk e') :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : B ⟶ loopGamma k A e)
      (q : B ⟶ loopGamma k A e'),
      (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((q.app m).app K) :=
  exists_loopGamma_span k A kA h

/-- Different choices of the unit give equivalent loopings (Example 3.10 of Calaque and
Scheimbauer): for a symmetric monoidal (n+k)-fold Segal space `A`, the space of objects of
`A⟨0⟩` is weakly contractible, and the `k`-fold loopings of `A` at any two objects `e`, `e'` of
`A⟨0⟩` are joined by a span of maps of functors out of `Γ` that are weak homotopy equivalences
in every level of every value. -/
theorem exists_loopGamma_span_of_isSymmetricMonoidal (hA : IsSymmetricMonoidal A)
    (e e' : (A.obj (0 : ℕ)).Obj) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : B ⟶ loopGamma k A e)
      (q : B ⟶ loopGamma k A e'),
      (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((q.app m).app K) :=
  hA.exists_loopGamma_span e e'

end Choice

end LoopGammaSanity

end HigherCat
