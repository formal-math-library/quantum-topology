import Canon.InfinityCat.FinPointedSmash
import Canon.InfinityCat.LeftModuleOperad
import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.CategoryTheory.Category.ReflQuiv

/-!
# The envelope of the left module operad

The left module operad `LM` has two colours, the algebra colour `𝔞` and the module colour `𝔪`.  Its
objects are the words of colours, and those of its symmetric monoidal envelope the finite families
of words.

## Main definitions

* `ChainFactorization.ModuleFamily`, `ChainFactorization.moduleEnvelope`: the symmetric monoidal
  envelope of the left module operad.
* `ChainFactorization.ModuleWord`, `ChainFactorization.ModuleWord.proj`: the left module operad
  inside its envelope.
* `ChainFactorization.smashProj`: the smash product of two maps to pointed finite sets.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

/-- A finite family, indexed by `Fin card`, of objects of the left module operad: an object
`(⟨n⟩, S)` of it together with the index of the member to which each of its points belongs,
which is an active map from `⟨n⟩` to `⟨card⟩`. -/
structure ModuleFamily : Type u where
  /-- The number of members. -/
  card : ℕ
  /-- All the points, those of the members together, with the marked ones. -/
  points : leftModuleOperad.Pair
  /-- The member to which a point belongs. -/
  index : Fin points.1 → Fin card

namespace ModuleFamily

/-- A morphism of families: a morphism `f` of the left module operad between the objects of
points and a pointed map `α` of the indices, such that a point of the member `a` is discarded by
`f` if `α a` is the base point and is otherwise sent into the member `α a`. -/
def Hom (X Y : ModuleFamily.{u}) : Type :=
  {f : leftModuleOperad.Pair.Hom X.points Y.points × (Fin X.card → Option (Fin Y.card)) //
    ∀ i, f.2 (X.index i) = (f.1.map i).map Y.index}

/-- The category of families, in which morphisms are composed componentwise. -/
instance category : Category.{0} ModuleFamily.{u} where
  Hom := Hom
  id X := ⟨(leftModuleOperad.Pair.Hom.id _, some), fun _ => rfl⟩
  comp {X Y Z} f g := ⟨(leftModuleOperad.Pair.Hom.comp f.1.1 g.1.1,
      fun a => (f.1.2 a).bind g.1.2), fun i => by
    change (f.1.2 (X.index i)).bind g.1.2 = ((f.1.1.map i).bind g.1.1.map).map Z.index
    rw [f.2 i]
    cases f.1.1.map i with
    | none => rfl
    | some j => exact g.2 j⟩
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp (obj := leftModuleOperad.Pair) f.1.1) rfl)
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id (obj := leftModuleOperad.Pair) f.1.1)
    (funext fun a => Option.bind_fun_some (f.1.2 a)))
  assoc f g h := Subtype.ext (Prod.ext
    (Category.assoc (obj := leftModuleOperad.Pair) f.1.1 g.1.1 h.1.1)
    (funext fun a => Option.bind_assoc (f.1.2 a) _ _))

/-- The functor to pointed finite sets that keeps the indices of a family. -/
def indexFunctor : ModuleFamily.{u} ⥤ FinPtd.{u} where
  obj X := FinPtd.of X.card
  map f := f.1.2

/-- The family with one member, which is the module colour. -/
def module : ModuleFamily.{u} :=
  ⟨1, leftModuleOperad.Pair.mk 1 Set.univ, fun _ => 0⟩

/-- A family of objects of the left module operad is a *word* of colours if each of its members is a
single colour, so that the points are numbered by the members. -/
def IsWord : ObjectProperty ModuleFamily.{u} := fun X =>
  Function.Bijective X.index

end ModuleFamily

/-- The symmetric monoidal envelope of the ∞-operad `LM` of left modules, as a map to the nerve
of pointed finite sets: the nerve of the category of finite families of objects of `LM`, that
is of objects `(⟨n⟩, S)` with an active map from `⟨n⟩` to `⟨card⟩`, a morphism being a morphism
of `LM` over a map of the indices.  A vertex over `⟨1⟩` is an object of `LM`, and the tensor
product puts two of them side by side.  Over pointed finite sets this is isomorphic to the fibre
product of Construction 2.2.4.1: `ChainFactorization.exists_iso_moduleEnvelope`.

See more: lurie-ha p.211
See more: lurie-ha p.212
Convention: an active map is stored as a function between the points other than the base point; as `LM` is the nerve of a category, its envelope is the nerve of the category of such pairs. -/
def moduleEnvelope : nerve ModuleFamily.{u} ⟶ NFin.{u} :=
  nerveMap ModuleFamily.indexFunctor

/-- The category of words of colours, which is the category `LM^⊗` of the left module operad. -/
abbrev ModuleWord : Type u :=
  ModuleFamily.IsWord.{u}.FullSubcategory

namespace ModuleWord

/-- The ∞-operad `LM^⊗` of left modules: the nerve of the category of words with its map to the
nerve of pointed finite sets, which sends a word to the set of its letters. -/
def proj : nerve ModuleWord.{u} ⟶ NFin.{u} :=
  nerveMap (ModuleFamily.IsWord.ι ⋙ ModuleFamily.indexFunctor)

/-- The module colour `𝔪`, as a word. -/
def module : ModuleWord.{u} :=
  ⟨ModuleFamily.module, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
    fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩

end ModuleWord

/-! ### The smash product -/

/-- The smash product on the nerve of pointed finite sets: on simplices, that of two chains of
pointed maps term by term. -/
def smashNFin : NFin.{u} ⊗ NFin.{u} ⟶ NFin.{u} where
  app _ := ↾fun x => Functor.prod' x.1 x.2 ⋙ FinPtd.smash
  naturality _ _ _ := rfl

variable {C D : SSet.{u}}

/-- The map `(x, y) ↦ r x ∧ p y` to pointed finite sets of a product, for maps `r` and `p` to
pointed finite sets. -/
def smashProj (r : C ⟶ NFin.{u}) (p : D ⟶ NFin.{u}) : C ⊗ D ⟶ NFin.{u} :=
  (r ⊗ₘ p) ≫ smashNFin

end ChainFactorization
