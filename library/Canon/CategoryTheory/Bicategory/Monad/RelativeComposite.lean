import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Separable monads, their identity bimodules and relative composites

The three notions from which the idempotent completion of a bicategory is built: separable
monads (its objects), a monad regarded as a bimodule over itself (its identities), and the
relative composite of two bimodules over the separable monad between them (its composition).

Every object of the bicategory gives a separable monad, its identity, and every 1-morphism a
bimodule between identity monads.

## Main definitions

* `SeparableMonad B`: a monad with a bimodule section of its multiplication.
* `MonadBimod.regular p`: the monad `p` as a bimodule over itself.
* `MonadBimod.RelativeComposite`: a splitting of the idempotent of two composable bimodules,
  with the induced actions.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

variable (B) in
/-- An object of the idempotent completion of `B`: a monad in `B` that is separable, that is,
whose multiplication has a section which is a map of bimodules.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.101
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
structure SeparableMonad where
  /-- The object that the monad lies on. -/
  obj : B
  /-- The 1-morphism of the monad. -/
  p : obj ⟶ obj
  /-- The unit and the multiplication, with the monad laws. -/
  [monObj : MonObj p]
  /-- A bimodule section of the multiplication exists; no section is part of the data. -/
  separable : Nonempty (SeparabilitySection p)

/-- The monad structure of a separable monad. -/
instance (P : SeparableMonad B) : MonObj P.p := P.monObj

namespace MonadBimod

/-- The monad `p` as a `p`–`p`-bimodule, both actions being the multiplication: the identity
1-morphism of `p` in the idempotent completion.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.101
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
@[reducible]
def regular {a : B} (p : a ⟶ a) [MonObj p] : MonadBimod p p where
  X := p
  actDom := monadMul p
  actCod := monadMul p
  one_actDom := by erw [MonObj.one_mul p]; exact Iso.inv_hom_id _
  mul_actDom := MonObj.mul_assoc p
  actCod_one := by erw [MonObj.mul_one p]; exact Iso.inv_hom_id _
  actCod_assoc := by
    rw [show monadMul p ▷ p ≫ monadMul p = _ from MonObj.mul_assoc p]
    exact (Iso.inv_hom_id_assoc (α_ p p p) _).symm
  middle_assoc := MonObj.mul_assoc p

/-- `K` is the relative composite of a `p`–`q`-bimodule `M` and a `q`–`r`-bimodule `N` over the
section `Δ` of the monad in the middle: a splitting `π`, `ι` of the idempotent of the pair on
`M.X ≫ N.X` (which is `N ∘ M`), the outer monads acting on `K` through `ι` and `π`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.101
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
structure RelativeComposite {a b c : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q]
    {r : c ⟶ c} [MonObj r] (Δ : SeparabilitySection q) (M : MonadBimod p q)
    (N : MonadBimod q r) (K : MonadBimod p r) where
  /-- The projection onto the relative composite. -/
  π : M.X ≫ N.X ⟶ K.X
  /-- The inclusion of the relative composite. -/
  ι : K.X ⟶ M.X ≫ N.X
  /-- The inclusion is a section of the projection. -/
  ι_π : ι ≫ π = 𝟙 K.X
  /-- The two split the idempotent of the pair. -/
  π_ι : π ≫ ι = relIdem Δ M.toMonadLMod N.toMonadRMod
  /-- The first monad acts on the relative composite through `M`. -/
  actDom_eq : K.actDom = p ◁ ι ≫ (α_ p M.X N.X).inv ≫ M.actDom ▷ N.X ≫ π
  /-- The last monad acts on the relative composite through `N`. -/
  actCod_eq : K.actCod = ι ▷ r ≫ (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod ≫ π

end MonadBimod

/-- The identity 1-morphism of an object as a monad. -/
instance SeparableMonad.instMonObjId (a : B) : MonObj (𝟙 a) :=
  inferInstanceAs (MonObj (MonoidalCategory.tensorUnit (a ⟶ a)))

/-- The object of the idempotent completion given by an object of `B`: its identity monad, the
inverse unitor being the section. -/
abbrev SeparableMonad.trivial (a : B) : SeparableMonad B where
  obj := a
  p := 𝟙 a
  separable := ⟨{
    sec := (λ_ (𝟙 a)).inv
    sec_mul := Iso.inv_hom_id _
    mul_sec_dom := by
      change (λ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv = 𝟙 a ◁ (λ_ (𝟙 a)).inv ≫ (α_ _ _ _).inv ≫
        (λ_ (𝟙 a)).hom ▷ 𝟙 a
      bicategory
    mul_sec_cod := by
      change (λ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv = (λ_ (𝟙 a)).inv ▷ 𝟙 a ≫ (α_ _ _ _).hom ≫
        𝟙 a ◁ (λ_ (𝟙 a)).hom
      bicategory }⟩

namespace MonadBimod

open SeparableMonad

/-- A 1-morphism of `B` as a bimodule between identity monads, acted on by the unitors. -/
@[reducible]
def ofHom {a b : B} (f : a ⟶ b) : MonadBimod (trivial a).p (trivial b).p where
  X := f
  actDom := (λ_ f).hom
  one_actDom := by change (λ_ f).inv ≫ 𝟙 (𝟙 a) ▷ f ≫ (λ_ f).hom = 𝟙 f; bicategory
  mul_actDom := by
    change (λ_ (𝟙 a)).hom ▷ f ≫ (λ_ f).hom = (α_ _ _ _).hom ≫ 𝟙 a ◁ (λ_ f).hom ≫ (λ_ f).hom
    bicategory
  actCod := (ρ_ f).hom
  actCod_one := by change (ρ_ f).inv ≫ f ◁ 𝟙 (𝟙 b) ≫ (ρ_ f).hom = 𝟙 f; bicategory
  actCod_assoc := by
    change f ◁ (λ_ (𝟙 b)).hom ≫ (ρ_ f).hom = (α_ _ _ _).inv ≫ (ρ_ f).hom ▷ 𝟙 b ≫ (ρ_ f).hom
    bicategory
  middle_assoc := by
    change (λ_ f).hom ▷ 𝟙 b ≫ (ρ_ f).hom = (α_ _ _ _).hom ≫ 𝟙 a ◁ (ρ_ f).hom ≫ (λ_ f).hom
    bicategory

/-- A 2-morphism of `B` as a map of bimodules between identity monads. -/
def ofHomMap {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : ofHom f ⟶ ofHom g where
  hom := η
  commDom := (leftUnitor_naturality η).symm
  commCod := (rightUnitor_naturality η).symm

@[simp]
theorem ofHomMap_hom {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : (ofHomMap η).hom = η := rfl

end MonadBimod

end CategoryTheory.Bicategory
