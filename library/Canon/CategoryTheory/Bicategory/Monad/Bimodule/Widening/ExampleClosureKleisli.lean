import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder

namespace CategoryTheory.Bicategory.ClosureKleisliExample

open CategoryTheory Bicategory

/-- The poset `ℕ` as an object of the bicategory `Cat`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
abbrev nat : Cat.{0, 0} := Cat.of ℕ

/-- The hom-sets of the poset category `ℕ` have at most one element.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
instance instSubsingletonHomNat (a b : nat) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (ULift (PLift (@LE.le ℕ _ a b))))

/-- The number `n`, as an object of the poset category `ℕ`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
def pt (n : ℕ) : nat := n

/-- The successor `m + 1` of an object `m` of the poset category `ℕ`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
def nxt (m : nat) : nat := Nat.succ m

/-- A monotone map `ℕ → ℕ`, as an endo-1-morphism of `ℕ` in `Cat`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
def ofMono (f : ℕ → ℕ) (hf : Monotone f) : nat ⟶ nat := (Monotone.functor hf).toCatHom

/-- A 2-morphism between monotone endomaps of `ℕ`, from a pointwise inequality.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
def le2 {F G : nat ⟶ nat}
    (h : ∀ n : ℕ, @LE.le ℕ _ (F.toFunctor.obj n) (G.toFunctor.obj n)) : F ⟶ G :=
  ⟨{ app := fun n => ULift.up (PLift.up (h n))
     naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩

/-- Two parallel 2-morphisms between endomaps of `ℕ` are equal: the hom-categories are thin.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
theorem thin {F G : nat ⟶ nat} (η θ : F ⟶ G) : η = θ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))

/-- The left adjoint `l : n ↦ n - 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99. This is the left adjoint of the adjunction on the poset `ℕ` used there to
build a Kleisli object.

Catalogue: qt-def-kleisli-object. -/
def lo : nat ⟶ nat := ofMono (fun n => n - 1) fun _ _ h => Nat.sub_le_sub_right h 1

/-- The right adjoint `r : n ↦ n + 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99. This is the right adjoint of the adjunction on the poset `ℕ` used there to
build a Kleisli object.

Catalogue: qt-def-kleisli-object. -/
def ro : nat ⟶ nat := ofMono (fun n => n + 1) fun _ _ h => Nat.add_le_add_right h 1

/-- The closure monad `p = l ≫ r`, `n ↦ (n - 1) + 1 = max n 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99. Here it is defined as the composite of `lo` and `ro`.

Catalogue: qt-def-kleisli-object. -/
def clo : nat ⟶ nat := lo ≫ ro

/-- The monad structure on `p = max(−, 1)`: unit `n ≤ max n 1`, multiplication the equality
`max (max n 1) 1 = max n 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99. The monoid laws hold automatically because `ℕ` is thin.

Catalogue: qt-def-kleisli-object. -/
instance instMonObjClo : MonObj clo where
  one := le2 fun n => show n ≤ n - 1 + 1 by omega
  mul := le2 fun n => show n - 1 + 1 - 1 + 1 ≤ n - 1 + 1 by omega
  one_mul := thin _ _
  mul_one := thin _ _
  mul_assoc := thin _ _

/-- The right `p`-module `l = (n ↦ n - 1)`, acted on by the equality `l (max n 1) = l n`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99. The module laws hold automatically because `ℕ` is thin.
Catalogue: qt-def-kleisli-object. -/
def predRMod : MonadRMod clo nat where
  X := lo
  actDom := le2 fun n => show n - 1 + 1 - 1 ≤ n - 1 by omega
  one_actDom := thin _ _
  mul_actDom := thin _ _

section Kleisli

variable {x : Cat.{0, 0}}

/-- A functor out of the poset `ℕ` sends parallel arrows to the same arrow.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
theorem map_thin (f : nat ⟶ x) {a b : nat} (k k' : a ⟶ b) :
    f.toFunctor.map k = f.toFunctor.map k' := by
  rw [Subsingleton.elim k k']

/-- The unit law of a right `p`-module `M`, read at the object `n`:
`M (n ≤ p n)` followed by the action at `n` is the identity of `M n`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
theorem one_app (M : MonadRMod clo x) (n : nat) :
    M.X.toFunctor.map ((monadUnit clo).toNatTrans.app n) ≫ M.actDom.toNatTrans.app n =
      𝟙 _ := by
  have h := congrArg (fun t => t.toNatTrans.app n) M.one_actDom
  simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] at h
  exact (Category.id_comp _).symm.trans h

/-- The associativity law of a right `p`-module `M`, read at the object `n`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
theorem mul_app (M : MonadRMod clo x) (n : nat) :
    M.X.toFunctor.map ((monadMul clo).toNatTrans.app n) ≫ M.actDom.toNatTrans.app n =
      M.actDom.toNatTrans.app ((clo).toFunctor.obj n) ≫ M.actDom.toNatTrans.app n := by
  have h := congrArg (fun t => t.toNatTrans.app n) M.mul_actDom
  simp only [Cat.Hom₂.comp_app] at h
  exact h.trans (Category.id_comp _)

/-- The action of a right `p`-module `M` at `n`, followed by `M (n ≤ p n)`, is the identity of
`M (p n)`: the action is an isomorphism, with inverse the image of the unit.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
theorem act_unit (M : MonadRMod clo x) (n : nat) :
    M.actDom.toNatTrans.app n ≫ M.X.toFunctor.map ((monadUnit clo).toNatTrans.app n) =
      𝟙 _ := by
  have e := M.actDom.toNatTrans.naturality ((monadUnit clo).toNatTrans.app n)
  refine e.symm.trans ?_
  rw [Cat.Hom.comp_map, map_thin M.X (clo.toFunctor.map _)
    ((monadUnit clo).toNatTrans.app (clo.toFunctor.obj n))]
  exact one_app M _

/-- A map of right `p`-modules `l ≫ f ⟶ l ≫ g` has the same component at `0` and at `1`
(both objects lie over `l 0 = l 1 = 0`).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
theorem hom_app_one {f g : nat ⟶ x}
    (φ : (predRMod.compFunctor x).obj f ⟶ (predRMod.compFunctor x).obj g) :
    (MonadRMod.Hom.hom φ).toNatTrans.app (pt 1) =
      (MonadRMod.Hom.hom φ).toNatTrans.app (pt 0) := by
  have h := congrArg (fun t => t.toNatTrans.app (pt 0)) (MonadRMod.Hom.comm φ)
  have h' : (𝟙 _ ≫ f.toFunctor.map (predRMod.actDom.toNatTrans.app (pt 0))) ≫
      (MonadRMod.Hom.hom φ).toNatTrans.app (pt 0) =
      (MonadRMod.Hom.hom φ).toNatTrans.app (clo.toFunctor.obj (pt 0)) ≫
      (𝟙 _ ≫ g.toFunctor.map (predRMod.actDom.toNatTrans.app (pt 0))) := h
  erw [Category.id_comp, Category.id_comp,
    map_thin f (predRMod.actDom.toNatTrans.app (pt 0)) (𝟙 _),
    map_thin g (predRMod.actDom.toNatTrans.app (pt 0)) (𝟙 _),
    Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id] at h'
  exact h'.symm

/-- Precomposition with `l` is faithful: a natural transformation `θ : f ⟶ g` is read off
`l ◁ θ` at the objects `m + 1`, since `l (m + 1) = m`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
instance faithful_compFunctor (x : Cat.{0, 0}) : (predRMod.compFunctor x).Faithful where
  map_injective {f g} θ θ' h := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun m => ?_))
    exact congrArg (fun φ : (predRMod.compFunctor x).obj f ⟶ (predRMod.compFunctor x).obj g =>
      (MonadRMod.Hom.hom φ).toNatTrans.app (nxt m)) h

/-- The natural transformation `f ⟶ g` underlying a map of right `p`-modules
`l ≫ f ⟶ l ≫ g`: its component at `m` is the module map's component at `m + 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
def preimageHom {f g : nat ⟶ x}
    (φ : (predRMod.compFunctor x).obj f ⟶ (predRMod.compFunctor x).obj g) : f ⟶ g :=
  ⟨{ app := fun m => (MonadRMod.Hom.hom φ).toNatTrans.app (nxt m)
     naturality := fun m m' k => by
       let K : nxt m ⟶ nxt m' :=
         ULift.up (PLift.up (Nat.succ_le_succ (PLift.down (ULift.down k))))
       have e := (MonadRMod.Hom.hom φ).toNatTrans.naturality K
       exact ((congrArg (· ≫ (MonadRMod.Hom.hom φ).toNatTrans.app (nxt m'))
         (map_thin f k (lo.toFunctor.map K))).trans e).trans
         (congrArg ((MonadRMod.Hom.hom φ).toNatTrans.app (nxt m) ≫ ·)
           (map_thin g (lo.toFunctor.map K) k)) }⟩

/-- Precomposition with `l` is full.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
instance full_compFunctor (x : Cat.{0, 0}) : (predRMod.compFunctor x).Full where
  map_surjective {f g} φ := by
    refine ⟨preimageHom φ, MonadRMod.Hom.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun n => ?_)))⟩
    cases n with
    | zero => exact hom_app_one φ
    | succ k => rfl

/-- Every right `p`-module `M` with codomain `x` is isomorphic to `l ≫ (r ≫ M)`: the action
`M (max n 1) ⟶ M n` is invertible, with inverse `M (n ≤ max n 1)`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
def essIso (M : MonadRMod clo x) : (predRMod.compFunctor x).obj (ro ≫ M.X) ≅ M where
  hom := ⟨(α_ lo ro M.X).inv ≫ M.actDom, by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun n => ?_))
    change (𝟙 _ ≫ M.X.toFunctor.map (ro.toFunctor.map (predRMod.actDom.toNatTrans.app n))) ≫
        (𝟙 _ ≫ M.actDom.toNatTrans.app n) =
      (𝟙 _ ≫ M.actDom.toNatTrans.app (clo.toFunctor.obj n)) ≫ M.actDom.toNatTrans.app n
    erw [Category.id_comp, Category.id_comp, Category.id_comp,
      map_thin M.X (ro.toFunctor.map (predRMod.actDom.toNatTrans.app n))
        ((monadMul clo).toNatTrans.app n)]
    exact mul_app M n⟩
  inv := ⟨(λ_ M.X).inv ≫ monadUnit clo ▷ M.X ≫ (α_ lo ro M.X).hom, by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun n => ?_))
    change M.actDom.toNatTrans.app n ≫
        (𝟙 _ ≫ M.X.toFunctor.map ((monadUnit clo).toNatTrans.app n) ≫ 𝟙 _) =
      (𝟙 _ ≫ M.X.toFunctor.map ((monadUnit clo).toNatTrans.app (clo.toFunctor.obj n)) ≫
        𝟙 _) ≫ (𝟙 _ ≫ M.X.toFunctor.map (ro.toFunctor.map (predRMod.actDom.toNatTrans.app n)))
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id, act_unit, ← Functor.map_comp,
      map_thin M.X ((monadUnit clo).toNatTrans.app (clo.toFunctor.obj n) ≫
        ro.toFunctor.map (predRMod.actDom.toNatTrans.app n)) (𝟙 _), Functor.map_id]
    rfl⟩
  hom_inv_id := by
    refine MonadRMod.Hom.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun n => ?_)))
    change (𝟙 _ ≫ M.actDom.toNatTrans.app n) ≫
      (𝟙 _ ≫ M.X.toFunctor.map ((monadUnit clo).toNatTrans.app n) ≫ 𝟙 _) = 𝟙 _
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact act_unit M n
  inv_hom_id := by
    refine MonadRMod.Hom.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun n => ?_)))
    change (𝟙 _ ≫ M.X.toFunctor.map ((monadUnit clo).toNatTrans.app n) ≫ 𝟙 _) ≫
      (𝟙 _ ≫ M.actDom.toNatTrans.app n) = 𝟙 _
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact one_app M n

/-- Precomposition with `l` is essentially surjective.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.

Catalogue: qt-def-kleisli-object. -/
instance essSurj_compFunctor (x : Cat.{0, 0}) : (predRMod.compFunctor x).EssSurj where
  mem_essImage M := ⟨ro ≫ M.X, ⟨essIso M⟩⟩

end Kleisli

/-- The right `p`-module `l = (n ↦ n - 1)` over the closure monad `p = max(−, 1)` on `ℕ` is a
Kleisli morphism: for every small category `x`, precomposition with `l` is an equivalence
from functors `ℕ ⥤ x` to right `p`-modules with codomain `x`. So `ℕ`, with `l`, is a Kleisli
object of the non-identity monad `p`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.
Catalogue: qt-def-kleisli-object. -/
theorem predRMod_isKleisli : predRMod.IsKleisli := fun x =>
  { faithful := faithful_compFunctor x
    full := full_compFunctor x
    essSurj := essSurj_compFunctor x }

/-- The monad `p = max(−, 1)` is not the identity monad: `p 0 = 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.
Catalogue: qt-def-kleisli-object. -/
theorem clo_ne_id : clo ≠ 𝟙 nat := by
  intro h
  have h0 : (0 : ℕ) - 1 + 1 = 0 := congrArg (fun F => F.toFunctor.obj (pt 0)) h
  omega

/-- The Kleisli morphism `l` is not the identity 1-morphism: `l 1 = 0`, so `l` identifies the
objects `0` and `1` of `ℕ`, in the Kleisli category of `p` they are isomorphic,
and the poset `ℕ` is skeletal.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.
Catalogue: qt-def-kleisli-object. -/
theorem predRMod_X_ne_id : predRMod.X ≠ 𝟙 nat := by
  intro h
  have h1 : (1 : ℕ) - 1 = 1 := congrArg (fun F => F.toFunctor.obj (pt 1)) h
  omega

/-- `l` identifies `0` and `1`: both are sent to `0`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.
Catalogue: qt-def-kleisli-object. -/
theorem predRMod_X_obj_zero_one :
    predRMod.X.toFunctor.obj (pt 0) = predRMod.X.toFunctor.obj (pt 1) := by
  change (0 : ℕ) - 1 = 1 - 1
  omega

/-- The regular right module `(p, μ)` of the closure monad.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.
Catalogue: qt-def-kleisli-object. -/
def closureRMod : MonadRMod clo nat where
  X := clo
  actDom := monadMul clo
  one_actDom := thin _ _
  mul_actDom := thin _ _

/-- Near miss: the regular right module `(p, μ)` is a right `p`-module but not a Kleisli
morphism. Precomposition with `p` cannot tell the identity of `ℕ` from `p` itself (both give
`max n 1`), although the identity and `p` are not isomorphic (`p 0 = 1 ≠ 0`).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§A.2, pdf p. 99.
Catalogue: qt-def-kleisli-object. -/
theorem closureRMod_not_isKleisli : ¬ closureRMod.IsKleisli := by
  intro h
  have := h nat
  let F := closureRMod.compFunctor nat
  let e : F.obj (𝟙 nat) ≅ F.obj clo :=
    { hom := ⟨le2 fun n => show n - 1 + 1 ≤ n - 1 + 1 - 1 + 1 by omega, thin _ _⟩
      inv := ⟨le2 fun n => show n - 1 + 1 - 1 + 1 ≤ n - 1 + 1 by omega, thin _ _⟩
      hom_inv_id := MonadRMod.Hom.ext (thin _ _)
      inv_hom_id := MonadRMod.Hom.ext (thin _ _) }
  have h1 : (0 : ℕ) - 1 + 1 ≤ 0 :=
    PLift.down (ULift.down ((F.preimageIso e).inv.toNatTrans.app (0 : ℕ)))
  omega

end CategoryTheory.Bicategory.ClosureKleisliExample
