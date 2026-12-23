import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Dualisable objects of symmetric monoidal infinity-categories

Whether an object is dualisable depends only on the homotopy category.  For a symmetric monoidal
infinity-category `p : C^⊗ ⟶ N(Fin_*)` the homotopy category of `C^⊗` comes with a functor to
pointed finite sets, an ordinary category of operators: a morphism over the map that folds
`{*, 1, 2}` onto `{*, 1}`, out of the pair `(a, b)`, is a map `a ⊗ b ⟶ c`.  Duality data and the
triangle identities are written in such a category of operators.

## Main definitions

* `InfinityCat.IsOperatorTuple P π`: the morphisms `π i` exhibit their source as the tuple of
  their targets.
* `InfinityCat.IsZigzag`: the composite of a coevaluation and an evaluation is an identity.
* `InfinityCat.IsDualPair P x y`: `y` is a dual of `x`.
* `InfinityCat.IsDualisable p x`: the object `x` of the underlying infinity-category of `p` is
  dualisable.
-/

universe w u v

open CategoryTheory SSet Simplicial

namespace InfinityCat

section Operators

variable {E : Type u} [Category.{v} E] (P : E ⥤ FinPtd.{w})

/-- The morphisms `π i` exhibit `a` as the tuple of the objects `x i`: each lies over the map
`ρ^i` and is coCartesian. -/
def IsOperatorTuple {n : ℕ} {a : E} {x : Fin n → E} (π : ∀ i, a ⟶ x i) : Prop :=
  ∀ i, P.IsStronglyCocartesian (FinPtd.rho.{w} n i) (π i)

/-- The map from `{*, 1}` to `{*}`. -/
abbrev toBase : FinPtd.of.{w} 1 ⟶ FinPtd.of 0 := fun _ => none

/-- The map from `{*, 1, …, m}` to `{*, 1, …, n}` that is given by a function of the points. -/
abbrev ofFun {m n : ℕ} (φ : Fin m → Option (Fin n)) : FinPtd.of.{w} m ⟶ FinPtd.of n := φ

/-- Given a unit `h : z ⟶ u` (with `z` over `{*}`), a tensor product `c : p ⟶ t` of the pair
`(x, y)`, a coevaluation `η : z ⟶ t` and an evaluation `ε : q ⟶ u` out of the pair `(y, x)`,
the composite of `η ⊗ x : x ⟶ (x ⊗ y) ⊗ x = x ⊗ (y ⊗ x)` with `x ⊗ ε` to `x ⊗ u = x` is the
identity.  The triple `(x, y, x)` maps to the pairs `(x ⊗ y, x)` by `a` and `(x, u)` by `b`;
`r` is the unitor, `o` the map to the empty tuple, and `k` is the composite `(x ⊗ y) ⊗ x ⟶ x`. -/
def IsZigzag {x y z u t p q : E} (h : z ⟶ u) (π : ∀ i : Fin 2, p ⟶ ![x, y] i)
    (κ : ∀ i : Fin 2, q ⟶ ![y, x] i) (c : p ⟶ t) (η : z ⟶ t) (ε : q ⟶ u) : Prop :=
  ∃ (w tx xu : E) (ω : ∀ i : Fin 3, w ⟶ ![x, y, x] i) (τ : ∀ i : Fin 2, tx ⟶ ![t, x] i)
    (σ : ∀ i : Fin 2, xu ⟶ ![x, u] i) (e : w ⟶ p) (e' : w ⟶ q) (a : w ⟶ tx) (b : w ⟶ xu)
    (o : x ⟶ z) (ι : x ⟶ xu) (j : x ⟶ tx) (r : xu ⟶ x) (k : tx ⟶ x),
    (IsOperatorTuple P ω ∧ IsOperatorTuple P τ ∧ IsOperatorTuple P σ) ∧
    (P.IsHomLift (ofFun ![some (0 : Fin 2), some 1, none]) e ∧
      e ≫ π 0 = ω 0 ∧ e ≫ π 1 = ω 1) ∧
    (P.IsHomLift (ofFun ![none, some (0 : Fin 2), some 1]) e' ∧
      e' ≫ κ 0 = ω 1 ∧ e' ≫ κ 1 = ω 2) ∧
    (P.IsHomLift (ofFun ![some (0 : Fin 2), some 0, some 1]) a ∧
      a ≫ τ 0 = e ≫ c ∧ a ≫ τ 1 = ω 2) ∧
    (P.IsHomLift (ofFun ![some (0 : Fin 2), some 1, some 1]) b ∧
      b ≫ σ 0 = ω 0 ∧ b ≫ σ 1 = e' ≫ ε) ∧
    P.IsHomLift toBase o ∧
    (P.IsHomLift (ofFun ![some (0 : Fin 2)]) ι ∧ ι ≫ σ 0 = 𝟙 x ∧ ι ≫ σ 1 = o ≫ h) ∧
    (P.IsHomLift (ofFun ![some (1 : Fin 2)]) j ∧ j ≫ τ 0 = o ≫ η ∧ j ≫ τ 1 = 𝟙 x) ∧
    (P.IsHomLift (FinPtd.fold.{w} 2) r ∧ ι ≫ r = 𝟙 x) ∧
    (P.IsHomLift (FinPtd.fold.{w} 2) k ∧ a ≫ k = b ≫ r ∧ j ≫ k = 𝟙 x)

/-- In a category of operators `P : E ⥤ Fin_*`, an evaluation `ε : y ⊗ x ⟶ u` into the unit
`h : z ⟶ u`, out of the pair `κ` of `y` and `x`, *exhibits `y` as a dual of `x`*: there are a
tensor product `t` of `x` and `y` and a coevaluation `η : 1 ⟶ x ⊗ y` such that both composites
`x ⟶ x ⊗ y ⊗ x ⟶ x` and `y ⟶ y ⊗ x ⊗ y ⟶ y` are identities.  The second composite is the
first for the pair `(y, x)`, with the symmetry `s` of the two factors applied to `η` and `ε`. -/
def ExhibitsDual {x y z u q : E} (h : z ⟶ u) (κ : ∀ i : Fin 2, q ⟶ ![y, x] i) (ε : q ⟶ u) :
    Prop :=
  ∃ (t p : E) (π : ∀ i : Fin 2, p ⟶ ![x, y] i) (c : p ⟶ t) (η : z ⟶ t) (s : p ⟶ q)
    (s' : q ⟶ p),
    (IsOperatorTuple P π ∧ IsOperatorTuple P κ) ∧
    P.IsStronglyCocartesian (FinPtd.fold.{w} 0) h ∧
    P.IsStronglyCocartesian (FinPtd.fold.{w} 2) c ∧
    P.IsHomLift (FinPtd.fold.{w} 0) η ∧ P.IsHomLift (FinPtd.fold.{w} 2) ε ∧
    (P.IsHomLift (ofFun ![some (1 : Fin 2), some 0]) s ∧ s ≫ κ 0 = π 1 ∧ s ≫ κ 1 = π 0) ∧
    (P.IsHomLift (ofFun ![some (1 : Fin 2), some 0]) s' ∧ s' ≫ π 0 = κ 1 ∧ s' ≫ π 1 = κ 0) ∧
    IsZigzag P h π κ c η ε ∧ IsZigzag P h κ π (s' ≫ c) η (s ≫ ε)

/-- The object `y` is a *dual* of `x`: both lie over `{*, 1}` and some evaluation
`y ⊗ x ⟶ 1` exhibits `y` as a dual of `x`. -/
def IsDualPair (x y : E) : Prop :=
  P.obj x = FinPtd.of 1 ∧ P.obj y = FinPtd.of 1 ∧
  ∃ (z u q : E) (h : z ⟶ u) (κ : ∀ i : Fin 2, q ⟶ ![y, x] i) (ε : q ⟶ u),
    ExhibitsDual P h κ ε

end Operators

variable {X : SSet.{u}} (p : X ⟶ NFin.{u})

/-- The functor from the homotopy category of `X` to pointed finite sets that `p` induces. -/
def homotopyIndex : ((truncation 2).obj X).HomotopyCategory ⥤ FinPtd.{u} :=
  Truncated.HomotopyCategory.lift (fun v => nerveEquiv (p.app _ v))
    (fun e => nerve.homEquiv ((Edge.ofTruncated e).map p))
    (fun v => (congrArg nerve.homEquiv (SSet.Edge.ext (by
      change p.app _ (X.σ 0 v) = NFin.σ 0 (p.app _ v)
      exact (NatTrans.naturality_apply p _ v)))).trans
        (nerve.homEquiv_id _))
    (fun h => nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated h).map p))

/-- An object `x` of the underlying infinity-category of a symmetric monoidal infinity-category
`p : C^⊗ ⟶ N(Fin_*)` is *dualisable* if there are an object `y` and maps `y ⊗ x ⟶ 1` and
`1 ⟶ x ⊗ y` for which the composites `x ⟶ x ⊗ y ⊗ x ⟶ x` and `y ⟶ y ⊗ x ⊗ y ⟶ y` are
homotopic to the identities.

See more: lurie-ha p.618 ; lurie-ha p.619 ; lurie-ha p.620
Convention: duality is tested in the homotopy category of the total space over pointed finite sets, the tensor products being any coCartesian lifts there; left and right duals agree by symmetry. It is stated for any map to N(Fin_*); the source's case is a symmetric monoidal one. -/
def IsDualisable (x : (underlying p : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ y : (underlying p : SSet.{u}) _⦋0⦌,
    IsDualPair (homotopyIndex p) (Truncated.HomotopyCategory.mk x.1)
      (Truncated.HomotopyCategory.mk y.1)

end InfinityCat
