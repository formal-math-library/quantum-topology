import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The simplicial algebra of a quasi-ideal

A quasi-ideal of a commutative algebra `B` is a `B`-module `I` with a linear map `d : I → B` such
that `d x • y = d y • x`. The groupoid of `B` with an arrow `b → b + d x` for each `x` is then a
groupoid in commutative algebras, and its nerve is a simplicial commutative algebra with components
`B ⧸ range d` and loops `ker d`. For `d` multiplication by `f` on `B` it is a model of the derived
quotient of `B` by `f`, and for an inclusion of an ideal it is a model of the ordinary quotient.

## Main definitions

* `LinearMap.IsQuasiIdeal d`: the identity `d x • y = d y • x`.
* `QuasiIdeal.Simplex hd n`: the algebra of `n`-simplices of the nerve.
* `QuasiIdeal.nerve k hd`: the simplicial commutative algebra.
* `QuasiIdeal.Simplex.map`: the map induced by a map of quasi-ideals.
-/

universe u

open CategoryTheory Opposite

variable {B I : Type u} [CommRing B] [AddCommGroup I] [Module B I]

/-- A linear map from a module to the ring is a quasi-ideal if `d x • y = d y • x`. -/
def LinearMap.IsQuasiIdeal (d : I →ₗ[B] B) : Prop :=
  ∀ x y : I, d x • y = d y • x

/-- An injective linear map to the ring, such as the inclusion of an ideal, is a quasi-ideal. -/
theorem LinearMap.IsQuasiIdeal.of_injective {d : I →ₗ[B] B} (hd : Function.Injective d) :
    d.IsQuasiIdeal := fun x y => hd (by simp [mul_comm])

/-- Multiplication by an element of the ring is a quasi-ideal. -/
theorem LinearMap.IsQuasiIdeal.mulLeft (f : B) : (LinearMap.mulLeft B f).IsQuasiIdeal := fun x y =>
  by simp only [LinearMap.mulLeft_apply, smul_eq_mul]; ring

namespace QuasiIdeal

/-- An `n`-simplex of the nerve of the groupoid of a quasi-ideal: `n + 1` objects and compatible
arrows between any two of them. -/
@[ext]
structure Simplex {d : I →ₗ[B] B} (_hd : d.IsQuasiIdeal) (n : ℕ) where
  /-- The objects. -/
  obj : Fin (n + 1) → B
  /-- The arrow between two objects. -/
  arrow : Fin (n + 1) → Fin (n + 1) → I
  /-- An arrow joins its source to its target. -/
  d_arrow : ∀ a b, d (arrow a b) = obj b - obj a
  /-- Arrows compose by addition. -/
  arrow_add : ∀ a b c, arrow a b + arrow b c = arrow a c

namespace Simplex

variable {d : I →ₗ[B] B} {hd : d.IsQuasiIdeal} {n m l : ℕ}

/-- The simplex all of whose objects are `b` and all of whose arrows are identities. -/
def const (hd : d.IsQuasiIdeal) (n : ℕ) (b : B) : Simplex hd n :=
  ⟨fun _ => b, fun _ _ => 0, fun _ _ => by simp, fun _ _ _ => add_zero 0⟩

@[simp] theorem const_obj (b : B) : (const hd n b).obj = fun _ => b := rfl

@[simp] theorem const_arrow (b : B) (a c) : (const hd n b).arrow a c = 0 := rfl

instance : Zero (Simplex hd n) := ⟨const hd n 0⟩

instance : One (Simplex hd n) := ⟨const hd n 1⟩

instance : Add (Simplex hd n) where
  add p q := ⟨p.obj + q.obj, p.arrow + q.arrow,
    fun a b => by simp only [Pi.add_apply, map_add, p.d_arrow, q.d_arrow]; ring,
    fun a b c => by simp only [Pi.add_apply, ← p.arrow_add a b c, ← q.arrow_add a b c]; abel⟩

instance : Neg (Simplex hd n) where
  neg p := ⟨-p.obj, -p.arrow,
    fun a b => by simp only [Pi.neg_apply, map_neg, p.d_arrow]; ring,
    fun a b c => by simp only [Pi.neg_apply, ← p.arrow_add a b c]; abel⟩

instance : Mul (Simplex hd n) where
  mul p q := ⟨p.obj * q.obj, fun a b => p.obj a • q.arrow a b + q.obj b • p.arrow a b,
    fun a b => by
      simp only [map_add, map_smul, p.d_arrow, q.d_arrow, Pi.mul_apply, smul_eq_mul]; ring,
    fun a b c => by
      have h := hd (q.arrow b c) (p.arrow a b)
      rw [q.d_arrow, p.d_arrow, sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add] at h
      simp only [← p.arrow_add a b c, ← q.arrow_add a b c, smul_add]
      linear_combination (norm := module) -h⟩

@[simp] theorem zero_obj : (0 : Simplex hd n).obj = 0 := rfl

@[simp] theorem zero_arrow (a b) : (0 : Simplex hd n).arrow a b = 0 := rfl

@[simp] theorem one_obj : (1 : Simplex hd n).obj = 1 := rfl

@[simp] theorem one_arrow (a b) : (1 : Simplex hd n).arrow a b = 0 := rfl

@[simp] theorem add_obj (p q : Simplex hd n) : (p + q).obj = p.obj + q.obj := rfl

@[simp] theorem add_arrow (p q : Simplex hd n) (a b) :
    (p + q).arrow a b = p.arrow a b + q.arrow a b := rfl

@[simp] theorem neg_obj (p : Simplex hd n) : (-p).obj = -p.obj := rfl

@[simp] theorem neg_arrow (p : Simplex hd n) (a b) : (-p).arrow a b = -p.arrow a b := rfl

@[simp] theorem mul_obj (p q : Simplex hd n) : (p * q).obj = p.obj * q.obj := rfl

@[simp] theorem mul_arrow (p q : Simplex hd n) (a b) :
    (p * q).arrow a b = p.obj a • q.arrow a b + q.obj b • p.arrow a b := rfl

/-- The commutative ring of simplices: objects multiply pointwise and arrows by the Leibniz
rule. -/
instance : CommRing (Simplex hd n) :=
  CommRing.ofMinimalAxioms
    (fun p q r => Simplex.ext (add_assoc _ _ _) (funext₂ fun _ _ => add_assoc _ _ _))
    (fun p => Simplex.ext (zero_add _) (funext₂ fun _ _ => zero_add _))
    (fun p => Simplex.ext (neg_add_cancel _) (funext₂ fun _ _ => neg_add_cancel _))
    (fun p q r => Simplex.ext (mul_assoc _ _ _) (funext₂ fun a b => by
      simp only [mul_arrow, mul_obj, Pi.mul_apply]; module))
    (fun p q => Simplex.ext (mul_comm _ _) (funext₂ fun a b => by
      have h := hd (q.arrow a b) (p.arrow a b)
      rw [q.d_arrow, p.d_arrow] at h
      simp only [mul_arrow]
      linear_combination (norm := module) h))
    (fun p => Simplex.ext (one_mul _) (funext₂ fun _ _ => by simp))
    (fun p q r => Simplex.ext (mul_add _ _ _) (funext₂ fun _ _ => by
      simp only [add_arrow, mul_arrow, add_obj, Pi.add_apply]; module))

/-- The ring map from `B` to the constant simplices. -/
def constHom (hd : d.IsQuasiIdeal) (n : ℕ) : B →+* Simplex hd n where
  toFun := const hd n
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := Simplex.ext rfl (funext₂ fun _ _ => by simp)
  map_add' _ _ := Simplex.ext rfl (funext₂ fun _ _ => by simp)

variable {k : Type u} [CommRing k] [Algebra k B]

instance : Algebra k (Simplex hd n) := ((constHom hd n).comp (algebraMap k B)).toAlgebra

theorem algebraMap_apply (r : k) :
    algebraMap k (Simplex hd n) r = const hd n (algebraMap k B r) := rfl

variable (k) in
/-- Precomposition with a map of vertices. -/
def precomp (g : Fin (n + 1) → Fin (m + 1)) : Simplex hd m →ₐ[k] Simplex hd n where
  toFun p := ⟨p.obj ∘ g, fun a b => p.arrow (g a) (g b), fun _ _ => p.d_arrow _ _,
    fun _ _ _ => p.arrow_add _ _ _⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Precomposition with the identity is the identity. -/
theorem precomp_id : precomp k id = AlgHom.id k (Simplex hd n) := rfl

/-- Precomposition with a composite is the composite of the precompositions. -/
theorem precomp_comp (g : Fin (n + 1) → Fin (m + 1)) (g' : Fin (l + 1) → Fin (n + 1)) :
    precomp k (hd := hd) (g ∘ g') = (precomp k g').comp (precomp k g) := rfl

section map

variable {B' I' : Type u} [CommRing B'] [Algebra k B'] [AddCommGroup I'] [Module B' I']
  {d' : I' →ₗ[B'] B'} {hd' : d'.IsQuasiIdeal}

/-- The map of simplices induced by a map of quasi-ideals: an algebra map `f` and an `f`-semilinear
map `g` commuting with the structure maps. -/
def map (f : B →ₐ[k] B') (g : I →+ I') (hg : ∀ b x, g (b • x) = f b • g x)
    (h : ∀ x, d' (g x) = f (d x)) : Simplex hd n →ₐ[k] Simplex hd' n where
  toFun p := ⟨f ∘ p.obj, fun a b => g (p.arrow a b),
    fun a b => by simp [h, p.d_arrow, map_sub],
    fun a b c => by rw [← map_add, p.arrow_add]⟩
  map_one' := Simplex.ext (funext fun _ => map_one f) (funext₂ fun _ _ => map_zero g)
  map_zero' := Simplex.ext (funext fun _ => map_zero f) (funext₂ fun _ _ => map_zero g)
  map_mul' _ _ := Simplex.ext (funext fun _ => map_mul f _ _)
    (funext₂ fun _ _ => by simp [map_add, hg])
  map_add' _ _ := Simplex.ext (funext fun _ => map_add f _ _)
    (funext₂ fun _ _ => map_add g _ _)
  commutes' r := Simplex.ext (funext fun _ => f.commutes r) (funext₂ fun _ _ => map_zero g)

end map

end Simplex

variable (k : Type u) [CommRing k] [Algebra k B] {d : I →ₗ[B] B}

/-- The simplicial commutative algebra of a quasi-ideal. -/
def nerve (hd : d.IsQuasiIdeal) : SimplicialObject (CommAlgCat.{u} k) where
  obj x := CommAlgCat.of k (Simplex hd x.unop.len)
  map θ := CommAlgCat.ofHom (Simplex.precomp k θ.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

end QuasiIdeal
