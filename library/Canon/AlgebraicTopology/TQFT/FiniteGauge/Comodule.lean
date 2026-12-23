import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidLineBundle
import Mathlib.LinearAlgebra.Pi

/-!
# The comodule of a surface with boundary over the coalgebra of its boundary

In a gauge theory with finite gauge group, the classes of bundles over a collar of the boundary of
a surface form a groupoid `N` under gluing, with a line `L_f` over every arrow `f` and gluing
isometries `L_f ⊗ L_g ≃ L_{f ≫ g}`: a multiplicative line bundle `K`, whose sections form the
coalgebra `A` of the boundary.  A collar can also be glued to the surface.  This gives a right
action of the groupoid on the set of classes of bundles over the surface, defined when the
restriction of the class to the boundary is the source of the arrow, and the lines of the classes
over the surface are glued to the lines of `K` compatibly.  This file records such an action, a
`GluingModule` over `K`, and defines the coaction `E → E ⊗ A` on the space `E` of sections of its
lines: the value of `Δ x` at a class `q` and an arrow `f` is the value of `x` at the glued class,
read in `L_q ⊗ L_f`, and zero when `f` cannot be glued to `q`.

## Main definitions

* `CategoryTheory.Groupoid.MultiplicativeLineBundle.GluingModule`: a set over the objects of the
  groupoid with a right action of the groupoid, a line over each of its elements and gluing
  isometries with the lines of the arrows.
* `CategoryTheory.Groupoid.MultiplicativeLineBundle.GluingModule.coaction`: the coaction on the
  space of sections.
-/

open CategoryTheory TensorProduct

universe u v w t

noncomputable section

namespace CategoryTheory.Groupoid.MultiplicativeLineBundle

variable {N : Type u} [Groupoid.{v} N] (K : MultiplicativeLineBundle.{u, v, w} N)

/-- A right action of the groupoid `N` on a set over the objects of `N`, lifted to lines over the
elements of the set.  The set is given by its fibres `Fiber X` over the objects `X` of `N`, and an
arrow `f : X ⟶ Y` acts on the elements of the fibre over its source `X` only: it carries `q` in
`Fiber X` to `glue q f` in `Fiber Y`.  The identities act trivially and
`glue (glue q f) g = glue q (f ≫ g)`.  Every element `q` has a line `line q`, and for
`glue q f = q'` there is a linear isomorphism `mul : line q ⊗ K.line f ≃ line q'` which preserves
the norms of the pure tensors, is associative with respect to the gluing of the lines of the
multiplicative line bundle `K`, and is the identity on the unit vectors of the lines of the
identity arrows: the lift of the action to the lines.

The source takes a compact oriented surface `Y` with parametrized boundary and a boundary
component of positive orientation: `N` is the groupoid of the classes of bundles over the cylinder
with its lines `K`, `Fiber X` is the set of the classes `[Q]` of bundles over `Y`, with base
points over the boundary, whose restriction to the boundary component is `X`, `glue q f` is the
glued class `[Q] ∘ [T]`, which exists when `[Q]` and `[T]` agree on the boundary component and
the end `{0} × S¹` of the cylinder, and `mul` is the isometry `L_[Q] ⊗ L_[T] → L_{[Q] ∘ [T]}`.
Here `N` is any groupoid and `K` any multiplicative line bundle over it, and only the right
action is recorded, not the left action which a boundary component of negative orientation gives.
So this is less than the source's notion, which is one such action for each surface: the classes of
bundles over a surface, their gluing to a collar and their lines are not constructed here.
See more: standard textbooks
See more: freed-quinn-finite-gauge-group p.19 -/
structure GluingModule where
  /-- The elements over an object of the groupoid. -/
  Fiber : N → Type t
  /-- The action of an arrow on the elements over its source. -/
  glue : ∀ {X Y : N}, Fiber X → (X ⟶ Y) → Fiber Y
  glue_id : ∀ {X : N} (q : Fiber X), glue q (𝟙 X) = q
  glue_comp : ∀ {X Y Z : N} (q : Fiber X) (f : X ⟶ Y) (g : Y ⟶ Z),
    glue (glue q f) g = glue q (f ≫ g)
  /-- The line of an element. -/
  line : ∀ {X : N}, Fiber X → MetrizedLine.{w}
  /-- The gluing of the line of an element with the line of an arrow. -/
  mul : ∀ {X Y : N} {q : Fiber X} {f : X ⟶ Y} {q' : Fiber Y}, glue q f = q' →
    (line q ⊗[ℂ] K.line f) ≃ₗ[ℂ] line q'
  norm_mul : ∀ {X Y : N} {q : Fiber X} {f : X ⟶ Y} {q' : Fiber Y} (e : glue q f = q')
    (x : line q) (a : K.line f), ‖mul e (x ⊗ₜ a)‖ = ‖x‖ * ‖a‖
  mul_assoc : ∀ {X Y Z : N} {q : Fiber X} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {q₁ : Fiber Y}
    {q₂ : Fiber Z} (e₁ : glue q f = q₁) (e₂ : glue q₁ g = q₂) (e : f ≫ g = h)
    (e' : glue q h = q₂) (x : line q) (a : K.line f) (b : K.line g),
    mul e₂ (mul e₁ (x ⊗ₜ a) ⊗ₜ b) = mul e' (x ⊗ₜ K.mul e (a ⊗ₜ b))
  mul_unit : ∀ {X : N} (q : Fiber X) (x : line q), mul (glue_id q) (x ⊗ₜ K.unit X) = x

namespace GluingModule

variable {K} (M : GluingModule.{u, v, w, t} K)

/-- The space of sections of the lines of a gluing module: a vector in the line of every
element. -/
abbrev Sections : Type max u w t := ∀ q : Σ X : N, M.Fiber X, M.line q.2

variable (K) in
/-- The gluing of the lines of composable arrows `g` and `f`, with values in the line of an arrow
`q'` into the target of `f` which is equal, with its source, to the composite. -/
def regularMul {W X Y : N} {g : W ⟶ X} {f : X ⟶ Y} {q' : Σ W : N, W ⟶ Y}
    (e : (⟨W, g ≫ f⟩ : Σ W : N, W ⟶ Y) = q') : (K.line g ⊗[ℂ] K.line f) ≃ₗ[ℂ] K.line q'.2 :=
  e ▸ K.mul (rfl : g ≫ f = g ≫ f)

theorem regularMul_eq {W X Y : N} {g : W ⟶ X} {f : X ⟶ Y} {h : W ⟶ Y}
    (e : (⟨W, g ≫ f⟩ : Σ W : N, W ⟶ Y) = ⟨W, h⟩) (e₀ : g ≫ f = h) :
    regularMul K e = K.mul e₀ := by
  subst e₀
  rfl

variable (K) in
/-- The gluing module of the arrows of the groupoid: the elements over `X` are the arrows into
`X`, an arrow `f : X ⟶ Y` acts on them by composition `g ↦ g ≫ f`, the line of an arrow is its
line in `K`, and the lines are glued by the gluing of `K`.  For the groupoid of the classes of
bundles over a cylinder this is the gluing module of the cylinder itself. -/
def regular : GluingModule.{u, v, w, max u v} K where
  Fiber X := Σ W : N, W ⟶ X
  glue q f := ⟨q.1, q.2 ≫ f⟩
  glue_id q := by
    obtain ⟨W, g⟩ := q
    simp
  glue_comp q f g := by simp
  line q := K.line q.2
  mul e := regularMul K e
  norm_mul e x a := by
    subst e
    exact K.norm_mul rfl x a
  mul_assoc {_ _ _ q f g _ _ _} e₁ e₂ e e' x a b := by
    subst e₁ e₂ e
    rw [regularMul_eq e' (Category.assoc q.2 f g).symm]
    exact K.mul_assoc rfl rfl rfl (Category.assoc q.2 f g).symm x a b
  mul_unit q x := by
    obtain ⟨W, g⟩ := q
    rw [regularMul_eq _ (Category.comp_id g)]
    exact K.mul_unit_right g x

instance regular.instFintypeFiber [Fintype N] [∀ X Y : N, Fintype (X ⟶ Y)] (X : N) :
    Fintype ((regular K).Fiber X) :=
  inferInstanceAs (Fintype (Σ W : N, W ⟶ X))

instance regular.instDecidableEqFiber [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)] (X : N) :
    DecidableEq ((regular K).Fiber X) :=
  inferInstanceAs (DecidableEq (Σ W : N, W ⟶ X))

variable [Fintype N] [DecidableEq N] [∀ X : N, Fintype (M.Fiber X)]
  [∀ X : N, DecidableEq (M.Fiber X)] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)]

/-- The coaction `Δ : E → E ⊗ A` of a gluing module `M` over a multiplicative line bundle `K` on a
groupoid with finitely many arrows, the fibres of `M` being finite.  Here `E` is the space of
sections of the lines of `M` and `A` is the space of sections of the lines of `K` over the arrows.
For an element `q` over `X` and an arrow `f : X ⟶ Y`, the component of `Δ x` at `q` and `f` is
the value of `x` at `glue q f`, carried into `line q ⊗ K.line f` by the inverse of the gluing
isomorphism; the components at an element and an arrow whose source is not the object under the
element are zero.

The source takes a finite group `Γ`, a cocycle defining the theory, and a compact oriented surface
`Y` with parametrized boundary: the groupoid is that of the classes of `Γ`-bundles over the collar
`[0,1] × ∂Y`, the elements of `M` are the classes of `Γ`-bundles over `Y` with base points over
the boundary, the arrow `f` is glued to `q` when they agree along `∂Y`, and the lines are those of
the theory.  Then `E` is the quantum space `E(Y)`, `A` is the coalgebra `A_{∂Y}`, and `Δ` is the
comodule structure of `E(Y)` over `A_{∂Y}`.  Here the coaction is defined for any gluing module; the
one of a surface is not constructed.
See more: freed-quinn-finite-gauge-group p.21
See more: freed-quinn-finite-gauge-group p.19
See more: freed-quinn-finite-gauge-group p.21 -/
def coaction : M.Sections →ₗ[ℂ] M.Sections ⊗[ℂ] (∀ f : Σ X Y : N, X ⟶ Y, K.line f.2.2) :=
  ∑ p : Σ X Y : N, M.Fiber X × (X ⟶ Y),
    TensorProduct.map
      (LinearMap.single ℂ (fun q : Σ X : N, M.Fiber X => M.line q.2) ⟨p.1, p.2.2.1⟩)
      (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨p.1, p.2.1, p.2.2.2⟩) ∘ₗ
    (M.mul (rfl : M.glue p.2.2.1 p.2.2.2 = _)).symm.toLinearMap ∘ₗ
      LinearMap.proj (⟨p.2.1, M.glue p.2.2.1 p.2.2.2⟩ : Σ X : N, M.Fiber X)

end GluingModule

end CategoryTheory.Groupoid.MultiplicativeLineBundle
