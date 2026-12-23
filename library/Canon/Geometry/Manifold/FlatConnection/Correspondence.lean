import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Hom

/-!
# The correspondence of flat connections induced by a surface

A compact oriented surface whose boundary circles are split into incoming and outgoing ones gives
a span from the flat `G`-connections on the outgoing circles to those on the incoming circles,
through the flat connections on the surface.  This file gives the span in its presentation by
holonomies: after a choice of a base point on each component and on each boundary circle, and of
a path from the base point of a component to the base point of each circle on it, a flat
connection is recorded by the holonomies of a generating set of loops and by the parallel
transports along the paths, and a gauge transformation by its values at the base points.

* `FlatConnection.SurfaceHolonomy`: the holonomy data on the surface, with the action of the
  gauge group `(ι → G) × (Fin p → G) × (Fin q → G)`, one copy of `G` for each base point.
* `FlatConnection.boundaryGauge`: the restriction of a gauge transformation to the base points of
  the boundary circles.
* `FlatConnection.boundaryRestriction`: the two legs of the span, as one equivariant map to
  `(Fin p → G) × (Fin q → G)`, on which `G` acts at each circle by conjugation.
-/

open scoped commutatorElement

namespace FlatConnection

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] (g : ι → ℕ) {p q : ℕ}
  (cin : Fin p → ι) (cout : Fin q → ι)

/-- The word that the fundamental group of the component `c` kills, evaluated in `G`: the product
of the commutators of the handle loops of `c`, then the inverses of the loops around the incoming
circles of `c`, then the loops around its outgoing circles. -/
def componentRelator (handle : ∀ c, Fin (g c) → Fin 2 → G) (incoming : Fin p → G)
    (outgoing : Fin q → G) (c : ι) : G :=
  (List.ofFn fun i => ⁅handle c i 0, handle c i 1⁆).prod *
    (((List.finRange p).filter (cin · = c)).map fun j => (incoming j)⁻¹).prod *
    (((List.finRange q).filter (cout · = c)).map outgoing).prod

theorem componentRelator_conj (k : ι → G) (handle : ∀ c, Fin (g c) → Fin 2 → G)
    (incoming : Fin p → G) (outgoing : Fin q → G) (c : ι) :
    componentRelator g cin cout (fun c i e => k c * handle c i e * (k c)⁻¹)
        (fun j => k (cin j) * incoming j * (k (cin j))⁻¹)
        (fun j => k (cout j) * outgoing j * (k (cout j))⁻¹) c =
      k c * componentRelator g cin cout handle incoming outgoing c * (k c)⁻¹ := by
  have h₁ : (List.ofFn fun i => ⁅k c * handle c i 0 * (k c)⁻¹, k c * handle c i 1 * (k c)⁻¹⁆) =
      (List.ofFn fun i => ⁅handle c i 0, handle c i 1⁆).map (MulAut.conj (k c)) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => by
      simp only [Function.comp_apply, MulAut.conj_apply, commutatorElement_def, mul_inv_rev,
        inv_inv, mul_assoc, inv_mul_cancel_left])
  have h₂ : (((List.finRange p).filter (cin · = c)).map fun j =>
      (k (cin j) * incoming j * (k (cin j))⁻¹)⁻¹) =
        (((List.finRange p).filter (cin · = c)).map fun j => (incoming j)⁻¹).map
          (MulAut.conj (k c)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hc : cin j = c := by simpa using (List.mem_filter.1 hj).2
    simp only [hc, Function.comp_apply, MulAut.conj_apply, mul_inv_rev, inv_inv, mul_assoc]
  have h₃ : (((List.finRange q).filter (cout · = c)).map fun j =>
      k (cout j) * outgoing j * (k (cout j))⁻¹) =
        (((List.finRange q).filter (cout · = c)).map outgoing).map (MulAut.conj (k c)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hc : cout j = c := by simpa using (List.mem_filter.1 hj).2
    simp only [hc, Function.comp_apply, MulAut.conj_apply]
  unfold componentRelator
  rw [h₁, h₂, h₃, ← map_list_prod, ← map_list_prod, ← map_list_prod, ← map_mul, ← map_mul,
    MulAut.conj_apply]

variable (G)

/-- The holonomy data of a flat `G`-connection on a surface with components `c : ι` of genus
`g c`, with `p` incoming boundary circles, the `j`-th on the component `cin j`, and `q` outgoing
ones, the `j`-th on `cout j`.  A base point is chosen on each component and on each boundary
circle, and a path from the base point of a component to the base point of each circle on it.

The data are, in this order: the holonomies, at the base point of the component, of the two loops
of each handle; those of the loops that follow the chosen path to an incoming or to an outgoing
boundary circle, go once around it and come back; and the parallel transports along the chosen
paths to the incoming and to the outgoing circles.  They are subject, for each component, to the
relation of its fundamental group between these loops. -/
def SurfaceHolonomy : Type _ :=
  {x : (∀ c, Fin (g c) → Fin 2 → G) × ((Fin p → G) × (Fin q → G)) × ((Fin p → G) × (Fin q → G)) //
    ∀ c, componentRelator g cin cout x.1 x.2.1.1 x.2.1.2 c = 1}

namespace SurfaceHolonomy

variable {G g cin cout}

/-- The holonomy of the `e`-th loop, `e = 0, 1`, of the `i`-th handle of the component `c`. -/
def handle (x : SurfaceHolonomy G g cin cout) (c : ι) (i : Fin (g c)) (e : Fin 2) : G :=
  x.1.1 c i e

/-- The holonomy, at the base point of the component, of the loop around the `j`-th incoming
circle. -/
def incoming (x : SurfaceHolonomy G g cin cout) (j : Fin p) : G :=
  x.1.2.1.1 j

/-- The holonomy, at the base point of the component, of the loop around the `j`-th outgoing
circle. -/
def outgoing (x : SurfaceHolonomy G g cin cout) (j : Fin q) : G :=
  x.1.2.1.2 j

/-- The parallel transport from the base point of the component to that of the `j`-th incoming
circle. -/
def transportIn (x : SurfaceHolonomy G g cin cout) (j : Fin p) : G :=
  x.1.2.2.1 j

/-- The parallel transport from the base point of the component to that of the `j`-th outgoing
circle. -/
def transportOut (x : SurfaceHolonomy G g cin cout) (j : Fin q) : G :=
  x.1.2.2.2 j

theorem relation (x : SurfaceHolonomy G g cin cout) (c : ι) :
    componentRelator g cin cout x.handle x.incoming x.outgoing c = 1 :=
  x.2 c

/-- Holonomy data from their five families of elements of `G` and the relations. -/
def mk (handle : ∀ c, Fin (g c) → Fin 2 → G) (incoming : Fin p → G) (outgoing : Fin q → G)
    (transportIn : Fin p → G) (transportOut : Fin q → G)
    (relation : ∀ c, componentRelator g cin cout handle incoming outgoing c = 1) :
    SurfaceHolonomy G g cin cout :=
  ⟨(handle, (incoming, outgoing), (transportIn, transportOut)), relation⟩

section mk

variable (handle : ∀ c, Fin (g c) → Fin 2 → G) (incoming : Fin p → G) (outgoing : Fin q → G)
  (transportIn : Fin p → G) (transportOut : Fin q → G)
  (relation : ∀ c, componentRelator g cin cout handle incoming outgoing c = 1)

@[simp]
theorem handle_mk :
    (mk handle incoming outgoing transportIn transportOut relation).handle = handle :=
  rfl

@[simp]
theorem incoming_mk :
    (mk handle incoming outgoing transportIn transportOut relation).incoming = incoming :=
  rfl

@[simp]
theorem outgoing_mk :
    (mk handle incoming outgoing transportIn transportOut relation).outgoing = outgoing :=
  rfl

@[simp]
theorem transportIn_mk :
    (mk handle incoming outgoing transportIn transportOut relation).transportIn = transportIn :=
  rfl

@[simp]
theorem transportOut_mk :
    (mk handle incoming outgoing transportIn transportOut relation).transportOut = transportOut :=
  rfl

end mk

@[ext]
theorem ext {x y : SurfaceHolonomy G g cin cout} (h₁ : x.handle = y.handle)
    (h₂ : x.incoming = y.incoming) (h₃ : x.outgoing = y.outgoing)
    (h₄ : x.transportIn = y.transportIn) (h₅ : x.transportOut = y.transportOut) : x = y := by
  obtain ⟨⟨a, ⟨b, c⟩, ⟨d, e⟩⟩, hx⟩ := x
  obtain ⟨⟨a', ⟨b', c'⟩, ⟨d', e'⟩⟩, hy⟩ := y
  have e₁ : a = a' := h₁
  have e₂ : b = b' := h₂
  have e₃ : c = c' := h₃
  have e₄ : d = d' := h₄
  have e₅ : e = e' := h₅
  subst e₁ e₂ e₃ e₄ e₅
  rfl

/-- A gauge transformation, given by its values `k.1 c` at the base points of the components,
`k.2.1 j` at those of the incoming circles and `k.2.2 j` at those of the outgoing circles,
conjugates the holonomies of the loops by its value at their base point and sends the transport
`t` along a path from `a` to `b` to `k a * t * (k b)⁻¹`. -/
instance : SMul ((ι → G) × (Fin p → G) × (Fin q → G)) (SurfaceHolonomy G g cin cout) where
  smul k x := mk (fun c i e => k.1 c * x.handle c i e * (k.1 c)⁻¹)
    (fun j => k.1 (cin j) * x.incoming j * (k.1 (cin j))⁻¹)
    (fun j => k.1 (cout j) * x.outgoing j * (k.1 (cout j))⁻¹)
    (fun j => k.1 (cin j) * x.transportIn j * (k.2.1 j)⁻¹)
    (fun j => k.1 (cout j) * x.transportOut j * (k.2.2 j)⁻¹)
    (fun c => (componentRelator_conj g cin cout k.1 x.handle x.incoming x.outgoing c).trans
      (by rw [x.relation c, mul_one, mul_inv_cancel]))

theorem smul_handle (k : (ι → G) × (Fin p → G) × (Fin q → G)) (x : SurfaceHolonomy G g cin cout)
    (c : ι) (i : Fin (g c)) (e : Fin 2) :
    (k • x).handle c i e = k.1 c * x.handle c i e * (k.1 c)⁻¹ :=
  rfl

theorem smul_incoming (k : (ι → G) × (Fin p → G) × (Fin q → G))
    (x : SurfaceHolonomy G g cin cout) (j : Fin p) :
    (k • x).incoming j = k.1 (cin j) * x.incoming j * (k.1 (cin j))⁻¹ :=
  rfl

theorem smul_outgoing (k : (ι → G) × (Fin p → G) × (Fin q → G))
    (x : SurfaceHolonomy G g cin cout) (j : Fin q) :
    (k • x).outgoing j = k.1 (cout j) * x.outgoing j * (k.1 (cout j))⁻¹ :=
  rfl

theorem smul_transportIn (k : (ι → G) × (Fin p → G) × (Fin q → G))
    (x : SurfaceHolonomy G g cin cout) (j : Fin p) :
    (k • x).transportIn j = k.1 (cin j) * x.transportIn j * (k.2.1 j)⁻¹ :=
  rfl

theorem smul_transportOut (k : (ι → G) × (Fin p → G) × (Fin q → G))
    (x : SurfaceHolonomy G g cin cout) (j : Fin q) :
    (k • x).transportOut j = k.1 (cout j) * x.transportOut j * (k.2.2 j)⁻¹ :=
  rfl

instance : MulAction ((ι → G) × (Fin p → G) × (Fin q → G)) (SurfaceHolonomy G g cin cout) where
  one_smul x := by
    ext <;> simp [smul_handle, smul_incoming, smul_outgoing, smul_transportIn, smul_transportOut]
  mul_smul k k' x := by
    ext <;> simp [smul_handle, smul_incoming, smul_outgoing, smul_transportIn, smul_transportOut,
      mul_assoc]

end SurfaceHolonomy

variable (ι p q) in
/-- The restriction of a gauge transformation of the surface to the base points of its boundary
circles, acting there by conjugation. -/
def boundaryGauge :
    (ι → G) × (Fin p → G) × (Fin q → G) →* ConjAct ((Fin p → G) × (Fin q → G)) :=
  ConjAct.toConjAct.toMonoidHom.comp (MonoidHom.snd (ι → G) ((Fin p → G) × (Fin q → G)))

/-- The two legs of the correspondence that a surface induces between the flat `G`-connections on
its incoming and on its outgoing boundary circles: a flat connection on the surface, recorded by
its holonomy data `x`, restricts on the `j`-th incoming circle to the connection whose holonomy at
the base point of that circle is `(x.transportIn j)⁻¹ * x.incoming j * x.transportIn j`, and
likewise on the outgoing circles.  The map is equivariant for the gauge transformations, which
act on the holonomy of a circle by conjugation with their value at its base point.

Convention: `G` is any group (the source: a compact Lie group); each component is presented by its handle loops and all its boundary loops with the one relation `∏ ⁅aᵢ, bᵢ⁆ * ∏ xⱼ⁻¹ * ∏ yⱼ = 1`, which on a component with boundary expresses one boundary loop by the other generators, a free set. -/
def boundaryRestriction :
    SurfaceHolonomy G g cin cout →ₑ[boundaryGauge G ι p q] (Fin p → G) × (Fin q → G) where
  toFun x := (fun j => (x.transportIn j)⁻¹ * x.incoming j * x.transportIn j,
    fun j => (x.transportOut j)⁻¹ * x.outgoing j * x.transportOut j)
  map_smul' k x := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [boundaryGauge, ConjAct.smul_def, SurfaceHolonomy.smul_incoming,
        SurfaceHolonomy.smul_transportIn, mul_assoc]
    · simp [boundaryGauge, ConjAct.smul_def, SurfaceHolonomy.smul_outgoing,
        SurfaceHolonomy.smul_transportOut, mul_assoc]

theorem boundaryRestriction_apply (x : SurfaceHolonomy G g cin cout) :
    boundaryRestriction G g cin cout x =
      (fun j => (x.transportIn j)⁻¹ * x.incoming j * x.transportIn j,
        fun j => (x.transportOut j)⁻¹ * x.outgoing j * x.transportOut j) :=
  rfl

end FlatConnection
