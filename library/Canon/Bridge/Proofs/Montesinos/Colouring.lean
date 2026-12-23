/-
Colourings of planar codes by involutions and the sum of a closed cochain over the crossings.
-/
import Canon.Bridge.Proofs.Montesinos.Regions
import Mathlib.Algebra.Group.Action.Basic

/-!
# Colourings by involutions and shadow sums

A colouring of an unoriented code gives each edge and each free circle an element of a conjugation
closed set of involutions; the upper strand of a crossing keeps its colour and conjugates the
lower one.  On a planar code the regions of a colouring exist
(`Canon.UnorientedDiagram.IsPlanar.exists_region`).  A closed invariant 3-cochain on a set with an
action, a point for every involution and a base point give each crossing a weight, the signed sum
over its four corners.  The sum of the weights depends neither on the first argument of the
cochain nor on the choice of the regions, so it is a number for each colouring.

## Main definitions

* `Canon.InvolutionClass`, `Canon.UnorientedDiagram.Colouring`,
  `Canon.UnorientedDiagram.Colouring.IsRegion`
* `Canon.ShadowCocycle`, `Canon.ShadowCocycle.weight`, `Canon.ShadowCocycle.value`

## Main results

* `Canon.ShadowCocycle.sum_weight_eq_of_edge`: the sum does not depend on the first argument.
* `Canon.ShadowCocycle.value_eq`: the sum does not depend on the regions.
-/

namespace Canon

open Relation

/-- A set of involutions of a group that is closed under conjugation. -/
structure InvolutionClass (G : Type*) [Group G] where
  /-- The involutions of the set. -/
  carrier : Set G
  mul_self : ∀ x ∈ carrier, x * x = 1
  ne_one : ∀ x ∈ carrier, x ≠ 1
  conj_mem : ∀ x ∈ carrier, ∀ g, g * x * g⁻¹ ∈ carrier

namespace InvolutionClass

variable {G : Type*} [Group G] (M : InvolutionClass G)

theorem inv_eq {x : G} (hx : x ∈ M.carrier) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (M.mul_self x hx)

theorem conj_mem' {x y : G} (hx : x ∈ M.carrier) (hy : y ∈ M.carrier) :
    y * x * y ∈ M.carrier := by
  simpa [M.inv_eq hy] using M.conj_mem x hx y

end InvolutionClass

namespace UnorientedDiagram

variable {D : UnorientedDiagram} {G H : Type*} [Group G] [Group H]

/-- A colouring of a code by a set of involutions: each slot and each free circle has a colour,
edges and upper strands keep it, and the upper colour conjugates the lower one. -/
@[ext]
structure Colouring (D : UnorientedDiagram) (M : InvolutionClass G) where
  /-- The colour at a slot. -/
  slot : Fin D.numCrossings × Fin 4 → G
  /-- The colour of a free circle. -/
  circle : Fin D.numFreeCircles → G
  slot_mem : ∀ x, slot x ∈ M.carrier
  circle_mem : ∀ i, circle i ∈ M.carrier
  slot_edge : ∀ x, slot (D.edge x) = slot x
  slot_over : ∀ c, slot (c, 1) = slot (c, 3)
  slot_under : ∀ c, slot (c, 2) = slot (c, 1) * slot (c, 0) * slot (c, 1)

namespace Colouring

variable {M : InvolutionClass G} {N : InvolutionClass H} (C : D.Colouring M)

/-- A colouring pushed along a homomorphism that carries the involutions into involutions. -/
def map (f : G →* H) (hf : ∀ x ∈ M.carrier, f x ∈ N.carrier) : D.Colouring N where
  slot := f ∘ C.slot
  circle := f ∘ C.circle
  slot_mem x := hf _ (C.slot_mem x)
  circle_mem i := hf _ (C.circle_mem i)
  slot_edge x := congrArg f (C.slot_edge x)
  slot_over c := congrArg f (C.slot_over c)
  slot_under c := by simp [C.slot_under c]

/-- All colours of a colouring. -/
def colours : Set G := Set.range C.slot ∪ Set.range C.circle

/-- The regions of a colouring: the region counterclockwise after a slot is that before it times
the colour there, and an edge sees the same two regions from both ends. -/
def IsRegion (R : Fin D.numCrossings × Fin 4 → G) : Prop :=
  (∀ x, R x = R (D.prevSlot x) * C.slot x) ∧ ∀ x, R (D.edge x) = R (D.prevSlot x)

theorem exists_isRegion (hD : D.IsPlanar) : ∃ R, C.IsRegion R :=
  hD.exists_region (g := C.slot)
    (fun x => by rw [C.slot_edge, M.inv_eq (C.slot_mem x)])
    fun c => by
      rw [← C.slot_over c, C.slot_under c]
      have h₀ := M.mul_self _ (C.slot_mem (c, 0))
      have h₁ := M.mul_self _ (C.slot_mem (c, 1))
      calc C.slot (c, 0) * C.slot (c, 1) *
            (C.slot (c, 1) * C.slot (c, 0) * C.slot (c, 1)) * C.slot (c, 1)
          = C.slot (c, 0) * (C.slot (c, 1) * C.slot (c, 1)) * C.slot (c, 0) *
              (C.slot (c, 1) * C.slot (c, 1)) := by simp only [mul_assoc]
        _ = 1 := by simp [h₀, h₁]

/-- Regions multiplied on the left by elements that are constant on each piece are regions. -/
theorem IsRegion.mul_left {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
    (h : Fin D.numCrossings → G) (hh : ∀ x, h (D.edge x).1 = h x.1) :
    C.IsRegion fun x => h x.1 * R x := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · show h x.1 * R x = h x.1 * R (D.prevSlot x) * C.slot x
    rw [mul_assoc, ← hR.1 x]
  · show h (D.edge x).1 * R (D.edge x) = h x.1 * R (D.prevSlot x)
    rw [hh, hR.2]

theorem IsRegion.map {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R) (f : G →* H)
    (hf : ∀ x ∈ M.carrier, f x ∈ N.carrier) : (C.map (N := N) f hf).IsRegion (f ∘ R) := by
  refine ⟨fun x => ?_, fun x => congrArg f (hR.2 x)⟩
  show f (R x) = f (R (D.prevSlot x)) * f (C.slot x)
  rw [← map_mul, ← hR.1 x]

/-- Two regions of one colouring differ on the left by elements constant on each piece. -/
theorem IsRegion.exists_mul_left {R R' : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
    (hR' : C.IsRegion R') :
    ∃ h : Fin D.numCrossings → G, (∀ x, h (D.edge x).1 = h x.1) ∧
      R' = fun x => h x.1 * R x := by
  have key : ∀ c s, R' (c, s) * (R (c, s))⁻¹ = R' (c, 0) * (R (c, 0))⁻¹ := by
    intro c s
    refine region_left_quotient hR.1 hR.2 hR'.1 hR'.2 ?_
    have h : ∀ t : Fin 4, EqvGen (fun u v => D.edge u = v ∨ D.turn u = v) (c, t) (c, t + 1) :=
      fun t => .rel _ _ (.inr rfl)
    have h₁ : EqvGen (fun u v => D.edge u = v ∨ D.turn u = v) (c, 0) (c, 1) := h 0
    have h₂ : EqvGen (fun u v => D.edge u = v ∨ D.turn u = v) (c, 0) (c, 2) :=
      .trans _ _ _ h₁ (h 1)
    have h₃ : EqvGen (fun u v => D.edge u = v ∨ D.turn u = v) (c, 0) (c, 3) :=
      .trans _ _ _ h₂ (h 2)
    fin_cases s
    exacts [.refl _, .symm _ _ h₁, .symm _ _ h₂, .symm _ _ h₃]
  refine ⟨fun c => R' (c, 0) * (R (c, 0))⁻¹, fun x => ?_, funext fun x => ?_⟩
  · show R' ((D.edge x).1, 0) * (R ((D.edge x).1, 0))⁻¹ = R' (x.1, 0) * (R (x.1, 0))⁻¹
    rw [← key (D.edge x).1 (D.edge x).2, ← key x.1 (x.2 - 1)]
    exact congrArg₂ (fun a b => a * b⁻¹) (hR'.2 x) (hR.2 x)
  · show R' x = R' (x.1, 0) * (R (x.1, 0))⁻¹ * R x
    rw [← key x.1 x.2, inv_mul_cancel_right]

/-- The meridian at a slot seen from the base: it exchanges the two regions beside it. -/
theorem IsRegion.meridian {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
    (x : Fin D.numCrossings × Fin 4) :
    R x * (R (D.prevSlot x))⁻¹ = R (D.prevSlot x) * C.slot x * (R (D.prevSlot x))⁻¹ ∧
      R x * (R (D.prevSlot x))⁻¹ ∈ M.carrier := by
  have h : R x * (R (D.prevSlot x))⁻¹ =
      R (D.prevSlot x) * C.slot x * (R (D.prevSlot x))⁻¹ := by rw [← hR.1 x]
  exact ⟨h, h ▸ M.conj_mem _ (C.slot_mem x) _⟩

theorem IsRegion.meridian_edge {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
    (x : Fin D.numCrossings × Fin 4) :
    R (D.edge x) * (R (D.prevSlot (D.edge x)))⁻¹ = R x * (R (D.prevSlot x))⁻¹ := by
  have h := hR.2 (D.edge x)
  rw [D.edge_edge] at h
  rw [hR.2 x, ← h, ← M.inv_eq (hR.meridian C x).2, mul_inv_rev, inv_inv]

end Colouring

end UnorientedDiagram

/-- An alternating closed invariant 3-cochain on a set with an action of a group, a base point,
and a point for each involution of a set, which is natural for conjugation. -/
structure ShadowCocycle {G : Type*} [Group G] (M : InvolutionClass G) (Y A : Type*)
    [MulAction G Y] [AddCommGroup A] where
  /-- The cochain. -/
  cochain : Y → Y → Y → Y → A
  closed : ∀ a b c d e, cochain b c d e - cochain a c d e + cochain a b d e - cochain a b c e +
    cochain a b c d = 0
  invariant : ∀ (g : G) a b c d, cochain (g • a) (g • b) (g • c) (g • d) = cochain a b c d
  degenerate : ∀ a b u, cochain a b u u = 0
  degenerate_first : ∀ a c d, cochain a a c d = 0
  swap_first : ∀ a b c d, cochain a b c d + cochain b a c d = 0
  swap_middle : ∀ a b c d, cochain a b c d + cochain a c b d = 0
  swap_last : ∀ a b c d, cochain a b c d + cochain a b d c = 0
  /-- The base point. -/
  base : Y
  /-- The point of an involution. -/
  axisPoint : G → Y
  axisPoint_conj : ∀ m ∈ M.carrier, ∀ g, axisPoint (g * m * g⁻¹) = g • axisPoint m

namespace ShadowCocycle

open UnorientedDiagram

variable {G Y A : Type*} [Group G] [MulAction G Y] [AddCommGroup A] {M : InvolutionClass G}
  {D : UnorientedDiagram} (Φ : ShadowCocycle M Y A)

/-- One corner of a crossing: the cochain at a first point, the region, and the points of the
lower and of the upper strand beside it. -/
def corner (q : Y) (r u o : G) : A :=
  Φ.cochain q (r • Φ.base) (Φ.axisPoint u) (Φ.axisPoint o)

/-- The weight of a crossing from its four regions, counted from the one counterclockwise after
slot `0`. -/
def weight (q : Y) (r : Fin 4 → G) : A :=
  Φ.corner q (r 3) (r 0 * (r 3)⁻¹) (r 3 * (r 2)⁻¹) -
      Φ.corner q (r 2) (r 0 * (r 3)⁻¹) (r 3 * (r 2)⁻¹) -
    Φ.corner q (r 0) (r 0 * (r 3)⁻¹) (r 1 * (r 0)⁻¹) +
    Φ.corner q (r 1) (r 0 * (r 3)⁻¹) (r 1 * (r 0)⁻¹)

/-- Changing the first point of a corner costs the two sides at that point. -/
theorem corner_sub (q q' : Y) (r u o : G) :
    Φ.corner q' r u o - Φ.corner q r u o =
      Φ.cochain q q' (r • Φ.base) (Φ.axisPoint o) - Φ.cochain q q' (r • Φ.base) (Φ.axisPoint u) -
        Φ.cochain q q' (Φ.axisPoint u) (Φ.axisPoint o) := by
  have h := Φ.closed q q' (r • Φ.base) (Φ.axisPoint u) (Φ.axisPoint o)
  unfold corner
  rw [← sub_eq_zero]
  rw [← h]
  abel

/-- The flux of a slot: the difference of the two sides beside it. -/
def flux (R : Fin D.numCrossings × Fin 4 → G) (q q' : Y) (x : Fin D.numCrossings × Fin 4) : A :=
  Φ.cochain q q' (R x • Φ.base) (Φ.axisPoint (R x * (R (D.prevSlot x))⁻¹)) -
    Φ.cochain q q' (R (D.prevSlot x) • Φ.base) (Φ.axisPoint (R x * (R (D.prevSlot x))⁻¹))

/-- The two lower ends of a crossing have one meridian. -/
theorem lower_meridian (C : D.Colouring M) {R : Fin D.numCrossings × Fin 4 → G}
    (hR : C.IsRegion R) (j : Fin D.numCrossings) :
    R (j, 2) * (R (j, 1))⁻¹ = R (j, 0) * (R (j, 3))⁻¹ := by
  have h₀ : R (j, 0) = R (j, 3) * C.slot (j, 0) := hR.1 (j, 0)
  have h₁ : R (j, 1) = R (j, 0) * C.slot (j, 1) := hR.1 (j, 1)
  have h₂ : R (j, 2) = R (j, 1) * C.slot (j, 2) := hR.1 (j, 2)
  have e : C.slot (j, 1) * C.slot (j, 1) = 1 := M.mul_self _ (C.slot_mem _)
  rw [h₂, C.slot_under j, h₁, h₀, mul_inv_rev, mul_inv_rev, M.inv_eq (C.slot_mem (j, 1)),
    M.inv_eq (C.slot_mem (j, 0))]
  calc R (j, 3) * C.slot (j, 0) * C.slot (j, 1) *
        (C.slot (j, 1) * C.slot (j, 0) * C.slot (j, 1)) *
        (C.slot (j, 1) * (C.slot (j, 0) * (R (j, 3))⁻¹))
      = R (j, 3) * C.slot (j, 0) * (C.slot (j, 1) * C.slot (j, 1)) * C.slot (j, 0) *
          (C.slot (j, 1) * C.slot (j, 1)) * C.slot (j, 0) * (R (j, 3))⁻¹ := by
        simp only [mul_assoc]
    _ = _ := by simp [e, mul_assoc, M.mul_self _ (C.slot_mem (j, 0))]

/-- Changing the first point of the cochain at a crossing costs the flux out of its slots. -/
theorem weight_sub (C : D.Colouring M) {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
    (q q' : Y) (j : Fin D.numCrossings) :
    Φ.weight q' (fun s => R (j, s)) - Φ.weight q (fun s => R (j, s)) =
      ∑ s, Φ.flux R q q' (j, s) := by
  have p₀ : D.prevSlot (j, 0) = (j, 3) := rfl
  have p₁ : D.prevSlot (j, 1) = (j, 0) := rfl
  have p₂ : D.prevSlot (j, 2) = (j, 1) := rfl
  have p₃ : D.prevSlot (j, 3) = (j, 2) := rfl
  simp only [Fin.sum_univ_four, flux, p₀, p₁, p₂, p₃, lower_meridian C hR j, weight]
  have e₃ := Φ.corner_sub q q' (R (j, 3)) (R (j, 0) * (R (j, 3))⁻¹) (R (j, 3) * (R (j, 2))⁻¹)
  have e₂ := Φ.corner_sub q q' (R (j, 2)) (R (j, 0) * (R (j, 3))⁻¹) (R (j, 3) * (R (j, 2))⁻¹)
  have e₀ := Φ.corner_sub q q' (R (j, 0)) (R (j, 0) * (R (j, 3))⁻¹) (R (j, 1) * (R (j, 0))⁻¹)
  have e₁ := Φ.corner_sub q q' (R (j, 1)) (R (j, 0) * (R (j, 3))⁻¹) (R (j, 1) * (R (j, 0))⁻¹)
  linear_combination (norm := abel) e₃ - e₂ - e₀ + e₁

/-- With a first point for each piece, the sum of the weights does not depend on these points. -/
theorem sum_weight_eq_of_edge (C : D.Colouring M) {R : Fin D.numCrossings × Fin 4 → G}
    (hR : C.IsRegion R) {q q' : Fin D.numCrossings → Y}
    (hq : ∀ x, q (D.edge x).1 = q x.1) (hq' : ∀ x, q' (D.edge x).1 = q' x.1) :
    ∑ j, Φ.weight (q' j) (fun s => R (j, s)) = ∑ j, Φ.weight (q j) fun s => R (j, s) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun j _ => Φ.weight_sub C hR (q j) (q' j) j,
    ← Fintype.sum_prod_type (f := fun x => Φ.flux R (q x.1) (q' x.1) x)]
  refine Finset.sum_involution (fun x _ => D.edge x) (fun x _ => ?_) (fun x _ _ => D.edge_ne x)
    (fun x _ => Finset.mem_univ _) fun x _ => D.edge_edge x
  have e := hR.2 (D.edge x)
  rw [D.edge_edge] at e
  simp only [flux, hq, hq', hR.meridian_edge C x]
  rw [hR.2 x, ← e]
  abel

/-- Regions multiplied on the left move the first point. -/
theorem weight_mul_left (C : D.Colouring M) {R : Fin D.numCrossings × Fin 4 → G}
    (hR : C.IsRegion R) (q : Y) (g : G) (j : Fin D.numCrossings) :
    Φ.weight q (fun s => g * R (j, s)) = Φ.weight (g⁻¹ • q) fun s => R (j, s) := by
  have hconj : ∀ a b : G, g * a * (g * b)⁻¹ = g * (a * b⁻¹) * g⁻¹ := fun a b => by group
  have key : ∀ r u o : G, u ∈ M.carrier → o ∈ M.carrier →
      Φ.corner q (g * r) (g * u * g⁻¹) (g * o * g⁻¹) = Φ.corner (g⁻¹ • q) r u o := by
    intro r u o hu ho
    rw [corner, corner, Φ.axisPoint_conj u hu g, Φ.axisPoint_conj o ho g, mul_smul,
      ← Φ.invariant g⁻¹]
    simp only [inv_smul_smul]
  have hu : R (j, 0) * (R (j, 3))⁻¹ ∈ M.carrier := (hR.meridian C (j, 0)).2
  have ho : R (j, 3) * (R (j, 2))⁻¹ ∈ M.carrier := (hR.meridian C (j, 3)).2
  have ho' : R (j, 1) * (R (j, 0))⁻¹ ∈ M.carrier := (hR.meridian C (j, 1)).2
  simp only [weight, hconj, key _ _ _ hu ho, key _ _ _ hu ho']

/-- The sum of the weights is one number for all regions and all first points of a colouring. -/
theorem sum_weight_eq (C : D.Colouring M) {R R' : Fin D.numCrossings × Fin 4 → G}
    (hR : C.IsRegion R) (hR' : C.IsRegion R') (q q' : Y) :
    ∑ j, Φ.weight q (fun s => R (j, s)) = ∑ j, Φ.weight q' fun s => R' (j, s) := by
  obtain ⟨h, hh, rfl⟩ := hR.exists_mul_left C hR'
  simp only [Φ.weight_mul_left C hR]
  exact Φ.sum_weight_eq_of_edge C hR (q := fun j => (h j)⁻¹ • q') (q' := fun _ => q)
    (fun x => by simp [hh x]) fun _ => rfl

open Classical in
/-- The shadow sum of a colouring: the sum of the weights for some choice of regions, zero for a
code without regions. -/
noncomputable def value (C : D.Colouring M) : A :=
  if h : ∃ R, C.IsRegion R then ∑ j, Φ.weight Φ.base fun s => h.choose (j, s) else 0

/-- The shadow sum is the sum of the weights of any regions and any first point. -/
theorem value_eq (C : D.Colouring M) {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
    (q : Y) : Φ.value C = ∑ j, Φ.weight q fun s => R (j, s) := by
  have h : ∃ R, C.IsRegion R := ⟨R, hR⟩
  rw [value, dif_pos h]
  exact Φ.sum_weight_eq C h.choose_spec hR _ _

end ShadowCocycle

end Canon
