/-
Wedges of spheres over sets in bijection.
-/
import Canon.Lemmas.BoxMap.Continuity
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Wedges of spheres over sets in bijection

A map `f : X → Y` of sets induces a continuous map of the wedges `BoxMap.Wedge X k` and
`BoxMap.Wedge Y k` that sends the box of `x` to the box of `f x` by the identity. For a
bijection it is a homeomorphism.

## Main results

* `BoxMap.Wedge.map f`: the map of the wedges induced by `f`.
* `BoxMap.Wedge.homeomorphOfEquiv e`: the homeomorphism of the wedges induced by a
  bijection `e`.
* `BoxMap.Wedge.card_zero`: the wedge of zero-dimensional spheres over a finite set `X` has
  one more point than `X`.
-/

universe u v

namespace BoxMap

namespace Wedge

variable {k : ℕ} {X : Type u} {Y : Type v}

/-- The map of the wedges of spheres that a map `f : X → Y` of the sets of labels induces: it
sends the point with coordinates `p` in the box of `x` to the point with the same coordinates
in the box of `f x`, and the base point to the base point. -/
def map (f : X → Y) : Wedge X k → Wedge Y k :=
  Quot.lift
    (fun a : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} =>
      Sum.elim (fun q => Wedge.mk (f q.1) q.2) (fun _ => (Wedge.base : Wedge Y k)) a)
    (by
      rintro (⟨x, p⟩ | _) (⟨y, q⟩ | _) ⟨h₁, h₂⟩
      · exact (Wedge.mk_eq_base (f x) h₁).trans (Wedge.mk_eq_base (f y) h₂).symm
      · exact Wedge.mk_eq_base (f x) h₁
      · exact (Wedge.mk_eq_base (f y) h₂).symm
      · rfl)

/-- The induced map of wedges sends the point with coordinates `p` in the box of `x` to the point
with the same coordinates in the box of `f x`. -/
@[simp]
theorem map_mk (f : X → Y) (x : X) (p : Fin k → unitInterval) :
    map f (Wedge.mk x p) = Wedge.mk (f x) p :=
  rfl

/-- The induced map of wedges sends the base point to the base point. -/
@[simp]
theorem map_base (f : X → Y) : map f (Wedge.base : Wedge X k) = Wedge.base :=
  rfl

/-- The map of wedges induced by a map of the sets of labels is continuous. -/
theorem continuous_map (f : X → Y) : Continuous (map f : Wedge X k → Wedge Y k) := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, continuous_const⟩)
  refine continuous_sigma fun x => ?_
  exact Wedge.continuous_mk (f x)

/-- The map of wedges induced by the identity of the set of labels is the identity. -/
theorem map_id (z : Wedge X k) : map (id : X → X) z = z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p => rfl

/-- The map of wedges induced by a composite is the composite of the induced maps. -/
theorem map_map {Z : Type*} (g : Y → Z) (f : X → Y) (z : Wedge X k) :
    map g (map f z) = map (g ∘ f) z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p => rfl

/-- The homeomorphism of the wedges of spheres that a bijection of the sets of labels
induces. -/
def homeomorphOfEquiv (e : X ≃ Y) : Wedge X k ≃ₜ Wedge Y k where
  toFun := map e
  invFun := map e.symm
  left_inv z := by
    rw [map_map]
    have h : (e.symm ∘ e : X → X) = id := funext e.symm_apply_apply
    rw [h, map_id]
  right_inv z := by
    rw [map_map]
    have h : (e ∘ e.symm : Y → Y) = id := funext e.apply_symm_apply
    rw [h, map_id]
  continuous_toFun := continuous_map e
  continuous_invFun := continuous_map e.symm

/-- The homeomorphism of wedges induced by a bijection sends the base point to the base point. -/
@[simp]
theorem homeomorphOfEquiv_base (e : X ≃ Y) :
    homeomorphOfEquiv e (Wedge.base : Wedge X k) = Wedge.base :=
  rfl

/-- The homeomorphism of wedges induced by a bijection `e` sends the point with coordinates `p` in
the box of `x` to the point with the same coordinates in the box of `e x`. -/
@[simp]
theorem homeomorphOfEquiv_mk (e : X ≃ Y) (x : X) (p : Fin k → unitInterval) :
    homeomorphOfEquiv e (Wedge.mk x p) = Wedge.mk (e x) p :=
  rfl

/-- The wedge of zero-dimensional spheres over a finite set `X` has one more point than
`X`. -/
theorem card_zero (X : Type u) [Finite X] : Nat.card (Wedge X 0) = Nat.card X + 1 := by
  rw [Nat.card_congr (equivOption (X := X))]
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

end Wedge

end BoxMap
