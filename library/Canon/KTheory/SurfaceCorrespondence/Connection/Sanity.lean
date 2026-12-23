/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Connection
import Canon.KTheory.SurfaceCorrespondence.Restriction
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Changes
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Reduction
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for `Canon.KTheory.SurfaceCorrespondence.Connection`

The flat connections of a surface, up to gauge transformations, are the representations of its
fundamental group, which is free, up to conjugation, and for a finite group their mass is the
order of the group to minus the Euler characteristic of the surface.  The presentation with a base
point on every circle and inside has the same flat connections up to a unique gauge transformation,
and changes of base point, paths and generators act by equivariant homeomorphisms.  The pair of
pants multiplies the holonomies of its incoming circles.  The connections of a closed surface are
the ones whose commutators multiply to one, and those of the cylinder with two outgoing ends the
antidiagonal.
-/

noncomputable section

namespace KTheory.SurfaceConnectionSanity

open ConjugationTwisting

variable {G : Type*} [Group G] {g p m : ℕ}

/-! ### Representations of the fundamental group -/

/-- The holonomies of a connection along free generators of the fundamental group: the loops of the
handles, those around the incoming circles, and for each further outgoing circle the path to it,
the circle and the path back. -/
def generatorHolonomy (x : SurfaceConnection G g p m) : SurfaceSlot g p m → G :=
  Sum.elim (fun s => x.transport (.inl s)) (Sum.elim (fun j => x.transport (.inr (.inl j)))
    fun k => x.transport (.inr (.inr k)) * x.tailHolonomy k * (x.transport (.inr (.inr k)))⁻¹)

theorem generatorHolonomy_smul (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m)
    (s : SurfaceSlot g p m) :
    generatorHolonomy (u • x) s = u 0 * generatorHolonomy x s * (u 0)⁻¹ := by
  rcases s with s | j | k
  · rfl
  · rfl
  · change u 0 * x.transport (.inr (.inr k)) * (u k.succ)⁻¹ *
      (u k.succ * x.tailHolonomy k * (u k.succ)⁻¹) *
        (u 0 * x.transport (.inr (.inr k)) * (u k.succ)⁻¹)⁻¹ =
      u 0 * (x.transport (.inr (.inr k)) * x.tailHolonomy k * (x.transport (.inr (.inr k)))⁻¹) *
        (u 0)⁻¹
    group

theorem surjective_generatorHolonomy :
    Function.Surjective (generatorHolonomy : SurfaceConnection G g p m → SurfaceSlot g p m → G) := by
  intro r
  refine ⟨(Sum.elim (fun s => r (.inl s)) (Sum.elim (fun j => r (.inr (.inl j))) fun _ => 1),
    fun k => r (.inr (.inr k))), funext fun s => ?_⟩
  rcases s with s | j | k
  · rfl
  · rfl
  · change 1 * r (.inr (.inr k)) * 1⁻¹ = _
    rw [one_mul, inv_one, mul_one]

theorem existsUnique_smul_eq {x y : SurfaceConnection G g p m} {h : G}
    (hxy : ∀ s, generatorHolonomy y s = h * generatorHolonomy x s * h⁻¹) :
    ∃! u : Fin (m + 1) → G, u 0 = h ∧ u • x = y := by
  refine ⟨Fin.cons h fun k => (y.transport (.inr (.inr k)))⁻¹ * h * x.transport (.inr (.inr k)),
    ⟨rfl, Prod.ext (funext fun s => ?_) (funext fun k => ?_)⟩, fun u hu => funext fun i => ?_⟩
  · rcases s with s | j | k
    · exact (hxy (.inl s)).symm
    · exact (hxy (.inr (.inl j))).symm
    · change h * x.transport (.inr (.inr k)) *
        ((y.transport (.inr (.inr k)))⁻¹ * h * x.transport (.inr (.inr k)))⁻¹ =
          y.transport (.inr (.inr k))
      group
  · have h' : y.transport (.inr (.inr k)) * y.tailHolonomy k * (y.transport (.inr (.inr k)))⁻¹ =
      h * (x.transport (.inr (.inr k)) * x.tailHolonomy k * (x.transport (.inr (.inr k)))⁻¹) * h⁻¹ :=
      hxy (.inr (.inr k))
    change (y.transport (.inr (.inr k)))⁻¹ * h * x.transport (.inr (.inr k)) * x.tailHolonomy k *
      ((y.transport (.inr (.inr k)))⁻¹ * h * x.transport (.inr (.inr k)))⁻¹ = y.tailHolonomy k
    calc _ = (y.transport (.inr (.inr k)))⁻¹ * (h * (x.transport (.inr (.inr k)) *
          x.tailHolonomy k * (x.transport (.inr (.inr k)))⁻¹) * h⁻¹) * y.transport (.inr (.inr k)) := by
          group
      _ = _ := by rw [← h']; group
  · obtain ⟨h0, rfl⟩ := hu
    induction i using Fin.cases with
    | zero => exact h0
    | succ k =>
      change u k.succ = (u 0 * x.transport (.inr (.inr k)) * (u k.succ)⁻¹)⁻¹ * h *
        x.transport (.inr (.inr k))
      rw [← h0]
      group

/-- **Flat connections are representations of the fundamental group**, which is free of rank
`2 g + p + m`, up to conjugation: the holonomies along free generators give a map to the
representations that is onto and turns gauge transformations into conjugations by their values at
the base point, and a conjugation between the representations of two connections comes from exactly
one gauge transformation. -/
theorem exists_holonomyRepresentation (G : Type*) [Group G] (g p m : ℕ) :
    ∃ f : SurfaceConnection G g p m → Fin (2 * g + p + m) → G, Function.Surjective f ∧
      (∀ (u : Fin (m + 1) → G) x s, f (u • x) s = u 0 * f x s * (u 0)⁻¹) ∧
      ∀ x y h, (∀ s, f y s = h * f x s * h⁻¹) → ∃! u : Fin (m + 1) → G, u 0 = h ∧ u • x = y := by
  have e : Fin (2 * g + p + m) ≃ SurfaceSlot g p m :=
    Fintype.equivOfCardEq (by simp only [SurfaceSlot, Fintype.card_sum, Fintype.card_fin]; ring)
  refine ⟨fun x => generatorHolonomy x ∘ e, fun r => ?_,
    fun u x s => generatorHolonomy_smul u x (e s),
    fun x y h hxy => existsUnique_smul_eq fun s => by simpa using hxy (e.symm s)⟩
  obtain ⟨x, hx⟩ := surjective_generatorHolonomy (r ∘ e.symm)
  exact ⟨x, by
    change generatorHolonomy x ∘ e = r
    rw [hx, Function.comp_assoc, e.symm_comp_self, Function.comp_id]⟩

/-- For a finite group the mass of the flat connections, their number divided by that of the gauge
transformations, is the order of the group to the power `-χ`, for the Euler characteristic
`χ = 2 - 2 g - (p + m + 1)` of the surface. -/
theorem card_div_card_eq_zpow [Finite G] :
    (Nat.card (SurfaceConnection G g p m) : ℚ) / Nat.card (Fin (m + 1) → G) =
      (Nat.card G : ℚ) ^ (-(2 - 2 * g - (p + m + 1) : ℤ)) := by
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  change (Nat.card ((SurfaceSlot g p m → G) × (Fin m → G)) : ℚ) / _ = _
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_sum, Nat.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hG, ← zpow_sub₀ hG]
  congr 1
  push_cast
  ring

/-! ### The presentation -/

section presentation

open QuantisationTheory.SurfacePresentation

set_option synthInstance.maxHeartbeats 100000

/-- **The base points and paths that are left out are harmless.** With a base point inside the
surface and one on every circle, a path to each and a gauge transformation at every base point,
every connection here is the reduction of one there, and a gauge transformation between two
reductions comes from exactly one there: the two groupoids are equivalent. -/
theorem presentation_equivalent :
    (∀ y : SurfaceConnection G g p m, ∃ x : BasedConnection G g p m, x.reduce = y) ∧
      (∀ (u : G × (Fin p → G) × (Fin (m + 1) → G)) (x : BasedConnection G g p m),
        (u • x).reduce = u.2.2 • x.reduce) ∧
      ∀ (x y : BasedConnection G g p m) (w : Fin (m + 1) → G), w • x.reduce = y.reduce →
        ∃! u : G × (Fin p → G) × (Fin (m + 1) → G), u.2.2 = w ∧ u • x = y :=
  ⟨fun y => ⟨_, BasedConnection.reduce_expand y⟩, BasedConnection.reduce_smul,
    fun _ _ _ h => BasedConnection.existsUnique_smul h⟩

/-- The reduction keeps both restrictions, at the incoming circles up to the gauge transformation
that it uses up. -/
theorem restrictions_reduce (x : BasedConnection G g p m) (j : Fin p) (i : Fin (m + 1)) :
    Fin.cons (α := fun _ => G) x.reduce.headHolonomy x.reduce.tailHolonomy i = x.outHolonomy i ∧
      ∃ z : G, x.reduce.transport (.inr (.inl j)) = z * x.inHolonomy j * z⁻¹ :=
  ⟨BasedConnection.outHolonomy_reduce x i, _, BasedConnection.transport_in_reduce x j⟩

/-- Any order of the circles, so any outgoing circle as the one of the base point, gives the same
flat connections and restrictions. -/
theorem exists_homeomorph_relabel [TopologicalSpace G] [IsTopologicalGroup G]
    (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin (m + 1))) :
    ∃ (e : SurfaceConnection G g p m ≃ₜ SurfaceConnection G g p m)
      (z : SurfaceConnection G g p m → Fin p → G),
      (∀ (u : Fin (m + 1) → G) x, e (u • x) = (u ∘ ρ) • e x) ∧
      (∀ x i, (SurfaceConnection.outMap G g p m).1 (e x) i =
        (SurfaceConnection.outMap G g p m).1 x (ρ i)) ∧
      ∀ x j, ((SurfaceConnection.inMap G g p m).1 (e x)).out j =
        z x j • ((SurfaceConnection.inMap G g p m).1 x).out (σ j) := by
  obtain ⟨e, z, h₁, -, h₂, h₃⟩ := PathChange.exists_homeomorph_perm (G := G) (g := g) σ ρ
  exact ⟨e, z, h₁, h₂, h₃⟩

/-- So does every change of paths and generators, as winding a path around its circle or twisting
a handle along itself. -/
theorem pathChange_harmless [TopologicalSpace G] [IsTopologicalGroup G] (c : PathChange g p m)
    (x : SurfaceConnection G g p m) :
    (∀ u : Fin (m + 1) → G, c.homeomorph (u • x) = (u ∘ c.outPerm) • c.homeomorph x) ∧
      (∀ i, (SurfaceConnection.outMap G g p m).1 (c.homeomorph x) i =
        (SurfaceConnection.outMap G g p m).1 x (c.outPerm i)) ∧
      ∀ j, ((SurfaceConnection.inMap G g p m).1 (c.homeomorph x)).out j =
        c.inConj x j • ((SurfaceConnection.inMap G g p m).1 x).out (c.inPerm j) :=
  ⟨fun u => c.homeomorph_smul u x, c.outMap_homeomorph x, c.inMap_homeomorph x⟩

/-- **The pair of pants**, Exercise 2.15 (i): its flat connections are the pairs of group elements
with simultaneous conjugation, and its correspondence is the identity at the two incoming circles
and the multiplication at the outgoing one.  The same holds for any number of incoming circles. -/
theorem exists_homeomorph_pants (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) : ∃ e : SurfaceConnection G 0 p 0 ≃ₜ (Fin p → G),
      (∀ (u : Fin 1 → G) x, e (u • x) = fun j => u 0 * e x j * (u 0)⁻¹) ∧
      (∀ x j, (((SurfaceConnection.inMap G 0 p 0).1 x).out j).out = e x j) ∧
      ∀ x, ((SurfaceConnection.outMap G 0 p 0).1 x 0).out = ((List.ofFn (e x)).reverse).prod := by
  refine ⟨{ toFun := fun x j => x.transport (.inr (.inl j))
            invFun := fun r => (Sum.elim (fun _ => 1) (Sum.elim r fun _ => 1), Fin.elim0)
            left_inv := fun x => Prod.ext (funext fun s => ?_) (funext fun k => k.elim0)
            right_inv := fun _ => rfl
            continuous_toFun := continuous_pi fun _ => (continuous_apply _).comp continuous_fst
            continuous_invFun := ?_ }, fun _ _ => rfl, fun _ _ => rfl, fun x => ?_⟩
  · rcases s with (i | i) | j | k
    · exact i.elim0
    · exact i.elim0
    · rfl
    · exact k.elim0
  · refine (continuous_pi fun s => ?_).prodMk continuous_const
    rcases s with (i | i) | j | k
    · exact i.elim0
    · exact i.elim0
    · exact continuous_apply j
    · exact k.elim0
  · change x.headHolonomy = (List.ofFn fun j => x.transport (.inr (.inl j))).reverse.prod
    simp [SurfaceConnection.headHolonomy, List.prod_inv_reverse, List.map_ofFn, Function.comp_def]

/-- Capping the first outgoing circle of a surface with no other circle gives the closed one: its
connections are those whose commutators multiply to one. -/
theorem headHolonomy_closed (x : SurfaceConnection G g 0 0) :
    x.headHolonomy = 1 ↔ (List.ofFn fun i : Fin g =>
      x.transport (.inl (.inl i)) * x.transport (.inl (.inr i)) *
        (x.transport (.inl (.inl i)))⁻¹ * (x.transport (.inl (.inr i)))⁻¹).prod = 1 := by
  simpa [handleProd] using headHolonomy_eq_one_iff x

/-- The connection of a cylinder with two outgoing ends with trivial transport and holonomy `d`
at the second end. -/
def antidiagonal (d : G) : SurfaceConnection G 0 0 1 :=
  (fun _ => 1, fun _ => d)

/-- On a cylinder with two outgoing ends the connections with trivial transport are a copy of
`G` and the gauge transformations between two of them are diagonal and conjugate: the stack is
`G/G`, antidiagonal in `G/G × G/G`. -/
theorem smul_antidiagonal_iff (d d' : G) (u : Fin 2 → G) :
    u • antidiagonal d = antidiagonal d' ↔ u 1 = u 0 ∧ u 0 * d * (u 0)⁻¹ = d' := by
  constructor
  · intro h
    have h₁ : u 0 * 1 * (u 1)⁻¹ = 1 :=
      congrArg (fun x : SurfaceConnection G 0 0 1 => x.transport (.inr (.inr 0))) h
    have h₂ : u 1 * d * (u 1)⁻¹ = d' :=
      congrArg (fun x : SurfaceConnection G 0 0 1 => x.tailHolonomy 0) h
    rw [mul_one, mul_inv_eq_one] at h₁
    exact ⟨h₁.symm, h₁ ▸ h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine Prod.ext (funext fun s => ?_) (funext fun k => ?_)
    · rcases s with (i | i) | j | k
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        change u 0 * 1 * (u 1)⁻¹ = 1
        rw [h₁, mul_one, mul_inv_cancel]
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      change u 1 * d * (u 1)⁻¹ = d'
      rw [h₁, h₂]

/-- On a cylinder with two outgoing ends every connection is gauge equivalent to one with trivial
transport. -/
theorem exists_smul_eq_antidiagonal (x : SurfaceConnection G 0 0 1) :
    ∃ (u : Fin 2 → G) (d : G), u • x = antidiagonal d := by
  have h : ∀ s, generatorHolonomy (antidiagonal (generatorHolonomy x (.inr (.inr 0)))) s =
      1 * generatorHolonomy x s * 1⁻¹ := by
    rintro ((i | i) | j | k)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · rw [Subsingleton.elim k 0]
      rfl
  obtain ⟨u, ⟨-, hu⟩, -⟩ := existsUnique_smul_eq h
  exact ⟨u, _, hu⟩

end presentation

end KTheory.SurfaceConnectionSanity

end
