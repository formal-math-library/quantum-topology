/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.ComponentConnection
import Canon.KTheory.SurfaceCorrespondence.Connection.Sanity
import Canon.KTheory.SurfaceCorrespondence.SurfaceType.Sanity
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.GroupAction.CardCommute

/-!
# Tests for `Canon.KTheory.SurfaceCorrespondence.ComponentConnection`

The flat connections of a surface, up to gauge transformations, are the families of representations
of the fundamental groups of its components, up to conjugation, and for a finite group their mass is
the order of the group to minus the Euler characteristic of the surface.  For a connected surface
they are those of `Canon.KTheory.SurfaceCorrespondence.Connection`.  Those of a closed surface are
the tuples of display (1.13), whose commutators multiply to one.
-/

noncomputable section

namespace KTheory.ComponentConnectionSanity

open ConjugationTwisting SurfaceTypeSanity
open scoped commutatorElement

variable {p q : ℕ}

/-- **The flat connections of a connected surface** are those of its one component. -/
theorem exists_homeomorph_connectedType (G : Type*) [Group G] [TopologicalSpace G] (g p m : ℕ) :
    ∃ e : (connectedType g p m).Connection G ≃ₜ SurfaceConnection G g p m,
      ∀ (u : Fin (m + 1) → G) x, e (u • x) = u • e x :=
  ⟨Homeomorph.piUnique fun _ : Fin 1 => SurfaceConnection G g p m, fun _ _ => rfl⟩

/-- **The pair of pants**, Exercise 2.15 (i), has the flat connections `G × G`, and its gauge
transformations, given at the outgoing circle, conjugate both factors. -/
theorem exists_homeomorph_pants (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∃ e : (connectedType 0 2 0).Connection G ≃ₜ (Fin 2 → G),
      ∀ (u : Fin 1 → G) x, e (u • x) = fun j => u 0 * e x j * (u 0)⁻¹ := by
  obtain ⟨e, he⟩ := exists_homeomorph_connectedType G 0 2 0
  obtain ⟨f, hf, -⟩ := SurfaceConnectionSanity.exists_homeomorph_pants G 2
  exact ⟨e.trans f, fun u x => (congrArg f (he u x)).trans (hf u (e x))⟩

/-- **The cylinder with two outgoing circles**, Exercise 2.15 (ii): every flat connection is gauge
equivalent to one of a family over `G`, and the gauge transformations between two of this family are
the conjugations by one element of `G`, so that its flat connections are `G/G`. -/
theorem exists_antidiagonal (G : Type*) [Group G] :
    ∃ f : G → (connectedType 0 0 1).Connection G,
      (∀ x, ∃ (u : Fin 2 → G) (d : G), u • x = f d) ∧
      ∀ (d d' : G) (u : Fin 2 → G), u • f d = f d' ↔ u 1 = u 0 ∧ u 0 * d * (u 0)⁻¹ = d' := by
  let _ : TopologicalSpace G := ⊥
  obtain ⟨e, he⟩ := exists_homeomorph_connectedType G 0 0 1
  have hs : ∀ (u : Fin 2 → G) y, u • e.symm y = e.symm (u • y) := fun u y =>
    e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨fun d => e.symm (SurfaceConnectionSanity.antidiagonal d), fun x => ?_, fun d d' u => ?_⟩
  · obtain ⟨u, d, h⟩ := SurfaceConnectionSanity.exists_smul_eq_antidiagonal (e x)
    exact ⟨u, d, e.injective (by rw [he, h, e.apply_symm_apply])⟩
  · rw [hs, e.symm.injective.eq_iff]
    exact SurfaceConnectionSanity.smul_antidiagonal_iff d d' u

/-- **Flat connections are representations of the fundamental groups of the components**, which are
free, up to conjugation: the holonomies along free generators give a map to the families of
representations that is onto and turns gauge transformations into conjugations by their values at
the base points of the components, and conjugations between the representations of two connections
come from exactly one gauge transformation. -/
theorem exists_holonomyRepresentation (T : SurfaceType p q) (G : Type*) [Group G] :
    ∃ f : T.Connection G → ∀ i, Fin (2 * T.genus i + T.incoming i + T.outgoing i) → G,
      Function.Surjective f ∧
      (∀ (u : Fin q → G) x i s, f (u • x) i s =
        u (T.outCircle ⟨i, 0⟩) * f x i s * (u (T.outCircle ⟨i, 0⟩))⁻¹) ∧
      ∀ x y (h : Fin T.components → G), (∀ i s, f y i s = h i * f x i s * (h i)⁻¹) →
        ∃! u : Fin q → G, (∀ i, u (T.outCircle ⟨i, 0⟩) = h i) ∧ u • x = y := by
  choose f h₁ h₂ h₃ using fun i => SurfaceConnectionSanity.exists_holonomyRepresentation G
    (T.genus i) (T.incoming i) (T.outgoing i)
  refine ⟨fun x i => f i (x i), fun r => ?_, fun u x i s =>
    h₂ i (fun l => u (T.outCircle ⟨i, l⟩)) (x i) s, fun x y h hxy => ?_⟩
  · choose x hx using fun i => h₁ i (r i)
    exact ⟨x, funext hx⟩
  · choose u hu hu' using fun i => h₃ i (x i) (y i) (h i) (hxy i)
    have hk : ∀ i l, u (T.outCircle.symm (T.outCircle ⟨i, l⟩)).1
        (T.outCircle.symm (T.outCircle ⟨i, l⟩)).2 = u i l := fun i l =>
      congrArg (fun s : Σ i, Fin (T.outgoing i + 1) => u s.1 s.2) (T.outCircle.symm_apply_apply _)
    refine ⟨fun k => u (T.outCircle.symm k).1 (T.outCircle.symm k).2,
      ⟨fun i => (hk i 0).trans (hu i).1, funext fun i =>
        (congrArg (· • x i) (funext (hk i))).trans (hu i).2⟩, fun v hv => funext fun k => ?_⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := T.outCircle.surjective k
    exact (congrFun (hu' i (fun l => v (T.outCircle ⟨i, l⟩)) ⟨hv.1 i, congrFun hv.2 i⟩) l).trans
      (hk i l).symm

/-- **A gauge transformation conjugates the holonomy** around each outgoing circle by its value at
the base point of this circle. -/
theorem holonomy_smul (T : SurfaceType p q) {G : Type*} [Group G] (u : Fin q → G)
    (x : T.Connection G) (i : Fin T.components) :
    ((u • x : T.Connection G) i).headHolonomy =
        u (T.outCircle ⟨i, 0⟩) * (x i).headHolonomy * (u (T.outCircle ⟨i, 0⟩))⁻¹ ∧
      ∀ k, ((u • x : T.Connection G) i).tailHolonomy k =
        u (T.outCircle ⟨i, k.succ⟩) * (x i).tailHolonomy k * (u (T.outCircle ⟨i, k.succ⟩))⁻¹ :=
  ⟨SurfaceConnection.headHolonomy_smul (fun k => u (T.outCircle ⟨i, k⟩)) (x i), fun _ => rfl⟩

/-- For a finite group the mass of the flat connections, their number divided by that of the gauge
transformations, is the product over the components of the order of the group to minus the Euler
characteristic `2 - 2 g - (p + m + 1)`. -/
theorem card_div_card_eq_prod (T : SurfaceType p q) (G : Type*) [Group G] [Finite G] :
    (Nat.card (T.Connection G) : ℚ) / Nat.card (Fin q → G) = ∏ i, (Nat.card G : ℚ) ^
      (-(2 - 2 * T.genus i - (T.incoming i + T.outgoing i + 1) : ℤ)) := by
  have h : Nat.card (Fin q → G) = ∏ i, Nat.card (Fin (T.outgoing i + 1) → G) := by
    rw [← Nat.card_pi]
    exact Nat.card_congr ((T.outCircle.arrowCongr (Equiv.refl G)).symm.trans
      (Equiv.piCurry fun _ _ => G))
  rw [h, SurfaceType.Connection, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => SurfaceConnectionSanity.card_div_card_eq_zpow

/-! ### Closed surfaces -/

/-- The type of the surface that closed connected surfaces of the genera `g i` leave when a disc is
removed from each of them. -/
def holedType {n : ℕ} (g : Fin n → ℕ) : SurfaceType 0 n where
  components := n
  genus := g
  incoming _ := 0
  outgoing _ := 0
  inCircle := ⟨fun s => s.2.elim0, fun j => j.elim0, fun s => s.2.elim0, fun j => j.elim0⟩
  outCircle := Equiv.sigmaUnique (Fin n) fun _ => Fin 1

/-- **Surfaces with one boundary circle**: their flat connections are `G^(2g)` with simultaneous
conjugation, and the holonomy around the circle is the inverse of the product of the commutators. -/
theorem exists_homeomorph_holed {n : ℕ} (g : Fin n → ℕ) (G : Type*) [Group G] [TopologicalSpace G] :
    ∃ e : (holedType g).Connection G ≃ₜ (∀ i, Fin (g i) → G × G),
      (∀ (u : Fin n → G) x i j,
        e (u • x) i j = (u i * (e x i j).1 * (u i)⁻¹, u i * (e x i j).2 * (u i)⁻¹)) ∧
      ∀ x i, (x i).headHolonomy = ((List.ofFn fun j => ⁅(e x i j).1, (e x i j).2⁆).prod)⁻¹ := by
  let e : ∀ i, SurfaceConnection G (g i) 0 0 ≃ₜ (Fin (g i) → G × G) := fun i =>
    { toFun := fun x j => (x.transport (.inl (.inl j)), x.transport (.inl (.inr j)))
      invFun := fun r => (Sum.elim (Sum.elim (fun j => (r j).1) fun j => (r j).2) isEmptyElim,
        isEmptyElim)
      left_inv := fun x => Prod.ext (funext fun s => by
        rcases s with (j | j) | s
        · rfl
        · rfl
        · exact isEmptyElim s) (funext fun k => isEmptyElim k)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun j =>
        ((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply _).comp continuous_fst)
      continuous_invFun := (continuous_pi fun s => by
        rcases s with (j | j) | s
        · exact continuous_fst.comp (continuous_apply j)
        · exact continuous_snd.comp (continuous_apply j)
        · exact isEmptyElim s).prodMk continuous_const }
  refine ⟨Homeomorph.piCongrRight e, fun _ _ _ _ => rfl, fun x i => ?_⟩
  have h := SurfaceConnection.relation (x i)
  change (List.ofFn fun j => ⁅(e i (x i) j).1, (e i (x i) j).2⁆).prod *
    (List.ofFn fun j : Fin 0 => ((x i).transport (.inr (.inl j)))⁻¹).prod * _ *
    (List.ofFn fun k : Fin 0 => (x i).transport (.inr (.inr k)) * (x i).tailHolonomy k *
      ((x i).transport (.inr (.inr k)))⁻¹).prod = 1 at h
  rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, mul_one, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- **Closed surfaces**, display (1.13): their flat connections, which are those of the surface
without a disc in each component that are trivial around the discs, are the tuples whose commutators
multiply to one, and the gauge transformations act on them by simultaneous conjugation. -/
theorem exists_homeomorph_closed {n : ℕ} (g : Fin n → ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] :
    ∃ e : {x : (holedType g).Connection G // ∀ i, (x i).headHolonomy = 1} ≃ₜ
        {r : ∀ i, Fin (g i) → G × G // ∀ i, (List.ofFn fun j => ⁅(r i j).1, (r i j).2⁆).prod = 1},
      ∀ (u : Fin n → G) x y, u • x.1 = y.1 ↔ ∀ i j,
        (e y).1 i j = (u i * ((e x).1 i j).1 * (u i)⁻¹, u i * ((e x).1 i j).2 * (u i)⁻¹) := by
  obtain ⟨e, he, h⟩ := exists_homeomorph_holed g G
  refine ⟨e.subtype fun x => forall_congr' fun i => (congrArg (· = 1) (h x i)).to_iff.trans
    inv_eq_one, fun u x y => ?_⟩
  rw [← e.injective.eq_iff, eq_comm, funext_iff]
  refine forall_congr' fun i => funext_iff.trans (forall_congr' fun j => ?_)
  rw [he]
  rfl

/-- **The torus**: for a finite group the mass of its flat connections is the number of conjugacy
classes. -/
theorem card_torus_div_card (G : Type*) [Group G] [Finite G] :
    (Nat.card {x : (holedType fun _ : Fin 1 => 1).Connection G // ∀ i, (x i).headHolonomy = 1} : ℚ)
      / Nat.card (Fin 1 → G) = Nat.card (ConjClasses G) := by
  let _ : TopologicalSpace G := ⊥
  obtain ⟨e, -⟩ := exists_homeomorph_closed (fun _ : Fin 1 => 1) G
  have f : {r : Fin 1 → Fin 1 → G × G //
      ∀ i, (List.ofFn fun j => ⁅(r i j).1, (r i j).2⁆).prod = 1} ≃ {r : G × G // Commute r.1 r.2} :=
    ((Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _)).subtypeEquiv
      fun r => by simp [Fin.forall_fin_one, commutatorElement_eq_one_iff_commute]
  rw [Nat.card_congr (e.toEquiv.trans f), card_comm_eq_card_conjClasses_mul_card,
    Nat.card_congr (Equiv.funUnique (Fin 1) G), Nat.cast_mul]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- **The disc with an incoming circle** is a cylinder whose outgoing circle is filled in, and has
exactly one flat connection. -/
theorem existsUnique_cap (G : Type*) [Group G] :
    ∃! x : (connectedType 0 1 0).Connection G, ∀ i, (x i).headHolonomy = 1 := by
  have h (x : SurfaceConnection G 0 1 0) : x.headHolonomy = x.transport (.inr (.inl 0)) := by
    simp [SurfaceConnection.headHolonomy]
  refine ⟨fun _ => (fun _ => 1, fun _ => 1), fun _ => h _, fun x hx => funext fun i => ?_⟩
  refine Prod.ext (funext fun s => ?_) (funext fun k => k.elim0)
  rcases s with (j | j) | j | k
  · exact j.elim0
  · exact j.elim0
  · rw [Fin.fin_one_eq_zero j]
    exact (h (x i)).symm.trans (hx i)
  · exact k.elim0

end KTheory.ComponentConnectionSanity

end
