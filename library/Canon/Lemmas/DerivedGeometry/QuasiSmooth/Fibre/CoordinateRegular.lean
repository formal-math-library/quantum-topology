import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinOdd
import Mathlib.RingTheory.Ideal.Span

/-!
# Generators of degree zero are regular modulo one another

In a semifree algebra multiplication by a generator of degree zero shifts the basis of ordered
monomials.  The ideal of a set of such generators consists of the combinations of monomials that
involve one of them, so every other generator of degree zero is regular modulo it.

* `DerivedGeometry.FreeGenerators.repr_gen_mul`: multiplication in coordinates;
* `DerivedGeometry.FreeGenerators.mem_span_gen_iff`: the ideal of some generators in coordinates;
* `DerivedGeometry.FreeGenerators.mem_span_of_gen_mul_mem`: regularity.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  {i : G.Index} (hi : G.degree i = 0)

include hi in
/-- A generator of degree zero commutes with everything. -/
theorem gen_comm (r : R.obj.carrier) : G.gen i * r = r * G.gen i :=
  mul_comm_of_deg_zero (by simpa [hi] using G.gen_mem i) r

/-- The exponent with one more of a generator of degree zero. -/
noncomputable def raise (e : {e : G.Index →₀ ℕ // ∀ j, Odd (G.degree j) → e j ≤ 1}) :
    {e : G.Index →₀ ℕ // ∀ j, Odd (G.degree j) → e j ≤ 1} :=
  ⟨e.1 + Finsupp.single i 1, fun j hj => by
    have hji : i ≠ j := by
      rintro rfl
      rw [hi] at hj
      exact Nat.not_odd_zero hj
    simpa [Finsupp.single_eq_of_ne' hji] using e.2 j hj⟩

theorem raise_injective : Function.Injective (G.raise hi) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

include hi in
/-- Multiplication by a generator of degree zero shifts the basis. -/
theorem gen_mul_basis (e : {e : G.Index →₀ ℕ // ∀ j, Odd (G.degree j) → e j ≤ 1}) :
    G.gen i * G.basis e = G.basis (G.raise hi e) := by
  rw [G.basis_eq, G.basis_eq, mul_orderedMonomial G.gen_mem i e.1]
  have h : insertExponent G.degree i ((insert i e.1.support).sort (· ≤ ·)) e.1 = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      simp [hi]
  rw [h, degSign, pow_zero, one_smul]
  rfl

include hi in
/-- Multiplication by a generator of degree zero in coordinates. -/
theorem repr_gen_mul (r : R.obj.carrier) :
    G.basis.repr (G.gen i * r) = (G.basis.repr r).mapDomain (G.raise hi) := by
  have h : G.basis.repr.toLinearMap ∘ₗ LinearMap.mulLeft k (G.gen i) =
      Finsupp.lmapDomain k k (G.raise hi) ∘ₗ G.basis.repr.toLinearMap :=
    G.basis.ext fun e => by simp [G.gen_mul_basis hi]
  exact LinearMap.congr_fun h r

variable {S : Set G.Index} (hS : ∀ j ∈ S, G.degree j = 0)

include hS in
/-- The ideal of some generators of degree zero consists of the elements without coordinates at
the monomials free of them. -/
theorem mem_span_gen_iff {r : R.obj.carrier} :
    r ∈ Ideal.span (G.gen '' S) ↔
      ∀ e, (∀ j ∈ S, e.1 j = 0) → G.basis.repr r e = 0 := by
  classical
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · suffices ∀ a, ∀ e, (∀ j ∈ S, e.1 j = 0) → G.basis.repr (a * r) e = 0 by
      simpa using this 1
    induction hr using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy =>
      intro a e he
      rw [mul_add, map_add, Finsupp.add_apply, hx a e he, hy a e he, add_zero]
    | smul b x _ hx =>
      intro a e he
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (a * b) e he
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      intro a e he
      rw [← G.gen_comm (hS j hj), G.repr_gen_mul (hS j hj), Finsupp.mapDomain_of_notMem_range]
      rintro ⟨e', rfl⟩
      simpa [raise] using he j hj
  · rw [← G.basis.linearCombination_repr r, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun e he => ?_
    obtain ⟨j, hj, hej⟩ : ∃ j ∈ S, e.1 j ≠ 0 := by
      by_contra h
      push Not at h
      exact Finsupp.mem_support_iff.1 he (hr e h)
    have hle : Finsupp.single j 1 ≤ e.1 :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hej)
    let e' : {e : G.Index →₀ ℕ // ∀ j, Odd (G.degree j) → e j ≤ 1} :=
      ⟨e.1 - Finsupp.single j 1, fun l hl =>
        le_trans (Nat.sub_le _ _) (e.2 l hl)⟩
    have he' : G.raise (hS j hj) e' = e := Subtype.ext (tsub_add_cancel_of_le hle)
    have hb : G.basis e = G.basis e' * G.gen j := by
      rw [← G.gen_comm (hS j hj), G.gen_mul_basis (hS j hj), he']
    change G.basis.repr r e • G.basis e ∈ _
    rw [hb, ← smul_mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)

include hi hS in
/-- **Regularity.** A generator of degree zero outside a set of such generators is regular modulo
their ideal. -/
theorem mem_span_of_gen_mul_mem (hiS : i ∉ S) {r : R.obj.carrier}
    (hr : G.gen i * r ∈ Ideal.span (G.gen '' S)) : r ∈ Ideal.span (G.gen '' S) := by
  rw [G.mem_span_gen_iff hS] at hr ⊢
  intro e he
  have hne : ∀ j ∈ S, i ≠ j := fun j hj h => hiS (h ▸ hj)
  have h := hr (G.raise hi e) fun j hj => by
    simp [raise, he j hj, Finsupp.single_eq_of_ne' (hne j hj)]
  rwa [G.repr_gen_mul hi, Finsupp.mapDomain_apply (G.raise_injective hi)] at h

end DerivedGeometry.FreeGenerators
