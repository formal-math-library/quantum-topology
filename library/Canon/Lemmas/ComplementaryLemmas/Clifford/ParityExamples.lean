/-
The parity of the reflections and of the isometries that preserve a Lagrangian subspace.
-/
import Canon.Lemmas.ComplementaryLemmas.Clifford.Parity

/-!
# Examples of the parity of an isometry

Isometries that preserve a Lagrangian subspace, such as `-1`, are even; reflections are odd.

## Main results

* `ComplementaryLemmas.exists_isImplementer_of_map_eq`: isometries that preserve the subspace are even.
* `ComplementaryLemmas.exists_isImplementer_reflection`: reflections are odd.
-/

open Module CliffordAlgebra QuadraticMap

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {Q : QuadraticForm k V} {L : Submodule k V}

namespace ComplementaryLemmas

/-- **An isometry that preserves a Lagrangian subspace is even**; for example `-1`. -/
theorem exists_isImplementer_of_map_eq (hL : Q.IsLagrangian L) (g : Q.IsometryEquiv Q)
    (hg : L.map (g.toLinearEquiv : V →ₗ[k] V) = L) :
    ∃ φ : FockModule Q L ≃ₗ[k] FockModule Q L, IsImplementer g 0 φ := by
  have h : (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype = ⊤ := by
    rw [hg, Submodule.comap_subtype_self]
  have hs : Subsingleton (L ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype) :=
    Submodule.Quotient.subsingleton_iff.2 h
  obtain ⟨φ, hφ⟩ := exists_isImplementer hL g
  rw [finrank_zero_of_subsingleton, Nat.cast_zero] at hφ
  exact ⟨φ, hφ⟩

/-- **Reflections are odd.** -/
theorem exists_isImplementer_reflection (hL : Q.IsLagrangian L) {a : V} (ha : Q a ≠ 0)
    (g : Q.IsometryEquiv Q) (hg : ∀ v, g v = v - ((Q a)⁻¹ * polar Q a v) • a) :
    ∃ φ : FockModule Q L ≃ₗ[k] FockModule Q L, IsImplementer g 1 φ := by
  have haL : a ∉ L := fun h => ha (hL.1 a h)
  let f : L →ₗ[k] k := polarBilin Q a ∘ₗ L.subtype
  have hf : LinearMap.range f = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 => haL ?_)
    refine mem_of_forall_polar_eq_zero hL fun y hy => ?_
    rw [polar_comm]
    exact DFunLike.congr_fun h0 (⟨y, hy⟩ : L)
  have hk : (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype = LinearMap.ker f := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h1 : y - ((Q a)⁻¹ * polar Q a y) • a = x := (hg y).symm.trans hyx
      have h2 : polar Q a y = 0 := by
        by_contra h0
        refine haL ((L.smul_mem_iff (mul_ne_zero (inv_ne_zero ha) h0)).1 ?_)
        rw [show ((Q a)⁻¹ * polar Q a y) • a = y - x by rw [← h1, sub_sub_cancel]]
        exact sub_mem hy hx
      rw [h2, mul_zero, zero_smul, sub_zero] at h1
      exact h1 ▸ h2
    · intro h
      have h2 : polar Q a x = 0 := h
      refine ⟨x, hx, (hg x).trans ?_⟩
      rw [h2, mul_zero, zero_smul, sub_zero]
      rfl
  let e := f.quotKerEquivRange ≪≫ₗ LinearEquiv.ofTop _ hf
  have hfin : FiniteDimensional k (L ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype) := by
    rw [hk]
    exact e.symm.finiteDimensional
  obtain ⟨φ, hφ⟩ := exists_isImplementer hL g
  have h1 : finrank k (L ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype) = 1 := by
    rw [hk, e.finrank_eq, finrank_self]
  rw [h1, Nat.cast_one] at hφ
  exact ⟨φ, hφ⟩

end ComplementaryLemmas
