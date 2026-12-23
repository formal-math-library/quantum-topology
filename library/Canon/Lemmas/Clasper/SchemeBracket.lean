/-
Brackets of schemes of claspers for a link: the empty scheme and the sum of the coefficients.
-/
import Canon.Clasper.SchemeBracket
import Canon.Lemmas.Combinatorics.SubsetSums

/-!
# Brackets of schemes: the empty scheme and the sum of the coefficients

* `Clasper.Link.isSchemeBracket_elim0`: the class of a link is a bracket of the empty scheme.
* `Clasper.Link.IsSchemeBracket.lift_one_eq_zero`: the coefficients of a bracket of a nonempty
  scheme add up to `0`.
-/

open scoped Manifold

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- The class of a link is a bracket of the empty scheme for it. -/
theorem isSchemeBracket_elim0 (o : Manifold.Orientation I M) (γ : Link I M P c) :
    γ.IsSchemeBracket (fun i : Fin 0 => (i.elim0 : GraphClasper o γ.carrier))
      (FreeAbelianGroup.of (Quot.mk _ γ)) := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun _ => id, fun _ => γ, fun i => i.elim0,
    fun i => i.elim0, fun s i => i.elim0, fun s p _ => rfl,
    fun s => ⟨fun j t => rfl, fun j t => rfl⟩, ?_⟩
  rw [Finset.sum_finset_fin_zero]
  simp

/-- The coefficients of a bracket of a nonempty scheme add up to `0`: the homomorphism that
sends every class of links to `1` vanishes on it. -/
theorem IsSchemeBracket.lift_one_eq_zero {l : ℕ} (hl : l ≠ 0) {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) : FreeAbelianGroup.lift (fun _ => (1 : ℤ)) x = 0 := by
  obtain ⟨N, f, F, R, -, -, -, -, -, rfl⟩ := h
  have key : ∀ s : Finset (Fin l), (-1 : ℤ) ^ (l - s.card) = (-1) ^ l * (-1) ^ s.card := by
    intro s
    have hs : s.card ≤ l := by simpa using s.card_le_univ
    have h1 : (-1 : ℤ) ^ l = (-1) ^ (l - s.card) * (-1) ^ s.card := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  simp only [map_sum, map_zsmul, FreeAbelianGroup.lift_apply_of, smul_eq_mul, mul_one, key]
  rw [← Finset.mul_sum, Finset.sum_neg_one_pow_card_fin ℤ (Nat.pos_of_ne_zero hl), mul_zero]

end Link

end Clasper
