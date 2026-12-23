import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical

namespace FatGraph

/-- The plaquette of a link `i` carries a marked point if and only if `i` is a marked link: the
set of marked links is carried into itself by the face permutation and by its inverse, hence is
a union of its cycles.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
theorem mk_mem_markedPlaquette {V L : Type*} (Γ : FatGraph V L) (i : L) :
    Γ.plaquetteOf i ∈ Γ.markedPlaquette ↔ i ∈ Γ.marked := by
  have hf : ∀ x, Γ.facePerm x ∈ Γ.marked ↔ x ∈ Γ.marked := fun x => Γ.marked_face x
  have hz : ∀ (k : ℤ) (x : L), (Γ.facePerm ^ k) x ∈ Γ.marked ↔ x ∈ Γ.marked := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hf]
      simp
  constructor
  · rintro ⟨j, hj, hji⟩
    obtain ⟨k, hk⟩ := Quotient.exact hji
    exact hk ▸ (hz k j).2 hj
  · intro hi
    exact ⟨i, hi, rfl⟩

end FatGraph
