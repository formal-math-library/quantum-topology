import Canon.Lemmas.FreeGroup.Artin

/-!
# Artin's endomorphisms of a free group of finite rank

## Main definitions

* `Braid.artinEndomorphism i`: the endomorphism of the free group of rank `n` attached to the
  `i`-th generator of the braid group on `n` strands.
-/

noncomputable section

namespace Braid

variable {n : ℕ}

/-- For `i < n - 1`, the endomorphism of the free group on `x_0, …, x_{n-1}` with
`x_i ↦ x_i x_{i+1} x_i⁻¹` and `x_{i+1} ↦ x_i` that fixes the other generators.

See more: shpilrain-representing-braids-automorphisms p.2
Convention: the generators and the index count from `0`, so this is the sources' map for `σ_{i+1}`. -/
def artinEndomorphism (i : Fin (n - 1)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.artinHom ⟨i, by omega⟩ ⟨i + 1, by omega⟩

end Braid
