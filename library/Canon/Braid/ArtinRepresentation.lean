import Canon.Braid.Basic
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.FreeGroup.Artin

/-!
# Artin's representation of the braid group by automorphisms of a free group

Artin's automorphisms of the free group of rank `n` satisfy the relations of the braid group on
`n` strands, so they define an action of this group on the free group.

## Main definitions

* `Braid.artinRepresentation n`: the homomorphism `B_n →* Aut F_n`.
-/

noncomputable section

namespace Braid

/-- Artin's representation `B_n →* Aut F_n`. The generator `σ i` goes to the automorphism of the
free group on `x_0, …, x_{n-1}` with `x_i ↦ x_i x_{i+1} x_i⁻¹` and `x_{i+1} ↦ x_i` that fixes the
other free generators.

See more: shpilrain-representing-braids-automorphisms p.1
Convention: we choose the twist `σ i : x_i ↦ x_i x_{i+1} x_i⁻¹` of Shpilrain p.1; others, as Paris p.11, take the opposite `x_i ↦ x_i⁻¹ x_{i+1} x_i`. Indices count from `0`; a product of braids acts with the right factor applied first, as `MulAut` multiplies. -/
def artinRepresentation (n : ℕ) : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  BraidGroup.lift
    (fun i => FreeGroup.artinEquiv ⟨i, by omega⟩ ⟨i + 1, by omega⟩
      (Fin.ne_of_val_ne i.val.succ_ne_self.symm))
    (fun i j h => by
      ext g : 1
      exact DFunLike.congr_fun (FreeGroup.artinHom_comm (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)) g)
    (fun i j h => by
      ext g : 1
      have hb : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
      simp only [MulAut.mul_apply, FreeGroup.artinEquiv_apply, hb]
      exact DFunLike.congr_fun (FreeGroup.artinHom_braid (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)) g)

end Braid
