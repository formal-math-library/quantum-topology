import Canon.Lemmas.Braid.ArtinEndomorphism

/-!
# The braid relations of Artin's automorphisms

Artin's endomorphisms of the free group of rank `n` are bijective, and the automorphisms they
give satisfy the two relations of the braid group on `n` strands.

## Main results

* `RefAgreement.Braid.artinEndomorphism_comm`: distant ones commute.
* `RefAgreement.Braid.artinEndomorphism_braid`: neighbouring ones satisfy the braid relation.
-/

namespace RefAgreement.Braid

variable {n : ℕ}

/-- The automorphisms given by two distant Artin endomorphisms commute. -/
theorem artinEndomorphism_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (MulEquiv.ofBijective (_root_.Braid.artinEndomorphism i)
        (_root_.Braid.artinEndomorphism_bijective i) : MulAut (FreeGroup (Fin n))) *
      MulEquiv.ofBijective (_root_.Braid.artinEndomorphism j)
        (_root_.Braid.artinEndomorphism_bijective j) =
    MulEquiv.ofBijective (_root_.Braid.artinEndomorphism j)
        (_root_.Braid.artinEndomorphism_bijective j) *
      MulEquiv.ofBijective (_root_.Braid.artinEndomorphism i)
        (_root_.Braid.artinEndomorphism_bijective i) :=
  MulEquiv.ext fun g => DFunLike.congr_fun (FreeGroup.artinHom_comm (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)) g

/-- The automorphisms given by two neighbouring Artin endomorphisms satisfy the braid
relation. -/
theorem artinEndomorphism_braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (MulEquiv.ofBijective (_root_.Braid.artinEndomorphism i)
        (_root_.Braid.artinEndomorphism_bijective i) : MulAut (FreeGroup (Fin n))) *
      MulEquiv.ofBijective (_root_.Braid.artinEndomorphism j)
        (_root_.Braid.artinEndomorphism_bijective j) *
      MulEquiv.ofBijective (_root_.Braid.artinEndomorphism i)
        (_root_.Braid.artinEndomorphism_bijective i) =
    MulEquiv.ofBijective (_root_.Braid.artinEndomorphism j)
        (_root_.Braid.artinEndomorphism_bijective j) *
      MulEquiv.ofBijective (_root_.Braid.artinEndomorphism i)
        (_root_.Braid.artinEndomorphism_bijective i) *
      MulEquiv.ofBijective (_root_.Braid.artinEndomorphism j)
        (_root_.Braid.artinEndomorphism_bijective j) := by
  have hb : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
  refine MulEquiv.ext fun g => ?_
  change FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ g)) =
    FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ g))
  rw [hb]
  exact DFunLike.congr_fun (FreeGroup.artinHom_braid (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)) g

end RefAgreement.Braid
