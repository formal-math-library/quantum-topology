import Canon.AltlandZirnbauer.BandInsulator
import Mathlib.Data.ZMod.Basic

/-!
# The integers over the even numbers

The lattice symmetry whose group is `ℤ` and whose translations are the even numbers.

## Main definitions

* `AltlandZirnbauer.halfShift`: that lattice symmetry.
-/

noncomputable section

namespace AltlandZirnbauer

/-- The even numbers in the integers. -/
abbrev evenShifts : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd 2)

theorem mem_evenShifts (g : Multiplicative ℤ) : g ∈ evenShifts ↔ Even g.toAdd := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [mul_two]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Multiplicative.toAdd.injective (by simp [hk, mul_two])⟩

/-- The integers containing the even numbers as translations. -/
abbrev halfShift : LatticeSymmetry 1 where
  sym := Multiplicative ℤ
  antiunitary := 1
  hamiltonian := 1
  translations := evenShifts
  normal := inferInstance
  finiteIndex := by
    refine Subgroup.finiteIndex_of_le (H := (MonoidHom.mk' (fun g : Multiplicative ℤ =>
      Multiplicative.ofAdd (g.toAdd : ZMod 2)) fun g h => by simp [ofAdd_add]).ker) fun g hg => ?_
    rw [MonoidHom.mem_ker] at hg
    exact (mem_evenShifts g).2 (even_iff_two_dvd.2
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (Multiplicative.ofAdd.injective hg)))
  basis :=
    { toFun := fun n => ⟨Multiplicative.ofAdd (2 * n.toAdd 0),
        (mem_evenShifts _).2 ⟨n.toAdd 0, by simp [two_mul]⟩⟩
      invFun := fun g => Multiplicative.ofAdd fun _ => g.1.toAdd / 2
      left_inv := fun n => Multiplicative.toAdd.injective (funext fun i => by
        rw [Subsingleton.elim i 0]; simp)
      right_inv := fun g => Subtype.ext (Multiplicative.toAdd.injective (by
        obtain ⟨k, hk⟩ := (mem_evenShifts _).1 g.2
        show 2 * (g.1.toAdd / 2) = g.1.toAdd
        omega))
      map_mul' := fun m n => Subtype.ext (Multiplicative.toAdd.injective (by
        show 2 * (m.toAdd 0 + n.toAdd 0) = 2 * m.toAdd 0 + 2 * n.toAdd 0
        ring)) }
  antiunitary_translation _ _ := rfl
  hamiltonian_translation _ _ := rfl
  extension :=
    { carrier := Circle × Multiplicative ℤ
      ext :=
        { inl := MonoidHom.inl Circle (Multiplicative ℤ)
          rightHom := MonoidHom.snd Circle (Multiplicative ℤ)
          inl_injective := fun z w h => congrArg Prod.fst h
          range_inl_eq_ker_rightHom := by
            ext ⟨z, g⟩
            constructor
            · rintro ⟨w, hw⟩
              exact (congrArg Prod.snd hw).symm
            · intro h
              exact ⟨z, Prod.ext rfl (Eq.symm h)⟩
          rightHom_surjective := fun g => ⟨(1, g), rfl⟩ }
      conj_inl := fun e z => by
        rw [mul_comm e, mul_inv_cancel_right]
        exact Prod.ext (by simp [signAct]) rfl }
  splitting := (MonoidHom.inr Circle (Multiplicative ℤ)).comp (Subgroup.subtype _)
  rightHom_splitting _ := rfl
  conj_splitting e n := by
    refine Prod.ext ?_ rfl
    show e.1 * 1 * e.1⁻¹ = 1
    simp

end AltlandZirnbauer

end
