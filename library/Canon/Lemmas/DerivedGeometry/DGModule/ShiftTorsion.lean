import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport

/-!
# Torsion homology of a shift

A class of degree zero whose powers kill every homology class of a module does so for its shifts.

## Main results

* `DerivedGeometry.SemifreeModule.homology_torsion_shift`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- Torsion homology passes to shifts. -/
theorem homology_torsion_shift (M : SemifreeModule A.obj) (m : ℤ)
    {c : CommDGAlgCat.zeroHomology A}
    (h : ∀ (n : ℤ) (x : M.toDGModule.homology n), ∃ p : ℕ, c ^ p • x = 0) (n : ℤ)
    (x : (M.shift m).toDGModule.homology n) : ∃ p : ℕ, c ^ p • x = 0 := by
  obtain ⟨i, r, hri, -⟩ := M.exists_shiftCycles m
  obtain ⟨a, rfl⟩ : ∃ a, CommDGAlgCat.toZeroHomology A a = c := Ideal.Quotient.mk_surjective c
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hiz : i.1 z.1 ∈ M.toDGModule.cycles (n + -m) := ⟨i.2.1.1 z.2.1, by
    have e : M.toDGModule.d (i.1 z.1) - ((-m).negOnePow : ℤ) • i.1 ((M.shift m).toDGModule.d z.1) =
        0 := DFunLike.congr_fun i.2.2 z.1
    rwa [show (M.shift m).toDGModule.d z.1 = 0 from z.2.2, map_zero, smul_zero, sub_zero] at e⟩
  obtain ⟨p, hp⟩ := h _ (QuotientAddGroup.mk (⟨_, hiz⟩ : M.toDGModule.cycles (n + -m)))
  refine ⟨p, ?_⟩
  have hsmul : ∀ (N : DGModule A.obj) (l : ℤ) (w : N.cycles l),
      CommDGAlgCat.toZeroHomology A (a ^ p) • (QuotientAddGroup.mk w : N.homology l) = 0 ↔
        ∃ y ∈ N.deg (l + 1), N.d y = (a ^ p).1 • w.1 := fun N l w =>
    (QuotientAddGroup.eq_zero_iff (G := N.cycles l)
      (⟨(a ^ p).1 • w.1, by simpa using N.smul_mem (a ^ p).2.1 w.2.1, by
        change N.d ((a ^ p).1 • w.1) = 0
        rw [N.d_smul w.1 (a ^ p).2.1, show A.obj.d (a ^ p).1 = 0 from (a ^ p).2.2,
          show N.d w.1 = 0 from w.2.2, zero_smul, smul_zero, smul_zero, add_zero]⟩ :
        N.cycles l)).trans AddSubgroup.mem_map
  rw [← map_pow] at hp ⊢
  obtain ⟨y, hy, e⟩ := (hsmul _ _ ⟨_, hiz⟩).1 hp
  refine (hsmul _ _ z).2 ⟨(m.negOnePow : ℤ) • r.1 y,
    zsmul_mem (by have h := r.2.1.1 hy; rwa [show n + -m + 1 + m = n + 1 by ring] at h) _, ?_⟩
  have he : (M.shift m).toDGModule.d (r.1 y) - (m.negOnePow : ℤ) • r.1 (M.toDGModule.d y) = 0 :=
    DFunLike.congr_fun r.2.2 y
  rw [sub_eq_zero] at he
  rw [map_zsmul, he, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, e]
  change r.1 ((a ^ p).1 • i.1 z.1) = (a ^ p).1 • z.1
  rw [r.2.1.2 (a ^ p).2.1, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, hri]

end DerivedGeometry.SemifreeModule
