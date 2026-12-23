import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Lemmas.DerivedGeometry.DGModule.TruncationCone
import Canon.Lemmas.DerivedGeometry.SupportConditions.CofibreClosed

/-!
# Shifts in classes closed under cofibres and retracts

A class of semifree modules closed under cofibres and retracts up to homotopy holds of a module
as soon as it holds of one isomorphic to it in the homotopy category of modules, and it is closed
under all shifts: the shift by one is the cofibre of a map to an acyclic module.

## Main results

* `DerivedGeometry.SemifreeModule.IsCofibreClosed.of_hoObj_iso`;
* `DerivedGeometry.SemifreeModule.IsCofibreClosed.shift`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry.SemifreeModule

open DGModule (homClass homCycleOfHom homId homCycles homComp)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Shifting twice is shifting once. -/
theorem nonempty_shift_shift_add_iso (M : SemifreeModule R.1.obj) (a b : ℤ) :
    Nonempty (hoObj (moduleObject R ((M.shift a).shift b)) ≅
      hoObj (moduleObject R (M.shift (a + b)))) := by
  obtain ⟨i, r, hri, hir⟩ := exists_shiftCycles M a
  obtain ⟨i', r', hri', hir'⟩ := exists_shiftCycles (M.shift a) b
  obtain ⟨i₂, r₂, hri₂, hir₂⟩ := exists_shiftCycles M (a + b)
  refine nonempty_iso_of_homClass
    ⟨r₂.1.comp (i.1.comp i'.1), DGModule.comp_mem_homCycles (show -b + -a + (a + b) = 0 by omega)
      r₂.2 (DGModule.comp_mem_homCycles rfl i.2 i'.2)⟩
    ⟨r'.1.comp (r.1.comp i₂.1), DGModule.comp_mem_homCycles (show -(a + b) + a + b = 0 by omega)
      r'.2 (DGModule.comp_mem_homCycles rfl r.2 i₂.2)⟩ ?_ ?_
  · exact (DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => (congrArg (fun z => r'.1 (r.1 z)) (hir₂ _)).trans
        ((congrArg r'.1 (hri (i'.1 x))).trans (hri' x)))))
  · exact (DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => (congrArg (fun z => r₂.1 (i.1 z)) (hir' _)).trans
        ((congrArg r₂.1 (hir (i₂.1 x))).trans (hri₂ x)))))

namespace IsCofibreClosed

variable {Q : SemifreeModule R.1.obj → Prop}
  (hret : ∀ {L L' : SemifreeModule R.1.obj} (a : L.toDGModule ⟶ L'.toDGModule)
    (b : L'.toDGModule ⟶ L.toDGModule),
    homClass (homCycleOfHom (a ≫ b)) = homId L.toDGModule → Q L' → Q L)

include hret

/-- A class closed under retracts up to homotopy holds of isomorphic objects together. -/
theorem of_hoObj_iso {L L' : SemifreeModule R.1.obj}
    (e : hoObj (moduleObject R L) ≅ hoObj (moduleObject R L')) (h : Q L') : Q L := by
  obtain ⟨c, hc⟩ := exists_homMk_chainMapEdge e.hom
  obtain ⟨d, hd⟩ := exists_homMk_chainMapEdge e.inv
  obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq d
  refine hret f g ?_ h
  exact (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))).trans
    ((homMk_chainMapEdge_eq_iff.1 (((homMk_chainMapEdge_comp _ _).symm.trans
      ((congrArg₂ (· ≫ ·) hc hd).trans e.hom_inv_id)).trans homMk_chainMapEdge_id.symm)).trans
        (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))))

variable (hQ : IsCofibreClosed Q)
include hQ

/-- **A class closed under cofibres and retracts is closed under shifts.** -/
theorem shift {M : SemifreeModule R.1.obj} (hM : Q M) (a : ℤ) : Q (M.shift a) := by
  have hone : ∀ X : SemifreeModule R.1.obj, Q X ↔ Q (X.shift 1) := fun X => by
    obtain ⟨q, e, hq⟩ := X.exists_isCellQuotient_cone (𝟙 X.toDGModule)
    have hcone : Q (cone (𝟙 X.toDGModule)) := hQ.of_acyclic fun n =>
      homologyVanishes_cone_of_bijOn (𝟙 X.toDGModule)
        (fun y hy => ⟨y, hy, (sub_self y).symm ▸ zero_mem _⟩) fun _ _ h => h
    exact ⟨fun h => hQ.quotient hq h hcone, fun h => hQ.sub hq hcone h⟩
  have hadd : ∀ b c : ℤ, Q ((M.shift b).shift c) ↔ Q (M.shift (b + c)) := fun b c => by
    obtain ⟨e⟩ := nonempty_shift_shift_add_iso M b c
    exact ⟨of_hoObj_iso hret e.symm, of_hoObj_iso hret e⟩
  have hstep : ∀ b : ℤ, Q (M.shift b) ↔ Q (M.shift (b + 1)) := fun b =>
    (hone _).trans (hadd b 1)
  have hzero : Q (M.shift 0) := by
    obtain ⟨e⟩ := nonempty_shift_shift_iso (R := R) M (add_zero (0 : ℤ))
    exact (hadd 0 0).1 (of_hoObj_iso hret e hM)
  induction a with
  | zero => exact hzero
  | succ b hb => exact (hstep b).1 hb
  | pred b hb => exact (hstep (-(b : ℤ) - 1)).2 (by rwa [sub_add_cancel])

end IsCofibreClosed

end DerivedGeometry.SemifreeModule

end
