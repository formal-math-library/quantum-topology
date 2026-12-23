import Canon.Lemmas.DerivedGeometry.SingularSupport.ActionLinear

/-!
# The ring of functions on the singularities acts centrally

Composition of maps of any degrees, on total modules of maps, is linear over the ring of functions
on the singularities on both sides.

* `DerivedGeometry.DG.TotalHom.comp`: composition.
* `DerivedGeometry.DG.TotalHom.comp_smul`, `DerivedGeometry.DG.TotalHom.smul_comp`: linearity.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG.TotalHom

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F G H : SemifreeModule R.obj}

/-- Composition of maps of any degrees, on total modules. -/
noncomputable def comp : TotalHom G H →+ TotalHom F G →+ TotalHom F H :=
  DirectSum.toAddMonoid fun m => AddMonoidHom.flip (DirectSum.toAddMonoid fun n =>
    AddMonoidHom.flip (((DirectSum.of _ (n + m)).compHom).comp (homComp rfl)))

theorem comp_of {m n l : ℤ} (h : n + m = l) (y : homHomology G.toDGModule H.toDGModule m)
    (x : homHomology F.toDGModule G.toDGModule n) :
    comp (DirectSum.of _ m y) (DirectSum.of _ n x) = DirectSum.of _ l (homComp h y x) := by
  subst h
  rw [comp, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply, DirectSum.toAddMonoid_of]
  rfl

variable [Fact (IsSemifree R)] (s : SingularityRing R) (y : TotalHom G H) (x : TotalHom F G)

theorem smul_comp : comp (s • y) x = s • comp y x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', smul_add]
  | of n x =>
    refine map_smul_of_generators (comp.flip (DirectSum.of _ n x)) (fun a m y => ?_)
      (fun ξ m y => ?_) s y
    · obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
      rw [← DirectSum.of_smul, AddMonoidHom.flip_apply, AddMonoidHom.flip_apply, comp_of rfl,
        comp_of rfl, ← DirectSum.of_smul]
      refine congrArg _ ?_
      rw [smul_homHomology, smul_homHomology]
      exact (homComp_assoc rfl (add_zero m) (add_zero (n + m)) rfl _ y x).symm
    · rw [ι_smul_of, AddMonoidHom.flip_apply, AddMonoidHom.flip_apply,
        comp_of (show n + (m - 2) = n + m - 2 by ring), comp_of rfl, ι_smul_of]
      refine congrArg _ ((homComp_assoc (add_comm n (-2)) _ (show -2 + n + m = n + m - 2 by ring)
        _ y (contractAtiyah G ξ) x).symm.trans ?_)
      exact (congrArg (homComp _ y) (contractAtiyah_natural (add_comm n (-2)) rfl ξ x)).trans
        (homComp_assoc rfl rfl _ _ y x (contractAtiyah F ξ))

theorem comp_smul : comp y (s • x) = s • comp y x := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, smul_zero]
  | add y y' hy hy' =>
    rw [map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hy, hy', smul_add]
  | of m y =>
    refine map_smul_of_generators (comp (DirectSum.of _ m y)) (fun a n x => ?_)
      (fun ξ n x => ?_) s x
    · obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
      rw [← DirectSum.of_smul, comp_of rfl, comp_of rfl, ← DirectSum.of_smul]
      refine congrArg _ ?_
      rw [smul_homHomology, smul_homHomology]
      exact (homComp_assoc (add_zero n) (zero_add m) rfl rfl y _ x).trans
        ((congrArg (fun t => homComp rfl t x) (scalarCycle_comm a y)).trans
          (homComp_assoc rfl (add_zero m) (add_zero (n + m)) rfl _ y x).symm)
    · rw [ι_smul_of, comp_of (show n - 2 + m = n + m - 2 by ring), comp_of rfl, ι_smul_of]
      exact congrArg _ (homComp_assoc _ _ _ _ _ _ _)

end DerivedGeometry.DG.TotalHom
