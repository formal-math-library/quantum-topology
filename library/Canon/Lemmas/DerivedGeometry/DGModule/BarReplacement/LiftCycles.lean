import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Lift

/-!
# Lifts on sections of cycles

A cycle of a contracted resolution with scalar coefficients is the section of its image.  So the
lift of a multilinear map sends sections of cycles to the section of the value of the map: on
them it is strict, whereas on other elements it is so only up to homotopy.

## Main results

* `DerivedGeometry.ContractedResolution.eq_sec_of_mem_scalarSpan`;
* `DerivedGeometry.ContractedResolution.IsLift.apply_sec`.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul DerivedGeometry.SemifreeModule

namespace DerivedGeometry.ContractedResolution

variable {k : Type v} [CommRing k]

/-- A cycle with scalar coefficients is the section of its image. -/
theorem eq_sec_of_mem_scalarSpan {A : DGAlgCat.{u} k} {M : DGModule A}
    (R : ContractedResolution M) {x : R.Q.toDGModule.carrier} (hx : x ∈ R.Q.scalarSpan)
    (hd : R.Q.toDGModule.d x = 0) : x = R.sec (R.map.toLinearMap x) := by
  have h := R.d_homotopy x
  rw [R.homotopy_eq_zero hx, hd, map_zero, map_zero, add_zero] at h
  exact sub_eq_zero.1 h.symm

variable {A B : CommDGAlgCat.{u} k} {p : ℕ} {M : Fin p → DGModule A.obj}
  {N : DGModule B.obj} {φ : A.obj ⟶ B.obj} {S : Finset (Fin p)}
  {R : ∀ a, ContractedResolution (M a)} {R' : ContractedResolution N}

/-- A lift sends sections of cycles to the section of the value. -/
theorem IsLift.apply_sec {f : MultilinearMap φ M S N}
    {g : MultilinearMap φ (fun a => (R a).Q.toDGModule) S R'.Q.toDGModule}
    (hg : IsLift R R' f g) (x : ∀ a, (M a).Homog) (hx : ∀ a ∈ S, (M a).d (x a).val = 0) :
    g.toFun (fun a => ⟨(x a).degree, (R a).sec (x a).val, (R a).sec_mem (x a).mem⟩) =
      R'.sec (f.toFun x) := by
  let y : ∀ a, (R a).Q.toDGModule.Homog :=
    fun a => ⟨(x a).degree, (R a).sec (x a).val, (R a).sec_mem (x a).mem⟩
  have hspan : g.toFun y ∈ R'.Q.scalarSpan :=
    g.mem_of_mem_scalarSpan (M := fun a => (R a).Q) R'.Q.scalarSpan
      (fun c _ hv => R'.Q.algebraMap_smul_mem_scalarSpan c hv) hg.gen_mem y
      fun a _ => (R a).sec_mem_scalarSpan _
  have hd : R'.Q.toDGModule.d (g.toFun y) = 0 := by
    refine (g.d_apply' y).trans (Finset.sum_eq_zero fun a ha => ?_)
    have h0 : (R a).Q.toDGModule.d (y a).val = 0 := by
      change (R a).Q.toDGModule.d ((R a).sec (x a).val) = 0
      rw [(R a).d_sec, hx a ha, map_zero]
    rw [show (y a).boundary = ⟨(y a).degree - 1, 0, zero_mem _⟩ from DGModule.Homog.ext rfl h0,
      g.isGradedMultilinear.slot_zero ha, smul_zero]
  refine (R'.eq_sec_of_mem_scalarSpan hspan hd).trans (congrArg R'.sec ?_)
  refine (hg.map_apply y).trans (congrArg f.toFun (funext fun a => ?_))
  exact DGModule.Homog.ext rfl ((R a).map_sec _)

end DerivedGeometry.ContractedResolution
