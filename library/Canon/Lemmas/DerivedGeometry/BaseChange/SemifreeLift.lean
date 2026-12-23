import Canon.Lemmas.DerivedGeometry.DGModule.Resolution
import Canon.Lemmas.DerivedGeometry.SemifreeLifting

/-!
# Lifting out of semifree modules through acyclic surjections

A map out of a semifree module lifts strictly through a map that is surjective in each degree
and has acyclic kernel.

## Main results

* `DerivedGeometry.SemifreeModule.exists_comp_eq`: the lifting.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- **A map out of a semifree module lifts through an acyclic surjection.** -/
theorem exists_comp_eq {V W : DGModule A} {p : V ⟶ W} (hp : DGModule.IsAcyclicSurjection p)
    (f : M.toDGModule ⟶ W) : ∃ g : M.toDGModule ⟶ V, g ≫ p = f := by
  classical
  let dA : A.carrier →+ A.carrier := A.d.toAddMonoidHom
  let b : Module.Basis M.basis A.carrier M.toDGModule.carrier :=
    (Finsupp.basisSingleOne : Module.Basis M.basis A.carrier (M.basis →₀ A.carrier))
  have hb : ∀ i, b i = (M.gen i).val := fun i => congrFun Finsupp.coe_basisSingleOne i
  have hrepr : ∀ i j, b.repr (M.toDGModule.d (b i)) j = M.differential i j := fun i j => by
    rw [hb, M.d_gen]
    rfl
  have hA : ⨆ l, (A.deg l).toAddSubgroup = ⊤ :=
    eq_top_iff.2 fun a _ => DGModule.induction_on (M := DGModule.self A) a
      (zero_mem (⨆ l, (A.deg l).toAddSubgroup))
      (fun n y hy => AddSubgroup.mem_iSup_of_mem n hy)
      fun y z hy hz => add_mem (S := AddSubgroup A.carrier) hy hz
  obtain ⟨φ, hφ, hφd, hpφ⟩ := exists_lift_of_semifree (degA := fun l => (A.deg l).toAddSubgroup)
    (dA := dA) hA (dM := M.toDGModule.d) (degV := V.deg) (dV := V.d) (degW := W.deg) (dW := W.d)
    (fun m ha => M.toDGModule.d_smul m ha) M.toDGModule.d_d (fun v ha => V.d_smul v ha)
    (fun ha hv => V.smul_mem ha hv) b M.degree (fun j i => M.rank j < M.rank i)
    (InvImage.wf M.rank wellFounded_lt)
    (fun i j h => M.rank_lt i j (by rwa [hrepr] at h))
    (fun i j => by rw [hrepr]; exact M.differential_mem i j) p.toLinearMap
    (fun n z hz hdz w hw hwz => exists_preimage_of_acyclic_kernel V.deg W.deg V.d W.d
      p.toLinearMap.toAddMonoidHom V.d_mem V.d_d p.map_d hp.1 hp.2 n hz hdz hw hwz)
    f.toLinearMap (fun i => by rw [hb]; exact f.map_mem (M.gen_mem i)) f.map_d
  refine ⟨M.lift (fun i => φ (M.gen i).val) (fun i => hb i ▸ hφ i) (fun i => ?_), ?_⟩
  · rw [← hφd, M.d_gen]
    exact LinearMap.congr_fun (Finsupp.lhom_ext' fun j => LinearMap.ext_ring (by
      change φ _ = M.extend V _ (Finsupp.single j 1)
      rw [Finsupp.linearCombination_single, one_smul]
      rfl) : φ = M.extend V fun j => φ (M.gen j).val) _
  · refine M.hom_ext fun i => ?_
    rw [DGModule.comp_apply, M.lift_gen]
    exact LinearMap.congr_fun hpφ _

end DerivedGeometry.SemifreeModule
