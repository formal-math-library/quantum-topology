import Canon.Lemmas.ConfigurationSpace.PuncturedPlaneContraction
import Canon.Lemmas.ConfigurationSpace.FibreSequence

/-!
# The fundamental group of the punctured plane is free

The holonomy of the covering of the plane without `0, …, n - 1` is an isomorphism of the
fundamental group with the free group on `n` letters, because the covering is simply connected:
compact families in it contract. In particular the loops of a last point around `1, …, n` form a
free group of rank `n`.

## Main results

* `PuncturedPlane.holonomy_bijective`: the isomorphism.
* `PuncturedPlane.exists_mulEquiv_freeGroup`: the same as an equivalence.
-/

open Set
open scoped unitInterval

namespace PuncturedPlane

variable {n : ℕ}

/-- At a base point in the closed upper half plane the holonomy of the covering is bijective. -/
theorem holonomy_bijective (x : Points n) (hx : 0 ≤ x.1.im) :
    Function.Bijective (isLocalCocycle.holonomy x) := by
  let e : Cover n := ⟨x, 1⟩
  have he : e ∈ piece n (true, 1) := mem_piece_true.2 ⟨hx, rfl⟩
  refine ⟨(injective_iff_map_eq_one _).2 fun p => ?_, fun g => ?_⟩
  · induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
    intro hp
    obtain ⟨Γ, hΓ, hΓ0⟩ := (isCoveringMap (n := n)).exists_path_lifts γ.toContinuousMap e γ.source
    have hmono : ((isLocalCocycle (n := n)).isCoveringMap.monodromy
        (Path.Homotopic.Quotient.mk γ) ⟨e, rfl⟩).1 = Γ 1 :=
      congrArg (fun F : C(I, Cover n) => F 1)
        ((isLocalCocycle.isCoveringMap.eq_liftPath_iff' γ.source).2 ⟨hΓ, hΓ0⟩).symm
    have h1 : Γ 1 = e := by
      refine IsLocalCocycle.Total.ext ((congrFun hΓ 1).trans γ.target) ?_
      rw [← hmono]
      exact inv_eq_one.1 hp
    obtain ⟨H⟩ := homotopicRel_const Γ {0, 1} e he (by
      rintro a (rfl | rfl)
      exacts [hΓ0, h1])
    refine (Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun q => (H q).point
      continuous_toFun := (IsLocalCocycle.continuous_point _).comp H.continuous
      map_zero_left := fun t => (congrArg _ (H.apply_zero t)).trans (congrFun hΓ t)
      map_one_left := fun t => congrArg _ (H.apply_one t)
      prop' := fun s t ht => (congrArg _ (H.eq_fst s ht)).trans (congrFun hΓ t) }⟩).trans
      (Path.Homotopic.Quotient.mk_refl x)
  · obtain ⟨H⟩ := homotopicRel_const
      (ContinuousMap.const PUnit.{1} (⟨x, g⁻¹⟩ : Cover n)) ∅ e he (by simp)
    let Γ : C(I, Cover n) := ⟨fun s => H (unitInterval.symm s, PUnit.unit), by
      exact H.continuous.comp (by fun_prop)⟩
    have h0 : Γ 0 = e := by
      show H (unitInterval.symm 0, PUnit.unit) = e
      rw [unitInterval.symm_zero]
      exact H.apply_one _
    have h1 : Γ 1 = ⟨x, g⁻¹⟩ := by
      show H (unitInterval.symm 1, PUnit.unit) = _
      rw [unitInterval.symm_one]
      exact H.apply_zero _
    let γ : Path x x :=
      { toFun := fun s => (Γ s).point
        continuous_toFun := (IsLocalCocycle.continuous_point _).comp Γ.continuous
        source' := congrArg _ h0
        target' := congrArg _ h1 }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩
    have hmono : ((isLocalCocycle (n := n)).isCoveringMap.monodromy
        (Path.Homotopic.Quotient.mk γ) ⟨e, rfl⟩).1 = Γ 1 :=
      congrArg (fun F : C(I, Cover n) => F 1)
        ((isLocalCocycle.isCoveringMap.eq_liftPath_iff' γ.source).2 ⟨rfl, h0⟩).symm
    show ((isLocalCocycle (n := n)).isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk γ) ⟨e, rfl⟩).1.value⁻¹ = g
    rw [hmono, h1, inv_inv]

/-- The fundamental group of the plane without `0, …, n - 1` at a base point in the closed upper
half plane is free of rank `n`. -/
theorem exists_mulEquiv_freeGroup (x : Points n) (hx : 0 ≤ x.1.im) :
    Nonempty (FundamentalGroup (Points n) x ≃* FreeGroup (Fin n)) :=
  ⟨MulEquiv.ofBijective _ (holonomy_bijective x hx)⟩

end PuncturedPlane
