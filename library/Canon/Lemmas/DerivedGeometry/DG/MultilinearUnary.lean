import Canon.DerivedGeometry.DG.MultilinearMap

/-!
# Multilinear maps with one input are semilinear maps

A map with one input is the map of a semilinear map of dg modules: its values on homogeneous
elements extend additively, as a dg module is the direct sum of its pieces.

## Main results

* `DerivedGeometry.DGModule.induction_deg`, `DerivedGeometry.DGModule.exists_extend_deg`.
* `DerivedGeometry.MultilinearMap.exists_eq_ofSemilinear`.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B : DGAlgCat.{u} k}

namespace DGModule

/-- What holds of homogeneous elements and of sums holds of every element. -/
theorem induction_deg (M : DGModule A) {P : M.carrier → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (homog : ∀ n, ∀ u ∈ M.deg n, P u) (x : M.carrier) :
    P x := by
  classical
  obtain ⟨y, rfl⟩ := M.isInternal.2 x
  induction y using DirectSum.induction_on with
  | zero => simpa using zero
  | of n u => simpa using homog n u u.2
  | add v w hv hw => simpa using add _ _ hv hw

/-- Additive maps on the pieces extend to the module. -/
theorem exists_extend_deg (M : DGModule A) {N : Type u} [AddCommGroup N]
    (h : ∀ n, M.deg n →+ N) : ∃ g : M.carrier →+ N, ∀ n (u : M.deg n), g u = h n u := by
  classical
  let e := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom M.deg) M.isInternal
  refine ⟨(DirectSum.toAddMonoid h).comp e.symm.toAddMonoidHom, fun n u => ?_⟩
  have he : e.symm (u : M.carrier) = DirectSum.of (fun i => M.deg i) n u :=
    e.symm_apply_eq.2 (DirectSum.coeAddMonoidHom_of M.deg n u).symm
  change DirectSum.toAddMonoid h (e.symm u) = _
  rw [he, DirectSum.toAddMonoid_of]

end DGModule

namespace MultilinearMap

variable {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A} {S : Finset (Fin p)} {N : DGModule B}

/-- A map with one input is the map of a semilinear map. -/
theorem exists_eq_ofSemilinear (f : MultilinearMap φ M S N) {a : Fin p} (hS : S = {a}) :
    ∃ (g : (M a).carrier →+ N.carrier)
      (hmem : ∀ {n : ℤ} {u : (M a).carrier}, u ∈ (M a).deg n → g u ∈ N.deg n)
      (hsmul : ∀ (r : A.carrier) (u : (M a).carrier), g (r • u) = φ.toAlgHom r • g u)
      (hd : ∀ u, g ((M a).d u) = N.d (g u)),
      f = ofSemilinear φ M a hS N g hmem hsmul hd := by
  classical
  subst hS
  let x₀ : ∀ b, (M b).Homog := fun b => ⟨0, 0, zero_mem _⟩
  obtain ⟨g, hg⟩ := (M a).exists_extend_deg fun n =>
    f.inSlot (Finset.mem_singleton_self a) x₀ n
  have hval : ∀ x, f.toFun x = g (x a).val := fun x => by
    refine Eq.trans ?_ (hg (x a).degree ⟨(x a).val, (x a).mem⟩).symm
    refine f.congr' fun b hb => ?_
    obtain rfl := Finset.mem_singleton.1 hb
    simp [DGModule.slot]
  have hslot : ∀ (n : ℤ) (u : (M a).carrier) (hu : u ∈ (M a).deg n),
      f.toFun (DGModule.slot x₀ a ⟨n, u, hu⟩) = g u := fun n u hu => by
    rw [hval, DGModule.slot, Function.update_self]
  have hmem : ∀ {n : ℤ} {u : (M a).carrier}, u ∈ (M a).deg n → g u ∈ N.deg n := fun {n u} hu => by
    have h := f.mem' (DGModule.slot x₀ a ⟨n, u, hu⟩)
    rw [hslot] at h
    simpa [DGModule.slot] using h
  have hbefore : ∀ d : Fin p → ℤ, before ({a} : Finset (Fin p)) a d = 0 := fun d => by
    simp [before]
  have hsmul : ∀ (r : A.carrier) (u : (M a).carrier), g (r • u) = φ.toAlgHom r • g u := by
    intro r u
    induction u using (M a).induction_deg with
    | zero => simp
    | add u v hu hv => simp [smul_add, hu, hv]
    | homog n u hu =>
      induction r using DirectSum.Decomposition.inductionOn A.deg with
      | zero => simp
      | add r s hr hs => simp only [map_add, add_smul, hr, hs]
      | @homogeneous e r =>
        let x := DGModule.slot x₀ a ⟨n, u, hu⟩
        have h := f.map_smul' (Finset.mem_singleton_self a) x r.1 r.2
        rw [hbefore, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, hval, hval] at h
        simpa [x, DGModule.slot, DGModule.Homog.smul] using h
  have hd : ∀ u, g ((M a).d u) = N.d (g u) := by
    intro u
    induction u using (M a).induction_deg with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | homog n u hu =>
      have h := f.d_apply' (DGModule.slot x₀ a ⟨n, u, hu⟩)
      rw [Finset.sum_singleton, hbefore, Int.negOnePow_zero, Units.val_one, one_smul, hval,
        hval] at h
      simpa [DGModule.slot, DGModule.Homog.boundary] using h.symm
  exact ⟨g, hmem, hsmul, hd, MultilinearMap.ext hval⟩

end MultilinearMap

end DerivedGeometry
