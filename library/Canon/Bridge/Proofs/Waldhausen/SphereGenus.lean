/-
The genus of a free splitting of the three-sphere.
-/
import Canon.Bridge.Proofs.Waldhausen.SurfaceGenus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.SideClasses

/-!
# The genus of a free splitting of the three-sphere

The zero set of a side of the three-sphere with connected edge is a closed connected orientable
surface, and by half lives, half dies its genus is the dimension of the first real cohomology of
the side.  When the group of the side is free that dimension is the rank.

## Main results

* `WaldhausenSphere.hasGenus_of_mulEquiv_freeGroup`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

open Canon

/-- A space with free fundamental group of rank `g` has real first cohomology of dimension `g`. -/
theorem finrank_realFirstCohomology {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) {g : ℕ} (e : FreeGroup (Fin g) ≃* FundamentalGroup X x) :
    Module.finrank ℝ (RealFirstCohomology X) = g := by
  let ea : (Fin g →₀ ℤ) ≃+ AbelianizedFundamentalGroup X x :=
    (FreeAbelianGroup.equivFinsupp (Fin g)).symm.trans
      (MulEquiv.toAdditive e.abelianizationCongr)
  let eh : (Fin g →₀ ℤ) ≃+ singularHomology 1 X :=
    ea.trans (Hurewicz.hurewiczIso x).toLinearEquiv.toAddEquiv
  let f : RealFirstCohomology X ≃ₗ[ℝ] (Fin g → ℝ) :=
    { toFun := fun u i => u (eh (Finsupp.single i 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => (Finsupp.liftAddHom fun i =>
        (zmultiplesHom ℝ) (w i)).comp eh.symm.toAddMonoidHom
      left_inv := fun u => by
        refine AddMonoidHom.ext fun a => ?_
        obtain ⟨b, rfl⟩ := eh.surjective a
        induction b using Finsupp.induction_linear with
        | zero => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | single i z =>
          have hz : (Finsupp.single i z : Fin g →₀ ℤ) = z • Finsupp.single i 1 := by simp
          rw [hz, map_zsmul, map_zsmul, map_zsmul]
          simp
      right_inv := fun w => funext fun i => by simp }
  rw [f.finrank_eq, Module.finrank_fin_fun]

/-- **The genus of a free splitting of the three-sphere** is the rank of a side. -/
theorem hasGenus_of_mulEquiv_freeGroup {h : SphereThree → ℝ} (hf : IsFreeSplitting h) {g : ℕ}
    (x : {y // 0 ≤ h y}) (e : FreeGroup (Fin g) ≃* FundamentalGroup {y // 0 ≤ h y} x) :
    HasGenus h g := by
  have hh : Chartwise.IsCompactSide h :=
    ⟨hf.contMDiff, hf.regular,
      (isClosed_le continuous_const hf.contMDiff.continuous).isCompact⟩
  have : PathConnectedSpace {y // 0 ≤ h y} :=
    isPathConnected_iff_pathConnectedSpace.1 hf.isPathConnected_nonneg
  obtain ⟨n, hn, -, hr⟩ := Sutured.exists_genus_finrank_side hh
    hf.isPathConnected_nonneg.isConnected hf.isConnected_zeros
  rw [finrank_realFirstCohomology x e] at hr
  subst hr
  obtain ⟨j, hj⟩ := exists_hasGenus (ManifoldOrientation.sphere 3) hh hf.isConnected_zeros
  have hχ := hn.unique hj.hasEulerChar
  obtain rfl : g = j := by omega
  exact hj

end WaldhausenSphere
