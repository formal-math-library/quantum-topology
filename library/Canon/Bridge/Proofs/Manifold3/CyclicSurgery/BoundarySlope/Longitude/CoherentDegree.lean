/-
The class of a coherent surface on the torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CoherentSurface

/-!
# The circles of a coherent surface count the class on the torus

In coordinates of a torus in which the slope is vertical a class that kills the slope is `d` on
horizontal circles and zero on vertical ones, so on the torus it is `d` times the algebraic
intersection number with the slope, up to one sign.

## Main results

* `Manifold3.CyclicSurgery.natAbs_map_slopeClass_eq`: the class on a slope.
-/

noncomputable section

open Set Function Topology
open scoped Manifold unitInterval

namespace Manifold3.CyclicSurgery

open Canon (windingHom)

/-- **The class on a slope.** If a map to the circle has degree `d` on a horizontal circle of
coordinates in which the slope `r` is vertical and kills `r`, its degree on a slope `t` is, in
absolute value, `|d|` times the distance of `r` and `t`. -/
theorem natAbs_map_slopeClass_eq {M : Type*} [TopologicalSpace M] {r : ℤ × ℤ}
    (hr : IsCoprime r.1 r.2) (τ : C(Circle × Circle, M)) (f : C(M, Circle))
    {φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ} (hfφ : windingHom f (τ (1, 1)) = φ)
    (hslope : φ (FundamentalGroup.map τ (1, 1) (slopeClass r)) = 1)
    {ψ : (Circle × Circle) ≃ₜ (Circle × Circle)}
    (hψ : (⟨fun u => ψ (1, u), by fun_prop⟩ : C(Circle, Circle × Circle)).Homotopic
      ⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩)
    {d : ℤ} (hd : windingHom (f.comp ⟨fun z => τ (ψ (z, 1)), by fun_prop⟩) 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Canon.circlePath)) =
      Multiplicative.ofAdd d)
    (t : ℤ × ℤ) :
    (φ (FundamentalGroup.map τ (1, 1) (slopeClass t))).toAdd.natAbs =
      slopeDistance r t * d.natAbs := by
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let k : C(Circle × Circle, Circle) := f.comp τ
  let h : C(Circle × Circle, Circle) := k.comp (ψ : C(Circle × Circle, Circle × Circle))
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Canon.circlePath) with hg
  have hk : ∀ γ, windingHom k (1, 1) γ = φ (FundamentalGroup.map τ (1, 1) γ) := fun γ => by
    rw [← hfφ, ← Canon.windingHom_map]
  -- the degrees in the coordinates
  have h10 : windingHom h (1, 1) (slopeClass (1, 0)) = Multiplicative.ofAdd d := by
    rw [windingHom_slopeClass, ← hg, ← hd]
    exact congrArg (fun F : C(Circle, Circle) => windingHom F 1 g)
      (ContinuousMap.ext fun z => by simp [h, k, circlesCurve, Circle.zpowMap])
  have h01 : windingHom h (1, 1) (slopeClass (0, 1)) = 1 := by
    rw [windingHom_slopeClass, ← hg]
    obtain ⟨F⟩ := hψ
    have := Canon.windingHom_eq_of_homotopy (k.comp F.toContinuousMap) (x := 1) Canon.circlePath
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg (fun F : C(Circle, Circle) => windingHom F 1 g)
        (ContinuousMap.ext fun z => by simp [h, circlesCurve, Circle.zpowMap])
    · rw [show (k.comp F.toContinuousMap).comp ⟨fun y => ((1 : I), y), by fun_prop⟩ =
        k.comp (circlesCurve r.1 r.2) from ContinuousMap.ext fun z => by
          simp [circlesCurve, Circle.zpowMap]]
      rw [← windingHom_slopeClass, hk]
      exact hslope
  have hdvd : ∀ γ, d ∣ (windingHom k (1, 1) γ).toAdd := by
    intro γ
    let p : Path ((1 : Circle), (1 : Circle)) (ψ (1, 1)) := PathConnectedSpace.somePath _ _
    have hconj := Canon.windingHom_conj_path k p
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ)
    rw [MulEquiv.symm_apply_apply] at hconj
    rw [hconj]
    induction FundamentalGroup.fundamentalGroupMulEquivOfPath p γ
      using Path.Homotopic.Quotient.ind with | mk l => ?_
    let l' : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
      (l.map ψ.symm.continuous).cast (ψ.symm_apply_apply _).symm (ψ.symm_apply_apply _).symm
    obtain ⟨j, L, hL, hj⟩ := Canon.exists_lift_loop k l
    have hl : windingHom h (1, 1) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l')) =
        Multiplicative.ofAdd j := Canon.windingHom_of_lift h l' L (fun s => by
      show Circle.exp (L s) = k (ψ (ψ.symm (l s)))
      rw [ψ.apply_symm_apply, hL]) hj
    obtain ⟨t, ht⟩ :=
      exists_slopeClass_eq (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l'))
    rw [← ht, show t = t.1 • ((1, 0) : ℤ × ℤ) + t.2 • ((0, 1) : ℤ × ℤ) by simp, slopeClass_add,
      slopeClass_zsmul, slopeClass_zsmul, map_mul, map_zpow, map_zpow, h10, h01, one_zpow,
      mul_one, ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff, smul_eq_mul] at hl
    show d ∣ (windingHom k (ψ (1, 1))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd
    rw [Canon.windingHom_of_lift k l L hL hj, toAdd_ofAdd, ← hl]
    exact dvd_mul_left d t.1
  -- the degrees on the axes
  set A := (windingHom k (1, 1) (slopeClass (1, 0))).toAdd with hA
  set B := (windingHom k (1, 1) (slopeClass (0, 1))).toAdd with hB
  have hlin : ∀ s : ℤ × ℤ, (windingHom k (1, 1) (slopeClass s)).toAdd = s.1 * A + s.2 * B :=
    fun s => by
      conv_lhs => rw [show s = s.1 • ((1, 0) : ℤ × ℤ) + s.2 • ((0, 1) : ℤ × ℤ) by simp]
      rw [slopeClass_add, slopeClass_zsmul, slopeClass_zsmul, map_mul, map_zpow, map_zpow,
        toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul]
  have h0 : r.1 * A + r.2 * B = 0 := by
    rw [← hlin, hk, hslope]
    rfl
  obtain ⟨u, v, huv⟩ := hr
  set e := u * B - v * A with he
  have hAe : A = -(r.2 * e) := by
    rw [he]; linear_combination (-A) * huv + u * h0
  have hBe : B = r.1 * e := by
    rw [he]; linear_combination (-B) * huv + v * h0
  have hde : d.natAbs = e.natAbs := by
    refine Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.2 (he ▸ dvd_sub
      (dvd_mul_of_dvd_right (hdvd _) u) (dvd_mul_of_dvd_right (hdvd _) v)))
      (Int.natAbs_dvd_natAbs.2 ?_)
    -- the horizontal circle is a class
    let c : C(Circle, Circle × Circle) := ⟨fun z => ψ (z, 1), by fun_prop⟩
    let p : Path ((1 : Circle), (1 : Circle)) (c 1) := PathConnectedSpace.somePath _ _
    obtain ⟨s, hs⟩ := exists_slopeClass_eq
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm (FundamentalGroup.map c 1 g))
    have hsd : (windingHom k (1, 1) (slopeClass s)).toAdd = d := by
      rw [hs, Canon.windingHom_conj_path, ← Canon.windingHom_map]
      exact congrArg Multiplicative.toAdd hd
    rw [← hsd, hlin, hAe, hBe]
    exact ⟨-(s.1 * r.2) + s.2 * r.1, by ring⟩
  rw [← hk, hlin, hAe, hBe, hde, slopeDistance, ← Int.natAbs_mul]
  congr 1
  ring

end Manifold3.CyclicSurgery

end
