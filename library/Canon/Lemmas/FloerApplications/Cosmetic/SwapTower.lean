/-
The exchange of the two levels of a knot complex as a renaming of the complexes `A⁺ₛ`.
-/
import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.FloerAnalysis.ALG.Staircase
import Canon.Lemmas.KnotFloer.HatCone.ConeDegrees
import Canon.Lemmas.KnotFloer.HatCone.HatThresholds
import Canon.Lemmas.KnotFloer.PlusCone.TopLevel
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipTransfer
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapBasepoints

/-!
# The exchanged complex and `A⁺` at the opposite label

When the basis element `[x, a]` is renamed `[x, a + A x + t]` the complex `A⁺` of the label `-t`
becomes `A⁺` of the label `t` of the exchanged complex, the degrees raised by `2 t`, and the
complex `C{j ≥ 0}` becomes `B⁺` of the exchanged one.  So a bare tower at `-t` whose bottom has
degree `-2 t` is a bare tower of the exchanged complex with bottom in degree zero.

## Main results

* `FarFloer.Cosmetic.infinityDifferential_swap_apply`: the entries of the exchanged differential.
* `FarFloer.Cosmetic.regionRank_swap`: the homology of a transposed region.
* `FarFloer.Cosmetic.hasSphereColumn_swap`: the column of the exchanged complex.
* `FarFloer.Cosmetic.exists_isSphereClass_swap`: the bare tower carried over.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis

open KnotFloer KnotFloer.SurgeryFormula KnotFloer.PlusCone KnotFloer.HatCone

namespace FarFloer.Cosmetic

variable {G : Type*} (C : KnotComplex G)

/-- **The entries of the exchanged differential** on the renamed basis elements. -/
theorem infinityDifferential_swap_apply (x y : G) (a b m : ℤ) :
    infinityDifferential C.swap.differential (single (x, a + C.alexander x + m) 1)
        (y, b + C.alexander y + m) =
      infinityDifferential C.differential (single (x, a) 1) (y, b) := by
  have hm : ∀ a' b' : ℤ, infinityDifferential C.swap.differential (single (x, a' + m) 1)
      (y, b' + m) = infinityDifferential C.swap.differential (single (x, a') 1) (y, b') := by
    intro a' b'
    have h := LinearMap.congr_fun (C.swap.infinityShift_comp_infinityDifferential m)
      (single (x, a' + m) 1)
    simp only [LinearMap.comp_apply, infinityShift, lmapDomain_apply, mapDomain_single,
      add_sub_cancel_right] at h
    rw [← h]
    conv_rhs => rw [show (y, b') = ((y, b' + m).1, (y, b' + m).2 - m) by simp]
    exact (mapDomain_apply (fun p q hpq => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      exact Prod.ext h1 (sub_left_injective h2)) _ _).symm
  rw [hm]
  have h := DFunLike.congr_fun
    (LinearMap.congr_fun C.levelShift_comp_infinityDifferential (single (x, a) 1))
    (y, b + C.alexander y)
  simp only [LinearMap.comp_apply, levelShift_single] at h
  rw [← h, levelShift, lmapDomain_apply]
  generalize infinityDifferential C.differential (single (x, a) 1) = v
  exact mapDomain_apply (f := fun p : G × ℤ => (p.1, p.2 + C.alexander p.1)) (fun p q hpq => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    simp only at h1 h2
    exact Prod.ext h1 (by rw [h1] at h2; exact add_right_cancel h2)) v (y, b)

/-- **A region and the transposed one of the exchanged complex** have homologies of one
dimension. -/
theorem regionRank_swap (S : Set (ℤ × ℤ)) [Finite (regionBasis C.alexander S : Set (G × ℤ))] :
    regionRank (infinityDifferential C.swap.differential) C.swap.alexander (Prod.swap ⁻¹' S) =
      regionRank (infinityDifferential C.differential) C.alexander S := by
  let τ : G × ℤ ≃ G × ℤ :=
    { toFun := fun p => (p.1, p.2 + C.alexander p.1)
      invFun := fun p => (p.1, p.2 - C.alexander p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h : regionBasis C.swap.alexander (Prod.swap ⁻¹' S) = τ '' regionBasis C.alexander S := by
    ext ⟨x, a⟩
    rw [Equiv.image_eq_preimage_symm]
    show (a + -C.alexander x, a) ∈ S ↔
      (a - C.alexander x, a - C.alexander x + C.alexander x) ∈ S
    rw [sub_add_cancel, sub_eq_add_neg]
  rw [regionRank, regionRank, h]
  refine (homologyEquivOfEquiv (Finsupp.domLCongr (τ.image (regionBasis C.alexander S)))
    ?_).finrank_eq.symm
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
  obtain ⟨q, rfl⟩ := (τ.image (regionBasis C.alexander S)).surjective q
  simp only [LinearMap.comp_apply, lsingle_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single,
    Equiv.symm_apply_apply, projection_single_apply]
  have := infinityDifferential_swap_apply C p.1.1 q.1.1 p.1.2 q.1.2 0
  simp only [add_zero] at this
  exact this.symm

variable (t : ℤ)

/-- The renaming of the basis of `A⁺` at `-t` as that of the exchanged complex at `t`. -/
def swapEquiv : regionBasis C.alexander (aRegion (-t)) ≃ regionBasis C.swap.alexander (aRegion t)
    where
  toFun p := ⟨(p.1.1, p.1.2 + C.alexander p.1.1 + t), by
    have h : (0 : ℤ) ≤ max p.1.2 (p.1.2 + C.alexander p.1.1 - -t) := p.2
    show (0 : ℤ) ≤ max (p.1.2 + C.alexander p.1.1 + t)
      (p.1.2 + C.alexander p.1.1 + t + -C.alexander p.1.1 - t)
    omega⟩
  invFun p := ⟨(p.1.1, p.1.2 - C.alexander p.1.1 - t), by
    have h : (0 : ℤ) ≤ max p.1.2 (p.1.2 + -C.alexander p.1.1 - t) := p.2
    show (0 : ℤ) ≤ max (p.1.2 - C.alexander p.1.1 - t)
      (p.1.2 - C.alexander p.1.1 - t + C.alexander p.1.1 - -t)
    omega⟩
  left_inv p := Subtype.ext (Prod.ext rfl (show _ = p.1.2 by simp only; ring))
  right_inv p := Subtype.ext (Prod.ext rfl (show _ = p.1.2 by simp only; ring))

/-- The renaming of the chains. -/
def swapChain : (aComplex C (-t)).Chain ≃ₗ[ZMod 2] (aComplex C.swap t).Chain :=
  Finsupp.domLCongr (swapEquiv C t)

variable {C t}

/-- The renamed chain at a renamed basis element. -/
theorem swapChain_apply (v : (aComplex C (-t)).Chain)
    (p : regionBasis C.alexander (aRegion (-t))) :
    swapChain C t v (swapEquiv C t p) = v p := by
  simp [swapChain, Finsupp.equivMapDomain_apply]

/-- The renaming is a chain map. -/
theorem swapChain_d (v : (aComplex C (-t)).Chain) :
    swapChain C t ((aTower C (-t)).d v) = (aTower C.swap t).d (swapChain C t v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p c =>
    rw [← smul_single_one p c]
    simp only [map_smul]
    refine congrArg (c • ·) (Finsupp.ext fun q => ?_)
    obtain ⟨q, rfl⟩ := (swapEquiv C t).surjective q
    rw [swapChain_apply]
    simp only [swapChain, Finsupp.domLCongr_single]
    refine (projection_apply_single _ _ _ _ _).trans (Eq.trans ?_
      (projection_apply_single _ _ _ _ _).symm)
    exact (infinityDifferential_swap_apply C p.1.1 q.1.1 p.1.2 q.1.2 t).symm

/-- The renaming commutes with `U`. -/
theorem swapChain_U (v : (aComplex C (-t)).Chain) :
    swapChain C t ((aTower C (-t)).U v) = (aTower C.swap t).U (swapChain C t v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p c =>
    rw [← smul_single_one p c]
    simp only [map_smul]
    refine congrArg (c • ·) (Finsupp.ext fun q => ?_)
    obtain ⟨q, rfl⟩ := (swapEquiv C t).surjective q
    rw [swapChain_apply]
    simp only [swapChain, Finsupp.domLCongr_single]
    refine (projection_apply_single _ _ _ _ _).trans (Eq.trans ?_
      (projection_apply_single _ _ _ _ _).symm)
    simp only [infinityShift, lmapDomain_apply, mapDomain_single]
    classical
    rw [Finsupp.single_apply, Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    simp only [swapEquiv, Equiv.coe_fn_mk, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1]
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2
      omega

/-- The renaming raises the degrees by `2 t`. -/
theorem swapChain_mem_deg {e : ℤ} {v : (aComplex C (-t)).Chain}
    (hv : v ∈ (aTower C (-t)).deg e) : swapChain C t v ∈ (aTower C.swap t).deg (e + 2 * t) := by
  intro q hq
  obtain ⟨q, rfl⟩ := (swapEquiv C t).surjective q
  have hq' : v q ≠ 0 := by
    rw [← swapChain_apply]
    exact mem_support_iff.1 hq
  have h : C.maslov q.1.1 + 2 * q.1.2 = e := hv (mem_support_iff.2 hq')
  show C.maslov q.1.1 - 2 * C.alexander q.1.1 + 2 * (q.1.2 + C.alexander q.1.1 + t) = e + 2 * t
  omega

variable (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C)

include hcol hC in
/-- The row has the homology of the three-sphere. -/
theorem hasSphereRow_of_flip : HasSphereRow C := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨he, e', he', hfg, hgf⟩ := (flipEquivalence C hC).2.1
  exact ⟨e' c, Tower.IsSphereClass.map hc
    ⟨LinearMap.congr_fun he'.1, LinearMap.congr_fun he'.2.1, he'.2.2⟩
    ⟨LinearMap.congr_fun he.1, LinearMap.congr_fun he.2.1, he.2.2⟩ hfg hgf⟩

/-- The renaming of the basis of `C{j ≥ 0}` as that of `B⁺` of the exchanged complex. -/
def swapRowEquiv :
    regionBasis C.alexander bRegion' ≃ regionBasis C.swap.alexander bRegion where
  toFun p := ⟨(p.1.1, p.1.2 + C.alexander p.1.1), p.2⟩
  invFun p := ⟨(p.1.1, p.1.2 - C.alexander p.1.1), by
    show (0 : ℤ) ≤ p.1.2 - C.alexander p.1.1 + C.alexander p.1.1
    rw [sub_add_cancel]
    exact p.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))
  right_inv p := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))

include hcol hC in
/-- **The column of the exchanged complex has the homology of the three-sphere.** -/
theorem hasSphereColumn_swap : HasSphereColumn C.swap := by
  obtain ⟨c, hc⟩ := hasSphereRow_of_flip hcol hC
  let R : (bComplex' C).Chain ≃ₗ[ZMod 2] (bComplex C.swap).Chain :=
    Finsupp.domLCongr (swapRowEquiv (C := C))
  have hR : ∀ v p, R v (swapRowEquiv p) = v p := fun v p => by
    simp [R, Finsupp.equivMapDomain_apply]
  have hd : ∀ v, R ((rowTower C).d v) = (columnTower C.swap).d (R v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single p a =>
      rw [← smul_single_one p a]
      simp only [map_smul]
      refine congrArg (a • ·) (Finsupp.ext fun q => ?_)
      obtain ⟨q, rfl⟩ := (swapRowEquiv (C := C)).surjective q
      rw [hR]
      simp only [R, Finsupp.domLCongr_single]
      refine (projection_apply_single _ _ _ _ _).trans (Eq.trans ?_
        (projection_apply_single _ _ _ _ _).symm)
      have := infinityDifferential_swap_apply C p.1.1 q.1.1 p.1.2 q.1.2 0
      simp only [add_zero] at this
      exact this.symm
  have hU : ∀ v, R ((rowTower C).U v) = (columnTower C.swap).U (R v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single p a =>
      rw [← smul_single_one p a]
      simp only [map_smul]
      refine congrArg (a • ·) (Finsupp.ext fun q => ?_)
      obtain ⟨q, rfl⟩ := (swapRowEquiv (C := C)).surjective q
      rw [hR]
      simp only [R, Finsupp.domLCongr_single]
      refine (projection_apply_single _ _ _ _ _).trans (Eq.trans ?_
        (projection_apply_single _ _ _ _ _).symm)
      simp only [infinityShift, lmapDomain_apply, mapDomain_single]
      classical
      rw [Finsupp.single_apply, Finsupp.single_apply]
      refine if_congr ?_ rfl rfl
      simp only [swapRowEquiv, Equiv.coe_fn_mk, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h1]
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h1] at h2
        omega
  refine ⟨R c, fun q hq => ?_, by rw [← hU, hc.U_eq, map_zero], by rw [← hd, hc.d_eq, map_zero],
    fun w hw hdw => ?_, fun z hzU hzd => ?_⟩
  · obtain ⟨q, rfl⟩ := (swapRowEquiv (C := C)).surjective q
    have h : C.maslov q.1.1 + 2 * q.1.2 = 0 := hc.mem_deg (mem_support_iff.2 (by
      rw [← hR]
      exact mem_support_iff.1 hq))
    show C.maslov q.1.1 - 2 * C.alexander q.1.1 + 2 * (q.1.2 + C.alexander q.1.1) = 0
    omega
  · obtain ⟨w, rfl⟩ := R.surjective w
    exact hc.not_boundary w (R.injective (by rw [hU, hw, map_zero]))
      (R.injective (by rw [hd, hdw]))
  · obtain ⟨z, rfl⟩ := R.surjective z
    obtain ⟨a, w, hw, rfl⟩ := hc.span z (R.injective (by rw [hU, hzU, map_zero]))
      (R.injective (by rw [hd, hzd, map_zero]))
    exact ⟨a, R w, by rw [← hU, hw, map_zero], by rw [map_add, map_smul, hd]⟩

include hcol in
/-- **A hook with the homology of a point makes `A⁺ₛ` a bare tower**: the bottom of the tower is
the class of the part killed by `U`. -/
theorem exists_isSphereClass_of_finrank_eq_one {s : ℤ}
    (h1 : Module.finrank (ZMod 2) (hatSpace C s) = 1) :
    ∃ x, ((aTower C s).shift (2 * -vee C s)).IsSphereClass x := by
  obtain ⟨b, hb, -⟩ := hcol.choose_spec.exists_sphereSeq
  obtain ⟨t', ht⟩ := exists_towerLift hb s
  obtain ⟨x, hx, hU, hd, hne, -⟩ := exists_bottom_cycle hb ht
  have hx0 : hatClass x hU hd ≠ 0 := fun h0 => by
    obtain ⟨u, -, hu⟩ := hatClass_eq_zero.1 h0
    exact hne ⟨u, hu⟩
  refine ⟨x, by rw [Tower.shift_deg, zero_add]; exact hx, hU, hd,
    fun w _ hw => hne ⟨w, hw⟩, fun z hzU hzd => ?_⟩
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hx0).1 h1 (hatClass z hzU hzd)
  have hU' : (aTower C s).U (z - a • x) = 0 := by
    rw [map_sub, map_smul, hU, show (aTower C s).U z = 0 from hzU, smul_zero, sub_zero]
  have hd' : (aTower C s).d (z - a • x) = 0 := by
    rw [map_sub, map_smul, hd, show (aTower C s).d z = 0 from hzd, smul_zero, sub_zero]
  have h0 : hatClass (z - a • x) hU' hd' = 0 := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    · rw [zero_smul] at ha
      simp only [zero_smul, sub_zero]
      exact ha.symm
    · rw [one_smul] at ha
      have : hatClass (z - (1 : ZMod 2) • x) hU' hd' = hatClass (z - x)
          (by rwa [one_smul] at hU') (by rwa [one_smul] at hd') := by
        simp only [one_smul]
      rw [this, ← sub_eq_zero.2 ha.symm]
      exact hatClass_sub hzU hzd hU hd
  obtain ⟨w, hw, hwd⟩ := hatClass_eq_zero.1 h0
  exact ⟨a, w, hw, (add_eq_of_eq_sub' hwd).symm⟩

include hcol hC in
/-- **A bare tower of the exchanged complex** from one at the opposite label with `Hₛ = 0`: its
bottom is in degree zero, so `Vₜ` of the exchanged complex vanishes. -/
theorem exists_isSphereClass_swap (ht : vee C (-t) = t)
    (h1 : Module.finrank (ZMod 2) (hatSpace C (-t)) = 1) :
    vee C.swap t = 0 ∧ ∃ x, ((aTower C.swap t).shift 0).IsSphereClass x := by
  obtain ⟨x, hx⟩ := exists_isSphereClass_of_finrank_eq_one hcol h1
  have hxdeg : x ∈ (aTower C (-t)).deg (2 * -vee C (-t)) := by
    have := hx.mem_deg
    rwa [Tower.shift_deg, zero_add] at this
  have hc : ((aTower C.swap t).shift 0).IsSphereClass (swapChain C t x) := by
    refine ⟨?_, ?_, ?_, fun w hw hdw => ?_, fun z hzU hzd => ?_⟩
    · rw [Tower.shift_deg]
      convert swapChain_mem_deg hxdeg using 2
      omega
    · show (aTower C.swap t).U _ = 0
      rw [← swapChain_U, show (aTower C (-t)).U x = 0 from hx.U_eq, map_zero]
    · show (aTower C.swap t).d _ = 0
      rw [← swapChain_d, show (aTower C (-t)).d x = 0 from hx.d_eq, map_zero]
    · obtain ⟨w, rfl⟩ := (swapChain C t).surjective w
      exact hx.not_boundary w
        ((swapChain C t).injective (by rw [map_zero]; exact (swapChain_U w).trans hw))
        ((swapChain C t).injective ((swapChain_d w).trans hdw))
    · obtain ⟨z, rfl⟩ := (swapChain C t).surjective z
      obtain ⟨a, w, hw, rfl⟩ := hx.span z
        ((swapChain C t).injective (by rw [map_zero]; exact (swapChain_U z).trans hzU))
        ((swapChain C t).injective (by rw [map_zero]; exact (swapChain_d z).trans hzd))
      refine ⟨a, swapChain C t w, ?_, ?_⟩
      · show (aTower C.swap t).U _ = 0
        rw [← swapChain_U, show (aTower C (-t)).U w = 0 from hw, map_zero]
      · rw [map_add, map_smul]
        exact congrArg _ (swapChain_d w)
  refine ⟨?_, _, hc⟩
  obtain ⟨b, hb, -⟩ := (hasSphereColumn_swap hcol hC).choose_spec.exists_sphereSeq
  obtain ⟨t', ht'⟩ := exists_towerLift hb t
  obtain ⟨y, hy, hyU, hyd, hyne, -⟩ := exists_bottom_cycle hb ht'
  by_contra hne
  obtain ⟨w, -, -, hw⟩ := Tower.exists_boundary_of_ne_zero hc (e := 2 * -vee C.swap t)
    (by omega) (by rw [Tower.shift_deg, add_zero]; exact hy) hyU hyd
  exact hyne ⟨w, hw⟩

end FarFloer.Cosmetic

end
