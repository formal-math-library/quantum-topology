/-
The bounds of an orbit in the frame of a cusp.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LorentzLabels
import Canon.Diagram.MoveBound.Proofs.Tower.CuspHeightOne
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Packing.Thick

/-!
# The bounds of an orbit in the frame of a cusp

In a frame at a cusp the orbit of the point of height one has height at most one at every cusp.
So an element with bounded matrix moves this point boundedly, and at a cusp whose coordinate has
a bounded matrix one of the highest points of the orbit, taken modulo the lattice of the cusp, is
within a polynomial of the point.  The points of the orbit in a ball are boundedly many.

## Main results

* `LowDimensionalTopology.Tower.exists_orbit_bounds`: displacements, cusps and counts.
-/

open Canon (IsCuspData)
open Canon.UpperHalfSpace3 (toIsometryEquiv)
open Hyperbolic Hyperbolic.UpperHalfSpace Set Manifold3.Straighten
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The translation matrices translate. -/
theorem translationMatrix_smul_eq_shift (v : ℂ) (p : UpperHalfSpace) :
    Canon.UpperHalfSpace3.translationMatrix v • p = UpperHalfSpace.shift v p :=
  toOther.injective (by rw [toOther_smul, toOther_shift])

/-- The distance is at most the Euclidean one over the geometric mean of the heights. -/
theorem dist_le_div_sqrt (p q : UpperHalfSpace) :
    dist p q ≤ √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / √(p.t * q.t) := by
  rw [UpperHalfSpace.dist_eq]
  refine le_trans (b := 2 * (√(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) /
    (2 * √(p.t * q.t)))) ?_ (by ring_nf; rfl)
  exact mul_le_mul_of_nonneg_left ((Real.self_le_sinh_iff.2 (Real.arsinh_nonneg_iff.2
    (by positivity))).trans_eq (Real.sinh_arsinh _)) two_pos.le

/-- A matrix with bounded entries moves the base point boundedly. -/
theorem dist_smul_basePoint_le {A : SL(2, ℂ)} {Z : ℕ} (hA : ∀ x y, ‖A x y‖ ≤ Z) :
    dist (A • basePoint) basePoint ≤ 4 * (Z : ℝ) ^ 2 := by
  have hsq : ∀ x y, Complex.normSq (A x y) ≤ (Z : ℝ) ^ 2 := fun x y => by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA x y) 2
  have h := normSq_entries_eq A
  have hd : (0 : ℝ) ≤ dist basePoint (A • basePoint) := dist_nonneg
  have hc : dist basePoint (A • basePoint) ≤ Real.cosh (dist basePoint (A • basePoint)) :=
    ((Real.self_le_sinh_iff.2 hd).trans (Real.sinh_lt_cosh _).le)
  rw [dist_comm]
  linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1, sq_nonneg (Z : ℝ)]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {m l : Fin k → otherGroup S.Γ} {τ : Fin k → ℂ}

/-- A matrix over an element, from the corresponding element. -/
theorem moebius_eq_of_toIsometryEquiv_eq {A : SL(2, ℂ)} {γ : S.Γ}
    (h : toIsometryEquiv A = (otherGroupEquiv S.Γ γ).1) : moebius A = γ.1 :=
  isometryGroupEquiv.injective ((isometryGroupEquiv_moebius A).trans h)

/-- **The orbit is low.**  The orbit of the point of height one of a cusp has height at most one
at every cusp. -/
theorem height_le_one (hD : IsCuspData (otherGroup S.Γ) g h m l τ)
    (hor : S.Γ ≤ orientationPreserving) (i i₀ : Fin k) (w₀ : ℂ) (γ : S.Γ) :
    ((g i)⁻¹ • γ.1 ((g i₀ * Canon.UpperHalfSpace3.translationMatrix w₀) • basePoint)).t ≤ 1 := by
  set T := ((g i)⁻¹ • γ.1 ((g i₀ * Canon.UpperHalfSpace3.translationMatrix w₀) • basePoint)).t
  by_contra hT
  push Not at hT
  set s := √T with hs
  have hs1 : 1 < s := by rwa [hs, Real.lt_sqrt zero_le_one, one_pow]
  set p := UpperHalfSpace.mk w₀ s (one_pos.trans hs1)
  have hp1 : (g i₀ * Canon.UpperHalfSpace3.translationMatrix w₀) • basePoint =
      g i₀ • UpperHalfSpace.mk w₀ 1 one_pos := by
    rw [mul_smul, translationMatrix_smul_eq_shift]
    exact congrArg _ (UpperHalfSpace.ext (zero_add w₀) rfl)
  set q := (g i)⁻¹ • γ.1 (g i₀ • p)
  have hdist : dist ((g i)⁻¹ • γ.1 ((g i₀ * Canon.UpperHalfSpace3.translationMatrix w₀) •
      basePoint)) q = Real.log s := by
    rw [dist_smul, γ.1.dist_eq, hp1, dist_smul, dist_mk_mk_of_z_eq w₀ one_pos (one_pos.trans hs1),
      div_one, abs_of_pos (Real.log_pos hs1)]
  have hq : s ≤ q.t := by
    have h1 := t_le_mul_exp_dist ((g i)⁻¹ • γ.1 ((g i₀ *
      Canon.UpperHalfSpace3.translationMatrix w₀) • basePoint)) q
    rw [hdist, Real.exp_log (one_pos.trans hs1)] at h1
    have h2 : s * s = T := Real.mul_self_sqrt (by linarith)
    exact le_of_mul_le_mul_right (by linarith) (one_pos.trans hs1)
  have hmeet : γ.1 (g i₀ • p) = g i • q := (smul_inv_smul _ _).symm
  obtain ⟨rfl, a, b, hab⟩ := exists_eq_zpow_mul_zpow_of_meet hD hor γ.2 (i := i₀) (j := i) (p := p)
    hs1 (hs1.trans_le hq) hmeet
  set e := otherGroupEquiv S.Γ
  have hγ : γ = e.symm (m i₀) ^ a * e.symm (l i₀) ^ b := e.injective (by
    rw [map_mul, map_zpow, map_zpow, e.apply_symm_apply, e.apply_symm_apply]
    exact hab)
  have hT1 : T = 1 := by
    simp only [T]
    rw [hp1, hγ, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow,
      zpow_mul_zpow_apply_smul (fun r => apply_smul_of_smul_eq (hD.meridian_smul i₀) r)
        (fun r => apply_smul_of_smul_eq (hD.longitude_smul i₀) r), inv_smul_smul]
    rfl
  linarith

/-- **A highest point of the orbit near the base point.**  At a cusp in a coordinate with bounded
matrix some element that moves the point of height one boundedly takes it highest. -/
theorem exists_labels_dist_le (hD : IsCuspData (otherGroup S.Γ) g h m l τ)
    (hor : S.Γ ≤ orientationPreserving) (i₀ : Fin k) (w₀ : ℂ) {Z : ℕ} (i : Fin k)
    (hτ : ‖τ i‖ ≤ Z) (d : S.Γ) {b : SL(2, ℂ)} (hb : ∀ x y, ‖b x y‖ ≤ Z) {v : ℂ}
    (hbv : toIsometryEquiv (g i₀ * Canon.UpperHalfSpace3.translationMatrix w₀ * b) =
      (otherGroupEquiv S.Γ d).1 *
        toIsometryEquiv (g i * Canon.UpperHalfSpace3.translationMatrix v)) :
    let q₀ := (g i₀ * Canon.UpperHalfSpace3.translationMatrix w₀) • basePoint
    ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (lorentzRep d.1 (cuspVector (g i))),
      dist (g₀.1 q₀) q₀ ≤ 2 * ((Z : ℝ) + 2) * Z ^ 2 := by
  intro q₀
  set a := g i₀ * Canon.UpperHalfSpace3.translationMatrix w₀
  set e := otherGroupEquiv S.Γ
  -- the coordinate of the cusp with matrix `a * b`
  set c : SL(2, ℂ) := a * b
  have hc : ∀ x, c • x = d.1 (g i • UpperHalfSpace.shift v x) := fun x => by
    have h1 : moebius c = d.1 * moebius (g i * Canon.UpperHalfSpace3.translationMatrix v) :=
      isometryGroupEquiv.injective (by
        refine (isometryGroupEquiv_moebius c).trans ?_
        rw [map_mul isometryGroupEquiv, isometryGroupEquiv_moebius, hbv]
        rfl)
    have h2 := DFunLike.congr_fun h1 x
    rw [IsometryEquiv.mul_apply] at h2
    rw [← translationMatrix_smul_eq_shift, ← mul_smul]
    exact h2
  set f : S.Γ → UpperHalfSpace := fun γ => c⁻¹ • γ.1 q₀ with hf
  have hd : ∀ γ, (d⁻¹ * γ).1 q₀ = g i • UpperHalfSpace.shift v (f γ) := fun γ => by
    refine d.1.injective ?_
    rw [← hc, hf, smul_inv_smul, Subgroup.coe_mul, IsometryEquiv.mul_apply, Subgroup.coe_inv,
      IsometryEquiv.apply_inv_self]
  have ht : ∀ γ, ((g i)⁻¹ • (d⁻¹ * γ).1 q₀).t = (f γ).t := fun γ => by
    rw [hd γ, inv_smul_smul]
    rfl
  have hB : ∀ γ, distanceForm S.Γ q₀ γ (lorentzRep d.1 (cuspVector (g i))) = 1 / (f γ).t := by
    intro γ
    have h1 := (isLabelSpace_lorentz S q₀).equivariant d (d⁻¹ * γ) (cuspVector (g i))
    rw [mul_inv_cancel_left, distanceForm_cuspVector, ht] at h1
    exact h1
  have hle : ∀ γ, (f γ).t ≤ 1 := fun γ => ht γ ▸ height_le_one hD hor i i₀ w₀ _
  have hf1 : f 1 = b⁻¹ • basePoint := by
    show c⁻¹ • a • basePoint = _
    rw [← mul_smul, mul_inv_rev, inv_mul_cancel_right]
  have hZ : 1 ≤ (Z : ℝ) := by
    by_contra hlt
    have hZ0 : Z = 0 := by
      rw [not_le, ← Nat.cast_one, Nat.cast_lt] at hlt
      omega
    have hdet := Jorgensen.det_eq b
    simp only [hZ0, Nat.cast_zero, norm_le_zero_iff] at hb
    simp [hb] at hdet
  have hlow : 1 / (2 * (Z : ℝ) ^ 2) ≤ (f 1).t := by
    rw [hf1, smul_t, basePoint_t]
    obtain ⟨-, -, h10, h11⟩ := Jorgensen.inv_apply_two b
    refine one_div_le_one_div_of_le (denom_pos _ _) ?_
    have hsq : ∀ x y, Complex.normSq (b x y) ≤ (Z : ℝ) ^ 2 := fun x y => by
      rw [← Complex.sq_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb x y) 2
    simp only [denom, h10, h11, basePoint_z, basePoint_t, mul_zero, zero_add, one_pow, mul_one,
      Complex.normSq_neg]
    linarith [hsq 0 0, hsq 1 0]
  -- an element at least as high can be taken near
  set W := {u : S.Γ | dist (u.1 q₀) q₀ ≤ 2 * ((Z : ℝ) + 2) * Z ^ 2}
  have hW : W.Finite := ((S.finite_setOf_mem_dist_le q₀ q₀ _).preimage
    Subtype.val_injective.injOn).subset fun u hu => ⟨u.2, by rw [dist_comm]; exact hu⟩
  have hnear : ∀ γ, (f 1).t ≤ (f γ).t → ∃ u ∈ W, (f u).t = (f γ).t := fun γ hγ => by
    have hind : LinearIndependent ℝ ![(1 : ℂ), τ i] := by
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have hy : y = 0 := by
        have := congrArg Complex.im hxy
        simpa [hD.tau_im_ne_zero i] using this
      exact ⟨by simpa [hy] using congrArg Complex.re hxy, hy⟩
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le hind ((f γ).z - (f 1).z)
    set M := e.symm (m i) ^ (-x) * e.symm (l i) ^ (-y)
    have hu : f (d * M * d⁻¹ * γ) =
        UpperHalfSpace.shift (((-x : ℤ) : ℂ) * 1 + ((-y : ℤ) : ℂ) * τ i) (f γ) := by
      refine smul_left_cancel c ?_
      show c • (c⁻¹ • (d * M * d⁻¹ * γ).1 q₀) = _
      rw [smul_inv_smul, hc, show d * M * d⁻¹ * γ = d * (M * (d⁻¹ * γ)) by group,
        Subgroup.coe_mul, IsometryEquiv.mul_apply, Subgroup.coe_mul, IsometryEquiv.mul_apply, hd γ,
        Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow,
        zpow_mul_zpow_apply_smul (fun r => apply_smul_of_smul_eq (hD.meridian_smul i) r)
          (fun r => apply_smul_of_smul_eq (hD.longitude_smul i) r)]
      congr 2
      exact UpperHalfSpace.ext (add_right_comm _ _ _) rfl
    refine ⟨d * M * d⁻¹ * γ, ?_, by rw [hu]; rfl⟩
    have hq0 : c⁻¹ • q₀ = f 1 := rfl
    show dist ((d * M * d⁻¹ * γ).1 q₀) q₀ ≤ _
    rw [← dist_smul c⁻¹, hq0, show c⁻¹ • (d * M * d⁻¹ * γ).1 q₀ = _ from hu]
    refine (dist_le_div_sqrt _ _).trans ?_
    set P := f γ
    set P₁ := f 1
    have hden : 1 / (2 * (Z : ℝ) ^ 2) ≤ √(P.t * P₁.t) :=
      Real.le_sqrt_of_sq_le (by
        rw [sq]
        exact mul_le_mul (hlow.trans hγ) hlow (by positivity) P.t_pos.le)
    have hnum : √(Complex.normSq (P.z + (((-x : ℤ) : ℂ) * 1 + ((-y : ℤ) : ℂ) * τ i) - P₁.z) +
        (P.t - P₁.t) ^ 2) ≤ (Z : ℝ) + 2 := by
      refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      have hz : ‖P.z + (((-x : ℤ) : ℂ) * 1 + ((-y : ℤ) : ℂ) * τ i) - P₁.z‖ ≤ (Z : ℝ) + 1 := by
        rw [show P.z + (((-x : ℤ) : ℂ) * 1 + ((-y : ℤ) : ℂ) * τ i) - P₁.z =
          P.z - P₁.z - (x * 1 + y * τ i) by push_cast; ring]
        rw [norm_one] at hxy
        linarith
      rw [← Complex.sq_norm]
      nlinarith [norm_nonneg (P.z + (((-x : ℤ) : ℂ) * 1 + ((-y : ℤ) : ℂ) * τ i) - P₁.z),
        hle γ, hle 1, P.t_pos, P₁.t_pos]
    calc _ ≤ ((Z : ℝ) + 2) / (1 / (2 * (Z : ℝ) ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have h1W : (1 : S.Γ) ∈ W := by
    show dist q₀ q₀ ≤ _
    rw [dist_self]
    positivity
  obtain ⟨g₀, hg₀, hmax⟩ := exists_max_image W (fun u => (f u).t) hW ⟨1, h1W⟩
  refine ⟨g₀, fun γ => ?_, hg₀⟩
  rw [hB, hB]
  refine one_div_le_one_div_of_le (f γ).t_pos ?_
  rcases le_total (f γ).t (f 1).t with h | h
  · exact h.trans (hmax 1 h1W)
  · obtain ⟨u, hu, hut⟩ := hnear γ h
    exact hut ▸ hmax u hu

/-- **The displacements in a bounded frame**: generators, cusps and counts. -/
theorem exists_orbit_bounds (hD : IsCuspData (otherGroup S.Γ) g h m l τ)
    (hor : S.Γ ≤ orientationPreserving) (i₀ : Fin k) (w₀ : ℂ) {Z : ℕ}
    (hτ : ∀ i, ‖τ i‖ ≤ Z ∧ |(τ i).im|⁻¹ ≤ Z) :
    let a := g i₀ * Canon.UpperHalfSpace3.translationMatrix w₀
    let q₀ : UpperHalfSpace := a • mk 0 1 one_pos
    let R : ℝ := ((Z : ℝ) + 3) ^ 12
    (∀ γ : S.Γ, ∀ A : SL(2, ℂ), toIsometryEquiv (a * A * a⁻¹) = (otherGroupEquiv S.Γ γ).1 →
      (∀ x y, ‖A x y‖ ≤ Z) → dist (γ.1 q₀) q₀ ≤ R) ∧
    (∀ i, ∀ d : S.Γ, ∀ b : SL(2, ℂ), (∀ x y, ‖b x y‖ ≤ Z) → (∃ v : ℂ,
        toIsometryEquiv (a * b) = (otherGroupEquiv S.Γ d).1 *
          toIsometryEquiv (g i * Canon.UpperHalfSpace3.translationMatrix v)) →
      ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (lorentzRep d.1 (cuspVector (g i))),
        dist (g₀.1 q₀) q₀ ≤ R) ∧
    ∀ M : ℕ, ∃ F : Finset S.Γ, F.card ≤ Diagram.iteratedExp 3 (Z + M + 10) ∧
      ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ M → γ ∈ F := by
  intro a q₀ R
  have hq : ∀ A : SL(2, ℂ), ∀ γ : S.Γ, moebius (a * A * a⁻¹) = γ.1 →
      dist (γ.1 q₀) q₀ = dist (A • basePoint) basePoint := fun A γ hA => by
    rw [← hA]
    show dist ((a * A * a⁻¹) • a • basePoint) (a • basePoint) = _
    rw [← mul_smul, inv_mul_cancel_right, mul_smul, dist_smul]
  refine ⟨fun γ A hA hAZ => ?_, fun i d b hb ⟨v, hv⟩ => ?_, fun M => ?_⟩
  · rw [hq A γ (moebius_eq_of_toIsometryEquiv_eq hA)]
    refine (dist_smul_basePoint_le hAZ).trans ?_
    calc 4 * (Z : ℝ) ^ 2 ≤ ((Z : ℝ) + 3) ^ 2 * ((Z : ℝ) + 3) ^ 10 := by
          rw [mul_comm]
          refine mul_le_mul (pow_le_pow_left₀ Z.cast_nonneg (by linarith) 2) ?_ (by norm_num)
            (by positivity)
          calc (4 : ℝ) ≤ 3 ^ 10 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Z.cast_nonneg (α := ℝ)]) 10
      _ = R := by rw [← pow_add]
  · obtain ⟨g₀, hg₀, hle⟩ := exists_labels_dist_le hD hor i₀ w₀ i (hτ i).1 d hb hv
    refine ⟨g₀, hg₀, hle.trans ?_⟩
    calc 2 * ((Z : ℝ) + 2) * Z ^ 2
        ≤ ((Z : ℝ) + 3) * ((Z : ℝ) + 3) * ((Z : ℝ) + 3) ^ 2 := by
          gcongr <;> linarith [Z.cast_nonneg (α := ℝ)]
      _ = ((Z : ℝ) + 3) ^ 4 := by ring
      _ ≤ R := pow_le_pow_right₀ (by linarith [Z.cast_nonneg (α := ℝ)]) (by norm_num)
  · classical
    have := discreteTopology_frameGroup hD a
    have hnorm := isNormalised_frameGroup hD i₀ w₀
    obtain ⟨T, hT, hTmem⟩ := CuspPacking.exists_finset_dist_le hnorm (M : ℝ)
    set U := {γ : S.Γ | dist (γ.1 q₀) q₀ ≤ M}
    have hU : U.Finite := ((S.finite_setOf_mem_dist_le q₀ q₀ _).preimage
      Subtype.val_injective.injOn).subset fun u hu => ⟨u.2, by rw [dist_comm]; exact hu⟩
    choose B hB using fun γ : S.Γ => hor γ.2
    have hmat : ∀ γ : S.Γ, moebius (a * (a⁻¹ * B γ * a) * a⁻¹) = γ.1 := fun γ => by
      rw [show a * (a⁻¹ * B γ * a) * a⁻¹ = B γ by group]
      exact hB γ
    refine ⟨hU.toFinset, ?_, fun γ hγ => hU.mem_toFinset.2 hγ⟩
    have hinj : InjOn (fun γ : S.Γ => a⁻¹ * B γ * a) (hU.toFinset : Set S.Γ) :=
      fun γ _ γ' _ he => Subtype.ext (by
        rw [← hmat γ, ← hmat γ']
        exact congrArg (fun A => moebius (a * A * a⁻¹)) he)
    refine (Finset.card_le_card_of_injOn (fun γ => a⁻¹ * B γ * a) (fun γ hγ => ?_) hinj).trans
      (hT.trans ?_)
    · refine (hTmem _).2 ⟨mem_frameGroup.2 ?_, ?_⟩
      · exact ⟨γ.1, γ.2, by rw [← hmat γ]; exact isometryGroupEquiv_moebius _⟩
      · rw [dist_comm, ← hq _ γ (hmat γ)]
        exact hU.mem_toFinset.1 hγ
    · rw [max_eq_left M.cast_nonneg]
      have hgap : 1 ≤ ((M + Z : ℕ) : ℝ) * CuspPacking.gap (τ i₀) := by
        have hpos : 0 < |(τ i₀).im| := abs_pos.2 (hD.tau_im_ne_zero i₀)
        have h1 : 1 ≤ (Z : ℝ) * |(τ i₀).im| := by
          rw [← inv_mul_cancel₀ hpos.ne']
          exact mul_le_mul_of_nonneg_right (hτ i₀).2 hpos.le
        have hZ : 1 ≤ (Z : ℝ) := by
          rcases Nat.eq_zero_or_pos Z with rfl | hZ
          · simp at h1
            linarith
          · exact_mod_cast hZ
        push_cast
        rw [CuspPacking.gap, mul_min_of_nonneg _ _ (by positivity)]
        refine le_min (by linarith [M.cast_nonneg (α := ℝ)]) ?_
        linarith [mul_nonneg (M.cast_nonneg (α := ℝ)) hpos.le]
      refine (CuspPacking.countBound_le_iteratedExp (by push_cast; linarith) hgap).trans ?_
      exact iteratedExp_le_iteratedExp (by norm_num) (by omega)

end LowDimensionalTopology.Tower
