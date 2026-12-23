import Canon.CobordismGeneral.Generation.Proofs.Slopes.Consequences
import Canon.Lemmas.CobordismGeneral.Sites.FormChart
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Linear coordinates at a birth with the slope of its step

At a birth of indices `j` and `j + 1` with the slope of its step, linear coordinates have the
kernel as the axis of index `j`, oriented by the last lower time as by the cubic term and with
this time as its coordinate, the rows which have a time as the coordinates before the axis up to
multiples of that along it, and the Hessian negative before the axis and positive after it.

## Main definitions

* `CobordismGeneral.Generation.IsAxisFrame`: such coordinates.

## Main results

* `CobordismGeneral.Generation.exists_isAxisFrame`: they exist.
-/

open Matrix Module

noncomputable section

namespace CobordismGeneral

namespace Generation

variable {n j : ℕ}

/-- Linear coordinates `e` with axis `p` of index `j`: the differential of the last lower time is
the coordinate of the axis, those of the other rows with times are the coordinates before it plus
the multiples `a` of that one, the Hessian is negative before the axis and positive after it, and
the axis is a kernel of it on which the cubic term is positive. -/
structure IsAxisFrame (j : ℕ) (J : CriticalData (n + 1))
    (e : Coord (n + 1) ≃L[ℝ] Coord (n + 1)) (a : Fin j → ℝ) (p : Fin (n + 1)) : Prop where
  /-- The index of the axis. -/
  val_p : (p : ℕ) = j
  /-- The last lower time is the coordinate of the axis. -/
  axis_row : ∀ u, J.slope u (rowDir (Fin.last j)) = e u p
  /-- The other rows with times are the coordinates before the axis, sheared along it. -/
  rows : ∀ (i : Fin j) (h : (i : ℕ) < n + 1), j + 1 ≤ n + i →
    ∀ u, J.slope u (rowDir i.castSucc) = e u ⟨i, h⟩ + a i * e u p
  /-- The Hessian is negative before the axis. -/
  neg : ∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → J.hessian (e.symm v) (e.symm v) < 0
  /-- It is positive after the axis. -/
  pos : ∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < J.hessian (e.symm v) (e.symm v)
  /-- The axis is a kernel. -/
  kernel : ∀ w, J.hessian (e.symm (Pi.single p 1)) w = 0
  /-- The cubic term is positive on it. -/
  cubic_pos : 0 < J.cubic (e.symm (Pi.single p 1))

/-- A nonzero kernel vector of a regular datum scales to a unit one, which a projection commuting
with the Hessian and positive off its image fixes. -/
theorem exists_unit_kernel {J : CriticalData (n + 1)} (hJ : J.IsRegular) {v : Coord (n + 1)}
    (hv0 : v ≠ 0) (hHv : ∀ w, J.hessian v w = 0)
    {P' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP' : IsNegativeProjection J.hessianMatrix (j + 1) P')
    (hP'pos : IsPositiveOff J.hessianMatrix P') :
    ∃ v₀ : Coord (n + 1), v₀ ⬝ᵥ v₀ = 1 ∧ (∀ w, J.hessian v₀ w = 0) ∧ P' *ᵥ v₀ = v₀ := by
  set v₀ : Coord (n + 1) := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v with hv₀
  have hsq := CriticalData.dotProduct_self_pos hv0
  have hv₁ : v₀ ⬝ᵥ v₀ = 1 := by
    rw [hv₀, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hsq.le,
      smul_eq_mul, inv_mul_cancel₀ hsq.ne']
  have hHv₀ : ∀ w, J.hessian v₀ w = 0 := fun w ↦ by
    rw [hv₀, hJ.hessian_eq, smul_dotProduct, ← hJ.hessian_eq, hHv, smul_zero]
  have hMv₀ : J.hessianMatrix *ᵥ v₀ = 0 := funext fun i ↦ by
    have := (hJ.symm (Pi.single i 1) v₀).trans (hHv₀ _)
    simpa [hJ.hessian_eq, single_dotProduct] using this
  have hP'v : P' *ᵥ v₀ = v₀ := by
    by_contra hne
    refine (hP'pos (v₀ - P' *ᵥ v₀) ?_ (sub_ne_zero.2 (Ne.symm hne))).ne' ?_
    · rw [mulVec_sub, mulVec_mulVec, hP'.mul_self, sub_self]
    · rw [mulVec_sub J.hessianMatrix, mulVec_mulVec, hP'.commute, ← mulVec_mulVec, hMv₀]
      simp
  exact ⟨v₀, hv₁, hHv₀, hP'v⟩

/-- Coordinates from a functional, a vector on which it is one and coordinates on its kernel. -/
theorem exists_linearEquiv_insertNth {ω : Coord (n + 1) →ₗ[ℝ] ℝ} {u₀ : Coord (n + 1)}
    (hωu₀ : ω u₀ = 1) (eK : LinearMap.ker ω ≃L[ℝ] Coord n) (p : Fin (n + 1))
    {π : Coord (n + 1) →ₗ[ℝ] LinearMap.ker ω}
    (hπ : ∀ u, (π u : Coord (n + 1)) = u - ω u • u₀) :
    ∃ e : Coord (n + 1) ≃L[ℝ] Coord (n + 1), (∀ u, e u = p.insertNth (ω u) (eK (π u))) ∧
      ∀ y, e.symm y = (eK.symm (p.removeNth y) : Coord (n + 1)) + y p • u₀ := by
  let f : Coord (n + 1) →ₗ[ℝ] Coord (n + 1) :=
    { toFun u := p.insertNth (ω u) (eK (π u))
      map_add' u w := by simp [Fin.insertNth_add]
      map_smul' r u := by
        funext i
        induction i using p.succAboveCases <;> simp }
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun u hu ↦ by
    have h₁ : ω u = 0 := by simpa [f] using congrFun hu p
    have h₂ : eK (π u) = 0 := funext fun i ↦ by simpa [f] using congrFun hu (p.succAbove i)
    simpa [hπ, h₁] using congrArg Subtype.val (eK.map_eq_zero_iff.1 h₂)
  let e := (LinearEquiv.ofInjectiveEndo f hf).toContinuousLinearEquiv
  have he : ∀ u, e u = p.insertNth (ω u) (eK (π u)) := fun _ ↦ rfl
  have hsymm : ∀ y : Coord (n + 1),
      e.symm y = (eK.symm (p.removeNth y) : Coord (n + 1)) + y p • u₀ := fun y ↦ by
    refine e.symm_apply_eq.2 ?_
    set x := eK.symm (p.removeNth y) with hx
    have hωx : ω (x : Coord (n + 1)) = 0 := x.2
    have hω' : ω ((x : Coord (n + 1)) + y p • u₀) = y p := by simp [map_smul, hωu₀, hωx]
    have hπ' : π ((x : Coord (n + 1)) + y p • u₀) = x := Subtype.ext (by rw [hπ, hω']; simp)
    rw [he, hω', hπ', hx, eK.apply_symm_apply, Fin.insertNth_self_removeNth]
  exact ⟨e, he, hsymm⟩

/-- At a birth with the slope of its step a multiple of the unit kernel vector has last lower time
one and positive cubic term. -/
theorem exists_axis_vector {J : CriticalData (n + 1)} (hn : 0 < n) (hjn : j ≤ n)
    (hJ : J.IsRegular) (hs : J.IsBirthSlope j) {P' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP' : IsNegativeProjection J.hessianMatrix (j + 1) P') {v₀ : Coord (n + 1)}
    (hP'v : P' *ᵥ v₀ = v₀) (hv₁ : v₀ ⬝ᵥ v₀ = 1) (hHv₀ : ∀ w, J.hessian v₀ w = 0)
    {ω : Coord (n + 1) →ₗ[ℝ] ℝ} (hω : ∀ u, J.slope u (rowDir (Fin.last j)) = ω u) :
    ∃ u₀, ω u₀ = 1 ∧ (∀ w, J.hessian u₀ w = 0) ∧ 0 < J.cubic u₀ := by
  set c := ω v₀ with hc
  have hcub : 0 < c * J.cubic v₀ := by
    have := hs.rising hjn hn hP' hP'v hv₁ hHv₀
    rwa [hω] at this
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcub.ne'
  refine ⟨c⁻¹ • v₀, by rw [map_smul, ← hc, smul_eq_mul, inv_mul_cancel₀ hc0],
    fun w ↦ by rw [hJ.hessian_eq, smul_dotProduct, ← hJ.hessian_eq, hHv₀, smul_zero], ?_⟩
  rw [hJ.cubic_smul, show c⁻¹ ^ 3 * J.cubic v₀ = (c⁻¹ ^ 2) ^ 2 * (c * J.cubic v₀) by field_simp]
  positivity

/-- Coordinates adapted to the Hessian on the kernel of the last lower time, completed by a vector
of the kernel of the Hessian with positive cubic term, form an axis frame. -/
theorem exists_isAxisFrame_of_hyperplane {J : CriticalData (n + 1)} (hj : j < n + 1)
    (hjn : j ≤ n) (T : Coord (n + 1) →L[ℝ] Coord (n + 1)) (hT : ∀ u, J.slope u = T u)
    {ω : Coord (n + 1) →ₗ[ℝ] ℝ} (hω : ∀ u, J.slope u (rowDir (Fin.last j)) = ω u)
    {u₀ : Coord (n + 1)} (hωu₀ : ω u₀ = 1) (hHu₀ : ∀ w, J.hessian u₀ w = 0)
    (hcub : 0 < J.cubic u₀) {π : Coord (n + 1) →ₗ[ℝ] LinearMap.ker ω}
    (hπ : ∀ u, (π u : Coord (n + 1)) = u - ω u • u₀) (eK : LinearMap.ker ω ≃L[ℝ] Coord n)
    (hrow : ∀ (x : LinearMap.ker ω) (i : Fin j), j + 1 ≤ n + (i : ℕ) →
      eK x (i.castLE hjn) = T (x : Coord (n + 1)) (rowDir i.castSucc))
    (hneg : ∀ v : Coord n, (∀ i : Fin n, j ≤ (i : ℕ) → v i = 0) → v ≠ 0 →
      J.hessian (eK.symm v : Coord (n + 1)) (eK.symm v) < 0)
    (hpos : ∀ v : Coord n, (∀ i : Fin n, (i : ℕ) < j → v i = 0) → v ≠ 0 →
      0 < J.hessian (eK.symm v : Coord (n + 1)) (eK.symm v)) :
    ∃ e a p, IsAxisFrame j J e a p := by
  let p : Fin (n + 1) := ⟨j, hj⟩
  obtain ⟨e, he, hsymm⟩ := exists_linearEquiv_insertNth hωu₀ eK p hπ
  have hval : ∀ i : Fin n, (p.succAbove i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 1 :=
    fun i ↦ by
      split_ifs with h
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def, p] using h), Fin.val_castSucc]
      · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, p]; omega), Fin.val_succ]
  have hsigned : ∀ w : Coord (n + 1), w p = 0 → w ≠ 0 →
      e.symm w = eK.symm (p.removeNth w) ∧ p.removeNth w ≠ 0 := fun w hwp hw ↦ by
    refine ⟨by rw [hsymm, hwp, zero_smul, add_zero], fun h ↦ hw ?_⟩
    rw [← Fin.insertNth_self_removeNth p w, h, hwp]
    funext i
    induction i using p.succAboveCases <;> simp
  have haxis : e.symm (Pi.single p 1) = u₀ := by
    rw [hsymm, Pi.single_eq_same, one_smul, show p.removeNth (Pi.single p 1 : Coord (n + 1)) = 0
      from funext fun i ↦ by simp [Fin.removeNth_apply, Fin.succAbove_ne], map_zero]
    simp
  refine ⟨e, fun i ↦ T u₀ (rowDir i.castSucc), p, ⟨rfl, fun u ↦ ?_, fun i h hi u ↦ ?_,
    fun w hw hz ↦ ?_, fun w hw hz ↦ ?_, fun w ↦ haxis ▸ hHu₀ w, haxis ▸ hcub⟩⟩
  · rw [hω, he, Fin.insertNth_apply_same]
  · have hp : (⟨i, h⟩ : Fin (n + 1)) = p.succAbove (i.castLE hjn) :=
      Fin.ext (by rw [hval]; simp)
    rw [hT, he, hp, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, hrow _ i hi,
      hπ, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨h₁, h₂⟩ := hsigned w (hz p le_rfl) hw
    rw [h₁]
    exact hneg _ (fun i hi ↦ hz _ (by simp [Fin.le_def, p, hval, hi.not_gt]; omega)) h₂
  · obtain ⟨h₁, h₂⟩ := hsigned w (hz p le_rfl) hw
    rw [h₁]
    exact hpos _ (fun i hi ↦ hz _ (by simp [Fin.le_def, p, hval, hi]; omega)) h₂

/-- **Linear coordinates at a birth with the slope of its step.** -/
theorem exists_isAxisFrame {J : CriticalData (n + 1)} (hn : 0 < n) (hJ : J.IsRegular)
    (T : Coord (n + 1) →L[ℝ] Coord (n + 1)) (hT : ∀ u, J.slope u = T u) (hb : J.IsBirth j)
    (hs : J.IsBirthSlope j) : ∃ e a p, IsAxisFrame j J e a p := by
  obtain ⟨hj, P, v, -, hP, -, hv0, hHv, -⟩ := id hb
  obtain ⟨-, -, P', -, -, -, hP', hP'pos, -⟩ := (CriticalData.isBirth_iff hJ).1 hb
  have hjn : j ≤ n := Nat.lt_succ_iff.1 hj
  -- the unit kernel
  obtain ⟨v₀, hv₁, hHv₀, hP'v⟩ := exists_unit_kernel hJ hv0 hHv hP' hP'pos
  -- the axis and the hyperplane on which the last lower time is constant
  let ω : Coord (n + 1) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (rowDir (Fin.last j) : Fin (n + 1))).comp T.toLinearMap
  have hω : ∀ u, J.slope u (rowDir (Fin.last j)) = ω u := fun u ↦ by rw [hT]; rfl
  obtain ⟨u₀, hωu₀, hHu₀, hcub₀⟩ := exists_axis_vector hn hjn hJ hs hP' hP'v hv₁ hHv₀ hω
  set K := LinearMap.ker ω with hK
  have hKdim : finrank ℝ K = n := by
    have h := ω.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun t ↦ ⟨t • u₀, by simp [map_smul, hωu₀]⟩, finrank_top,
      Module.finrank_self, Module.finrank_fin_fun] at h
    rw [hK]
    omega
  let π : Coord (n + 1) →ₗ[ℝ] K :=
    (LinearMap.id - ω.smulRight u₀).codRestrict K fun u ↦ by simp [hK, hωu₀]
  have hπ : ∀ u, (π u : Coord (n + 1)) = u - ω u • u₀ := fun _ ↦ rfl
  have hHπ : ∀ u, J.hessian (π u : Coord (n + 1)) (π u) = J.hessian u u := fun u ↦ by
    have h₁ : ∀ w, u₀ ⬝ᵥ J.hessianMatrix *ᵥ w = 0 := fun w ↦ by rw [← hJ.hessian_eq, hHu₀]
    have h₂ : u ⬝ᵥ J.hessianMatrix *ᵥ u₀ = 0 := by rw [← hJ.hessian_eq, hJ.symm, hHu₀]
    simp [hπ, hJ.hessian_eq, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, h₁, h₂]
  -- the form and the rows on the hyperplane
  let B : K →L[ℝ] K →L[ℝ] ℝ :=
    LinearMap.toContinuousBilinearMap
      ((Matrix.toBilin' J.hessianMatrix).compl₁₂ K.subtype K.subtype)
  have hB : ∀ x y : K, B x y = J.hessian (x : Coord (n + 1)) y := fun x y ↦ by
    rw [hJ.hessian_eq]
    exact Matrix.toBilin'_apply' J.hessianMatrix (x : Coord (n + 1)) y
  let τ : K →L[ℝ] Fin j → ℝ := LinearMap.toContinuousLinearMap <| LinearMap.pi fun i ↦
    if j + 1 ≤ n + (i : ℕ) then
      (LinearMap.proj (rowDir i.castSucc : Fin (n + 1))).comp (T.toLinearMap.comp K.subtype)
    else (dotForm (P' *ᵥ J.label (i.castLE hj.le))).toLinearMap.comp K.subtype
  have hτrow : ∀ x i, j + 1 ≤ n + ((i : Fin j) : ℕ) →
      τ x i = T (x : Coord (n + 1)) (rowDir i.castSucc) := fun x i h ↦ by
    simp [τ, if_pos (Nat.succ_le_iff.1 h)]
  have hτneg : ∀ x i, ¬ j + 1 ≤ n + ((i : Fin j) : ℕ) →
      τ x i = P' *ᵥ J.label (i.castLE hj.le) ⬝ᵥ (x : Coord (n + 1)) := fun x i h ↦ by
    simp [τ, if_neg (mt Nat.succ_le_iff.2 h), dotForm_apply]
  let N : Submodule ℝ K := (LinearMap.range P).map π
  have hπinj : ∀ u ∈ LinearMap.range P, π u = 0 → u = 0 := by
    rintro _ ⟨u, rfl⟩ h
    by_contra hne
    have := hP.neg u hne
    rw [← hHπ, h] at this
    simp [hJ.hessian_eq] at this
  have hNdim : finrank ℝ N = j := by
    rw [← hP.finrank_range]
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (π.submoduleMap _)
      ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦
        Subtype.ext (hπinj x x.2 (congrArg Subtype.val hx)),
      π.submoduleMap_surjective _⟩)).symm
  have hNneg : ∀ x ∈ N, x ≠ 0 → B x x < 0 := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ hne
    rw [hB, hHπ]
    exact hP.neg u fun e ↦ hne (by rw [e, map_zero])
  have hτpos : ∀ x, τ x = 0 → x ≠ 0 → 0 < B x x := by
    intro x hx hne
    rw [hB]
    refine hs.hessian_pos_of_timed hjn hn hP' hP'v hv₁ hHv₀ (fun e ↦ hne (Subtype.ext e))
      (fun i hi ↦ ?_) fun i hi ↦ ?_
    · induction i using Fin.lastCases with
      | last => exact (hT _).symm ▸ x.2
      | cast i => rw [hT, ← hτrow x i (by simpa using hi), hx]; rfl
    · induction i using Fin.lastCases with
      | last => simp only [Fin.val_last] at hi; omega
      | cast i =>
        refine (hτneg x i (by simpa using hi)).symm.trans ?_
        rw [hx]
        rfl
  obtain ⟨eK, heK, hneg, hpos⟩ :=
    Sites.exists_linearEquiv_signs hjn hKdim B τ hNdim hNneg hτpos
  exact exists_isAxisFrame_of_hyperplane hj hjn T hT hω hωu₀ hHu₀ hcub₀ hπ eK
    (fun x i hi ↦ (heK x i).trans (hτrow x i hi))
    (fun v h₁ h₂ ↦ hB _ _ ▸ hneg v h₁ h₂) fun v h₁ h₂ ↦ hB _ _ ▸ hpos v h₁ h₂

end Generation

end CobordismGeneral
