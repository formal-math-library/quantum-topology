/-
Curves of representations of a surface group in `SL₂(ℂ)`.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Differential
import Canon.Lemmas.Goldman.Product.Infinitesimal
import Canon.Lemmas.Goldman.Representation.CurveLift
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Curves of representations in `SL₂(ℂ)`

At a representation of a closed surface group in `SL₂(ℂ)` that commutes with scalar matrices only,
every cocycle with values in the matrices of trace zero is the velocity of a holomorphic curve of
representations in `SL₂(ℂ)`.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_curve_of_cocycle`: the curve.
* `ComparisonTheorems.GoldmanBracket.exists_tangent_of_cocycle`: its tangent vector.
-/

open CharacterVariety Goldman Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator Topology

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {π : Type} [Group π] {g : ℕ}

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- A representation in `SL₂(ℂ)` that commutes with scalar matrices only has the smallest
infinitesimal centraliser among the representations in `GL₂(ℂ)`. -/
theorem toGL_mem_minimal {φ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hφ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ γ, (φ γ).1 * X = X * (φ γ).1) → ∃ t : ℂ, X = t • 1) :
    (SpecialLinearGroup.toGL.comp φ : π →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ) ∈
      minimalInfinitesimalCentralizer 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ π := by
  intro X
  refine ⟨fun hX k => ?_, fun hX γ => hX _⟩
  obtain ⟨t, ht⟩ := hφ (@id (Matrix (Fin 2) (Fin 2) ℂ) X) fun γ => by
    have h := (adRepresentation_units_apply (𝕜 := ℂ)
      (SpecialLinearGroup.toGL (φ γ)) (@id (Matrix (Fin 2) (Fin 2) ℂ) X)).symm.trans (hX γ)
    conv_rhs => rw [show @id (Matrix (Fin 2) (Fin 2) ℂ) X = _ from h.symm]
    exact (Units.inv_mul_cancel_right _ _).symm
  refine (adRepresentation_units_apply (𝕜 := ℂ) k (@id (Matrix (Fin 2) (Fin 2) ℂ) X)).trans ?_
  rw [ht]
  simp
  exact ht.symm

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- At a representation in `SL₂(ℂ)` that commutes with scalar matrices only, every cocycle is the
velocity of a holomorphic curve of representations in `GL₂(ℂ)`. -/
theorem exists_curve_units (e : π ≃* SurfaceGroup g) {φ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hφ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ γ, (φ γ).1 * X = X * (φ γ).1) → ∃ t : ℂ, X = t • 1)
    {u : π → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ a b, u (a * b) = u a + (φ a).1 * u b * (φ a)⁻¹.1) :
    ∃ c : ℂ → π →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ, c 0 = SpecialLinearGroup.toGL.comp φ ∧
      (∃ s ∈ 𝓝 (0 : ℂ), ∀ γ, ContDiffOn ℂ ∞ (fun t => (c t γ : Matrix (Fin 2) (Fin 2) ℂ)) s) ∧
      ∀ γ, HasDerivAt (fun t => (c t γ : Matrix (Fin 2) (Fin 2) ℂ)) (u γ * (φ γ).1) 0 := by
  let R := Matrix (Fin 2) (Fin 2) ℂ
  let τ : R →ₗ[ℂ] ℂ := traceLinearMap (Fin 2) ℂ ℂ
  have hτ : ∀ a b : R, τ (a * b) = τ (b * a) := fun a b => trace_mul_comm a b
  let B : R →L[ℂ] R →L[ℂ] ℂ :=
    ((ContinuousLinearMap.compL ℂ R R ℂ) τ.toContinuousLinearMap).comp
      (ContinuousLinearMap.mul ℂ R)
  have hAd : ∀ (k : Rˣ) (a : R),
      LieGroup.ChartCalculus.chartAd 𝓘(ℂ, R) k a = (k : R) * a * (↑k⁻¹ : R) := fun k a =>
    (adRepresentation_apply (E := R) k a).symm.trans (adRepresentation_units_apply k a)
  have hB : ∀ (k : Rˣ) (a b : R), B (LieGroup.ChartCalculus.chartAd 𝓘(ℂ, R) k a)
      (LieGroup.ChartCalculus.chartAd 𝓘(ℂ, R) k b) = B a b := fun k a b => by
    show τ (_ * _) = τ (a * b)
    rw [hAd, hAd, show (k : R) * a * (↑k⁻¹ : R) * ((k : R) * b * (↑k⁻¹ : R)) =
      (k : R) * (a * b * (↑k⁻¹ : R)) by simp [mul_assoc], hτ]
    simp [mul_assoc]
  have hnd : ∀ a : R, (∀ b, B a b = 0) → a = 0 := fun a ha =>
    ext_iff_trace_mul_right.2 fun b => (ha b).trans (by rw [zero_mul, trace_zero])
  have hp := isSmoothPoint_of_mem_minimal e B hB (fun a b => hτ a b) hnd (toGL_mem_minimal hφ)
  obtain ⟨c, ⟨s, hs, hcs⟩, hc0, hcv⟩ := hp.exists_isSmoothCurve (U := Set.univ)
    (@isOpen_univ _ (homTopology _ _)) (Set.mem_univ _) (u := u) fun a b =>
      (hu a b).trans (congrArg (u a + ·) (adRepresentation_units_apply (𝕜 := ℂ)
        (SpecialLinearGroup.toGL (φ a)) (u b)).symm)
  refine ⟨fun t => (c t).1, hc0, ⟨s, hs, fun γ => ?_⟩, fun γ => ?_⟩
  · exact (((Units.contMDiff_val (𝕜 := ℂ) (n := ∞)).comp_contMDiffOn (hcs γ))).contDiffOn
  · have h := hasDerivAt_units_curve (𝕜 := ℂ) (c := fun t => (c t).1) γ
      (IsSmoothCurve.contMDiffAt ⟨s, hs, hcs⟩ γ)
    rw [← hcv γ, hc0] at h
    exact h

/-- The exponent sums of the elements of a surface group in the standard generators. -/
theorem exists_exponentSum (e : π ≃* SurfaceGroup g) :
    ∃ n : π → Fin g ⊕ Fin g → ℤ, (∀ a b, n (a * b) = n a + n b) ∧
      ∀ i, n (e.symm (PresentedGroup.of i)) = Pi.single i 1 := by
  let v : Fin g ⊕ Fin g → Multiplicative (Fin g ⊕ Fin g → ℤ) := fun i =>
    Multiplicative.ofAdd (Pi.single i 1)
  have hrel : ∀ r ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift v r = 1 := by
    rintro r rfl
    simp [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def]
  refine ⟨fun a => Multiplicative.toAdd (PresentedGroup.toGroup hrel (e a)), fun a b => ?_,
    fun i => ?_⟩
  · simp only [map_mul, toAdd_mul]
  · simp only [e.apply_symm_apply, PresentedGroup.toGroup.of]
    rfl

/-- The derivative of the determinant of a curve of matrices through a matrix of determinant `1`. -/
theorem hasDerivAt_det {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : HasDerivAt M (U * M 0) 0) (h1 : (M 0).det = 1) :
    HasDerivAt (fun t => (M t).det) U.trace 0 := by
  have hent : ∀ i j, HasDerivAt (fun t => M t i j) ((U * M 0) i j) 0 := fun i j =>
    ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hM
  have hdet : (fun t => (M t).det) = fun t => M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0 :=
    funext fun t => det_fin_two (M t)
  rw [hdet]
  refine (((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))).congr_deriv ?_
  rw [det_fin_two] at h1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
  linear_combination (U 0 0 + U 1 1) * h1

/-- **Every cocycle is a velocity.**  At a representation of a closed surface group in `SL₂(ℂ)`
that commutes with scalar matrices only, every cocycle with values in the matrices of trace zero is
the velocity of a curve of representations in `SL₂(ℂ)`, holomorphic near `0`. -/
theorem exists_curve_of_cocycle (e : π ≃* SurfaceGroup g) {φ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hφ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ γ, (φ γ).1 * X = X * (φ γ).1) → ∃ t : ℂ, X = t • 1)
    {u : π → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ a b, u (a * b) = u a + (φ a).1 * u b * (φ a)⁻¹.1) (h0 : ∀ a, (u a).trace = 0) :
    ∃ c : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ, c 0 = φ ∧
      (∃ s ∈ 𝓝 (0 : ℂ), ∀ γ, ContDiffOn ℂ ∞ (fun t => (c t γ).1) s) ∧
      ∀ γ, HasDerivAt (fun t => (c t γ).1) (u γ * (φ γ).1) 0 := by
  classical
  obtain ⟨c, hc0, ⟨s, hs, hcs⟩, hcd⟩ := exists_curve_units e hφ hu
  obtain ⟨n, hn, hni⟩ := exists_exponentSum e
  have hcφ : ∀ γ, (c 0 γ : Matrix (Fin 2) (Fin 2) ℂ) = (φ γ).1 := fun γ => by rw [hc0]; rfl
  -- the determinants and the logarithms of those of the generators
  let d : π → ℂ → ℂ := fun γ t => (c t γ : Matrix (Fin 2) (Fin 2) ℂ).det
  have hd1 : ∀ γ, d γ 0 = 1 := fun γ => by
    show (c 0 γ : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    rw [hcφ]
    exact (φ γ).2
  have hdd : ∀ γ, HasDerivAt (d γ) 0 0 := fun γ => by
    have h := hasDerivAt_det (M := fun t => (c t γ : Matrix (Fin 2) (Fin 2) ℂ)) (U := u γ)
      (by rw [hcφ]; exact hcd γ) (hd1 γ)
    rwa [h0 γ] at h
  have hds : ∀ γ, ContDiffOn ℂ ∞ (d γ) s := fun γ => by
    have hent : ∀ i j, ContDiffOn ℂ ∞ (fun t => (c t γ : Matrix (Fin 2) (Fin 2) ℂ) i j) s :=
      fun i j => (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.contDiff.comp_contDiffOn (hcs γ)
    simp only [d, det_fin_two]
    exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
  let gen : Fin g ⊕ Fin g → π := fun i => e.symm (PresentedGroup.of i)
  let L : π → ℂ → ℂ := fun γ t => -(1 / 2) * ∑ i, (n γ i : ℂ) * Complex.log (d (gen i) t)
  have hL : ∀ a b t, L (a * b) t = L a t + L b t := fun a b t => by
    simp only [L, hn, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
  have hgen : ∀ i t, L (gen i) t = -(1 / 2) * Complex.log (d (gen i) t) := fun i t => by
    simp only [L, gen, hni]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      fun hi => absurd (Finset.mem_univ i) hi, Pi.single_eq_same, Int.cast_one, one_mul]
  -- the neighbourhood on which the logarithms are holomorphic
  let s' : Set ℂ := interior s ∩ {t | ∀ i, d (gen i) t ∈ Complex.slitPlane}
  have hs' : s' ∈ 𝓝 (0 : ℂ) := by
    refine Filter.inter_mem (interior_mem_nhds.2 hs) (Filter.eventually_all.2 fun i => ?_)
    exact (hdd (gen i)).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by rw [hd1]; exact Complex.one_mem_slitPlane))
  have hLs : ∀ γ, ContDiffOn ℂ ∞ (L γ) s' := fun γ =>
    contDiffOn_const.mul (ContDiffOn.sum fun i _ => contDiffOn_const.mul fun t ht =>
      (Complex.contDiffAt_log (ht.2 i)).comp_contDiffWithinAt t
        ((hds (gen i) t (interior_subset ht.1)).mono fun t ht => interior_subset ht.1))
  have hL0 : ∀ γ, L γ 0 = 0 := fun γ => by simp [L, hd1]
  have hLd : ∀ γ, HasDerivAt (L γ) 0 0 := fun γ => by
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hdd (gen i)).clog (by rw [hd1]; exact Complex.one_mem_slitPlane)).const_mul
        (n γ i : ℂ)).const_mul (-(1 / 2) : ℂ)
    refine h.congr_deriv ?_
    simp
  -- the corrected curve
  let M : ℂ → π → Matrix (Fin 2) (Fin 2) ℂ := fun t γ =>
    Complex.exp (L γ t) • (c t γ : Matrix (Fin 2) (Fin 2) ℂ)
  have hM1 : ∀ t, M t 1 = 1 := fun t => by
    have h : L 1 t = 0 := by
      have := hL 1 1 t
      rw [mul_one] at this
      exact left_eq_add.1 this
    simp [M, h]
  have hMm : ∀ t a b, M t (a * b) = M t a * M t b := fun t a b => by
    simp only [M, hL, Complex.exp_add, map_mul, Units.val_mul, smul_mul_smul_comm]
  have hMdet : ∀ t ∈ s', ∀ γ, (M t γ).det = 1 := fun t ht => by
    let D : π →* ℂˣ := MonoidHom.toHomUnits
      { toFun := fun γ => (M t γ).det
        map_one' := by rw [hM1, det_one]
        map_mul' := fun a b => by rw [hMm, det_mul] }
    have hD : D.comp e.symm.toMonoidHom = 1 := PresentedGroup.ext fun i => Units.ext <| by
      show (M t (gen i)).det = 1
      have hne : d (gen i) t ≠ 0 := Complex.slitPlane_ne_zero (ht.2 i)
      simp only [M, det_smul, Fintype.card_fin, hgen, ← Complex.exp_nat_mul]
      rw [show ((2 : ℕ) : ℂ) * (-(1 / 2) * Complex.log (d (gen i) t)) =
        -Complex.log (d (gen i) t) by push_cast; ring, Complex.exp_neg, Complex.exp_log hne]
      exact inv_mul_cancel₀ hne
    intro γ
    have h := congrArg Units.val (DFunLike.congr_fun hD (e γ))
    simpa [D] using h
  let C : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ := fun t =>
    if ht : t ∈ s' then
      { toFun := fun γ => ⟨M t γ, hMdet t ht γ⟩
        map_one' := Subtype.ext (hM1 t)
        map_mul' := fun a b => Subtype.ext (hMm t a b) }
    else φ
  have hC : ∀ t ∈ s', ∀ γ, (C t γ).1 = M t γ := fun t ht γ => by
    rw [show C t = _ from dif_pos ht]
    rfl
  refine ⟨C, ?_, ⟨s', hs', fun γ => ?_⟩, fun γ => ?_⟩
  · refine MonoidHom.ext fun γ => Subtype.ext ?_
    rw [hC 0 (mem_of_mem_nhds hs')]
    simp [M, hL0, hcφ]
  · exact (((hLs γ).cexp).smul ((hcs γ).mono fun t ht => interior_subset ht.1)).congr
      fun t ht => hC t ht γ
  · have h := ((hLd γ).cexp.smul (hcd γ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hs' fun t ht => hC t ht γ)
    refine h.congr_deriv ?_
    simp [hL0]

/-- **Every cocycle belongs to a tangent vector** of the space of representations at such a
representation. -/
theorem exists_tangent_of_cocycle (e : π ≃* SurfaceGroup g) {φ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hφ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ γ, (φ γ).1 * X = X * (φ γ).1) → ∃ t : ℂ, X = t • 1)
    {u : π → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ a b, u (a * b) = u a + (φ a).1 * u b * (φ a)⁻¹.1) (h0 : ∀ a, (u a).trace = 0) :
    ∃ D : tangentSpace (coordinateRing π) Set.univ φ, ∀ γ i j (f : coordinateRing π),
      (∀ σ, f.1 σ = (σ γ).1 i j) → D.1 f = (u γ * (φ γ).1) i j := by
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_of_cocycle e hφ hu h0
  obtain ⟨D, hD⟩ := exists_tangent_of_curve hc0 hc
  refine ⟨D, fun γ i j f hf => (hD f).unique ?_⟩
  simp only [hf]
  exact (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hc γ)

end ComparisonTheorems.GoldmanBracket

end
