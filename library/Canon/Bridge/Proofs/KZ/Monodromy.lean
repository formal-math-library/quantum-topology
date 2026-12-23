import Canon.Bridge.Proofs.Braid.Group
import Canon.Bridge.Proofs.KZ.Operator
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Other.Proofs.Lemmas.Analysis.LinearExpansion
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.EnvelopingPower

/-!
# The two monodromy representations of the Knizhnik–Zamolodchikov equations

A monodromy representation in the sense of `Canon.FiniteType.KZ` gives one in the sense of `KZ`,
for a complex and for a formal parameter. The horizontal sections on the whole line come from the
global solution of the linear equation, and they end at the transport.

## Main results

* `Bridge.KZ.isMonodromyRep_of_isMonodromy`: a complex parameter.
* `Bridge.KZ.isFormalMonodromyRep_of_isFormalMonodromy`: a formal parameter.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct Matrix.Norms.Operator
open Complex Set Function

noncomputable section

namespace Bridge.KZ

open Canon.LinearExpansion (mat testMap testMap_mat)

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ}

section Line

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- A family with continuous values on vectors and functionals has a continuous matrix. -/
theorem continuous_mat {ω : ℝ → Module.End ℂ W}
    (hω : ∀ v φ, Continuous fun s => (φ : Module.Dual ℂ W) (ω s v)) :
    Continuous fun s => mat W (ω s) :=
  continuous_matrix fun i j => by
    simpa [mat, LinearMap.toMatrixAlgEquiv_apply] using
      hω (Module.finBasis ℂ W j) ((Module.finBasis ℂ W).coord i)

/-- The derivative of a matrix, tested on vectors and functionals. -/
theorem hasDerivAt_apply {F : ℝ → Module.End ℂ W} {D : Module.End ℂ W} {s : ℝ}
    (h : HasDerivAt (fun u => mat W (F u)) (mat W D) s) (v : W) (φ : Module.Dual ℂ W) :
    HasDerivAt (fun u => φ (F u v)) (φ (D v)) s := by
  have := ((testMap v φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', testMap_mat] at this
  exact this.congr_deriv (testMap_mat v φ D)

omit [FiniteDimensional ℂ W] in
/-- A vector is zero if the products of it with its values under all functionals are zero. -/
theorem eq_zero_of_forall_smul {x : W} (h : ∀ φ : Module.Dual ℂ W, φ x • x = 0) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℂ x).1 fun φ =>
    (smul_eq_zero.1 (h φ)).elim id fun hx => by rw [hx, map_zero]

end Line

/-- A symmetric invariant tensor is the datum of a quasitriangular Lie quasi-bialgebra. -/
theorem isQuasitriangularTensor_iff {k : Type*} [CommRing k] {L : Type*} [LieRing L]
    [LieAlgebra k L] {t : L ⊗[k] L} :
    Canon.FiniteType.IsQuasitriangularTensor t ↔ LieAlgebra.IsSymmInvariantTensor k t :=
  ⟨fun h => ⟨h.symm, h.invariant⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The equation along a half-turn has a solution on the whole line that starts at `1`. -/
theorem exists_transport_line (t : g ⊗[ℂ] g) (ħ : ℂ) (i : Fin (n - 1)) :
    ∃ G : ℝ → Module.End ℂ (⨂[ℂ]^n V), G 0 = 1 ∧
      ∀ s (v : ⨂[ℂ]^n V) (φ : Module.Dual ℂ (⨂[ℂ]^n V)),
        HasDerivAt (fun u => φ (G u v))
          (φ (ħ • _root_.KZ.pathOperator V t (_root_.KZ.halfTurn i) s (G s v))) s := by
  obtain ⟨G, h0, hd⟩ := LinearEquationLine.exists_solution
    ((continuous_mat (continuous_pathOperator (V := V) t i)).const_smul ħ)
  refine ⟨fun s => (mat _).symm (G s), by simp [h0], fun s v φ => ?_⟩
  refine hasDerivAt_apply (F := fun s => (mat _).symm (G s))
    (D := ħ • (_root_.KZ.pathOperator V t (_root_.KZ.halfTurn i) s * (mat _).symm (G s))) ?_ v φ
  simp only [AlgEquiv.apply_symm_apply, map_smul, map_mul]
  exact (hd s).congr_deriv (by simp)

omit [FiniteDimensional ℂ V] in
/-- A section on the whole line restricts to a weak solution on the unit interval. -/
theorem hasWeakDeriv_smulRight {t : g ⊗[ℂ] g} (ht : TensorProduct.comm ℂ g g t = t) {ħ : ℂ}
    (i : Fin (n - 1)) {H : ℝ → ⨂[ℂ]^n V}
    (hH : _root_.KZ.IsHorizontal V ħ t (_root_.KZ.halfTurn i) H)
    (ψ : Module.Dual ℂ (⨂[ℂ]^n V)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Canon.LinearExpansion.HasWeakDeriv (fun u => ψ.smulRight (H u))
      (ħ • (Canon.FiniteType.KZ.rate V t (Canon.FiniteType.KZ.halfTurn i) s * ψ.smulRight (H s)))
      s := by
  intro w φ
  rw [← pathOperator_eq_rate ht i hs]
  simp only [LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply, Module.End.mul_apply,
    smul_eq_mul]
  refine (((hH φ s).const_mul (ψ w)).hasDerivWithinAt).congr_deriv ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- **The monodromy at a complex parameter.** A monodromy representation of the equations in the
sense of `Canon.FiniteType.KZ`, read through the isomorphism of the braid groups, is a monodromy
representation in the sense of `KZ`. -/
theorem isMonodromyRep_of_isMonodromy {t : g ⊗[ℂ] g}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) {ħ : ℂ}
    {ρ : Canon.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ}
    (h : Canon.FiniteType.KZ.IsMonodromy t ħ ρ) :
    _root_.KZ.IsMonodromyRep V ħ t n (ρ.comp (Bridge.Braid.groupEquiv n).toMonoidHom) := by
  refine ⟨ht, fun i => ?_⟩
  obtain ⟨P, hP, hρ⟩ := h i
  obtain ⟨G, hG0, hG⟩ := exists_transport_line (V := V) t ħ i
  refine ⟨fun v => ⟨fun s => G s v, fun φ s => hG s v φ, by simp [hG0]⟩, fun H hH => ?_⟩
  have hT : Canon.FiniteType.KZ.IsTransport t ħ (Canon.FiniteType.KZ.halfTurn i) (G 1) :=
    ⟨G, hG0, rfl, fun s hs v φ => ((hG s v φ).hasDerivWithinAt).congr_deriv (by
      rw [Canon.FiniteType.KZ.smul_rate_mul, pathOperator_eq_rate ht.1 i hs]; simp)⟩
  have hPG : G 1 = P :=
    hT.unique hP (Canon.FiniteType.KZ.isWeakContinuous_rate_halfTurn t i)
  suffices hH1 : H 1 = P (H 0) by
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      Bridge.Braid.groupEquiv_σ, hρ, Module.End.mul_apply, swapLeg_eq_exchange, hH1]
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_smul fun ψ => ?_
  have he := Canon.LinearExpansion.solution_unique
    (Canon.FiniteType.KZ.isWeakContinuous_rate_halfTurn t i) ħ
    (G := fun u => ψ.smulRight (H u)) (G' := fun u => G u * ψ.smulRight (H 0))
    (fun s hs => hasWeakDeriv_smulRight ht.1 i hH ψ hs) (fun s hs w φ => by
      rw [← pathOperator_eq_rate ht.1 i hs]
      exact ((hG s _ φ).hasDerivWithinAt).congr_deriv (by simp [Module.End.mul_apply]))
    (by simp [hG0])
  have := LinearMap.congr_fun he (H 1 - P (H 0))
  simp only [Module.End.mul_apply, LinearMap.smulRight_apply, hPG, map_smul] at this
  rw [smul_sub, this, sub_self]

/-- Endomorphisms over power series as power series of endomorphisms. -/
def coeffSeries (V : Type*) [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ]^n V)) →+*
      PowerSeries (Module.End ℂ (⨂[ℂ]^n V)) where
  toFun A := PowerSeries.mk (Canon.FiniteType.KZ.endCoeff A)
  map_one' := by
    ext1 m
    rw [show (1 : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ]^n V))) =
        (LinearMap.id : Module.End ℂ (⨂[ℂ]^n V)).baseChange (PowerSeries ℂ) from
      LinearMap.baseChange_id.symm, PowerSeries.coeff_mk]
    rcases m with _ | m
    · rw [Canon.FiniteType.KZ.endCoeff_baseChange_zero]
      simp [Module.End.one_eq_id]
    · rw [Canon.FiniteType.KZ.endCoeff_baseChange_succ]
      simp [PowerSeries.coeff_one]
  map_mul' A B := by
    ext1 m
    simp [Canon.FiniteType.KZ.endCoeff_mul, PowerSeries.coeff_mul]
  map_zero' := by
    ext1 m
    simp [Canon.FiniteType.KZ.endCoeff]
  map_add' A B := by
    ext1 m
    simp [Canon.FiniteType.KZ.endCoeff, LinearMap.add_comp, LinearMap.comp_add]

/-- **The monodromy at a formal parameter.** A formal monodromy representation in the sense of
`Canon.FiniteType.KZ`, its operators written as power series of operators, is a formal monodromy
representation in the sense of `KZ`. -/
theorem isFormalMonodromyRep_of_isFormalMonodromy {t : g ⊗[ℂ] g}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    {ρ : Canon.BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ]^n V)))ˣ}
    (h : Canon.FiniteType.KZ.IsFormalMonodromy t ρ) :
    _root_.KZ.IsFormalMonodromyRep V t n
      ((Units.map (coeffSeries V n).toMonoidHom).comp
        (ρ.comp (Bridge.Braid.groupEquiv n).toMonoidHom)) := by
  refine ⟨ht, fun i => ?_⟩
  obtain ⟨P, hP, hρ⟩ := h i
  obtain ⟨E, e0, ez, ed, eP⟩ := hP.exists_expansion
  obtain ⟨F', f0, fz, fd⟩ := LinearEquationLine.exists_expansion
    (continuous_mat (continuous_pathOperator (V := V) t i))
  set F : ℕ → ℝ → Module.End ℂ (⨂[ℂ]^n V) := fun m s => (mat _).symm (F' m s) with hF
  have hF0 : ∀ s, F 0 s = 1 := fun s => by simp [hF, f0]
  have hFz : ∀ m, F (m + 1) 0 = 0 := fun m => by simp [hF, fz]
  have hFd : ∀ m s (v : ⨂[ℂ]^n V) (φ : Module.Dual ℂ (⨂[ℂ]^n V)),
      HasDerivAt (fun u => φ (F (m + 1) u v))
        (φ (_root_.KZ.pathOperator V t (_root_.KZ.halfTurn i) s (F m s v))) s := fun m s v φ =>
    hasDerivAt_apply (F := F (m + 1))
      (D := _root_.KZ.pathOperator V t (_root_.KZ.halfTurn i) s * F m s)
      (by simp only [hF, AlgEquiv.apply_symm_apply, map_mul]; exact fd m s) v φ
  have hFE : ∀ m, F m 1 = Canon.FiniteType.KZ.endCoeff P m := fun m => by
    rw [eP]
    exact Canon.LinearExpansion.term_unique hF0 hFz (fun m s hs v φ => by
      rw [← pathOperator_eq_rate ht.1 i hs]
      exact (hFd m s v φ).hasDerivWithinAt) e0 ez ed m 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨fun v => ⟨fun m s => F m s v, fun φ s => ⟨?_, fun m => hFd m s v φ⟩, by simp [hF0],
    fun m => by simp [hFz]⟩, fun H hH hH0 m => ?_⟩
  · simpa [hF0] using hasDerivAt_const s (φ v)
  have hHF : ∀ m s, H m s = F m s (H 0 0) := by
    intro m
    induction m with
    | zero =>
      intro s
      rw [hF0, Module.End.one_apply]
      exact IteratedIntegral.eq_of_forall_dual_hasDerivAt_zero (H 0) (fun φ u => (hH φ u).1) s
    | succ m ih =>
      intro s
      have := IteratedIntegral.eq_of_forall_dual_hasDerivAt_zero
        (fun u => H (m + 1) u - F (m + 1) u (H 0 0)) (fun φ u => by
          simpa only [map_sub, ih u, sub_self] using
            ((hH φ u).2 m).fun_sub (hFd m u (H 0 0) φ)) s
      rw [hH0, hFz, LinearMap.zero_apply, sub_zero] at this
      exact sub_eq_zero.1 this
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    Bridge.Braid.groupEquiv_σ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    coeffSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk, hρ,
    Canon.FiniteType.KZ.endCoeff_mul, LinearMap.coe_sum, Finset.sum_apply, Module.End.mul_apply]
  rw [Finset.sum_eq_single (0, m)]
  · rw [Canon.FiniteType.KZ.endCoeff_baseChange_zero, ← hFE, ← hHF, swapLeg_eq_exchange]
  · rintro ⟨a, b⟩ hab hne
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun ha => hne ?_
      rw [Finset.mem_antidiagonal] at hab
      simp [ha] at hab
      simp [ha, hab]
    simp [Canon.FiniteType.KZ.endCoeff_baseChange_succ]
  · simp

omit [FiniteDimensional ℂ V] in
/-- The matrix of an endomorphism over power series in the extended basis lists the matrices of
its coefficients. -/
theorem toMatrix_baseChange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℂ (⨂[ℂ]^n V))
    (A : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ]^n V))) (x y : ι) :
    LinearMap.toMatrix (e.baseChange (PowerSeries ℂ)) (e.baseChange (PowerSeries ℂ)) A x y =
      PowerSeries.mk fun j => LinearMap.toMatrix e e (PowerSeries.coeff j (coeffSeries V n A))
        x y := by
  have hc : ∀ (m : ℕ) (z : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ]^n V)),
      PowerSeries.coeff m ((e.baseChange (PowerSeries ℂ)).repr z x) =
        e.repr (Canon.FiniteType.KZ.coeffMap V n m z) x := fun m z => by
    induction z with
    | zero => simp
    | tmul p w => simp [Canon.FiniteType.KZ.coeffMap, mul_comm]
    | add z z' hz hz' => simp [hz, hz']
  ext m
  simp [LinearMap.toMatrix_apply, coeffSeries, hc, Canon.FiniteType.KZ.endCoeff_apply]

end Bridge.KZ

end
