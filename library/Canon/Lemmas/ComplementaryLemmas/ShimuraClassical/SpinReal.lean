import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.CliffordPlaces
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.SpinUnits

/-!
# The real points of the special Clifford group

For a quadratic form `q` over a totally real number field `F` the real points of `Res_{F/ℚ}
GSpin(q)` are the product of the special Clifford groups of the real forms of `q`.
-/

open TensorProduct Module

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

variable {F V W : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [AddCommGroup V]
  [Module F V] [FiniteDimensional F V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {q : QuadraticForm F V} {Q : (F →+* ℝ) → QuadraticForm ℝ W} {f : ∀ v : F →+* ℝ, V →ₛₗ[v] W}
  (hf : ∀ v x, Q v (f v x) = v (q x)) (hs : ∀ v, Submodule.span ℝ (Set.range (f v)) = ⊤)
  (hd : finrank ℝ W = finrank F V)

/-- `cliffordPlaces` is compatible with the involutions that are `-1` on vectors. -/
theorem cliffordPlaces_involute (x : CliffordAlgebra q ⊗[F] (F ⊗[ℚ] ℝ)) (v : F →+* ℝ) :
    cliffordPlaces hf hs hd (involuteTensor q _ x) v =
      CliffordAlgebra.involute (cliffordPlaces hf hs hd x v) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul c y =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, cliffordPlaces_tmul, cliffordPlaces_tmul,
      cliffordMap_involute, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The vectors over `F ⊗ ℝ` are the families of real vectors. -/
theorem mem_vectors_real_iff (x : CliffordAlgebra q ⊗[F] (F ⊗[ℚ] ℝ)) :
    x ∈ vectors q (F ⊗[ℚ] ℝ) ↔
      ∀ v, cliffordPlaces hf hs hd x v ∈ LinearMap.range (CliffordAlgebra.ι (Q v)) := by
  constructor
  · rintro ⟨y, rfl⟩ v
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul a t =>
      rw [LinearMap.rTensor_tmul, cliffordPlaces_tmul, cliffordMap_ι]
      exact Submodule.smul_mem _ _ ⟨_, rfl⟩
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  · intro h
    choose w hw using h
    have h1 : ∀ n : (F →+* ℝ) → W, ∃ y ∈ vectors q (F ⊗[ℚ] ℝ),
        ∀ v, cliffordPlaces hf hs hd y v = CliffordAlgebra.ι (Q v) (n v) := fun n => by
      have hn : n ∈ Submodule.span ℝ (Set.range fun a v => f v a) := span_pi_eq_top f hs ▸ trivial
      induction hn using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, rfl⟩ := h
        exact ⟨_, ι_tmul_mem_vectors a 1, fun v => by
          rw [cliffordPlaces_tmul, cliffordMap_ι, map_one, Pi.one_apply, one_smul]⟩
      | zero => exact ⟨0, zero_mem _, fun v => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, ha1⟩ := hx
        obtain ⟨b, hb, hb1⟩ := hy
        exact ⟨a + b, add_mem ha hb, fun v => by
          rw [map_add, Pi.add_apply, ha1, hb1, Pi.add_apply, map_add]⟩
      | smul t x _ hx =>
        obtain ⟨a, ha, ha1⟩ := hx
        refine ⟨_, mul_mem_vectors ha (1 ⊗ₜ t), fun v => ?_⟩
        rw [map_mul, Pi.mul_apply, ha1, cliffordPlaces_tmul, realPlaces_tmul, map_one v, map_one,
          one_mul, map_one, mul_smul_comm, mul_one, Pi.smul_apply, map_smul]
    obtain ⟨y, hy, hy1⟩ := h1 w
    have h2 : x = y := (cliffordPlaces hf hs hd).injective (funext fun v => by rw [hy1, hw])
    rwa [h2]

/-- **The real points of the special Clifford group.** They are the families of units of the
Clifford algebras of the real forms that are even and preserve the vectors. -/
theorem mem_spinPoints_real_iff (x : CliffordAlgebra q ⊗[F] (F ⊗[ℚ] ℝ)) :
    x ∈ spinPoints q (.of ℚ ℝ) ↔ ∀ v, ∃ u : (CliffordAlgebra (Q v))ˣ,
      cliffordPlaces hf hs hd x v = u ∧ CliffordAlgebra.involute (u : CliffordAlgebra (Q v)) = u ∧
        ∀ w, u * CliffordAlgebra.ι (Q v) w * (u⁻¹ : (CliffordAlgebra (Q v))ˣ) ∈
            LinearMap.range (CliffordAlgebra.ι (Q v)) ∧
          (u⁻¹ : (CliffordAlgebra (Q v))ˣ) * CliffordAlgebra.ι (Q v) w * u ∈
            LinearMap.range (CliffordAlgebra.ι (Q v)) := by
  classical
  set Φ := cliffordPlaces hf hs hd with hΦ
  constructor
  · rintro ⟨u, hu, rfl⟩ v
    refine ⟨Units.map ((Pi.evalMonoidHom (fun v => CliffordAlgebra (Q v)) v).comp
      (Φ : _ →* ∀ v, CliffordAlgebra (Q v))) u, rfl, ?_, fun w => ?_⟩
    · exact (cliffordPlaces_involute hf hs hd _ v).symm.trans (congrFun (congrArg Φ hu.1) v)
    · have h1 : Φ.symm (Pi.single v (CliffordAlgebra.ι (Q v) w)) ∈ vectors q (F ⊗[ℚ] ℝ) := by
        refine (mem_vectors_real_iff hf hs hd _).2 fun v' => ?_
        rw [← hΦ, Φ.apply_symm_apply]
        rcases eq_or_ne v' v with rfl | h
        · rw [Pi.single_eq_same]; exact ⟨w, rfl⟩
        · rw [Pi.single_eq_of_ne h]; exact zero_mem _
      have h2 := (mem_vectors_real_iff hf hs hd _).1 (hu.2 _ h1).1 v
      have h3 := (mem_vectors_real_iff hf hs hd _).1 (hu.2 _ h1).2 v
      rw [← hΦ, map_mul, map_mul, Φ.apply_symm_apply, Pi.mul_apply, Pi.mul_apply,
        Pi.single_eq_same] at h2 h3
      exact ⟨h2, h3⟩
  · intro h
    choose u hu h1 h2 using h
    let U : (CliffordAlgebra q ⊗[F] (F ⊗[ℚ] ℝ))ˣ :=
      Units.map (Φ.symm : (∀ v, CliffordAlgebra (Q v)) →* _) (MulEquiv.piUnits.symm u)
    have hU : ∀ v, Φ U v = u v := fun v => congrFun (Φ.apply_symm_apply _) v
    have hU' : ∀ v, Φ (U⁻¹ : (CliffordAlgebra q ⊗[F] (F ⊗[ℚ] ℝ))ˣ) v =
        ((u v)⁻¹ : (CliffordAlgebra (Q v))ˣ) := fun v => congrFun (Φ.apply_symm_apply _) v
    refine ⟨U, ⟨?_, fun y hy => ⟨?_, ?_⟩⟩, Φ.injective (funext fun v => (hU v).trans (hu v).symm)⟩
    · apply Φ.injective
      funext v
      rw [hΦ, cliffordPlaces_involute, ← hΦ, hU, h1]
    · refine (mem_vectors_real_iff hf hs hd _).2 fun v => ?_
      obtain ⟨w, hw⟩ := (mem_vectors_real_iff hf hs hd _).1 hy v
      rw [← hΦ] at hw ⊢
      rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, hU, hU', ← hw]
      exact (h2 v w).1
    · refine (mem_vectors_real_iff hf hs hd _).2 fun v => ?_
      obtain ⟨w, hw⟩ := (mem_vectors_real_iff hf hs hd _).1 hy v
      rw [← hΦ] at hw ⊢
      rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, hU, hU', ← hw]
      exact (h2 v w).2

end ComplementaryLemmas.ShimuraClassical
