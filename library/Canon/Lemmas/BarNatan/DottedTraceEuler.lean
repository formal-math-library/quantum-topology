/-
The Euler characteristic of the Khovanov complex over dotted cobordisms.
-/
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.EulerCharacteristic
import Canon.BarNatan.TangleJones
import Canon.Lemmas.BarNatan.UniversalTrace

/-!
# The Euler characteristic of the Khovanov complex over dotted cobordisms

For a trace on the dotted cobordisms of degree `0` between shifted smoothings, the Euler
characteristic of the Khovanov complex over dotted cobordisms of a tangle diagram is the image of
the Jones polynomial of the diagram under the map that the trace induces on the skein module.

## Main results

* `BarNatan.exists_skeinModule_eulerCharacteristic_dottedKhovanovComplex`.
* `BarNatan.exists_universal_trace_eulerCharacteristic`: for the universal trace the Euler
  characteristic is the Jones polynomial.
-/

open CategoryTheory TensorProduct

namespace BarNatan

/-- The weight with which the skein relations replace a crossing of sign `ε` by a smoothing is a
sign times a power of `q`. -/
theorem jonesWeight_eq_C_mul_T {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (b : Bool) :
    jonesWeight ε b =
      LaurentPolynomial.C ((if ε = -1 then -1 else 1) * (if b = true then -1 else 1)) *
        LaurentPolynomial.T
          (((if ε = 1 then 1 else 0) - (if ε = -1 then 2 else 0)) +
            (if b = true then 1 else 0)) := by
  rcases hε with rfl | rfl <;> cases b <;>
    simp [jonesWeight]

/-- The sign of a crossing is `1` or `-1`. -/
theorem OrientedTangleDiagram.sign_eq_one_or_neg_one {s : List Bool}
    (T : OrientedTangleDiagram s) (c : Fin T.numCrossings) : T.sign c = 1 ∨ T.sign c = -1 := by
  unfold OrientedTangleDiagram.sign
  split <;> simp

/-- The coefficient of a state `t` in the Jones polynomial of a diagram with `n₊` positive and
`n₋` negative crossings: with `h` the height of `t`, it is `(-1) ^ (n₋ + h)` times
`q ^ (h + n₊ - 2 n₋)`. -/
theorem OrientedTangleDiagram.prod_jonesWeight {s : List Bool} (T : OrientedTangleDiagram s)
    (t : T.State) :
    ∏ c, jonesWeight (T.sign c) (t c) =
      LaurentPolynomial.C ((-1) ^ T.numNegative * (-1) ^ cubeHeight t) *
        LaurentPolynomial.T ((T.numPositive : ℤ) - 2 * T.numNegative + cubeHeight t) := by
  rw [Finset.prod_congr rfl fun c _ => jonesWeight_eq_C_mul_T (T.sign_eq_one_or_neg_one c) (t c),
    Finset.prod_mul_distrib, ← map_prod]
  congr 1
  · rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite]
    simp [OrientedTangleDiagram.numNegative, cubeHeight]
  · have hT : ∀ (u : Finset (Fin T.numCrossings)) (f : Fin T.numCrossings → ℤ),
        ∏ c ∈ u, (LaurentPolynomial.T (f c) : LaurentPolynomial ℤ) =
          LaurentPolynomial.T (∑ c ∈ u, f c) := by
      intro u f
      induction u using Finset.induction_on with
      | empty => simp
      | insert c u hc ih =>
        rw [Finset.prod_insert hc, Finset.sum_insert hc, ih, LaurentPolynomial.T_add]
    rw [hT, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    simp only [OrientedTangleDiagram.numPositive, OrientedTangleDiagram.numNegative, cubeHeight,
      ← Finset.sum_filter, Finset.sum_const]
    simp [mul_comm]

/-- **The Euler characteristic of the Khovanov complex over dotted cobordisms** of every oriented
tangle diagram is the image of its Jones polynomial under an additive map from the skein module
that sends `q ^ m` times a smoothing `O` to the trace of the identity of `O{m}`. -/
theorem exists_skeinModule_eulerCharacteristic_dottedKhovanovComplex (R : Type) [CommRing R]
    (s : List Bool) (A : Type*) [AddCommGroup A]
    (τ : Preadditive.Trace (ShiftedDotted R s.length) A) :
    ∃ σ : SkeinModule s.length →+ A,
      (∀ (O : Smoothing s.length) (m : ℤ),
        σ ((LaurentPolynomial.T m : LaurentPolynomial ℤ) • SkeinModule.mk O) =
          τ.toFun (ShiftedDotted.of R O m) (𝟙 _)) ∧
      ∀ (T : OrientedTangleDiagram s) (lo : LinearOrder (Fin T.numCrossings))
        (so : LinearOrder (Fin T.numCrossings → Bool)),
        τ.mat.eulerCharacteristic (dottedKhovanovComplex R T lo so) = σ T.jones := by
  obtain ⟨σ, hσ⟩ := SkeinModule.exists_addMonoidHom_trace_id R s.length A τ
  refine ⟨σ, hσ, fun T lo so => ?_⟩
  set K := dottedKhovanovComplex R T lo so
  set I : Finset ℤ :=
    Finset.Icc (-(T.numNegative : ℤ)) ((Fintype.card T.Crossing : ℤ) - T.numNegative) with hI
  let v : T.State → A := fun t =>
    τ.toFun (ShiftedDotted.of R (T.smoothing t)
      ((T.numPositive : ℤ) - 2 * T.numNegative + cubeHeight t)) (𝟙 _)
  have hterm : ∀ r : ℤ, τ.mat.toFun (K.obj.X r) (𝟙 (K.obj.X r)) =
      ∑ t ∈ cubeLayer T.Crossing T.numNegative r, v t := by
    intro r
    rw [← sum_cubeVertex so]
    change ∑ a : (K.obj.X r).ι, τ.toFun ((K.obj.X r).X a) ((𝟙 (K.obj.X r) : Mat_.Hom _ _) a a) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Mat_.id_apply_self]
    change τ.toFun (ShiftedDotted.of R (T.smoothing (cubeVertex so T.numNegative r a))
      (r + T.numPositive - T.numNegative)) (𝟙 _) = _
    have hr : (cubeHeight (cubeVertex so (T.numNegative : ℤ) r a) : ℤ) = r + T.numNegative :=
      (Finset.mem_filter.1 (cubeVertex_mem so T.numNegative r a)).2
    have he : r + (T.numPositive : ℤ) - T.numNegative = (T.numPositive : ℤ) - 2 * T.numNegative +
        cubeHeight (cubeVertex so (T.numNegative : ℤ) r a) := by omega
    rw [he]
  have hsupp : (Function.support fun r : ℤ =>
      r.negOnePow • τ.mat.toFun (K.obj.X r) (𝟙 (K.obj.X r))) ⊆ (I : Set ℤ) := by
    intro r hr
    by_contra h
    refine hr ?_
    change r.negOnePow • τ.mat.toFun (K.obj.X r) (𝟙 (K.obj.X r)) = 0
    rw [hterm r, Finset.sum_eq_zero fun t ht => ?_, smul_zero]
    exfalso
    have h1 := (Finset.mem_filter.1 ht).2
    have h2 := cubeHeight_le t
    rw [hI, Finset.coe_Icc, Set.mem_Icc] at h
    omega
  rw [Preadditive.Trace.eulerCharacteristic, finsum_eq_sum_of_support_subset _ hsupp]
  simp only [hterm, Finset.smul_sum]
  rw [Finset.sum_sigma']
  unfold OrientedTangleDiagram.jones
  rw [map_sum]
  refine Finset.sum_bij (fun p _ => p.2) (fun p _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨r, t⟩ hp ⟨r', t'⟩ hp' (rfl : t = t')
    have h1 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp').2).2
    obtain rfl : r = r' := by simp only at h1 h2; omega
    rfl
  · intro t _
    refine ⟨⟨(cubeHeight t : ℤ) - T.numNegative, t⟩, Finset.mem_sigma.2
      ⟨Finset.mem_Icc.2 ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
    · have := cubeHeight_le t
      simp only
      omega
    · simp only
      omega
  · rintro ⟨r, t⟩ hp
    have h1 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
    rw [T.prod_jonesWeight t, LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, smul_assoc,
      map_zsmul, hσ, Units.smul_def]
    refine congrArg (fun n : ℤ => n • v t) ?_
    have hr : r = (cubeHeight t : ℤ) - T.numNegative := by simp only at h1; omega
    rw [hr, Int.negOnePow_sub, Units.val_mul, mul_comm, Int.negOnePow_def, Int.negOnePow_def,
      zpow_natCast, zpow_natCast]
    simp

/-- **The universal Euler characteristic of the Khovanov complex over dotted cobordisms is the Jones
polynomial.**  There is a universal trace on the dotted cobordisms of degree `0` between shifted
smoothings that has its values in `R ⊗ S_k` and sends the multiple `r` of the identity of `O{m}` to
`r ⊗ q ^ m O`; the Euler characteristic with respect to it of the Khovanov complex of every oriented
tangle diagram is `1 ⊗ J`, for the Jones polynomial `J` of the diagram. -/
theorem exists_universal_trace_eulerCharacteristic (R : Type) [CommRing R] (s : List Bool) :
    ∃ τ : Preadditive.Trace (ShiftedDotted R s.length) (R ⊗[ℤ] SkeinModule s.length),
      τ.IsUniversal ∧
      (∀ (O : Smoothing s.length) (m : ℤ) (r : R), τ.toFun (ShiftedDotted.of R O m) (r • 𝟙 _) =
        r ⊗ₜ ((LaurentPolynomial.T m : LaurentPolynomial ℤ) • SkeinModule.mk O)) ∧
      ∀ (T : OrientedTangleDiagram s) (lo : LinearOrder (Fin T.numCrossings))
        (so : LinearOrder (Fin T.numCrossings → Bool)),
        τ.mat.eulerCharacteristic (dottedKhovanovComplex R T lo so) = 1 ⊗ₜ T.jones := by
  obtain ⟨τ, h, h1⟩ := exists_universal_trace R s.length
  obtain ⟨σ, hσ, hχ⟩ := exists_skeinModule_eulerCharacteristic_dottedKhovanovComplex R s _ τ
  have h2 : σ = (TensorProduct.mk ℤ R (SkeinModule s.length) 1).toAddMonoidHom :=
    SkeinModule.addMonoidHom_ext fun O m => by
      rw [hσ, ← one_smul R (𝟙 (ShiftedDotted.of R O m)), h1]
      rfl
  exact ⟨τ, h, h1, fun T lo so => (hχ T lo so).trans (DFunLike.congr_fun h2 T.jones)⟩

end BarNatan
