/-
Sheared complex structures on the first symmetric product of the torus, with a parameter, for
families over the triangle.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.HeegaardFloer.PathCoefficients
import Canon.Lemmas.HeegaardFloer.StripMap
import Canon.Lemmas.HeegaardFloer.TorusShear
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTriangle

/-!
# Families of sheared structures on the torus

The conjugates `J_t` of the complex structure of the first symmetric product of the torus by the
shears with parameter `t` are nearly symmetric for the three straight circles of
`FloerAnalysis.TorusTriangle`, depend smoothly on `t`, and at the crossing of the first two
circles they are different for different `t`.  A real function on the disk without the three
vertices that is smooth and equal to given functions of the strip coordinates near the vertices
gives a family over the triangle.

## Main results

* `FloerAnalysis.ShearFamily.isNearlySymmetric_shearField`: the structures are nearly symmetric.
* `FloerAnalysis.ShearFamily.contMDiff_shearField`: they depend smoothly on the parameter.
* `FloerAnalysis.ShearFamily.shearField_crossing_apply`,
  `FloerAnalysis.ShearFamily.shearField_crossing_injective`: the parameter is seen at the crossing.
* `FloerAnalysis.ShearFamily.exists_coefficients_shearField`: their coefficients are quadratic in
  the parameter.
* `FloerAnalysis.ShearFamily.contDiffOn_profile`: a parameter that is `s`, `2 + s`, `4 + s` near
  the three vertices, in the strip coordinates there.
-/

noncomputable section

namespace FloerAnalysis

namespace ShearFamily

open Complex Metric Set HeegaardFloer HeegaardFloer.TorusShear HeegaardFloer.ModuliTransport
open Filter
open scoped Manifold ContDiff Real Topology

/-- The conjugate of the complex structure by the shear with parameter `t`. -/
def shearField (t : ℝ) :
    EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
  shearedPath (fun _ => t) (complexStructurePath (SymmetricProductSpace AngleTorus 1)) 0

/-- With parameter zero it is the complex structure. -/
theorem shearField_zero : shearField 0 = complexStructure (SymmetricProductSpace AngleTorus 1) := by
  have h : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (x : SymmetricProductSpace AngleTorus 1),
      (shearAt 0 x).comp (L.comp (shearAt (-0) x)) = L := fun L x => by
    have h0 : ∀ y, shearAt 0 y = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun y => by
      refine ContinuousLinearMap.ext fun v => ?_
      show v + (0 : ℝ) • shearGenerator y v = v
      simp
    rw [neg_zero, h0, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  funext x
  exact h _ x

/-- The torus of a family of one curve, for the three circles. -/
theorem disjoint_cornerSet_antidiagonal :
    Disjoint cornerSet
      (torus (d := 1) fun _ => TorusTriangle.antidiagonal) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨p, ⟨h1, h2⟩, rfl⟩ ⟨r, hr, he⟩
  rw [← TorusModel.mk_injective he] at h1 h2
  have h : (r 0).1 * (r 0).2 = Circle.exp π := hr 0
  have h3 : ((r 0).1 : ℂ) * ((r 0).2 : ℂ) = -1 := by
    rw [← Circle.coe_mul, h, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hn : ‖((r 0).1 : ℂ)‖ = 1 := Circle.norm_coe _
  have h4 : ((r 0).2 : ℂ) = -(starRingEnd ℂ) ((r 0).1 : ℂ) := by
    have h5 : (starRingEnd ℂ) ((r 0).1 : ℂ) * ((r 0).1 : ℂ) = 1 := by
      rw [Complex.conj_mul', hn]
      simp
    linear_combination (starRingEnd ℂ) ((r 0).1 : ℂ) * h3 - ((r 0).2 : ℂ) * h5
  rw [h4, neg_re, conj_re] at h2
  linarith

/-- The marked point lies off the second and the third circle. -/
theorem disjoint_markedPoint_third :
    Disjoint markedPoint (⋃ k : Fin 1,
      (fun _ : Fin 1 => TorusTriangle.longitude) k ∪
        (fun _ : Fin 1 => TorusTriangle.antidiagonal) k) := by
  have h1 : ((-1 : Circle) : ℂ) ≠ ((1 : Circle) : ℂ) := by norm_num
  rw [markedPoint, Set.disjoint_singleton_left, Set.mem_iUnion]
  rintro ⟨k, he | he⟩
  · exact h1 (congrArg Subtype.val (show (-1 : Circle) = 1 from he))
  · have h2 := congrArg Subtype.val (show (-1 : Circle) * -1 = Circle.exp π from he)
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, neg_mul_neg, one_mul] at h2
    norm_num at h2

/-- The sheared structures are nearly symmetric for each of the two pairs of circles that begin
the three. -/
theorem isNearlySymmetric_shearField (t : ℝ) :
    IsNearlySymmetric (fun _ : Fin 1 => TorusTriangle.meridian)
        (fun _ => TorusTriangle.longitude) markedPoint cornerSet AngleTorus.flatMetric
        (shearField t) ∧
      IsNearlySymmetric (fun _ : Fin 1 => TorusTriangle.longitude)
        (fun _ => TorusTriangle.antidiagonal) markedPoint cornerSet AngleTorus.flatMetric
        (shearField t) := by
  have hsm : IsNearlySymmetricPathFor SymmetricProductSpace.mk cornerSet AngleTorus.flatMetric
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I
      (fun x ⟨p, hp, _⟩ => absurd (Function.injective_of_subsingleton p) hp)
      AngleTorus.flatMetric
  have hpath : IsNearlySymmetricPathFor SymmetricProductSpace.mk cornerSet AngleTorus.flatMetric
      fun _ => shearField t :=
    isNearlySymmetricPathFor_shearedPath (τ := fun _ => t) contDiff_const
      (fun x hx v => shearGenerator_eq_zero hx v) AngleTorus.flatMetric_mul_I hsm
  obtain ⟨h1, h2, h3, h4, h5⟩ := isNearlySymmetricData_cornerSet
  refine ⟨⟨⟨Set.finite_singleton _, disjoint_markedPoint, h1, h2, h3, h4, h5⟩, hpath⟩,
    ⟨⟨Set.finite_singleton _, disjoint_markedPoint_third, h1, h2, h3, ?_, h5⟩, hpath⟩⟩
  exact Disjoint.union_right (Disjoint.mono_right Set.subset_union_right h4)
    disjoint_cornerSet_antidiagonal

/-- The sheared structures depend smoothly on the parameter. -/
theorem contMDiff_shearField :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨a.2.1, shearField a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) := by
  have h1 := contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin 1 → ℂ).tangent)
    (M := ℝ) (N := TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) (n := ∞)
  have hin := contMDiff_shearVector 1 (τ := fun t : ℝ => -t) contDiff_id.neg
  have hmid := ComplexStructurePath.contMDiff_tangent_smul_I.comp hin
  refine ((contMDiff_shearVector 1 (τ := fun t : ℝ => t) contDiff_id).comp
    (h1.prodMk hmid)).congr fun a => ?_
  have key : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (x : SymmetricProductSpace AngleTorus 1)
      (v : Fin 1 → ℂ) (t : ℝ),
      (shearAt t x).comp (L.comp (shearAt (-t) x)) v =
        (1 : ℝ) • L ((1 : ℝ) • v + (-t) • shearGenerator x v) +
          t • shearGenerator x (L ((1 : ℝ) • v + (-t) • shearGenerator x v)) :=
    fun L x v t => by
    simp [shearAt]
    abel
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (key _ _ _ _))

/-- At the crossing of the first two circles the parameter enters linearly. -/
theorem shearField_crossing_apply (t : ℝ) :
    shearField t crossing (dMk (fun _ => AngleTorus.mk 1 1) fun _ => 1) =
      dMk (fun _ => AngleTorus.mk 1 1) (I • (fun _ => 1) +
        t • torusNil (fun _ => AngleTorus.mk 1 1) (I • fun _ => 1)) := by
  set p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1 with hp
  set e : Fin 1 → ℂ := fun _ => 1 with he
  have h2 : e + -t • torusNil p e = e := by
    funext k
    simp [torusNil, nilMap_apply, he]
  have h4 : shearAt (-t) crossing (dMk p e) = dMk p e :=
    (shearAt_dMk _ p _).trans (congrArg _ h2)
  have h5 : shearAt t crossing (I • dMk p e) = dMk p (I • e + t • torusNil p (I • e)) := by
    rw [← dMk_smul_I]
    exact shearAt_dMk t p _
  show shearAt t crossing (I • shearAt (-t) crossing (dMk p e)) = _
  rw [h4, h5]

/-- At the crossing of the first two circles the parameter is seen. -/
theorem shearField_crossing_injective {t t' : ℝ}
    (h : shearField t crossing = shearField t' crossing) : t = t' := by
  have hw : weight (fun _ => AngleTorus.mk 1 1) = 1 := by
    simp [weight, AngleTorus.mk]
  have h3 := congrFun (mfderiv_injective realMk (fun _ => AngleTorus.mk 1 1)
    ((shearField_crossing_apply t).symm.trans
      ((congrArg (fun L => L (dMk (fun _ => AngleTorus.mk 1 1) fun _ => 1)) h).trans
        (shearField_crossing_apply t')))) 0
  simpa [torusNil, nilMap_apply, hw] using h3

/-! ### Coefficients -/

/-- In every chart the coefficients of the sheared structures are polynomials of degree two in the
parameter, with smooth coefficients. -/
theorem exists_coefficients_shearField (x₀ : SymmetricProductSpace AngleTorus 1) :
    ∃ C A B : (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      ContDiffOn ℝ ∞ C (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target ∧
      ContDiffOn ℝ ∞ A (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target ∧
      ContDiffOn ℝ ∞ B (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target ∧
      ∀ (t : ℝ), ∀ e ∈ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target,
        PathCoefficients.coefficients (E := Fin 1 → ℂ) (fun _ => shearField t) x₀ (0, e) =
          C e + t • A e + t ^ 2 • B e := by
  let N : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
    fun _ x => shearGenerator x
  let K : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
    complexStructurePath (SymmetricProductSpace AngleTorus 1)
  set T := (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target with hT
  set D := fun F : (ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) =>
    fun e => PathCoefficients.coefficients F x₀ (0, e) with hD
  have hsl : ∀ {F}, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent)
      𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨a.2.1, F a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)))
      (Icc (0 : ℝ) 1 ×ˢ univ) → ContDiffOn ℝ ∞ (D F) T := fun h =>
    (PathCoefficients.contDiffOn_coefficients h x₀).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun e he => ⟨⟨le_rfl, zero_le_one⟩, he⟩
  have hN : ContDiffOn ℝ ∞ (D N) T := hsl (by
    refine ((contMDiff_shearVector 0 (τ := fun _ => (1 : ℝ)) contDiff_const).contMDiffOn).congr
      fun a _ => ?_
    have key : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (v : Fin 1 → ℂ),
        L v = (0 : ℝ) • v + (1 : ℝ) • L v := fun L v => by simp
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (key _ _)))
  have hK : ContDiffOn ℝ ∞ (D K) T :=
    hsl (ComplexStructurePath.isAlmostComplexPath_smul_I (E := Fin 1 → ℂ)).2
  refine ⟨D K, fun e => (D N e).comp (D K e) + (-1 : ℝ) • (D K e).comp (D N e),
    fun e => (-1 : ℝ) • (D N e).comp ((D K e).comp (D N e)), hK,
    (hN.clm_comp hK).add ((hK.clm_comp hN).const_smul (-1 : ℝ)),
    (hN.clm_comp (hK.clm_comp hN)).const_smul (-1 : ℝ), fun t e he => ?_⟩
  have hfield : (fun (s : ℝ) (x : SymmetricProductSpace AngleTorus 1) => shearField t x) =
      fun s x => (K s x + t • ((N s x).comp (K s x) + (-1 : ℝ) • (K s x).comp (N s x))) +
        (-(t ^ 2)) • (N s x).comp ((K s x).comp (N s x)) := by
    have key : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (x : SymmetricProductSpace AngleTorus 1),
        (shearAt t x).comp (L.comp (shearAt (-t) x)) =
          (L + t • ((shearGenerator x).comp L + (-1 : ℝ) • L.comp (shearGenerator x))) +
            (-(t ^ 2)) • (shearGenerator x).comp (L.comp (shearGenerator x)) :=
      fun L x => by
      ext v
      simp [shearAt, sq]
      ring
    funext s x
    exact key _ x
  show PathCoefficients.coefficients (fun (s : ℝ) x => shearField t x) x₀ (0, e) = _
  rw [hfield, PathCoefficients.coefficients_add_smul
      (fun s x => K s x + t • ((N s x).comp (K s x) + (-1 : ℝ) • (K s x).comp (N s x))),
    PathCoefficients.coefficients_add_smul K, PathCoefficients.coefficients_add_smul
      (fun s x => (N s x).comp (K s x))]
  have e1 : ∀ F G, PathCoefficients.coefficients (fun s x => (F s x).comp (G s x)) x₀ (0, e) =
      (D F e).comp (D G e) := fun F G => PathCoefficients.coefficients_comp F G x₀ he
  have e2 : D (fun s x => (K s x).comp (N s x)) e = (D K e).comp (D N e) := e1 K N
  simp only [Pi.add_apply, Pi.smul_apply, e1, e2]
  rw [smul_comm (t ^ 2) (-1 : ℝ), neg_one_smul, neg_smul]
  exact congrArg₂ (fun a b => a + b) rfl
    (neg_one_smul ℝ (t ^ 2 • (D N e).comp ((D K e).comp (D N e)))).symm

/-! ### A parameter over the triangle -/

/-- A bump at the origin: `1` within distance `1 / 5` and `0` beyond `2 / 5`. -/
def bump (w : ℂ) : ℝ := Real.smoothTransition ((4 / 25 - Complex.normSq w) / (3 / 25))

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump := by
  have h : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub h).div_const _)

/-- The bump is `1` within distance `1 / 5`. -/
theorem bump_eq_one {w : ℂ} (h : ‖w‖ ≤ 1 / 5) : bump w = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (by norm_num)]
    nlinarith [norm_nonneg w])

/-- The bump is `0` beyond distance `2 / 5`. -/
theorem bump_eq_zero {w : ℂ} (h : 2 / 5 ≤ ‖w‖) : bump w = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]) (by norm_num))

/-- Off the vertices `±i` the strip coordinate is smooth on the closed disk. -/
theorem contDiffWithinAt_stripCoordinate {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ -I) (h2 : z ≠ I) :
    ContDiffWithinAt ℝ ∞ stripCoordinate (closedBall 0 1) z := by
  have hden : 1 - I * z ≠ 0 := one_sub_I_mul_ne_zero h1
  have hnum : 1 + I * z ≠ 0 := fun h => h2 (by linear_combination (-I) * h + z * I_mul_I)
  set q : ℂ → ℂ := fun w => (1 + I * w) / (1 - I * w) with hq
  have hsl : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - I * w ≠ 0 → 1 + I * w ≠ 0 → q w ∈ slitPlane := by
    intro w hw hd hn
    have hre : 0 ≤ (q w).re := by
      have h : (q w).re = (1 - normSq w) / normSq (1 - I * w) := by
        simp only [hq, div_re]
        simp [normSq_apply]
        ring
      rw [h]
      refine div_nonneg (sub_nonneg.2 ?_) (normSq_nonneg _)
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    rcases hre.lt_or_eq with h | h
    · exact mem_slitPlane_iff.2 (Or.inl h)
    · exact mem_slitPlane_iff.2 (Or.inr fun h0 =>
        div_ne_zero hn hd (Complex.ext h.symm h0))
  have hd : ContDiffAt ℝ ∞ q z := by
    have : ContDiffAt ℂ ∞ q z :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hden
    exact this.restrict_scalars ℝ
  have hlog : ContDiffAt ℝ ∞ (fun w => 1 / 2 + (Complex.log (q w)).im / π) z :=
    contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp z
      (((Complex.contDiffAt_log (hsl z hz hden hnum)).restrict_scalars ℝ).comp z hd)).div_const π)
  refine hlog.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_closedBall_zero_iff.2 hz)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_ne (x := -I)).mem_nhds h1),
    nhdsWithin_le_nhds ((isOpen_ne (x := I)).mem_nhds h2)] with w hw hw1 hw2
  have hwd : 1 - I * w ≠ 0 := one_sub_I_mul_ne_zero hw1
  have hwn : 1 + I * w ≠ 0 := fun h => hw2 (by linear_combination (-I) * h + w * I_mul_I)
  have hre : 0 ≤ (q w).re := by
    have h : (q w).re = (1 - normSq w) / normSq (1 - I * w) := by
      simp only [hq, div_re]
      simp [normSq_apply]
      ring
    rw [h]
    refine div_nonneg (sub_nonneg.2 ?_) (normSq_nonneg _)
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w, mem_closedBall_zero_iff.1 hw]
  rw [Complex.log_im, stripCoordinate]
  have harg : arg (I * (1 + I * w) / (1 - I * w)) = π / 2 + arg (q w) := by
    have hne : q w ≠ 0 := div_ne_zero hwn hwd
    have hb := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)
    rw [mul_div_assoc, Complex.arg_mul I_ne_zero hne ⟨by rw [arg_I]; linarith [Real.pi_pos],
      by rw [arg_I]; linarith [Real.pi_pos]⟩, arg_I]
  rw [harg]
  field_simp

/-- The parameter: `s` near `-i`, `2 + s` near `-1` and `4 + s` near `i`, in the strip
coordinates of the three vertices, the one at `-1` read through `z ↦ i z`. -/
def profile (z : ℂ) : ℝ :=
  bump (z + I) * stripCoordinate z + bump (z + 1) * (2 + stripCoordinate (I * z)) +
    bump (z - I) * (4 + stripCoordinate z)

/-- The parameter is smooth on the closed disk without the three vertices. -/
theorem contDiffOn_profile :
    ContDiffOn ℝ ∞ profile (closedBall (0 : ℂ) 1 \ {-I, -1, I}) := by
  rintro z ⟨hz, hzv⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzv
  have hz1 := mem_closedBall_zero_iff.1 hz
  have hs : ContDiffWithinAt ℝ ∞ stripCoordinate (closedBall (0 : ℂ) 1 \ {-I, -1, I}) z :=
    (contDiffWithinAt_stripCoordinate hz1 hzv.1 hzv.2.2).mono sdiff_subset
  have hb : ∀ c : ℂ, ContDiffWithinAt ℝ ∞ (fun w => bump (w + c))
      (closedBall (0 : ℂ) 1 \ {-I, -1, I}) z := fun c =>
    (contDiff_bump.comp (contDiff_id.add contDiff_const)).contDiffAt.contDiffWithinAt
  have hmid : ContDiffWithinAt ℝ ∞ (fun w => bump (w + 1) * (2 + stripCoordinate (I * w)))
      (closedBall (0 : ℂ) 1 \ {-I, -1, I}) z := by
    by_cases h1 : z = 1
    · subst h1
      refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ (by
        rw [bump_eq_zero (by norm_num), zero_mul])
      have ho : {w : ℂ | 2 / 5 < ‖w + 1‖} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const (continuous_id.add continuous_const).norm).mem_nhds
          (by norm_num)
      filter_upwards [nhdsWithin_le_nhds ho] with w hw
      rw [bump_eq_zero hw.le, zero_mul]
    · have hIz : ContDiffWithinAt ℝ ∞ stripCoordinate (closedBall 0 1) (I * z) :=
        contDiffWithinAt_stripCoordinate (by simpa using hz1)
          (fun h => hzv.2.1 (mul_left_cancel₀ I_ne_zero (by rw [h]; ring)))
          (fun h => h1 (mul_left_cancel₀ I_ne_zero (by rw [h]; ring)))
      exact (hb 1).mul (contDiffWithinAt_const.add (hIz.comp z
        (contDiff_const.mul contDiff_id).contDiffAt.contDiffWithinAt
        fun w hw => by simpa using hw.1))
  have hlast : ContDiffWithinAt ℝ ∞ (fun w => bump (w - I) * (4 + stripCoordinate w))
      (closedBall (0 : ℂ) 1 \ {-I, -1, I}) z :=
    ((contDiff_bump.comp (contDiff_id.sub contDiff_const)).contDiffAt.contDiffWithinAt).mul
      (contDiffWithinAt_const.add hs)
  exact (((hb I).mul hs).add hmid).add hlast

/-- Near each vertex the parameter is the given function of its strip coordinate. -/
theorem profile_eq {z : ℂ} :
    (‖z + I‖ ≤ 1 / 5 → profile z = stripCoordinate z) ∧
      (‖z + 1‖ ≤ 1 / 5 → profile z = 2 + stripCoordinate (I * z)) ∧
      (‖z - I‖ ≤ 1 / 5 → profile z = 4 + stripCoordinate z) := by
  have d1 : (1 : ℝ) ≤ ‖(I - 1 : ℂ)‖ :=
    le_trans (by norm_num) (Complex.abs_im_le_norm (I - 1))
  have d2 : (1 : ℝ) ≤ ‖(I + I : ℂ)‖ :=
    le_trans (by norm_num) (Complex.abs_im_le_norm (I + I))
  have d3 : (1 : ℝ) ≤ ‖(1 + I : ℂ)‖ :=
    le_trans (by norm_num) (Complex.abs_im_le_norm (1 + I))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [profile]
  · rw [bump_eq_one h, bump_eq_zero (w := z + 1), bump_eq_zero (w := z - I)]
    · ring
    · have := norm_sub_le (z + I) (z - I)
      rw [show z + I - (z - I) = I + I by ring] at this
      linarith
    · have := norm_sub_le (z + I) (z + 1)
      rw [show z + I - (z + 1) = I - 1 by ring] at this
      linarith
  · rw [bump_eq_one h, bump_eq_zero (w := z + I), bump_eq_zero (w := z - I)]
    · ring
    · have := norm_sub_le (z + 1) (z - I)
      rw [show z + 1 - (z - I) = 1 + I by ring] at this
      linarith
    · have := norm_sub_le (z + I) (z + 1)
      rw [show z + I - (z + 1) = I - 1 by ring] at this
      linarith
  · rw [bump_eq_one h, bump_eq_zero (w := z + I), bump_eq_zero (w := z + 1)]
    · ring
    · have := norm_sub_le (z + 1) (z - I)
      rw [show z + 1 - (z - I) = 1 + I by ring] at this
      linarith
    · have := norm_sub_le (z + I) (z - I)
      rw [show z + I - (z - I) = I + I by ring] at this
      linarith

end ShearFamily

end FloerAnalysis
