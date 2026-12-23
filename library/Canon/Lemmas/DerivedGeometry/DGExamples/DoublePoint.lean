import Canon.Lemmas.DerivedGeometry.SingularSupport.SymmetricCyclic
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusClasses

/-!
# The double point of the line

For the semifree model of `ℚ[x]/(x²)` the classes of degree two form one line, which the coordinate
kills, so that the functions on the singularities are `ℚ[x, ξ]/(x², xξ)`.

* `DerivedGeometry.DGExamples.exists_degreeTwoClass_doublePoint_equiv`: the classes.
* `DerivedGeometry.DGExamples.exists_singularityRing_doublePoint_equiv`: the functions.
-/

open MvPolynomial

namespace DerivedGeometry.DGExamples

open DG

/-- The equation of the double point of the line. -/
noncomputable abbrev doublePoint (_ : Fin 1) : MvPolynomial (Fin 1) ℚ :=
  X 0 ^ 2

/-- A polynomial in one variable is its value at the origin and a multiple of the variable. -/
theorem exists_eq_C_add_mul_X (p : MvPolynomial (Fin 1) ℚ) :
    ∃ q, p = C (constantCoeff p) + q * X 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r + s, ?_⟩
    conv_lhs => rw [hr, hs]
    simp only [map_add]
    ring
  | mul_X p i _ => exact ⟨p, by simp [Subsingleton.elim i 0]⟩

/-- The cokernel of the derivative of `x²` modulo `x²` is a line, killed by the coordinate. -/
theorem exists_cokernel_derivative_equiv {H : Type*} [CommRing H]
    {π : MvPolynomial (Fin 1) ℚ →+* H} (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {X 0 ^ 2}) :
    ∃ e : ((Fin 1 → H) ⧸ Submodule.span H (Set.range fun (l _ : Fin 1) =>
        π (pderiv l (X 0 ^ 2)))) ≃+ ℚ, ∀ p ξ, e (π p • ξ) = constantCoeff p * e ξ := by
  have hle : ∀ p, π p = 0 → constantCoeff p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 (hker ▸ RingHom.mem_ker.2 hp)
    simp
  let ε : H →+* ℚ := RingHom.liftOfSurjective π hπ ⟨constantCoeff, hle⟩
  have hε : ∀ p, ε (π p) = constantCoeff p := RingHom.liftOfSurjective_comp_apply _ hπ _
  let _ : Module H ℚ := Module.compHom ℚ ε
  let φ : (Fin 1 → H) →ₗ[H] ℚ :=
    { toFun := fun a => ε (a 0)
      map_add' := fun a b => map_add ε _ _
      map_smul' := fun c a => map_mul ε _ _ }
  have hJ : Submodule.span H (Set.range fun (l _ : Fin 1) => π (pderiv l (X 0 ^ 2))) =
      LinearMap.ker φ := by
    ext a
    rw [Set.range_unique, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      change ε (c * π (pderiv 0 (X 0 ^ 2))) = 0
      rw [map_mul, hε]
      simp
    · intro ha
      obtain ⟨p, hp⟩ := hπ (a 0)
      have h0 : constantCoeff p = 0 := (hε p).symm.trans ((congrArg ε hp).trans ha)
      obtain ⟨q, hq⟩ := exists_eq_C_add_mul_X p
      refine ⟨π (C (1 / 2) * q), funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, ← hp, hq, h0, map_zero, zero_add]
      change π _ * π _ = _
      rw [← map_mul]
      refine congrArg π ?_
      have h2 : (C (1 / 2) * 2 : MvPolynomial (Fin 1) ℚ) = 1 := by
        rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 1) ℚ) 2, ← map_mul]
        norm_num
      simp only [Derivation.leibniz_pow, pderiv_X_self, Fin.default_eq_zero]
      linear_combination (q * X 0) * h2
  have hφ : Function.Surjective φ := fun q => ⟨fun _ => π (C q), (hε _).trans (constantCoeff_C _ q)⟩
  refine ⟨((Submodule.quotEquivOfEq _ _ hJ).trans
    (φ.quotKerEquivOfSurjective hφ)).toAddEquiv, fun p ξ => ?_⟩
  refine (map_smul ((Submodule.quotEquivOfEq _ _ hJ).trans
    (φ.quotKerEquivOfSurjective hφ)) _ ξ).trans ?_
  change ε (π p) * _ = _
  rw [hε]
  rfl

/-- The functions on the double point are the polynomials modulo `x²`. -/
theorem classMap_doublePoint :
    Function.Surjective (Presentation.classMap (Koszul.coordinate doublePoint)) ∧
      RingHom.ker (Presentation.classMap (Koszul.coordinate doublePoint)).toRingHom =
        Ideal.span {X 0 ^ 2} :=
  ⟨Koszul.classMap_surjective doublePoint,
    (Koszul.ker_classMap doublePoint).trans (congrArg _ (Set.range_unique (f := doublePoint)))⟩

/-- **The double point** has one class of degree two up to rational multiples, and the coordinate
kills it. -/
theorem exists_degreeTwoClass_doublePoint_equiv :
    ∃ e : DegreeTwoClass (Koszul.algebra doublePoint) ≃+ ℚ, ∀ p ξ,
      e (Presentation.classMap (Koszul.coordinate doublePoint) p • ξ) =
        constantCoeff p * e ξ := by
  obtain ⟨e⟩ := exists_degreeTwoClass_equiv_jacobian doublePoint
  obtain ⟨e', he'⟩ := exists_cokernel_derivative_equiv
    (π := (Presentation.classMap (Koszul.coordinate doublePoint)).toRingHom)
    classMap_doublePoint.1 classMap_doublePoint.2
  exact ⟨e.symm.toAddEquiv.trans e', fun p ξ =>
    (congrArg e' (map_smul e.symm _ ξ)).trans (he' p _)⟩

/-- **The functions on the singularities of the double point** are the polynomials in one class of
degree two over the functions `ℚ[x]/(x²)`, modulo its product with the coordinate. -/
theorem exists_singularityRing_doublePoint_equiv :
    ∃ (ξ : DegreeTwoClass (Koszul.algebra doublePoint))
      (e : SingularityRing (Koszul.algebra doublePoint)
        ≃ₐ[(Koszul.algebra doublePoint).zeroHomology]
          Polynomial (Koszul.algebra doublePoint).zeroHomology ⧸ Ideal.span
            {Polynomial.C (Presentation.classMap (Koszul.coordinate doublePoint) (X 0)) *
              Polynomial.X}),
      e (SymmetricAlgebra.ι _ _ ξ) = Ideal.Quotient.mk _ Polynomial.X := by
  obtain ⟨w, hw⟩ := exists_degreeTwoClass_doublePoint_equiv
  have hξ : Submodule.span (Koszul.algebra doublePoint).zeroHomology {w.symm 1} = ⊤ := by
    refine eq_top_iff.2 fun η _ => Submodule.mem_span_singleton.2
      ⟨Presentation.classMap (Koszul.coordinate doublePoint) (C (w η)), w.injective ?_⟩
    rw [hw, w.apply_symm_apply, constantCoeff_C, mul_one]
  obtain ⟨e, he⟩ := SymmetricAlgebra.exists_equiv_of_span_singleton hξ
  have hI : Ideal.span {f | ∃ a : (Koszul.algebra doublePoint).zeroHomology,
        a • w.symm 1 = 0 ∧ Polynomial.C a * Polynomial.X = f} =
      Ideal.span {Polynomial.C (Presentation.classMap (Koszul.coordinate doublePoint) (X 0)) *
        Polynomial.X} := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨p, rfl⟩ := classMap_doublePoint.1 a
      have hp : constantCoeff p = 0 := by
        simpa [hw] using congrArg w ha
      obtain ⟨q, hq⟩ := exists_eq_C_add_mul_X p
      rw [hq, hp, map_zero, zero_add, map_mul, map_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rintro _ rfl
      exact Ideal.subset_span
        ⟨_, w.injective (by rw [hw, constantCoeff_X, zero_mul, map_zero]), rfl⟩
  refine ⟨w.symm 1, e.trans (Ideal.quotientEquivAlgOfEq _ hI), ?_⟩
  exact (congrArg (Ideal.quotientEquivAlgOfEq _ hI) he).trans (Ideal.quotientEquivAlgOfEq_mk ..)

end DerivedGeometry.DGExamples
