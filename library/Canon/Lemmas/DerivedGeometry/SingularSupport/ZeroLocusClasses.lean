import Canon.DerivedGeometry.DG.SingularityRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Finite
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Construction
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Coordinates
import Canon.Lemmas.DerivedGeometry.SingularSupport.SymmetricGenerators

/-!
# The classes of degree two of a derived zero locus

For equations in affine space the classes of degree two of the Koszul algebra are the cokernel of
the Jacobian matrix.

* `DerivedGeometry.DG.isPerfectOfTorAmplitude_koszul`: the differentials of the Koszul algebra.
* `DerivedGeometry.DG.zeroLocusEval f a ha`: evaluation at a common zero.
* `DerivedGeometry.DG.exists_degreeTwoClass_equiv_jacobian`: the cokernel.
* `DerivedGeometry.DG.isNoetherianRing_singularityRing_koszul`: the functions on the singularities
  form a Noetherian ring.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- A derivation of a polynomial ring is determined by its values at the variables. -/
theorem derivation_eq_sum (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    (p : MvPolynomial (Fin n) k) : D p = ∑ l, D (X l) * pderiv l p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [derivation_C]
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, hp, pderiv_X, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

variable [Algebra ℚ k] (f : Fin m → MvPolynomial (Fin n) k)

/-- The Koszul algebra is semifree. -/
theorem isSemifree_koszul : IsSemifree (Koszul.algebra f) :=
  (Koszul.equationCells f).isSemifree_total
    ((Koszul.variableCells k n).isSemifree_total (isSemifree_groundAlgebra k))

instance : Fact (IsSemifree (Koszul.algebra f)) :=
  ⟨isSemifree_koszul f⟩

/-- The differentials of the Koszul algebra are perfect with generators of degrees `0` and `1`. -/
theorem isPerfectOfTorAmplitude_koszul :
    (differentials (Koszul.algebra f)).IsPerfectOfTorAmplitude 0 1 := by
  have : Finite (Koszul.generators f).Index :=
    Finite.of_surjective (Sum.elim (Koszul.varIndex f) (Koszul.eqIndex f)) fun i =>
      (Koszul.index_cases f i).elim (fun ⟨l, h⟩ => ⟨.inl l, h.symm⟩) fun ⟨j, h⟩ => ⟨.inr j, h.symm⟩
  refine (Koszul.generators f).isPerfectOfTorAmplitude_differentials fun i => ?_
  obtain ⟨l, rfl⟩ | ⟨j, rfl⟩ := Koszul.index_cases f i
  · simp [Koszul.degree_varIndex]
  · simp [Koszul.degree_eqIndex]

section Points

variable {K : Type u} [CommRing K] [Algebra k K]

/-- Evaluation of the functions on the zero locus at a point of it. -/
noncomputable def zeroLocusEval (a : Fin n → K) (ha : ∀ j, aeval a (f j) = 0) :
    (Koszul.algebra f).zeroHomology →+* K :=
  RingHom.liftOfSurjective (Presentation.classMap (Koszul.coordinate f)).toRingHom
    (Koszul.classMap_surjective f) ⟨(aeval a : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom, by
      refine (Koszul.ker_classMap f).trans_le (Ideal.span_le.2 ?_)
      rintro _ ⟨j, rfl⟩
      exact ha j⟩

theorem zeroLocusEval_classMap (a : Fin n → K) (ha : ∀ j, aeval a (f j) = 0)
    (p : MvPolynomial (Fin n) k) :
    zeroLocusEval f a ha (Presentation.classMap (Koszul.coordinate f) p) = aeval a p :=
  RingHom.liftOfSurjective_comp_apply _ (Koszul.classMap_surjective f) _ p

/-- Every point of the zero locus is a common zero. -/
theorem exists_eq_zeroLocusEval (ev : (Koszul.algebra f).zeroHomology →+* K)
    (hev : ev.comp (algebraMap k _) = algebraMap k K) :
    ∃ ha, ev =
      zeroLocusEval f (fun i => ev (Presentation.classMap (Koszul.coordinate f) (X i))) ha := by
  let φ : (Koszul.algebra f).zeroHomology →ₐ[k] K := { ev with commutes' := RingHom.congr_fun hev }
  let a (i : Fin n) : K := ev (Presentation.classMap (Koszul.coordinate f) (X i))
  have h (p) : ev (Presentation.classMap (Koszul.coordinate f) p) = aeval a p :=
    DFunLike.congr_fun (MvPolynomial.algHom_ext (f := φ.comp (Presentation.classMap _))
      fun i => (aeval_X a i).symm) p
  refine ⟨fun j => (h (f j)).symm.trans ((congrArg ev ?_).trans (map_zero ev)),
    RingHom.ext fun r => ?_⟩
  · exact (Koszul.ker_classMap f).ge (Ideal.subset_span ⟨j, rfl⟩)
  · obtain ⟨p, rfl⟩ := Koszul.classMap_surjective f r
    rw [zeroLocusEval_classMap, h]

end Points

variable [IsNoetherianRing k]

/-- **The classes of degree two of a derived zero locus** in affine space are the cokernel of the
Jacobian matrix of its equations. -/
theorem exists_degreeTwoClass_equiv_jacobian :
    Nonempty (((Fin m → (Koszul.algebra f).zeroHomology) ⧸
        Submodule.span (Koszul.algebra f).zeroHomology (Set.range fun l j =>
          Presentation.classMap (Koszul.coordinate f) (pderiv l (f j))))
      ≃ₗ[(Koszul.algebra f).zeroHomology] DegreeTwoClass (Koszul.algebra f)) := by
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  obtain ⟨P⟩ := Koszul.nonempty_derivedFibrePresentation f ⟨Koszul.algebra f, isSemifree_koszul f⟩
    (𝟙 (Koszul.algebra f)) (fun i b hb hdb a ha h => ⟨a, ha, h.symm⟩)
    (fun i a ha hda => ⟨a, ha, hda, 0, zero_mem _, by simp; rfl⟩)
  obtain ⟨c, -, hc, hker⟩ := P.exists_coordinateClasses
  refine ⟨(Submodule.quotEquivOfEq _ _ (Eq.trans ?_ hker.symm)).trans
    (LinearMap.quotKerEquivOfSurjective _ hc)⟩
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨pderiv l, rfl⟩
  · rintro _ ⟨D, rfl⟩
    have h : (fun i => Presentation.classMap (fun l => zeroCyclesMap (𝟙 (Koszul.algebra f))
          (Koszul.coordinate f l)) (D (f i))) =
        ∑ l, Presentation.classMap (Koszul.coordinate f) (D (X l)) • fun j =>
          Presentation.classMap (Koszul.coordinate f) (pderiv l (f j)) := funext fun i => by
      rw [Finset.sum_apply, derivation_eq_sum D (f i), map_sum]
      exact Finset.sum_congr rfl fun l _ => map_mul _ _ _
    exact (congrArg (· ∈ Submodule.span _ _) h).mpr
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

/-- The functions on the singularities of a derived zero locus form a Noetherian ring. -/
theorem isNoetherianRing_singularityRing_koszul :
    IsNoetherianRing (SingularityRing (Koszul.algebra f)) := by
  have : IsNoetherianRing (Koszul.algebra f).zeroHomology := isNoetherianRing_of_surjective _ _
    (Presentation.classMap (Koszul.coordinate f)).toRingHom (Koszul.classMap_surjective f)
  obtain ⟨e⟩ := exists_degreeTwoClass_equiv_jacobian f
  have : Module.Finite (Koszul.algebra f).zeroHomology (DegreeTwoClass (Koszul.algebra f)) :=
    Module.Finite.equiv e
  exact SymmetricAlgebra.isNoetherianRing_of_finite

end DerivedGeometry.DG
