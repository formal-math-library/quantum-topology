import Canon.Lemmas.DerivedGeometry.EtaleLift.KoszulRegular
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Square presentations of étale algebras and their lifts

An étale algebra has a presentation with as many relations as variables and invertible Jacobian
determinant, and conversely such a quotient is étale, so flat, and is resolved by its Koszul
complex.  Along a surjection of rings such a presentation lifts: one more variable inverts the
Jacobian of lifted relations.

## Main results

* `exists_square_presentation`: presentations of étale algebras.
* `etale_of_square_presentation`: the converse.
* `exists_etale_lift`: lifts of étale algebras along surjections.
* `koszul_exact_of_square_presentation`: the Koszul complex of such a presentation is exact.
-/

open MvPolynomial

namespace DerivedGeometry

universe u

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] {n : ℕ}

/-- The Jacobian matrix of `n` polynomials in `n` variables, evaluated in an algebra. -/
noncomputable def squareJacobian (f : Fin n → MvPolynomial (Fin n) R)
    (φ : MvPolynomial (Fin n) R →ₐ[R] T) : Matrix (Fin n) (Fin n) T :=
  Matrix.of fun i j => φ (pderiv j (f i))

/-- The derivative of a polynomial in the other variables by the last variable vanishes. -/
theorem pderiv_last_rename_castSucc (p : MvPolynomial (Fin n) R) :
    pderiv (Fin.last n) (rename Fin.castSucc p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, pderiv_X_of_ne (Fin.castSucc_lt_last i).ne]

/-- An étale algebra has as many relations as variables, with invertible Jacobian. -/
theorem exists_square_presentation [Algebra.Etale R T] :
    ∃ (n : ℕ) (f : Fin n → MvPolynomial (Fin n) R) (φ : MvPolynomial (Fin n) R →ₐ[R] T),
      Function.Surjective φ ∧ RingHom.ker φ = Ideal.span (Set.range f) ∧
        IsUnit (squareJacobian f φ).det := by
  obtain ⟨ι, σ, _, _, P, hP⟩ :=
    (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 ‹_›).out
  have hcard : Nat.card ι = Nat.card σ :=
    le_antisymm (Nat.sub_eq_zero_iff_le.1 hP) P.card_relations_le_card_vars_of_isFinite
  have hbij : Function.Bijective P.map :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨P.map_inj, hcard.symm⟩
  let e : Fin (Nat.card σ) ≃ σ := (Finite.equivFin σ).symm
  let Q := P.reindex (e.trans (Equiv.ofBijective _ hbij)) e
  have hmap : Q.map = id := funext fun i => by
    simp [Q, Algebra.SubmersivePresentation.reindex, Algebra.PreSubmersivePresentation.reindex]
  refine ⟨_, Q.relation, aeval Q.val, fun t => ⟨Q.σ t, Q.aeval_val_σ t⟩, ?_, ?_⟩
  · exact Q.ker_eq_ker_aeval_val.symm.trans Q.span_range_relation_eq_ker.symm
  · have h := Q.jacobian_isUnit
    rw [Q.jacobian_eq_jacobiMatrix_det, Algebra.Generators.algebraMap_apply,
      ← Matrix.det_transpose, AlgHom.map_det] at h
    convert h using 3
    ext i j
    simp [squareJacobian, Q.jacobiMatrix_apply, hmap]

/-- A quotient by as many relations as variables with invertible Jacobian is étale. -/
theorem etale_of_square_presentation {f : Fin n → MvPolynomial (Fin n) R}
    {φ : MvPolynomial (Fin n) R →ₐ[R] T} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (hjac : IsUnit (squareJacobian f φ).det) :
    Algebra.Etale R T := by
  let P : Algebra.PreSubmersivePresentation R
      (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f)) (Fin n) (Fin n) :=
    Algebra.PreSubmersivePresentation.naive id Function.injective_id
      (Function.surjInv Ideal.Quotient.mk_surjective) (Function.surjInv_eq _)
  let e₀ : (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f)) ≃ₐ[R] T :=
    (Ideal.quotientEquivAlgOfEq R hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)
  have he : ∀ p : MvPolynomial (Fin n) R, e₀ (Ideal.Quotient.mk _ p) = φ p := fun p => rfl
  have hu : IsUnit (P.ofAlgEquiv e₀).jacobian := by
    rw [P.jacobian_ofAlgEquiv e₀, P.jacobian_eq_jacobiMatrix_det, ← Matrix.det_transpose]
    show IsUnit (e₀ (Ideal.Quotient.mk _ P.jacobiMatrix.transpose.det))
    rw [he, AlgHom.map_det]
    convert hjac using 3
    ext i j
    simp [squareJacobian, P, Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
  have := (Algebra.SubmersivePresentation.mk (P.ofAlgEquiv e₀) hu).isStandardSmoothOfRelativeDimension
    (n := 0) (by simp [Algebra.Presentation.dimension])
  infer_instance

/-- The Koszul complex of a square presentation with invertible Jacobian is exact. -/
theorem koszul_exact_of_square_presentation {f : Fin n → MvPolynomial (Fin n) R}
    {φ : MvPolynomial (Fin n) R →ₐ[R] T} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (hjac : IsUnit (squareJacobian f φ).det)
    {η : Finset (Fin n) → MvPolynomial (Fin n) R} (hη : koszulDifferential f η = 0)
    (hη₀ : η ∅ ∈ Ideal.span (Set.range f)) :
    η ∈ LinearMap.range (koszulDifferential f) :=
  haveI := etale_of_square_presentation hφ hker hjac
  koszul_exact_of_isUnit_jacobian f φ hφ hker hjac η hη hη₀

/-- Étale algebras lift along a surjection of rings, by a square presentation: the relations of
the lift map to relations of the given algebra. -/
theorem exists_etale_lift {R₀ T₀ : Type u} [CommRing R₀] [CommRing T₀] [Algebra R₀ T₀]
    [Algebra.Etale R₀ T₀] (π : R →+* R₀) (hπ : Function.Surjective π) :
    ∃ (n : ℕ) (F : Fin n → MvPolynomial (Fin n) R)
      (φ₀ : MvPolynomial (Fin n) R₀ →ₐ[R₀] T₀),
      Function.Surjective φ₀ ∧
        RingHom.ker φ₀ = Ideal.span (Set.range fun i => MvPolynomial.map π (F i)) ∧
        IsUnit (squareJacobian (fun i => MvPolynomial.map π (F i)) φ₀).det ∧
        IsUnit (squareJacobian F (Ideal.Quotient.mkₐ R (Ideal.span (Set.range F)))).det := by
  obtain ⟨n, f, φ, hφ, hker, hu⟩ := exists_square_presentation (R := R₀) (T := T₀)
  choose g hg using fun i => MvPolynomial.map_surjective π hπ (f i)
  -- The Jacobian of the lifts, inverted by one more variable.
  let J : MvPolynomial (Fin n) R := (Matrix.of fun i j => pderiv j (g i)).det
  let F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R :=
    Fin.lastCases (X (Fin.last n) * rename Fin.castSucc J - 1)
      fun i => rename Fin.castSucc (g i)
  let φ₁ : MvPolynomial (Fin (n + 1)) R₀ →ₐ[R₀] T₀ :=
    aeval (Fin.lastCases (↑hu.unit⁻¹) fun i => φ (X i))
  have hφ₁ : ∀ p, φ₁ (rename Fin.castSucc p) = φ p := fun p => by
    rw [← AlgHom.comp_apply]
    exact congrArg (fun ψ : MvPolynomial (Fin n) R₀ →ₐ[R₀] T₀ => ψ p)
      (MvPolynomial.algHom_ext fun i => by simp [φ₁])
  have hJ : φ (MvPolynomial.map π J) = (squareJacobian f φ).det := by
    rw [show φ (MvPolynomial.map π J) = ((φ : _ →+* T₀).comp (MvPolynomial.map π)) J from rfl,
      RingHom.map_det]
    congr 1
    ext i j
    simp [squareJacobian, ← hg, pderiv_map]
  -- The Jacobian matrix of `F` is block triangular, with determinant `J²`.
  have hblock : ∀ {A : Type u} [CommRing A] (ψ : MvPolynomial (Fin (n + 1)) R →+* A),
      ψ (X (Fin.last n) * rename Fin.castSucc J - 1) = 0 →
        IsUnit (Matrix.of fun i j => ψ (pderiv j (F i))).det := by
    intro A _ ψ hψ
    have hunit : IsUnit (ψ (rename Fin.castSucc J)) :=
      .of_mul_eq_one_right _ (sub_eq_zero.1 (by simpa [map_sub, map_mul] using hψ))
    rw [Matrix.det_succ_column _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · refine IsUnit.mul (IsUnit.mul (IsUnit.pow _ isUnit_one.neg) ?_) ?_
      · simpa [F, pderiv_last_rename_castSucc] using hunit
      · convert hunit
        rw [show ψ (rename Fin.castSucc J) = (ψ.comp (rename Fin.castSucc).toRingHom) J from rfl,
          RingHom.map_det]
        congr 1
        ext i j
        simp [F, pderiv_rename (Fin.castSucc_injective n)]
    · intro b _ hb
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      simp [F, pderiv_last_rename_castSucc]
    · simp
  refine ⟨n + 1, F, φ₁, fun t => ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := hφ t
    exact ⟨rename Fin.castSucc p, hφ₁ p⟩
  · have hmap : (fun i => MvPolynomial.map π (F i)) =
        Fin.lastCases (X (Fin.last n) * rename Fin.castSucc (MvPolynomial.map π J) - 1)
          fun i => rename Fin.castSucc (f i) := funext fun i => by
      cases i using Fin.lastCases <;> simp [F, map_rename, hg]
    rw [hmap]
    set I := Ideal.span (Set.range (Fin.lastCases (motive := fun _ => MvPolynomial (Fin (n + 1)) R₀)
      (X (Fin.last n) * rename Fin.castSucc (MvPolynomial.map π J) - 1)
      fun i => rename Fin.castSucc (f i))) with hI
    have hle : I ≤ RingHom.ker φ₁ := Ideal.span_le.2 <| by
      rintro _ ⟨i, rfl⟩
      cases i using Fin.lastCases with
      | last => simp [φ₁, hJ, hφ₁]
      | cast i =>
        simp only [Fin.lastCases_castSucc, SetLike.mem_coe, RingHom.mem_ker, hφ₁]
        exact RingHom.mem_ker.1 (hker ▸ Ideal.subset_span ⟨i, rfl⟩)
    -- Modulo `I` the map factors through the given presentation.
    have hker' : ∀ p, φ p = 0 → rename Fin.castSucc p ∈ I := by
      intro p hp
      have : p ∈ Ideal.span (Set.range f) := hker ▸ RingHom.mem_ker.2 hp
      have := Ideal.mem_map_of_mem (rename (R := R₀) (Fin.castSucc (n := n))) this
      rw [Ideal.map_span, ← Set.range_comp] at this
      refine Ideal.span_le.2 ?_ this
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i.castSucc, by simp⟩
    obtain ⟨v, hv⟩ := hφ ↑hu.unit⁻¹
    have hX : X (Fin.last n) - rename Fin.castSucc v ∈ I := by
      have h₁ : X (Fin.last n) * rename Fin.castSucc (MvPolynomial.map π J) - 1 ∈ I :=
        Ideal.subset_span ⟨Fin.last n, by simp⟩
      have h₂ := hker' (v * MvPolynomial.map π J - 1)
        (by rw [map_sub, map_mul, map_one, hv, hJ, IsUnit.val_inv_mul, sub_self])
      rw [map_sub, map_mul, map_one] at h₂
      have := sub_mem (I.mul_mem_left (rename Fin.castSucc v) h₁) (I.mul_mem_left (X (Fin.last n)) h₂)
      convert this using 1
      ring
    refine le_antisymm (fun p hp => ?_) hle
    have key : ∀ p : MvPolynomial (Fin (n + 1)) R₀, ∃ q, p - rename Fin.castSucc q ∈ I := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨C a, by simp⟩
      | add p q hp hq =>
        obtain ⟨a, ha⟩ := hp
        obtain ⟨b, hb⟩ := hq
        exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact add_mem ha hb⟩
      | mul_X p i hp =>
        obtain ⟨a, ha⟩ := hp
        cases i using Fin.lastCases with
        | cast i =>
          refine ⟨a * X i, ?_⟩
          rw [map_mul, rename_X, ← sub_mul]
          exact I.mul_mem_right _ ha
        | last =>
          refine ⟨a * v, ?_⟩
          rw [map_mul]
          have := add_mem (I.mul_mem_right (X (Fin.last n)) ha)
            (I.mul_mem_left (rename Fin.castSucc a) hX)
          convert this using 1
          ring
    obtain ⟨q, hq⟩ := key p
    have : φ q = 0 := by
      have := RingHom.mem_ker.1 (hle hq)
      rw [map_sub, RingHom.mem_ker.1 hp, hφ₁, zero_sub, neg_eq_zero] at this
      exact this
    simpa using add_mem hq (hker' q this)
  · have := hblock ((φ₁ : _ →+* T₀).comp (MvPolynomial.map π))
      (by simp [map_rename, hφ₁, hJ, φ₁])
    simpa [squareJacobian, pderiv_map] using this
  · exact hblock (Ideal.Quotient.mk _) (Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨Fin.last n, by simp [F]⟩))

end DerivedGeometry
