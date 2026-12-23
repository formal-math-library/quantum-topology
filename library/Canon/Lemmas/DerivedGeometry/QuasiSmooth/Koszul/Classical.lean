import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Operators
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# Classical derived zero loci

Let `f₁, …, fₘ` be polynomials in `n` variables over a Noetherian `ℚ`-algebra `k` and let `B` be
their quotient algebra. The Jacobian matrix has a right inverse over `B` exactly when `B` is
smooth and the semifree algebra of the equations has no higher homology.

A right inverse gives both a section of `P ⧸ I² → B`, so smoothness, and derivations dual to the
equations, so acyclicity. Conversely a section gives the Jacobian identity on the classes of the
equations in `I ⧸ I²`, which are free when the cycles of degree one are boundaries.

## Main results

* `DerivedGeometry.Koszul.smooth_of_mul_eq_one`,
  `DerivedGeometry.Koszul.exists_d_eq_of_mul_eq_one`: a right inverse gives both properties.
* `DerivedGeometry.Koszul.exists_mul_eq_one`: the two properties give a right inverse.
* `DerivedGeometry.Koszul.exists_leftInverse_iff_smooth_and_exact`: the equivalence for `H₀`.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

noncomputable section

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Substituting `X + v` modulo the square of an ideal containing `v` is first order expansion. -/
theorem aeval_add_mk_sq (J : Ideal (MvPolynomial (Fin n) k)) {v : Fin n → MvPolynomial (Fin n) k}
    (hv : ∀ l, v l ∈ J) (p : MvPolynomial (Fin n) k) :
    aeval (fun l => Ideal.Quotient.mk (J ^ 2) (X l + v l)) p =
      Ideal.Quotient.mk (J ^ 2) (p + ∑ l, pderiv l p * v l) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  | add p q hp hq =>
    rw [map_add, hp, hq, ← map_add]
    refine congrArg _ ?_
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    abel
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X, ← map_mul, Ideal.Quotient.eq]
    have hsum : (∑ l, pderiv l (p * X i) * v l) =
        (∑ l, pderiv l p * v l) * X i + p * v i := by
      simp only [pderiv_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => by ring) ?_
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [pderiv_X_of_ne hl.symm]) (by simp)]
      simp
    rw [hsum, show (p + ∑ l, pderiv l p * v l) * (X i + v i) -
      (p * X i + ((∑ l, pderiv l p * v l) * X i + p * v i)) = (∑ l, pderiv l p * v l) * v i by ring,
      pow_two]
    exact Ideal.mul_mem_mul (sum_mem fun l _ => J.mul_mem_left _ (hv l)) (hv i)

variable {m : ℕ} (f : Fin m → MvPolynomial (Fin n) k) {B : Type u} [CommRing B] [Algebra k B]
  {φ : MvPolynomial (Fin n) k →ₐ[k] B}

/-- A right inverse of the Jacobian over the quotient lifts to the polynomials. -/
theorem exists_dual_matrix (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) {N : Matrix (Fin n) (Fin m) B}
    (hN : (Matrix.of fun j l => φ (pderiv l (f j))) * N = 1) :
    ∃ N' : Fin n → Fin m → MvPolynomial (Fin n) k, ∀ j i,
      (∑ l, pderiv l (f j) * N' l i) - (if j = i then 1 else 0) ∈ Ideal.span (Set.range f) := by
  refine ⟨fun l i => Function.surjInv hφ (N l i), fun j i => ?_⟩
  rw [← hker, RingHom.mem_ker, map_sub, map_sum, apply_ite φ, map_one, map_zero, sub_eq_zero,
    ← Matrix.one_apply (i := j) (j := i), ← hN, Matrix.mul_apply]
  simp [Function.surjInv_eq hφ]

/-- A right inverse of the Jacobian makes the quotient by the equations smooth. -/
theorem smooth_of_mul_eq_one (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) {N : Matrix (Fin n) (Fin m) B}
    (hN : (Matrix.of fun j l => φ (pderiv l (f j))) * N = 1) : Algebra.Smooth k B := by
  classical
  obtain ⟨N', hN'⟩ := exists_dual_matrix f hφ hker hN
  have hf : ∀ j, f j ∈ RingHom.ker φ := fun j => hker ▸ Ideal.subset_span ⟨j, rfl⟩
  let v : Fin n → MvPolynomial (Fin n) k := fun l => -∑ i, N' l i * f i
  have hv : ∀ l, v l ∈ RingHom.ker φ :=
    fun l => neg_mem (sum_mem fun i _ => Ideal.mul_mem_left _ _ (hf i))
  let ψ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k ⧸ RingHom.ker φ ^ 2 :=
    aeval fun l => Ideal.Quotient.mk _ (X l + v l)
  have hψ : RingHom.ker φ ≤ RingHom.ker ψ := by
    conv_lhs => rw [hker]
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    refine (aeval_add_mk_sq _ hv (f j)).trans (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    have h : f j + ∑ l, pderiv l (f j) * v l =
        -∑ i, ((∑ l, pderiv l (f j) * N' l i) - if j = i then 1 else 0) * f i := by
      simp only [v, mul_neg, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
      abel
    rw [h, pow_two]
    exact neg_mem (sum_mem fun i _ => Ideal.mul_mem_mul (hker ▸ hN' j i) (hf i))
  have hpres : Algebra.FormallySmooth k B := by
    refine (Algebra.FormallySmooth.iff_split_surjection φ hφ).2
      ⟨(Ideal.Quotient.liftₐ (RingHom.ker φ) ψ hψ).comp
        (Ideal.quotientKerAlgEquivOfSurjective hφ).symm.toAlgHom, AlgHom.ext fun b => ?_⟩
    obtain ⟨p, rfl⟩ := hφ b
    have hp : (Ideal.quotientKerAlgEquivOfSurjective hφ).symm (φ p) = Ideal.Quotient.mk _ p :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    show φ.kerSquareLift ((Ideal.Quotient.liftₐ (RingHom.ker φ) ψ hψ)
      ((Ideal.quotientKerAlgEquivOfSurjective hφ).symm (φ p))) = φ p
    rw [hp]
    show φ.kerSquareLift (ψ p) = φ p
    rw [show ψ p = _ from aeval_add_mk_sq _ hv p]
    refine (AlgHom.kerSquareLift_mk φ _).trans ?_
    rw [map_add, map_sum, add_eq_left]
    exact Finset.sum_eq_zero fun l _ => by rw [map_mul, RingHom.mem_ker.1 (hv l), mul_zero]
  exact ⟨hpres, Algebra.FinitePresentation.of_surjective hφ (hker ▸ ⟨Finset.univ.image f, by simp⟩)⟩

variable [Algebra ℚ k]

theorem mem_deg_zero (a : (variableAlgebra k n).obj.carrier) :
    a ∈ (variableAlgebra k n).obj.deg 0 :=
  let _ := (variableCells k n).order
  FreeExtension.induction_on
    (C := fun a => a ∈ FreeExtension.deg (groundAlgebra k) (fun _ : ULift.{u} (Fin n) => 0) 0)
    (SetLike.one_mem_graded _) (fun _ _ => add_mem)
    (fun c p hp => by
      have h := SetLike.mul_mem_graded
        (FreeExtension.monomial_mem_deg (mem_degreeZeroDeg_zero c) (e := 0) (by simp) :
          FreeExtension.monomial (groundAlgebra k) (fun _ : ULift.{u} (Fin n) => 0) 0 c ∈
            FreeExtension.deg _ _ 0) hp
      rwa [add_zero] at h)
    (fun i p hp => by
      have h := SetLike.mul_mem_graded
        (FreeExtension.gen_mem (B := groundAlgebra k) (n := fun _ : ULift.{u} (Fin n) => 0) i) hp
      simpa using h) a

/-- The algebra on the variables is the polynomial algebra. -/
theorem substitution_bijective :
    Function.Bijective (Presentation.substitution (variableCycle k n)) := by
  refine ⟨?_, fun a => ?_⟩
  · let S := ofAlgebra k (MvPolynomial (Fin n) k)
    let g : variableAlgebra k n ⟶ S :=
      CellExtension.liftCycles (ι := ULift.{u} (Fin n)) (fun _ => 0) (fun _ => 0)
        (fun _ => zero_mem _) (fun _ => map_zero (groundAlgebra k).obj.d) (fromGround S)
        (y := fun i => (X i.down : MvPolynomial (Fin n) k))
        (fun i => mem_degreeZeroDeg_zero (X i.down : MvPolynomial (Fin n) k))
        fun i => (map_zero (fromGround S).hom.toAlgHom).symm
    refine Function.LeftInverse.injective (g := g.hom.toAlgHom) fun p => ?_
    exact DFunLike.congr_fun (show g.hom.toAlgHom.comp
      (Presentation.substitution (variableCycle k n)) = AlgHom.id k _ from
        MvPolynomial.algHom_ext fun i => by
          rw [AlgHom.comp_apply, Presentation.substitution_X]
          exact CellExtension.lift_gen _ _ _ _) p
  · let _ := (variableCells k n).order
    refine FreeExtension.induction_on
      (C := fun a => ∃ p, Presentation.substitution (variableCycle k n) p = a) ⟨1, map_one _⟩
      (fun _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [map_add, hp, hq]; rfl⟩)
      (fun c _ ⟨p, hp⟩ => ⟨C c * p, ?_⟩) (fun i _ ⟨p, hp⟩ => ⟨X i.down * p, ?_⟩) a
    · rw [map_mul, hp, ← algebraMap_eq, AlgHom.commutes,
        ← (variableCells k n).incl.hom.toAlgHom.commutes c]
      rfl
    · rw [map_mul, hp, Presentation.substitution_X]
      rfl

/-- The polynomials, as the coefficients of the semifree algebra of equations. -/
def polynomialEquiv (k : Type u) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    MvPolynomial (Fin n) k ≃ₐ[k] (variableAlgebra k n).obj.carrier :=
  AlgEquiv.ofBijective _ substitution_bijective

/-- The values of the differential of the equations, as coefficients. -/
theorem equationCells_val (j : ULift.{u} (Fin m)) : (equationCells f).val j =
    FreeExtension.monomial (variableAlgebra k n) (fun _ : ULift.{u} (Fin m) => 1) 0
      (polynomialEquiv k n (f j.down)) :=
  rfl

variable [IsNoetherianRing k]

/-- With derivations dual to the equations, modulo their ideal, the semifree algebra of the
equations has no higher homology. -/
theorem exists_d_eq_of_dual
    (δ : ULift.{u} (Fin m) → Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    (hδ : ∀ i, δ i (f i.down) - 1 ∈
      Ideal.span (Set.range fun j : ULift.{u} (Fin m) => f j.down))
    (hδ' : ∀ i j, i ≠ j → δ i (f j.down) ∈
      Ideal.span (Set.range fun j : ULift.{u} (Fin m) => f j.down))
    {q : ℕ} (hq : 1 ≤ q) {z : (algebra f).obj.carrier} (hz : z ∈ (algebra f).obj.deg q)
    (hdz : (algebra f).obj.d z = 0) :
    ∃ w ∈ (algebra f).obj.deg ((q : ℤ) + 1), (algebra f).obj.d w = z :=
  @exists_deriv_eq_of_dual k _ (variableAlgebra k n) (ULift.{u} (Fin m)) (equationCells f).order
    (mem_deg_zero (k := k) (n := n)) _ _ (MvPolynomial (Fin n) k) _ _ (polynomialEquiv k n)
    (fun j => f j.down) (equationCells f).val (equationCells f).val_mem (equationCells_val f) _
    δ hδ hδ' q hq z hz hdz

/-- A right inverse of the Jacobian kills the higher homology of the semifree algebra of the
equations. -/
theorem exists_d_eq_of_mul_eq_one (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) {N : Matrix (Fin n) (Fin m) B}
    (hN : (Matrix.of fun j l => φ (pderiv l (f j))) * N = 1) {q : ℕ} (hq : 1 ≤ q)
    {z : (algebra f).obj.carrier} (hz : z ∈ (algebra f).obj.deg q)
    (hdz : (algebra f).obj.d z = 0) :
    ∃ w ∈ (algebra f).obj.deg ((q : ℤ) + 1), (algebra f).obj.d w = z := by
  classical
  obtain ⟨N', hN'⟩ := exists_dual_matrix f hφ hker hN
  have hrange : Set.range (fun j : ULift.{u} (Fin m) => f j.down) = Set.range f :=
    Equiv.ulift.surjective.range_comp f
  refine exists_d_eq_of_dual f (fun i => ∑ l, N' l i.down • pderiv l) (fun i => ?_)
    (fun i j hij => ?_) hq hz hdz
  · rw [hrange, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simpa [mul_comm (N' _ _)] using hN' i.down i.down
  · rw [hrange, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simpa [mul_comm (N' _ _), Ne.symm hij] using hN' j.down i.down

omit [IsNoetherianRing k] in
/-- If the quotient by the equations is smooth and the cycles of degree one of their semifree
algebra are boundaries, the Jacobian has a right inverse. -/
theorem exists_mul_eq_one (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) [Algebra.FormallySmooth k B]
    (hexact : ∀ z ∈ (algebra f).obj.deg 1, (algebra f).obj.d z = 0 →
      ∃ w, (algebra f).obj.d w = z) :
    ∃ N : Matrix (Fin n) (Fin m) B, (Matrix.of fun j l => φ (pderiv l (f j))) * N = 1 := by
  classical
  obtain ⟨g, hg⟩ := (Algebra.FormallySmooth.iff_split_surjection φ hφ).1 inferInstance
  choose u hu using fun l => Ideal.Quotient.mk_surjective (g (φ (X l)))
  have hv : ∀ l, u l - X l ∈ RingHom.ker φ := fun l => by
    have h : φ.kerSquareLift (g (φ (X l))) = φ (X l) := AlgHom.congr_fun hg _
    rw [← hu] at h
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (AlgHom.kerSquareLift_mk φ (u l)).symm.trans h
  choose a ha using fun l => Ideal.mem_span_range_iff_exists_fun.1 (hker.le (hv l))
  refine ⟨Matrix.of fun l i => -φ (a l i), Matrix.ext fun j i => ?_⟩
  have hsec : g.comp φ = aeval fun l => Ideal.Quotient.mk _ (X l + (u l - X l)) :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, aeval_X, add_sub_cancel, hu]
  have hfj : φ (f j) = 0 := RingHom.mem_ker.1 (hker ▸ Ideal.subset_span ⟨j, rfl⟩)
  have h0 := AlgHom.congr_fun hsec (f j)
  rw [AlgHom.comp_apply, hfj, map_zero, aeval_add_mk_sq (RingHom.ker φ.toRingHom) hv, eq_comm,
    Ideal.Quotient.eq_zero_iff_mem, pow_two] at h0
  obtain ⟨b, hb, hbsum⟩ : ∃ b : Fin m → MvPolynomial (Fin n) k,
      (∀ i, b i ∈ RingHom.ker φ) ∧ ∑ i, b i * f i = f j + ∑ l, pderiv l (f j) * (u l - X l) := by
    refine Submodule.mul_induction_on h0 (fun p hp q hq => ?_) ?_
    · obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hker.le hq)
      refine ⟨fun i => p * c i, fun i => Ideal.mul_mem_right _ _ hp, ?_⟩
      rw [← hc, Finset.mul_sum]
      simp only [mul_assoc]
    · rintro p q ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      exact ⟨b + b', fun i => add_mem (hb i) (hb' i), by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  let r : ULift.{u} (Fin m) → MvPolynomial (Fin n) k := fun i =>
    (if j = i.down then 1 else 0) + (∑ l, pderiv l (f j) * a l i.down) - b i.down
  have hr : ∑ i, r i * f i.down = 0 := by
    refine (Equiv.ulift.sum_comp fun i => ((if j = i then 1 else 0) +
      (∑ l, pderiv l (f j) * a l i) - b i) * f i).trans ?_
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul, hbsum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ha, sub_self]
  have hmem := @mem_span_of_exact k _ (variableAlgebra k n) (ULift.{u} (Fin m))
    (equationCells f).order (mem_deg_zero (k := k) (n := n)) _ _ (MvPolynomial (Fin n) k) _ _
    (polynomialEquiv k n) (fun j => f j.down) (equationCells f).val (equationCells f).val_mem
    (equationCells_val f) hexact r hr (ULift.up i)
  rw [show Set.range (fun j : ULift.{u} (Fin m) => f j.down) = Set.range f from
    Equiv.ulift.surjective.range_comp f, ← hker, RingHom.mem_ker] at hmem
  simp only [r, map_sub, map_add, apply_ite φ, map_one, map_zero, map_sum, map_mul,
    RingHom.mem_ker.1 (hb i), sub_zero] at hmem
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
  exact (eq_neg_of_add_eq_zero_left hmem).symm

/-- The transposed Jacobian of the equations over `H₀` is split injective exactly when `H₀` is
smooth and the semifree algebra of the equations has no higher homology. -/
theorem exists_leftInverse_iff_smooth_and_exact :
    (∃ s : (Fin n → (algebra f).zeroHomology) →ₗ[(algebra f).zeroHomology]
        (Fin m → (algebra f).zeroHomology),
      s ∘ₗ (Matrix.of fun j l =>
        Presentation.classMap (coordinate f) (pderiv l (f j))).vecMulLinear = LinearMap.id) ↔
      Algebra.Smooth k (algebra f).zeroHomology ∧
        ∀ q : ℕ, 1 ≤ q → ∀ z ∈ (algebra f).obj.deg q, (algebra f).obj.d z = 0 →
          ∃ w ∈ (algebra f).obj.deg ((q : ℤ) + 1), (algebra f).obj.d w = z := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    have hN : (Matrix.of fun j l => Presentation.classMap (coordinate f) (pderiv l (f j))) *
        (LinearMap.toMatrix' s).transpose = 1 := by
      refine Matrix.ext fun j i => ?_
      have h := congrFun (LinearMap.congr_fun hs (Pi.single j 1)) i
      rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul] at h
      rw [← LinearMap.toMatrix'_mulVec, LinearMap.id_apply, Pi.single_comm, Pi.single_apply] at h
      rw [Matrix.one_apply, Matrix.mul_apply, ← h, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact ⟨smooth_of_mul_eq_one f (classMap_surjective f) (ker_classMap f) hN,
      fun q hq z hz hdz => exists_d_eq_of_mul_eq_one f (classMap_surjective f) (ker_classMap f)
        hN hq hz hdz⟩
  · rintro ⟨hsm, hexact⟩
    have := hsm.formallySmooth
    obtain ⟨N, hN⟩ := exists_mul_eq_one f (classMap_surjective f) (ker_classMap f) fun z hz hdz =>
      (hexact 1 le_rfl z hz hdz).imp fun _ h => h.2
    refine ⟨N.vecMulLinear, LinearMap.ext fun c => ?_⟩
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hN, Matrix.vecMul_one, LinearMap.id_apply]

end DerivedGeometry.Koszul
