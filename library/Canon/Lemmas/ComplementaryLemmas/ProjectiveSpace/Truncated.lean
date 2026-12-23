/-
The cohomology of complex projective spaces.
-/
import Canon.AlgebraicGeometry.Variety.ComplexTopology
import Canon.FurtherTheory.StolzTeichner.ProjectiveSpace
import Canon.Lemmas.ComplementaryLemmas.ProjectiveSpace.Lines
import Canon.Lemmas.Khovanov.Equivariant.PuncturedPlane
import Canon.Lemmas.FurtherNotions.PerverseDescent.ManifoldBound
import Canon.Lemmas.SingularCohomology.SphereClass
import Mathlib.RingTheory.AdjoinRoot

/-!
# The cohomology of complex projective spaces

The cohomology ring of `ℂPᵐ` is the truncated polynomial ring `R[x]/(x^{m+1})`, for every
commutative ring `R` of coefficients.  The generator `x` is the Euler class of the tautological
line bundle.
-/

open Topology OpenCochains AlgebraicTopology
open scoped Polynomial DirectSum

noncomputable section

namespace ComplementaryLemmas.ProjectiveSpace

variable (m : ℕ)

/-- A vector with finitely many coordinates as a sequence. -/
def pad : (Fin (m + 1) → ℂ) →ₗ[ℂ] Hilbert :=
  ∑ i : Fin (m + 1), lp.lsingle 2 (i : ℕ) ∘ₗ LinearMap.proj i

/-- The coordinates of the sequence. -/
theorem pad_apply (v : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : pad m v (i : ℕ) = v i := by
  rw [pad, LinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Fin.val_ne_of_ne h.symm]
  · simp

/-- The sequence determines the vector. -/
theorem pad_injective : Function.Injective (pad m) := fun v w h =>
  funext fun i => by rw [← pad_apply m v, h, pad_apply]

/-- The vectors carry the topology of the sequences. -/
theorem isEmbedding_pad : IsEmbedding (pad m) :=
  (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (pad_injective m))).isEmbedding

/-- The inclusion of a projective space of finite dimension. -/
def inclusion : C(FurtherTheory.ProjectiveSpace m, Point) where
  toFun p := ULift.up (Projectivization.map (pad m) (pad_injective m) p)
  continuous_toFun := by
    refine (FurtherTheory.ProjectiveSpace.isOpenQuotientMap m).isQuotientMap.continuous_iff.2 ?_
    exact isOpenQuotientMap_line.continuous.comp
      (((isEmbedding_pad m).continuous.comp continuous_subtype_val).subtype_mk fun v =>
        (map_ne_zero_iff _ (pad_injective m)).2 v.2)

/-- The vectors other than zero of the tautological lines are the vectors other than zero. -/
theorem exists_homeomorph_offZero :
    Nonempty (↥(({0}ᶜ : Set (Fin (m + 1) → ℂ))) ≃ₜ ↥(offZero (inclusion m))) := by
  let f : ↥(({0}ᶜ : Set (Fin (m + 1) → ℂ))) → ↥(offZero (inclusion m)) := fun v =>
    ⟨⟨(Projectivization.mk ℂ v.1 v.2, pad m v.1), mem_vectors_line.2 ⟨1, one_smul _ _⟩⟩,
      (map_ne_zero_iff _ (pad_injective m)).2 v.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact (FurtherTheory.ProjectiveSpace.isOpenQuotientMap m).continuous
    · exact (isEmbedding_pad m).continuous.comp continuous_subtype_val
  have he : IsEmbedding f := .of_comp hf (g := fun w : ↥(offZero (inclusion m)) => w.1.1.2)
    (by fun_prop) ((isEmbedding_pad m).comp .subtypeVal)
  refine ⟨he.toHomeomorphOfSurjective fun ⟨⟨⟨p, u⟩, hu⟩, h0⟩ => ?_⟩
  obtain ⟨v, rfl⟩ := (FurtherTheory.ProjectiveSpace.isOpenQuotientMap m).surjective p
  obtain ⟨c, rfl⟩ := mem_vectors_line.1 hu
  have hc : c ≠ 0 := fun h => h0 ((congrArg (· • _) h).trans (zero_smul ℂ _))
  refine ⟨⟨c • v.1, smul_ne_zero hc v.2⟩, Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
  · exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, rfl⟩
  · exact map_smul _ _ _

variable (R : Type) [CommRing R]

/-- These vectors have cohomology in the degrees `0` and `2 m + 1` only. -/
theorem subsingleton_offZero {j : ℕ} (h0 : j ≠ 0) (hj : j ≠ 2 * m + 1) :
    Subsingleton (singularCohomologyB R ↥(offZero (inclusion m)) R j) := by
  let e : (Fin (m + 1) → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1 + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_real_of_complex]; ring)
  obtain ⟨φ⟩ := exists_homeomorph_offZero m
  obtain ⟨h⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere
    (F := EuclideanSpace ℝ (Fin (2 * m + 1 + 1)))
  let ψ : ↥(({0}ᶜ : Set (Fin (m + 1) → ℂ))) ≃ₜ
      ↥(({0}ᶜ : Set (EuclideanSpace ℝ (Fin (2 * m + 1 + 1))))) :=
    e.toHomeomorph.subtype fun v => not_congr (map_eq_zero_iff e e.injective).symm
  obtain ⟨x, b, hx⟩ := exists_isSphereClass_sphere (R := R) (2 * m + 1)
  obtain ⟨y, hy⟩ := hx.exists_of_homotopyEquiv
    (h.symm.trans (ψ.symm.trans φ).toHomotopyEquiv)
  exact hy.subsingleton h0 hj

/-- There is no cohomology above the degree `2 m + 1`. -/
theorem subsingleton_of_lt {j : ℕ} (hj : 2 * m + 1 < j) :
    Subsingleton (singularCohomologyB R (FurtherTheory.ProjectiveSpace m) R j) := by
  refine FurtherNotions.PerverseDescent.subsingleton_singularCohomologyB (n := 2 * m) (fun x => ?_) hj
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x.rep_nonzero
  let φ : OpenPartialHomeomorph (FurtherTheory.ProjectiveSpace m) (Fin m → ℂ) :=
    Projectivization.affineOpenChart m i
  let e : (Fin m → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_real_of_complex])
  exact ⟨φ.source, φ.open_source, hi,
    ⟨φ.toHomeomorphSourceTarget.trans ((Homeomorph.Set.univ _).trans e.toHomeomorph)⟩⟩

/-- The product with the Euler class of the tautological line bundle. -/
theorem gysin (n : ℕ) :
    (n ≠ 2 * m → Function.Injective fun a : singularCohomologyB R
      (FurtherTheory.ProjectiveSpace m) R n =>
        cupProductB (LinearMap.mul R R) a (euler (inclusion m) R)) ∧
    (n + 1 ≠ 2 * m → Function.Surjective fun a : singularCohomologyB R
      (FurtherTheory.ProjectiveSpace m) R n =>
        cupProductB (LinearMap.mul R R) a (euler (inclusion m) R)) := by
  obtain ⟨η, hη, he⟩ := (atlas (inclusion m)).exists_gysinData R
  have h := hasThomIso_of_thomHom hη
  rw [euler, ← he]
  refine ⟨fun hn => h.injective_cup_eulerClass (atlas (inclusion m)).zeroSection_comp_homotopic ?_,
    fun hn b => ?_⟩
  · have := subsingleton_offZero m R n.succ_ne_zero (by omega)
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩
  · have := subsingleton_offZero m R (n + 1).succ_ne_zero (by omega)
    exact (h.pullToComplement_eq_zero_iff (atlas (inclusion m)).comp_zeroSection
      (atlas (inclusion m)).zeroSection_comp_homotopic b).1 (Subsingleton.elim _ _)

/-- There is no cohomology in odd degrees and above the degree `2 m`. -/
theorem subsingleton_of_forall_ne {n : ℕ} (hn : ∀ i ≤ m, n ≠ 2 * i) :
    Subsingleton (singularCohomologyB R (FurtherTheory.ProjectiveSpace m) R n) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m + 1 < n + 2 * k := ⟨m + 1, by omega⟩
  induction k generalizing n with
  | zero => exact subsingleton_of_lt m R hk
  | succ k ih =>
    have := ih (n := n + 2) (fun i hi h => hn (i - 1) (by omega) (by omega)) (by omega)
    exact ((gysin m R n).1 (hn m le_rfl)).subsingleton

/-- The powers of the Euler class span the cohomology in even degrees up to `2 m`. -/
theorem exists_powers :
    ∃ y : ∀ i, singularCohomologyB R (FurtherTheory.ProjectiveSpace m) R (2 * i), (∀ i,
      DirectSum.of (fun n => singularCohomologyB R (FurtherTheory.ProjectiveSpace m) R n) 2
        (euler (inclusion m) R) ^ i = DirectSum.of _ (2 * i) (y i)) ∧
      ∀ i ≤ m, Function.Bijective fun r : R => r • y i := by
  have : PathConnectedSpace (FurtherTheory.ProjectiveSpace m) := by
    have : PathConnectedSpace {v : Fin (m + 1) → ℂ // v ≠ 0} :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
        (Module.one_lt_rank_of_one_lt_finrank (by simp [finrank_real_of_complex]; omega)) 0)
    have hq := FurtherTheory.ProjectiveSpace.isOpenQuotientMap m
    exact hq.surjective.pathConnectedSpace hq.continuous
  refine ⟨Nat.rec (GradedMonoid.GOne.one : singularCohomologyB R _ R 0) fun i a =>
    cupProductB (LinearMap.mul R R) a (euler (inclusion m) R), fun i => ?_, fun i hi => ?_⟩
  · induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, ih, DirectSum.of_mul_of]
      rfl
  · induction i with
    | zero => exact bijective_smul_one
    | succ i ih =>
      have h := gysin m R (2 * i)
      refine (congrArg Function.Bijective (funext fun r => ?_)).mp
        (Function.Bijective.comp ⟨h.1 (by omega), h.2 (by omega)⟩ (ih (by omega)))
      exact (cupProductB (LinearMap.mul R R)).map_smul₂ r _ _

/-- Evaluation at the Euler class is onto, and its kernel is generated by the power `m + 1`. -/
theorem surjective_aeval_and_ker :
    let φ : R[X] →ₐ[R] ⨁ n, singularCohomologyB R (FurtherTheory.ProjectiveSpace m) R n :=
      Polynomial.aeval (DirectSum.of (fun n => singularCohomologyB R
        (FurtherTheory.ProjectiveSpace m) R n) 2 (euler (inclusion m) R))
    Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {Polynomial.X ^ (m + 1)} := by
  intro φ
  obtain ⟨y, hy, hb⟩ := exists_powers m R
  have key (P : R[X]) (i : ℕ) : φ P (2 * i) = P.coeff i • y i := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, DirectSum.add_apply, hp, hq, Polynomial.coeff_add, add_smul]
    | monomial k r =>
      rw [Polynomial.aeval_monomial, hy, ← Algebra.smul_def, DirectSum.smul_apply,
        Polynomial.coeff_monomial]
      split_ifs with h
      · rw [h, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero, zero_smul]
  refine ⟨fun a => ?_, ?_⟩
  · induction a using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero φ⟩
    | add a b ha hb =>
      obtain ⟨P, rfl⟩ := ha
      obtain ⟨Q, rfl⟩ := hb
      exact ⟨P + Q, map_add φ P Q⟩
    | of n a =>
      by_cases h : ∃ i ≤ m, n = 2 * i
      · obtain ⟨i, hi, rfl⟩ := h
        obtain ⟨r, rfl⟩ := (hb i hi).2 a
        refine ⟨Polynomial.monomial i r, ?_⟩
        rw [Polynomial.aeval_monomial, hy, ← Algebra.smul_def, DirectSum.of_smul]
      · push Not at h
        have := subsingleton_of_forall_ne m R h
        exact ⟨0, by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩
  · ext P
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, Polynomial.X_pow_dvd_iff]
    refine ⟨fun h d hd => (hb d (by omega)).1 ?_, fun h => DFinsupp.ext fun n => ?_⟩
    · exact (key P d).symm.trans ((congrArg (· (2 * d)) h).trans (zero_smul R _).symm)
    · by_cases hn : ∃ i ≤ m, n = 2 * i
      · obtain ⟨i, hi, rfl⟩ := hn
        exact (key P i).trans (by rw [h i (by omega), zero_smul]; rfl)
      · push Not at hn
        exact (subsingleton_of_forall_ne m R hn).elim _ _

/-- **The cohomology ring of `ℂPᵐ`** is the truncated polynomial ring on the Euler class. -/
theorem exists_algEquiv : ∃ e : AdjoinRoot (Polynomial.X ^ (m + 1) : R[X]) ≃ₐ[R]
      ⨁ n, singularCohomologyB R (FurtherTheory.ProjectiveSpace m) R n,
    e (AdjoinRoot.root _) = DirectSum.of _ 2 (euler (inclusion m) R) := by
  obtain ⟨hs, hk⟩ := surjective_aeval_and_ker m R
  exact ⟨(Ideal.quotientEquivAlgOfEq R hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs),
    Polynomial.aeval_X _⟩

end ComplementaryLemmas.ProjectiveSpace
