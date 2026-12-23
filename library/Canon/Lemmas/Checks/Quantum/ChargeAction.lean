/-
On-site charges as unitary representations of the circle group.
-/
import Canon.Lemmas.Quantum.CommutingProjector.Charge
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# On-site `U(1)` symmetries

An on-site symmetry of a lattice system is a unitary representation of the group on the space of
every site, acting on a finite volume by the tensor products.  For the group `U(1)` it is given by
self-adjoint charges with integer eigenvalues.

* `Checks.Quantum.exists_circle_hom_iff`: the elements `q` for which `exp (i φ q)` is a unitary
  representation of the circle are the self-adjoint ones with integer spectrum.
* `Checks.Quantum.existsUnique_charge`: every continuous unitary representation has such a `q`.
* `Checks.Quantum.isChargeAction_iff`: the action of on-site charges is that of the tensor products
  of the unitary representations which they generate.
* `Checks.Quantum.commute_regionCharge_iff`: the operators of a volume that commute with its charge
  are the invariant ones.
-/

open Filter Topology MeasureTheory
open Quantum.Lattice
open scoped CStarAlgebra

namespace Checks.Quantum

section Group

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- A norm-continuous one-parameter group in a Banach algebra is `exp (t a)` for some `a`. -/
theorem exists_eq_exp_smul {u : ℝ → B} (hc : Continuous u) (h0 : u 0 = 1)
    (hadd : ∀ s t, u (s + t) = u s * u t) : ∃ a : B, ∀ t : ℝ, u t = NormedSpace.exp (t • a) := by
  set F : ℝ → B := fun t => ∫ s in (0 : ℝ)..t, u s with hF
  have hd : ∀ t, HasDerivAt F (u t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  -- for a small time the integral is invertible
  obtain ⟨h, hu⟩ : ∃ h, IsUnit (F h) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.1 (hd 0))
    rw [h0] at hslope
    have hopen : ∀ᶠ h in 𝓝[≠] (0 : ℝ), IsUnit (slope F 0 h) :=
      hslope.eventually (Units.isOpen.mem_nhds isUnit_one)
    obtain ⟨h, hh, hne⟩ := (hopen.and self_mem_nhdsWithin).exists
    refine ⟨h, ?_⟩
    have e : F h = (h - 0) • slope F 0 h := by
      rw [slope_def_module, smul_inv_smul₀ (sub_ne_zero.2 hne)]
      simp [hF]
    rw [e]
    exact (IsUnit.smul (Units.mk0 (h - 0) (sub_ne_zero.2 hne)) hh)
  obtain ⟨v, hv⟩ := hu
  have hshift : ∀ t, u t * F h = F (t + h) - F t := fun t => by
    rw [hF]
    beta_reduce
    have e := (ContinuousLinearMap.mul ℝ B (u t)).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := volume) 0 h)
    simp only [ContinuousLinearMap.mul_apply', ← hadd] at e
    rw [← e, intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_left (fun x => u x) t, add_zero]
  set a : B := (u h - 1) * ↑v⁻¹
  have hdu : ∀ t, HasDerivAt u (u t * a) t := fun t => by
    have e : u = fun t => (F (t + h) - F t) * ↑v⁻¹ := funext fun t => by
      rw [← hshift, ← hv, mul_assoc, Units.mul_inv, mul_one]
    have h1 : HasDerivAt (fun t => (F (t + h) - F t) * (↑v⁻¹ : B)) ((u (t + h) - u t) * ↑v⁻¹) t :=
      ((HasDerivAt.comp_add_const t h (hd (t + h))).sub (hd t)).mul_const _
    rw [← e] at h1
    convert h1 using 1
    rw [hadd]
    simp only [a, ← mul_assoc, mul_sub, mul_one]
  refine ⟨a, fun t => ?_⟩
  have hde : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp (-(t • a)))
      (-a * NormedSpace.exp (-(t • a))) t := fun t => by
    simpa [smul_neg] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-a) t
  have hconst : ∀ t, HasDerivAt (fun t => u t * NormedSpace.exp (-(t • a))) 0 t := fun t => by
    refine ((hdu t).mul (hde t)).congr_deriv ?_
    rw [mul_assoc, neg_mul, mul_neg, add_neg_cancel]
  have h1 : u t * NormedSpace.exp (-(t • a)) = 1 := by
    simpa [h0] using is_const_of_deriv_eq_zero (fun t => (hconst t).differentiableAt)
      (fun t => (hconst t).deriv) t 0
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  rw [← mul_one (u t), ← NormedSpace.exp_zero, ← neg_add_cancel (t • a),
    NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, ← mul_assoc, h1, one_mul]

end Group

section Circle

variable {B : Type*} [CStarAlgebra B]

/-- The velocity of `exp (i φ q)` at zero. -/
theorem hasDerivAt_exp_I_mul (q : B) :
    HasDerivAt (fun φ : ℝ => NormedSpace.exp ((Complex.I * φ) • q)) (Complex.I • q) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • q) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)
  beta_reduce
  rw [mul_comm, ← smul_smul, Complex.coe_smul]

/-- The exponentials `exp (i φ q)` determine `q`. -/
theorem eq_of_exp_I_mul_eq {q q' : B}
    (h : ∀ φ : ℝ, NormedSpace.exp ((Complex.I * φ) • q) = NormedSpace.exp ((Complex.I * φ) • q')) :
    q = q' :=
  smul_right_injective B Complex.I_ne_zero
    ((hasDerivAt_exp_I_mul q).unique ((hasDerivAt_exp_I_mul q').congr_of_eventuallyEq
      (Eventually.of_forall h)))

/-- The adjoint of `exp (i φ q)`. -/
theorem star_exp_I_mul (q : B) (φ : ℝ) :
    star (NormedSpace.exp ((Complex.I * φ) • q)) =
      NormedSpace.exp (-((Complex.I * φ) • star q)) := by
  rw [NormedSpace.star_exp, star_smul, ← neg_smul]
  congr 2
  simp [Complex.conj_ofReal]

/-- The exponentials of the multiples of `q` multiply. -/
theorem exp_I_mul_add (q : B) (s t : ℝ) :
    NormedSpace.exp ((Complex.I * ((s + t : ℝ) : ℂ)) • q) =
      NormedSpace.exp ((Complex.I * s) • q) * NormedSpace.exp ((Complex.I * t) • q) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl q).smul_left _).smul_right _), ← add_smul,
    ← mul_add, Complex.ofReal_add]

/-- `exp (i φ q)` is unitary for a self-adjoint `q`. -/
theorem exp_I_mul_mem_unitary {q : B} (hq : IsSelfAdjoint q) (φ : ℝ) :
    NormedSpace.exp ((Complex.I * φ) • q) ∈ unitary B :=
  LatticeDynamics.star_expPropagator hq φ ▸
    Unitary.star_mem (LatticeDynamics.expPropagator_mem_unitary hq φ)

/-- **Charges of the circle.** `exp (i φ q)` is a continuous unitary representation of the circle
exactly when `q` is self-adjoint with integer spectrum. -/
theorem exists_circle_hom_iff (q : B) :
    (∃ U : Circle →* unitary B, Continuous U ∧
      ∀ φ : ℝ, (U (Circle.exp φ) : B) = NormedSpace.exp ((Complex.I * φ) • q)) ↔
      IsSelfAdjoint q ∧ ∀ z ∈ spectrum ℂ q, ∃ n : ℤ, z = n := by
  constructor
  · rintro ⟨U, -, hU⟩
    refine ⟨neg_injective (eq_of_exp_I_mul_eq fun φ => ?_), fun z hz => ?_⟩
    · have h1 : star (U (Circle.exp φ) : B) = U (Circle.exp (-φ)) := by
        rw [Circle.exp_neg, map_inv]
        rfl
      rw [hU, hU, star_exp_I_mul] at h1
      simpa using h1
    · have h1 := spectrum.exp_mem_exp _ ((spectrum.smul_mem_smul_iff (r := Units.mk0
        (Complex.I * (2 * Real.pi : ℝ)) (by simp [Real.pi_ne_zero]))).2 hz)
      have h2 : NormedSpace.exp ((Complex.I * (2 * Real.pi : ℝ)) • q) = 1 := by
        rw [← hU, Circle.exp_two_pi, map_one, OneMemClass.coe_one]
      have hB : Nontrivial B := by
        by_contra hB
        rw [not_nontrivial_iff_subsingleton] at hB
        rwa [spectrum.of_subsingleton] at hz
      rw [Units.smul_mk0, h2, spectrum.one_eq, Set.mem_singleton_iff, ← Complex.exp_eq_exp_ℂ,
        Units.smul_mk0, smul_eq_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      refine ⟨n, mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne')) (hn.trans ?_)⟩
      push_cast
      ring
  · rintro ⟨hsa, hz⟩
    set f : ℝ → B := fun φ => NormedSpace.exp ((Complex.I * φ) • q) with hf
    have hper : Function.Periodic f (2 * Real.pi) := fun φ => by
      rw [hf]
      beta_reduce
      rw [exp_I_mul_add, CommutingProjector.exp_two_pi_eq_one hsa hz, mul_one]
    have hdep : ∀ {x y : ℝ}, Circle.exp x = Circle.exp y → f x = f y := fun {x y} h => by
      obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
      exact hper.int_mul m y
    let U : Circle →* unitary B := MonoidHom.mk'
      (fun z => ⟨f (Complex.arg z), exp_I_mul_mem_unitary hsa _⟩) fun z w => Subtype.ext <| by
        show f _ = f _ * f _
        rw [← exp_I_mul_add]
        exact hdep (by rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg])
    have hU : ∀ φ : ℝ, (U (Circle.exp φ) : B) = f φ := fun φ => hdep (Circle.exp_arg _)
    refine ⟨U, ?_, hU⟩
    have hq : IsQuotientMap Circle.exp :=
      isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
        Circle.exp_surjective
    rw [hq.continuous_iff, continuous_induced_rng]
    let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
    exact (NormedSpace.exp_continuous.comp (by fun_prop)).congr fun φ => (hU φ).symm

/-- **The charge of a representation.** Every continuous unitary representation of the circle is
`exp (i φ q)` for exactly one `q`. -/
theorem existsUnique_charge {U : Circle →* unitary B} (hU : Continuous U) :
    ∃! q : B, ∀ φ : ℝ, (U (Circle.exp φ) : B) = NormedSpace.exp ((Complex.I * φ) • q) := by
  obtain ⟨a, ha⟩ := exists_eq_exp_smul (u := fun φ => (U (Circle.exp φ) : B))
    (continuous_subtype_val.comp (hU.comp Circle.exp.continuous)) (by simp)
    fun s t => by rw [Circle.exp_add, map_mul]; rfl
  refine ⟨-(Complex.I • a), fun φ => ?_, fun q hq => eq_of_exp_I_mul_eq fun φ => ?_⟩
  · rw [ha, smul_neg, smul_smul, mul_right_comm, Complex.I_mul_I, neg_one_mul, neg_smul, neg_neg,
      Complex.coe_smul]
  · rw [← hq, ha, smul_neg, smul_smul, mul_right_comm, Complex.I_mul_I, neg_one_mul, neg_smul,
      neg_neg, Complex.coe_smul]

end Circle

section Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The operators of the volume with the site `j` alone are the matrices of that site. -/
noncomputable def siteEquiv (d : V → ℕ) (j : V) :
    Matrix (Fin (d j)) (Fin (d j)) ℂ ≃⋆ₐ[ℂ] VolumeOp d {j} :=
  (StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ
      (Equiv.piUnique fun x : ({j} : Finset V) => Fin (d x)).symm) fun M =>
    (Matrix.conjTranspose_reindex _ _ M).symm).trans Matrix.toEuclideanCLM

/-- The tensor product over one site. -/
theorem productOp_singleton (u : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ) (j : V) :
    productOp (fun x : ({j} : Finset V) => u x) = siteEquiv d j (u j) :=
  congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.ext fun a b =>
    Fintype.prod_unique fun x : ({j} : Finset V) => u x (a x) (b x))

/-- The unitary representations in the operators of one site come from its matrices. -/
theorem exists_matrix_hom {j : V} {W : Circle →* unitary (VolumeOp d {j})} (hW : Continuous W) :
    ∃ U : Circle →* Matrix.unitaryGroup (Fin (d j)) ℂ, Continuous U ∧
      ∀ z, siteEquiv d j (U z : Matrix (Fin (d j)) (Fin (d j)) ℂ) = W z := by
  refine ⟨MonoidHom.mk' (fun z => ⟨(siteEquiv d j).symm (W z),
    Unitary.map_mem (siteEquiv d j).symm (W z).2⟩) fun z w => Subtype.ext ?_, ?_, fun z =>
      (siteEquiv d j).apply_symm_apply _⟩
  · show (siteEquiv d j).symm _ = (siteEquiv d j).symm _ * (siteEquiv d j).symm _
    rw [← map_mul, map_mul]
    rfl
  · exact continuous_induced_rng.2 (((siteEquiv d j).symm.toAlgEquiv.toLinearMap
      ).continuous_of_finiteDimensional.comp (continuous_subtype_val.comp hW))

/-- The unitary representations in the matrices of one site as operators. -/
theorem exists_operator_hom {j : V} {U : Circle →* Matrix.unitaryGroup (Fin (d j)) ℂ}
    (hU : Continuous U) :
    ∃ W : Circle →* unitary (VolumeOp d {j}), Continuous W ∧
      ∀ z, (W z : VolumeOp d {j}) = siteEquiv d j (U z : Matrix (Fin (d j)) (Fin (d j)) ℂ) := by
  refine ⟨MonoidHom.mk' (fun z => ⟨siteEquiv d j (U z : Matrix (Fin (d j)) (Fin (d j)) ℂ),
    Unitary.map_mem (siteEquiv d j) (U z).2⟩) fun z w => Subtype.ext ?_, ?_, fun z => rfl⟩
  · show siteEquiv d j _ = siteEquiv d j _ * siteEquiv d j _
    rw [← map_mul, map_mul]
    rfl
  · exact continuous_induced_rng.2 (((siteEquiv d j).toAlgEquiv.toLinearMap
      ).continuous_of_finiteDimensional.comp (continuous_subtype_val.comp hU))

/-- If the matrices of the sites are the exponentials of their charges, the tensor product over a
volume is the exponential of the charge of the volume. -/
theorem apply_productOp_eq_exp (hι : IsQuasiLocalAlgebra d ι) {Q : ∀ j, VolumeOp d {j}}
    {u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ} {c : ℂ}
    (h : ∀ j, productOp (fun x : ({j} : Finset V) => u x) = NormedSpace.exp (c • Q j))
    (X : Finset V) :
    ι X (productOp fun x : X => u x) = NormedSpace.exp (c • regionCharge hι Q X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  induction X using Finset.induction_on with
  | empty =>
    rw [show productOp (fun x : (∅ : Finset V) => u x) = 1 from
      (congrArg productOp (funext fun x => absurd x.2 (Finset.notMem_empty _))).trans productOp_one,
      map_one, regionCharge, Finset.sum_empty, smul_zero, NormedSpace.exp_zero]
  | @insert i s hi ih =>
    rw [productOp_eq_mul (Finset.singleton_subset_iff.2 (Finset.mem_insert_self i s))
      (Finset.subset_insert i s) (Finset.disjoint_singleton_left.2 hi)
      (Finset.insert_eq i s).symm, map_mul, hι.apply_includeOp, hι.apply_includeOp, ih, h i,
      regionCharge, regionCharge, Finset.sum_insert hi, smul_add, NormedSpace.exp_add_of_commute]
    · let +nondep : NormedAlgebra ℚ (VolumeOp d {i}) := .restrictScalars ℚ ℂ _
      rw [NormedSpace.map_exp (ι {i}) (map_continuous (ι {i})), map_smul]
    · refine ((Commute.sum_right _ _ _ fun j hj => ?_).smul_left _).smul_right _
      exact hι.commute_apply (Finset.disjoint_singleton.2 fun e : i = j => hi (e ▸ hj)) _ _

/-- The conjugation by the tensor product of the exponentials of the charges is that by the
exponential of the charge of the volume. -/
theorem apply_conj_productOp (hι : IsQuasiLocalAlgebra d ι) {Q : ∀ j, VolumeOp d {j}}
    (hQ : ∀ j, IsSelfAdjoint (Q j)) {u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ} {φ : ℝ}
    (h : ∀ j, productOp (fun x : ({j} : Finset V) => u x) =
      NormedSpace.exp ((Complex.I * φ) • Q j)) (X : Finset V) (a : VolumeOp d X) :
    ι X (productOp (fun x : X => u x) * a * star (productOp fun x : X => u x)) =
      NormedSpace.exp ((Complex.I * φ) • regionCharge hι Q X) * ι X a *
        NormedSpace.exp (-((Complex.I * φ) • regionCharge hι Q X)) := by
  have hsa : IsSelfAdjoint (regionCharge hι Q X) :=
    Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A)
      fun j _ => (hQ j).map (ι {j})
  rw [map_mul, map_mul, map_star, apply_productOp_eq_exp hι h, star_exp_I_mul, hsa.star_eq]

/-- **On-site symmetries by the circle group.** The automorphisms `ρ φ` are the action of the
charges `Q j` exactly when every site carries a continuous unitary representation `U j` of the
circle with generator `Q j`, and `ρ φ` is, on the elements of a finite volume, the conjugation by
the tensor product of the unitaries of its sites. -/
theorem isChargeAction_iff (hι : IsQuasiLocalAlgebra d ι) (Q : ∀ j : V, VolumeOp d {j})
    (ρ : ℝ → (A ≃⋆ₐ[ℂ] A)) :
    IsChargeAction hι Q ρ ↔ ∃ U : ∀ j : V, Circle →* Matrix.unitaryGroup (Fin (d j)) ℂ,
      (∀ j, Continuous (U j)) ∧
      (∀ (j : V) (φ : ℝ), productOp (fun x : ({j} : Finset V) =>
        (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ)) =
          NormedSpace.exp ((Complex.I * φ) • Q j)) ∧
      ∀ (φ : ℝ) (X : Finset V) (a : VolumeOp d X), ρ φ (ι X a) =
        ι X (productOp (fun x : X => (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ)) * a *
          star (productOp fun x : X =>
            (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ))) := by
  constructor
  · intro h
    choose W hWc hW using fun j => (exists_circle_hom_iff (Q j)).2
      ⟨h.isSelfAdjoint j, h.spectrum_int j⟩
    choose U hUc hU using fun j => exists_matrix_hom (hWc j)
    have hUQ : ∀ (j : V) (φ : ℝ), productOp (fun x : ({j} : Finset V) =>
        (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ)) =
          NormedSpace.exp ((Complex.I * φ) • Q j) := fun j φ => by
      rw [productOp_singleton fun x => (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ),
        hU, hW]
    exact ⟨U, hUc, hUQ, fun φ X a => (h.apply_local φ X a).trans
      (apply_conj_productOp hι h.isSelfAdjoint
        (u := fun x => (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ))
        (fun j => hUQ j φ) X a).symm⟩
  · rintro ⟨U, hUc, hU, hρ⟩
    have hQ : ∀ j, IsSelfAdjoint (Q j) ∧ ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n := fun j => by
      obtain ⟨W, hWc, hW⟩ := exists_operator_hom (hUc j)
      refine (exists_circle_hom_iff (Q j)).1 ⟨W, hWc, fun φ => ?_⟩
      rw [hW, ← hU j φ, productOp_singleton fun x =>
        (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ)]
    refine ⟨fun j => (hQ j).1, fun j => (hQ j).2, fun s t => ?_, fun φ => ?_, fun φ X a =>
      (hρ φ X a).trans (apply_conj_productOp hι (fun j => (hQ j).1)
        (u := fun x => (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ))
        (fun j => hU j φ) X a)⟩
    · refine DFunLike.congr_fun (F := A →⋆ₐ[ℂ] A) (hι.hom_ext (f := (ρ (s + t) : A →⋆ₐ[ℂ] A))
        (g := (ρ s : A →⋆ₐ[ℂ] A).comp (ρ t : A →⋆ₐ[ℂ] A)) fun X a => ?_)
      show ρ (s + t) (ι X a) = ρ s (ρ t (ι X a))
      have hmul : productOp (fun x : X =>
          (U x (Circle.exp (s + t)) : Matrix (Fin (d x)) (Fin (d x)) ℂ)) =
          productOp (fun x : X => (U x (Circle.exp s) : Matrix (Fin (d x)) (Fin (d x)) ℂ)) *
            productOp (fun x : X => (U x (Circle.exp t) : Matrix (Fin (d x)) (Fin (d x)) ℂ)) := by
        rw [productOp_mul]
        exact congrArg productOp (funext fun x => by rw [Circle.exp_add, map_mul]; rfl)
      rw [hρ, hρ t, hρ s, hmul, star_mul]
      simp only [mul_assoc]
    · refine DFunLike.congr_fun (F := A →⋆ₐ[ℂ] A) (hι.hom_ext
        (f := (ρ (φ + 2 * Real.pi) : A →⋆ₐ[ℂ] A)) (g := (ρ φ : A →⋆ₐ[ℂ] A)) fun X a => ?_)
      show ρ (φ + 2 * Real.pi) (ι X a) = ρ φ (ι X a)
      rw [hρ, hρ, Circle.exp_add_two_pi]

/-- **The action of unitary representations.** Continuous unitary representations of the circle, one
at every site, have exactly one family of charges `Q`, and exactly one family of automorphisms is
the action of these charges. -/
theorem existsUnique_chargeAction (hι : IsQuasiLocalAlgebra d ι)
    {U : ∀ j : V, Circle →* Matrix.unitaryGroup (Fin (d j)) ℂ} (hU : ∀ j, Continuous (U j)) :
    ∃! Q : ∀ j : V, VolumeOp d {j},
      (∀ (j : V) (φ : ℝ), productOp (fun x : ({j} : Finset V) =>
        (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ)) =
          NormedSpace.exp ((Complex.I * φ) • Q j)) ∧
      ∃! ρ : ℝ → (A ≃⋆ₐ[ℂ] A), IsChargeAction hι Q ρ := by
  choose W hWc hW using fun j => exists_operator_hom (hU j)
  choose Q hQ hQ' using fun j => existsUnique_charge (hWc j)
  have hUQ : ∀ (j : V) (φ : ℝ), productOp (fun x : ({j} : Finset V) =>
      (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ)) =
        NormedSpace.exp ((Complex.I * φ) • Q j) := fun j φ => by
    rw [productOp_singleton fun x => (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ),
      ← hW, hQ]
  choose ρ hρ using fun φ : ℝ => hι.exists_siteAut fun x => U x (Circle.exp φ)
  have hρQ : IsChargeAction hι Q ρ := (isChargeAction_iff hι Q ρ).2 ⟨U, hU, hUQ, hρ⟩
  refine ⟨Q, ⟨hUQ, ρ, hρQ, fun ρ' hρ' => funext fun φ => StarAlgEquiv.ext fun a => ?_⟩,
    fun Q' hQU => funext fun j => hQ' j _ fun φ => ?_⟩
  · exact DFunLike.congr_fun (F := A →⋆ₐ[ℂ] A) (hι.hom_ext (f := (ρ' φ : A →⋆ₐ[ℂ] A))
      (g := (ρ φ : A →⋆ₐ[ℂ] A)) fun X b => (hρ'.apply_local φ X b).trans
        (hρQ.apply_local φ X b).symm) a
  · rw [hW, ← hQU.1 j φ,
      productOp_singleton fun x => (U x (Circle.exp φ) : Matrix (Fin (d x)) (Fin (d x)) ℂ)]

/-- **Invariant terms.** An operator of a volume commutes with the charge of the volume exactly when
it is invariant under the action. -/
theorem commute_regionCharge_iff {hι : IsQuasiLocalAlgebra d ι} {Q : ∀ j : V, VolumeOp d {j}}
    {ρ : ℝ → (A ≃⋆ₐ[ℂ] A)} (h : IsChargeAction hι Q ρ) {X : Finset V} (a : VolumeOp d X) :
    Commute (regionCharge hι Q X) (ι X a) ↔ ∀ φ, ρ φ (ι X a) = ι X a := by
  refine ⟨fun hc φ => (h.apply_local φ X a).trans (CommutingProjector.heisenberg_eq_self hc φ),
    fun hφ => ?_⟩
  have h1 := ((hasDerivAt_exp_I_mul (regionCharge hι Q X)).mul_const (ι X a)).mul
    (hasDerivAt_exp_I_mul (-regionCharge hι Q X))
  have h2 := h1.unique ((hasDerivAt_const (0 : ℝ) (ι X a)).congr_of_eventuallyEq
    (Eventually.of_forall fun φ => by
      show NormedSpace.exp _ * ι X a * NormedSpace.exp _ = ι X a
      rw [smul_neg]
      exact (h.apply_local φ X a).symm.trans (hφ φ)))
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, mul_one, one_mul,
    smul_neg, neg_zero, mul_neg, mul_smul_comm, smul_mul_assoc, ← sub_eq_add_neg, ← smul_sub] at h2
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right Complex.I_ne_zero).1 h2)

end Lattice

end Checks.Quantum
