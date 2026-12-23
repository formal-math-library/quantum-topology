/-
Tests for local systems with a regular singularity and unipotent monodromy.
-/
import Canon.AlgebraicGeometry.LocalSystem.UnipotentMonodromy
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Canon.Lemmas.CharacterStack.LieForms
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for local systems at a point of a curve

* the projective line with its point at infinity is an example of a curve with a point; no
  function on the punctured curve is a coordinate at the point, and some function has an odd
  order of zero or pole there;
* the form of a connection in a trivialisation is unique, and changing the trivialisation by
  `g` changes it by the gauge transformation of `g⁻¹`;
* the connection `d + ξ db` on a trivial bundle; for `b` constant it is regular singular with
  unipotent monodromy, and on the projective line `d + dX` for `𝔾ₘ` is not;
* the condition is invariant under isomorphisms;
* the translation by `-b` carries `d + db` for `𝔾ₐ` to the trivial system, so `d + dX` is a
  member although its standard form has a double pole;
* nilpotent elements of the Lie algebras of `𝔾ₐ` and `𝔾ₘ`.
-/

noncomputable section

namespace CurveAtPoint.Tests

open scoped LaurentSeries TensorProduct
open WithConv

open AffineGroup LieForms

section Contract

variable {k S P H : Type} [CommRing k] [CommRing S] [Algebra k S] [CommRing P] [Algebra k P]
  [CommRing H] [HopfAlgebra k H] (coact : P →ₐ[k] P ⊗[k] H)

/-- `x ↦ ∑ q x₀ * A x₁`. -/
def star (q : P →ₗ[k] S) (A : WithConv (H →ₗ[k] S)) : P →ₗ[k] S :=
  LinearMap.mul' k S ∘ₗ TensorProduct.map q A.ofConv ∘ₗ coact.toLinearMap

theorem contract_eq_star (p : P →ₐ[k] S) (φ : lieForms k H S) :
    contract coact p φ = star coact p.toLinearMap (toConv φ.1) :=
  rfl

theorem star_add (q : P →ₗ[k] S) (A B : WithConv (H →ₗ[k] S)) :
    star coact q (A + B) = star coact q A + star coact q B := by
  ext x
  change LinearMap.mul' k S (TensorProduct.map q (A.ofConv + B.ofConv) (coact x)) = _
  rw [TensorProduct.map_add_right]
  simp [star]

theorem star_neg (q : P →ₗ[k] S) (A : WithConv (H →ₗ[k] S)) :
    star coact q (-A) = -star coact q A := by
  have h := star_add coact q A (-A)
  rw [add_neg_cancel] at h
  have h0 : star coact q (0 : WithConv (H →ₗ[k] S)) = 0 := by
    ext x
    simp [star]
  rw [h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem star_star (hassoc : ∀ b : P,
      TensorProduct.assoc k P H H (coact.toLinearMap.rTensor H (coact b)) =
        (Coalgebra.comul (R := k) (A := H)).lTensor P (coact b))
    (q : P →ₗ[k] S) (A B : WithConv (H →ₗ[k] S)) :
    star coact (star coact q A) B = star coact q (A * B) := by
  ext x
  let T : P ⊗[k] (H ⊗[k] H) →ₗ[k] S :=
    LinearMap.mul' k S ∘ₗ
      TensorProduct.map q (LinearMap.mul' k S ∘ₗ TensorProduct.map A.ofConv B.ofConv)
  have h₁ : ∀ z : P ⊗[k] H, LinearMap.mul' k S (TensorProduct.map q (A * B).ofConv z) =
      T ((Coalgebra.comul (R := k) (A := H)).lTensor P z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul y h => simp [T]
    | add u v hu hv => simp only [map_add, hu, hv]
  have h₂ : ∀ z : P ⊗[k] H,
      LinearMap.mul' k S (TensorProduct.map (star coact q A) B.ofConv z) =
        T (TensorProduct.assoc k P H H (coact.toLinearMap.rTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul y h =>
      simp only [star, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
      generalize coact y = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [T, mul_assoc]
      | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
    | add u v hu hv => simp only [map_add, hu, hv]
  change LinearMap.mul' k S (TensorProduct.map (star coact q A) B.ofConv (coact x)) =
    LinearMap.mul' k S (TensorProduct.map q (A * B).ofConv (coact x))
  rw [h₁, h₂, hassoc]

theorem derivation_star (D : Derivation k S S) (q : P →ₗ[k] S) (A : WithConv (H →ₗ[k] S)) :
    (D : S →ₗ[k] S) ∘ₗ star coact q A =
      star coact ((D : S →ₗ[k] S) ∘ₗ q) A +
        star coact q (toConv ((D : S →ₗ[k] S) ∘ₗ A.ofConv)) := by
  ext x
  simp only [star, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    Derivation.coeFn_coe, AlgHom.toLinearMap_apply]
  generalize coact x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.coe_comp,
      Function.comp_apply, Derivation.coeFn_coe, D.leibniz, smul_eq_mul]
    ring
  | add u v hu hv => simp only [map_add, hu, hv]; abel

theorem star_comp (L : P →ₗ[k] P) (hL : ∀ x, coact (L x) = L.rTensor H (coact x))
    (q : P →ₗ[k] S) (A : WithConv (H →ₗ[k] S)) :
    star coact (q ∘ₗ L) A = star coact q A ∘ₗ L := by
  ext x
  simp only [star, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hL]
  generalize coact x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v hu hv => simp only [map_add, hu, hv]

theorem star_mulLeft (f : S) (q : P →ₗ[k] S) (A : WithConv (H →ₗ[k] S)) (x : P) :
    star coact (LinearMap.mulLeft k f ∘ₗ q) A x = f * star coact q A x := by
  simp only [star, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  generalize coact x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_assoc]
  | add u v hu hv => simp only [map_add, hu, hv, mul_add]

theorem star_sub_left (q q' : P →ₗ[k] S) (A : WithConv (H →ₗ[k] S)) (x : P) :
    star coact (q - q') A x = star coact q A x - star coact q' A x := by
  simp only [star, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  generalize coact x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [sub_mul]
  | add u v hu hv => simp only [map_add, hu, hv]; abel

/-- The algebraic heart of the change of trivialisation. -/
theorem hasForm_act_aux (hassoc : ∀ b : P,
      TensorProduct.assoc k P H H (coact.toLinearMap.rTensor H (coact b)) =
        (Coalgebra.comul (R := k) (A := H)).lTensor P (coact b))
    (L : P →ₗ[k] P) (hL : ∀ x, coact (L x) = L.rTensor H (coact x)) (D : Derivation k S S) (f : S)
    (p : P →ₐ[k] S) (g : Points k H S) (φ : lieForms k H S)
    (h : ∀ x, f * D (p x) - p (L x) = f * contract coact p φ x) (x : P) :
    f * D (star coact p.toLinearMap g.toLinear x) - star coact p.toLinearMap g.toLinear (L x) =
      f * star coact (star coact p.toLinearMap g.toLinear)
        (toConv (AffineGroup.gauge D g⁻¹ φ).1) x := by
  set q := p.toLinearMap
  set A : WithConv (H →ₗ[k] S) := toConv φ.1
  set Dg : WithConv (H →ₗ[k] S) := toConv ((D : S →ₗ[k] S) ∘ₗ g.hom.toLinearMap)
  have hlin : LinearMap.mulLeft k f ∘ₗ ((D : S →ₗ[k] S) ∘ₗ q) - q ∘ₗ L =
      LinearMap.mulLeft k f ∘ₗ star coact q A := LinearMap.ext h
  have h₁ := congrArg (fun T => star coact T g.toLinear x) hlin
  simp only [star_sub_left, star_mulLeft, star_comp coact L hL, star_star coact hassoc] at h₁
  have h₂ : D (star coact q g.toLinear x) =
      star coact ((D : S →ₗ[k] S) ∘ₗ q) g.toLinear x + star coact q Dg x :=
    LinearMap.congr_fun (derivation_star coact D q g.toLinear) x
  have cancel : g.toLinear * g⁻¹.toLinear = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have cancel' : g⁻¹.toLinear * g.toLinear = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hld : logDerivative D g⁻¹ = -(g⁻¹.toLinear * Dg) := by
    have e := logDerivative_mul D g⁻¹ g
    rw [inv_mul_cancel, inv_inv] at e
    have e0 : logDerivative D (1 : Points k H S) = 0 := by
      simpa using logDerivative_mul D (1 : Points k H S) 1
    rw [e0] at e
    have e1 : logDerivative D g⁻¹ = -(g⁻¹.toLinear * logDerivative D g * g.toLinear) :=
      eq_neg_of_add_eq_zero_left e.symm
    rw [e1, logDerivative, mul_assoc, mul_assoc, cancel', mul_one]
  have hgauge : g.toLinear * toConv (AffineGroup.gauge D g⁻¹ φ).1 = A * g.toLinear + Dg := by
    rw [toConv_gauge, inv_inv, hld, sub_neg_eq_add, mul_add, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, cancel, one_mul, one_mul]
  rw [star_star coact hassoc, hgauge, star_add, LinearMap.add_apply, h₂]
  simp only [LinearMap.coe_comp, Function.comp_apply] at h₁ ⊢
  linear_combination h₁

end Contract

variable {C : CurveAtPoint} {H : Type} [CommRing H] [HopfAlgebra ℂ H]

theorem expansion_injective (C : CurveAtPoint) : Function.Injective C.expansion := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨c, rfl⟩ := C.regular_eq_const b fun n _ => by rw [hb]; rfl
  rw [AlgHom.commutes] at hb
  rw [(map_eq_zero _).1 hb, map_zero]

theorem nontrivial_and_nonempty_vectorField (C : CurveAtPoint) :
    ∃ δ : Derivation ℂ C.B C.B, δ ≠ 0 := by
  obtain ⟨δ, f, hf, hδ⟩ := C.exists_vectorField
  obtain ⟨a, b, ha, hb, hab⟩ := C.exists_uniformizer
  refine ⟨δ, fun h => ?_⟩
  have hzero : ∀ c : C.B, LaurentSeries.derivationT ℂ ℂ (C.expansion c) = 0 := fun c => by
    have := hδ c
    rw [h, Derivation.zero_apply, map_zero, eq_comm, mul_eq_zero] at this
    exact this.resolve_left hf
  have horder : ∀ c : C.B, C.expansion c ≠ 0 → (C.expansion c).order = 0 := fun c hc => by
    by_contra h0
    have h1 := congrArg (fun s : ℂ⸨X⸩ => s.coeff ((C.expansion c).order - 1)) (hzero c)
    simp only [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_coeff, Nat.cast_one, sub_add_cancel, HahnSeries.coeff_zero,
      Ring.choose_one_right, zsmul_eq_mul, mul_eq_zero, Int.cast_eq_zero] at h1
    exact HahnSeries.coeff_order_eq_zero.not.2 hc (h1.resolve_left h0)
  rw [horder a ha, horder b hb] at hab
  exact absurd hab (by norm_num)

theorem exists_odd_coeff (C : CurveAtPoint) :
    ∃ (b : C.B) (n : ℤ), Odd n ∧ (C.expansion b).coeff n ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := C.exists_uniformizer
  rcases Int.even_or_odd (C.expansion a).order with h | h
  · exact ⟨b, _, hab ▸ h.add_one, HahnSeries.coeff_order_eq_zero.not.2 hb⟩
  · exact ⟨a, _, h, HahnSeries.coeff_order_eq_zero.not.2 ha⟩

theorem not_exists_coordinate_function (C : CurveAtPoint) :
    ¬ ∃ b, C.expansion b = HahnSeries.single 1 1 := by
  rintro ⟨b, hb⟩
  obtain ⟨c, rfl⟩ := C.regular_eq_const b fun n hn => by
    rw [hb, HahnSeries.coeff_single_of_ne (by omega)]
  have h := congrArg (fun s : ℂ⸨X⸩ => s.coeff 1) hb
  simp [AlgHom.commutes, HahnSeries.algebraMap_apply',
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne] at h

/-- The functions on the punctured curve are not those on a cuspidal curve. -/
theorem cusp_closed (C : CurveAtPoint) (u v : C.B)
    (hu : C.expansion u = HahnSeries.single (-2) 1)
    (hv : C.expansion v = HahnSeries.single (-3) 1) :
    ∃ c, C.expansion c = HahnSeries.single (-1) 1 := by
  have huv : v ^ 2 = u ^ 3 := expansion_injective C <| by
    simp [hu, hv, pow_succ, HahnSeries.single_mul_single]
  have hu0 : u ≠ 0 := fun h => by
    rw [h, map_zero] at hu
    exact HahnSeries.single_ne_zero one_ne_zero hu.symm
  have hdvd : u ∣ v := by
    have h2 : u ^ 2 ∣ v ^ 2 := ⟨u, by rw [huv]; ring⟩
    exact (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 h2
  obtain ⟨c, rfl⟩ := hdvd
  refine ⟨c, ?_⟩
  rw [map_mul, hu] at hv
  calc C.expansion c = HahnSeries.single 2 1 * (HahnSeries.single (-2) 1 * C.expansion c) := by
        rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
        exact (one_mul _).symm
    _ = _ := by rw [hv, HahnSeries.single_mul_single]; norm_num

theorem exists_finite_generators (C : CurveAtPoint) :
    ∃ s : Finset C.B, Algebra.adjoin ℂ (s : Set C.B) = ⊤ :=
  C.finiteType.out

section Line

open Polynomial

theorem coeff_aeval_inv (p : ℂ[X]) (m : ℕ) :
    (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ)) p).coeff (-m) = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_pow,
      HahnSeries.single_mul_single, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    simp [eq_comm]

theorem derivation_aeval {S : Type} [CommRing S] [Algebra ℂ S] (D : Derivation ℂ S S) (z : S)
    (p : ℂ[X]) :
    D (Polynomial.aeval z p) = Polynomial.aeval z (Polynomial.derivative p) * D z := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a hn =>
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval z), D.leibniz, hn, smul_eq_mul,
      smul_eq_mul, Polynomial.aeval_X,
      Polynomial.derivative_mul (f := Polynomial.C a * Polynomial.X ^ n) (g := Polynomial.X),
      Polynomial.derivative_X, mul_one, map_add, map_mul (Polynomial.aeval z) _ Polynomial.X,
      Polynomial.aeval_X]
    ring

theorem derivationT_aeval_inv (p : ℂ[X]) :
    Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ)) (Polynomial.derivative p) =
      -HahnSeries.single 2 1 *
        LaurentSeries.derivationT ℂ ℂ (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ)) p) := by
  have hd : LaurentSeries.derivationT ℂ ℂ (HahnSeries.single (-1 : ℤ) (1 : ℂ)) =
      -HahnSeries.single (-2) 1 := by
    rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_single]
    simp
  have hs : HahnSeries.single (2 : ℤ) (1 : ℂ) * HahnSeries.single (-2) 1 = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  rw [derivation_aeval (LaurentSeries.derivationT ℂ ℂ) _ p, hd]
  linear_combination
    -(Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ)) (Polynomial.derivative p)) * hs

/-- The projective line with its point at infinity and the coordinate `t = 1/X`. -/
def lineAtInfinity : CurveAtPoint where
  B := ℂ[X]
  expansion := Polynomial.aeval (HahnSeries.single (-1) 1)
  regular_eq_const p hp := by
    refine ⟨p.coeff 0, ?_⟩
    ext m
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rcases m with - | m
    · simp
    · rw [Polynomial.coeff_C_succ, ← coeff_aeval_inv p (m + 1)]
      exact (hp _ (by omega)).symm
  exists_uniformizer := by
    refine ⟨Polynomial.X, 1, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  exists_vectorField := by
    refine ⟨Polynomial.derivative', -HahnSeries.single 2 1, ?_, fun b => ?_⟩
    · simp
    · exact derivationT_aeval_inv b

end Line

section ConnectionOfForm

variable [Algebra.FiniteType ℂ H]

omit [Algebra.FiniteType ℂ H] in
/-- The invariant vector field of an element of the Lie algebra, `h ↦ ∑ ξ h₁ • h₂`. -/
def vectorField (ξ : lieForms ℂ H ℂ) : Derivation ℂ H H :=
  Derivation.mk' ((TensorProduct.lid ℂ H).toLinearMap ∘ₗ ξ.1.rTensor H ∘ₗ
      Coalgebra.comul (R := ℂ) (A := H))
    fun a b => by
      have hξ : IsLeibnizAt 1 (toConv (Algebra.linearMap ℂ H ∘ₗ ξ.1) : WithConv (H →ₗ[ℂ] H)) :=
        fun c d => by
          change algebraMap ℂ H (ξ.1 (c * d)) = _
          rw [ξ.2 c d]
          simp
      have h := hξ.mul_point (Points.of (AlgHom.id ℂ H))
      rw [one_mul] at h
      have key : ∀ c, (TensorProduct.lid ℂ H) (ξ.1.rTensor H (Coalgebra.comul (R := ℂ) c)) =
          (toConv (Algebra.linearMap ℂ H ∘ₗ ξ.1) *
            (Points.of (AlgHom.id ℂ H) : Points ℂ H H).toLinear) c := by
        intro c
        rw [LinearMap.convMul_apply]
        generalize Coalgebra.comul (R := ℂ) c = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.map_tmul,
            LinearMap.mul'_apply]
          rw [Algebra.smul_def]
          rfl
        | add u v hu hv => simp only [map_add, hu, hv]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, key,
        smul_eq_mul]
      rw [h a b]
      simp [mul_comm]

omit [Algebra.FiniteType ℂ H] in
theorem counit_vectorField (ξ : lieForms ℂ H ℂ) (h : H) :
    Coalgebra.counit (R := ℂ) (vectorField ξ h) = ξ.1 h := by
  change Coalgebra.counit (R := ℂ) ((TensorProduct.lid ℂ H) (ξ.1.rTensor H (Coalgebra.comul h))) = _
  have e : ∀ z : H ⊗[ℂ] H, Coalgebra.counit (R := ℂ) ((TensorProduct.lid ℂ H) (ξ.1.rTensor H z)) =
      ξ.1 ((TensorProduct.rid ℂ H) ((Coalgebra.counit (R := ℂ) (A := H)).lTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [e, Coalgebra.lTensor_counit_comul]
  simp

omit [Algebra.FiniteType ℂ H] in
theorem comul_vectorField (ξ : lieForms ℂ H ℂ) (h : H) :
    Coalgebra.comul (R := ℂ) (vectorField ξ h) =
      ((vectorField ξ : Derivation ℂ H H) : H →ₗ[ℂ] H).rTensor H (Coalgebra.comul h) := by
  let T : H ⊗[ℂ] (H ⊗[ℂ] H) →ₗ[ℂ] H ⊗[ℂ] H :=
    (TensorProduct.lid ℂ (H ⊗[ℂ] H)).toLinearMap ∘ₗ ξ.1.rTensor (H ⊗[ℂ] H)
  have e₁ : ∀ z : H ⊗[ℂ] H,
      Coalgebra.comul (R := ℂ) ((TensorProduct.lid ℂ H) (ξ.1.rTensor H z)) =
        T ((Coalgebra.comul (R := ℂ) (A := H)).lTensor H z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [T]
    | add u v hu hv => simp only [map_add, hu, hv]
  have e₂ : ∀ z : H ⊗[ℂ] H,
      ((vectorField ξ : Derivation ℂ H H) : H →ₗ[ℂ] H).rTensor H z =
        T (TensorProduct.assoc ℂ H H H ((Coalgebra.comul (R := ℂ) (A := H)).rTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul, Derivation.coeFn_coe]
      change ((TensorProduct.lid ℂ H) (ξ.1.rTensor H (Coalgebra.comul (R := ℂ) u))) ⊗ₜ[ℂ] v = _
      generalize Coalgebra.comul (R := ℂ) u = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [T, TensorProduct.smul_tmul']
      | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | add u v hu hv => simp only [map_add, hu, hv]
  change Coalgebra.comul (R := ℂ) ((TensorProduct.lid ℂ H) (ξ.1.rTensor H (Coalgebra.comul h))) = _
  rw [e₁, e₂, Coalgebra.coassoc_apply]

omit [Algebra.FiniteType ℂ H] in
/-- The lift of `δ` for the connection `d + ξ db` on the trivial bundle. -/
def formLift {B : Type} [CommRing B] [Algebra ℂ B] (ξ : lieForms ℂ H ℂ) (b₀ : B)
    (δ : Derivation ℂ B B) : Derivation ℂ (B ⊗[ℂ] H) (B ⊗[ℂ] H) :=
  Derivation.mk' ((δ : B →ₗ[ℂ] B).rTensor H -
      TensorProduct.map (LinearMap.mulLeft ℂ (δ b₀))
        ((vectorField ξ : Derivation ℂ H H) : H →ₗ[ℂ] H))
    fun x y => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [add_mul, map_add, hu, hv, smul_eq_mul, mul_add]
        abel
      | tmul r h =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv =>
          simp only [mul_add, map_add, hu, hv, smul_eq_mul, add_mul]
          abel
        | tmul r' h' =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.sub_apply,
            LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
            Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, mul_sub,
            TensorProduct.add_tmul, TensorProduct.tmul_add]
          have e1 : r' * (δ b₀ * r) = δ b₀ * (r * r') := by ring
          have e2 : r * (δ b₀ * r') = δ b₀ * (r * r') := by ring
          rw [e1, e2, mul_comm h' h]
          abel

omit [Algebra.FiniteType ℂ H] in
theorem formLift_tmul {B : Type} [CommRing B] [Algebra ℂ B] (ξ : lieForms ℂ H ℂ) (b₀ : B)
    (δ : Derivation ℂ B B) (r : B) (h : H) :
    formLift ξ b₀ δ (r ⊗ₜ h) = δ r ⊗ₜ h - (δ b₀ * r) ⊗ₜ vectorField ξ h :=
  rfl

/-- The connection `d + ξ db` on the trivial bundle over the punctured curve. -/
def ofForm (C : CurveAtPoint) (ξ : lieForms ℂ H ℂ) (b₀ : C.B) : LocalSystem C H where
  bundle := Torsor.trivial ℂ H C.B
  lift := AddMonoidHom.mk' (formLift ξ b₀) fun δ δ' => by
    apply Derivation.ext
    intro x
    change formLift ξ b₀ (δ + δ') x = formLift ξ b₀ δ x + formLift ξ b₀ δ' x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r h =>
      simp only [formLift_tmul, Derivation.add_apply, add_mul, TensorProduct.add_tmul]
      abel
    | add u v hu hv => simp only [map_add, hu, hv]; abel
  lift_smul b δ x := by
    change formLift ξ b₀ (b • δ) x = (b ⊗ₜ[ℂ] (1 : H)) * formLift ξ b₀ δ x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (by rw [map_zero, mul_zero])
    | tmul r h =>
      rw [formLift_tmul, formLift_tmul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, Derivation.smul_apply,
        Derivation.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    | add u v hu hv => rw [map_add, hu, hv, map_add, mul_add]
  lift_str δ b := by
    change formLift ξ b₀ δ (b ⊗ₜ[ℂ] (1 : H)) = δ b ⊗ₜ[ℂ] (1 : H)
    rw [formLift_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero, sub_zero]
  lift_equivariant δ x := by
    change Torsor.trivialCoact ℂ H C.B (formLift ξ b₀ δ x) =
      (formLift ξ b₀ δ : C.B ⊗[ℂ] H →ₗ[ℂ] C.B ⊗[ℂ] H).rTensor H (Torsor.trivialCoact ℂ H C.B x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul r h =>
      rw [formLift_tmul, map_sub, Torsor.trivialCoact_tmul, Torsor.trivialCoact_tmul,
        Torsor.trivialCoact_tmul, comul_vectorField]
      generalize Coalgebra.comul (R := ℂ) h = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [formLift_tmul, TensorProduct.sub_tmul]
      | add u v hu hv =>
        simp only [map_add, TensorProduct.tmul_add, ← hu, ← hv]
        abel

omit [Algebra.FiniteType ℂ H] in
/-- The section `s ↦ (s, 1)` of a trivial bundle along a map. -/
def unitSection {B S : Type} [CommRing B] [Algebra ℂ B] [CommRing S] [Algebra ℂ S]
    (e : B →ₐ[ℂ] S) (H : Type) [CommRing H] [HopfAlgebra ℂ H] : B ⊗[ℂ] H →ₐ[ℂ] S :=
  Algebra.TensorProduct.lift e ((Algebra.ofId ℂ S).comp (Bialgebra.counitAlgHom ℂ H))
    fun _ _ => Commute.all _ _

omit [Algebra.FiniteType ℂ H] in
theorem unitSection_tmul {B S : Type} [CommRing B] [Algebra ℂ B] [CommRing S] [Algebra ℂ S]
    (e : B →ₐ[ℂ] S) (r : B) (h : H) :
    unitSection e H (r ⊗ₜ h) = e r * algebraMap ℂ S (Coalgebra.counit h) := by
  simp [unitSection]

omit [Algebra.FiniteType ℂ H] in
theorem contract_unitSection {B S : Type} [CommRing B] [Algebra ℂ B] [CommRing S] [Algebra ℂ S]
    (e : B →ₐ[ℂ] S) (φ : lieForms ℂ H S) (r : B) (h : H) :
    contract (Torsor.trivialCoact ℂ H B) (unitSection e H) φ (r ⊗ₜ h) = e r * φ.1 h := by
  have key : ∀ z : H ⊗[ℂ] H,
      LinearMap.mul' ℂ S (TensorProduct.map (unitSection e H).toLinearMap φ.1
        ((TensorProduct.assoc ℂ B H H).symm (r ⊗ₜ z))) =
        e r * φ.1 ((TensorProduct.lid ℂ H) ((Coalgebra.counit (R := ℂ) (A := H)).rTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
        unitSection_tmul, map_smul]
      rw [Algebra.smul_def]
      ring
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv, mul_add]
  change LinearMap.mul' ℂ S (TensorProduct.map (unitSection e H).toLinearMap φ.1
    (Torsor.trivialCoact ℂ H B (r ⊗ₜ h))) = _
  rw [Torsor.trivialCoact_tmul, key, Coalgebra.rTensor_counit_comul]
  simp

omit [Algebra.FiniteType ℂ H] in
theorem unitSection_formLift {B S : Type} [CommRing B] [Algebra ℂ B] [CommRing S] [Algebra ℂ S]
    (D : Derivation ℂ S S) (e : B →ₐ[ℂ] S) (ξ : lieForms ℂ H ℂ) (b₀ : B)
    (δ : Derivation ℂ B B) (f : S) (hf : ∀ b, e (δ b) = f * D (e b)) (x : B ⊗[ℂ] H) :
    f * D (unitSection e H x) - unitSection e H (formLift ξ b₀ δ x) =
      f * contract (Torsor.trivialCoact ℂ H B) (unitSection e H)
        (scaledForm ξ (D (e b₀))) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, mul_add, ← hu, ← hv]; ring
  | tmul r h =>
    rw [contract_unitSection, formLift_tmul, map_sub, unitSection_tmul, unitSection_tmul,
      unitSection_tmul, counit_vectorField, D.leibniz, Derivation.map_algebraMap, smul_zero,
      zero_add, smul_eq_mul, map_mul, hf, hf]
    simp only [scaledForm, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      Algebra.linearMap_apply]
    ring

/-- The standard trivialisation of `ofForm` at the point. -/
def standardSection (C : CurveAtPoint) (ξ : lieForms ℂ H ℂ) (b₀ : C.B) :
    (ofForm C ξ b₀).FormalSection :=
  ⟨unitSection C.expansion H, AlgHom.ext fun b => by
    change unitSection C.expansion H (b ⊗ₜ[ℂ] (1 : H)) = _
    rw [unitSection_tmul, Bialgebra.counit_one, map_one, mul_one]⟩

theorem hasForm_standardSection (C : CurveAtPoint) (ξ : lieForms ℂ H ℂ) (b₀ : C.B) :
    (ofForm C ξ b₀).HasForm (standardSection C ξ b₀)
      (scaledForm ξ (LaurentSeries.derivationT ℂ ℂ (C.expansion b₀))) :=
  fun δ f hf x => unitSection_formLift _ C.expansion ξ b₀ δ f hf x

/-- The trivial local system has a regular singularity with unipotent monodromy. -/
theorem isRegularSingularUnipotent_ofForm_one (C : CurveAtPoint) (ξ : lieForms ℂ H ℂ) :
    (ofForm C ξ 1).IsRegularSingularUnipotent := by
  refine ⟨standardSection C ξ 1, _, hasForm_standardSection C ξ 1, ?_, fun x => ⟨1, ?_⟩⟩
  · intro x n _
    simp [scaledForm]
  · have h : residue (scaledForm ξ (LaurentSeries.derivationT ℂ ℂ (C.expansion 1))) = 0 := by
      ext y
      simp [residue, scaledForm]
    rw [h]
    simp

theorem nonempty_unipotentLocalSystem (C : CurveAtPoint) :
    Nonempty (UnipotentLocalSystem C H) :=
  ⟨⟨ofForm C 0 1, isRegularSingularUnipotent_ofForm_one C 0⟩⟩

end ConnectionOfForm

section Uniqueness

variable [Algebra.FiniteType ℂ H]

omit [Algebra.FiniteType ℂ H] in
theorem eq_of_contract_eq {P S : Type} [CommRing P] [Algebra ℂ P] [CommRing S] [Algebra ℂ S]
    (coact : P →ₐ[ℂ] P ⊗[ℂ] H) (hsurj : Function.Surjective (canonicalMap coact))
    (p : P →ₐ[ℂ] S) (φ φ' : lieForms ℂ H S)
    (h : ∀ x, contract coact p φ x = contract coact p φ' x) : φ = φ' := by
  let L : lieForms ℂ H S → (P ⊗[ℂ] H →ₗ[ℂ] S) := fun ψ =>
    LinearMap.mul' ℂ S ∘ₗ TensorProduct.map p.toLinearMap ψ.1
  have hmul : ∀ (ψ : lieForms ℂ H S) (a : P) (z : P ⊗[ℂ] H),
      L ψ ((a ⊗ₜ[ℂ] (1 : H)) * z) = p a * L ψ z := by
    intro ψ a z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [L, mul_assoc]
    | add u v hu hv => simp only [mul_add, map_add, hu, hv]
  have hall : ∀ z, L φ z = L φ' z := by
    intro z
    obtain ⟨y, rfl⟩ := hsurj z
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have e : canonicalMap coact (a ⊗ₜ b) = (a ⊗ₜ[ℂ] (1 : H)) * coact b := by
        simp [canonicalMap]
      rw [e, hmul, hmul]
      exact congrArg (p a * ·) (h b)
    | add u v hu hv => simp only [map_add, hu, hv]
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  simpa [L] using hall (1 ⊗ₜ x)

/-- The form of a connection in a given trivialisation is unique. -/
theorem hasForm_unique (E : LocalSystem C H) (p : E.FormalSection)
    {φ φ' : lieForms ℂ H ℂ⸨X⸩} (h : E.HasForm p φ) (h' : E.HasForm p φ') : φ = φ' := by
  obtain ⟨δ, f, hf, hδ⟩ := C.exists_vectorField
  exact eq_of_contract_eq _ E.bundle.canonicalMap_surjective p.1 φ φ' fun x =>
    mul_left_cancel₀ hf ((h δ f hδ x).symm.trans (h' δ f hδ x))

omit [Algebra.FiniteType ℂ H] in
theorem act_comp_str {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (P : Torsor ℂ H R) (p : P.carrier →ₐ[ℂ] S) (g : Points ℂ H S) :
    (P.act p g).comp P.str = p.comp P.str :=
  AlgHom.ext fun r => by
    rw [AlgHom.comp_apply, Torsor.act, AlgHom.comp_apply, P.coact_str,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, AlgHom.comp_apply]

omit [Algebra.FiniteType ℂ H] in
theorem contract_comp_isHom {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {P Q : Torsor ℂ H R} {e : P.carrier →ₐ[ℂ] Q.carrier}
    (he : Torsor.IsHom (AlgHom.id ℂ R) P Q e) (p : Q.carrier →ₐ[ℂ] S) (φ : lieForms ℂ H S)
    (x : P.carrier) : contract Q.coact p φ (e x) = contract P.coact (p.comp e) φ x := by
  simp only [contract, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, he.2 x]
  generalize P.coact x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v hu hv => simp only [map_add, hu, hv]

/-- A change of trivialisation by `g`. -/
def moveSection (E : LocalSystem C H) (p : E.FormalSection) (g : Points ℂ H ℂ⸨X⸩) :
    E.FormalSection :=
  ⟨E.bundle.act p.1 g, (act_comp_str E.bundle p.1 g).trans p.2⟩

omit [Algebra.FiniteType ℂ H] in
theorem toLinearMap_act {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (P : Torsor ℂ H R) (p : P.carrier →ₐ[ℂ] S) (g : Points ℂ H S) :
    (P.act p g).toLinearMap = star P.coact p.toLinearMap g.toLinear := by
  ext x
  change (Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _) (P.coact x) = _
  simp only [star, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  generalize P.coact x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v hu hv => simp only [map_add, hu, hv]

omit [Algebra.FiniteType ℂ H] in
theorem hasForm_act_generic {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (P : Torsor ℂ H R) (L : P.carrier →ₗ[ℂ] P.carrier)
    (hL : ∀ x, P.coact (L x) = L.rTensor H (P.coact x)) (D : Derivation ℂ S S) (f : S)
    (p : P.carrier →ₐ[ℂ] S) (g : Points ℂ H S) (φ : lieForms ℂ H S)
    (h : ∀ x, f * D (p x) - p (L x) = f * contract P.coact p φ x) (x : P.carrier) :
    f * D (P.act p g x) - P.act p g (L x) =
      f * contract P.coact (P.act p g) (AffineGroup.gauge D g⁻¹ φ) x := by
  have e := fun y => LinearMap.congr_fun (toLinearMap_act P p g) y
  simp only [AlgHom.toLinearMap_apply] at e
  rw [contract_eq_star, toLinearMap_act, e, e]
  exact hasForm_act_aux P.coact P.coassoc L hL D f p g φ h x

/-- Changing the trivialisation by `g` changes the form by the gauge transformation of `g⁻¹`. -/
theorem hasForm_moveSection (E : LocalSystem C H) (p : E.FormalSection)
    (g : Points ℂ H ℂ⸨X⸩) (φ : lieForms ℂ H ℂ⸨X⸩) (h : E.HasForm p φ) :
    E.HasForm (moveSection E p g)
      (AffineGroup.gauge (LaurentSeries.derivationT ℂ ℂ) g⁻¹ φ) :=
  fun δ f hf x => hasForm_act_generic E.bundle (E.lift δ : _ →ₗ[ℂ] _) (E.lift_equivariant δ) _ f
    p.1 g φ (h δ f hf) x

/-- The lift of a vector field is never zero as soon as the vector field is not zero. -/
theorem lift_ne_zero (E : LocalSystem C H) {δ : Derivation ℂ C.B C.B} (hδ : δ ≠ 0) :
    E.lift δ ≠ 0 := fun h0 => hδ <| Derivation.ext fun b => by
  have h := E.lift_str δ b
  rw [h0, Derivation.zero_apply] at h
  rw [Derivation.zero_apply]
  exact E.bundle.faithfullyFlat.injective (h.symm.trans (map_zero _).symm)

/-- On the affine line a connection is known from the lift of `d/dX`. -/
theorem lift_line (E : LocalSystem lineAtInfinity H)
    (δ : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)) (x : E.bundle.carrier) :
    E.lift δ x = E.bundle.str (δ Polynomial.X) * E.lift Polynomial.derivative' x := by
  have h : δ = δ Polynomial.X • Polynomial.derivative' :=
    Polynomial.derivation_ext (by simp)
  conv_lhs => rw [h]
  exact E.lift_smul _ _ x

/-- On the affine line every connection is flat. -/
theorem flat_line (E : LocalSystem lineAtInfinity H)
    (δ δ' : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)) (x : E.bundle.carrier) :
    E.lift δ (E.lift δ' x) - E.lift δ' (E.lift δ x) =
      E.bundle.str (δ (δ' Polynomial.X) - δ' (δ Polynomial.X)) * E.lift Polynomial.derivative' x := by
  have e : ∀ (d : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)) (b : Polynomial ℂ),
      E.lift d (E.bundle.str b) = E.bundle.str (d b) := fun d b => E.lift_str d b
  have hsub : ∀ a b : Polynomial ℂ,
      E.bundle.str (a - b) = E.bundle.str a - E.bundle.str b := fun a b => map_sub E.bundle.str a b
  rw [lift_line E δ' x, lift_line E δ x, Derivation.leibniz, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, lift_line E δ (E.lift Polynomial.derivative' x),
    lift_line E δ' (E.lift Polynomial.derivative' x)]
  erw [e, e, hsub]
  ring

/-- Every local system is isomorphic to itself. -/
theorem nonempty_iso_self (E : LocalSystem C H) : Nonempty (E.Iso E) :=
  ⟨⟨AlgEquiv.refl, Torsor.IsHom.id E.bundle, fun _ _ => rfl⟩⟩

/-- Two vector fields proportional over the functions have proportional lifts. -/
theorem lift_proportional (E : LocalSystem C H) (a b : C.B) (δ δ' : Derivation ℂ C.B C.B)
    (h : a • δ = b • δ') (x : E.bundle.carrier) :
    E.bundle.str a * E.lift δ x = E.bundle.str b * E.lift δ' x := by
  rw [← E.lift_smul, ← E.lift_smul, h]

/-- An isomorphism of local systems keeps the weights of semi-invariant functions. -/
theorem iso_semiInvariant {E E' : LocalSystem C H} (e : E.Iso E') (x : E.bundle.carrier) (h : H)
    (hx : E.bundle.coact x = x ⊗ₜ[ℂ] h) :
    E'.bundle.coact (e.toAlgEquiv x) = e.toAlgEquiv x ⊗ₜ[ℂ] h := by
  have e1 : e.toAlgEquiv x = e.toAlgEquiv.toAlgHom x := rfl
  rw [e1, e.isHom.2 x, hx, Algebra.TensorProduct.map_tmul]
  rfl

/-- An isomorphism of local systems can be inverted. -/
theorem iso_symm {E E' : LocalSystem C H} (e : E.Iso E') :
    ∃ e' : E'.Iso E, ∀ x, e'.toAlgEquiv x = e.toAlgEquiv.symm x := by
  refine ⟨⟨e.toAlgEquiv.symm, ⟨fun r => ?_, fun b => ?_⟩, fun δ x => ?_⟩, fun _ => rfl⟩
  · exact e.toAlgEquiv.symm_apply_eq.2 (e.isHom.1 r).symm
  · obtain ⟨a, rfl⟩ := e.toAlgEquiv.surjective b
    change E.bundle.coact (e.toAlgEquiv.symm (e.toAlgEquiv a)) = _
    rw [show e.toAlgEquiv a = e.toAlgEquiv.toAlgHom a from rfl, e.isHom.2 a,
      ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    simp
  · apply e.toAlgEquiv.symm_apply_eq.2
    rw [e.map_lift, AlgEquiv.apply_symm_apply]

/-- Isomorphisms of local systems compose. -/
theorem iso_trans {E E' E'' : LocalSystem C H} (e : E.Iso E') (e' : E'.Iso E'') :
    ∃ e'' : E.Iso E'', ∀ x, e''.toAlgEquiv x = e'.toAlgEquiv (e.toAlgEquiv x) := by
  refine ⟨⟨e.toAlgEquiv.trans e'.toAlgEquiv, ?_, fun δ x => ?_⟩, fun _ => rfl⟩
  · exact e.isHom.comp e'.isHom
  · simp [e.map_lift, e'.map_lift]

/-- The condition does not change along an isomorphism. -/
theorem isRegularSingularUnipotent_of_iso {E E' : LocalSystem C H} (e : E.Iso E')
    (h : E'.IsRegularSingularUnipotent) : E.IsRegularSingularUnipotent := by
  obtain ⟨p, φ, hφ, hpole⟩ := h
  refine ⟨⟨p.1.comp e.toAlgEquiv.toAlgHom, AlgHom.ext fun b => ?_⟩, φ,
    fun δ f hf x => ?_, hpole⟩
  · change p.1 (e.toAlgEquiv (E.bundle.str b)) = C.expansion b
    rw [show e.toAlgEquiv (E.bundle.str b) = E'.bundle.str b from e.isHom.1 b]
    exact AlgHom.congr_fun p.2 b
  · have h2 : contract E'.bundle.coact p.1 φ (e.toAlgEquiv x) =
        contract E.bundle.coact (p.1.comp e.toAlgEquiv.toAlgHom) φ x :=
      contract_comp_isHom e.isHom p.1 φ x
    change f * LaurentSeries.derivationT ℂ ℂ (p.1 (e.toAlgEquiv x)) -
      p.1 (e.toAlgEquiv (E.lift δ x)) = _
    rw [e.map_lift, hφ δ f hf (e.toAlgEquiv x), h2]

end Uniqueness

section Multiplicative

open LaurentPolynomial

/-- `d + dX` for `𝔾ₘ` on the projective line punctured at infinity: horizontal sections are
exponentials. -/
def expSystem : LocalSystem lineAtInfinity ℂ[T;T⁻¹] :=
  ofForm lineAtInfinity eulerForm (Polynomial.X : Polynomial ℂ)

/-- In the standard trivialisation `d + dX` has a double pole with coefficient `-1`. -/
theorem expSystem_form_T :
    (scaledForm eulerForm
      (LaurentSeries.derivationT ℂ ℂ (lineAtInfinity.expansion (Polynomial.X : Polynomial ℂ)))
        : lieForms ℂ ℂ[T;T⁻¹] ℂ⸨X⸩).1 (T 1) = -HahnSeries.single (-2) 1 := by
  have h : LaurentSeries.derivationT ℂ ℂ (lineAtInfinity.expansion (Polynomial.X : Polynomial ℂ)) =
      -HahnSeries.single (-2) 1 := by
    change LaurentSeries.derivationT ℂ ℂ (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ))
      (Polynomial.X : Polynomial ℂ)) = _
    rw [Polynomial.aeval_X, LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_single]
    simp
  simp [scaledForm, eulerForm_T, h]

theorem not_hasPoleLEOne_expSystem_form :
    ¬ HasPoleLEOne (scaledForm eulerForm
      (LaurentSeries.derivationT ℂ ℂ (lineAtInfinity.expansion (Polynomial.X : Polynomial ℂ)))) :=
  fun h => by
    have h2 := h (T 1) (-2) (by norm_num)
    rw [expSystem_form_T] at h2
    simp at h2

/-- A unit of Laurent series has logarithmic derivative with at most a simple pole. -/
theorem coeff_neg_two_logDerivative (u v : ℂ⸨X⸩) (huv : u * v = 1) :
    (LaurentSeries.derivationT ℂ ℂ u * v).coeff (-2) = 0 := by
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hv : v ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have hsum : u.order + v.order = 0 := by
    rw [← HahnSeries.order_mul hu hv, huv, HahnSeries.order_one]
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_antidiagonal.mp hij
  exfalso
  refine h₁ ?_
  rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Nat.cast_one]
  have : v.order ≤ ij.2 := HahnSeries.order_le_of_coeff_ne_zero h₂
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), smul_zero]

theorem gauge_inv_T {S : Type} [CommRing S] [Algebra ℂ S] (D : Derivation ℂ S S)
    (g : Points ℂ ℂ[T;T⁻¹] S) (φ : lieForms ℂ ℂ[T;T⁻¹] S) :
    (AffineGroup.gauge D g⁻¹ φ).1 (T 1) = φ.1 (T 1) - D (g⁻¹.hom (T 1)) * g.hom (T 1) := by
  have hu : g.hom (T 1) * g⁻¹.hom (T 1) = 1 := by
    rw [Points.inv_hom_apply, LaurentPolynomial.antipode_T, ← map_mul, ← T_add]
    simp
  change (g⁻¹.toLinear * toConv φ.1 * g⁻¹⁻¹.toLinear - logDerivative D g⁻¹).ofConv (T 1) = _
  simp only [logDerivative, inv_inv, WithConv.ofConv_sub, LinearMap.sub_apply,
    LinearMap.convMul_apply, LaurentPolynomial.comul_T, TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  change g⁻¹.hom (T 1) * φ.1 (T 1) * g.hom (T 1) - D (g⁻¹.hom (T 1)) * g.hom (T 1) = _
  linear_combination φ.1 (T 1) * hu

theorem exists_act_unitSection {B S : Type} [CommRing B] [Algebra ℂ B] [CommRing S] [Algebra ℂ S]
    {H : Type} [CommRing H] [HopfAlgebra ℂ H] (e : B →ₐ[ℂ] S) (p : B ⊗[ℂ] H →ₐ[ℂ] S)
    (hp : ∀ b, p (b ⊗ₜ 1) = e b) :
    ∃ g : Points ℂ H S, (Torsor.trivial ℂ H B).act (unitSection e H) g = p := by
  refine ⟨Points.of (p.comp Algebra.TensorProduct.includeRight), ?_⟩
  apply Algebra.TensorProduct.ext'
  intro r h
  have e1 : p (r ⊗ₜ h) = e r * p ((1 : B) ⊗ₜ h) := by
    rw [← hp r, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have key : ∀ z : H ⊗[ℂ] H,
      (Algebra.TensorProduct.lift (unitSection e H)
        (Points.of (p.comp Algebra.TensorProduct.includeRight) : Points ℂ H S).hom
        fun _ _ => Commute.all _ _) ((TensorProduct.assoc ℂ B H H).symm (r ⊗ₜ z)) =
      e r * p ((1 : B) ⊗ₜ
        (TensorProduct.lid ℂ H) ((Coalgebra.counit (R := ℂ) (A := H)).rTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.lift_tmul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.tmul_smul, map_smul,
        Points.hom_of, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
        unitSection_tmul]
      rw [Algebra.smul_def]
      ring
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv, mul_add]
  change (Algebra.TensorProduct.lift (unitSection e H) _ fun _ _ => Commute.all _ _)
    (Torsor.trivialCoact ℂ H B (r ⊗ₜ h)) = _
  rw [Torsor.trivialCoact_tmul, key, Coalgebra.rTensor_counit_comul, e1]
  simp

/-- `d + dX` has an irregular singularity at infinity. -/
theorem not_isRegularSingularUnipotent_expSystem : ¬ expSystem.IsRegularSingularUnipotent := by
  rintro ⟨p, φ, hφ, hpole, -⟩
  obtain ⟨g, hg⟩ := exists_act_unitSection lineAtInfinity.expansion p.1
    (fun b => AlgHom.congr_fun p.2 b)
  have hp : moveSection expSystem (standardSection lineAtInfinity eulerForm
      (Polynomial.X : Polynomial ℂ)) g = p := Subtype.ext hg
  have h1 := hasForm_moveSection expSystem _ g _
    (hasForm_standardSection lineAtInfinity eulerForm (Polynomial.X : Polynomial ℂ))
  rw [hp] at h1
  obtain rfl := hasForm_unique expSystem p hφ h1
  have h2 := hpole (T 1) (-2) (by norm_num)
  rw [gauge_inv_T, expSystem_form_T] at h2
  have hu : g⁻¹.hom (T 1) * g.hom (T 1) = 1 := by
    rw [Points.inv_hom_apply, LaurentPolynomial.antipode_T, ← map_mul, ← T_add]
    simp
  rw [HahnSeries.coeff_sub, coeff_neg_two_logDerivative _ _ hu] at h2
  simp at h2

/-- So it is isomorphic to no local system with unipotent monodromy. -/
theorem isEmpty_iso_expSystem (E : UnipotentLocalSystem lineAtInfinity ℂ[T;T⁻¹]) :
    IsEmpty (expSystem.Iso E.1) :=
  ⟨fun e => not_isRegularSingularUnipotent_expSystem (isRegularSingularUnipotent_of_iso e E.2)⟩

/-- The residue of a logarithmic derivative is the order of the zero. -/
theorem coeff_neg_one_logDerivative (u v : ℂ⸨X⸩) (huv : u * v = 1) :
    (LaurentSeries.derivationT ℂ ℂ u * v).coeff (-1) = u.order := by
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hv : v ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have hsum : u.order + v.order = 0 := by
    rw [← HahnSeries.order_mul hu hv, huv, HahnSeries.order_one]
  have hlead : u.coeff u.order * v.coeff v.order = 1 := by
    have h := congrArg (fun s : ℂ⸨X⸩ => s.coeff (u.order + v.order)) huv
    rw [HahnSeries.coeff_mul_order_add_order, hsum, HahnSeries.coeff_one, if_pos rfl,
      HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at h
    exact h
  have hd : ∀ n, (LaurentSeries.derivationT ℂ ℂ u).coeff n = (n + 1 : ℤ) * u.coeff (n + 1) := by
    intro n
    rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right, zsmul_eq_mul]
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (u.order - 1, v.order)]
  · rw [hd, sub_add_cancel, mul_assoc, hlead, mul_one]
  · rintro ⟨i, j⟩ hij hne
    obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_antidiagonal.mp hij
    have hj : v.order ≤ j := HahnSeries.order_le_of_coeff_ne_zero h₂
    rcases lt_or_ge (i + 1) u.order with hi | hi
    · rw [hd, HahnSeries.coeff_eq_zero_of_lt_order hi, mul_zero, zero_mul]
    · exact absurd (Prod.ext (show i = u.order - 1 by omega) (show j = v.order by omega)) hne
  · intro hnot
    by_contra h
    exact hnot (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h,
      show u.order - 1 + v.order = -1 by omega⟩)

/-- An element of `Lie 𝔾ₘ` is nilpotent only if it is zero on the coordinate. -/
theorem isNilpotent_multiplicative (N : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (hN : IsNilpotent N) :
    N (T 1) = 0 := by
  obtain ⟨n, hn⟩ := hN (T 1)
  have h1 : ((TensorProduct.rid ℂ ℂ[T;T⁻¹]).toLinearMap ∘ₗ N.lTensor ℂ[T;T⁻¹] ∘ₗ
      Coalgebra.comul) (T 1) = N (T 1) • T 1 := by
    simp [LaurentPolynomial.comul_T]
  have hpow : ∀ m : ℕ, (((TensorProduct.rid ℂ ℂ[T;T⁻¹]).toLinearMap ∘ₗ N.lTensor ℂ[T;T⁻¹] ∘ₗ
      Coalgebra.comul) ^ m) (T 1) = N (T 1) ^ m • T 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h1, smul_smul, pow_succ]
  rw [hpow] at hn
  rcases smul_eq_zero.1 hn with h | h
  · exact eq_zero_of_pow_eq_zero h
  · exact absurd h (isUnit_T 1).ne_zero

/-- For `𝔾ₘ` and a constant `a` that is not an integer, no change of trivialisation gives
`a dt/t` a nilpotent residue: the monodromy is not unipotent. -/
theorem not_hasUnipotentPole_gauge (a : ℂ) (ha : ∀ n : ℤ, a ≠ n)
    (g : Points ℂ ℂ[T;T⁻¹] ℂ⸨X⸩) :
    ¬ HasUnipotentPole (AffineGroup.gauge (LaurentSeries.derivationT ℂ ℂ) g⁻¹
      (scaledForm eulerForm (HahnSeries.single (-1 : ℤ) a))) := by
  rintro ⟨-, hnil⟩
  have h := isNilpotent_multiplicative _ hnil
  change ((AffineGroup.gauge (LaurentSeries.derivationT ℂ ℂ) g⁻¹
    (scaledForm eulerForm (HahnSeries.single (-1 : ℤ) a))).1 (T 1)).coeff (-1) = 0 at h
  have hu : g⁻¹.hom (T 1) * g.hom (T 1) = 1 := by
    rw [Points.inv_hom_apply, LaurentPolynomial.antipode_T, ← map_mul, ← T_add]
    simp
  have hv : (scaledForm eulerForm (HahnSeries.single (-1 : ℤ) a) :
      lieForms ℂ ℂ[T;T⁻¹] ℂ⸨X⸩).1 (T 1) = HahnSeries.single (-1) a := by
    simp [scaledForm, eulerForm_T]
  rw [gauge_inv_T, hv, HahnSeries.coeff_sub, coeff_neg_one_logDerivative _ _ hu,
    HahnSeries.coeff_single_same, sub_eq_zero] at h
  exact ha _ h

end Multiplicative

section Additive

open Polynomial

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

/-- Every element of `Lie 𝔾ₐ` is nilpotent; here the one with value `1`. -/
theorem isNilpotent_additive : IsNilpotent additiveForm.1 := by
  have hop : ((TensorProduct.rid ℂ ℂ[X]).toLinearMap ∘ₗ additiveForm.1.lTensor ℂ[X] ∘ₗ
      Coalgebra.comul) = Polynomial.derivative := by
    refine LinearMap.ext fun p => ?_
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n a =>
      have hXn : ∀ n : ℕ, (TensorProduct.rid ℂ ℂ[X]) (additiveForm.1.lTensor ℂ[X]
          (Coalgebra.comul (R := ℂ) ((X : ℂ[X]) ^ n))) = Polynomial.derivative (X ^ n) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
          simp [additiveForm]
        | succ n ih =>
          rw [pow_succ, Bialgebra.comul_mul, HopfPoint.AdditiveGroup.comul_X, mul_add, map_add, map_add]
          have e1 : ∀ z : ℂ[X] ⊗[ℂ] ℂ[X], (TensorProduct.rid ℂ ℂ[X])
              (additiveForm.1.lTensor ℂ[X] (z * (X ⊗ₜ[ℂ] (1 : ℂ[X])))) =
                (TensorProduct.rid ℂ ℂ[X]) (additiveForm.1.lTensor ℂ[X] z) * X := by
            intro z
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul u v => simp
            | add u v hu hv => simp only [add_mul, map_add, hu, hv]
          have e2 : ∀ z : ℂ[X] ⊗[ℂ] ℂ[X], (TensorProduct.rid ℂ ℂ[X])
              (additiveForm.1.lTensor ℂ[X] (z * ((1 : ℂ[X]) ⊗ₜ[ℂ] X))) =
                (TensorProduct.rid ℂ ℂ[X])
                  ((Coalgebra.counit (R := ℂ) (A := ℂ[X])).lTensor ℂ[X] z) := by
            intro z
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul u v =>
              have : additiveForm.1 (v * X) = Coalgebra.counit (R := ℂ) v := by
                change Polynomial.aeval (0 : ℂ) (Polynomial.derivative (v * X)) =
                  Polynomial.aeval (0 : ℂ) v
                simp
              simp [this]
            | add u v hu hv => simp only [add_mul, map_add, hu, hv]
          rw [e1, e2, ih, Coalgebra.lTensor_counit_comul, Polynomial.derivative_mul,
            Polynomial.derivative_X, mul_one]
          simp
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      rw [hXn]
  intro p
  refine ⟨p.natDegree + 1, ?_⟩
  rw [hop, Module.End.pow_apply]
  exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)

/-- For `𝔾ₐ` the form `t⁻¹` has a simple pole with non-zero nilpotent residue. -/
theorem additive_simple_pole :
    HasUnipotentPole (scaledForm additiveForm (HahnSeries.single (-1 : ℤ) (1 : ℂ))) ∧
    HasPoleLEOne (scaledForm additiveForm (HahnSeries.single (-1 : ℤ) (1 : ℂ))) ∧
      residue (scaledForm additiveForm (HahnSeries.single (-1 : ℤ) (1 : ℂ))) = additiveForm.1 := by
  have hval : ∀ p, (scaledForm additiveForm (HahnSeries.single (-1 : ℤ) (1 : ℂ))).1 p =
      HahnSeries.single (-1 : ℤ) (additiveForm.1 p) := fun p => by
    simp [scaledForm, HahnSeries.algebraMap_apply',
      HahnSeries.C_apply, HahnSeries.single_mul_single]
  have hres : residue (scaledForm additiveForm (HahnSeries.single (-1 : ℤ) (1 : ℂ))) =
      additiveForm.1 := LinearMap.ext fun p => by
    change ((scaledForm additiveForm (HahnSeries.single (-1 : ℤ) (1 : ℂ))).1 p).coeff (-1) = _
    rw [hval, HahnSeries.coeff_single_same]
  have hpole : HasPoleLEOne (scaledForm additiveForm (HahnSeries.single (-1 : ℤ) (1 : ℂ))) :=
    fun p n hn => by rw [hval, HahnSeries.coeff_single_of_ne (by omega)]
  refine ⟨⟨hpole, hres.symm ▸ isNilpotent_additive⟩, hpole, LinearMap.ext fun p => ?_⟩
  change ((scaledForm additiveForm (HahnSeries.single (-1 : ℤ) (1 : ℂ))).1 p).coeff (-1) = _
  rw [hval, HahnSeries.coeff_single_same]

/-- A holomorphic form has a pole of order at most one. -/
theorem holomorphic_hasPoleLEOne :
    HasPoleLEOne (scaledForm additiveForm (HahnSeries.single (1 : ℤ) (1 : ℂ))) := fun p n hn => by
  have hval : (scaledForm additiveForm (HahnSeries.single (1 : ℤ) (1 : ℂ))).1 p =
      HahnSeries.single (1 : ℤ) (additiveForm.1 p) := by
    simp [scaledForm, HahnSeries.algebraMap_apply', HahnSeries.C_apply,
      HahnSeries.single_mul_single]
  rw [hval, HahnSeries.coeff_single_of_ne (by omega)]

/-- The translation by a function, as an automorphism of the functions on the trivial bundle of
the additive group. -/
def translate {B : Type} [CommRing B] [Algebra ℂ B] (c : B) : B ⊗[ℂ] ℂ[X] →ₐ[ℂ] B ⊗[ℂ] ℂ[X] :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (Polynomial.aeval ((1 : B) ⊗ₜ[ℂ] (X : ℂ[X]) + c ⊗ₜ 1)) fun _ _ => Commute.all _ _

theorem translate_tmul {B : Type} [CommRing B] [Algebra ℂ B] (c : B) (r : B) (p : ℂ[X]) :
    translate c (r ⊗ₜ p) =
      r ⊗ₜ 1 * Polynomial.aeval ((1 : B) ⊗ₜ[ℂ] (X : ℂ[X]) + c ⊗ₜ 1) p :=
  rfl

theorem translate_X {B : Type} [CommRing B] [Algebra ℂ B] (c : B) :
    translate c ((1 : B) ⊗ₜ X) = (1 : B) ⊗ₜ X + c ⊗ₜ 1 := by
  rw [translate_tmul, Polynomial.aeval_X, ← Algebra.TensorProduct.one_def, one_mul]

theorem translate_comp_translate {B : Type} [CommRing B] [Algebra ℂ B] (c d : B) :
    (translate c).comp (translate d) = translate (c + d) := by
  ext
  · simp [translate]
  · simp [translate, TensorProduct.add_tmul, ← Algebra.TensorProduct.one_def]
    abel

/-- The translation by a function, as an isomorphism. -/
def translateEquiv {B : Type} [CommRing B] [Algebra ℂ B] (c : B) :
    B ⊗[ℂ] ℂ[X] ≃ₐ[ℂ] B ⊗[ℂ] ℂ[X] :=
  AlgEquiv.ofAlgHom (translate c) (translate (-c))
    (by rw [translate_comp_translate, add_neg_cancel]; ext <;> simp [translate])
    (by rw [translate_comp_translate, neg_add_cancel]; ext <;> simp [translate])

theorem vectorField_additiveForm (p : ℂ[X]) :
    vectorField additiveForm p = Polynomial.derivative p := by
  have h : vectorField additiveForm = Polynomial.derivative' :=
    Polynomial.derivation_ext (by
      change (TensorProduct.lid ℂ ℂ[X]) (additiveForm.1.rTensor ℂ[X] (Coalgebra.comul X)) = _
      rw [HopfPoint.AdditiveGroup.comul_X]
      simp [additiveForm])
  rw [h]
  rfl

/-- For `𝔾ₐ` the connection `d + db` is carried to the trivial one by the translation by `-b`,
an isomorphism other than the identity between different connections. -/
theorem exists_iso_additive_exact (C : CurveAtPoint) (b : C.B) :
    ∃ e : (ofForm C additiveForm b).Iso (ofForm C additiveForm 1),
      e.toAlgEquiv ((1 : C.B) ⊗ₜ[ℂ] (X : ℂ[X])) = (1 : C.B) ⊗ₜ X + (-b) ⊗ₜ 1 := by
  refine ⟨⟨translateEquiv (-b), ⟨fun r => ?_, fun x => ?_⟩, fun δ x => ?_⟩, translate_X (-b)⟩
  · change translate (-b) (r ⊗ₜ (1 : ℂ[X])) = r ⊗ₜ (1 : ℂ[X])
    rw [translate_tmul, map_one, mul_one]
  · change (Torsor.trivialCoact ℂ ℂ[X] C.B).comp (translate (-b)) x =
      (Algebra.TensorProduct.map (translate (-b)) (AlgHom.id ℂ ℂ[X])).comp
        (Torsor.trivialCoact ℂ ℂ[X] C.B) x
    congr 1
    refine Algebra.TensorProduct.ext (AlgHom.ext fun r => ?_) (Polynomial.algHom_ext ?_)
    · change Torsor.trivialCoact ℂ ℂ[X] C.B (translate (-b) (r ⊗ₜ 1)) =
        Algebra.TensorProduct.map (translate (-b)) (AlgHom.id ℂ ℂ[X])
          (Torsor.trivialCoact ℂ ℂ[X] C.B (r ⊗ₜ 1))
      rw [translate_tmul, map_one, mul_one, Torsor.trivialCoact_tmul]
      simp [translate_tmul, Algebra.TensorProduct.one_def]
    · change Torsor.trivialCoact ℂ ℂ[X] C.B (translate (-b) (1 ⊗ₜ X)) =
        Algebra.TensorProduct.map (translate (-b)) (AlgHom.id ℂ ℂ[X])
          (Torsor.trivialCoact ℂ ℂ[X] C.B (1 ⊗ₜ X))
      rw [translate_X, map_add, Torsor.trivialCoact_tmul, Torsor.trivialCoact_tmul,
        HopfPoint.AdditiveGroup.comul_X]
      simp [TensorProduct.tmul_add, TensorProduct.add_tmul, translate_tmul,
        ← Algebra.TensorProduct.one_def]
      abel
  · change translate (-b) (formLift additiveForm b δ x) =
      formLift additiveForm 1 δ (translate (-b) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul r p =>
      rw [formLift_tmul, map_sub, translate_tmul, translate_tmul, translate_tmul,
        Derivation.leibniz, derivation_aeval (formLift additiveForm 1 δ),
        vectorField_additiveForm]
      simp only [map_add, formLift_tmul, Derivation.map_one_eq_zero, map_neg, zero_mul,
        TensorProduct.zero_tmul, sub_zero, zero_add, smul_eq_mul]
      simp only [TensorProduct.neg_tmul, ← sub_eq_add_neg]
      rw [show (δ b * r) ⊗ₜ[ℂ] (1 : ℂ[X]) =
        (δ b ⊗ₜ[ℂ] (1 : ℂ[X])) * (r ⊗ₜ[ℂ] 1) by simp]
      ring

/-- `d + dX` for `𝔾ₐ` on the line has a double pole at infinity in the standard trivialisation,
yet a regular singularity with unipotent monodromy there. -/
theorem isRegularSingularUnipotent_additive_line :
    (ofForm lineAtInfinity additiveForm (Polynomial.X : ℂ[X])).IsRegularSingularUnipotent ∧
      ¬ HasPoleLEOne (scaledForm additiveForm
        (LaurentSeries.derivationT ℂ ℂ (lineAtInfinity.expansion (Polynomial.X : ℂ[X])))) := by
  obtain ⟨e, -⟩ := exists_iso_additive_exact lineAtInfinity (Polynomial.X : ℂ[X])
  refine ⟨isRegularSingularUnipotent_of_iso e
    (isRegularSingularUnipotent_ofForm_one lineAtInfinity additiveForm), fun h => ?_⟩
  have h2 := h Polynomial.X (-2) (by norm_num)
  have hd : LaurentSeries.derivationT ℂ ℂ (lineAtInfinity.expansion (Polynomial.X : ℂ[X])) =
      -HahnSeries.single (-2) 1 := by
    change LaurentSeries.derivationT ℂ ℂ (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ))
      (Polynomial.X : ℂ[X])) = _
    rw [Polynomial.aeval_X, LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_single]
    simp
  simp [scaledForm, additiveForm, hd] at h2

open LaurentPolynomial in
/-- The system `d + dX` for `𝔾ₘ` underlies no member. -/
theorem toLocalSystem_ne_expSystem (U : UnipotentLocalSystem lineAtInfinity ℂ[T;T⁻¹]) :
    U.toLocalSystem ≠ expSystem := fun h =>
  not_isRegularSingularUnipotent_expSystem (h ▸ U.2)

end Additive

end CurveAtPoint.Tests

end
