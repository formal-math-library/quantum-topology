import Canon.Geometry.Manifold.VectorBundle.HarmonicBundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

open CategoryTheory

namespace HarmonicBundle

namespace FormComplex

variable {A : Type*} [AddCommGroup A] [Module ℂ A] (E : FormComplex A)

/-- Formal adjointness for the `L²` product is symmetric. -/
theorem isAdjointPair_symm {f g : Module.End ℂ A}
    (h : LinearMap.IsAdjointPair E.inner E.inner f g) :
    LinearMap.IsAdjointPair E.inner E.inner g f := fun x y => by
  rw [← E.inner_conj y (g x), ← h y x, E.inner_conj]

/-- `Re ⟨x, x⟩ ≥ 0`. -/
theorem inner_self_re_nonneg (x : A) : 0 ≤ (E.inner x x).re := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, Complex.zero_re, le_refl]
  · exact (E.inner_self_pos x hx).le

/-- For a formal adjoint pair, `ker (P P* + P* P) = ker P ∩ ker P*`. -/
theorem ker_add_of_adjoint {P Q : Module.End ℂ A}
    (hPQ : LinearMap.IsAdjointPair E.inner E.inner P Q) :
    LinearMap.ker (P * Q + Q * P) = LinearMap.ker P ⊓ LinearMap.ker Q := by
  have hQP := E.isAdjointPair_symm hPQ
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.add_apply, Module.End.mul_apply]
  constructor
  · intro h
    have h0 : E.inner (P (Q x) + Q (P x)) x = E.inner (Q x) (Q x) + E.inner (P x) (P x) := by
      rw [map_add, LinearMap.add_apply, hPQ (Q x) x, hQP (P x) x]
    rw [h, map_zero, LinearMap.zero_apply] at h0
    have hre := congrArg Complex.re h0
    rw [Complex.zero_re, Complex.add_re] at hre
    have h1 := E.inner_self_re_nonneg (Q x)
    have h2 := E.inner_self_re_nonneg (P x)
    constructor
    · by_contra hne
      have := E.inner_self_pos _ hne
      linarith
    · by_contra hne
      have := E.inner_self_pos _ hne
      linarith
  · rintro ⟨hP, hQ⟩
    rw [hP, hQ, map_zero, map_zero, add_zero]

/-- `D*` is the formal adjoint of `D`. -/
theorem isAdjointPair_d : LinearMap.IsAdjointPair E.inner E.inner E.d E.dStar :=
  (E.del_adjoint.add E.thetaBar_adjoint).add (E.delBar_adjoint.add E.theta_adjoint)

/-- The harmonic forms are exactly the kernel of the Laplacian `Δ = DD* + D*D`. -/
theorem ker_laplacian : LinearMap.ker E.laplacian = E.harmonicForms :=
  E.ker_add_of_adjoint E.isAdjointPair_d

/-- `ker Δ'' = ker D'' ∩ ker (D'')*`. -/
theorem ker_laplacianDoublePrime : LinearMap.ker E.laplacianDoublePrime =
    LinearMap.ker E.dDoublePrime ⊓ LinearMap.ker E.dDoublePrimeStar :=
  E.ker_add_of_adjoint (E.delBar_adjoint.add E.theta_adjoint)

/-- `ker Δ^c = ker D^c ∩ ker (D^c)*`, with `(D^c)* = (D'')* - (D')*` the adjoint of `D^c`. -/
theorem ker_laplacianC : LinearMap.ker E.laplacianC =
    LinearMap.ker E.dC ⊓ LinearMap.ker (E.dDoublePrimeStar - E.dPrimeStar) :=
  have h1 : LinearMap.IsAdjointPair E.inner E.inner E.dDoublePrime E.dDoublePrimeStar :=
    E.delBar_adjoint.add E.theta_adjoint
  have h2 : LinearMap.IsAdjointPair E.inner E.inner E.dPrime E.dPrimeStar :=
    E.del_adjoint.add E.thetaBar_adjoint
  have h3 : LinearMap.IsAdjointPair E.inner E.inner E.dC (E.dDoublePrimeStar - E.dPrimeStar) :=
    fun x y => by
      simp only [FormComplex.dC, LinearMap.sub_apply, Pi.sub_apply, map_sub, h1 x y, h2 x y]
  E.ker_add_of_adjoint h3

/-- The first-order Kähler identity for the flat connection: `D* = i[Λ, D^c]`. -/
theorem dStar_eq_lambda_dC :
    E.dStar = Complex.I • (E.lambda * E.dC - E.dC * E.lambda) := by
  simp only [FormComplex.dStar, FormComplex.dPrimeStar, FormComplex.dDoublePrimeStar,
    FormComplex.dC, FormComplex.dPrime, FormComplex.dDoublePrime, E.delStar_eq, E.delBarStar_eq,
    E.thetaStar_eq, E.thetaBarStar_eq, mul_add, add_mul, mul_sub, sub_mul]
  module

/-- A harmonic form is `L²`-orthogonal to `im D` and to `im D*`. -/
theorem inner_d_harmonic {h : A} (hh : h ∈ E.harmonicForms) (y : A) :
    E.inner (E.d y) h = 0 ∧ E.inner (E.dStar y) h = 0 := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hh
  rw [LinearMap.mem_ker] at h1 h2
  exact ⟨by rw [E.isAdjointPair_d y h, h2, map_zero],
    by rw [E.isAdjointPair_symm E.isAdjointPair_d y h, h1, map_zero]⟩

/-- `typeScale c` acts on a form of type `i` by the scalar `c i`. -/
theorem typeScale_of_mem (c : ℕ × ℕ → ℂ) {i : ℕ × ℕ} {x : A} (hx : x ∈ E.type i) :
    E.typeScale c x = c i • x := by
  have key : (LinearEquiv.ofBijective (DirectSum.coeLinearMap E.type) E.isInternal).symm x =
      DirectSum.lof ℂ (ℕ × ℕ) (fun i => E.type i) i ⟨x, hx⟩ := by
    rw [DirectSum.lof_eq_of]
    refine DFinsupp.ext fun j => ?_
    by_cases hij : i = j
    · subst hij
      rw [E.isInternal.ofBijective_coeLinearMap_of_mem hx, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
      exact E.isInternal.ofBijective_coeLinearMap_of_mem_ne hij hx
  rw [FormComplex.typeScale, LinearMap.comp_apply, LinearEquiv.coe_coe, key,
    DirectSum.toModule_lof]
  rfl

/-- Two operators agreeing on every form of pure type are equal. -/
theorem ext_of_type {f g : Module.End ℂ A}
    (h : ∀ p q : ℕ, ∀ x ∈ E.type (p, q), f x = g x) : f = g := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ i, E.type i := by rw [E.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction E.type (motive := fun x => f x = g x) hx
    (fun i y hy => h i.1 i.2 y hy) (by simp only [map_zero]) (fun y z hy hz => ?_)
  rw [map_add, map_add, hy, hz]

/-- `C` multiplies a form of type `(p, q)` by `(-1)^q`. -/
theorem weilC_of_mem {p q : ℕ} {x : A} (hx : x ∈ E.type (p, q)) :
    E.weilC x = (-1 : ℂ) ^ q • x :=
  E.typeScale_of_mem _ hx

/-- `C` is an involution: `C ∘ C = 1`. -/
theorem weilC_mul_weilC : E.weilC * E.weilC = 1 :=
  E.ext_of_type fun p q x hx => by
    rw [Module.End.mul_apply, E.weilC_of_mem hx, map_smul, E.weilC_of_mem hx, smul_smul,
      ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul, Module.End.one_apply]

/-- `C` intertwines `D''` with `D''_{E^c} = ∂̄ - θ` up to sign: `(∂̄ - θ) C = -C D''`. -/
theorem delBar_sub_theta_mul_weilC :
    (E.delBar - E.theta) * E.weilC = -(E.weilC * E.dDoublePrime) :=
  E.ext_of_type fun p q x hx => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sub_apply,
      FormComplex.dDoublePrime, LinearMap.add_apply, map_add]
    rw [E.weilC_of_mem hx, E.weilC_of_mem (E.delBar_mem hx), E.weilC_of_mem (E.theta_mem hx),
      map_smul, map_smul, pow_succ]
    module

/-- `C` intertwines `D'` with `D'_{E^c} = ∂ - θ̄`: `(∂ - θ̄) C = C D'`. -/
theorem del_sub_thetaBar_mul_weilC :
    (E.del - E.thetaBar) * E.weilC = E.weilC * E.dPrime :=
  E.ext_of_type fun p q x hx => by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, FormComplex.dPrime,
      LinearMap.add_apply, map_add]
    rw [E.weilC_of_mem hx, E.weilC_of_mem (E.del_mem hx), E.weilC_of_mem (E.thetaBar_mem hx),
      map_smul, map_smul, pow_succ]
    module

/-- `(D'')² = 0`. -/
theorem dDoublePrime_mul_self : E.dDoublePrime * E.dDoublePrime = 0 := by
  have : E.dDoublePrime * E.dDoublePrime = E.delBar * E.delBar +
      (E.delBar * E.theta + E.theta * E.delBar) + E.theta * E.theta := by
    simp only [FormComplex.dDoublePrime]; noncomm_ring
  rw [this, E.delBar_sq, E.delBar_theta, E.theta_sq, add_zero, add_zero]

/-- The total-degree parity `ε = (-1)^{p+q}`. -/
noncomputable abbrev parity : Module.End ℂ A := E.typeScale fun i => (-1) ^ (i.1 + i.2)

/-- `ε` is an involution. -/
theorem parity_mul_parity : E.parity * E.parity = 1 :=
  E.ext_of_type fun p q x hx => by
    rw [Module.End.mul_apply, E.typeScale_of_mem _ hx, map_smul, E.typeScale_of_mem _ hx,
      smul_smul, ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul, Module.End.one_apply]

/-- `D` is odd for the total degree: `ε D = -D ε`. -/
theorem parity_mul_d : E.parity * E.d = -(E.d * E.parity) :=
  E.ext_of_type fun p q x hx => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, FormComplex.d, FormComplex.dPrime,
      FormComplex.dDoublePrime, LinearMap.add_apply, map_add]
    rw [E.typeScale_of_mem _ hx, E.typeScale_of_mem _ (E.del_mem hx),
      E.typeScale_of_mem _ (E.thetaBar_mem hx), E.typeScale_of_mem _ (E.delBar_mem hx),
      E.typeScale_of_mem _ (E.theta_mem hx)]
    simp only [map_smul]
    have e1 : (-1 : ℂ) ^ (p + 1 + q) = -(-1) ^ (p + q) := by ring
    have e2 : (-1 : ℂ) ^ (p + (q + 1)) = -(-1) ^ (p + q) := by ring
    rw [e1, e2]
    module

end FormComplex

namespace FormCategory

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] (H : FormCategory C)

/-- On `Hom_{Ṽ_H}(U, V) = ker D'` the differential `D''` is the flat connection `D`. -/
theorem tildeD_apply {U V : C} (f : H.tildeHom U V) :
    (H.tildeD U V f : U ⟶ V) = (H.forms U V).d f := by
  have hf : (H.forms U V).dPrime f = 0 := LinearMap.mem_ker.1 f.2
  show (H.forms U V).dDoublePrime f = (H.forms U V).d f
  rw [FormComplex.d, LinearMap.add_apply, hf, zero_add]

/-- The differential of `Ṽ_H` squares to zero. -/
theorem tildeD_comp_tildeD (U V : C) : H.tildeD U V ∘ₗ H.tildeD U V = 0 := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  have h := LinearMap.congr_fun (H.forms U V).dDoublePrime_mul_self f
  rw [Module.End.mul_apply, LinearMap.zero_apply] at h
  exact h

/-- The composite in `V_H` differs from the composite of forms by a form orthogonal to `ℋ`. -/
theorem inner_sub_cohomComp {U V W : C} (f : (H.forms U V).harmonicForms)
    (g : (H.forms V W).harmonicForms) {h : U ⟶ W} (hh : h ∈ (H.forms U W).harmonicForms) :
    (H.forms U W).inner (f.1 ≫ g.1 - (H.cohomComp f g : U ⟶ W)) h = 0 := by
  simp only [FormCategory.cohomComp, map_sub, LinearMap.sub_apply]
  rw [H.harmonicProj_adjoint U W (f.1 ≫ g.1) h, H.harmonicProj_of_mem hh, sub_self]

/-- If the composite of two harmonic forms is harmonic, it is their composite in `V_H`. -/
theorem cohomComp_of_mem {U V W : C} (f : (H.forms U V).harmonicForms)
    (g : (H.forms V W).harmonicForms) (hfg : f.1 ≫ g.1 ∈ (H.forms U W).harmonicForms) :
    (H.cohomComp f g : U ⟶ W) = f.1 ≫ g.1 :=
  H.harmonicProj_of_mem hfg

/-- The Leibniz rule for the flat connection `D = D' + D''`. -/
theorem d_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) : (H.forms U W).d (f ≫ g) =
    f ≫ (H.forms V W).d g + (H.forms U V).d f ≫ (H.forms V W).parity g := by
  simp only [FormComplex.d, LinearMap.add_apply, H.dPrime_comp, H.dDoublePrime_comp,
    Preadditive.comp_add, Preadditive.add_comp]
  abel

/-- The harmonic part of a `D`-exact form is zero. -/
theorem harmonicProj_d {U V : C} (z : U ⟶ V) : H.harmonicProj U V ((H.forms U V).d z) = 0 := by
  have hw := H.harmonicProj_mem ((H.forms U V).d z)
  have h0 : (H.forms U V).inner (H.harmonicProj U V ((H.forms U V).d z))
      (H.harmonicProj U V ((H.forms U V).d z)) = 0 := by
    rw [H.harmonicProj_adjoint U V, H.harmonicProj_of_mem hw,
      (H.forms U V).isAdjointPair_d, LinearMap.mem_ker.1 (Submodule.mem_inf.1 hw).2, map_zero]
  by_contra hne
  have hpos := (H.forms U V).inner_self_pos _ hne
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- The composite of `D`-closed forms is `D`-closed. -/
theorem d_comp_eq_zero {U V W : C} {f : U ⟶ V} {g : V ⟶ W} (hf : (H.forms U V).d f = 0)
    (hg : (H.forms V W).d g = 0) : (H.forms U W).d (f ≫ g) = 0 := by
  rw [H.d_comp, hf, hg, Limits.comp_zero, Limits.zero_comp, add_zero]

/-- For `D`-closed `x`, `h`, the harmonic part of `x ≫ h` depends only on the harmonic part
of `x` (uses the Hodge decomposition law). -/
theorem harmonicProj_comp_left {U V W : C} {x : U ⟶ V} {h : V ⟶ W} (hx : (H.forms U V).d x = 0)
    (hh : (H.forms V W).d h = 0) :
    H.harmonicProj U W (H.harmonicProj U V x ≫ h) = H.harmonicProj U W (x ≫ h) := by
  obtain ⟨y, hy⟩ := H.sub_harmonicProj_mem_range hx
  have hε : (H.forms V W).d ((H.forms V W).parity h) = 0 := by
    have := LinearMap.congr_fun (H.forms V W).parity_mul_d h
    rw [Module.End.mul_apply, hh, map_zero, LinearMap.neg_apply, Module.End.mul_apply] at this
    exact neg_eq_zero.1 this.symm
  have hεε : (H.forms V W).parity ((H.forms V W).parity h) = h := by
    simpa only [Module.End.mul_apply, Module.End.one_apply] using
      LinearMap.congr_fun (H.forms V W).parity_mul_parity h
  have key : (x - H.harmonicProj U V x) ≫ h =
      (H.forms U W).d (y ≫ (H.forms V W).parity h) := by
    rw [H.d_comp, hε, hεε, Limits.comp_zero, zero_add, hy]
  rw [Preadditive.sub_comp, H.d_comp y] at key
  rw [← sub_eq_zero, ← map_sub, ← Preadditive.sub_comp, ← neg_sub, Preadditive.neg_comp,
    map_neg, neg_eq_zero, Preadditive.sub_comp, key, ← H.d_comp, H.harmonicProj_d]

/-- For `D`-closed `f`, `x`, the harmonic part of `f ≫ x` depends only on the harmonic part
of `x` (uses the Hodge decomposition law). -/
theorem harmonicProj_comp_right {U V W : C} {f : U ⟶ V} {x : V ⟶ W} (hf : (H.forms U V).d f = 0)
    (hx : (H.forms V W).d x = 0) :
    H.harmonicProj U W (f ≫ H.harmonicProj V W x) = H.harmonicProj U W (f ≫ x) := by
  obtain ⟨y, hy⟩ := H.sub_harmonicProj_mem_range hx
  have key : f ≫ (x - H.harmonicProj V W x) = (H.forms U W).d (f ≫ y) := by
    rw [H.d_comp, hf, Limits.zero_comp, add_zero, hy]
  rw [← sub_eq_zero, ← map_sub, ← Preadditive.comp_sub, ← neg_sub, Preadditive.comp_neg,
    map_neg, neg_eq_zero, key, H.harmonicProj_d]

/-- `𝟙` is a left unit for composition in `V_H`. -/
theorem cohomId_cohomComp {U V : C} (g : (H.forms U V).harmonicForms) :
    H.cohomComp (H.cohomId U) g = g :=
  Subtype.ext <| by
    show H.harmonicProj U V (𝟙 U ≫ g.1) = g.1
    rw [Category.id_comp, H.harmonicProj_of_mem g.2]

/-- `𝟙` is a right unit for composition in `V_H`. -/
theorem cohomComp_cohomId {U V : C} (f : (H.forms U V).harmonicForms) :
    H.cohomComp f (H.cohomId V) = f :=
  Subtype.ext <| by
    show H.harmonicProj U V (f.1 ≫ 𝟙 V) = f.1
    rw [Category.comp_id, H.harmonicProj_of_mem f.2]

/-- Composition in `V_H` is associative. -/
theorem cohomComp_assoc {U V W X : C} (f : (H.forms U V).harmonicForms)
    (g : (H.forms V W).harmonicForms) (h : (H.forms W X).harmonicForms) :
    H.cohomComp (H.cohomComp f g) h = H.cohomComp f (H.cohomComp g h) :=
  Subtype.ext <| by
    have hd : ∀ {U V : C} (k : (H.forms U V).harmonicForms), (H.forms U V).d k.1 = 0 :=
      fun k => LinearMap.mem_ker.1 (Submodule.mem_inf.1 k.2).1
    show H.harmonicProj U X (H.harmonicProj U W (f.1 ≫ g.1) ≫ h.1) =
      H.harmonicProj U X (f.1 ≫ H.harmonicProj V X (g.1 ≫ h.1))
    rw [H.harmonicProj_comp_left (H.d_comp_eq_zero (hd f) (hd g)) (hd h),
      H.harmonicProj_comp_right (hd f) (H.d_comp_eq_zero (hd g) (hd h)), Category.assoc]

end FormCategory

end HarmonicBundle
