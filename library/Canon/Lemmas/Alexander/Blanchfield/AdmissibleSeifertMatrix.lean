/-
A module with a nonsingular Blanchfield pairing has an admissible Seifert matrix.
-/
import Canon.Lemmas.Alexander.Blanchfield.TraceResidue
import Canon.Lemmas.Alexander.Blanchfield.UnimodularLattice
import Canon.Lemmas.Alexander.SeifertQuotient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
# From a Blanchfield pairing to a Seifert matrix

Let `A` be a finite module over `ℤ[T;T⁻¹]` on which `1 - T` is bijective and
`β : A × A → ℚ(T) / ℤ[T;T⁻¹]` a nonsingular hermitian pairing.  Following Trotter, `β` followed
by the trace of the residue ring is a skew form on `A` for which the adjoint of
`w = (1 - T)⁻¹` is `1 - w`; a unimodular `w`-stable lattice `L` presents `A` by the matrix
`T V - Vᵀ`, where `V` is the matrix of `(x, y) ↦ b (x, w y)`, and `V - Vᵀ` is that of `b` on `L`.

This is the algebraic half of Levine's characterisation of the Alexander modules of knots.  This
file contains lemmas only.
-/

open LaurentPolynomial

namespace Alexander.Blanchfield

/-- The dual of a sum of sequences is the sum of the duals. -/
theorem traceDual_add (f : Polynomial ℤ) (a a' : ℕ → ℤ) :
    traceDual f (fun j => a j + a' j) = traceDual f a + traceDual f a' := by
  simp only [traceDual, descSum, map_add, add_mul, Finset.sum_add_distrib, mul_add]

/-- Powers of a scalar endomorphism, and polynomials in it, are scalar. -/
theorem aeval_end_apply {A : Type*} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A] {w : ℤ[T;T⁻¹]}
    {wE : Module.End ℤ A} (hwE : ∀ x, wE x = w • x) (p : Polynomial ℤ) :
    ∀ x : A, Polynomial.aeval wE p x = Polynomial.aeval w p • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x
    rw [map_add, map_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial n a =>
    intro x
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, mul_smul, eq_intCast, Int.cast_smul_eq_zsmul]
    congr 1
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, hwE, pow_succ, mul_smul]

variable {A : Type} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]

/-- A unimodular lattice stable under `w = (1 - T)⁻¹` for a skew form in which the adjoint of `w`
is `1 - w` presents the module by a matrix `T V - Vᵀ` with `V - Vᵀ` unimodular. -/
theorem exists_seifertMatrix_of_lattice {w : ℤ[T;T⁻¹]}
    (hwA : ∀ x : A, ((1 - T 1) * w) • x = x) (b : A →ₗ[ℤ] A →ₗ[ℤ] ℚ)
    (hskew : ∀ x y, b y x = -b x y) (hadj : ∀ x y, b (w • x) y = b x (y - w • y))
    {L : Submodule ℤ A} (hLfg : L.FG) (hLw : ∀ x ∈ L, w • x ∈ L)
    (hLgen : ∀ a : A, ∃ N : ℕ, (w * (1 - w)) ^ N • a ∈ L)
    (hLsep : ∀ y : A, (∀ x ∈ L, b x y = 0) → y = 0)
    (hLint : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, b x y = n)
    (hLrep : ∀ φ : L →ₗ[ℤ] ℤ, ∃ y ∈ L, ∀ x : L, b x y = φ x) :
    ∃ (n : ℕ) (V : Matrix (Fin n) (Fin n) ℤ), IsUnit (V - V.transpose).det ∧
      _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] A
        ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) := by
  classical
  -- a basis of the lattice and the integral form on it
  have htf : ∀ (n : ℤ) (x : A), n ≠ 0 → n • x = 0 → x = 0 := by
    intro n x hn hx
    refine hLsep x fun y _ => ?_
    have := congrArg (b y) hx
    rw [map_zsmul, map_zero, zsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hn)
  have : Module.Finite ℤ L := Module.Finite.iff_fg.2 hLfg
  have : Module.IsTorsionFree ℤ A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.2 ⟨fun n hn x y hxy => by
      have h' : (n : ℤ) • (x - y) = 0 := by
        rw [natCast_zsmul, nsmul_sub, sub_eq_zero]
        exact hxy
      exact sub_eq_zero.1 (htf _ _ (by exact_mod_cast hn) h')⟩
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let bas : Module.Basis (Fin (Module.finrank ℤ L)) ℤ L := Module.finBasis ℤ L
  choose I hI using fun (x : L) (y : L) => hLint x x.2 y y.2
  let ℓ : L →+ (Fin (Module.finrank ℤ L) → ℤ) :=
    AddMonoidHom.mk' (fun y i => I (bas i) y) fun y y' => funext fun i => by
      have e : (I (bas i) (y + y') : ℚ) = (I (bas i) y + I (bas i) y' : ℤ) := by
        rw [← hI, Int.cast_add, ← hI, ← hI, Submodule.coe_add, map_add]
      exact_mod_cast e
  let Ip : L →+ L := AddMonoidHom.mk' (fun x => ⟨w • (x : A), hLw _ x.2⟩) fun x x' =>
    Subtype.ext (smul_add _ _ _)
  let V : Matrix (Fin (Module.finrank ℤ L)) (Fin (Module.finrank ℤ L)) ℤ :=
    Matrix.of fun i j => I (bas i) (Ip (bas j))
  have hV : ∀ i j, I (bas i) ((Ip - AddMonoidHom.id L) (bas j)) = V j i := by
    intro i j
    have e : ((I (bas i) ((Ip - AddMonoidHom.id L) (bas j)) : ℤ) : ℚ) = (V j i : ℚ) := by
      rw [← hI]
      show b (bas i : A) (w • (bas j : A) - bas j) = ((I (bas j) (Ip (bas i)) : ℤ) : ℚ)
      rw [← hI, ← neg_sub ((bas j : A)), map_neg, ← hadj, ← hskew]
      rfl
    exact_mod_cast e
  have hvec : ∀ (x y : L), b (x : A) y = ∑ i, (bas.repr x i : ℚ) * I (bas i) y := by
    intro x y
    conv_lhs => rw [← bas.sum_repr x]
    rw [Submodule.coe_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hI]
  have hbij : Function.Bijective ℓ := by
    refine ⟨(injective_iff_map_eq_zero ℓ).2 fun y hy => ?_, fun v => ?_⟩
    · apply Subtype.ext
      refine hLsep y fun x hx => ?_
      rw [hvec ⟨x, hx⟩ y]
      exact Finset.sum_eq_zero fun i _ => by
        rw [show I (bas i) y = 0 from congrFun hy i]
        simp
    · obtain ⟨y, hyL, hy⟩ := hLrep (bas.constr ℤ v)
      refine ⟨⟨y, hyL⟩, funext fun i => ?_⟩
      have e := hy (bas i)
      rw [show b (bas i : A) y = ((I (bas i) ⟨y, hyL⟩ : ℤ) : ℚ) from hI (bas i) ⟨y, hyL⟩,
        bas.constr_basis] at e
      exact_mod_cast e
  refine ⟨_, V, ?_, isPresentationMatrix_of_seifert_presentation bas
    L.subtype.toAddMonoidHom Ip (Ip - AddMonoidHom.id L) ℓ V (fun i j => rfl) hV hbij ?_ ?_⟩
  · -- the matrix of the form on the lattice is unimodular
    choose y hy using fun k => hbij.2 (Pi.single k 1)
    refine Matrix.isUnit_det_of_right_inverse
      (B := Matrix.of fun j k => bas.repr (y k) j) (Matrix.ext fun i k => ?_)
    have hVI : ∀ j, (V - V.transpose) i j = I (bas i) (bas j) := by
      intro j
      have e : ((V i j - V j i : ℤ) : ℚ) = (I (bas i) (bas j) : ℚ) := by
        rw [Int.cast_sub, ← hV i j]
        show ((I (bas i) (Ip (bas j)) : ℤ) : ℚ) - _ = _
        rw [← hI, ← hI, ← hI, ← map_sub]
        exact congrArg _ (sub_sub_cancel _ _)
      exact_mod_cast e
    have h1 : ℓ (y k) = ∑ j, bas.repr (y k) j • ℓ (bas j) := by
      conv_lhs => rw [← bas.sum_repr (y k)]
      simp only [map_sum, map_zsmul]
    rw [hy] at h1
    have h2 := congrFun h1 i
    rw [Finset.sum_apply] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Pi.single_apply] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hVI, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro x
    show w • (x : A) - (x : A) = (T 1 : ℤ[T;T⁻¹]) • w • (x : A)
    have := hwA (x : A)
    rw [mul_smul, sub_smul, one_smul] at this
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', this]
  · intro M _ _ G hG
    refine existsUnique_extend hwA hLw hLgen G fun x => ?_
    have e := hG x
    rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub] at e
    show G x = (1 - T 1 : ℤ[T;T⁻¹]) • G (Ip x)
    rw [sub_smul, one_smul, ← e, sub_sub_cancel]

/-- **Trotter's theorem on Blanchfield modules.**  A finite module over the Laurent polynomials on
which `1 - T` is bijective and which carries a nonsingular hermitian pairing into the rational
functions modulo Laurent polynomials is presented by `T V - Vᵀ` for an integer matrix `V` with
`V - Vᵀ` unimodular. -/
theorem exists_seifertMatrix_of_pairing [Module.Finite ℤ[T;T⁻¹] A]
    (h1T : Function.Bijective fun x : A => (1 - T 1 : ℤ[T;T⁻¹]) • x)
    (bar : FractionRing ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹])
    (hbar : ∀ g, bar (algebraMap ℤ[T;T⁻¹] _ g) = algebraMap ℤ[T;T⁻¹] _ (invert g))
    (β : A → A →
      FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))
    (hadd : ∀ x x' y, β (x + x') y = β x y + β x' y)
    (hsmul : ∀ (r : ℤ[T;T⁻¹]) (x y : A), β (r • x) y = r • β x y)
    (hherm : ∀ x y q, β x y = Submodule.Quotient.mk q → β y x = Submodule.Quotient.mk (bar q))
    (hns : ∀ φ : A →ₗ[ℤ[T;T⁻¹]]
        FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])),
      ∃! y, ∀ x, β x y = φ x) :
    ∃ (n : ℕ) (V : Matrix (Fin n) (Fin n) ℤ), IsUnit (V - V.transpose).det ∧
      _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] A
        ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) := by
  classical
  obtain ⟨f, hf1, hf0, hΔA⟩ := exists_annihilator h1T.2
  obtain ⟨w, hw⟩ := exists_shiftInverse hf1
  have hwA : ∀ x : A, ((1 - T 1) * w) • x = x := fun x => by
    rw [hw, sub_smul, one_smul, hΔA, sub_zero]
  have hPA : ∀ x : A, Polynomial.aeval w (symmPoly f) • x = 0 := fun x => by
    obtain ⟨c, hc⟩ := symmLaurent_dvd_aeval hw
    rw [hc, mul_smul, hΔA]
  obtain ⟨L₀, hL₀fg, hL₀w, hL₀gen⟩ := exists_lattice hwA (symmPoly_monic hf1).1 hPA
  -- Laurent polynomials as classes of fractions with the symmetric denominator
  have hΔ : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (symmLaurent f) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ _), symmLaurent]
    have hfne : Polynomial.toLaurent f ≠ 0 := Polynomial.toLaurent_ne_zero.2 fun h => by
      simp [h] at hf1
    exact mul_ne_zero hfne ((map_ne_zero_iff _ invert.injective).2 hfne)
  set Δ' := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (symmLaurent f) with hΔ'
  let cls : ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]]
      FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
    LinearMap.toSpanSingleton _ _ (Submodule.Quotient.mk Δ'⁻¹)
  have hcls : ∀ g, cls g = Submodule.Quotient.mk (algebraMap ℤ[T;T⁻¹] _ g * Δ'⁻¹) := fun g => by
    rw [← Algebra.smul_def, Submodule.Quotient.mk_smul]
    rfl
  have hcls0 : ∀ g, cls g = 0 ↔ symmLaurent f ∣ g := fun g => by
    rw [hcls, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
    refine ⟨fun ⟨c, hc⟩ => ⟨c, IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) ?_⟩,
      fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
    · rw [map_mul, ← hΔ', hc, mul_comm, mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
    · rw [hc, map_mul, ← hΔ', mul_comm Δ', mul_assoc, mul_inv_cancel₀ hΔ, mul_one]
  have hclsT : ∀ g, ((1 - T 1) * w) • cls g = cls g := fun g => by
    rw [hw, sub_smul, one_smul, ← map_smul, smul_eq_mul, (hcls0 _).2 (dvd_mul_right _ _),
      sub_zero]
  -- representatives of the values
  have hβ0 : ∀ y, β 0 y = 0 := fun y => by
    simpa using hsmul 0 0 y
  have hex : ∀ x y, ∃ g, β x y = cls g := by
    intro x y
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (β x y)
    have h0 : symmLaurent f • β x y = 0 := by rw [← hsmul, hΔA, hβ0]
    rw [← hq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_one] at h0
    obtain ⟨g, hg⟩ := h0
    refine ⟨g, ?_⟩
    rw [← hq, hcls, hg, Algebra.smul_def, ← hΔ', mul_comm Δ', mul_assoc, mul_inv_cancel₀ hΔ,
      mul_one]
  choose g hg using hex
  let σ := residueHom hf1 hf0
  let B : A → A → Residue f := fun x y => σ (g x y)
  have hB : ∀ x y r, β x y = cls r → B x y = σ r := fun x y r hr => by
    rw [← sub_eq_zero]
    show σ (g x y) - σ r = 0
    rw [← map_sub, residueHom_eq_zero_iff, ← hcls0, map_sub, ← hg, hr, sub_self]
  have hswap : ∀ x y r, β x y = cls r → β y x = cls (invert r) := fun x y r hr => by
    rw [hherm x y _ (hr.trans (hcls r)), hcls, map_mul, map_inv₀, hbar, hbar, invert_symmLaurent,
      ← hΔ']
  have hβadd₂ : ∀ x y y', β x (y + y') = β x y + β x y' := fun x y y' => by
    rw [hswap _ _ _ (show β (y + y') x = cls (g y x + g y' x) by rw [hadd, map_add, hg, hg]),
      map_add, map_add, ← hswap _ _ _ (hg y x), ← hswap _ _ _ (hg y' x)]
  have hβsmul₂ : ∀ (r : ℤ[T;T⁻¹]) x y, β x (r • y) = invert r • β x y := fun r x y => by
    rw [hswap _ _ _ (show β (r • y) x = cls (r * g y x) by
        rw [hsmul, ← smul_eq_mul, map_smul, hg]),
      map_mul, ← smul_eq_mul, map_smul, ← hswap _ _ _ (hg y x)]
  have hBadd : ∀ x x' y, B (x + x') y = B x y + B x' y := fun x x' y => by
    rw [hB _ _ (g x y + g x' y) (by rw [hadd, map_add, hg, hg]), map_add]
  have hBadd₂ : ∀ x y y', B x (y + y') = B x y + B x y' := fun x y y' => by
    rw [hB _ _ (g x y + g x y') (by rw [hβadd₂, map_add, hg, hg]), map_add]
  have hBsmul : ∀ (r : ℤ[T;T⁻¹]) x y, B (r • x) y = σ r * B x y := fun r x y => by
    rw [hB _ _ (r * g x y) (by rw [hsmul, ← smul_eq_mul, map_smul, hg]), map_mul]
  have hBsmul₂ : ∀ (r : ℤ[T;T⁻¹]) x y, B x (r • y) = reflect hf1 (σ r) * B x y := fun r x y => by
    rw [hB _ _ (invert r * g x y) (by rw [hβsmul₂, ← smul_eq_mul, map_smul, hg]), map_mul,
      residueHom_invert]
  let b : A →ₗ[ℤ] A →ₗ[ℤ] ℚ :=
    LinearMap.mk₂ ℤ (fun x y => residueTrace hf1 (B x y))
      (fun x x' y => by rw [hBadd, map_add])
      (fun n x y => by
        rw [← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹] n x, hBsmul, map_intCast, ← zsmul_eq_mul,
          map_zsmul])
      (fun x y y' => by rw [hBadd₂, map_add])
      (fun n x y => by
        rw [← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹] n y, hBsmul₂, map_intCast, map_intCast,
          ← zsmul_eq_mul, map_zsmul])
  have hb : ∀ x y, b x y = residueTrace hf1 (B x y) := fun _ _ => rfl
  let wE : Module.End ℤ A := (DistribSMul.toAddMonoidHom A w).toIntLinearMap
  have hwE : ∀ x, wE x = w • x := fun _ => rfl
  have hskew : ∀ x y, b y x = -b x y := fun x y => by
    rw [hb, hb, hB _ _ _ (hswap _ _ _ (hg x y)), residueHom_invert, residueTrace_reflect]
  have hadj : ∀ x y, b (wE x) y = b x (y - wE y) := fun x y => by
    rw [map_sub, hb, hb, hb, hwE, hwE, hBsmul, hBsmul₂, show σ w = intPart f Polynomial.X from
      residueHom_shiftInverse hf1 hf0 hw, reflect_intPart, Polynomial.X_comp, map_sub, map_one,
      sub_mul, one_mul, map_sub, sub_sub_cancel]
  have hpow : ∀ (k : ℕ) (x : A), ((wE * (1 - wE)) ^ k) x = (w * (1 - w)) ^ k • x := by
    intro k x
    have e := aeval_end_apply hwE ((Polynomial.X * (1 - Polynomial.X)) ^ k) x
    simpa using e
  have hν : Function.Bijective fun x : A => (wE * (1 - wE)) x := by
    have e : ∀ x : A, (wE * (1 - wE)) x = (w * (1 - w)) • x := fun x => by simpa using hpow 1 x
    simp only [e]
    refine ⟨fun x y hxy => ?_, fun x => ⟨(-(T (-1) * (1 - T 1) ^ 2) : ℤ[T;T⁻¹]) • x, ?_⟩⟩
    · have e := congrArg (fun z => (-(T (-1) * (1 - T 1) ^ 2) : ℤ[T;T⁻¹]) • z) hxy
      simpa only [← mul_smul, kappa_smul hwA] using e
    · show (w * (1 - w)) • (-(T (-1) * (1 - T 1) ^ 2) : ℤ[T;T⁻¹]) • x = x
      rw [← mul_smul, mul_comm, kappa_smul hwA]
  obtain ⟨q, hq⟩ : Polynomial.X ∣ symmPoly f - Polynomial.C ((symmPoly f).coeff 0) :=
    Polynomial.X_dvd_iff.2 (by simp)
  have hq' : ∀ x : A, (symmPoly f).coeff 0 • x = wE (Polynomial.aeval wE (-q) x) := fun x => by
    have e := congrArg (fun p => Polynomial.aeval w p • x) hq
    simp only [map_sub, map_mul, Polynomial.aeval_X, sub_smul, hPA,
      zero_sub, eq_intCast, map_intCast, Int.cast_smul_eq_zsmul] at e
    rw [hwE, aeval_end_apply hwE, map_neg, neg_smul, smul_neg, ← mul_smul, ← e, neg_neg]
  have hgen : ∀ a : A, ∃ N : ℕ, ((wE * (1 - wE)) ^ N) a ∈ L₀ := fun a => by
    simpa only [hpow] using hL₀gen a
  have hwpow : ∀ (i : ℕ) x, x ∈ L₀ → w ^ i • x ∈ L₀ := by
    intro i x hx
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', mul_smul]
      exact hL₀w _ ih
  have hsep : ∀ y : A, (∀ x ∈ L₀, b x y = 0) → y = 0 := by
    intro y hy
    have h0 : ∀ x ∈ L₀, β x y = 0 := by
      intro x hx
      have hB0 : B x y = 0 := eq_zero_of_residueTrace hf1 fun i => by
        have e := hy _ (hwpow i x hx)
        rw [hb, hBsmul, map_pow, show σ w = intPart f Polynomial.X from
          residueHom_shiftInverse hf1 hf0 hw, ← map_pow] at e
        exact e
      rw [hg, hcls0, ← residueHom_eq_zero_iff hf1 hf0]
      exact hB0
    have h1 : ∀ a, β a y = 0 := by
      intro a
      obtain ⟨N, hN⟩ := hL₀gen a
      have e : ∀ k : ℕ, ((-(T (-1) * (1 - T 1) ^ 2)) ^ k * (w * (1 - w)) ^ k : ℤ[T;T⁻¹]) • a =
          a := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [← mul_pow, pow_succ, mul_smul, kappa_smul hwA, mul_pow, ih]
      rw [← e N, mul_smul, hsmul, h0 _ hN, smul_zero]
    refine (hns 0).unique (fun a => (h1 a).trans (by simp)) fun a => ?_
    simpa using hβsmul₂ 0 a 0
  have hev : ∀ x y : A, ∃ N : ℕ, ∀ M, N ≤ M →
      ∃ n : ℤ, b (((wE * (1 - wE)) ^ M) x) y = n := by
    intro x y
    obtain ⟨N, p, hp⟩ := exists_pow_mul_sub_aeval_dvd hw (g x y)
    refine ⟨N, fun M hM => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    have hν' : σ (w * (1 - w)) = intPart f (Polynomial.X * (1 - Polynomial.X)) := by
      rw [← residueHom_aeval hf1 hf0 hw]
      simp [σ]
    have hpe : σ ((w * (1 - w)) ^ N * g x y) = intPart f p := by
      rw [← residueHom_aeval hf1 hf0 hw, ← sub_eq_zero, ← map_sub, residueHom_eq_zero_iff]
      exact hp
    have e : σ ((w * (1 - w)) ^ (N + k)) * B x y =
        intPart f ((Polynomial.X * (1 - Polynomial.X)) ^ k * p) := by
      rw [map_mul (intPart f), map_pow (intPart f), ← hν', ← hpe]
      show σ _ * σ (g x y) = _
      rw [← map_mul, ← map_pow, ← map_mul, pow_add]
      congr 1
      ring
    rw [hpow, hb, hBsmul, e, residueTrace_intPart]
    exact ⟨_, rfl⟩
  have hrep : ∀ φ : L₀ →ₗ[ℤ] ℤ, ∃ y : A, ∀ x : L₀, b x y = φ x := by
    intro φ
    let a : L₀ → ℕ → ℤ := fun x j => φ ⟨w ^ j • (x : A), hwpow j _ x.2⟩
    have ha : ∀ x, ∑ k ∈ Finset.range ((symmPoly f).natDegree + 1),
        (symmPoly f).coeff k * a x k = 0 := by
      intro x
      have e : ∑ k ∈ Finset.range ((symmPoly f).natDegree + 1),
          (symmPoly f).coeff k • (⟨w ^ k • (x : A), hwpow k _ x.2⟩ : L₀) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero]
        have := hPA (x : A)
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_smul] at this
        simpa only [Submodule.coe_smul, smul_assoc] using this
      have := congrArg φ e
      simpa only [map_sum, map_zsmul, map_zero, smul_eq_mul] using this
    let G : L₀ →+ FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
      AddMonoidHom.mk' (fun x => cls (Polynomial.aeval w (traceDual f (a x)))) fun x x' => by
        have e : a (x + x') = fun j => a x j + a x' j := funext fun j => by
          simp only [a, ← map_add]
          exact congrArg φ (Subtype.ext (smul_add _ _ _))
        rw [e, traceDual_add, map_add, map_add]
    have hG : ∀ x : L₀, G x =
        (1 - T 1 : ℤ[T;T⁻¹]) • G ⟨w • (x : A), hL₀w _ x.2⟩ := by
      intro x
      have e : a ⟨w • (x : A), hL₀w _ x.2⟩ = fun j => a x (j + 1) := funext fun j =>
        congrArg φ (Subtype.ext (show w ^ j • w • (x : A) = w ^ (j + 1) • (x : A) by
          rw [← mul_smul, pow_succ]))
      show cls _ = (1 - T 1 : ℤ[T;T⁻¹]) • cls (Polynomial.aeval w (traceDual f (a _)))
      rw [e]
      have h2 := congrArg (fun p => cls (Polynomial.aeval w p)) (X_mul_traceDual (ha x))
      simp only [map_mul, map_add, Polynomial.aeval_X, (hcls0 _).2
        ((symmLaurent_dvd_aeval hw).mul_left _), add_zero] at h2
      rw [← h2, ← smul_eq_mul, map_smul, ← mul_smul, hclsT]
    obtain ⟨Φ, hΦ, -⟩ := existsUnique_extend hwA hL₀w hL₀gen G hG
    obtain ⟨y, hy, -⟩ := hns Φ
    refine ⟨y, fun x => ?_⟩
    rw [hb, hB _ _ _ ((hy _).trans (hΦ x)), residueHom_aeval hf1 hf0 hw,
      residueTrace_traceDual hf1 (ha x)]
    show ((φ _ : ℤ) : ℚ) = _
    rw [show (⟨w ^ 0 • (x : A), hwpow 0 _ x.2⟩ : L₀) = x from Subtype.ext (by simp)]
  obtain ⟨L, hLfg, hLw, hLgen, hLsep, hLint, hLrep⟩ :=
    exists_unimodular b wE hskew hadj hν (symmPoly_coeff_zero hf1 hf0) hq' hL₀fg
      (fun x hx => hL₀w x hx) hgen hsep hev hrep
  exact exists_seifertMatrix_of_lattice hwA b hskew hadj hLfg hLw
    (fun a => by simpa only [hpow] using hLgen a) hLsep hLint hLrep

end Alexander.Blanchfield
