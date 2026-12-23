/-
The module presented by a Seifert matrix: type K, freeness from torsion, Blanchfield pairing.
-/
import Canon.RingTheory.ModuleOrder
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# The module presented by `T V - Vᵀ`

Let `V` be an integer square matrix with `det (V - Vᵀ) = ± 1` and let the module `A` over the
Laurent polynomials be presented by `P = T V - Vᵀ`.

## Main results

* `Alexander.bijective_one_sub_T_smul_of_seifertMatrix`: `1 - T` acts bijectively on `A`.
* `Alexander.eq_zero_of_zsmul_eq_zero_of_seifertMatrix`: `A` has no additive torsion.
* `Alexander.exists_hermitian_pairing_of_seifertMatrix`: `(x, y) ↦ (1 - T) ȳᵀ P⁻¹ x` is a
  nonsingular Hermitian pairing on `A` with values in the rational functions modulo the Laurent
  polynomials.

The determinant of `P` takes a unit value at `T = 1`; so it is congruent to a unit modulo `1 - T`,
and it is not divisible by any prime number.  The pairing is Hermitian as the transpose of the
conjugate of `P` is `- T⁻¹ P`.
-/

open LaurentPolynomial Matrix

namespace Alexander

/-- A Laurent polynomial is congruent to its value at `1` modulo `T - 1`. -/
theorem T_sub_one_dvd_sub_C_eval₂_one (f : ℤ[T;T⁻¹]) :
    (T 1 - 1 : ℤ[T;T⁻¹]) ∣ f - C (eval₂ (RingHom.id ℤ) 1 f) := by
  have h : ∀ n : ℤ, (T 1 - 1 : ℤ[T;T⁻¹]) ∣ T n - 1 := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [show (T ((i : ℤ) + 1) : ℤ[T;T⁻¹]) - 1 = T 1 * (T i - 1) + (T 1 - 1) by
        rw [T_add]; ring]
      exact dvd_add (ih.mul_left _) dvd_rfl
    | pred i ih =>
      rw [show (T (-(i : ℤ) - 1) : ℤ[T;T⁻¹]) - 1 = T (-1) * ((T (-(i : ℤ)) - 1) - (T 1 - 1)) by
        rw [mul_sub, mul_sub, mul_sub, ← T_add, ← T_add, mul_one, ← sub_eq_neg_add]
        simp]
      exact (dvd_sub ih dvd_rfl).mul_left _
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply,
      show C a * T n - C a = C a * (T n - 1) by ring]
    exact (h n).mul_left _

variable {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)

/-- The determinant of `T V - Vᵀ` takes at `1` the value `det (V - Vᵀ)`. -/
theorem eval₂_one_det_seifertMatrix :
    eval₂ (RingHom.id ℤ) 1 ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).det =
      (V - V.transpose).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- The determinant of `T V - Vᵀ` is not zero if `det (V - Vᵀ) = ± 1`. -/
theorem det_seifertMatrix_ne_zero (hV : IsUnit (V - V.transpose).det) :
    ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).det ≠ 0 := fun h => by
  have h1 := eval₂_one_det_seifertMatrix V
  rw [h, map_zero] at h1
  exact hV.ne_zero h1.symm

/-- The determinant of a square presentation matrix annihilates the module. -/
theorem det_smul_eq_zero_of_isPresentationMatrix {R M : Type*} [CommRing R] [AddCommGroup M]
    [_root_.Module R M] {P : Matrix (Fin r) (Fin r) R}
    (hP : _root_.Module.IsPresentationMatrix R M P) (x : M) : P.det • x = 0 := by
  obtain ⟨p, hp, hker⟩ := hP
  obtain ⟨w, rfl⟩ := hp x
  rw [← map_smul, ← LinearMap.mem_ker, hker]
  exact ⟨P.adjugate *ᵥ w, by
    rw [mulVecLin_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩

variable {A : Type*} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]
  (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] A
    ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C))

include hP in
/-- `1 - T` acts bijectively on a module presented by `T V - Vᵀ` with `det (V - Vᵀ) = ± 1`. -/
theorem bijective_one_sub_T_smul_of_seifertMatrix (hV : IsUnit (V - V.transpose).det) :
    Function.Bijective fun x : A => (1 - T 1 : ℤ[T;T⁻¹]) • x := by
  obtain ⟨u, hu⟩ := hV
  obtain ⟨c, hc⟩ := T_sub_one_dvd_sub_C_eval₂_one
    ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).det
  rw [eval₂_one_det_seifertMatrix, ← hu] at hc
  -- an inverse of `1 - T` modulo the determinant
  have key : ∀ x : A, ((C ((u⁻¹ : ℤˣ) : ℤ) * c) * (1 - T 1) : ℤ[T;T⁻¹]) • x = x := by
    intro x
    have h1 : C ((u⁻¹ : ℤˣ) : ℤ) * C (u : ℤ) = (1 : ℤ[T;T⁻¹]) := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h2 : (C ((u⁻¹ : ℤˣ) : ℤ) * c) * (1 - T 1) = 1 - C ((u⁻¹ : ℤˣ) : ℤ) *
        ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).det := by
      linear_combination (C ((u⁻¹ : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) * hc + h1
    rw [h2, sub_smul, one_smul, mul_smul, det_smul_eq_zero_of_isPresentationMatrix hP, smul_zero,
      sub_zero]
  refine ⟨fun x y h => ?_, fun x => ⟨(C ((u⁻¹ : ℤˣ) : ℤ) * c) • x, ?_⟩⟩
  · rw [← key x, ← key y, mul_smul _ _ x, mul_smul _ _ y]
    exact congrArg _ h
  · show (1 - T 1 : ℤ[T;T⁻¹]) • _ = x
    rw [← mul_smul, mul_comm, key]

include hP in
/-- A module presented by `T V - Vᵀ` with `det (V - Vᵀ) = ± 1` has no additive torsion. -/
theorem eq_zero_of_zsmul_eq_zero_of_seifertMatrix (hV : IsUnit (V - V.transpose).det)
    {n : ℤ} (hn : n ≠ 0) {x : A} (hx : n • x = 0) : x = 0 := by
  suffices prime : ∀ q : ℕ, q.Prime → ∀ y : A, (q : ℤ) • y = 0 → y = 0 by
    have hnat : ∀ m : ℕ, m ≠ 0 → ∀ y : A, (m : ℤ) • y = 0 → y = 0 := by
      intro m hm
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro y hy
        rcases eq_or_ne m 1 with rfl | h1
        · simpa using hy
        · obtain ⟨q, hq, k, rfl⟩ := Nat.exists_prime_and_dvd h1
          rw [Nat.cast_mul, mul_smul] at hy
          exact ih k (lt_mul_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hm)) hq.one_lt)
            (right_ne_zero_of_mul hm) y (prime q hq _ hy)
    refine hnat n.natAbs (Int.natAbs_ne_zero.2 hn) x ?_
    rcases Int.natAbs_eq n with h | h
    · rwa [← h]
    · rw [h, neg_smul, neg_eq_zero] at hx
      exact hx
  intro q hq y hy
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨p, hp, hker⟩ := hP
  obtain ⟨w, rfl⟩ := hp y
  set P : Matrix (Fin r) (Fin r) ℤ[T;T⁻¹] := (T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C
    with hPdef
  -- `q w` is in the image of the matrix
  have hmem : ((q : ℤ) : ℤ[T;T⁻¹]) • w ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, map_smul, Int.cast_smul_eq_zsmul]
    exact hy
  rw [hker] at hmem
  obtain ⟨z, hz⟩ := hmem
  rw [mulVecLin_apply] at hz
  -- so `det P * z` is divisible by `q`, and so is `z`
  set φ : ℤ[T;T⁻¹] →+* (ZMod q)[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod q)) with hφ
  have hφq : φ ((q : ℤ) : ℤ[T;T⁻¹]) = 0 := by
    rw [map_intCast, Int.cast_natCast, ← map_natCast C q, ZMod.natCast_self, map_zero]
  have hdet : φ P.det ≠ 0 := by
    intro h
    have h1 : eval₂ (Int.castRingHom (ZMod q)) 1 P.det = 0 := by
      rw [show eval₂ (Int.castRingHom (ZMod q)) 1 P.det =
        eval₂ (RingHom.id (ZMod q)) 1 (φ P.det) from ?_, h, map_zero]
      induction P.det using LaurentPolynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | C_mul_T m a =>
        rw [eval₂_C_mul_T, ← single_eq_C_mul_T, hφ, AddMonoidAlgebra.mapRingHom_single,
          single_eq_C_mul_T, eval₂_C_mul_T]
        simp
    have h2 : eval₂ (Int.castRingHom (ZMod q)) 1 P.det =
        ((eval₂ (RingHom.id ℤ) 1 P.det : ℤ) : ZMod q) := by
      induction P.det using LaurentPolynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb, Int.cast_add]
      | C_mul_T m a => simp
    rw [h2, hPdef, eval₂_one_det_seifertMatrix] at h1
    exact (hV.map (Int.castRingHom (ZMod q))).ne_zero h1
  have hzi : ∀ i, ∃ z' : ℤ[T;T⁻¹], z i = ((q : ℤ) : ℤ[T;T⁻¹]) * z' := by
    intro i
    have h0 : φ (z i) = 0 := by
      have h := congrArg φ (congrFun (congrArg (P.adjugate *ᵥ ·) hz) i)
      simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, Pi.smul_apply,
        smul_eq_mul, map_mul, hφq, zero_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hdet
    have hdvd : ∀ m : ℤ, (q : ℤ) ∣ (z i).coeff m := by
      intro m
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrArg (fun f : (ZMod q)[T;T⁻¹] => f.coeff m) h0
      simpa [hφ] using this
    choose d hd using hdvd
    refine ⟨∑ m ∈ (z i).coeff.support, C (d m) * T m, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (z i), Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [single_eq_C_mul_T, hd m, map_mul, ← mul_assoc, eq_intCast C (q : ℤ)]
  choose z' hz' using hzi
  have hw : w = P *ᵥ z' := by
    funext i
    refine mul_left_cancel₀ (a := ((q : ℤ) : ℤ[T;T⁻¹])) ?_ ?_
    · intro h
      have h1 := congrArg (eval₂ (RingHom.id ℤ) 1) h
      rw [map_intCast, map_zero, Int.cast_id] at h1
      exact hq.ne_zero (by exact_mod_cast h1)
    · rw [show z = ((q : ℤ) : ℤ[T;T⁻¹]) • z' from funext hz', mulVec_smul] at hz
      exact (congrFun hz i).symm
  rw [← LinearMap.mem_ker, hker]
  exact ⟨z', by rw [mulVecLin_apply, hw]⟩

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K]
  (σ : K →+* K) (hσ : ∀ f, σ (algebraMap ℤ[T;T⁻¹] K f) = algebraMap ℤ[T;T⁻¹] K (invert f))

include hσ in
/-- **The pairing of a Seifert matrix, with its formula.**  If `p` maps `Λ^r` onto the module with
kernel the image of `P = T V - Vᵀ`, the classes of `x` and `y` have the value
`(1 - T) ȳᵀ P⁻¹ x`; the pairing so given is linear in the first variable, Hermitian, and
nonsingular. -/
theorem exists_hermitian_pairing_eq_of_seifertMatrix (hV : IsUnit (V - V.transpose).det)
    (p : (Fin r → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] A) (hp : Function.Surjective p)
    (hker : LinearMap.ker p =
      LinearMap.range ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).mulVecLin) :
    ∃ β : A → A → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K),
      (∀ x y, β (p x) (p y) = Submodule.mkQ _
        ((fun i => σ (algebraMap ℤ[T;T⁻¹] K (y i))) ⬝ᵥ
          (((1 - algebraMap ℤ[T;T⁻¹] K (T 1)) •
            (((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).map (algebraMap ℤ[T;T⁻¹] K))⁻¹) *ᵥ
              fun i => algebraMap ℤ[T;T⁻¹] K (x i)))) ∧
      (∀ a a' b, β (a + a') b = β a b + β a' b) ∧
      (∀ (f : ℤ[T;T⁻¹]) a b, β (f • a) b = f • β a b) ∧
      (∀ a b v, β a b = Submodule.mkQ _ v → β b a = Submodule.mkQ _ (σ v)) ∧
      (∀ a, (∀ b, β a b = 0) → a = 0) ∧
      ∀ ψ : A → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K),
        (∀ b b', ψ (b + b') = ψ b + ψ b') → (∀ (f : ℤ[T;T⁻¹]) b, ψ (f • b) = invert f • ψ b) →
          ∃ a, ∀ b, β a b = ψ b := by
  have hbij := bijective_one_sub_T_smul_of_seifertMatrix V (A := A) ⟨p, hp, hker⟩ hV
  set P : Matrix (Fin r) (Fin r) ℤ[T;T⁻¹] := (T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C
    with hPdef
  set ι : ℤ[T;T⁻¹] →+* K := algebraMap ℤ[T;T⁻¹] K with hι
  set Pk : Matrix (Fin r) (Fin r) K := P.map ι with hPk
  have hdet : IsUnit Pk.det := by
    rw [hPk, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (det_seifertMatrix_ne_zero V hV))
  -- vectors of integral entries, and their conjugates
  let e : (Fin r → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (Fin r → K) :=
    (Algebra.linearMap ℤ[T;T⁻¹] K).compLeft (Fin r)
  have he : ∀ w i, e w i = ι (w i) := fun _ _ => rfl
  have heP : ∀ w, e (P *ᵥ w) = Pk *ᵥ e w := fun w => funext fun i => RingHom.map_mulVec ι P w i
  -- the matrix of the pairing
  set τ : K := 1 - ι (T 1) with hτ
  set M : Matrix (Fin r) (Fin r) K := τ • Pk⁻¹ with hM
  have hTT : ι (T (-1)) * ι (T 1) = 1 := by rw [← map_mul, ← T_add]; simp
  have hPkσ : Pk.map σ = (-ι (T (-1))) • Pk.transpose := by
    ext i j
    simp only [hPk, hPdef, map_apply, transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, hσ,
      map_sub, map_mul, invert_T, invert_C]
    linear_combination ι (C (V j i)) * hTT
  have hMσ : (M.map σ).transpose = M := by
    have h1 : Pk.map σ * Pk⁻¹.map σ = 1 := by
      rw [← Matrix.map_mul, mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero σ) (map_one σ)]
    rw [hPkσ] at h1
    have h2 : ((-ι (T (-1))) • (Pk⁻¹.map σ).transpose) * Pk = 1 := by
      have := congrArg Matrix.transpose h1
      rwa [transpose_mul, transpose_smul, transpose_transpose, transpose_one, Matrix.mul_smul,
        ← Matrix.smul_mul] at this
    have h3 : (-ι (T (-1))) • (Pk⁻¹.map σ).transpose = Pk⁻¹ := (inv_eq_left_inv h2).symm
    rw [hM, show (τ • Pk⁻¹).map σ = σ τ • Pk⁻¹.map σ from ext fun i j => map_mul σ _ _,
      transpose_smul]
    conv_rhs => rw [← h3, smul_smul]
    congr 1
    rw [hτ, map_sub, map_one, hσ, invert_T]
    linear_combination -hTT
  let b : (Fin r → ℤ[T;T⁻¹]) → (Fin r → ℤ[T;T⁻¹]) → K :=
    fun x y => (fun i => σ (ι (y i))) ⬝ᵥ (M *ᵥ e x)
  have hbσ : ∀ x y, σ (b x y) = b y x := by
    intro x y
    simp only [b, dotProduct, mulVec, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hji : σ (M i j) = M j i := congrFun (congrFun hMσ j) i
    have hyy : σ (σ (ι (y i))) = ι (y i) := by
      rw [hσ, hσ]
      congr 1
      ext m
      simp
    rw [hji, hyy, he, he]
    ring
  -- the matrix has integral values on its range
  have hMP : ∀ w, M *ᵥ e (P *ᵥ w) = e ((1 - T 1 : ℤ[T;T⁻¹]) • w) := by
    intro w
    rw [heP, mulVec_mulVec, hM, smul_mul, nonsing_inv_mul _ hdet, smul_mulVec, one_mulVec,
      map_smul]
    funext i
    simp [Algebra.smul_def, hτ, hι]
  have hmemι : ∀ {v : K}, v ∈ (1 : Submodule ℤ[T;T⁻¹] K) ↔ ∃ f, ι f = v := by
    intro v
    rw [Submodule.mem_one]
  have hleft : ∀ w y, b (P *ᵥ w) y ∈ (1 : Submodule ℤ[T;T⁻¹] K) := by
    intro w y
    refine hmemι.2 ⟨∑ i, invert (y i) * ((1 - T 1) * w i), ?_⟩
    simp only [b, hMP, dotProduct, map_sum, map_mul, he, hσ, Pi.smul_apply, smul_eq_mul]
  have hright : ∀ x w, b x (P *ᵥ w) ∈ (1 : Submodule ℤ[T;T⁻¹] K) := by
    intro x w
    obtain ⟨f, hf⟩ := hmemι.1 (hleft w x)
    exact hmemι.2 ⟨invert f, by rw [← hbσ, ← hf, hσ]⟩
  have hbadd : ∀ x x' y, b (x + x') y = b x y + b x' y := by
    intro x x' y
    simp only [b, map_add, mulVec_add, dotProduct_add]
  have hbsmul : ∀ (f : ℤ[T;T⁻¹]) x y, b (f • x) y = f • b x y := by
    intro f x y
    simp only [b, map_smul]
    rw [mulVec_smul, dotProduct_smul]
  have hbsub : ∀ x x' y, b (x - x') y = b x y - b x' y := by
    intro x x' y
    simp only [b, map_sub, mulVec_sub, dotProduct_sub]
  have hby : ∀ x y y', b x (y - y') = b x y - b x y' := by
    intro x y y'
    rw [← hbσ, hbsub, map_sub, hbσ, hbσ]
  -- the pairing does not depend on the representatives
  have hwell : ∀ x x' y y', p x = p x' → p y = p y' →
      Submodule.mkQ (1 : Submodule ℤ[T;T⁻¹] K) (b x y) = Submodule.mkQ _ (b x' y') := by
    intro x x' y y' hx hy
    obtain ⟨w, hw⟩ : x - x' ∈ LinearMap.range P.mulVecLin :=
      hker ▸ LinearMap.mem_ker.2 (by rw [map_sub, hx, sub_self])
    obtain ⟨w', hw'⟩ : y - y' ∈ LinearMap.range P.mulVecLin :=
      hker ▸ LinearMap.mem_ker.2 (by rw [map_sub, hy, sub_self])
    rw [mulVecLin_apply] at hw hw'
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      show b x y - b x' y' = b (P *ᵥ w) y + b x' (P *ᵥ w') by rw [hw, hw', hbsub, hby]; ring]
    exact add_mem (hleft _ _) (hright _ _)
  let s := Function.surjInv hp
  have hs : ∀ a, p (s a) = a := Function.surjInv_eq hp
  let β : A → A → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K) := fun a a' => Submodule.mkQ _ (b (s a) (s a'))
  have hβ : ∀ x y, β (p x) (p y) = Submodule.mkQ _ (b x y) := fun x y =>
    hwell _ _ _ _ (hs _) (hs _)
  have hbsingle : ∀ x i, b x (Pi.single i 1) = (M *ᵥ e x) i := by
    intro x i
    simp only [b, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  refine ⟨β, hβ, fun a a' c => ?_, fun f a c => ?_, fun a c v hv => ?_, fun a ha => ?_,
    fun ψ hψadd hψsmul => ?_⟩
  · show Submodule.mkQ _ (b (s (a + a')) (s c)) = _
    rw [hwell _ (s a + s a') _ (s c) (by simp [hs]) rfl, hbadd, map_add]
  · show Submodule.mkQ _ (b (s (f • a)) (s c)) = _
    rw [hwell _ (f • s a) _ (s c) (by simp [hs]) rfl, hbsmul, map_smul]
  · show Submodule.mkQ _ (b (s c) (s a)) = _
    rw [← hbσ, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
    obtain ⟨f, hf⟩ := hmemι.1 ((Submodule.Quotient.eq _).1
      (show Submodule.Quotient.mk (b (s a) (s c)) = Submodule.Quotient.mk v from hv))
    exact hmemι.2 ⟨invert f, by rw [← hf, hσ]⟩
  · obtain ⟨x, rfl⟩ := hp a
    have hint : ∀ i, ∃ f, ι f = (M *ᵥ e x) i := fun i => by
      have := ha (p (Pi.single i 1))
      rw [hβ, hbsingle, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      exact hmemι.1 this
    choose u hu using hint
    have hPu : P *ᵥ u = (1 - T 1 : ℤ[T;T⁻¹]) • x := by
      refine funext fun i => IsFractionRing.injective ℤ[T;T⁻¹] K ?_
      have h1 : Pk *ᵥ e u = τ • e x := by
        rw [show e u = M *ᵥ e x from funext hu, mulVec_mulVec, hM, Matrix.mul_smul,
          mul_nonsing_inv _ hdet, smul_mulVec, one_mulVec]
      have h2 := congrFun h1 i
      rw [← heP, he, Pi.smul_apply, smul_eq_mul, he, hτ] at h2
      rw [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_one]
      exact h2
    apply hbij.1
    show (1 - T 1 : ℤ[T;T⁻¹]) • p x = (1 - T 1 : ℤ[T;T⁻¹]) • (0 : A)
    rw [smul_zero, ← map_smul, ← LinearMap.mem_ker, hker]
    exact ⟨u, by rw [mulVecLin_apply, hPu]⟩
  · -- lifts of the values of `ψ` on the generators
    choose v hv using fun i => Submodule.mkQ_surjective _ (ψ (p (Pi.single i 1)))
    have hψ0 : ψ 0 = 0 := by simpa using hψadd 0 0
    have hψsum : ∀ y : Fin r → ℤ[T;T⁻¹],
        ψ (p y) = Submodule.mkQ _ ((fun i => σ (ι (y i))) ⬝ᵥ v) := by
      intro y
      let ψ' : A →+ K ⧸ (1 : Submodule ℤ[T;T⁻¹] K) := ⟨⟨ψ, hψ0⟩, hψadd⟩
      conv_lhs => rw [show p y = ∑ i, y i • p (Pi.single i 1) by
        rw [← Finset.sum_congr rfl fun i _ => map_smul p (y i) _, ← map_sum]
        congr 1
        funext j
        simp [Finset.sum_apply, Pi.single_apply]]
      rw [show ψ (∑ i, y i • p (Pi.single i 1)) = ∑ i, ψ (y i • p (Pi.single i 1)) from
        map_sum ψ' _ _, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hψsmul, ← hv, ← map_smul, Algebra.smul_def, hσ]
    have hPv : ∀ i, ∃ f, ι f = (Pk *ᵥ v) i := by
      intro i
      have h0 := hψsum (P *ᵥ Pi.single i 1)
      rw [show p (P *ᵥ Pi.single i 1) = 0 by
        rw [← LinearMap.mem_ker, hker]; exact ⟨_, rfl⟩, hψ0] at h0
      obtain ⟨f, hf⟩ := hmemι.1 ((Submodule.Quotient.mk_eq_zero _).1 h0.symm)
      refine ⟨-(T 1 * f), ?_⟩
      have hcol : (fun j => σ (ι ((P *ᵥ Pi.single i 1) j))) = fun j => -ι (T (-1)) * Pk i j := by
        funext j
        rw [mulVec_single_one]
        exact congrFun (congrFun hPkσ j) i
      rw [map_neg, map_mul, hf, hcol]
      simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (Pk i j * v j) * hTT
    choose w hw using hPv
    obtain ⟨a, ha⟩ := hbij.2 (p w)
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨u, hu⟩ : w - (1 - T 1 : ℤ[T;T⁻¹]) • x ∈ LinearMap.range P.mulVecLin :=
      hker ▸ LinearMap.mem_ker.2 (by
        rw [map_sub, map_smul]
        exact sub_eq_zero.2 ha.symm)
    rw [mulVecLin_apply] at hu
    have hvx : v - M *ᵥ e x = e u := by
      have h1 : Pk *ᵥ (v - M *ᵥ e x) = Pk *ᵥ e u := by
        rw [← heP, hu, map_sub, mulVec_sub, map_smul, mulVec_mulVec, hM, Matrix.mul_smul,
          mul_nonsing_inv _ hdet, smul_mulVec, one_mulVec]
        congr 1
        · exact funext fun i => (hw i).symm
        · funext i
          simp [Algebra.smul_def, hτ, hι, he]
      have h2 := congrArg (Pk⁻¹ *ᵥ ·) h1
      simpa [mulVec_mulVec, nonsing_inv_mul _ hdet] using h2
    refine ⟨p x, fun c => ?_⟩
    obtain ⟨y, rfl⟩ := hp c
    rw [hβ, hψsum, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine hmemι.2 ⟨∑ i, invert (y i) * u i, ?_⟩
    show _ = _ - (fun i => σ (ι (y i))) ⬝ᵥ (M *ᵥ e x)
    rw [← dotProduct_sub, hvx]
    simp [dotProduct, he, hσ]

include hP hσ in
/-- **The pairing of a Seifert matrix.**  On a module presented by `T V - Vᵀ` with
`det (V - Vᵀ) = ± 1` there is a pairing into the rational functions modulo the Laurent
polynomials which is linear in the first variable and Hermitian for the involution `σ` induced
by `T ↦ T⁻¹`, and such that `a ↦ β a` is a bijection onto the conjugate-linear maps. -/
theorem exists_hermitian_pairing_of_seifertMatrix (hV : IsUnit (V - V.transpose).det) :
    ∃ β : A → A → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K),
      (∀ a a' b, β (a + a') b = β a b + β a' b) ∧
      (∀ (f : ℤ[T;T⁻¹]) a b, β (f • a) b = f • β a b) ∧
      (∀ a b v, β a b = Submodule.mkQ _ v → β b a = Submodule.mkQ _ (σ v)) ∧
      (∀ a, (∀ b, β a b = 0) → a = 0) ∧
      ∀ ψ : A → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K),
        (∀ b b', ψ (b + b') = ψ b + ψ b') → (∀ (f : ℤ[T;T⁻¹]) b, ψ (f • b) = invert f • ψ b) →
          ∃ a, ∀ b, β a b = ψ b := by
  obtain ⟨p, hp, hker⟩ := hP
  obtain ⟨β, -, h⟩ := exists_hermitian_pairing_eq_of_seifertMatrix V σ hσ hV p hp hker
  exact ⟨β, h⟩

end Alexander
