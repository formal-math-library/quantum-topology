/-
Induction from a cyclotomic quotient has a short resolution by induced modules.
-/
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.Shift
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.NilpotentModules
import Canon.Lemmas.FloerLinks.Webster.CornerShift
import Canon.Other.Proofs.Lemmas.Algebra.PolynomialEndomorphism
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Spectrum

/-!
# The short resolution over a cyclotomic quotient

For a module `M` of `R_{n+1}` killed by a cyclotomic polynomial the part `Y` of last colour `i`
gives two induced modules, with the strand of colour `i` on the left and on the right, and
`loopHead` gives a map between them. Its cokernel is killed by the cyclotomic polynomial and is
finite dimensional; as both sides are polynomial modules of the same rank in a dot, the map is
injective. So the cokernel, which maps to `M`, has projective dimension one more than `Y` at most.

## Main statements

* `FloerLinks.Webster.QuiverHecke.exists_resolution_of_bottom`
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open Canon Canon.KLR Canon.KLR.SizeAlgebra CategoryTheory
open scoped TensorProduct

universe u v

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {n : ℕ} {a : I → Polynomial k}

omit [Fintype I] in
/-- The last dot raises the power of a basis vector. -/
theorem lastWord_mul_X (i : I) (q : Fin (n + 1) × ℕ) :
    lastWord P n i q * X P n = lastWord P n i (q.1, q.2 + 1) := by
  simp only [lastWord, mul_assoc, pow_succ]
  rw [← (commute_X_colour n n i).eq]

omit [Fintype I] in
/-- The first dot raises the power of a basis vector. -/
theorem firstWord_mul_X (i : I) (q : Fin (n + 1) × ℕ) :
    firstWord P n i q * X P 0 = firstWord P n i (q.1, q.2 + 1) := by
  rw [firstWord, firstWord, ← lastWord_mul_X, map_mul, flipAll_X (Nat.lt_succ_self n),
    show n + 1 - 1 - n = 0 by omega]

/-- The left ideal is stable under the last dot on the right. -/
theorem mul_X_mem {z : SizeAlgebra P (n + 1)} (hz : z ∈ loopAnnihilator P n a) :
    z * X P n ∈ loopAnnihilator P n a := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, rfl⟩ := hz
    rw [(commute_addStrand_X r).eq]
    exact mul_addStrand_mem _ hr
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul c z _ hz => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hz

/-- Powers of the first dot are powers of the last dot modulo the annihilator. -/
theorem X_zero_pow_mul_loopHead_sub_mem (i : I) (p : ℕ) :
    X P 0 ^ p * loopHead P n a i - loopHead P n a i * X P n ^ p ∈ loopAnnihilator P n a := by
  induction p with
  | zero => simp
  | succ p ih =>
    convert add_mem (Ideal.mul_mem_left _ (X P 0 ^ p) (X_zero_mul_loopHead_sub_mem (a := a) i))
      (mul_X_mem ih) using 1
    rw [pow_succ, pow_succ, mul_sub, sub_mul]
    simp only [mul_assoc]
    abel

/-- The bottom polynomial times a basis vector is a multiple of the intertwiner modulo the
annihilator. -/
theorem exists_bottom_mul_lastWord_sub_mem (i : I) (j : Fin (n + 1) × ℕ) :
    ∃ w, bottom P a * lastWord P n i j - w * loopHead P n a i ∈ loopAnnihilator P n a := by
  obtain hd | hd := (Nat.lt_succ_iff.1 j.1.2).lt_or_eq
  · have hJ : ∀ p : ℕ, bottom P a * (reflect P (n + 1) (cycle P n j.1) * X P n ^ p) ∈
        loopAnnihilator P n a := by
      intro p
      induction p with
      | zero => rw [pow_zero, mul_one]; exact bottom_mul_word_mem hd
      | succ p ih =>
        have h := mul_X_mem ih
        rw [pow_succ]
        simpa only [mul_assoc] using h
    refine ⟨0, ?_⟩
    rw [zero_mul, sub_zero, lastWord, ← mul_assoc]
    exact (mul_lastColour_mem (hJ _) 1).2 i
  · refine ⟨X P 0 ^ j.2, ?_⟩
    have h1 : bottom P a * lastWord P n i j = loopHead P n a i * X P n ^ j.2 := by
      rw [lastWord, loopHead, hd, fullCycle, mul_assoc (bottom P a * _),
        ← ((commute_X_colour n n i).pow_left _).eq]
      simp only [mul_assoc]
    rw [h1, ← neg_sub]
    exact neg_mem (X_zero_pow_mul_loopHead_sub_mem i j.2)

/-! ### The modules -/

section module

variable {S : Type (max u v)} [Ring S] [Algebra k S] {M : Type (max u v)} [AddCommGroup M]
  [Module (S ⊗[k] SizeAlgebra P (n + 1)) M] [Module k M]
  [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) M]

omit [Module k M] [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) M] in
/-- A module killed by the cyclotomic polynomial is killed by its ideal. -/
theorem smul_eq_zero_of_mem_cyclotomicIdeal
    (h : ∀ x : M, ((1 : S) ⊗ₜ[k] bottom (n := n + 1) P a) • x = 0) {z : SizeAlgebra P (n + 1)}
    (hz : z ∈ cyclotomicIdeal P (n + 1) a) (x : M) : ((1 : S) ⊗ₜ[k] z) • x = 0 := by
  refine cyclotomicIdeal_induction (motive := fun z => ∀ x : M, ((1 : S) ⊗ₜ[k] z) • x = 0)
    (fun x => by rw [TensorProduct.tmul_zero]; exact zero_smul (S ⊗[k] SizeAlgebra P (n + 1)) x)
    (fun y z hy hz x => by rw [TensorProduct.tmul_add, add_smul, hy, hz, add_zero])
    (fun r s x => ?_) hz x
  rw [show ((1 : S) ⊗ₜ[k] (r * bottom P a * s)) =
      ((1 : S) ⊗ₜ[k] r) * ((1 : S) ⊗ₜ[k] bottom P a) * ((1 : S) ⊗ₜ[k] s) by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul], mul_smul, mul_smul, h, smul_zero]

end module

/-- A map conjugate to an endomorphism of a polynomial module that commutes with the shift is
injective when its cokernel has finite dimension. -/
theorem injective_of_shift_conjugate {B : Type*} [Ring B] [Algebra k B] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {M M' : Type*} [AddCommGroup M] [Module B M] [Module k M]
    [IsScalarTower k B M] [AddCommGroup M'] [Module B M'] [Module k M'] [IsScalarTower k B M']
    (Φ : M →ₗ[B] M') (E₁ : M ≃ₗ[k] (ℕ →₀ V)) (E₀ : M' ≃ₗ[k] (ℕ →₀ V))
    (h : ∀ f, E₀ (Φ (E₁.symm (f.mapDomain Nat.succ))) =
      (E₀ (Φ (E₁.symm f))).mapDomain Nat.succ)
    (hfin : FiniteDimensional k (M' ⧸ LinearMap.range Φ)) : Function.Injective Φ := by
  let ψ : (ℕ →₀ V) →ₗ[k] (ℕ →₀ V) :=
    E₀.toLinearMap ∘ₗ Φ.restrictScalars k ∘ₗ E₁.symm.toLinearMap
  let H : (ℕ →₀ V) →ₗ[k] (M' ⧸ LinearMap.range Φ) :=
    ((LinearMap.range Φ).mkQ.restrictScalars k) ∘ₗ E₀.symm.toLinearMap
  have hrange : LinearMap.range ψ = LinearMap.ker H := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      show (Submodule.Quotient.mk (E₀.symm (E₀ (Φ _))) : M' ⧸ LinearMap.range Φ) = 0
      rw [E₀.symm_apply_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self Φ _
    · intro hx
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      refine ⟨E₁ w, ?_⟩
      show E₀ (Φ (E₁.symm (E₁ w))) = x
      rw [E₁.symm_apply_apply, hw]
      exact E₀.apply_symm_apply x
  have hinj : Function.Injective ψ := by
    refine Canon.injective_of_commute_shift ψ h ?_
    rw [hrange]
    exact Module.Finite.of_injective (Submodule.liftQ _ H le_rfl)
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  intro x x' hxx'
  refine E₁.injective (hinj ?_)
  show E₀ (Φ (E₁.symm (E₁ x))) = E₀ (Φ (E₁.symm (E₁ x')))
  rw [E₁.symm_apply_apply, E₁.symm_apply_apply, hxx']

variable {S : Type (max u v)} [Ring S] [Algebra k S]

/-- The dots of a polynomial family of powers of `X` make the cyclotomic quotient finite. -/
theorem finiteDimensional_of_powers (ha : ∀ j, ∃ N, a j = Polynomial.X ^ N) (m : ℕ) :
    FiniteDimensional k (CyclotomicAlgebra P m a) :=
  finiteDimensional_cyclotomicAlgebra fun b _ => by
    obtain ⟨N, hN⟩ := isNilpotent_dot (P := P) (n := m) ha b
    exact ⟨Polynomial.X ^ N, Polynomial.monic_X_pow N, by rw [Polynomial.eval₂_X_pow, hN]⟩

variable (P S) in
/-- A strand of colour `i` on the right, next to the spectator. -/
abbrev rightStrand (n : ℕ) (i : I) : S ⊗[k] SizeAlgebra P n →ₙₐ[k] S ⊗[k] SizeAlgebra P (n + 1) :=
  baseChangeMap (lastColour P n i) S

variable (P S) in
/-- A strand of colour `i` on the left, next to the spectator. -/
abbrev leftStrand (n : ℕ) (i : I) : S ⊗[k] SizeAlgebra P n →ₙₐ[k] S ⊗[k] SizeAlgebra P (n + 1) :=
  baseChangeMap (firstColour P n i) S

section induced

variable {Y : Type (max u v)} [AddCommGroup Y] [Module (S ⊗[k] SizeAlgebra P n) Y] {i : I}

/-- The class of zero. -/
theorem inducedTmul_zero (y : Y) : inducedTmul (rightStrand P S n i) 0 y = 0 := by
  rw [← zero_mul (1 : S ⊗[k] SizeAlgebra P (n + 1)), ← smul_inducedTmul]
  exact zero_smul (S ⊗[k] SizeAlgebra P (n + 1))
    (inducedTmul (rightStrand P S n i) (1 : S ⊗[k] SizeAlgebra P (n + 1)) y)

/-- The left ideal `loopAnnihilator` gives zero classes. -/
theorem inducedTmul_eq_zero
    (hI : ∀ r ∈ cyclotomicIdeal P n a, ∀ y : Y, ((1 : S) ⊗ₜ[k] r) • y = 0)
    {z : SizeAlgebra P (n + 1)} (hz : z ∈ loopAnnihilator P n a) (σ : S) (y : Y) :
    inducedTmul (rightStrand P S n i) (σ ⊗ₜ z) y = 0 := by
  induction hz using Submodule.span_induction generalizing σ y with
  | mem z hz =>
    obtain ⟨r, hr, rfl⟩ := hz
    rw [← inducedTmul_mul_map_one, show rightStrand P S n i 1 = 1 ⊗ₜ lastColour P n i 1 from rfl,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, lastColour_one, ← lastColour_apply,
      show σ ⊗ₜ[k] lastColour P n i r =
        (σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) * rightStrand P S n i (1 ⊗ₜ r) by
      rw [baseChangeMap_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
      inducedTmul_mul_map, hI r hr]
    exact Bimodule.balancedTensor.tmul_zero _
  | zero => rw [TensorProduct.tmul_zero]; exact inducedTmul_zero y
  | add y z _ _ hy hz => rw [TensorProduct.tmul_add, inducedTmul_add, hy, hz, add_zero]
  | smul c z _ hz =>
    rw [smul_eq_mul, show σ ⊗ₜ[k] (c * z) = (σ ⊗ₜ[k] c) * ((1 : S) ⊗ₜ[k] z) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one], ← smul_inducedTmul, hz, smul_zero]

/-- Classes only see an element modulo `loopAnnihilator`. -/
theorem inducedTmul_eq_of_sub_mem
    (hI : ∀ r ∈ cyclotomicIdeal P n a, ∀ y : Y, ((1 : S) ⊗ₜ[k] r) • y = 0)
    {z z' : SizeAlgebra P (n + 1)} (h : z - z' ∈ loopAnnihilator P n a) (σ : S) (y : Y) :
    inducedTmul (rightStrand P S n i) (σ ⊗ₜ z) y =
      inducedTmul (rightStrand P S n i) (σ ⊗ₜ z') y := by
  rw [show σ ⊗ₜ[k] z = σ ⊗ₜ (z - z') + σ ⊗ₜ z' by rw [← TensorProduct.tmul_add, sub_add_cancel],
    inducedTmul_add, inducedTmul_eq_zero hI h, zero_add]

variable (a) in
/-- The map from the strand on the left to the strand on the right. -/
theorem exists_loopMap (i : I)
    (hI : ∀ r ∈ cyclotomicIdeal P n a, ∀ y : Y, ((1 : S) ⊗ₜ[k] r) • y = 0) :
    ∃ Φ : Induced (leftStrand P S n i) Y →ₗ[S ⊗[k] SizeAlgebra P (n + 1)]
        Induced (rightStrand P S n i) Y,
      ∀ z y, Φ (inducedTmul (leftStrand P S n i) z y) =
        inducedTmul (rightStrand P S n i) (z * (1 ⊗ₜ loopHead P n a i)) y := by
  set G : S ⊗[k] SizeAlgebra P (n + 1) := 1 ⊗ₜ loopHead P n a i
  have hsemi : ∀ (x : S ⊗[k] SizeAlgebra P n) (y : Y),
      inducedTmul (rightStrand P S n i) G (x • y) =
        leftStrand P S n i x • inducedTmul (rightStrand P S n i) G y := by
    intro x y
    rw [← inducedTmul_mul_map, smul_inducedTmul]
    induction x using TensorProduct.induction_on generalizing y with
    | zero => rw [map_zero, map_zero, zero_mul, mul_zero]
    | add x x' hx hx' =>
      rw [map_add, map_add, mul_add, add_mul, inducedTmul_add, inducedTmul_add, hx, hx']
    | tmul σ r =>
      rw [baseChangeMap_tmul, baseChangeMap_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, firstColour_apply,
        lastColour_apply, mul_assoc, colour_zero_mul_loopHead]
      refine (inducedTmul_eq_of_sub_mem hI ?_ σ y).symm
      have hG : loopHead P n a i * colour P n i = loopHead P n a i := by
        rw [loopHead, mul_assoc, colour_mul_self]
      rw [(commute_addStrand_colour r i).eq, ← mul_assoc, hG]
      exact shift_mul_loopHead_sub_mem i r
  exact ⟨inducedLift (leftStrand P S n i)
    (AddMonoidHom.mk' (inducedTmul (rightStrand P S n i) G)
      (inducedTmul_add_right (rightStrand P S n i) G)) hsemi,
    fun z y => (inducedLift_inducedTmul _ _ _ z y).trans (smul_inducedTmul _ z G y)⟩

variable {Φ : Induced (leftStrand P S n i) Y →ₗ[S ⊗[k] SizeAlgebra P (n + 1)]
    Induced (rightStrand P S n i) Y}

/-- The last dot commutes with the strand on the right. -/
theorem commute_rightStrand_X (i : I) (x : S ⊗[k] SizeAlgebra P n) :
    rightStrand P S n i x * ((1 : S) ⊗ₜ[k] X P n) =
      ((1 : S) ⊗ₜ[k] X P n) * rightStrand P S n i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | tmul s r =>
    rw [baseChangeMap_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, lastColour_apply,
      ((commute_addStrand_X r).mul_left (commute_X_colour n n i).symm).eq]

/-- The first dot becomes the last one across the intertwiner. -/
theorem inducedTmul_X_zero_mul
    (hI : ∀ r ∈ cyclotomicIdeal P n a, ∀ y : Y, ((1 : S) ⊗ₜ[k] r) • y = 0)
    (z : S ⊗[k] SizeAlgebra P (n + 1)) (y : Y) :
    inducedTmul (rightStrand P S n i)
        (z * ((1 : S) ⊗ₜ[k] X P 0) * ((1 : S) ⊗ₜ[k] loopHead P n a i)) y =
      inducedTmul (rightStrand P S n i)
        (z * ((1 : S) ⊗ₜ[k] loopHead P n a i) * ((1 : S) ⊗ₜ[k] X P n)) y := by
  rw [mul_assoc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← smul_inducedTmul, ← smul_inducedTmul]
  congr 1
  exact inducedTmul_eq_of_sub_mem hI (X_zero_mul_loopHead_sub_mem i) 1 y

/-- Multiples of the intertwiner give classes in the image. -/
theorem inducedTmul_mul_loopHead_mem_range
    (hΦ : ∀ z y, Φ (inducedTmul (leftStrand P S n i) z y) =
      inducedTmul (rightStrand P S n i) (z * (1 ⊗ₜ loopHead P n a i)) y)
    (σ : S) (w : SizeAlgebra P (n + 1)) (y : Y) :
    inducedTmul (rightStrand P S n i) (σ ⊗ₜ (w * loopHead P n a i)) y ∈ LinearMap.range Φ :=
  ⟨inducedTmul (leftStrand P S n i) (σ ⊗ₜ w) y, by
    rw [hΦ, Algebra.TensorProduct.tmul_mul_tmul, mul_one]⟩

set_option maxHeartbeats 800000 in
/-- The cokernel of the map is killed by the cyclotomic polynomial. -/
theorem bottom_smul_quotient_eq_zero [Module k Y] [IsScalarTower k (S ⊗[k] SizeAlgebra P n) Y]
    (hI : ∀ r ∈ cyclotomicIdeal P n a, ∀ y : Y, ((1 : S) ⊗ₜ[k] r) • y = 0)
    (hΦ : ∀ z y, Φ (inducedTmul (leftStrand P S n i) z y) =
      inducedTmul (rightStrand P S n i) (z * (1 ⊗ₜ loopHead P n a i)) y)
    (x : Induced (rightStrand P S n i) Y ⧸ LinearMap.range Φ) :
    ((1 : S) ⊗ₜ[k] bottom (n := n + 1) P a) • x = 0 := by
  obtain ⟨c, hc, hu, -⟩ := exists_baseChange_basis _ (exists_lastColour_basis (P := P) (n := n) i) S
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    ← sum_inducedCoord _ c hc _ hu x, Finsupp.sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_inducedTmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  obtain ⟨w, hw⟩ := exists_bottom_mul_lastWord_sub_mem (P := P) (a := a) i j
  rw [inducedTmul_eq_of_sub_mem hI hw 1]
  exact inducedTmul_mul_loopHead_mem_range hΦ 1 w _

/-- A quotient of the induced module that is killed by the cyclotomic polynomial has finite
dimension. -/
theorem finiteDimensional_of_surjective_rightStrand [Module k Y]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P n) Y] [FiniteDimensional k Y]
    (ha : ∀ j, ∃ N, a j = Polynomial.X ^ N)
    {C : Type (max u v)} [AddCommGroup C] [Module (S ⊗[k] SizeAlgebra P (n + 1)) C] [Module k C]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) C]
    (hC : ∀ x : C, ((1 : S) ⊗ₜ[k] bottom (n := n + 1) P a) • x = 0)
    (q : Induced (rightStrand P S n i) Y →ₗ[S ⊗[k] SizeAlgebra P (n + 1)] C)
    (hq : Function.Surjective q) : FiniteDimensional k C := by
  have := finiteDimensional_of_powers (P := P) ha (n + 1)
  have hcyc : FiniteDimensional k
      (SizeAlgebra P (n + 1) ⧸ (cyclotomicIdeal P (n + 1) a).restrictScalars k) :=
    LinearEquiv.finiteDimensional
      (Submodule.Quotient.restrictScalarsEquiv k (cyclotomicIdeal P (n + 1) a)).symm
  refine finiteDimensional_of_surjective_induced ((cyclotomicIdeal P (n + 1) a).restrictScalars k)
    (TensorProduct.mk k S (SizeAlgebra P (n + 1)) 1) (fun w => ?_)
    (fun z hz x => smul_eq_zero_of_mem_cyclotomicIdeal hC hz x) q hq
  induction w using TensorProduct.induction_on with
  | zero => rw [zero_mul]; exact zero_mem _
  | add w w' hw hw' => rw [add_mul]; exact add_mem hw hw'
  | tmul σ z =>
    refine Submodule.subset_span ⟨(z, σ ⊗ₜ[k] (1 : SizeAlgebra P n)), ?_⟩
    show ((1 : S) ⊗ₜ[k] z) * rightStrand P S n i (σ ⊗ₜ 1) =
      (σ ⊗ₜ[k] z) * rightStrand P S n i ((1 : S) ⊗ₜ 1)
    rw [baseChangeMap_tmul, baseChangeMap_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The map between the induced modules is injective when its cokernel has finite dimension: both
are free of one rank over the polynomials in the distinguished dot. -/
theorem injective_loopMap [Module k Y] [IsScalarTower k (S ⊗[k] SizeAlgebra P n) Y]
    [FiniteDimensional k Y]
    (hI : ∀ r ∈ cyclotomicIdeal P n a, ∀ y : Y, ((1 : S) ⊗ₜ[k] r) • y = 0)
    (hΦ : ∀ z y, Φ (inducedTmul (leftStrand P S n i) z y) =
      inducedTmul (rightStrand P S n i) (z * (1 ⊗ₜ loopHead P n a i)) y)
    (hfin : FiniteDimensional k (Induced (rightStrand P S n i) Y ⧸ LinearMap.range Φ)) :
    Function.Injective Φ := by
  obtain ⟨E₁, E₀, hψ⟩ := exists_shift_conjugate (φ := rightStrand P S n i)
    (φ₁ := leftStrand P S n i) (LinearEquiv.refl k Y) _
    (exists_baseChange_basis _ (exists_lastColour_basis (P := P) (n := n) i) S) _
    (exists_baseChange_basis _ (exists_firstColour_basis (P := P) (n := n) i) S)
    (x₀ := (1 : S) ⊗ₜ[k] X P n) (x₁ := (1 : S) ⊗ₜ[k] X P 0)
    (fun q => by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, lastWord_mul_X])
    (fun q => by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, firstWord_mul_X])
    (commute_rightStrand_X i) Φ hΦ (inducedTmul_X_zero_mul hI)
  exact injective_of_shift_conjugate Φ E₁ E₀ hψ hfin

end induced

/-- The strand on the right has a splitting. -/
theorem hasRightSplitting_rightStrand (i : I) :
    HasRightSplitting (rightStrand P S n i) := by
  obtain ⟨c, hc, hu, -⟩ := exists_lastColour_basis (P := P) (n := n) i
  exact (hasRightSplitting_of_basis (fun j => lastWord P n i j) c hc hu).baseChange S

/-- The strand on the left has a splitting. -/
theorem hasRightSplitting_leftStrand (i : I) :
    HasRightSplitting (leftStrand P S n i) := by
  obtain ⟨c, hc, hu, -⟩ := exists_firstColour_basis (P := P) (n := n) i
  exact (hasRightSplitting_of_basis (fun j => firstWord P n i j) c hc hu).baseChange S

variable {M : Type (max u v)} [AddCommGroup M] [Module (S ⊗[k] SizeAlgebra P (n + 1)) M] [Module k M]
  [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) M]

set_option maxHeartbeats 800000 in
/-- **The short resolution**: a module killed by the cyclotomic polynomial, of projective
dimension at most one more than that of the part of last colour `i`, with the maps to and from `M`
that compose to the colour `i`. -/
theorem exists_resolution_of_bottom (ha : ∀ j, ∃ N, a j = Polynomial.X ^ N) (i : I)
    [FiniteDimensional k M]
    (hbot : ∀ x : M, ((1 : S) ⊗ₜ[k] bottom (n := n + 1) P a) • x = 0) (b : ℕ)
    (hY : HasProjectiveDimensionLT (ModuleCat.of (S ⊗[k] SizeAlgebra P n)
      (restricted (rightStrand P S n i) M)) (b + 1)) :
    ∃ (C : Type (max u v)) (_ : AddCommGroup C) (_ : Module (S ⊗[k] SizeAlgebra P (n + 1)) C)
      (_ : Module k C) (_ : IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) C)
      (r : C →ₗ[S ⊗[k] SizeAlgebra P (n + 1)] M) (f : M →ₗ[k] C),
      HasProjectiveDimensionLT (ModuleCat.of (S ⊗[k] SizeAlgebra P (n + 1)) C) (b + 2) ∧
      (∀ y : C, ((1 : S) ⊗ₜ[k] bottom (n := n + 1) P a) • y = 0) ∧
      (∀ x, r (f x) = ((1 : S) ⊗ₜ[k] colour (n := n + 1) P n i) • x) ∧
      (∀ (s : SizeAlgebra P n) x, f (((1 : S) ⊗ₜ[k] addStrand P n s) • x) =
        ((1 : S) ⊗ₜ[k] addStrand P n s) • f x) ∧
      ∀ (σ : S) x, f ((σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • x) =
        (σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • f x := by
  let φ₀ := rightStrand P S n i
  let Y := restricted φ₀ M
  have hI : ∀ r ∈ cyclotomicIdeal P n a, ∀ y : Y, ((1 : S) ⊗ₜ[k] r) • y = 0 :=
    fun r hr y => Subtype.ext (by
      rw [coe_smul_restricted, baseChangeMap_tmul]
      exact smul_eq_zero_of_mem_cyclotomicIdeal hbot
        (Ideal.mul_mem_right _ _ (addStrand_mem_cyclotomicIdeal hr)) y.1)
  obtain ⟨Φ, hΦ⟩ := exists_loopMap a i hI
  have hC := bottom_smul_quotient_eq_zero hI hΦ
  have hfin := finiteDimensional_of_surjective_rightStrand ha hC (LinearMap.range Φ).mkQ
    (Submodule.mkQ_surjective _)
  have hinj := injective_loopMap hI hΦ hfin
  have hpd : HasProjectiveDimensionLT (ModuleCat.of (S ⊗[k] SizeAlgebra P (n + 1))
      (Induced φ₀ Y ⧸ LinearMap.range Φ)) (b + 2) := by
    refine hasProjectiveDimensionLT_of_surjective (LinearMap.range Φ).mkQ
      (Submodule.mkQ_surjective _) (b + 1) ?_ ?_
    · rw [Submodule.ker_mkQ]
      exact hasProjectiveDimensionLT_of_retract
        (LinearEquiv.ofInjective Φ hinj).symm.toLinearMap
        (LinearEquiv.ofInjective Φ hinj).toLinearMap
        (LinearEquiv.ofInjective Φ hinj).apply_symm_apply _
        (hasProjectiveDimensionLT_induced _ (hasRightSplitting_leftStrand i) Y b hY)
    · have := hasProjectiveDimensionLT_induced _ (hasRightSplitting_rightStrand i) Y b hY
      exact hasProjectiveDimensionLT_of_ge _ (b + 1) _ (by omega)
  have hG : ∀ x : M, ((1 : S) ⊗ₜ[k] loopHead P n a i) • x = 0 := fun x =>
    smul_eq_zero_of_mem_cyclotomicIdeal hbot
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ bottom_mem_cyclotomicIdeal)) x
  obtain ⟨r, f, hrf, hfsmul⟩ := exists_maps_quotient id Φ _ hΦ hG
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, r, f, hpd, hC,
    fun x => ?_, fun s => ?_, fun σ => ?_⟩
  · rw [hrf]
    exact congrArg (fun z => ((1 : S) ⊗ₜ[k] z) • x) (lastColour_one i)
  · refine hfsmul _ (1 ⊗ₜ s) ?_ ?_
    · show (1 : S) ⊗ₜ[k] lastColour P n i s = _ * ((1 : S) ⊗ₜ[k] lastColour P n i 1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, lastColour_one, lastColour_apply]
    · show ((1 : S) ⊗ₜ[k] lastColour P n i 1) * _ = _ * ((1 : S) ⊗ₜ[k] lastColour P n i 1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, lastColour_one,
        (commute_addStrand_colour s i).eq]
  · refine hfsmul _ (σ ⊗ₜ 1) ?_ ?_
    · show σ ⊗ₜ[k] lastColour P n i 1 = _ * ((1 : S) ⊗ₜ[k] lastColour P n i 1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    · show ((1 : S) ⊗ₜ[k] lastColour P n i 1) * _ = _ * ((1 : S) ⊗ₜ[k] lastColour P n i 1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, one_mul, mul_one]

end FloerLinks.Webster.QuiverHecke

end
