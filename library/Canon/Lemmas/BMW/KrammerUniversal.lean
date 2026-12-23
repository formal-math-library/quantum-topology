import Canon.Lemmas.BMW.KrammerModule
import Canon.Lemmas.LawrenceKrammer.KrammerFamily

/-!
# Maps from the Lawrence–Krammer module to the Birman–Murakami–Wenzl algebra

With the parameters of Zinno's theorem (`BMWAlgebraB.KrammerParams`), the rescaled generators
`κ⁻¹ g i` and `q² t m κ e i` of the Birman–Murakami–Wenzl algebra form a Krammer family
(`LawrenceKrammer.KrammerFamily`). By the universal property of the Lawrence–Krammer module,
every element `y = e 0 * y₀` of the algebra with `g i * y = κ y` for all `i ≥ 2` is therefore
the image of the basis vector `v_{0,1}` under a linear map `BMWAlgebraB.krammerLift` from the
Lawrence–Krammer module to the algebra which intertwines the action `BMWAlgebraB.krammerAction`
of the generators `g i` on the module and left multiplication by them (`BMWAlgebraB.krammerLift_g`).
-/

namespace BMWAlgebraB

open LawrenceKrammer

open scoped Matrix

variable {R : Type*} [CommRing R]

/-- The rescaled crossing generators `κ⁻¹ g i` of the Birman–Murakami–Wenzl algebra on `n`
strands, as a family of units indexed by all natural numbers: the members of index
`i ≥ n - 1` are `1`. -/
def krammerS (κ l m : Rˣ) (n : ℕ) (i : ℕ) : (BMWAlgebraB R l m n)ˣ :=
  if h : i < n - 1 then
    Units.map (algebraMap R (BMWAlgebraB R l m n) : R →* BMWAlgebraB R l m n) κ⁻¹ * g l m ⟨i, h⟩
  else 1

/-- The rescaled cup–cap generators `q² t m κ e i` of the Birman–Murakami–Wenzl algebra on `n`
strands, as a family indexed by all natural numbers: the members of index `i ≥ n - 1` are
`0`. -/
def krammerC (κ t q l m : Rˣ) (n : ℕ) (i : ℕ) : BMWAlgebraB R l m n :=
  if h : i < n - 1 then ((q ^ 2 * t * m * κ : Rˣ) : R) • e l m ⟨i, h⟩ else 0

variable {κ t q l m : Rˣ} {n : ℕ}

/-- The member `i < n - 1` of the family `krammerS` is `κ⁻¹ g i`. -/
theorem coe_krammerS {i : ℕ} (hi : i < n - 1) :
    (krammerS κ l m n i : BMWAlgebraB R l m n) =
      ((κ⁻¹ : Rˣ) : R) • (g l m ⟨i, hi⟩ : BMWAlgebraB R l m n) := by
  rw [krammerS, dif_pos hi, Units.val_mul, Algebra.smul_def]
  rfl

/-- The member `i < n - 1` of the family `krammerC` is `q² t m κ e i`. -/
theorem krammerC_of_lt {i : ℕ} (hi : i < n - 1) :
    krammerC κ t q l m n i = ((q : R) ^ 2 * t * m * κ) • e l m ⟨i, hi⟩ := by
  rw [krammerC, dif_pos hi, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]

/-- With the parameters of Zinno's theorem, the rescaled generators of the
Birman–Murakami–Wenzl algebra form a Krammer family. -/
theorem krammerFamily (h : KrammerParams κ t q l m) (n : ℕ) :
    KrammerFamily (q : R) (t : R) (krammerS κ l m n) (krammerC κ t q l m n) n := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hκ : (κ : R) * ((κ⁻¹ : Rˣ) : R) = 1 := Units.mul_inv κ
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  refine ⟨⟨fun i j hij hj => Units.ext ?_, fun i hi => Units.ext ?_⟩, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_,
    fun i j hij hj => ?_⟩
  · rw [Units.val_mul, Units.val_mul, coe_krammerS (show i < n - 1 by omega), coe_krammerS hj,
      smul_mul_smul_comm, smul_mul_smul_comm, g_comm l m ⟨i, _⟩ ⟨j, hj⟩ hij]
  · simp only [Units.val_mul, coe_krammerS (show i < n - 1 by omega), coe_krammerS hi,
      smul_mul_assoc, mul_smul_comm, g_braid l m ⟨i, _⟩ ⟨i + 1, hi⟩ rfl]
  · have hi' : i < n - 1 := by omega
    rw [coe_krammerS hi', krammerC_of_lt hi', smul_mul_smul_comm, g_mul_g,
      Algebra.algebraMap_eq_smul_one]
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> grind
  · have hi' : i < n - 1 := by omega
    rw [coe_krammerS hi', krammerC_of_lt hi', smul_mul_smul_comm, g_mul_e]
    simp only [smul_smul]
    match_scalars
    grind
  · have hi' : i < n - 1 := by omega
    have hi'' : i + 1 < n - 1 := by omega
    rw [coe_krammerS hi'', krammerC_of_lt hi']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      e_g_e l m ⟨i, hi'⟩ ⟨i + 1, hi''⟩ (Or.inl rfl)]
    match_scalars
    grind
  · have hi' : i < n - 1 := by omega
    have hi'' : i + 1 < n - 1 := by omega
    rw [coe_krammerS hi', coe_krammerS hi'', krammerC_of_lt hi', krammerC_of_lt hi'']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      g_g_e l m ⟨i, hi'⟩ ⟨i + 1, hi''⟩ (Or.inl rfl),
      e_g_g l m ⟨i + 1, hi''⟩ ⟨i, hi'⟩ (Or.inr rfl)]
    match_scalars
    grind
  · have hi' : i < n - 1 := by omega
    have hi'' : i + 1 < n - 1 := by omega
    rw [coe_krammerS hi', coe_krammerS hi'', krammerC_of_lt hi', krammerC_of_lt hi'']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      g_g_e l m ⟨i, hi'⟩ ⟨i + 1, hi''⟩ (Or.inl rfl)]
    match_scalars
    grind
  · have hi' : i < n - 1 := by omega
    have hj' : j < n - 1 := by omega
    rw [coe_krammerS hi', krammerC_of_lt hj']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, g_e_comm l m ⟨i, hi'⟩ ⟨j, hj'⟩ hij,
      mul_comm]
  · have hi' : i < n - 1 := by omega
    have hj' : j < n - 1 := by omega
    rw [coe_krammerS hj', krammerC_of_lt hi']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, e_g_comm l m ⟨i, hi'⟩ ⟨j, hj'⟩ hij,
      mul_comm]

/-- The linear map from the Lawrence–Krammer module to the Birman–Murakami–Wenzl algebra that
sends the basis vector `v_{j,k}` to `s_{j-1} ⋯ s_0 s_{k-1} ⋯ s_1 y`, where `s_i = κ⁻¹ g i`; in
particular it sends `v_{0,1}` to `y`. -/
noncomputable def krammerLift (κ l m : Rˣ) (n : ℕ) (y : BMWAlgebraB R l m n) :
    (Pair n → R) →ₗ[R] BMWAlgebraB R l m n :=
  krammerMap R (krammerS κ l m n) y n

/-- The map `krammerLift` sends the basis vector `v_{0,1}` to `y`. -/
theorem krammerLift_single (y : BMWAlgebraB R l m n) (β : Pair n) (h0 : (β.1.1 : ℕ) = 0)
    (h1 : (β.1.2 : ℕ) = 1) : krammerLift κ l m n y (Pi.single β 1) = y := by
  rw [krammerLift, krammerMap_single, h0, h1, vec_zero_one]

/-- An element of the form `e 0 * y₀` is in the image of the member of index `0` of the family
`krammerC`. -/
theorem krammerC_zero_smul (hn : 0 < n - 1) (y₀ : BMWAlgebraB R l m n) :
    krammerC κ t q l m n 0 • (capScalar κ t q m • y₀) = e l m ⟨0, hn⟩ * y₀ := by
  rw [krammerC_of_lt hn, smul_eq_mul, smul_mul_smul_comm, mul_comm, capScalar_mul, one_smul]

/-- The map `krammerLift` attached to an element `y = e 0 * y₀` such that `g i * y = κ y` for
all `i ≥ 2` intertwines the action of the generator `g i` on the Lawrence–Krammer module and
left multiplication by `g i`. -/
theorem krammerLift_g (h : KrammerParams κ t q l m) {hn : 0 < n - 1} (y₀ : BMWAlgebraB R l m n)
    (hy : ∀ i : Fin (n - 1), 2 ≤ i.val →
      (g l m i : BMWAlgebraB R l m n) * (e l m ⟨0, hn⟩ * y₀) = (κ : R) • (e l m ⟨0, hn⟩ * y₀))
    (i : Fin (n - 1)) (x : Pair n → R) :
    krammerLift κ l m n (e l m ⟨0, hn⟩ * y₀) (krammerAction h n (g l m i) x) =
      g l m i * krammerLift κ l m n (e l m ⟨0, hn⟩ * y₀) x := by
  have hy' : ∀ i, 2 ≤ i → i + 1 < n → krammerS κ l m n i •
      (krammerC κ t q l m n 0 • (capScalar κ t q m • y₀)) =
        krammerC κ t q l m n 0 • (capScalar κ t q m • y₀) := by
    intro i hi hin
    have hi' : i < n - 1 := by omega
    rw [krammerC_zero_smul hn, Units.smul_def, coe_krammerS hi', smul_eq_mul, smul_mul_assoc,
      hy ⟨i, hi'⟩ hi, smul_smul, Units.inv_mul, one_smul]
  have key := (krammerFamily h n).krammerMap_mulVec (capScalar κ t q m • y₀) hy' i x
  rw [krammerC_zero_smul hn] at key
  rw [krammerAction_g_apply, map_smul, krammerLift, key, Units.smul_def, coe_krammerS i.isLt,
    smul_eq_mul, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul]

end BMWAlgebraB
