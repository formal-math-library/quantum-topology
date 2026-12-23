/-
The decomposition of `GL₂` of the rational adeles into unipotent, diagonal and compact factors.
-/
import Canon.Lemmas.ComplementaryLemmas.GLTwoIwasawa.CompactTrace
import Canon.Lemmas.ComplementaryLemmas.GLTwoIwasawa.FiniteAdele
import Canon.Lemmas.ComplementaryLemmas.GLTwoIwasawa.Height
import Canon.NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.TraceFormula
import Canon.RepresentationTheory.Smooth.Admissible

/-!
# `GL₂` of the rational adeles

For the group `K = O(2) × ∏_p GL₂(ℤ_p)`:

* `ComplementaryLemmas.GLTwoIwasawa.isMaximalCompact_ratAdelicMaximalCompact`: `K` is maximal compact.
* `ComplementaryLemmas.GLTwoIwasawa.exists_eq_mul_mem`: every matrix is `n(x) d(a₁, a₂) k` with `k ∈ K`.
* `ComplementaryLemmas.GLTwoIwasawa.existsUnique_ratHeight`: there is one continuous function that takes
  the value `log |a₁| - log |a₂|` at `n(x) d(a₁, a₂) k`.
-/

open IsDedekindDomain NumberField Matrix Matrix.GeneralLinearGroup MeasureTheory
open NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.TraceFormula

noncomputable section

namespace ComplementaryLemmas.GLTwoIwasawa

/-- The matrix `(s -t; c d)` of determinant one. -/
def ofBottomRow {A : Type*} [CommRing A] (s t c d : A) (h : s * d + t * c = 1) : GL (Fin 2) A :=
  ⟨!![s, -t; c, d], !![d, t; -c, s], by
    rw [mul_fin_two, one_fin_two]
    congr <;> first | linear_combination h | ring, by
    rw [mul_fin_two, one_fin_two]
    congr <;> first | linear_combination h | ring⟩

/-- A matrix whose lower row is a multiple of the lower row of a matrix of determinant one is the
product of an upper triangular matrix and that matrix. -/
theorem exists_eq_mul_ofBottomRow {A : Type*} [CommRing A] {g : GL (Fin 2) A} {s t c d : A}
    (h : s * d + t * c = 1) {a : Aˣ} (hc : g 1 0 = a * c) (hd : g 1 1 = a * d) :
    ∃ (x : A) (a₁ a₂ : Aˣ),
      g = upperRightHom x * diagonalOfUnits A a₁ a₂ * ofBottomRow s t c d h := by
  have hb : g * (ofBottomRow s t c d h)⁻¹ ∈ borelGLTwo A := by
    change (g : Matrix (Fin 2) (Fin 2) A) * !![d, t; -c, s] ∈ {m | m 1 0 = 0}
    simp [mul_apply, hc, hd]
    ring
  obtain ⟨x, hx⟩ := exists_eq_upperRightHom_mul ⟨_, hb⟩
  exact ⟨x, _, _, by rw [← hx, inv_mul_cancel_right]⟩

/-- The infinite adeles of `ℚ` are the real numbers. -/
def infiniteEquiv : InfiniteAdeleRing ℚ ≃+* ℝ :=
  RingEquiv.ofBijective infiniteAdeleToReal
    ⟨infiniteAdeleToReal_injective, infiniteAdeleHomeomorphReal.surjective⟩

/-- The relation between the entries of `rotationMatrix`. -/
theorem rotation_relation {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) {s t c d : FiniteAdeleRing ℤ ℚ}
    (h : s * d + t * c = 1) : ((infiniteEquiv.symm x, s) : AdeleRing ℤ ℚ) *
      (infiniteEquiv.symm x, d) + (infiniteEquiv.symm y, t) * (infiniteEquiv.symm y, c) = 1 :=
  Prod.ext (by
    change infiniteEquiv.symm x * infiniteEquiv.symm x +
      infiniteEquiv.symm y * infiniteEquiv.symm y = 1
    rw [← map_mul, ← map_mul, ← map_add, ← pow_two, ← pow_two, hxy, map_one]) h

/-- The adelic matrix with the rotation `(x -y; y x)` at the real place and `(s -t; c d)` at the
finite places. -/
def rotationMatrix {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) {s t c d : FiniteAdeleRing ℤ ℚ}
    (h : s * d + t * c = 1) : GL (Fin 2) (AdeleRing ℤ ℚ) :=
  ofBottomRow _ _ _ _ (rotation_relation hxy h)

/-- The real component of `rotationMatrix` is the rotation. -/
theorem adeleRealMatrix_rotationMatrix {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1)
    {s t c d : FiniteAdeleRing ℤ ℚ} (h : s * d + t * c = 1) :
    adeleRealMatrix (rotationMatrix hxy h).1 = !![x, -y; y, x] := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [infiniteEquiv.apply_symm_apply _,
    (map_neg infiniteEquiv _).trans (congrArg _ (infiniteEquiv.apply_symm_apply _)),
    infiniteEquiv.apply_symm_apply _, infiniteEquiv.apply_symm_apply _]

/-- The matrix `rotationMatrix` lies in the maximal compact subgroup if its finite components are
integral. -/
theorem rotationMatrix_mem {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) {s t c d : FiniteAdeleRing ℤ ℚ}
    (h : s * d + t * c = 1) (hs : s ∈ finiteIntegralSubring) (ht : t ∈ finiteIntegralSubring)
    (hc : c ∈ finiteIntegralSubring) (hd : d ∈ finiteIntegralSubring) :
    rotationMatrix hxy h ∈ ratAdelicMaximalCompact := by
  refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [hs, neg_mem ht, hc, hd]
  · fin_cases i <;> fin_cases j
    exacts [hd, ht, neg_mem hc, hs]
  · refine (congrArg (fun m => mᵀ * m) (adeleRealMatrix_rotationMatrix hxy h)).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> first | linear_combination hxy | ring

/-- **The Iwasawa decomposition** `GL₂(𝔸_ℚ) = N D K` for `K = O(2) × ∏_p GL₂(ℤ_p)`. -/
theorem exists_eq_mul_mem (g : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    ∃ (x : AdeleRing ℤ ℚ) (a₁ a₂ : (AdeleRing ℤ ℚ)ˣ), ∃ k ∈ ratAdelicMaximalCompact,
      g = upperRightHom x * diagonalOfUnits (AdeleRing ℤ ℚ) a₁ a₂ * k := by
  have h : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
    have := congrArg (fun m : GL (Fin 2) (AdeleRing ℤ ℚ) => m 1 1) (mul_inv_cancel g)
    rwa [GeneralLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at this
  obtain ⟨a, c, d, s, t, hc, hd, hst, hi⟩ := exists_unit_mul_integral (congrArg Prod.snd h)
  set e := infiniteEquiv
  set C : ℝ := e (g 1 0).1 with hC
  set D : ℝ := e (g 1 1).1 with hD
  have hr : 0 < C ^ 2 + D ^ 2 := by
    have h1 : C * e (g⁻¹ 0 1).1 + D * e (g⁻¹ 1 1).1 = 1 := by
      rw [hC, hD, ← map_mul, ← map_mul, ← map_add]
      exact (congrArg (fun z : AdeleRing ℤ ℚ => e z.1) h).trans (map_one e)
    by_contra h0
    have hC0 : C = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
    have hD0 : D = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
    simp [hC0, hD0] at h1
  set r := √(C ^ 2 + D ^ 2)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hr2 : r ^ 2 = C ^ 2 + D ^ 2 := Real.sq_sqrt hr.le
  let a₂ : (AdeleRing ℤ ℚ)ˣ := ⟨(e.symm r, a), (e.symm r⁻¹, ((a⁻¹ : (FiniteAdeleRing ℤ ℚ)ˣ) : _)),
    Prod.ext (by change e.symm r * e.symm r⁻¹ = 1; rw [← map_mul, mul_inv_cancel₀ hr0, map_one])
      a.mul_inv,
    Prod.ext (by change e.symm r⁻¹ * e.symm r = 1; rw [← map_mul, inv_mul_cancel₀ hr0, map_one])
      a.inv_mul⟩
  have hxy : (D / r) ^ 2 + (C / r) ^ 2 = 1 := by
    field_simp
    linarith
  obtain ⟨x, a₁, a₂, hg⟩ := exists_eq_mul_ofBottomRow (rotation_relation hxy hst) (g := g) (a := a₂)
    (Prod.ext (by
      change (g 1 0).1 = e.symm r * e.symm (C / r)
      rw [← map_mul, mul_div_cancel₀ _ hr0, hC, e.symm_apply_apply]) hc)
    (Prod.ext (by
      change (g 1 1).1 = e.symm r * e.symm (D / r)
      rw [← map_mul, mul_div_cancel₀ _ hr0, hD, e.symm_apply_apply]) hd)
  exact ⟨x, a₁, a₂, _, rotationMatrix_mem hxy hst (fun w => (hi w).2.2.1) (fun w => (hi w).2.2.2)
    (fun w => (hi w).1) fun w => (hi w).2.1, hg⟩

/-- The image of a compact subgroup under a continuous homomorphism of rings is compact. -/
theorem isCompact_map {A B : Type*} [CommRing A] [TopologicalSpace A] [CommRing B]
    [TopologicalSpace B] {φ : A →+* B} (hφ : Continuous φ) {L : Subgroup (GL (Fin 2) A)}
    (hL : IsCompact (L : Set (GL (Fin 2) A))) :
    IsCompact (L.map (GeneralLinearGroup.map φ) : Set (GL (Fin 2) B)) :=
  hL.image (Units.continuous_iff.2
    ⟨(Units.continuous_val (M := Matrix (Fin 2) (Fin 2) A)).matrix_map hφ,
      (Units.continuous_coe_inv (M := Matrix (Fin 2) (Fin 2) A)).matrix_map hφ⟩)

/-- The component of a finite adele at a prime, as a `p`-adic number. -/
def padicComponent (w : HeightOneSpectrum ℤ) :
    FiniteAdeleRing ℤ ℚ →+* ℚ_[Rat.HeightOneSpectrum.primesEquiv w] :=
  ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).toAlgEquiv.toRingEquiv : _ →+* _).comp
    (RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum ℤ => w.adicCompletion ℚ) w)

/-- The component of an adele at a prime is continuous. -/
theorem continuous_padicComponent (w : HeightOneSpectrum ℤ) :
    Continuous ((padicComponent w).comp adeleFiniteHom) :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).continuous.comp
    ((RestrictedProduct.continuous_eval w).comp continuous_snd)

/-- The component of `rotationMatrix` at a prime. -/
theorem map_rotationMatrix (w : HeightOneSpectrum ℤ) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1)
    {s t c d : FiniteAdeleRing ℤ ℚ} (h : s * d + t * c = 1) :
    (GeneralLinearGroup.map ((padicComponent w).comp adeleFiniteHom) (rotationMatrix hxy h)).1 =
      !![padicComponent w s, -padicComponent w t; padicComponent w c, padicComponent w d] := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [rfl, map_neg (padicComponent w) t, rfl, rfl]

/-- `O(2) × ∏_p GL₂(ℤ_p)` is a maximal compact subgroup of `GL₂(𝔸_ℚ)`. -/
theorem isMaximalCompact_ratAdelicMaximalCompact : ratAdelicMaximalCompact.IsMaximalCompact := by
  refine ⟨isCompact_ratAdelicMaximalCompact, fun L hL hK => le_antisymm (fun g hg => ?_) hK⟩
  have hi {g : GL (Fin 2) (AdeleRing ℤ ℚ)} (hg : g ∈ L) : IsIntegralMatrix g := fun i j w => by
    have key {s t c d : FiniteAdeleRing ℤ ℚ} (h : s * d + t * c = 1)
        (hs : s ∈ finiteIntegralSubring) (ht : t ∈ finiteIntegralSubring)
        (hc : c ∈ finiteIntegralSubring) (hd : d ∈ finiteIntegralSubring) :=
      Subgroup.mem_map_of_mem (GeneralLinearGroup.map ((padicComponent w).comp adeleFiniteHom))
        (hK (rotationMatrix_mem (x := 1) (y := 0) (by norm_num) h hs ht hc hd))
    exact (mem_ratAdicCompletionIntegers_iff w _).2 (norm_apply_le_one
      (isCompact_map (continuous_padicComponent w) hL)
      ⟨_, key (s := 1) (t := -1) (c := 0) (d := 1) (by ring) (one_mem _) (neg_mem (one_mem _))
        (zero_mem _) (one_mem _), (map_rotationMatrix w _ _).trans (by simp)⟩
      ⟨_, key (s := 1) (t := 0) (c := 1) (d := 1) (by ring) (one_mem _) (zero_mem _) (one_mem _)
        (one_mem _), (map_rotationMatrix w _ _).trans (by simp)⟩
      ⟨_, key (s := 1) (t := 1) (c := 1) (d := 0) (by ring) (one_mem _) (one_mem _) (one_mem _)
        (zero_mem _), (map_rotationMatrix w _ _).trans (by simp)⟩
      (Subgroup.mem_map_of_mem (GeneralLinearGroup.map _) hg) i j)
  exact ⟨hi hg, hi (L.inv_mem hg), transpose_mul_self_eq_one_of_mem
    (isCompact_map continuous_adeleReal (φ := adeleRealHom) hL) (fun x y hxy => ⟨_,
      Subgroup.mem_map_of_mem (GeneralLinearGroup.map adeleRealHom)
        (hK (rotationMatrix_mem hxy (s := 1) (t := 0) (c := 0) (d := 1) (by ring) (one_mem _)
          (zero_mem _) (zero_mem _) (one_mem _))), adeleRealMatrix_rotationMatrix hxy _⟩)
    (Subgroup.mem_map_of_mem (GeneralLinearGroup.map adeleRealHom) hg)⟩

/-- **The height on `GL₂(𝔸_ℚ)`**: there is one continuous function that vanishes on
`O(2) × ∏_p GL₂(ℤ_p)` and grows by `log |a₁| - log |a₂|` under multiplication by `n(x) d(a₁, a₂)` on
the left. -/
theorem existsUnique_ratHeight : ∃! h : GL (Fin 2) (AdeleRing ℤ ℚ) → ℝ, Continuous h ∧
    (∀ x a₁ a₂ g, h (upperRightHom x * diagonalOfUnits (AdeleRing ℤ ℚ) a₁ a₂ * g) =
      Real.log (distribHaarChar (AdeleRing ℤ ℚ) a₁) -
        Real.log (distribHaarChar (AdeleRing ℤ ℚ) a₂) + h g) ∧
      ∀ k ∈ ratAdelicMaximalCompact, h k = 0 :=
  existsUnique_height_log isCompact_ratAdelicMaximalCompact exists_eq_mul_mem

end ComplementaryLemmas.GLTwoIwasawa
