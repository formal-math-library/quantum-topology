/-
The normalised holonomy is bounded by a tower.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.HolonomyFrame
import Canon.Lemmas.LowDimensionalTopology.MoveBound.RigidHolonomy.Bound

/-!
# The normalised holonomy

Let the group of cusp data be presented on at most `K` generators with relators, meridians and
longitudes of length at most `K`.  In a frame of one cusp where one generator has upper left entry
zero the generators, a frame of every cusp, the cusp parameters and the inverses of their imaginary
parts are at most a tower of height four: the holonomy is a rigid root of the equations of the
presentation and of parabolicity of the meridians.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_holonomy`
-/

noncomputable section

open Canon Canon.UpperHalfSpace3 LowDimensionalTopology.RootBound LowDimensionalTopology.RigidHolonomy
open MvPolynomial (aeval rename)
open scoped MatrixGroups ComplexConjugate

namespace LowDimensionalTopology.Tower

/-- Relations in the group are relations up to sign between the matrices of a frame. -/
theorem eq_or_eq_neg_conj {a M X : SL(2, ℂ)}
    (h : toIsometryEquiv (a * M * a⁻¹) = toIsometryEquiv X) :
    M = a⁻¹ * X * a ∨ M = -(a⁻¹ * X * a) := by
  have h' : toIsometryEquiv M = toIsometryEquiv (a⁻¹ * X * a) := by
    rw [toIsometryEquiv.map_mul, toIsometryEquiv.map_mul, ← h, ← toIsometryEquiv.map_mul,
      ← toIsometryEquiv.map_mul]
    congr 1
    group
  exact eq_or_eq_neg_of_toIsometryEquiv_eq h'

/-- The bound of the root is below a tower of height four. -/
theorem bound_le {n K : ℕ} (hn : n ≤ K) :
    2 * 2 ^ (2 * K) * Diagram.iteratedExp 3 (8 * (8 * n + (2 * K + 4) + 1)) ^ (2 * K + 1) ≤
      Diagram.iteratedExp 4 (K + 9) := by
  set m := 8 * (8 * n + (2 * K + 4) + 1) with hm
  show 2 * 2 ^ (2 * K) * (2 ^ (2 ^ (2 ^ m))) ^ (2 * K + 1) ≤ 2 ^ (2 ^ (2 ^ (2 ^ (K + 9))))
  rw [← pow_succ', ← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  set X := 2 ^ m with hX
  calc 2 * K + 1 + 2 ^ X * (2 * K + 1) = (2 ^ X + 1) * (2 * K + 1) := by ring
    _ ≤ 2 ^ (X + 1) * 2 ^ (2 * K + 1) := Nat.mul_le_mul
        (by rw [pow_succ]; have := Nat.one_le_two_pow (n := X); omega) Nat.lt_two_pow_self.le
    _ = 2 ^ (X + 1 + (2 * K + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 ^ (2 ^ (K + 9))) := Nat.pow_le_pow_right two_pos ?_
  have h1 : 2 * K + 2 ≤ X := (show 2 * K + 2 ≤ m by omega).trans Nat.lt_two_pow_self.le
  have h2 : m + 1 ≤ 2 ^ (K + 9) := by
    have : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  calc X + 1 + (2 * K + 1) ≤ 2 ^ (m + 1) := by rw [pow_succ, ← hX]; omega
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

/-- A number with a small square is small. -/
theorem norm_le_of_sq_le {z : ℂ} {B : ℝ} (hB : 1 ≤ B) (h : ‖z‖ ^ 2 ≤ B) : ‖z‖ ≤ B := by
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

/-- The shift of a frame that clears a diagonal entry. -/
def frameShift (b : SL(2, ℂ)) : ℂ :=
  if b 1 0 = 0 then -(b 0 1 / b 0 0) else -(b 1 1 / b 1 0)

/-- The largest of the bounds. -/
theorem le_two_mul_sq_mul {B E : ℝ} (hB : 1 ≤ B) (hE : 1 ≤ E) :
    E + B ≤ 2 * E ^ 2 * B ∧ E * B ≤ 2 * E ^ 2 * B ∧ B ≤ 2 * E ^ 2 * B := by
  have h1 : E ≤ E * B := le_mul_of_one_le_right (by linarith) hB
  have h2 : B ≤ E * B := le_mul_of_one_le_left (by linarith) hE
  have h3 : E * B ≤ E ^ 2 * B :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hE two_ne_zero) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The bounds at one cusp.**  If the entries of a meridian and a longitude in the frame `b` are
at most `E`, and the nonzero entries of the meridian and the number that separates the two are at
least `1 / B`, then the cleared frame, the parameter and the inverse of its imaginary part are
bounded. -/
theorem bounds_of_parabolic_pair {b : SL(2, ℂ)} {t ε δ : ℂ} {B E : ℝ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} (hB : 1 ≤ B) (hE : 1 ≤ E) (hε' : ε = 1 ∨ ε = -1)
    (hδ' : δ = 1 ∨ δ = -1)
    (ht : t.im ≠ 0) (hM : M = ε • (b * translationMatrix 1 * b⁻¹).1)
    (hN : N = δ • (b * translationMatrix t * b⁻¹).1) (hME : ∀ c d, ‖M c d‖ ≤ E)
    (hNE : ∀ c d, ‖N c d‖ ≤ E) (hMB : ∀ c d, M c d ≠ 0 → ‖M c d‖⁻¹ ≤ B)
    (hMN : ∀ c d, N c d * conj (M c d) - M c d * conj (N c d) ≠ 0 →
      ‖N c d * conj (M c d) - M c d * conj (N c d)‖⁻¹ ≤ B) :
    (∀ c d, ‖(b * translationMatrix (frameShift b)) c d‖ ≤ E + B) ∧ ‖t‖ ≤ E * B ∧
      |t.im|⁻¹ ≤ 2 * E ^ 2 * B := by
  have hε : ‖ε‖ = 1 := by rcases hε' with rfl | rfl <;> simp
  have hδ : ‖δ‖ = 1 := by rcases hδ' with rfl | rfl <;> simp
  have hεne : ε ≠ 0 := norm_pos_iff.1 (hε.symm ▸ one_pos)
  have hM01 : M 0 1 = ε * b 0 0 ^ 2 := by rw [hM, conj_translationMatrix]; simp
  have hM10 : M 1 0 = -(ε * b 1 0 ^ 2) := by rw [hM, conj_translationMatrix]; simp
  have hN01 : N 0 1 = δ * (t * b 0 0 ^ 2) := by rw [hN, conj_translationMatrix]; simp
  have hN10 : N 1 0 = -(δ * (t * b 1 0 ^ 2)) := by rw [hN, conj_translationMatrix]; simp
  have hdet := b.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hp : ‖b 0 0‖ ≤ E := norm_le_of_sq_le hE (by simpa [hM01, hε] using hME 0 1)
  have hq : ‖b 1 0‖ ≤ E := norm_le_of_sq_le hE (by simpa [hM10, hε] using hME 1 0)
  constructor
  · intro c d
    rw [Matrix.SpecialLinearGroup.coe_mul, translationMatrix_coe, frameShift]
    by_cases hq0 : b 1 0 = 0
    · have hp0 : b 0 0 ≠ 0 := fun hp0 => by simp [hp0, hq0] at hdet
      have h11 : ‖b 1 1‖ ≤ B := norm_le_of_sq_le hB (by
        rw [hq0, mul_zero, sub_zero] at hdet
        rw [eq_inv_of_mul_eq_one_right hdet]
        simpa [hM01, hε, inv_pow] using
          hMB 0 1 (by rw [hM01]; exact mul_ne_zero hεne (pow_ne_zero 2 hp0)))
      rw [if_pos hq0]
      fin_cases c <;> fin_cases d <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hq0, mul_div_cancel₀ _ hp0] <;> linarith
    · have hqi : ‖(b 1 0)⁻¹‖ ≤ B := norm_le_of_sq_le hB (by
        simpa [hM10, hε, inv_pow] using
          hMB 1 0 (by rw [hM10]; exact neg_ne_zero.2 (mul_ne_zero hεne (pow_ne_zero 2 hq0))))
      rw [if_neg hq0]
      have h1 : b 0 0 * -(b 1 1 / b 1 0) + b 0 1 = -(b 1 0)⁻¹ := by
        field_simp
        linear_combination -hdet
      fin_cases c <;> fin_cases d <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_one, mul_zero, add_zero]
      · linarith
      · rw [h1, norm_neg]; linarith
      · linarith
      · rw [mul_neg, mul_div_cancel₀ _ hq0, neg_add_cancel, norm_zero]; linarith
  -- an entry of the meridian that does not vanish
  obtain ⟨c, d, z, hz, hMz, hNz⟩ : ∃ (c d : Fin 2) (z : ℂ), z ≠ 0 ∧
      M c d = ε * z ∧ N c d = δ * (t * z) := by
    by_cases hq0 : b 1 0 = 0
    · exact ⟨0, 1, b 0 0 ^ 2, pow_ne_zero 2 fun hp0 => by simp [hp0, hq0] at hdet, hM01, hN01⟩
    · exact ⟨1, 0, -b 1 0 ^ 2, neg_ne_zero.2 (pow_ne_zero 2 hq0), by rw [hM10, mul_neg],
        by rw [hN10, mul_neg, mul_neg]⟩
  have hMn : ‖M c d‖ = ‖z‖ := by rw [hMz, norm_mul, hε, one_mul]
  have hNn : ‖N c d‖ = ‖t‖ * ‖z‖ := by rw [hNz, norm_mul, hδ, one_mul, norm_mul]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hzB : ‖z‖⁻¹ ≤ B := hMn ▸ hMB c d (by rw [← norm_pos_iff, hMn]; exact hzpos)
  constructor
  · calc ‖t‖ = ‖N c d‖ * ‖z‖⁻¹ := by rw [hNn, mul_assoc, mul_inv_cancel₀ hzpos.ne', mul_one]
      _ ≤ E * B := mul_le_mul (hNE c d) hzB (inv_nonneg.2 (norm_nonneg _)) (by linarith)
  have hX : ‖N c d * conj (M c d) - M c d * conj (N c d)‖ = 2 * |t.im| * ‖z‖ ^ 2 := by
    rw [show N c d * conj (M c d) - M c d * conj (N c d) =
      ε * δ * ((t - conj t) * (z * conj z)) by
        rw [hMz, hNz]
        rcases hε' with rfl | rfl <;> rcases hδ' with rfl | rfl <;>
          simp only [map_mul, map_neg, map_one] <;> ring,
      norm_mul, norm_mul, hε, hδ, one_mul, one_mul, norm_mul, norm_mul z, Complex.norm_conj,
      Complex.sub_conj, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_mul, abs_two, sq]
  have hXpos : 0 < 2 * |t.im| * ‖z‖ ^ 2 := by
    have := abs_pos.2 ht
    positivity
  have h := hMN c d (by rw [← norm_pos_iff, hX]; exact hXpos)
  rw [hX] at h
  calc |t.im|⁻¹ = 2 * ‖z‖ ^ 2 * (2 * |t.im| * ‖z‖ ^ 2)⁻¹ := by
        field_simp [abs_ne_zero.2 ht]
    _ ≤ 2 * E ^ 2 * B := by
        refine mul_le_mul ?_ h (inv_nonneg.2 hXpos.le) (by positivity)
        gcongr
        exact hMn ▸ hME c d

variable {ι : Type*} [Finite ι] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- **The normalised holonomy is bounded.** -/
theorem exists_bounded_holonomy (hD : IsCuspData Γ g h m l τ)
    (hor : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {n K : ℕ}
    (φ : FreeGroup (Fin n) →* Γ) (hφ : Function.Surjective φ) (R : Set (FreeGroup (Fin n)))
    (hR : φ.ker = Subgroup.normalClosure R) (hn : n ≤ K) (hRK : ∀ r ∈ R, r.toWord.length ≤ K)
    (μ ν : ι → FreeGroup (Fin n)) (hμ : ∀ i, φ (μ i) = m i) (hν : ∀ i, φ (ν i) = l i)
    (hμK : ∀ i, (μ i).toWord.length ≤ K) (hνK : ∀ i, (ν i).toWord.length ≤ K) (i₀ : ι) :
    ∃ (a : SL(2, ℂ)) (w : ι → ℂ), a = g i₀ * translationMatrix (w i₀) ∧
      (∀ j, ∃ A : SL(2, ℂ), toIsometryEquiv (a * A * a⁻¹) = (φ (FreeGroup.of j)).1 ∧
        ∀ x y, ‖A x y‖ ≤ Diagram.iteratedExp 4 (K + 9)) ∧
      ∀ i, (∀ x y, ‖(a⁻¹ * g i * translationMatrix (w i)) x y‖ ≤ Diagram.iteratedExp 4 (K + 9)) ∧
        ‖τ i‖ ≤ Diagram.iteratedExp 4 (K + 9) ∧
        |(τ i).im|⁻¹ ≤ Diagram.iteratedExp 4 (K + 9) := by
  classical
  choose L hL using fun j => hor (φ (FreeGroup.of j))
  set U : Fin n → SL(2, ℂ) := fun j => (g i₀)⁻¹ * L j * g i₀ with hU
  obtain ⟨j₀, hj₀⟩ := exists_lower_ne_zero hD hφ i₀ U fun j => by
    rw [← hL j, hU]
    congr 1
    group
  set w₀ : ℂ := U j₀ 0 0 / U j₀ 1 0
  set T := translationMatrix w₀ with hT
  set a := g i₀ * T with ha
  set A : Fin n → SL(2, ℂ) := fun j => a⁻¹ * L j * a with hAdef
  have hgen : ∀ j, toIsometryEquiv (a * A j * a⁻¹) = (φ (FreeGroup.of j)).1 := fun j => by
    rw [← hL j, hAdef]
    congr 1
    group
  set F := FreeGroup.lift A
  have hA : ∀ u, toIsometryEquiv (a * F u * a⁻¹) = (φ u).1 := fun u => DFunLike.congr_fun
    (FreeGroup.ext_hom (f := toIsometryEquiv.comp ((MulAut.conj a).toMonoidHom.comp F))
      (g := Γ.subtype.comp φ) fun j => by simp [F, ← hgen]) u
  have hAU : A j₀ = T⁻¹ * U j₀ * T := by
    simp only [hAdef, hU, ha]
    group
  obtain ⟨hA00, hA10⟩ : A j₀ 0 0 = 0 ∧ A j₀ 1 0 ≠ 0 := by
    rw [hAU, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, hT, translationMatrix_coe, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · simp only [w₀]
      field_simp
      ring
    · simpa using hj₀
  set b : ι → SL(2, ℂ) := fun i => a⁻¹ * g i with hb
  have hconj : ∀ i v, a⁻¹ * (g i * translationMatrix v * (g i)⁻¹) * a =
      b i * translationMatrix v * (b i)⁻¹ := fun i v => by
    simp only [hb]
    group
  have hμF : ∀ i, ∃ ε : ℤ, ε.natAbs = 1 ∧
      (F (μ i)).1 = (ε : ℂ) • (b i * translationMatrix 1 * (b i)⁻¹).1 := fun i => by
    have h' := hA (μ i)
    rw [hμ, coe_meridian hD] at h'
    rcases eq_or_eq_neg_conj h' with he | he <;> rw [hconj] at he
    · exact ⟨1, rfl, by rw [he, Int.cast_one, one_smul]⟩
    · exact ⟨-1, rfl, by
        rw [he, Int.cast_neg, Int.cast_one, neg_smul, one_smul, Matrix.SpecialLinearGroup.coe_neg]⟩
  have hνF : ∀ i, ∃ ε : ℤ, ε.natAbs = 1 ∧
      (F (ν i)).1 = (ε : ℂ) • (b i * translationMatrix (τ i) * (b i)⁻¹).1 := fun i => by
    have h' := hA (ν i)
    rw [hν, coe_longitude hD] at h'
    rcases eq_or_eq_neg_conj h' with he | he <;> rw [hconj] at he
    · exact ⟨1, rfl, by rw [he, Int.cast_one, one_smul]⟩
    · exact ⟨-1, rfl, by
        rw [he, Int.cast_neg, Int.cast_one, neg_smul, one_smul, Matrix.SpecialLinearGroup.coe_neg]⟩
  have hb₀ : b i₀ = T⁻¹ := by
    simp only [hb, ha]
    group
  have hTinv : T⁻¹.1 = !![1, -w₀; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hT, translationMatrix_coe, Matrix.adjugate_fin_two]
    simp
  obtain ⟨hbound, hinv⟩ := norm_le_of_rigid (K := K) A R hRK (fun r hr => by
      have h' := hA r
      rw [show φ r = 1 from (MonoidHom.mem_ker (f := φ)).1 (hR ▸ Subgroup.subset_normalClosure hr),
        Subgroup.coe_one, ← toIsometryEquiv.map_one] at h'
      simpa using eq_or_eq_neg_conj h')
    μ hμK (fun i => by
      obtain ⟨ε, hε, he⟩ := hμF i
      refine ⟨2 * ε, by rw [Int.natAbs_mul, hε]; rfl, ?_⟩
      rw [he, conj_translationMatrix]
      simp [Matrix.smul_apply]
      ring)
    i₀ (by
      obtain ⟨ε, hε, he⟩ := hμF i₀
      rw [he, conj_translationMatrix, hb₀, hTinv]
      rcases Int.natAbs_eq_iff.1 hε with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp))
    j₀ hA00 hA10 fun κ hκ htr hker hμκ =>
      exists_eq_sub_conj hD hφ a hA μ hμ κ hκ htr (fun u hu => hker u (hR ▸ hu)) hμκ
  have hval : ∀ u c d,
      aeval (fun k : Fin n × Fin 2 × Fin 2 => A k.1 k.2.1 k.2.2) (word u c d) = (F u) c d :=
    fun u c d =>
    map_word A (fun _ _ _ => rfl) u c d
  generalize hBdef : Diagram.iteratedExp 3 (8 * (8 * n + (2 * K + 4) + 1)) = B at hbound hinv
  have hlim := bound_le hn
  have hBone : 1 ≤ B := by rw [← hBdef, iteratedExp_succ]; exact Nat.one_le_two_pow
  rw [hBdef] at hlim
  generalize Diagram.iteratedExp 4 (K + 9) = Z at hlim ⊢
  set E : ℝ := 2 ^ K * (B : ℝ) ^ K with hE
  have hB1 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 hBone
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hB1)
  have hZ : 2 * E ^ 2 * B ≤ (Z : ℝ) := by
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 hlim)
    rw [hE]
    push_cast
    ring
  obtain ⟨hEB, hEB', hBZ⟩ := le_two_mul_sq_mul hB1 hE1
  have hentry : ∀ u c d, u.toWord.length ≤ K → ‖(F u) c d‖ ≤ E := fun u c d hu => by
    rw [← hval]
    refine ((isSized_word u hu c d).norm_aeval_le hB1 fun k => hbound _ _ _).trans (le_of_eq ?_)
    push_cast
    rfl
  refine ⟨a, fun i => frameShift (b i), ?_, fun j => ⟨A j, hgen j, fun c d =>
    ((hbound j c d).trans hBZ).trans hZ⟩, fun i => ?_⟩
  · have : frameShift (b i₀) = w₀ := by rw [hb₀, frameShift, hTinv]; simp
    simp only [this]
    rfl
  obtain ⟨ε, hε, hM⟩ := hμF i
  obtain ⟨δ, hδ, hN⟩ := hνF i
  have hsign : ∀ e : ℤ, e.natAbs = 1 → (e : ℂ) = 1 ∨ (e : ℂ) = -1 := fun e he => by
    rcases Int.natAbs_eq_iff.1 he with rfl | rfl <;> simp
  obtain ⟨h1, h2, h3⟩ := bounds_of_parabolic_pair hB1 hE1 (hsign ε hε) (hsign δ hδ)
    (hD.tau_im_ne_zero i) hM hN (fun c d => hentry _ c d (hμK i))
    (fun c d => hentry _ c d (hνK i))
    (fun c d hne => by
      have h' := hinv (rename Sum.inl (word (μ i) c d))
        (((isSized_word _ (hμK i) c d).rename _).mono (by omega)
          (Nat.pow_le_pow_right two_pos (by omega)))
      rw [MvPolynomial.aeval_rename, Sum.elim_comp_inl, hval] at h'
      exact h' hne)
    (fun c d hne => by
      have h' := hinv (rename Sum.inl (word (ν i) c d) * rename Sum.inr (word (μ i) c d) -
        rename Sum.inl (word (μ i) c d) * rename Sum.inr (word (ν i) c d))
        (((((isSized_word _ (hνK i) c d).rename _).mul
          ((isSized_word _ (hμK i) c d).rename _)).sub
          (((isSized_word _ (hμK i) c d).rename _).mul
          ((isSized_word _ (hνK i) c d).rename _))).mono (by omega) (by
            rw [← pow_add, ← two_mul (2 ^ (K + K)), ← pow_succ']
            exact Nat.pow_le_pow_right two_pos (by omega)))
      simp only [map_sub, map_mul, MvPolynomial.aeval_rename, Sum.elim_comp_inl,
        Sum.elim_comp_inr, aeval_conj, hval] at h'
      exact h' hne)
  exact ⟨fun c d => ((h1 c d).trans hEB).trans hZ, (h2.trans hEB').trans hZ, h3.trans hZ⟩

end LowDimensionalTopology.Tower

end
