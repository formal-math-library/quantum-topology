import Canon.Lemmas.DefectTQFT.Gray.FibreInverse
import Canon.Lemmas.DefectTQFT.Gray.MarkerMap

/-!
# Straightening converging markers

The surfaces near a generator of a diagram are at positions `(1 - π) u + π v` for the time
parameter `π ∈ [0, 1]`: spaced apart at `π = 0`, some of them together at `π = 1`. Two such
families with the same markers meeting are carried to each other by a piecewise affine
homeomorphism that increases along every line, as their gaps are comparable by constants.

## Main results

* `DefectTQFT.exists_markerHomeomorph`: marker maps as homeomorphisms.
* `DefectTQFT.exists_markerPair_converging`: converging families are comparable.
* `DefectTQFT.exists_converging_straightening`.
-/

open Set

namespace DefectTQFT

/-- A marker pair gives a piecewise affine homeomorphism which increases along every line, with
the markers going to their images and translations beyond them. -/
theorem exists_markerHomeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {p q : ℕ → E → ℝ} {ε M : ℝ} (h : MarkerPair N p q ε M)
    (hp : ∀ k ≤ N, IsPiecewiseAffine (p k)) (hq : ∀ k ≤ N, IsPiecewiseAffine (q k)) :
    ∃ Ψ : (ℝ × E) ≃ₜ (ℝ × E), IsPiecewiseAffine Ψ ∧ IsPiecewiseAffine Ψ.symm ∧
      (∀ z, (Ψ z).2 = z.2) ∧ (∀ e, StrictMono fun x => (Ψ (x, e)).1) ∧
      (∀ k ≤ N, ∀ e, Ψ (p k e, e) = (q k e, e)) ∧
      (∀ x e, x ≤ p 0 e → (Ψ (x, e)).1 = x - p 0 e + q 0 e) ∧
      ∀ x e, p N e ≤ x → (Ψ (x, e)).1 = x - p N e + q N e := by
  have hF := isPiecewiseAffine_markerMap h hp hq
  have hmono := strictMono_markerMap h
  have hsurj := surjective_markerMap h hF.continuous
  have hI := isPiecewiseAffine_fibreInverse hF hmono hsurj
  exact ⟨{ toFun := fun z => (markerMap N p q ε M z, z.2)
           invFun := fun z => (fibreInverse (markerMap N p q ε M) z, z.2)
           left_inv := fun z => Prod.ext (fibreInverse_apply hmono z.1 z.2) rfl
           right_inv := fun z => Prod.ext (apply_fibreInverse hsurj z.1 z.2) rfl
           continuous_toFun := hF.continuous.prodMk continuous_snd
           continuous_invFun := hI.continuous.prodMk continuous_snd },
    hF.prodMk IsPiecewiseAffine.snd, hI.prodMk IsPiecewiseAffine.snd, fun _ => rfl, hmono,
    fun k hk e => Prod.ext (markerMap_marker h hk e) rfl, fun _ _ => markerMap_of_le h,
    fun _ _ => markerMap_of_ge h⟩

/-- The position a share `π` of the way from `u` to `v`. -/
def converge (u v π : ℝ) : ℝ := u + π * (v - u)

/-- Converging families which increase and meet at the same markers are comparable by constants,
for every parameter between `0` and `1`. -/
theorem exists_markerPair_converging {E : Type*} (π : E → ℝ) (hπ : ∀ e, π e ∈ Icc (0 : ℝ) 1)
    (N : ℕ) (u v u' v' : ℕ → ℝ) (hu : ∀ k < N, u k < u (k + 1)) (hv : ∀ k < N, v k ≤ v (k + 1))
    (hu' : ∀ k < N, u' k < u' (k + 1)) (hv' : ∀ k < N, v' k ≤ v' (k + 1))
    (hz : ∀ k < N, v k = v (k + 1) ↔ v' k = v' (k + 1)) :
    ∃ ε M, MarkerPair N (fun k e => converge (u k) (v k) (π e))
      (fun k e => converge (u' k) (v' k) (π e)) ε M := by
  have bound : ∀ (a b a' b' : ℕ → ℝ), (∀ k < N, a k < a (k + 1)) → (∀ k < N, b k ≤ b (k + 1)) →
      (∀ k < N, b k = b (k + 1) → b' k = b' (k + 1)) →
      ∃ M, 1 ≤ M ∧ ∀ k < N, ∀ e, converge (a' (k + 1)) (b' (k + 1)) (π e) -
          converge (a' k) (b' k) (π e) ≤
        M * (converge (a (k + 1)) (b (k + 1)) (π e) - converge (a k) (b k) (π e)) := by
    intro a b a' b' ha hb hz
    obtain ⟨M, hM, hM'⟩ : ∃ M, 1 ≤ M ∧ ∀ k < N,
        |a' (k + 1) - a' k| ≤ M * (a (k + 1) - a k) ∧
          |b' (k + 1) - b' k| ≤ M * (b (k + 1) - b k) := by
      refine ⟨1 + ∑ k ∈ Finset.range N, (|a' (k + 1) - a' k| / (a (k + 1) - a k) +
        |b' (k + 1) - b' k| / (b (k + 1) - b k)), ?_, fun k hk => ?_⟩
      · exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk => add_nonneg
          (div_nonneg (abs_nonneg _) (sub_nonneg.2 (ha k (Finset.mem_range.1 hk)).le))
          (div_nonneg (abs_nonneg _) (sub_nonneg.2 (hb k (Finset.mem_range.1 hk)))))
      have hle := Finset.single_le_sum (f := fun k => |a' (k + 1) - a' k| / (a (k + 1) - a k) +
          |b' (k + 1) - b' k| / (b (k + 1) - b k))
        (fun j hj => add_nonneg
          (div_nonneg (abs_nonneg _) (sub_nonneg.2 (ha j (Finset.mem_range.1 hj)).le))
          (div_nonneg (abs_nonneg _) (sub_nonneg.2 (hb j (Finset.mem_range.1 hj)))))
        (Finset.mem_range.2 hk)
      have h1 : (0 : ℝ) < a (k + 1) - a k := sub_pos.2 (ha k hk)
      have h2 : 0 ≤ b (k + 1) - b k := sub_nonneg.2 (hb k hk)
      have n1 : 0 ≤ |a' (k + 1) - a' k| / (a (k + 1) - a k) := div_nonneg (abs_nonneg _) h1.le
      have n2 : 0 ≤ |b' (k + 1) - b' k| / (b (k + 1) - b k) := div_nonneg (abs_nonneg _) h2
      refine ⟨(div_le_iff₀ h1).1 (by linarith), ?_⟩
      rcases h2.eq_or_lt with h | h
      · rw [← h, hz k hk (by linarith)]
        simp
      · exact (div_le_iff₀ h).1 (by linarith)
    refine ⟨M, hM, fun k hk e => ?_⟩
    obtain ⟨h1, h2⟩ := hM' k hk
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (hπ e).1
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (sub_nonneg.2 (hπ e).2)
    simp only [converge]
    nlinarith
  obtain ⟨M, hM, hM'⟩ := bound u v u' v' hu hv fun k hk => (hz k hk).1
  obtain ⟨R, hR, hR'⟩ := bound u' v' u v hu' hv' fun k hk => (hz k hk).2
  refine ⟨R⁻¹, M, inv_pos.2 (by linarith), by linarith, fun k hk e => ?_, fun k hk e => ?_, hM'⟩
  · simp only [converge]
    nlinarith [mul_nonneg (hπ e).1 (sub_nonneg.2 (hv k hk)),
      mul_nonneg (sub_nonneg.2 (hπ e).2) (sub_nonneg.2 (hu k hk).le)]
  · rw [inv_mul_le_iff₀ (by linarith)]
    exact hR' k hk e

/-- Two converging families with the same markers meeting are carried to each other by a
piecewise affine homeomorphism increasing along every line. -/
theorem exists_converging_straightening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : E → ℝ} (hπ : IsPiecewiseAffine π) (hπ' : ∀ e, π e ∈ Icc (0 : ℝ) 1) {N : ℕ}
    {u v u' v' : ℕ → ℝ} (hu : ∀ k < N, u k < u (k + 1)) (hv : ∀ k < N, v k ≤ v (k + 1))
    (hu' : ∀ k < N, u' k < u' (k + 1)) (hv' : ∀ k < N, v' k ≤ v' (k + 1))
    (hz : ∀ k < N, v k = v (k + 1) ↔ v' k = v' (k + 1)) :
    ∃ Ψ : (ℝ × E) ≃ₜ (ℝ × E), IsPiecewiseAffine Ψ ∧ IsPiecewiseAffine Ψ.symm ∧
      (∀ z, (Ψ z).2 = z.2) ∧ (∀ e, StrictMono fun x => (Ψ (x, e)).1) ∧
      (∀ k ≤ N, ∀ e, Ψ (converge (u k) (v k) (π e), e) = (converge (u' k) (v' k) (π e), e)) ∧
      (∀ x e, x ≤ converge (u 0) (v 0) (π e) →
        (Ψ (x, e)).1 = x - converge (u 0) (v 0) (π e) + converge (u' 0) (v' 0) (π e)) ∧
      ∀ x e, converge (u N) (v N) (π e) ≤ x →
        (Ψ (x, e)).1 = x - converge (u N) (v N) (π e) + converge (u' N) (v' N) (π e) := by
  obtain ⟨ε, M, h⟩ := exists_markerPair_converging π hπ' N u v u' v' hu hv hu' hv' hz
  exact exists_markerHomeomorph h
    (fun k _ => (IsPiecewiseAffine.const (u k)).add (hπ.mul_const _))
    fun k _ => (IsPiecewiseAffine.const (u' k)).add (hπ.mul_const _)

end DefectTQFT
