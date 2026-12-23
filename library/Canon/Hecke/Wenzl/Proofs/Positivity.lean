import Canon.Hecke.Wenzl.Statements
import Canon.Lemmas.Hecke.Bead.MarkovWeight

/-!
# Positivity of the Markov trace at a root of unity: proof
-/

open scoped Real

namespace HeckeAlgebraB

/-- Proof of `HeckeAlgebraB.markovTrace_positive_of_root`.

Route: the source cites Wenzl (Invent. Math. 92, 1988), who reads positivity off the weights of
the trace on his unitary representations indexed by `(k, ℓ)`-diagrams; so here. Diagrams are
kept as configurations of `k` beads on `ℤ/ℓ`, their tableaux as paths
(`HeckeAlgebraB.Bead.Path`), and the seminormal coefficients make the generators act by unitary
matrices (`HeckeAlgebraB.Bead.rep`, `HeckeAlgebraB.Bead.rep_starAnti`). The weight of a
configuration is the product of the distances between its beads; Lagrange interpolation gives the
two sums of weights (`HeckeAlgebraB.Bead.sum_weight_move`,
`HeckeAlgebraB.Bead.sum_weight_move_diag`) by which the weighted trace of the representation
has the Markov property (`HeckeAlgebraB.Bead.isOcneanuTrace_trace`). That there is one Markov
trace for `η` and only one, which the source quotes from Jones, is
`HeckeAlgebraB.Bead.existsUnique_markovTrace`; it identifies the weighted trace with the given
functional. Its value at `x* x` is a sum of squared lengths with positive weights, which is
Wenzl's positivity: `HeckeAlgebraB.Bead.limit_trace_nonneg`. -/
theorem markovTrace_positive_of_root_proved (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k < ℓ) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let ι := fun n => DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
      (fun _ _ h => incl (q - 1) q h) n
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    1 + q ≠ 0 ∧ q ^ k ≠ 1 ∧
    (q - q ^ k) / ((1 + q) * (1 - q ^ k)) =
      ((Real.sin ((k - 1) * π / ℓ) / (2 * Real.cos (π / ℓ) * Real.sin (k * π / ℓ)) : ℝ) : ℂ) ∧
    0 < Real.sin ((k - 1) * π / ℓ) / (2 * Real.cos (π / ℓ) * Real.sin (k * π / ℓ)) ∧
    ∃ (s : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →
        DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h))
      (tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ),
      (∀ s' : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →
          DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h),
        (Algebra.IsConjLinearAntiAutomorphism (R := ℂ) s' ∧
          ∀ (n : ℕ) (i : Fin (n - 1)),
            s' (ι n (g _ i)) * ι n (g _ i) = 1 ∧
              ι n (g _ i) * s' (ι n (g _ i)) = 1)
          ↔ s' = s) ∧
      Function.Involutive s ∧
      (∀ (n : ℕ) (i : Fin (n - 1)),
        ι n (idem q i) * ι n (idem q i) =
            ι n (idem q i) ∧
          s (ι n (idem q i)) = ι n (idem q i)) ∧
      (∀ tr' : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
        (IsMarkovTrace q tr' ∧ tr' (ι 2 (idem q 0)) =
          (q - q ^ k) / ((1 + q) * (1 - q ^ k))) ↔ tr' = tr) ∧
      ∀ x, 0 ≤ (tr (s x * x)).re ∧ (tr (s x * x)).im = 0 := by
  intro ι g
  have : NeZero ℓ := ⟨by omega⟩
  obtain rfl : q = Bead.root ℓ := hq.trans Bead.exp_eq_root
  have hl : 3 ≤ ℓ := by omega
  have hk1 : 1 ≤ k := by omega
  have hone := Bead.one_add_root_ne_zero (l := ℓ) hl
  have hpow := Bead.root_pow_ne_one (l := ℓ) hk1 hkl
  have hlr : (3 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkl' : (k : ℝ) < ℓ := by exact_mod_cast hkl
  refine ⟨hone, hpow, ?_, ?_, ?_⟩
  · rw [Bead.eta_eq_sin hl hk1 hkl, Nat.cast_sub hk1, Nat.cast_one]
    simp only [mul_comm π]
  · refine div_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) (mul_pos (mul_pos two_pos ?_) ?_)
    · have : (0 : ℝ) < k - 1 := by linarith
      positivity
    · rw [div_lt_iff₀ (by linarith), mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
    · refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 < π / ℓ := by positivity
        linarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by linarith) two_pos]
        nlinarith [Real.pi_pos]
    · refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ (by linarith), mul_comm]
      exact mul_lt_mul_of_pos_left hkl' Real.pi_pos
  obtain ⟨tr, ⟨htr, hw⟩, huniq⟩ := Bead.existsUnique_markovTrace hl hk1 hkl
  set s := limitStarAnti (Bead.root ℓ) hone (Or.inr Bead.root_mul_conj) with hsdef
  have hsT : ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (Bead.root ℓ - 1) (Bead.root ℓ) n),
      s (ι n x) = ι n (Bead.conjStar hl n x) := fun _ _ => rfl
  have hg : ∀ (n : ℕ) (i : Fin (n - 1)),
      g n i = T (Bead.root ℓ - 1) (Bead.root ℓ) i := fun n i => by
    simp only [g, idem, smul_smul, mul_inv_cancel₀ hone, one_smul, sub_sub_cancel]
  have hidem : ∀ (n : ℕ) (i : Fin (n - 1)),
      ι n (idem (Bead.root ℓ) i) * ι n (idem (Bead.root ℓ) i) = ι n (idem (Bead.root ℓ) i) ∧
        s (ι n (idem (Bead.root ℓ) i)) = ι n (idem (Bead.root ℓ) i) := fun n i =>
    ⟨by rw [← map_mul, idem_mul_idem_self hone i], by rw [hsT, Bead.conjStar, starAnti_idem]⟩
  have hinv : Function.Involutive s := by
    intro y
    obtain ⟨m, x, rfl⟩ := exists_toLimit_eq _ _ y
    exact (congrArg (ι m) (starAnti_starAnti hone _ x))
  have hs_add : ∀ x y, s (x + y) = s x + s y := by
    intro x y
    obtain ⟨m, u, v, rfl, rfl⟩ := exists_toLimit_eq₂ _ _ x y
    rw [← map_add]
    exact (congrArg (ι m) (starAnti_add hone _ u v)).trans (map_add _ _ _)
  have hs_smul : ∀ (c : ℂ) x, s (c • x) = (starRingEnd ℂ) c • s x := by
    intro c x
    obtain ⟨m, u, rfl⟩ := exists_toLimit_eq _ _ x
    rw [← map_smul]
    exact (congrArg (ι m) (starAnti_smul hone _ c u)).trans (map_smul _ _ _)
  have hs_mul : ∀ x y, s (x * y) = s y * s x := by
    intro x y
    obtain ⟨m, u, v, rfl, rfl⟩ := exists_toLimit_eq₂ _ _ x y
    rw [← map_mul]
    exact (congrArg (ι m) (starAnti_mul hone _ u v)).trans (map_mul _ _ _)
  refine ⟨s, tr, fun s' => ⟨?_, ?_⟩, hinv, hidem,
    fun tr' => ⟨fun h => huniq tr' h, fun h => h ▸ ⟨htr, hw⟩⟩, fun x => ?_⟩
  · rintro ⟨⟨hbij, hadd, hsmul, hmul⟩, hinvg⟩
    have h1 : s' 1 = 1 := by
      obtain ⟨y, hy⟩ := hbij.2 1
      have h := hmul 1 y
      rwa [one_mul, hy, one_mul, eq_comm] at h
    refine funext (Bead.eq_limitStarAnti hl h1 hadd hsmul hmul fun n i => ?_)
    show s' (ι n _) = ι n _
    have h₁ := (hinvg n i).1
    rw [hg] at h₁
    have h₂ : ι n (T (Bead.root ℓ - 1) (Bead.root ℓ) i) *
        s (ι n (T (Bead.root ℓ - 1) (Bead.root ℓ) i)) = 1 := by
      rw [hsT, ← map_mul, (Bead.conjStar_T_inverse hl i).2, map_one]
    have hTinv := left_inv_eq_right_inv h₁ h₂
    have he : ι n (idem (Bead.root ℓ) i) = (1 + Bead.root ℓ)⁻¹ •
        (Bead.root ℓ • (1 : Limit ℂ (Bead.root ℓ - 1) (Bead.root ℓ)) +
          (-1 : ℂ) • ι n (T (Bead.root ℓ - 1) (Bead.root ℓ) i)) := by
      rw [idem, map_smul, map_sub, map_smul, map_one]
      module
    have hs1 : s 1 = 1 := by
      rw [← map_one (ι 0), hsT, Bead.conjStar, starAnti_one]
    refine Eq.trans ?_ (hidem n i).2
    rw [he, hsmul, hadd, hsmul, hsmul, h1, hTinv, hs_smul, hs_add, hs_smul, hs_smul, hs1]
  · rintro rfl
    refine ⟨⟨hinv.bijective, hs_add, hs_smul, hs_mul⟩, fun n i => ?_⟩
    rw [hg, hsT, ← map_mul, ← map_mul, (Bead.conjStar_T_inverse hl i).1,
      (Bead.conjStar_T_inverse hl i).2, map_one]
    exact ⟨rfl, rfl⟩
  · have h := htr.apply_mul_idem hw
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 (Bead.limit_trace_nonneg hl hk1 hkl htr.1 htr.2.1 h x)
    exact ⟨hre, him.symm⟩

end HeckeAlgebraB
