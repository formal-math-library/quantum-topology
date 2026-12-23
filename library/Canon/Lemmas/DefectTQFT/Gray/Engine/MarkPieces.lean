/-
Marks kept piece by piece.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Pictured
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellPush

/-!
# Marks kept piece by piece

Whether a piecewise affine homeomorphism of a marked set keeps orientation values can be tested
on the tuples inside each of finitely many pieces of a cover by zero sets. In the bulk it is
enough that the map is the identity near one point.

## Main results

* `DefectTQFT.mul_pos_of_monotone_coord`.
* `DefectTQFT.keepsMarks_of_pieces`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- An affine combination of a tuple that keeps the second coordinate and moves the first one
moves in the same direction under a map increasing in the first coordinate. -/
theorem mul_pos_of_monotone_coord {k : ℕ} {y x z β : Fin (k + 1) → ℝ} {G : ℝ → ℝ → ℝ}
    (hG : StrictMono fun v => G v (∑ a, ((k : ℝ) + 1)⁻¹ * x a))
    (haff : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), G (∑ a, w a * y a) (∑ a, w a * x a) = ∑ a, w a * z a)
    (hβ : ∑ a, β a = 0) (hx : ∑ a, β a * x a = 0) (hy : ∑ a, β a * y a ≠ 0) :
    0 < (∑ a, β a * y a) * ∑ a, β a * z a := by
  set t : ℝ := ((k : ℝ) + 1)⁻¹ / (∑ i, |β i| + 1) with ht'
  have hS : (0 : ℝ) < ∑ i, |β i| + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => abs_nonneg (β i)) one_pos
  have ht : 0 < t := div_pos (by positivity) hS
  have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    ⟨fun _ => by positivity, by simp; field_simp⟩
  have he' : (fun i => ((k : ℝ) + 1)⁻¹ + t * β i) ∈ stdSimplex ℝ (Fin (k + 1)) := by
    refine ⟨fun i => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hβ]; field_simp⟩
    have h1 : |β i| ≤ ∑ i, |β i| + 1 := (Finset.single_le_sum (fun j _ => abs_nonneg (β j))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    have h2 : t * |β i| ≤ ((k : ℝ) + 1)⁻¹ :=
      (mul_le_mul_of_nonneg_left h1 ht.le).trans_eq (div_mul_cancel₀ _ hS.ne')
    nlinarith [neg_abs_le (β i)]
  have e1 := haff _ he
  have e2 := haff _ he'
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hx, mul_zero,
    add_zero] at e1 e2
  rcases lt_or_gt_of_ne hy with h | h
  · refine mul_pos_of_neg_of_neg h ?_
    have := hG (add_lt_of_neg_right (∑ a, ((k : ℝ) + 1)⁻¹ * y a) (mul_neg_of_pos_of_neg ht h))
    simp only [← Finset.mul_sum] at this
    rw [e1, e2] at this
    by_contra hn
    nlinarith [not_lt.1 hn]
  · refine mul_pos h ?_
    have := hG (lt_add_of_pos_right (∑ a, ((k : ℝ) + 1)⁻¹ * y a) (mul_pos ht h))
    simp only [← Finset.mul_sum] at this
    rw [e1, e2] at this
    by_contra hn
    nlinarith [not_lt.1 hn]

variable {L : Fin 4 → Type u} {X : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark L}

/-- A piecewise affine homeomorphism of a marked set that keeps strata, is the identity on some
open set and keeps orientation values of surfaces and lines in each piece of a cover by zero sets
keeps the marks. -/
theorem keepsMarks_of_pieces {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hT : IsPiecewiseAffine T)
    (hT' : IsPiecewiseAffine T.symm) (hX : MapsTo T X X)
    (hstr : ∀ v ∈ X, (μ (T v)).stratum = (μ v).stratum)
    (hvol : IsVolume X (markLabel μ) (markVolume μ fun _ => []))
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hid : EqOn T id U)
    {κ : Type*} [Fintype κ] {g : κ → (Fin 3 → ℝ) → ℝ} (hg : ∀ a, IsPiecewiseAffine (g a))
    (hcov : ∀ v ∈ X, ∃ a, g a v = 0)
    (hloc : ∀ (a : κ) (σ : Σ i, L i) (k : ℕ) (q : Fin k → Fin 3 → ℝ), σ.1 ≠ 3 →
      (∀ w ∈ stdSimplex ℝ (Fin k), (∑ b, w b • q b) ∈ X ∧ g a (∑ b, w b • q b) = 0 ∧
        (μ (∑ b, w b • q b)).stratum = σ ∧ T (∑ b, w b • q b) = ∑ b, w b • T (q b)) →
      markVolume μ (fun _ => []) k q ≠ 0 →
        0 < markVolume μ (fun _ => []) k q * markVolume μ (fun _ => []) k fun b => T (q b)) :
    KeepsMarks T X μ μ where
  isPiecewiseAffine := hT
  isPiecewiseAffine_symm := hT'
  stratum_eq := hstr
  pos := by
    classical
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    by_cases hσ : σ.1 = 3
    · -- in the bulk
      obtain ⟨hb1, hb2, hb3⟩ := hq _ he
      simp only [markVolume, List.append_nil] at h0 ⊢
      rw [← hb3]
      rw [← hb2] at hσ
      have h2 := hstr _ hb1
      cases hm : μ (∑ a, ((k : ℝ) + 1)⁻¹ • q a) with
      | bulk u =>
        rw [hm] at h0 h2
        cases hm' : μ (T (∑ a, ((k : ℝ) + 1)⁻¹ • q a)) with
        | bulk u' =>
          rcases k with _ | _ | _ | _ | k <;>
            first | (simp [Mark.orientValue, List.ofFn_succ] at h0; done) | skip
          have hval : ∀ (v : L 3) (f : Fin 3 → Fin 3 → ℝ),
              Mark.orientValue (.bulk v) (List.ofFn f) = (Matrix.of f).det := fun v f => by
            simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue]
            congr 2
            funext i
            fin_cases i <;> rfl
          rw [hval, hval]
          rw [hval] at h0
          exact det_pos_of_eqOn_open hT T.injective hU hUne hid q (fun w hw => (hq w hw).2.2) h0
        | _ => rw [hm'] at h2; simp [Mark.stratum] at h2
      | _ => rw [hm] at hσ; simp [Mark.stratum] at hσ
    -- a smaller tuple inside one piece
    have hF : IsPiecewiseAffine fun (w : Fin (k + 1) → ℝ) a => g a (∑ b, w b • q b) := by
      let l := (Fintype.linearCombination ℝ q : (Fin (k + 1) → ℝ) →ₗ[ℝ] Fin 3 → ℝ)
      exact IsPiecewiseAffine.pi fun a => (hg a).comp
        ((IsPiecewiseAffine.of_affine l.toAffineMap l.continuous_of_finiteDimensional))
    obtain ⟨A, hA⟩ := hF.exists_finset
    obtain ⟨r, u, hdet, hr⟩ := exists_affine_piece (Nat.succ_pos k)
      (fun w : stdSimplex ℝ (Fin (k + 1)) => fun a => g a (∑ b, w.1 b • q b)) Finset.univ
      (fun _ v hv => absurd (Finset.mem_univ v) hv) (hF.continuous.comp continuous_subtype_val)
      fun x => ⟨univ, Filter.univ_mem, A, fun y _ => hA y.1⟩
    have hrpos : ∀ i j, 0 < (r i).1 j := fun i j => by
      obtain ⟨x, hx, hx1, -, -⟩ := hr _ (single_mem_stdSimplex ℝ i)
      have : x.1 = (r i).1 := by
        rw [hx1, Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp
      exact this ▸ hx j
    set q' : Fin (k + 1) → Fin 3 → ℝ := fun i => ∑ j, (r i).1 j • q j with hq'
    have hull : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∃ x : stdSimplex ℝ (Fin (k + 1)),
        ∑ i, w i • q' i = ∑ j, x.1 j • q j ∧ x.1 = ∑ i, w i • (r i).1 ∧
          ∀ v, g v (∑ j, x.1 j • q j) ≠ 0 ↔ v ∈ u := fun w hw => by
      obtain ⟨x, -, hx1, -, hxu⟩ := hr w hw
      exact ⟨x, by rw [hx1]; exact sum_smul_sum w _ q, hx1, hxu⟩
    obtain ⟨x₀, -, -, hx₀⟩ := hull _ he
    obtain ⟨a, ha⟩ := hcov _ (hq _ x₀.2).1
    have hau : a ∉ u := fun h => (hx₀ a).2 h ha
    have hTq' : ∀ i, T (q' i) = ∑ j, (r i).1 j • T (q j) := fun i => (hq _ (r i).2).2.2
    have hpiece : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
        (∑ b, w b • q' b) ∈ X ∧ g a (∑ b, w b • q' b) = 0 ∧
        (μ (∑ b, w b • q' b)).stratum = σ ∧ T (∑ b, w b • q' b) = ∑ b, w b • T (q' b) := by
      intro w hw
      obtain ⟨x, e, e1, hxu⟩ := hull w hw
      rw [e]
      refine ⟨(hq _ x.2).1, not_not.1 fun h => hau ((hxu a).1 h), (hq _ x.2).2.1, ?_⟩
      rw [(hq _ x.2).2.2, e1]
      simp only [hTq']
      exact (sum_smul_sum w (fun i => (r i).1) fun j => T (q j)).symm
    set W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j => (r i).1 j
    have v1 : markVolume μ (fun _ => []) (k + 1) q' =
        W.det * markVolume μ (fun _ => []) (k + 1) q :=
      hvol σ (k + 1) q W (fun w hw _ => ⟨(hq w hw).1, congrArg some (hq w hw).2.1⟩)
        (fun i => (r i).2.2) hrpos
    have v2 : markVolume μ (fun _ => []) (k + 1) (fun i => T (q' i)) =
        W.det * markVolume μ (fun _ => []) (k + 1) fun j => T (q j) := by
      simp only [hTq']
      refine hvol σ (k + 1) (fun j => T (q j)) W (fun w hw _ => ?_) (fun i => (r i).2.2) hrpos
      obtain ⟨h1, h2, h3⟩ := hq w hw
      exact ⟨h3 ▸ hX h1, congrArg some (show (μ _).stratum = σ by rw [← h3, hstr _ h1, h2])⟩
    have h := hloc a σ (k + 1) q' hσ hpiece (v1 ▸ mul_ne_zero hdet h0)
    rw [v1, v2, mul_mul_mul_comm] at h
    exact pos_of_mul_pos_right h (mul_self_nonneg _)

end DefectTQFT
