import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex


noncomputable section

namespace HoneycombLattice

open Complex Matrix

variable {L M : ℕ} [NeZero L] [NeZero M]

theorem pauliAt_two_eq_diagonal_d9 {J : Type*} [Fintype J] [DecidableEq J] (j : J) :
    pauliAt j 2 = diagonal fun σ : J → Fin 2 => (-1 : ℂ) ^ (σ j : ℕ) := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    rw [diagonal_apply_eq]
    simp only [pauliAt, of_apply, ne_eq, implies_true, if_true]
    rcases Fin.exists_fin_two.mp ⟨σ j, rfl⟩ with h | h <;> simp [h]
  · rw [diagonal_apply_ne _ h]
    simp only [pauliAt, of_apply]
    split_ifs with hk
    · have hj : σ j ≠ τ j := fun hj => h (funext fun k => by
        by_cases hkj : k = j
        · subst hkj; exact hj
        · exact hk k hkj)
      rcases Fin.exists_fin_two.mp ⟨σ j, rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨τ j, rfl⟩ with h2 | h2 <;>
      simp_all
    · rfl

theorem zLinkTerm_ge_and_eq_iff {Jz : ℝ} (hJ : Jz ≠ 0) (a b : Fin 2) :
    -|Jz| ≤ -Jz * ((-1 : ℝ) ^ (a : ℕ) * (-1) ^ (b : ℕ)) ∧
      (-Jz * ((-1 : ℝ) ^ (a : ℕ) * (-1) ^ (b : ℕ)) = -|Jz| ↔
        b = if 0 ≤ Jz then a else a + 1) := by
  rcases lt_or_gt_of_ne hJ with h | h
  · have h' : ¬ 0 ≤ Jz := not_le.mpr h
    rw [abs_of_neg h]
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with hb | hb <;>
    subst ha hb <;> simp [h'] <;>
    first | linarith | (constructor <;> (try intro hh) <;> linarith)
  · have h' : 0 ≤ Jz := h.le
    rw [abs_of_pos h]
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with hb | hb <;>
    subst ha hb <;> simp [h'] <;> linarith

theorem zEnergy_ge_and_eq_iff {Jz : ℝ} (hJ : Jz ≠ 0) (σ : Vertex L M → Fin 2) :
    -((L : ℝ) * M * |Jz|) ≤ (∑ r : ZMod L × ZMod M,
        -Jz * ((-1 : ℝ) ^ (σ (r, 0) : ℕ) * (-1) ^ (σ (r, 1) : ℕ))) ∧
      ((∑ r : ZMod L × ZMod M,
        -Jz * ((-1 : ℝ) ^ (σ (r, 0) : ℕ) * (-1) ^ (σ (r, 1) : ℕ))) = -((L : ℝ) * M * |Jz|) ↔
        ∀ r, σ (r, 1) = if 0 ≤ Jz then σ (r, 0) else σ (r, 0) + 1) := by
  have hconst : (∑ _r : ZMod L × ZMod M, -|Jz|) = -((L : ℝ) * M * |Jz|) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
      nsmul_eq_mul]
    push_cast
    ring
  have hle : ∀ r ∈ (Finset.univ : Finset (ZMod L × ZMod M)),
      -|Jz| ≤ -Jz * ((-1 : ℝ) ^ (σ (r, 0) : ℕ) * (-1) ^ (σ (r, 1) : ℕ)) :=
    fun r _ => (zLinkTerm_ge_and_eq_iff hJ _ _).1
  refine ⟨hconst ▸ Finset.sum_le_sum hle, ?_⟩
  rw [← hconst, eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun r => by rw [eq_comm]; exact (zLinkTerm_ge_and_eq_iff hJ _ _).2

omit [NeZero L] [NeZero M] in
theorem eq_embed_iff (Jz : ℝ) (σ : Vertex L M → Fin 2) (m : EffectiveSpin L M → Fin 2) :
    σ = (fun v : Vertex L M => if v.2 = 0 ∨ 0 ≤ Jz then m v.1 else m v.1 + 1) ↔
      (∀ r, σ (r, 1) = if 0 ≤ Jz then σ (r, 0) else σ (r, 0) + 1) ∧
        m = fun r => σ (r, 0) := by
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  constructor
  · rintro rfl
    refine ⟨fun r => ?_, funext fun r => by simp⟩
    simp [h10]
  · rintro ⟨h, rfl⟩
    funext ⟨r, i⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
    · simp
    · rw [h r]; simp [h10]

theorem isGroundEmbedding_diagonal_effectiveSpinEmbedding (Jz : ℝ)
    (e : (Vertex L M → Fin 2) → ℝ) (E₀ : ℝ) (hle : ∀ σ, E₀ ≤ e σ)
    (heq : ∀ σ, e σ = E₀ ↔ ∀ r, σ (r, 1) = if 0 ≤ Jz then σ (r, 0) else σ (r, 0) + 1) :
    Matrix.IsGroundEmbedding (diagonal fun σ => ((e σ : ℝ) : ℂ))
      (effectiveSpinEmbedding (L := L) (M := M) Jz) E₀ := by
  have hground : ∀ m : EffectiveSpin L M → Fin 2,
      e (fun v : Vertex L M => if v.2 = 0 ∨ 0 ≤ Jz then m v.1 else m v.1 + 1) = E₀ := fun m =>
    (heq _).2 ((eq_embed_iff Jz
      (fun v : Vertex L M => if v.2 = 0 ∨ 0 ≤ Jz then m v.1 else m v.1 + 1) m).1 rfl).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    ext σ
    simp
  · rw [← spectrum.preimage_algebraMap ℂ, spectrum_diagonal]
    refine ⟨⟨fun v : Vertex L M => if v.2 = 0 ∨ 0 ≤ Jz then 0 else 1, ?_⟩, ?_⟩
    · simp only [Complex.coe_algebraMap]
      exact congrArg (fun x : ℝ => (x : ℂ)) (hground fun _ => 0)
    · rintro x ⟨σ, hσ⟩
      simp only [Complex.coe_algebraMap] at hσ
      rw [← Complex.ofReal_injective hσ]
      exact hle σ
  · ext m m'
    simp only [mul_apply, conjTranspose_apply, effectiveSpinEmbedding, of_apply, apply_ite star,
      star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, one_apply]
    by_cases h : m = m'
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (funext fun r => by simpa using congrFun h' (r, 0))
  · ext σ m
    rw [diagonal_mul, Matrix.smul_apply]
    simp only [effectiveSpinEmbedding, of_apply]
    split_ifs with h
    · subst h
      rw [hground m]
      simp
    · simp
  · intro v hv
    refine ⟨fun m => v fun w : Vertex L M => if w.2 = 0 ∨ 0 ≤ Jz then m w.1 else m w.1 + 1, ?_⟩
    funext σ
    have hvσ : ((e σ : ℝ) : ℂ) * v σ = ((E₀ : ℝ) : ℂ) * v σ := by
      have h := congrFun hv σ
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
      exact h
    simp only [mulVec, dotProduct, effectiveSpinEmbedding, of_apply, ite_mul, one_mul, zero_mul]
    by_cases hσ : ∀ r, σ (r, 1) = if 0 ≤ Jz then σ (r, 0) else σ (r, 0) + 1
    · rw [Finset.sum_eq_single (fun r => σ (r, 0))]
      · rw [if_pos ((eq_embed_iff Jz σ _).2 ⟨hσ, rfl⟩), ← (eq_embed_iff Jz σ _).2 ⟨hσ, rfl⟩]
      · intro m _ hm
        rw [if_neg]
        intro h
        exact hm ((eq_embed_iff Jz σ m).1 h).2
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hne : e σ ≠ E₀ := fun h => hσ ((heq σ).1 h)
      have hv0 : v σ = 0 := by
        have h1 : (((e σ : ℝ) : ℂ) - ((E₀ : ℝ) : ℂ)) * v σ = 0 := by
          rw [sub_mul, hvσ, sub_self]
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd (Complex.ofReal_injective (sub_eq_zero.mp h2)) hne
        · exact h2
      rw [hv0]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [if_neg]
      intro h
      exact hσ ((eq_embed_iff Jz σ m).1 h).1

end HoneycombLattice

end
