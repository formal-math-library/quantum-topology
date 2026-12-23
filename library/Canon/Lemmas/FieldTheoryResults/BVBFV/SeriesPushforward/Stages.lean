/-
BV pushforwards of series in stages.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.JoinedAverage

/-!
# BV pushforwards in stages

A series with a quadratic exponent over `ħ` is pushed forward to fewer residual fields, and the
result again.  This is one pushforward, along the composite embedding and over the sum of the first
Lagrangian subspace and the image of the second.

The rows of the first embedding are shifted along the first lines until the exponent couples these
to nothing else; then the average of the average is the average over both families of lines.

## Main results

* `FieldTheoryResults.BVBFV.IsFibreIntegral.trans`: fibre integrals in stages.
* `FieldTheoryResults.BVBFV.IsSeriesPushforward.trans`: **pushforwards in stages.**
-/

open scoped Manifold ContDiff Matrix
open QuantisationTheory.BVBFV
open BVBFV hiding compositeDegree

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- The values of a shifted function on parameters and lines. -/
theorem comap_lineShift_pair {G : GradedSpace.{0}} {m : ℕ} {de : Fin m → ℤ}
    {A : List (G.prod (lineSpace de)).Point → StateRing} {τ : ∀ i, Fin m → G.space i →ₗ[ℝ] ℝ}
    (hA : A ∈ formalFunctions (G.prod (lineSpace de)) StateRing) (x : G.Point) (r : Fin m) :
    comap (lineShift de τ) A [parameter de G x, unitLine de G r] =
      A [parameter de G x, unitLine de G r] + ∑ s ∈ linesOfDegree de (G.degree x.1),
        τ x.1 s x.2 • A [unitLine de G s, unitLine de G r] := by
  have h : ∀ f : List (G.prod (lineSpace de)).Point → StateRing,
      comap (lineShift de τ) f [unitLine de G r] = f [unitLine de G r] := fun f =>
    (comap_cons _ f _ _).trans ((add_zero _).trans (comap_nil ..))
  refine (congrFun (insertion_comap_lineShift hA x) [unitLine de G r]).trans ?_
  rw [Pi.add_apply, Finset.sum_apply, h]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [Pi.smul_apply, h, smul_eq_mul, ← Algebra.smul_def]
  rfl

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' ρ'' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  [Fintype ρ''] {deg : ρ → ℕ} {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)} {L' : Submodule ℝ (Bool × ι × ρ' → ℝ)}
  {A F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
  {Ψ : List (compositeSpace n N ι ρ'' aPart deg'').Point → StateRing}

section Rows

variable {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {M' : Bool × ι × ρ'' → Bool × ι × ρ' → ℝ}

/-- **The rows can be shifted along the lines** so that the exponent couples these to nothing
else. -/
theorem IsFrameAverage.exists_uncoupled {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × ρ → ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ} (hF : F ∈ formalFunctions _ StateRing)
    (hM : IsSymplecticEmbedding n deg deg' M) (hA : HasExponent IsResidual A F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) (h : IsFrameAverage M L F Φ de e f q)
    (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ) :
    ∃ M₁ f₁, IsSymplecticEmbedding n deg deg' M₁ ∧ (∀ x, M₁ x - M x ∈ L) ∧
      IsFrameAverage M₁ L F Φ de e f₁ q ∧
      frameBerezinian deg' de σ M₁ e f₁ = frameBerezinian deg' de σ M e f ∧
      ∀ x y, IsLine x → (comap (fibreMap n aPart deg deg' de e M₁) A -
        seriesQuadratic de q (compositeSpace n N ι ρ' aPart deg')) [x, y] = 0 := by
  have hdeg := fun r s => (h.symm r s).2
  have h0' : ∀ M, PowerSeries.coeff 0 (comap (fibreMap n aPart deg deg' de e M) F []) ≠ 0 :=
    fun M => by rwa [comap_nil]
  have hA₁ := hA.restrict (M := M) (e := e) (de := de) (deg' := deg')
  have hq := hA₁.apply_lines (fun _ => isMarked_of_isLine) (h0' M) h.coeff_zero
    (mul_exp_frameFactor hdeg).symm
  choose b hb using fun (x : Bool × ι × ρ') r =>
    hA₁.real ⟨Sum.inl (Sum.inl x), (1 : ℝ)⟩ (unitLine de _ r)
  let T : Bool × ι × ρ' → Fin m → ℝ := fun x r => -∑ s, b x s * q⁻¹ s r
  have hT : ∀ x r, de r ≠ coordinateDegree deg' x → T x r = 0 := fun x r hr => by
    refine neg_eq_zero.2 (Finset.sum_eq_zero fun s _ => by_contra fun hs => hr ?_)
    have h1 := degree_add_eq_zero_of_inv_ne_zero h.det_ne_zero
      (fun r s hrs => by_contra fun h' => hrs (hdeg r s h')) (right_ne_zero_of_mul hs)
    have h2 : coordinateDegree deg' x + de s = 0 := by
      by_contra h'
      refine left_ne_zero_of_mul hs (actionCoeff_injective ((hb x s).trans
        ((hA₁.hasDegree _ fun h'' => h' ?_).trans (map_zero _).symm)))
      exact (congrArg (coordinateDegree deg' x + ·) (add_zero (de s))).symm.trans h''
    omega
  let M₁ : Bool × ι × ρ' → Bool × ι × ρ → ℝ := fun x => M x + ∑ r, T x r • e r
  have hM₁ := add_sum_smul_eq_zero hM.1 (fun r y => (h.frame.2.1 r y).1) hT
  have hL : ∀ x, M₁ x - M x ∈ L := fun x => by
    rw [add_sub_cancel_left, ← h.frame.1]
    exact sum_mem fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  obtain ⟨f₁, h₁, hσ⟩ := h.of_sub_mem hF hM hA h0 hM₁ hL σ
  have hA₂ := hA.restrict (M := M₁) (e := e) (de := de) (deg' := deg')
  have key : ∀ (z : Bool × ι × ρ') (r : Fin m), comap (fibreMap n aPart deg deg' de e M₁) A
      [⟨Sum.inl (Sum.inl z), (1 : ℝ)⟩, unitLine de _ r] = 0 := fun z r => by
    refine (congrFun (comap_lineShift_fibreMap hA.mem hM.1 (fun r y => (h.frame.2.1 r y).1)
      hT).symm _).trans ((comap_lineShift_pair hA₁.mem ⟨Sum.inl z, (1 : ℝ)⟩ r).trans ?_)
    simp only [hq]
    have h1 : ∑ s, T z s * q s r = -b z r := by
      have h2 := congrFun (congrArg (b z ᵥ* ·) (Matrix.nonsing_inv_mul q
        (isUnit_iff_ne_zero.2 h.det_ne_zero))) r
      simp only [← Matrix.vecMul_vecMul, Matrix.vecMul_one] at h2
      simp only [T, neg_mul, Finset.sum_neg_distrib]
      exact congrArg _ h2
    have h2 : ∑ s ∈ linesOfDegree de (coordinateDegree deg' z), (T z s * 1) • actionCoeff (q s r) =
        -actionCoeff (b z r) := by
      rw [← map_neg, ← h1, map_sum]
      refine (Finset.sum_congr rfl fun s _ => ?_).trans
        (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_)
      · rw [mul_one, ← map_smul, smul_eq_mul]
      · rw [hT z s fun h => hs (mem_linesOfDegree.2 h), zero_mul, map_zero]
    exact (congrArg₂ (· + ·) (hb z r).symm h2).trans (add_neg_cancel _)
  have hswap : ∀ x y, comap (fibreMap n aPart deg deg' de e M₁) A [y, x] = 0 →
      comap (fibreMap n aPart deg deg' de e M₁) A [x, y] = 0 := fun x y hxy =>
    (hA₂.mem.2.2 [] [] x y).trans ((congrArg _ hxy).trans (mul_zero _))
  refine ⟨M₁, f₁, isSymplecticEmbedding_of_sub_mem hM h.frame hM₁ hL, hL, h₁, hσ, ?_⟩
  rintro ⟨i | r, t⟩ ⟨(z | a) | s, u⟩ hx
  · cases hx
  · cases hx
  · cases hx
  · exact (sub_zero _).trans (hswap _ _ (apply_pair_eq_zero hA₂.mem (key z r)
      ⟨u, Sigma.ext rfl (heq_of_eq (@mul_one ℝ _ u).symm)⟩
      ⟨t, Sigma.ext rfl (heq_of_eq (@mul_one ℝ _ t).symm)⟩))
  · exact (sub_zero _).trans (hswap _ _ (hA₂.unmarked _ _ fun h' => by cases h'))
  · exact hA₂.sub_apply_lines (fun _ => isMarked_of_isLine) (h0' _) h₁.symm h₁.coeff_zero
      (mul_exp_frameFactor hdeg).symm rfl rfl

/-- A composite of embeddings is an embedding. -/
theorem IsSymplecticEmbedding.comp (hM : IsSymplecticEmbedding n deg deg' M)
    (hM' : IsSymplecticEmbedding n deg' deg'' M') :
    IsSymplecticEmbedding n deg deg'' fun x => Fintype.linearCombination ℝ M (M' x) := by
  refine ⟨fun x y hy => linearCombination_eq_zero hM.1 (hM'.1 x) y hy, fun v w => ?_⟩
  simp only [← map_smul, ← map_sum]
  rw [hM.pairing, hM'.2]

/-- **Fibre integrals in stages.** -/
theorem IsFibreIntegral.trans {κ κ' : LaurentSeries ℂ} (hF : F ∈ formalFunctions _ StateRing)
    (hM : IsSymplecticEmbedding n deg deg' M) (hM' : IsSymplecticEmbedding n deg' deg'' M')
    (hA : HasExponent IsResidual A F) (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (h : IsFibreIntegral n aPart deg deg' M L F Φ κ) (hΦ : Φ ∈ formalFunctions _ StateRing)
    (h' : IsFibreIntegral n aPart deg' deg'' M' L' Φ Ψ κ') :
    IsFibreIntegral n aPart deg deg'' (fun x => Fintype.linearCombination ℝ M (M' x))
      (L ⊔ L'.map (Fintype.linearCombination ℝ M)) F Ψ (κ * κ') := by
  obtain ⟨m, de, e, f, σ, q, hg, hσ, hev, rfl⟩ := (isFibreIntegral_iff_average hF).1 h
  obtain ⟨m', de', e', f', σ', q', hg', hσ', hev', rfl⟩ := (isFibreIntegral_iff_average hΦ).1 h'
  obtain ⟨M₁, f₁, hM₁, hL, h₁, hB, hu⟩ := hg.exists_uncoupled hF hM hA h0 σ
  have hI := (isFibreIntegral_iff_average hF).2 ⟨_, _, _, _, joinedMatch σ σ', _,
    h₁.joined hF hM₁ hM' hg' hA h0 hu, parity_joinedMatch σ σ' hσ hσ',
    even_card_compositeDegree hev hev', rfl⟩
  rw [gaussianFactor_joinedFrame σ σ' hσ' hM'.1 hg'.frame.2.1 joinedMatrix_submatrix
    ⟨hev, even_card_odd hg.symm hg.det_ne_zero⟩ ⟨hev', even_card_odd hg'.symm hg'.det_ne_zero⟩,
    hB] at hI
  -- the shifted rows are the rows modulo the subspace
  have hL' : ∀ v, Fintype.linearCombination ℝ M₁ v - Fintype.linearCombination ℝ M v ∈ L :=
    fun v => by
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
        ← Finset.sum_sub_distrib]
      exact sum_mem fun x _ => (smul_sub (v x) (M₁ x) (M x)).subst (motive := (· ∈ L))
        (Submodule.smul_mem _ _ (hL x))
  have hsup : L ⊔ L'.map (Fintype.linearCombination ℝ M₁) =
      L ⊔ L'.map (Fintype.linearCombination ℝ M) := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rintro _ ⟨v, hv, rfl⟩
    · rw [← sub_add_cancel (Fintype.linearCombination ℝ M₁ v) (Fintype.linearCombination ℝ M v)]
      exact Submodule.add_mem_sup (hL' v) ⟨v, hv, rfl⟩
    · rw [← sub_sub_cancel (Fintype.linearCombination ℝ M₁ v) (Fintype.linearCombination ℝ M v)]
      exact sub_mem (Submodule.mem_sup_right ⟨v, hv, rfl⟩) (Submodule.mem_sup_left (hL' v))
  rw [hsup] at hI
  exact hI.of_sub_mem hF (hM₁.comp hM') hA h0 (hM.comp hM').1 fun x => Submodule.mem_sup_left
    (neg_sub (Fintype.linearCombination ℝ M₁ (M' x)) (Fintype.linearCombination ℝ M (M' x)) ▸
      neg_mem (hL' (M' x)))

end Rows

/-- **BV pushforwards in stages**: a pushforward of a pushforward is the pushforward along the
composite embedding, over the sum of the first subspace and the image of the second. -/
theorem IsSeriesPushforward.trans {M : Matrix (Bool × ι × ρ') (Bool × ι × ρ) ℝ}
    {M' : Matrix (Bool × ι × ρ'') (Bool × ι × ρ') ℝ} (hA : HasExponent IsResidual A F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) (h : IsSeriesPushforward n aPart deg deg' M L F Φ)
    (h' : IsSeriesPushforward n aPart deg' deg'' M' L' Φ Ψ) :
    IsSeriesPushforward n aPart deg deg'' (M' * M) (L ⊔ L'.map M.vecMulLinear) F Ψ := by
  obtain ⟨hF, hM, Φ₀, z, d, hI, rfl⟩ := isSeriesPushforward_iff.1 h
  obtain ⟨hΦ, hM', Ψ₀, z', d', hI', rfl⟩ := isSeriesPushforward_iff.1 h'
  have hz : z ≠ 0 := fun hz => fibreConstant_ne_zero hM.1 ⟨L, hI⟩ (by rw [hz, map_zero])
  have hI₁ := hI'.smul (hbarMonomial z⁻¹ (-d))
  have hΦ₀ := Submodule.smul_mem _ (PowerSeries.C (hbarMonomial z⁻¹ (-d)) : StateRing) hΦ
  rw [monomial_smul_cancel hz] at hI₁ hΦ₀
  have hI₂ := hI.trans hF hM hM' hA h0 hΦ₀ hI₁
  rw [HahnSeries.single_mul_single] at hI₂
  have e : M.vecMulLinear = Fintype.linearCombination ℝ M := LinearMap.ext fun v =>
    (Matrix.vecMul_eq_sum ..).trans (Fintype.linearCombination_apply ..).symm
  rw [e, show M' * M = fun x => Fintype.linearCombination ℝ M (M' x) from funext fun x =>
    (Matrix.mul_apply_eq_vecMul ..).trans (LinearMap.congr_fun e (M' x))]
  exact isSeriesPushforward_iff.2 ⟨hF, hM.comp hM', _, _, _, hI₂, by
    rw [monomial_smul_smul, inv_mul_cancel_left₀ hz, neg_add_cancel_left]⟩

end FieldTheoryResults.BVBFV
