/-
Mixtures of three embeddings.
-/
import Canon.Lemmas.Bordism.Higher.FramedMappingFamily

/-!
# Mixtures of three embeddings

A combination of three vectors with copies of the first two in fresh coordinates, and the
mixture with weights `c₀ + c₁ + c₂ = 1` that adds a further copy of the first in coordinates of
its own. Equal mixtures of two triples have an equal component, so mixtures of embeddings are
embeddings.

## Main results

* `BraidedDualizability.FFT.eq_or_eq_or_eq_of_mixThree_eq`: equal mixtures share a component.
* `BraidedDualizability.FFT.mfderiv_apply_triple`: the differential of a linear map of a triple.
-/

open Set Function HigherBord HigherBord.PBordFrGamma
open scoped Manifold ContDiff

noncomputable section

namespace BraidedDualizability.FFT

variable (r n : ℕ)

/-- The combination `a₀ u₀ + a₁ u₁ + a₂ u₂ + d₀ u₀⁺ + d₁ u₁⁺` of three vectors, where `u⁺` is
the copy of `u` in fresh coordinates. -/
def combine (a : Fin 3 → ℝ) (d : Fin 2 → ℝ) :
    (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)))
      →L[ℝ] (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ) :=
  (a 0 • padProd r (r + (r + n)) n + d 0 • freshCLM r n).comp (ContinuousLinearMap.fst ℝ _ _) +
    (a 1 • padProd r (r + (r + n)) n + d 1 • freshCLM r n).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (a 2 • padProd r (r + (r + n)) n).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

variable {r n}

/-- The value of a combination. -/
theorem combine_apply (a : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (u₀ u₁ u₂ : (Fin r → ℝ) × (Fin n → ℝ)) :
    combine r n a d (u₀, u₁, u₂) = a 0 • padProd r _ n u₀ + d 0 • freshCLM r n u₀ +
      (a 1 • padProd r _ n u₁ + d 1 • freshCLM r n u₁) + a 2 • padProd r _ n u₂ :=
  rfl

/-- The old and the fresh coordinates of a combination. -/
theorem oldProj_combine (a : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (u₀ u₁ u₂ : (Fin r → ℝ) × (Fin n → ℝ)) :
    oldProj r n (combine r n a d (u₀, u₁, u₂)) = a 0 • u₀ + a 1 • u₁ + a 2 • u₂ ∧
      freshProj r n (combine r n a d (u₀, u₁, u₂)) = d 0 • u₀ + d 1 • u₁ := by
  constructor
  · simp only [combine_apply, map_add, map_smul, (oldProj_padProd r n _).1,
      (oldProj_padProd r n _).2, smul_zero, add_zero]
  · simp only [combine_apply, map_add, map_smul, (freshProj_freshCLM r n _).1,
      (freshProj_freshCLM r n _).2, smul_zero, add_zero, zero_add]

/-- The box coordinates of a combination. -/
theorem combine_snd (a : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (u₀ u₁ u₂ : (Fin r → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (combine r n a d (u₀, u₁, u₂)).2 i = a 0 * u₀.2 i + a 1 * u₁.2 i + a 2 * u₂.2 i := by
  simp [combine_apply, padProd, freshCLM]

variable (r n)

/-- The mixture with weights `c`: the combination with the weights `c` and the copies
`c₀ (1 - c₀)` and `c₁ c₂`, and `c₀ c₁ c₂` times a further copy of the first vector. -/
def mixThree (c : Fin 3 → ℝ) :
    (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)))
      →L[ℝ] (Fin (r + (r + n) + (r + (r + n) + n)) → ℝ) × (Fin n → ℝ) :=
  (padProd (r + (r + n)) _ n).comp (combine r n c ![c 0 * (1 - c 0), c 1 * c 2]) +
    (c 0 * c 1 * c 2) • ((freshCLM (r + (r + n)) n).comp
      ((padProd r (r + (r + n)) n).comp (ContinuousLinearMap.fst ℝ _ _)))

variable {r n}

/-- The value of a mixture. -/
theorem mixThree_apply (c : Fin 3 → ℝ) (U : ((Fin r → ℝ) × (Fin n → ℝ)) ×
    ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ))) :
    mixThree r n c U = padProd (r + (r + n)) _ n (combine r n c ![c 0 * (1 - c 0), c 1 * c 2] U) +
      (c 0 * c 1 * c 2) • freshCLM (r + (r + n)) n (padProd r (r + (r + n)) n U.1) :=
  rfl

/-- The box coordinates of a mixture. -/
theorem mixThree_snd (c : Fin 3 → ℝ) (u₀ u₁ u₂ : (Fin r → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (mixThree r n c (u₀, u₁, u₂)).2 i = c 0 * u₀.2 i + c 1 * u₁.2 i + c 2 * u₂.2 i := by
  rw [← combine_snd c ![c 0 * (1 - c 0), c 1 * c 2] u₀ u₁ u₂ i]
  simp [mixThree_apply, padProd, freshCLM]

/-- Where one weight vanishes a mixture is the combination. -/
theorem extendZeroProd_mixThree {c : Fin 3 → ℝ} (h : c 0 * c 1 * c 2 = 0)
    (U : ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)) ×
      ((Fin r → ℝ) × (Fin n → ℝ))) :
    extendZeroProd _ n (mixThree r n c U) =
      extendZeroProd _ n (combine r n c ![c 0 * (1 - c 0), c 1 * c 2] U) := by
  rw [mixThree_apply, h, zero_smul, add_zero]
  exact extendZeroProd_padProd (Nat.le_add_right _ _) n _

/-- If two triples have the same mixture, one of their components is equal. -/
theorem eq_or_eq_or_eq_of_mixThree_eq {c : Fin 3 → ℝ} (hc : c 0 + c 1 + c 2 = 1)
    {u₀ u₁ u₂ w₀ w₁ w₂ : (Fin r → ℝ) × (Fin n → ℝ)}
    (h : mixThree r n c (u₀, u₁, u₂) = mixThree r n c (w₀, w₁, w₂)) :
    u₀ = w₀ ∨ u₁ = w₁ ∨ u₂ = w₂ := by
  have h₁ := congrArg (oldProj (r + (r + n)) n) h
  have h₂ := congrArg (freshProj (r + (r + n)) n) h
  simp only [mixThree_apply, map_add, map_smul, (freshProj_freshCLM _ n _).1,
    (freshProj_freshCLM _ n _).2, (oldProj_padProd _ n _).1, (oldProj_padProd _ n _).2,
    smul_zero, add_zero, zero_add] at h₁ h₂
  by_cases he : c 0 * c 1 * c 2 = 0
  swap
  · refine Or.inl (extendZeroProd_injective r n ?_)
    have e := congrArg (extendZeroProd _ n) (smul_right_injective _ he h₂)
    rwa [extendZeroProd_padProd (Nat.le_add_right _ _),
      extendZeroProd_padProd (Nat.le_add_right _ _)] at e
  obtain ⟨o, f⟩ := oldProj_combine c ![c 0 * (1 - c 0), c 1 * c 2] u₀ u₁ u₂
  obtain ⟨o', f'⟩ := oldProj_combine c ![c 0 * (1 - c 0), c 1 * c 2] w₀ w₁ w₂
  have ho := o.symm.trans ((congrArg (oldProj r n) h₁).trans o')
  have hf := f.symm.trans ((congrArg (freshProj r n) h₁).trans f')
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
  rcases mul_eq_zero.1 he with h01 | h2
  · rcases mul_eq_zero.1 h01 with h0 | h1
    · simp only [h0, zero_mul, zero_smul, zero_add] at ho hf hc
      by_cases h12 : c 1 * c 2 = 0
      · rcases mul_eq_zero.1 h12 with h | h
        · simp only [h, zero_smul, zero_add] at ho hc
          exact Or.inr (Or.inr (by simpa [hc] using ho))
        · simp only [h, zero_smul, add_zero] at ho hc
          exact Or.inr (Or.inl (by simpa [hc] using ho))
      · exact Or.inr (Or.inl (smul_right_injective _ h12 hf))
    · simp only [h1, zero_mul, zero_smul, add_zero] at ho hf hc
      have h2 : c 2 = 1 - c 0 := by linarith
      by_cases h02 : c 0 * (1 - c 0) = 0
      · rcases mul_eq_zero.1 h02 with h | h
        · exact Or.inr (Or.inr (by simpa [h, h2] using ho))
        · exact Or.inl (by simpa [(by linarith : c 0 = 1), h2] using ho)
      · exact Or.inl (smul_right_injective _ h02 hf)
  · simp only [h2, mul_zero, zero_smul, add_zero] at ho hf hc
    have h1 : c 1 = 1 - c 0 := by linarith
    by_cases h01 : c 0 * (1 - c 0) = 0
    · rcases mul_eq_zero.1 h01 with h | h
      · exact Or.inr (Or.inl (by simpa [h, h1] using ho))
      · exact Or.inl (by simpa [(by linarith : c 0 = 1), h1] using ho)
    · exact Or.inl (smul_right_injective _ h01 hf)

/-- The combinations depend smoothly on the coefficients and the triple. -/
theorem contDiff_combine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → Fin 3 → ℝ}
    {d : X → Fin 2 → ℝ} {U : X → ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)) ×
      ((Fin r → ℝ) × (Fin n → ℝ))}
    (ha : ∀ i, ContDiff ℝ ∞ fun x => a x i) (hd : ∀ i, ContDiff ℝ ∞ fun x => d x i)
    (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ fun x => combine r n (a x) (d x) (U x) :=
  ((((ha 0).smul ((padProd r _ n).contDiff.comp hU.fst)).add
    ((hd 0).smul ((freshCLM r n).contDiff.comp hU.fst))).add
    (((ha 1).smul ((padProd r _ n).contDiff.comp hU.snd.fst)).add
      ((hd 1).smul ((freshCLM r n).contDiff.comp hU.snd.fst)))).add
    ((ha 2).smul ((padProd r _ n).contDiff.comp hU.snd.snd))

/-- The mixtures depend smoothly on the weights and the triple. -/
theorem contDiff_mixThree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → Fin 3 → ℝ} {U : X → ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)) ×
      ((Fin r → ℝ) × (Fin n → ℝ))}
    (hc : ∀ i, ContDiff ℝ ∞ fun x => c x i) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ fun x => mixThree r n (c x) (U x) :=
  ((padProd (r + (r + n)) _ n).contDiff.comp (contDiff_combine
    (d := fun x => ![c x 0 * (1 - c x 0), c x 1 * c x 2]) hc
    (Fin.forall_fin_two.2 ⟨(hc 0).mul (contDiff_const.sub (hc 0)), (hc 1).mul (hc 2)⟩) hU)).add
    ((((hc 0).mul (hc 1)).mul (hc 2)).smul
      ((freshCLM _ n).contDiff.comp ((padProd r _ n).contDiff.comp hU.fst)))

/-- The differential of a linear map of a triple of maps is the linear map of their
differentials. -/
theorem mfderiv_apply_triple {M : Type} [TopologicalSpace M] [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)) ×
      ((Fin r → ℝ) × (Fin n → ℝ))) →L[ℝ] W)
    {f₀ f₁ f₂ : M → (Fin r → ℝ) × (Fin n → ℝ)} {x : M}
    (h₀ : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f₀ x)
    (h₁ : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f₁ x)
    (h₂ : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f₂ x)
    (v : TangentSpace (𝓡∂ n) x) :
    mfderiv (𝓡∂ n) 𝓘(ℝ, W) (fun y => T (f₀ y, f₁ y, f₂ y)) x v =
      T (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f₀ x v,
        mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f₁ x v,
        mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f₂ x v) := by
  have a₀ := h₀.hasMFDerivAt
  have a₁ := h₁.hasMFDerivAt
  have a₂ := h₂.hasMFDerivAt
  have hpair : HasMFDerivAt (𝓡∂ n)
      𝓘(ℝ, ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)))
      (fun y => (f₁ y, f₂ y)) x _ := ⟨a₁.1.prodMk a₂.1, a₁.2.prodMk a₂.2⟩
  have hall : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, ((Fin r → ℝ) × (Fin n → ℝ)) ×
      ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)))
      (fun y => (f₀ y, f₁ y, f₂ y)) x _ := ⟨a₀.1.prodMk hpair.1, a₀.2.prodMk hpair.2⟩
  exact congrArg (fun L => L v) (T.hasFDerivAt.hasMFDerivAt.comp x hall).mfderiv

end BraidedDualizability.FFT
