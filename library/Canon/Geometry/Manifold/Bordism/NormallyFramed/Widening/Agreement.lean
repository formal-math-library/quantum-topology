import Canon.Geometry.Manifold.Bordism.NormallyFramed


noncomputable section

namespace NormallyFramedAgreement

open Manifold Manifold.NormallyFramedImmersion
open scoped Manifold ContDiff

theorem toDFramingStd_standardInclusion_apply {k n : ℕ}
    (f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
      (Fin (n - k)) (Fin n))
    (hf : ∀ x (i : Fin n), f.toFun x i = if h : (i : ℕ) < k then x ⟨i, h⟩ else 0)
    (hs : ∀ j x, f.normalFrame j x = Pi.single (⟨k + j, by have := j.2; omega⟩ : Fin n) 1)
    (x : EuclideanSpace ℝ (Fin k))
    (a : EuclideanSpace ℝ
      (Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))))
    (v : EuclideanSpace ℝ (Fin k)) :
    f.toDFramingStd.toFraming.toTrivialization ⟨x, (a, v)⟩ = (x, (a, v)) := by
  have hk : k ≤ n := by
    have h := f.finrank_add_card
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      if h : (i : ℕ) < k then EuclideanSpace.proj (⟨i, h⟩ : Fin k) else 0
  have hL : ∀ y (i : Fin n), L y i = if h : (i : ℕ) < k then y ⟨i, h⟩ else 0 := fun y i => by
    by_cases h : (i : ℕ) < k <;> simp [L, h]
  have hfL : f.toFun = L := funext fun y => funext fun i => (hf y i).trans (hL y i).symm
  have hd : mfderivVec 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.toFun x = L := by
    rw [hfL]; exact L.mfderiv_eq
  have e : f.toDFramingStd.toFraming.toTrivialization ⟨x, (a, v)⟩ =
      (x, standardSplit n k hk
        (f.blackboardFrame x (reindexFrame (finCongr (card_sub_finrank n k)) a, v))) := rfl
  rw [e]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext j
    obtain ⟨j, hj⟩ := j
    have hj' : j < n - k := by
      simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hj
    change (∑ i, reindexFrame (finCongr (card_sub_finrank n k)) a i • f.normalFrame i x +
      mfderivVec _ f.toFun x v) ⟨k + j, by omega⟩ = a ⟨j, hj⟩
    rw [hd, Pi.add_apply, hL, dif_neg (by change ¬ (k + j < k); omega), add_zero,
      Finset.sum_apply, Finset.sum_eq_single ⟨j, hj'⟩]
    · rw [hs, Pi.smul_apply, Pi.single_apply, if_pos rfl, smul_eq_mul, mul_one]
      rfl
    · intro i _ hi
      rw [hs, Pi.smul_apply, Pi.single_apply, if_neg, smul_zero]
      intro h
      simp only [Fin.mk.injEq] at h
      exact hi (Fin.ext (by change (i : ℕ) = j; omega))
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext i
    change (∑ l, reindexFrame (finCongr (card_sub_finrank n k)) a l • f.normalFrame l x +
      mfderivVec _ f.toFun x v) (Fin.castLE hk i) = v i
    rw [hd, Pi.add_apply, hL, dif_pos (show ((Fin.castLE hk i : Fin n) : ℕ) < k from i.2),
      Finset.sum_apply, Finset.sum_eq_zero, zero_add]
    · rfl
    · intro l _
      rw [hs, Pi.smul_apply, Pi.single_apply, if_neg, smul_zero]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      omega

theorem toDFramingStd_standardInclusion (k n : ℕ) (hk : k ≤ n) :
    ∃ f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
        (Fin (n - k)) (Fin n),
      (∀ x (i : Fin n), f.toFun x i = if h : (i : ℕ) < k then x ⟨i, h⟩ else 0) ∧
      (∀ j x, f.normalFrame j x = Pi.single (⟨k + j, by have := j.2; omega⟩ : Fin n) 1) ∧
      ∀ x (a : EuclideanSpace ℝ
          (Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))))
        (v : EuclideanSpace ℝ (Fin k)),
        f.toDFramingStd.toFraming.toTrivialization ⟨x, (a, v)⟩ = (x, (a, v)) := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      if h : (i : ℕ) < k then EuclideanSpace.proj (⟨i, h⟩ : Fin k) else 0
  have hL : ∀ y (i : Fin n), L y i = if h : (i : ℕ) < k then y ⟨i, h⟩ else 0 := fun y i => by
    by_cases h : (i : ℕ) < k <;> simp [L, h]
  have hd : ∀ y, mfderivVec 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (L : _ → Fin n → ℝ) y = L :=
    fun _ => L.mfderiv_eq
  let g : Fin (n - k) → Fin n := fun j => ⟨k + j, by have := j.2; omega⟩
  have hg : Function.Injective g := fun i j h => by
    have := congrArg Fin.val h; simp only [g] at this; exact Fin.ext (by omega)
  let f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
      (Fin (n - k)) (Fin n) :=
    { toFun := L
      contMDiff_toFun := L.contMDiff
      injective_mfderiv := fun y u w h => by
        rw [hd] at h
        ext i
        have hi := congrFun h (Fin.castLE hk i)
        have hik : ((Fin.castLE hk i : Fin n) : ℕ) < k := i.2
        rwa [hL, hL, dif_pos hik, dif_pos hik] at hi
      finrank_add_card := by
        simp only [finrank_euclideanSpace_fin, Fintype.card_fin]; omega
      normalFrame := fun j _ => Pi.single (g j) 1
      contMDiff_normalFrame := fun _ => contMDiff_const
      normalFrame_dotProduct := fun y j w => by
        rw [hd, single_dotProduct, hL, dif_neg (by change ¬ (k + (j : ℕ) < k); omega), mul_zero]
      linearIndependent_normalFrame := fun _ =>
        (Pi.linearIndependent_single_one (Fin n) ℝ).comp g hg }
  have hf : ∀ x (i : Fin n), f.toFun x i = if h : (i : ℕ) < k then x ⟨i, h⟩ else 0 := hL
  have hs : ∀ j x, f.normalFrame j x = Pi.single (⟨k + j, by have := j.2; omega⟩ : Fin n) 1 :=
    fun _ _ => rfl
  exact ⟨f, hf, hs, toDFramingStd_standardInclusion_apply f hf hs⟩

theorem toDFramingStd_standardInclusion_positiveFrame
    (f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (Fin (2 - 1)) (Fin 2))
    (hf : ∀ x (i : Fin 2), f.toFun x i = if h : (i : ℕ) < 1 then x ⟨i, h⟩ else 0)
    (hs : ∀ j x, f.normalFrame j x = Pi.single (⟨1 + j, by have := j.2; omega⟩ : Fin 2) 1)
    (x ε : EuclideanSpace ℝ (Fin 1)) (hε : 0 < ε 0)
    (o : EuclideanSpace ℝ
      (Fin (Fintype.card (Fin 2) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))))
    (ho : ∀ j, o j = 1) :
    0 < Matrix.det !![
      (standardSplit 2 1 one_le_two).symm
        (f.toDFramingStd.toFraming.toTrivialization ⟨x, (0, ε)⟩).2 0,
      (standardSplit 2 1 one_le_two).symm
        (f.toDFramingStd.toFraming.toTrivialization ⟨x, (o, 0)⟩).2 0;
      (standardSplit 2 1 one_le_two).symm
        (f.toDFramingStd.toFraming.toTrivialization ⟨x, (0, ε)⟩).2 1,
      (standardSplit 2 1 one_le_two).symm
        (f.toDFramingStd.toFraming.toTrivialization ⟨x, (o, 0)⟩).2 1] := by
  have h0 : ∀ p, (standardSplit 2 1 one_le_two).symm p 0 = p.2 0 := fun p => by
    have h := congrArg (fun q => q.2 0) ((standardSplit 2 1 one_le_two).apply_symm_apply p)
    exact h
  have h1 : ∀ p, (standardSplit 2 1 one_le_two).symm p 1 = p.1 ⟨0, by simp⟩ := fun p => by
    have h := congrArg (fun q => q.1 ⟨0, by simp⟩)
      ((standardSplit 2 1 one_le_two).apply_symm_apply p)
    exact h
  have eε : (f.toDFramingStd.toFraming.toTrivialization ⟨x, (0, ε)⟩).2 = (0, ε) :=
    congrArg Prod.snd (toDFramingStd_standardInclusion_apply f hf hs x 0 ε)
  have eo : (f.toDFramingStd.toFraming.toTrivialization ⟨x, (o, 0)⟩).2 = (o, 0) :=
    congrArg Prod.snd (toDFramingStd_standardInclusion_apply f hf hs x o 0)
  rw [h0, h0, h1, h1, eε, eo, Matrix.det_fin_two_of, ho]
  simpa only [PiLp.zero_apply, mul_one, mul_zero, sub_zero] using hε

end NormallyFramedAgreement
