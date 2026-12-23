import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Defs

/-!
# Approximations scaled by a function of the parameter

Over a straight wall the identity approximates the inverse, and the segment from the old link
vector to a combination of it with an approximation is a part of the old segment, so combinations
by functions of the parameter with values in `[0, 1]` approximate as well.

## Main definitions

* `CobordismSingularities.Extend.mixApprox g G`: the combination of the identity and `G`.

## Main results

* `CobordismSingularities.Extend.IsWallApprox.mix`: it is an approximation.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ}

/-- The functions `G` combined with the identity by the function `g` of the parameter. -/
def mixApprox {i : ℕ} (g : (Fin (l + 1) → ℝ) → ℝ)
    (G : Fin (i + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ) :
    Fin (i + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ :=
  fun j β a y => (1 - g y.2.2.1) • a + g y.2.2.1 • G j β a y

/-- **Over a straight wall a combination with the identity is an approximation.** -/
theorem IsWallApprox.mix {X : SingularityShape n k} {i : Fin k}
    {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x} {W : ℝ}
    {p : X.toStructured.Tuple m K l}
    {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
    (h : IsWallApprox X i R W p G) {g : (Fin (l + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ s : ExtSimplex l, g s.1 ∈ Icc (0 : ℝ) 1)
    (hstr : ∀ j β, ∀ q ∈ wallSource p i j β,
      freePart k i (wallFun p i j β q).1 = linkEmb k i q.2.1 ∧
        freePart k i (wallFun p i j β q).2 = linkEmb k i q.2.2) :
    IsWallApprox X i R W p (mixApprox g G) := by
  intro β
  obtain ⟨N, O, F, hA⟩ := h β
  let a : (Fin N → ℝ) × Ambient N n l → ℝ := fun q => g q.2.2.2
  have ha : ContDiff ℝ ∞ a :=
    hg.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  refine ⟨N, O, fun j q => (1 - a q) • q.1 + a q • F j q, hA.le, hA.isOpen,
    fun j => ((contDiff_const.sub ha).smul contDiff_fst).contDiffOn.add
      (ha.contDiffOn.smul (hA.contDiffOn j)),
    fun j b y hy => ?_, fun m' j hj q hq hlt => ?_, fun m' q hq hproj => ?_,
    fun j q hq => ?_⟩
  · funext c
    show (1 - g y.2.2.1) * b c + g y.2.2.1 * G j β b y c = _
    rw [show G j β b y = extendMap N (F j) b y from hA.eq j b y hy]
    by_cases hc : c < N
    · simp [extendMap, hc, a, restrictPoint, restrictSeq]
    · simp only [extendMap, dif_neg hc]
      ring
  · obtain ⟨hm, he⟩ := hA.band m' j hj q hq hlt
    refine ⟨hm, ?_⟩
    simp only [a, he, BandCoords.replace, smul_add, smul_sub, sub_smul, one_smul]
    abel
  · simp only [map_add, map_smul, hproj, hA.support m' q hq hproj]
  obtain ⟨y, y', x, v, hy, hv, hy', hx, hxO, hseg⟩ := hA.source j q hq
  obtain ⟨h1, h2⟩ := hstr j β q hq
  refine ⟨y, y', x, v, hy, hv, hy', hx, hxO, fun x₀ hx₀ τ hτ => ?_⟩
  obtain rfl : y' = y := extendZero_injective N (hy'.trans (h1.symm.trans hy.symm))
  set σ := g x.toAmbient.2.2 with hσdef
  have hσ : σ ∈ Icc (0 : ℝ) 1 := hmem x.2.2
  have hτσ : τ * σ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hτ.1 hσ.1, mul_le_one₀ hτ.2 hσ.1 hσ.2⟩
  obtain ⟨e1, e2, e3⟩ := hseg x₀ hx₀ _ hτσ
  have hval : (1 - τ) • y' + τ • ((1 - a (y', x.toAmbient)) • y' + a (y', x.toAmbient) •
      F j (y', x.toAmbient)) = (1 - τ * σ) • y' + (τ * σ) • F j (y', x.toAmbient) := by
    funext c
    simp only [a, ← hσdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : fderiv ℝ (fun q => (1 - a q) • q.1 + a q • F j q) (y', x.toAmbient) (v, 0) =
      (1 - σ) • v + σ • fderiv ℝ (F j) (y', x.toAmbient) (v, 0) := by
    have hda : HasFDerivAt a (fderiv ℝ a (y', x.toAmbient)) (y', x.toAmbient) :=
      (ha.differentiable (by simp) _).hasFDerivAt
    have hdF : HasFDerivAt (F j) (fderiv ℝ (F j) (y', x.toAmbient)) (y', x.toAmbient) :=
      (((hA.contDiffOn j).differentiableOn (by simp)).differentiableAt
        ((hA.isOpen j).mem_nhds hxO)).hasFDerivAt
    have hzero : fderiv ℝ a (y', x.toAmbient) (v, 0) = 0 := by
      let π : (Fin N → ℝ) × Ambient N n l →L[ℝ] (Fin (l + 1) → ℝ) :=
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ)).comp
          ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin n → ℝ) × (Fin (l + 1) → ℝ))).comp
            (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Ambient N n l)))
      have hg' : HasFDerivAt a ((fderiv ℝ g (π (y', x.toAmbient))).comp π) (y', x.toAmbient) :=
        HasFDerivAt.comp (g := g) _ (hg.differentiable (by simp) _).hasFDerivAt π.hasFDerivAt
      rw [hg'.fderiv]
      simp [π]
    have hd' : HasFDerivAt (fun q => (1 - a q) • q.1 + a q • F j q) _ (y', x.toAmbient) :=
      ((hda.const_sub 1).smul hasFDerivAt_fst).add (hda.smul hdF)
    rw [hd'.fderiv]
    simp [hzero, a, hσdef]
  refine ⟨?_, ?_, fun h0 h0' => ?_⟩
  · simp only [hval]
    exact e1
  · simp only [hval]
    exact e2
  · have := e3 h0 h0'
    simp only [hval, hd]
    convert this using 3
    rename_i c
    have hvc : extendZero N v c = linkEmb k i q.2.2 c := congrFun (hv.trans h2) c
    simp only [extendZero] at hvc ⊢
    split_ifs at hvc ⊢ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hvc] <;> ring

end CobordismSingularities.Extend
