import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Folding box directions into the ambient space

In `ℝ^∞ × ℝ^(1+k)` the first `k` box coordinates, scaled by weights, are moved into new first
coordinates of `ℝ^∞`, which leaves the last box coordinate; in the other direction a point of
`ℝ^∞ × ℝ` is held at height `0` in `k` new directions. A weight `μ` interpolates between the
identity and the composite of the two. All three maps are induced on `ℝ^r × ℝ^d` by families of
injective linear maps.

## Main definitions

* `HigherBord.foldInf c`, `HigherBord.heightInf k`, `HigherBord.mixInf μ c`: the three maps.
* `HigherBord.foldFamily`, `HigherBord.heightMap`, `HigherBord.mixFamily`: their linear maps.
-/

open scoped ContDiff

namespace HigherBord

variable {r k l : ℕ}

/-- The last of `1 + k` directions. -/
abbrev lastDir (k : ℕ) : Fin (1 + k) := Fin.addNat 0 k

/-- One of the first `k` of `1 + k` directions. -/
abbrev lowerDir (a : Fin k) : Fin (1 + k) := Fin.castLE (Nat.le_add_left k 1) a

/-- A direction that is not one of the first `k` is the last. -/
theorem eq_lastDir_of_not_lt {i : Fin (1 + k)} (h : ¬(i : ℕ) < k) : i = lastDir k :=
  Fin.ext (by have := i.isLt; simp; omega)

/-- The last direction is not one of the first `k`. -/
theorem lastDir_not_lt (k : ℕ) : ¬(lastDir k : ℕ) < k := by simp

/-- The only direction after the last is the last. -/
theorem eq_lastDir_of_le {i : Fin (1 + k)} (h : lastDir k ≤ i) : i = lastDir k :=
  eq_lastDir_of_not_lt fun hi => lastDir_not_lt k (lt_of_le_of_lt (Fin.le_def.1 h) hi)

/-- The scaled coordinates `u` in front of the sequence `v`. -/
def foldVec (c u : Fin k → ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun a => if h : a < k then c ⟨a, h⟩ * u ⟨a, h⟩ else v (a - k)

/-- The first `k` box coordinates, scaled by `c`, are moved into the ambient space. -/
def foldInf (c : Fin k → ExtSimplex l → ℝ) (x : TotalInf (1 + k) l) : TotalInf 1 l :=
  (foldVec (fun a => c a x.2.2) (fun a => x.2.1 (lowerDir a)) x.1,
    fun _ => x.2.1 (lastDir k), x.2.2)

/-- A point is held at height `0` in `k` new first directions. -/
def heightInf (k : ℕ) (x : TotalInf 1 l) : TotalInf (1 + k) l :=
  (x.1, fun i => if (i : ℕ) < k then 0 else x.2.1 0, x.2.2)

/-- With the weight `μ` at the parameter, between the identity and folding followed by holding
at height `0`. -/
def mixInf (μ : ExtSimplex l → ℝ) (c : Fin k → ExtSimplex l → ℝ) (x : TotalInf (1 + k) l) :
    TotalInf (1 + k) l :=
  (fun a => (1 - μ x.2.2) * x.1 a + μ x.2.2 * (foldInf c x).1 a,
    fun i => if (i : ℕ) < k then (1 - μ x.2.2) * x.2.1 i else x.2.1 i, x.2.2)

/-- Holding at height `0` is injective. -/
theorem heightInf_injective : Function.Injective (heightInf (l := l) k) := by
  intro x y h
  refine Prod.ext (congrArg (fun z => z.1) h) (Prod.ext (funext fun a => ?_)
    (congrArg (fun z => z.2.2) h))
  have := congrFun (congrArg (fun z => z.2.1) h) (lastDir k)
  simp only [heightInf, if_neg (lastDir_not_lt k)] at this
  rwa [Subsingleton.elim a 0]

/-- Folding with nonzero weights is injective. -/
theorem foldInf_injective {c : Fin k → ExtSimplex l → ℝ} (hc : ∀ a s, c a s ≠ 0) :
    Function.Injective (foldInf c) := by
  intro x y h
  have hs : x.2.2 = y.2.2 := congrArg (fun z => z.2.2) h
  have hv : ∀ a, foldVec (fun b => c b x.2.2) (fun b => x.2.1 (lowerDir b)) x.1 a =
      foldVec (fun b => c b y.2.2) (fun b => y.2.1 (lowerDir b)) y.1 a :=
    congrFun (congrArg (fun z => z.1) h)
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) hs)
  · have := hv (a + k)
    simp only [foldVec, dif_neg (show ¬a + k < k by omega), Nat.add_sub_cancel] at this
    exact this
  · by_cases hi : (i : ℕ) < k
    · have := hv i
      simp only [foldVec, dif_pos hi, hs] at this
      exact mul_left_cancel₀ (hc _ _) this
    · rw [eq_lastDir_of_not_lt hi]
      exact congrFun (congrArg (fun z => z.2.1) h) 0

/-- With the weight `0` nothing moves. -/
theorem mixInf_of_eq_zero {μ : ExtSimplex l → ℝ} (c : Fin k → ExtSimplex l → ℝ)
    (x : TotalInf (1 + k) l) (h : μ x.2.2 = 0) : mixInf μ c x = x := by
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · simp [mixInf, h]
  · simp [mixInf, h]

/-- With the weight `1` a point is folded and held at height `0`. -/
theorem mixInf_of_eq_one {μ : ExtSimplex l → ℝ} (c : Fin k → ExtSimplex l → ℝ)
    (x : TotalInf (1 + k) l) (h : μ x.2.2 = 1) : mixInf μ c x = heightInf k (foldInf c x) := by
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · simp [mixInf, heightInf, h]
  · by_cases hi : (i : ℕ) < k
    · simp [mixInf, heightInf, h, hi]
    · obtain rfl := eq_lastDir_of_not_lt hi
      simp [mixInf, heightInf, foldInf]

/-- Interpolating with nonzero weights is injective. -/
theorem mixInf_injective (μ : ExtSimplex l → ℝ) {c : Fin k → ExtSimplex l → ℝ}
    (hc : ∀ a s, c a s ≠ 0) : Function.Injective (mixInf μ c) := by
  intro x y h
  have hs : x.2.2 = y.2.2 := congrArg (fun z => z.2.2) h
  by_cases h1 : μ x.2.2 = 1
  · rw [mixInf_of_eq_one c x h1, mixInf_of_eq_one c y (hs ▸ h1)] at h
    exact foldInf_injective hc (heightInf_injective h)
  · have ht : x.2.1 = y.2.1 := funext fun i => by
      have := congrFun (congrArg (fun z => z.2.1) h) i
      by_cases hi : (i : ℕ) < k
      · simp only [mixInf, if_pos hi, ← hs] at this
        exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm h1)) this
      · simpa [mixInf, if_neg hi] using this
    refine Prod.ext (funext fun a => ?_) (Prod.ext ht hs)
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      have hv : foldVec (fun b => c b x.2.2) (fun b => x.2.1 (lowerDir b)) x.1 a =
          foldVec (fun b => c b x.2.2) (fun b => x.2.1 (lowerDir b)) y.1 a := by
        by_cases hak : a < k
        · simp [foldVec, hak]
        · rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk
            have := congrFun (congrArg (fun z => z.1) h) a
            simp only [mixInf, foldInf, foldVec, hs] at this
            simp only [foldVec]
            simpa [← add_mul] using this
          · simp only [foldVec, dif_neg hak]
            exact ih _ (by omega)
      have := congrFun (congrArg (fun z => z.1) h) a
      simp only [mixInf, foldInf] at this
      rw [← hs, ← ht, hv] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm h1)) (by linarith)

/-- Folding as a family of linear maps, for weights `c` at the parameters. -/
noncomputable def foldFamily (r : ℕ) (c : Fin k → (Fin (l + 1) → ℝ) → ℝ) (s : Fin (l + 1) → ℝ) :
    ((Fin r → ℝ) × (Fin (1 + k) → ℝ)) →L[ℝ] (Fin (k + r) → ℝ) × (Fin 1 → ℝ) :=
  (ContinuousLinearMap.pi (Fin.addCases
    (fun a => c a s • (ContinuousLinearMap.proj (lowerDir a)).comp
      (ContinuousLinearMap.snd ℝ _ _))
    (fun b => (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.fst ℝ _ _)))).prod
    (ContinuousLinearMap.pi fun _ =>
      (ContinuousLinearMap.proj (lastDir k)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Holding at height `0` as a linear map. -/
noncomputable def heightMap (r k : ℕ) :
    ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin (1 + k) → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
    if (i : ℕ) < k then 0
    else (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Interpolation as a family of linear maps. -/
noncomputable def mixFamily (r : ℕ) (μ : (Fin (l + 1) → ℝ) → ℝ)
    (c : Fin k → (Fin (l + 1) → ℝ) → ℝ) (s : Fin (l + 1) → ℝ) :
    ((Fin r → ℝ) × (Fin (1 + k) → ℝ)) →L[ℝ] (Fin (k + r) → ℝ) × (Fin (1 + k) → ℝ) :=
  (ContinuousLinearMap.pi fun a : Fin (k + r) =>
    (1 - μ s) • (if h : (a : ℕ) < r then
      (ContinuousLinearMap.proj (⟨a, h⟩ : Fin r)).comp (ContinuousLinearMap.fst ℝ _ _) else 0) +
    μ s • (ContinuousLinearMap.proj a).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (foldFamily r c s))).prod
    (ContinuousLinearMap.pi fun i => (if (i : ℕ) < k then 1 - μ s else 1) •
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The coordinates of a folded vector, extended by zero. -/
theorem extendZero_foldFamily (c : Fin k → (Fin (l + 1) → ℝ) → ℝ) (s : Fin (l + 1) → ℝ)
    (z : (Fin r → ℝ) × (Fin (1 + k) → ℝ)) :
    extendZero (k + r) (foldFamily r c s z).1 =
      foldVec (fun a => c a s) (fun a => z.2 (lowerDir a)) (extendZero r z.1) := by
  funext a
  simp only [extendZero, foldVec, foldFamily, ContinuousLinearMap.prod_apply]
  by_cases hk : a < k
  · rw [dif_pos (show a < k + r by omega), dif_pos hk, ContinuousLinearMap.pi_apply,
      show (⟨a, by omega⟩ : Fin (k + r)) = Fin.castAdd r ⟨a, hk⟩ from Fin.ext rfl,
      Fin.addCases_left]
    rfl
  · rw [dif_neg hk]
    by_cases hr : a < k + r
    · rw [dif_pos hr, dif_pos (show a - k < r by omega), ContinuousLinearMap.pi_apply,
        show (⟨a, hr⟩ : Fin (k + r)) = Fin.natAdd k ⟨a - k, by omega⟩ from
          Fin.ext (by simp; omega), Fin.addCases_right]
      rfl
    · rw [dif_neg hr, dif_neg (by omega)]

/-- Folding is induced by its linear maps. -/
theorem toInf_foldFamily (c : Fin k → (Fin (l + 1) → ℝ) → ℝ) (x : Total r (1 + k) l) :
    Total.toInf (((foldFamily r c x.2.2.1 (x.1, x.2.1)).1,
        (foldFamily r c x.2.2.1 (x.1, x.2.1)).2, x.2.2) : Total (k + r) 1 l) =
      foldInf (fun a s => c a s.1) x.toInf :=
  Prod.ext (extendZero_foldFamily c x.2.2.1 (x.1, x.2.1)) rfl

/-- Holding at height `0` is induced by its linear map. -/
theorem toInf_heightMap (x : Total r 1 l) :
    Total.toInf (((heightMap r k (x.1, x.2.1)).1, (heightMap r k (x.1, x.2.1)).2, x.2.2) :
      Total r (1 + k) l) = heightInf k x.toInf := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  change (heightMap r k (x.1, x.2.1)).2 i = _
  simp only [heightMap, heightInf, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- Interpolation is induced by its linear maps. -/
theorem toInf_mixFamily (μ : (Fin (l + 1) → ℝ) → ℝ) (c : Fin k → (Fin (l + 1) → ℝ) → ℝ)
    (x : Total r (1 + k) l) :
    Total.toInf (((mixFamily r μ c x.2.2.1 (x.1, x.2.1)).1,
        (mixFamily r μ c x.2.2.1 (x.1, x.2.1)).2, x.2.2) : Total (k + r) (1 + k) l) =
      mixInf (fun s => μ s.1) (fun a s => c a s.1) x.toInf := by
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · change extendZero (k + r) (mixFamily r μ c x.2.2.1 (x.1, x.2.1)).1 a =
      (1 - μ x.2.2.1) * extendZero r x.1 a + μ x.2.2.1 * foldVec (fun b => c b x.2.2.1)
        (fun b => x.2.1 (lowerDir b)) (extendZero r x.1) a
    rw [← congrFun (extendZero_foldFamily c x.2.2.1 (x.1, x.2.1)) a]
    simp only [extendZero, mixFamily, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    by_cases hk : a < k + r
    · rw [dif_pos hk, dif_pos hk]
      by_cases hr : a < r
      · simp [hr]
      · simp [hr]
    · rw [dif_neg hk, dif_neg hk, dif_neg (by omega)]
      ring
  · change (mixFamily r μ c x.2.2.1 (x.1, x.2.1)).2 i = if (i : ℕ) < k then _ else _
    simp only [mixFamily, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    split_ifs with hi <;> simp [Total.toInf]

/-- The folding maps are injective where the weights do not vanish. -/
theorem foldFamily_injective {c : Fin k → (Fin (l + 1) → ℝ) → ℝ} {s : Fin (l + 1) → ℝ}
    (hc : ∀ a, c a s ≠ 0) : Function.Injective (foldFamily r c s) := by
  intro u v huv
  have h : Function.Injective fun x : Total r (1 + k) 0 =>
      foldInf (fun a (_ : ExtSimplex 0) => c a s) x.toInf :=
    (foldInf_injective fun a _ => hc a).comp Total.toInf_injective
  have e := h (a₁ := (u.1, u.2, ExtSimplex.vertex 0)) (a₂ := (v.1, v.2, ExtSimplex.vertex 0))
    ((toInf_foldFamily (l := 0) (fun a _ => c a s)
        ((u.1, u.2, ExtSimplex.vertex 0) : Total r (1 + k) 0)).symm.trans (Eq.trans
      (congrArg (fun w : (Fin (k + r) → ℝ) × (Fin 1 → ℝ) =>
        Total.toInf ((w.1, w.2, ExtSimplex.vertex 0) : Total (k + r) 1 0)) huv)
      (toInf_foldFamily (l := 0) (fun a _ => c a s)
          ((v.1, v.2, ExtSimplex.vertex 0) : Total r (1 + k) 0))))
  exact Prod.ext (congrArg (fun z => z.1) e) (congrArg (fun z => z.2.1) e)

/-- Holding at height `0` is injective on each factor. -/
theorem heightMap_injective (r k : ℕ) : Function.Injective (heightMap r k) := by
  intro u v huv
  have h : Function.Injective fun x : Total r 1 0 => heightInf k x.toInf :=
    heightInf_injective.comp Total.toInf_injective
  have e := h (a₁ := (u.1, u.2, ExtSimplex.vertex 0)) (a₂ := (v.1, v.2, ExtSimplex.vertex 0))
    ((toInf_heightMap ((u.1, u.2, ExtSimplex.vertex 0) : Total r 1 0)).symm.trans (Eq.trans
      (congrArg (fun w : (Fin r → ℝ) × (Fin (1 + k) → ℝ) =>
        Total.toInf ((w.1, w.2, ExtSimplex.vertex 0) : Total r (1 + k) 0)) huv)
      (toInf_heightMap ((v.1, v.2, ExtSimplex.vertex 0) : Total r 1 0))))
  exact Prod.ext (congrArg (fun z => z.1) e) (congrArg (fun z => z.2.1) e)

/-- The interpolations are injective where the weights do not vanish. -/
theorem mixFamily_injective (μ : (Fin (l + 1) → ℝ) → ℝ) {c : Fin k → (Fin (l + 1) → ℝ) → ℝ}
    {s : Fin (l + 1) → ℝ} (hc : ∀ a, c a s ≠ 0) : Function.Injective (mixFamily r μ c s) := by
  intro u v huv
  have h : Function.Injective fun x : Total r (1 + k) 0 =>
      mixInf (fun _ => μ s) (fun a (_ : ExtSimplex 0) => c a s) x.toInf :=
    (mixInf_injective _ fun a _ => hc a).comp Total.toInf_injective
  have e := h (a₁ := (u.1, u.2, ExtSimplex.vertex 0)) (a₂ := (v.1, v.2, ExtSimplex.vertex 0))
    ((toInf_mixFamily (l := 0) (fun _ => μ s) (fun a _ => c a s)
        ((u.1, u.2, ExtSimplex.vertex 0) : Total r (1 + k) 0)).symm.trans (Eq.trans
      (congrArg (fun w : (Fin (k + r) → ℝ) × (Fin (1 + k) → ℝ) =>
        Total.toInf ((w.1, w.2, ExtSimplex.vertex 0) : Total (k + r) (1 + k) 0)) huv)
      (toInf_mixFamily (l := 0) (fun _ => μ s) (fun a _ => c a s)
          ((v.1, v.2, ExtSimplex.vertex 0) : Total r (1 + k) 0))))
  exact Prod.ext (congrArg (fun z => z.1) e) (congrArg (fun z => z.2.1) e)

/-- The family of folding maps is smooth. -/
theorem contDiff_foldFamily {c : Fin k → (Fin (l + 1) → ℝ) → ℝ}
    (hc : ∀ a, ContDiff ℝ ∞ (c a)) : ContDiff ℝ ∞ (foldFamily r c) := by
  refine contDiff_clm_apply_iff.2 fun z => ContDiff.prodMk (contDiff_pi.2 fun a => ?_)
    contDiff_const
  induction a using Fin.addCases with
  | left a =>
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Fin.addCases_left]
    exact (hc a).mul contDiff_const
  | right b =>
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Fin.addCases_right]
    exact contDiff_const

/-- The family of interpolations is smooth. -/
theorem contDiff_mixFamily {μ : (Fin (l + 1) → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ)
    {c : Fin k → (Fin (l + 1) → ℝ) → ℝ} (hc : ∀ a, ContDiff ℝ ∞ (c a)) :
    ContDiff ℝ ∞ (mixFamily r μ c) := by
  refine contDiff_clm_apply_iff.2 fun z => ContDiff.prodMk (contDiff_pi.2 fun a => ?_)
    (contDiff_pi.2 fun i => ?_)
  · exact ((contDiff_const.sub hμ).mul contDiff_const).add (hμ.mul
      (contDiff_pi.1 ((contDiff_foldFamily hc).clm_apply contDiff_const).fst a))
  · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
    split_ifs
    · exact (contDiff_const.sub hμ).mul contDiff_const
    · exact contDiff_const

end HigherBord
