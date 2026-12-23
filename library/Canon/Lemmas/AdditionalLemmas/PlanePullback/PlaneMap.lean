import Canon.Lemmas.AdditionalLemmas.PlanePullback.BoxMap

/-!
# Maps of two neighbouring box coordinates

A map of boxes that changes two neighbouring coordinates, the first depending on both and the second
only on itself. It is transverse to the families which are cut everywhere along the second
coordinate if the first one moves wherever they are not cut along it.

## Main definitions

* `AdditionalLemmas.planeMap`: the map of boxes.

## Main results

* `AdditionalLemmas.isBoxMap_planeMap`: it is transverse.
-/

open Set Function HigherBord AdditionalLemmas.PBordSegal
open scoped ContDiff

namespace AdditionalLemmas

variable {d l : ℕ} {k k' : Fin d → ℕ} {p q : Fin d} {G : ℝ → ℝ → ExtSimplex l → ℝ}
  {H : ℝ → ExtSimplex l → ℝ}

/-- The map of boxes that replaces the coordinates `x` and `y` at the places `p` and `q` by `G x y`
and `H y`. -/
noncomputable def planeMap (p q : Fin d) (G : ℝ → ℝ → ExtSimplex l → ℝ) (H : ℝ → ExtSimplex l → ℝ)
    (t : Fin d → ℝ) (s : ExtSimplex l) : Fin d → ℝ :=
  update (update t p (G (t p) (t q) s)) q (H (t q) s)

/-- The derivative of a differentiable function of the plane, by its partial derivatives. -/
theorem fderiv_plane {g : ℝ × ℝ → ℝ} {x y : ℝ} (hg : DifferentiableAt ℝ g (x, y)) (a b : ℝ) :
    fderiv ℝ g (x, y) (a, b) =
      deriv (fun x => g (x, y)) x * a + deriv (fun y => g (x, y)) y * b := by
  have h₁ : HasDerivAt (fun x => g (x, y)) _ x :=
    hg.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have h₂ : HasDerivAt (fun y => g (x, y)) _ y :=
    hg.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  rw [h₁.deriv, h₂.deriv, mul_comm _ a, mul_comm _ b, ← smul_eq_mul, ← smul_eq_mul, ← map_smul,
    ← map_smul, ← map_add]
  simp

/-- The derivative of the map of boxes. -/
theorem fderiv_planeMap {s : ExtSimplex l} {t : Fin d → ℝ}
    (hG : DifferentiableAt ℝ (fun z : ℝ × ℝ => G z.1 z.2 s) (t p, t q))
    (hH : DifferentiableAt ℝ (H · s) (t q)) (v : Fin d → ℝ) :
    fderiv ℝ (planeMap p q G H · s) t v =
      update (update v p (deriv (G · (t q) s) (t p) * v p + deriv (G (t p) · s) (t q) * v q)) q
        (deriv (H · s) (t q) * v q) := by
  let π : ∀ j, (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have h₁ : HasFDerivAt (fun t : Fin d → ℝ => G (t p) (t q) s)
      ((fderiv ℝ (fun z : ℝ × ℝ => G z.1 z.2 s) (t p, t q)).comp ((π p).prod (π q))) t :=
    HasFDerivAt.comp (g := fun z : ℝ × ℝ => G z.1 z.2 s) (f := fun t : Fin d → ℝ => (t p, t q)) t
      hG.hasFDerivAt ((hasFDerivAt_apply p t).prodMk (hasFDerivAt_apply q t))
  have h₂ : HasFDerivAt (fun t : Fin d → ℝ => H (t q) s) ((fderiv ℝ (H · s) (t q)).comp (π q)) t :=
    HasFDerivAt.comp (g := (H · s)) t hH.hasFDerivAt (hasFDerivAt_apply q t)
  have h := hasFDerivAt_pi.2 fun j => show HasFDerivAt (fun t => planeMap p q G H t s j)
      (update (update π p _) q _ j) t from by
    by_cases hj : j = q
    · rw [hj]
      simpa [planeMap] using h₂
    · by_cases hj' : j = p
      · rw [hj'] at hj ⊢
        simpa [planeMap, hj] using h₁
      · simpa [planeMap, hj, hj'] using hasFDerivAt_apply j t
  rw [h.fderiv]
  funext j
  by_cases hj : j = q
  · rw [hj]
    simp [π, mul_comm]
  · by_cases hj' : j = p
    · rw [hj'] at hj ⊢
      simpa [hj, π] using fderiv_plane hG _ _
    · simp [hj, hj', π]

/-- **Maps of two neighbouring coordinates** are transverse to the families which are cut everywhere
along the second one, if the first one moves wherever they are not cut along it: in the direction
`x`, or in the direction `y` while the second one rests and is not cut. -/
theorem isBoxMap_planeMap (hpq : (q : ℕ) = p + 1) {I : ∀ j, IntSimplex (k j) l}
    {K : ∀ j, IntSimplex (k' j) l}
    (hG : ∃ g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ∀ x y s, g (x, y, s.1) = G x y s)
    (hH : IsSmoothTrack H)
    (hbox : ∀ z ∈ boxFamily K, (planeMap p q G H z.1 z.2, z.2) ∈ boxFamily I)
    (hI : ∀ z ∈ boxFamily I, z.1 q ∈ cuts (I q) z.2)
    (hcut : ∀ z ∈ boxFamily K, ∀ j ≠ q, z.1 j ∈ cuts (K j) z.2 →
      planeMap p q G H z.1 z.2 j ∈ cuts (I j) z.2)
    (h : ∀ z ∈ boxFamily K, G (z.1 p) (z.1 q) z.2 ∈ cuts (I p) z.2 ∨
      deriv (G · (z.1 q) z.2) (z.1 p) ≠ 0 ∨ (z.1 q ∉ cuts (K q) z.2 ∧
        deriv (G (z.1 p) · z.2) (z.1 q) ≠ 0 ∧ deriv (H · z.2) (z.1 q) = 0)) :
    IsBoxMap I K (planeMap p q G H) := by
  have hne : p ≠ q := fun h => by simp [h] at hpq
  obtain ⟨g, hg, hgG⟩ := hG
  obtain ⟨f, hf, hfH⟩ := hH
  refine ⟨⟨fun e => update (update e.1 p (g (e.1 p, e.1 q, e.2))) q (f (e.1 q, e.2)),
    contDiff_pi.2 fun j => ?_, fun t s => by simp only [hgG, hfH, planeMap]⟩, hbox,
    fun z hz w hw => ?_⟩
  · by_cases hj : j = q
    · simp only [hj, update_self]
      exact hf.comp (by fun_prop)
    · by_cases hj' : j = p
      · simp only [hj', ne_eq, hne, not_false_eq_true, update_of_ne, update_self]
        exact hg.comp (by fun_prop)
      · simp only [ne_eq, hj, not_false_eq_true, update_of_ne, hj']
        fun_prop
  · have hG' : DifferentiableAt ℝ (fun y : ℝ × ℝ => G y.1 y.2 z.2) (z.1 p, z.1 q) := by
      simp only [← hgG]
      exact (hg.comp (f := fun y : ℝ × ℝ => (y.1, y.2, z.2.1)) (by fun_prop)).differentiable
        (by simp) _
    have hH' : DifferentiableAt ℝ (H · z.2) (z.1 q) := by
      simp only [← hfH]
      exact (hf.comp (f := fun y : ℝ => (y, z.2.1)) (by fun_prop)).differentiable (by simp) _
    -- the derivative of a vector that differs from `w` at the two places only
    have key : ∀ v : Fin d → ℝ, (∀ j, j ≠ p → j ≠ q → v j = w j) →
        deriv (G · (z.1 q) z.2) (z.1 p) * v p + deriv (G (z.1 p) · z.2) (z.1 q) * v q = w p →
        deriv (H · z.2) (z.1 q) * v q = w q →
        fderiv ℝ (planeMap p q G H · z.2) z.1 v = w := fun v hv h₁ h₂ => by
      rw [fderiv_planeMap hG' hH', h₁, h₂]
      funext j
      by_cases hj : j = q
      · rw [hj, update_self]
      · by_cases hj' : j = p
        · rw [hj', update_of_ne hne, update_self]
        · rw [update_of_ne hj, update_of_ne hj', hv j hj' hj]
    -- the coordinates from `q` on do not move, and those from a cut one on are given
    have hwq : ∀ j, q ≤ j → w j = 0 := fun j hj => hw j q hj (hI _ (hbox z hz))
    have hwK : ∀ j j', j' ≤ j → z.1 j' ∈ cuts (K j') z.2 → w j = 0 := fun j j' hj hj' => by
      by_cases hq : j' = q
      · exact hwq j (hq ▸ hj)
      · exact hw j j' hj (hcut z hz j' hq hj')
    have hw0 := hwq q le_rfl
    by_cases hwp : w p = 0
    · exact ⟨w, key w (fun _ _ _ => rfl) (by simp [hwp, hw0]) (by simp [hw0]), hwK⟩
    · obtain h | h | ⟨hq, h, h'⟩ := h z hz
      · exact absurd (hw p p le_rfl (by simpa [planeMap, hne] using h)) hwp
      · refine ⟨update w p (w p / deriv (G · (z.1 q) z.2) (z.1 p)),
          key _ (fun j hj _ => update_of_ne hj _ _) ?_ ?_, fun j j' hj hj' => ?_⟩
        · simp [hne.symm, hw0, mul_div_cancel₀ _ h]
        · simp [hne.symm, hw0]
        · by_cases hjp : j = p
          · exact absurd (hwK p j' (hjp ▸ hj) hj') hwp
          · simpa [hjp] using hwK j j' hj hj'
      · refine ⟨update (update w p 0) q (w p / deriv (G (z.1 p) · z.2) (z.1 q)),
          key _ (fun j hj hj' => by simp [hj, hj']) ?_ ?_, fun j j' hj hj' => ?_⟩
        · simp [hne, mul_div_cancel₀ _ h]
        · simp [h', hw0]
        · by_cases hjq : j = q
          · have hj'q : j' ≠ q := fun e => hq (e ▸ hj')
            have : j' ≤ p := by omega
            exact absurd (hwK p j' this hj') hwp
          · by_cases hjp : j = p
            · simp [hjp, hne]
            · simpa [hjp, hjq] using hwK j j' hj hj'

end AdditionalLemmas
