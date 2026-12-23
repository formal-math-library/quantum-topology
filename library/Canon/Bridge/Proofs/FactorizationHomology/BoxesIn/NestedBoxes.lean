import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Levels

/-!
# Levels of chains of disjoint boxes in nested boxes

Let `a` be a box inside a box `c` that meets the same flats. Then the chains of disjoint boxes
inside `a` and inside `c` have weakly equivalent levels: an isotopy that keeps the flats squeezes
`c` into `a`.

## Main results

* `FactorizationHomology.BoxesInOne.isWeakEquivalence_level_of_le`
-/

open CategoryTheory Set InfinityCat
open Canon (IsWeakEquivalence)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.BoxesInOne

/-- An interval can be squeezed into a smaller one, with finitely many points fixed. -/
theorem exists_squeeze {a b c d : ℝ} (hab : a < b) (hca : c ≤ a) (hbd : b ≤ d) (M : Finset ℝ)
    (hM : ∀ s ∈ M, s ∈ Ioo a b) : ∃ (g : ℝ → ℝ) (r : ℝ), 0 < r ∧ r ≤ 1 ∧ Continuous g ∧ Monotone g ∧
      (∀ s ∈ M, g s = s) ∧ (∀ x, g x ∈ Ioo a b) ∧ ∀ x ∈ Ioo c d, g x + r * (x - g x) ∈ Ioo a b := by
  obtain ⟨z, hz⟩ := exists_between hab
  let N := insert z M
  have hN : N.Nonempty := Finset.insert_nonempty _ _
  have hN' : ∀ s ∈ N, s ∈ Ioo a b := Finset.forall_mem_insert _ _ _ |>.2 ⟨hz, hM⟩
  have h₀ := hN' _ (N.min'_mem hN)
  have h₁ := hN' _ (N.max'_mem hN)
  have h₀₁ : N.min' hN ≤ N.max' hN := N.min'_le _ (N.max'_mem hN)
  let g : ℝ → ℝ := fun x => max (N.min' hN) (min (N.max' hN) x)
  have hg : ∀ x, N.min' hN ≤ g x ∧ g x ≤ N.max' hN := fun x =>
    ⟨le_max_left _ _, max_le h₀₁ (min_le_left _ _)⟩
  let ε := min (N.min' hN - a) (b - N.max' hN)
  have hε : 0 < ε := lt_min (sub_pos.2 h₀.1) (sub_pos.2 h₁.2)
  have hcd : 0 < d - c := sub_pos.2 (hca.trans_lt (hab.trans_le hbd))
  refine ⟨g, min 1 (ε / (d - c)), lt_min one_pos (div_pos hε hcd), min_le_left _ _,
    continuous_const.max (continuous_const.min continuous_id),
    fun x y h => max_le_max le_rfl (min_le_min le_rfl h), fun s hs => ?_,
    fun x => ⟨h₀.1.trans_le (hg x).1, (hg x).2.trans_lt h₁.2⟩, fun x hx => ?_⟩
  · have hs' := Finset.mem_insert_of_mem (b := z) hs
    show max _ (min _ _) = s
    rw [min_eq_right (N.le_max' s hs'), max_eq_right (N.min'_le s hs')]
  · have key : |min 1 (ε / (d - c)) * (x - g x)| < ε := by
      rw [abs_mul, abs_of_pos (lt_min one_pos (div_pos hε hcd))]
      have h' : |x - g x| < d - c := by
        rw [abs_lt]
        have := hg x
        constructor <;> linarith [hx.1, hx.2, h₀.1, h₁.2]
      calc min 1 (ε / (d - c)) * |x - g x| ≤ ε / (d - c) * |x - g x| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ < ε / (d - c) * (d - c) := mul_lt_mul_of_pos_left h' (div_pos hε hcd)
        _ = ε := div_mul_cancel₀ _ hcd.ne'
    rw [abs_lt] at key
    have e₀ : ε ≤ N.min' hN - a := min_le_left _ _
    have e₁ : ε ≤ b - N.max' hN := min_le_right _ _
    have := hg x
    constructor <;> linarith [key.1, key.2]

variable {n : ℕ} {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))} {L : Set (RnBox n)}

/-- **Enlarging a box to one that meets the same flats is a weak equivalence of levels.** -/
theorem isWeakEquivalence_level_of_le (hL : IsBoxBasis L) (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)
    {a c : RnBox n} (h : a ≤ c) (hac : ∀ T ∈ 𝒯, ∀ x ∈ c.set, (∀ d ∈ T, x d ∈ S d) →
      ∃ y ∈ a.set, ∀ d ∈ T, y d = x d) (k : ℕ) :
    IsWeakEquivalence (levelMap S 𝒯 L (RnBox.set_mono h) k) := by
  classical
  let M (d : Fin n) : Finset ℝ := if ∃ T ∈ 𝒯, d ∈ T ∧ ∃ x ∈ c.set, ∀ d ∈ T, x d ∈ S d then
    (S d).filter fun s => s ∈ Ioo (c.lo d) (c.hi d) else ∅
  have hM : ∀ d, ∀ s ∈ M d, s ∈ Ioo (a.lo d) (a.hi d) := fun d s hs => by
    by_cases hd : ∃ T ∈ 𝒯, d ∈ T ∧ ∃ x ∈ c.set, ∀ d ∈ T, x d ∈ S d
    · simp only [M, if_pos hd, Finset.mem_filter] at hs
      obtain ⟨T, hT, hdT, x, hx, hxT⟩ := hd
      obtain ⟨y, hy, e⟩ := hac T hT (Function.update x d s) (fun j hj => by
        by_cases hjd : j = d
        · subst hjd
          simpa using hs.2
        · simpa [hjd] using hx j hj) fun j hj => by
        by_cases hjd : j = d
        · subst hjd
          simpa using hs.1
        · simpa [hjd] using hxT j hj
      have := e d hdT
      rw [Function.update_self] at this
      exact this ▸ hy d trivial
    · simp [M, if_neg hd] at hs
  choose g r hr₀ hr₁ hgc hgm hgM hga hgr using fun d =>
    exists_squeeze (a.lo_lt_hi d) (h d).1 (h d).2 (M d) (hM d)
  let f (t : I) (x : Fin n → ℝ) : Fin n → ℝ := fun d => x d + t * (1 - r d) * (g d (x d) - x d)
  have ht : ∀ (t : I) d, 0 ≤ (t : ℝ) * (1 - r d) ∧ (t : ℝ) * (1 - r d) < 1 := fun t d =>
    ⟨mul_nonneg t.2.1 (sub_nonneg.2 (hr₁ d)), (mul_le_of_le_one_left (sub_nonneg.2 (hr₁ d))
      t.2.2).trans_lt (sub_lt_self _ (hr₀ d))⟩
  have hmono : ∀ t d, ∀ {x y : Fin n → ℝ}, x d < y d → f t x d < f t y d := fun t d x y hxy => by
    have := hgm d hxy.le
    have := ht t d
    show _ + _ * _ < _ + _ * _
    nlinarith
  have hinj : ∀ t d, ∀ {x y : Fin n → ℝ}, f t x d = f t y d → x d = y d := fun t d x y e =>
    le_antisymm (not_lt.1 fun h => (hmono t d h).ne' e) (not_lt.1 fun h => (hmono t d h).ne e)
  have hfix : ∀ t d, ∀ {x : Fin n → ℝ}, x d ∈ M d → f t x d = x d := fun t d x hx => by
    show _ + _ * _ = _
    rw [hgM d _ hx, sub_self, mul_zero, add_zero]
  have hmem : ∀ t, ∀ b : RnBox n, a ≤ b → ∀ x ∈ b.set, f t x ∈ b.set := fun t b hb x hx d _ => by
    have h₁ : x d ∈ Ioo (b.lo d) (b.hi d) := hx d trivial
    have h₂ : g d (x d) ∈ Ioo (b.lo d) (b.hi d) :=
      ⟨(hb d).1.trans_lt (hga d _).1, (hga d _).2.trans_le (hb d).2⟩
    have := (convex_Ioo (b.lo d) (b.hi d)).add_smul_sub_mem h₁ h₂ ⟨(ht t d).1, (ht t d).2.le⟩
    exact this
  refine isWeakEquivalence_level_of_isotopy hL honce (P := {a.set}) image_singleton.symm _
    (by rintro _ rfl; exact a.isOpen_set) c.isOpen_set (fun q => f q.1 q.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ k
  · refine Continuous.continuousOn (continuous_pi fun d => ?_)
    have h₁ : Continuous fun q : I × (Fin n → ℝ) => q.2 d :=
      (continuous_apply d).comp continuous_snd
    exact h₁.add (((continuous_subtype_val.comp continuous_fst).mul_const _).mul
      (((hgc d).comp h₁).sub h₁))
  · exact fun x _ => funext fun d => by simp [f]
  · exact fun t x _ y _ hxy => funext fun d => hinj t d (congrFun hxy d)
  · intro t x hx T hT
    have key : ∀ y ∈ c.set, (∀ d ∈ T, y d ∈ S d) → ∀ d ∈ T, y d ∈ M d := fun y hy hyT d hd => by
      simp only [M, if_pos (show ∃ T ∈ 𝒯, d ∈ T ∧ ∃ x ∈ c.set, ∀ d ∈ T, x d ∈ S d from
        ⟨T, hT, hd, y, hy, hyT⟩), Finset.mem_filter]
      exact ⟨hyT d hd, hy d trivial⟩
    constructor
    · intro hT' d hd
      have hm := key _ (hmem t c h x hx) hT' d hd
      rw [← hinj t d (hfix t d hm)]
      exact hT' d hd
    · intro hT' d hd
      show f t x d ∈ S d
      rw [hfix t d (key x hx hT' d hd)]
      exact hT' d hd
  · exact fun t x hx => hmem t c h x hx
  · rintro t _ rfl x hx
    exact hmem t a le_rfl x hx
  · refine fun F _ hF => ⟨_, rfl, fun x hx d _ => ?_⟩
    have := hgr d (x d) (hF hx d trivial)
    have e : f 1 x d = g d (x d) + r d * (x d - g d (x d)) := by
      show x d + 1 * (1 - r d) * (g d (x d) - x d) = _
      ring
    show f 1 x d ∈ Ioo (a.lo d) (a.hi d)
    rwa [e]

end FactorizationHomology.BoxesInOne
