import Canon.Lemmas.DefectTQFT.Gray.Grid.Margin

/-!
# Straightening level sets

Two piecewise affine functions which increase strictly along one axis through a slab and agree on
its two faces have the same level sets up to a piecewise affine homeomorphism that moves points
only along this axis and only inside the slab.  A function is made strictly increasing without
changing a given band of its values by clamping it between two increasing functions outside the
band; clamping commutes with minima and maxima, so this can be checked term by term.

## Main definitions and results

* `DefectTQFT.levelBand lo hi v`: the value `v` clamped between `lo` and `hi`.
* `DefectTQFT.strictMonoOn_levelBand`: a clamped increasing function increases.
* `DefectTQFT.exists_levelHomeomorph`: the homeomorphism.
-/

open Set Function

namespace DefectTQFT

/-- The value `v` clamped between `lo` and `hi`. -/
def levelBand (lo hi v : ℝ) : ℝ := max (min v hi) lo

theorem levelBand_min (lo hi a b : ℝ) :
    levelBand lo hi (min a b) = min (levelBand lo hi a) (levelBand lo hi b) := by
  simp only [levelBand]
  grind

theorem levelBand_max (lo hi a b : ℝ) :
    levelBand lo hi (max a b) = max (levelBand lo hi a) (levelBand lo hi b) := by
  simp only [levelBand]
  grind

/-- Inside a band that lies between `lo` and `hi` the clamp is invisible. -/
theorem clamp_levelBand {lo hi A B : ℝ} (hA : lo ≤ A) (hAB : A ≤ B) (hB : B ≤ hi) (v : ℝ) :
    max A (min B (levelBand lo hi v)) = max A (min B v) := by
  simp only [levelBand]
  grind

/-- A clamped increasing function increases, if the bounds increase. -/
theorem strictMonoOn_levelBand {S : Set ℝ} {f lo hi : ℝ → ℝ} (hlo : StrictMonoOn lo S)
    (hhi : StrictMonoOn hi S) (hf : StrictMonoOn f S) :
    StrictMonoOn (fun s => levelBand (lo s) (hi s) (f s)) S := fun _ ha _ hb h =>
  max_lt_max (min_lt_min (hf ha hb h) (hhi ha hb h)) (hlo ha hb h)

/-- A function that stays above the upper bound is clamped to the bound, which increases. -/
theorem strictMonoOn_levelBand_of_ge {S : Set ℝ} {f lo hi : ℝ → ℝ} (hlo : StrictMonoOn lo S)
    (hhi : StrictMonoOn hi S) (hf : ∀ s ∈ S, hi s ≤ f s) :
    StrictMonoOn (fun s => levelBand (lo s) (hi s) (f s)) S :=
  StrictMonoOn.congr (fun _ ha _ hb h => max_lt_max (hhi ha hb h) (hlo ha hb h))
    fun s hs => by simp [levelBand, min_eq_right (hf s hs)]

/-- A function that stays below the lower bound is clamped to the bound, which increases. -/
theorem strictMonoOn_levelBand_of_le {S : Set ℝ} {f lo hi : ℝ → ℝ} (hlo : StrictMonoOn lo S)
    (hf : ∀ s ∈ S, f s ≤ lo s) : StrictMonoOn (fun s => levelBand (lo s) (hi s) (f s)) S :=
  hlo.congr fun s hs => by simp [levelBand, max_eq_right ((min_le_left _ _).trans (hf s hs))]

/-- Minima of increasing functions increase. -/
theorem strictMonoOn_min {S : Set ℝ} {f g : ℝ → ℝ} (hf : StrictMonoOn f S)
    (hg : StrictMonoOn g S) : StrictMonoOn (fun s => min (f s) (g s)) S :=
  fun _ ha _ hb h => min_lt_min (hf ha hb h) (hg ha hb h)

/-- Maxima of increasing functions increase. -/
theorem strictMonoOn_max {S : Set ℝ} {f g : ℝ → ℝ} (hf : StrictMonoOn f S)
    (hg : StrictMonoOn g S) : StrictMonoOn (fun s => max (f s) (g s)) S :=
  fun _ ha _ hb h => max_lt_max (hf ha hb h) (hg ha hb h)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A function increasing along an axis through a slab, continued with slope one beyond it, is
the coordinate change of a piecewise affine homeomorphism. -/
theorem exists_slabHomeomorph (i : ι) {l u : ℝ} (hlu : l ≤ u) {F : (ι → ℝ) → ℝ}
    (hF : IsPiecewiseAffine F) (hm : ∀ q, StrictMonoOn (fun s => F (update q i s)) (Icc l u)) :
    ∃ S : (ι → ℝ) ≃ₜ (ι → ℝ), IsPiecewiseAffine S ∧ IsPiecewiseAffine S.symm ∧
      ∀ q, S q = update q i
        (F (update q i (max l (min u (q i)))) + (q i - max l (min u (q i)))) := by
  let cl := fun s : ℝ => max l (min u s)
  have hcl : ∀ s, cl s ∈ Icc l u := fun s => ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  have hcm : Monotone cl := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  let f : ℝ × (ι → ℝ) → ℝ := fun p => F (update p.2 i (cl p.1)) + (p.1 - cl p.1)
  have hclPA : IsPiecewiseAffine fun p : ℝ × (ι → ℝ) => cl p.1 :=
    (IsPiecewiseAffine.const l).max ((IsPiecewiseAffine.const u).min IsPiecewiseAffine.fst)
  have hfPA : IsPiecewiseAffine f := by
    refine (hF.comp (IsPiecewiseAffine.pi fun j => ?_)).add (IsPiecewiseAffine.fst.sub hclPA)
    by_cases h : j = i
    · subst h; simpa using hclPA
    · simpa [h] using IsPiecewiseAffine.snd.apply j
  have hmono : ∀ q, StrictMono fun s => f (s, q) := fun q a b hab => by
    have hd : a - cl a ≤ b - cl b := by
      have : cl b - cl a ≤ b - a := by
        simp only [cl]
        grind
      linarith
    rcases (hcm hab.le).lt_or_eq with h | h
    · exact add_lt_add_of_lt_of_le (hm q (hcl a) (hcl b) h) hd
    · simp only [f, h]
      linarith
  have hsurj : ∀ q, Surjective fun s => f (s, q) := fun q => by
    refine Continuous.surjective (hfPA.continuous.comp
      (continuous_id.prodMk continuous_const)) ?_ ?_
    · refine Filter.tendsto_atTop.2 fun M => ?_
      filter_upwards [Filter.eventually_ge_atTop (max u (M - F (update q i u) + u))] with s hs
      have : cl s = u := by simp only [cl]; grind
      simp only [f, this]
      linarith [le_max_right u (M - F (update q i u) + u)]
    · refine Filter.tendsto_atBot.2 fun M => ?_
      filter_upwards [Filter.eventually_le_atBot (min l (M - F (update q i l) + l))] with s hs
      have : cl s = l := by simp only [cl]; grind
      simp only [f, this]
      linarith [min_le_right l (M - F (update q i l) + l)]
  exact exists_axisHomeomorph i hfPA hmono hsurj fun s q r => by simp [f]

/-- Functions increasing along an axis through a slab and agreeing on its faces have the same
level sets up to a piecewise affine homeomorphism along this axis, supported in the slab. -/
theorem exists_levelHomeomorph (i : ι) {l u : ℝ} (hlu : l ≤ u) {F G : (ι → ℝ) → ℝ}
    (hF : IsPiecewiseAffine F) (hG : IsPiecewiseAffine G)
    (hFm : ∀ q, StrictMonoOn (fun s => F (update q i s)) (Icc l u))
    (hGm : ∀ q, StrictMonoOn (fun s => G (update q i s)) (Icc l u))
    (hl : ∀ q, q i = l → F q = G q) (hu : ∀ q, q i = u → F q = G q) :
    ∃ φ : (ι → ℝ) ≃ₜ (ι → ℝ), IsPiecewiseAffine φ ∧ IsPiecewiseAffine φ.symm ∧
      (∀ q j, j ≠ i → φ q j = q j) ∧ (∀ q, q i ∉ Ioo l u → φ q = q) ∧
      (∀ q, (∀ s ∈ Icc l u, F (update q i s) = G (update q i s)) → φ q = q) ∧
      (∀ q, q i ∈ Icc l u → φ q i ∈ Icc l u) ∧ ∀ q, q i ∈ Icc l u → F (φ q) = G q := by
  obtain ⟨SF, hSF, hSF', eF⟩ := exists_slabHomeomorph i hlu hF hFm
  obtain ⟨SG, hSG, hSG', eG⟩ := exists_slabHomeomorph i hlu hG hGm
  let φ := SG.trans SF.symm
  have key : ∀ q, SF (φ q) = SG q := fun q => SF.apply_symm_apply _
  have hrest : ∀ q j, j ≠ i → φ q j = q j := fun q j h => by
    have := congrFun (key q) j
    rwa [eF, eG, update_of_ne h, update_of_ne h] at this
  have hline : ∀ q, φ q = update q i (φ q i) := fun q => funext fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h, hrest q j h]
  have hfix : ∀ q, G (update q i (max l (min u (q i)))) = F (update q i (max l (min u (q i)))) →
      φ q = q := fun q h => SF.injective (by rw [key, eF, eG, h])
  have hout : ∀ q, q i ∉ Ioo l u → φ q = q := fun q h => hfix q (by
    rcases le_or_gt (q i) l with h' | h'
    · have : max l (min u (q i)) = l := by grind
      rw [this, hl _ (by simp)]
    · have h'' : u ≤ q i := not_lt.1 fun h'' => h ⟨h', h''⟩
      have : max l (min u (q i)) = u := by grind
      rw [this, hu _ (by simp)])
  have hmem : ∀ q, q i ∈ Icc l u → φ q i ∈ Icc l u := fun q hq => by
    by_contra h
    exact h ((φ.injective (hout (φ q) fun h' => h (Ioo_subset_Icc_self h'))).symm ▸ hq)
  refine ⟨φ, hSF'.comp hSG, hSG'.comp hSF, hrest, hout,
    fun q h => hfix q (h _ ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩).symm, hmem,
    fun q hq => ?_⟩
  have h := congrFun (key q) i
  have hc : ∀ s ∈ Icc l u, max l (min u s) = s := fun s hs => by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  rw [eF, eG, update_self, update_self, hc _ hq, hc _ (hmem q hq), sub_self, sub_self, add_zero,
    add_zero, update_eq_self, update_eq_self] at h
  exact h

end DefectTQFT
