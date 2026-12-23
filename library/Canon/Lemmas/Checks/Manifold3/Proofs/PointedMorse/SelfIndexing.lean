/-
A self-indexing function for two families of circles read off from one function.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.LevelValues
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Readings

/-!
# Self-indexing functions with given circles

If two families of circles on a level are read off from the saddles of a function, no orbit of its
field joins two saddles of the same index.  So the critical values can be made the indices, and the
level `3 / 2` remains.

## Main results

* `Checks.MorseDiagrams.IsReading.lt_of_tendsto`: connecting orbits raise the index.
* `Checks.MorseDiagrams.exists_isSelfIndexing`: the self-indexing function.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {ι : Type*} {α β : ι → Circle → M} {s t : Finset ι} {g : ℕ}
  {r : ℝ} {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M} {i j : ℕ} {a b x : M}

/-- No orbit comes from another point to a saddle of index one but from a minimum, and none to a
minimum. -/
theorem IsReading.lt_of_tendsto (h : IsReading g r f φ α s) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hX : IsGradientLike f X) (hφ : IsFlowOf φ X) (ha : HasMorseIndex 3 f a i)
    (hb : HasMorseIndex 3 f b j) (hj : j ≤ 1) (hi : f a < r → i ≤ 1) (hab : a ≠ b)
    (hxa : Tendsto (fun t => φ t x) atBot (𝓝 a)) (hxb : Tendsto (fun t => φ t x) atTop (𝓝 b)) :
    i < j := by
  have hac := isCriticalPoint_of_hasMorseIndex hf ha
  have hbc := isCriticalPoint_of_hasMorseIndex hf hb
  have hnc : ¬IsCriticalPoint (𝓡 3) f x := fun hc => by
    simp only [hX.flow_eq_self hφ hc] at hxa hxb
    exact hab ((tendsto_nhds_unique tendsto_const_nhds hxa).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds hxb))
  have hmono := hX.monotone_height hφ hf x
  have h1 : ∀ t, f (φ t x) < r := fun t =>
    (hmono.ge_of_tendsto ((hf.continuous.tendsto b).comp hxb) t).trans_lt (h.lt b j hb hj)
  have h2 := hi ((hmono.le_of_tendsto ((hf.continuous.tendsto a).comp hxa) 0).trans_lt (h1 0))
  have h3 : j ≠ 0 := by
    rintro rfl
    exact hnc ((hX.isLinearZero_of_hasMorseIndex hbc hb).eq_of_tendsto_atTop hφ hX.1 hxb ▸ hbc)
  by_contra h4
  obtain rfl : i = 1 := by omega
  obtain ⟨y, t, -, hy, hyx⟩ := h.reach a ha x (fun h5 => hnc (h5 ▸ hac)) hxa
    (by simpa only [hφ.map_zero] using (h1 0).le)
  have h5 := h1 (-t)
  rw [← hyx, hφ.neg_apply, hy] at h5
  exact lt_irrefl _ h5

/-- **A self-indexing function with given circles.**  If two families of circles on the level
`3 / 2` are read off from the saddles of a function, there is a self-indexing function with the same
field, critical points, indices and level. -/
theorem exists_isSelfIndexing [CompactSpace M] (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hX : IsGradientLike f X) (hφ : IsFlowOf φ X) (h₁ : IsReading g (3 / 2) f φ α s)
    (h₂ : IsReading g (-(3 / 2)) (fun x => -f x) (fun t => φ (-t)) β t) :
    ∃ h : M → ℝ, IsMorseFunction (𝓡 3) h ∧ IsGradientLike h X ∧
      (∀ x, (h x ≤ 3 / 2 ↔ f x ≤ 3 / 2) ∧ (3 / 2 ≤ h x ↔ 3 / 2 ≤ f x)) ∧
      ∀ p i, (HasMorseIndex 3 h p i ↔ HasMorseIndex 3 f p i) ∧
        (HasMorseIndex 3 h p i → h p = i) := by
  classical
  have hside : ∀ {p i}, HasMorseIndex 3 f p i → f p < 3 / 2 ∧ i ≤ 1 ∨ 3 / 2 < f p ∧ 2 ≤ i := by
    intro p i hp
    rcases le_or_gt i 1 with hi | hi
    · exact .inl ⟨h₁.lt p i hp hi, hi⟩
    · exact .inr ⟨neg_lt_neg_iff.1 (h₂.lt p (3 - i) hp.neg (by omega)), hi⟩
  have hlt : ∀ {x a b i j}, HasMorseIndex 3 f a i → HasMorseIndex 3 f b j → a ≠ b →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) → i < j := by
    intro x a b i j ha hb hab hxa hxb
    rcases le_or_gt j 1 with hj | hj
    · exact h₁.lt_of_tendsto hf hX hφ ha hb hj (fun h => by rcases hside ha with h | h <;> linarith)
        hab hxa hxb
    · rcases le_or_gt i 1 with hi | hi
      · omega
      · -- the opposite function
        have := h₂.lt_of_tendsto hf.neg hX.neg hφ.reverse hb.neg ha.neg (by omega)
          (fun _ => by omega) hab.symm (tendsto_comp_neg_atBot_iff.2 hxb)
          (tendsto_comp_neg_atTop_iff.2 hxa)
        omega
  set v : M → ℝ := fun p => if h : ∃ i, HasMorseIndex 3 f p i then (h.choose : ℝ) else 0 with hv
  have hvi : ∀ {p i}, HasMorseIndex 3 f p i → v p = i := fun {p i} hi => by
    have h : ∃ i, HasMorseIndex 3 f p i := ⟨i, hi⟩
    rw [hv, ← h.choose_spec.unique hi]
    exact dif_pos h
  have hex : ∀ {p}, IsCriticalPoint (𝓡 3) f p → ∃ i, HasMorseIndex 3 f p i := fun hp =>
    let ⟨i, _, hi, _⟩ := exists_charts hX hp; ⟨i, hi⟩
  obtain ⟨h, hh, hhX, hlev, hcrit, hval⟩ := exists_prescribed_level (r := 3 / 2) (v := v)
    (isMorseFunction_of_isGradientLike hf hX) hX hφ (fun x a b ha hb hab hxa hxb => by
      obtain ⟨i, hi⟩ := hex ha
      obtain ⟨j, hj⟩ := hex hb
      rw [hvi hi, hvi hj, Nat.cast_lt]
      exact hlt hi hj hab hxa hxb) fun p hp => by
      obtain ⟨i, hi⟩ := hex hp
      rw [hvi hi]
      rcases hside hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (i : ℝ) ≤ 1 := mod_cast h2
        exact .inl ⟨h1, by linarith⟩
      · have : (2 : ℝ) ≤ i := mod_cast h2
        exact .inr ⟨h1, by linarith⟩
  have hfh : ∀ p i, HasMorseIndex 3 f p i → HasMorseIndex 3 h p i ∧ h p = i := fun p i hi =>
    have hp := hval p (isCriticalPoint_of_hasMorseIndex hf hi)
    ⟨hp.2 i hi, hp.1.trans (hvi hi)⟩
  have hhf : ∀ p i, HasMorseIndex 3 h p i → HasMorseIndex 3 f p i := fun p i hi => by
    obtain ⟨j, hj⟩ := hex ((hcrit p).1 (isCriticalPoint_of_hasMorseIndex hh.1 hi))
    rwa [hi.unique (hfh p j hj).1]
  exact ⟨h, hh, hhX, hlev, fun p i => ⟨⟨hhf p i, fun hi => (hfh p i hi).1⟩,
    fun hi => (hfh p i (hhf p i hi)).2⟩⟩

end Checks.MorseDiagrams
