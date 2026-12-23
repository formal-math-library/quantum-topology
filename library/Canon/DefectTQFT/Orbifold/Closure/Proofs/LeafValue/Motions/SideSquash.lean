/-
The squash of two bands onto separate levels on the two sides of the middle depth.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunLevel

/-!
# The squash on the two sides of the middle

The two layers run on the two sides of the middle depth, in the same two bands of heights.  Each
side of each band is pressed onto its own level by one motion that changes the height alone; it
rests at the middle depth, keeps the side of the viewer over the two compact sets of places, and
there it is linear about the level on the middle of the band.

## Main definitions

* `FurtherProofs.Orbifold.halfSquare`: the places on one side of the middle depth.

## Main results

* `FurtherProofs.Orbifold.exists_sideSquash`: the squash.
-/

open Set Filter Topology RibbonGraphB FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- The places before (`true`) or behind (`false`) the middle depth. -/
def halfSquare (σ : Bool) : Set (ℝ × ℝ) :=
  {y | y ∈ openSquare ∧ if σ then 1 / 2 < y.1 else y.1 < 1 / 2}

theorem isOpen_halfSquare (σ : Bool) : IsOpen (halfSquare σ) := by
  refine (isOpen_Ioo.prod isOpen_Ioo).inter ?_
  cases σ
  · exact isOpen_lt continuous_fst continuous_const
  · exact isOpen_lt continuous_const continuous_fst

theorem notMem_halfSquare_of_mem {σ : Bool} {y : ℝ × ℝ} (h : y ∈ halfSquare σ) :
    y ∉ halfSquare !σ := fun h' => by
  have h₁ := h.2
  have h₂ := h'.2
  cases σ <;> simp at h₁ h₂ <;> linarith

/-- **The squash on the two sides**: at full proportion on `Q σ` each band is linear about the
level `τ j σ`; nothing moves off the bands and at the middle depth. -/
theorem exists_sideSquash {Q : Bool → Set (ℝ × ℝ)} (hQc : ∀ σ, IsCompact (Q σ))
    (hQ : ∀ σ, Q σ ⊆ halfSquare σ) {p a b q : Bool → ℝ} {ε : ℝ} (hpa : ∀ j, p j < a j)
    (hab : ∀ j, a j ≤ b j) (hbq : ∀ j, b j < q j) (h0 : 0 < p false) (hsep : q false < p true)
    (h1 : q true < 1) (hε : 0 < ε) (hε' : ε ≤ 1) {τ : Bool → Bool → ℝ → ℝ}
    (hτ : ∀ j σ, ContDiff ℝ ∞ (τ j σ))
    (hmem : ∀ j σ u, τ j σ u ∈ Icc (a j + ε * (q j - p j)) (b j - ε * (q j - p j))) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ x, (∀ j, x.2.2 ∉ Icc (p j) (q j)) → G 1 =ᶠ[𝓝 x] id) ∧
      (∀ x : ℝ × ℝ × ℝ, x.1 = 1 / 2 → G 1 =ᶠ[𝓝 x] id) ∧
      (∀ x : ℝ × ℝ × ℝ, (∃ σ, (x.1, x.2.1) ∈ Q σ) ∨ (∀ j, x.2.2 ∉ Ioo (p j) (q j)) →
        KeepsViewer (fderiv ℝ (G 1) x)) ∧
      ∀ j σ (x : ℝ × ℝ × ℝ), (x.1, x.2.1) ∈ Q σ → x.2.2 ∈ Icc (p j) (q j) →
        (G 1 x).1 = x.1 ∧ (G 1 x).2.1 = x.2.1 ∧ (G 1 x).2.2 ∈ Icc (p j) (q j) ∧
        (x.2.2 ∈ Icc (a j) (b j) →
          (G 1 x).2.2 = τ j σ x.2.1 + ε * (x.2.2 - (p j + q j) / 2)) ∧
        (∃ D, 0 < D ∧ ∀ v, fderiv ℝ (G 1) x v =
          (v.1, v.2.1, D * v.2.2 +
            bandWeight (p j) (a j) (b j) (q j) x.2.2 * deriv (τ j σ) x.2.1 * v.2.1)) ∧
        (x.2.2 ∈ Ioo (a j) (b j) → ∀ v, fderiv ℝ (G 1) x v =
          (v.1, v.2.1, ε * v.2.2 + deriv (τ j σ) x.2.1 * v.2.1)) := by
  choose κ hκ hκ01 hκ1 P hPc hP hκ0 using fun σ =>
    Manifold.exists_contDiff_eq_one_near (hQc σ) (isOpen_halfSquare σ) (hQ σ)
  set T₁ : Bool → Bool → ℝ × ℝ × ℝ → ℝ := fun j σ =>
    bandSquash (p j) (a j) (b j) (q j) ε (κ σ) fun y => τ j σ y.2
  set S : Bool → ℝ × ℝ × ℝ → ℝ := fun j x => T₁ j false x + T₁ j true x - x.2.2 with hSdef
  have hT₁ : ∀ j σ, ContDiff ℝ ∞ (T₁ j σ) := fun j σ =>
    contDiff_bandSquash (hκ σ) ((hτ j σ).comp contDiff_snd)
  have hS : ∀ j, ContDiff ℝ ∞ (S j) := fun j =>
    ((hT₁ j false).add (hT₁ j true)).sub (contDiff_snd.comp contDiff_snd)
  have hpq : ∀ j, p j < q j := fun j => by linarith [hpa j, hab j, hbq j]
  have hoff : ∀ σ, ∀ y, y ∈ P σ → y ∉ P (!σ) := fun σ y h h' =>
    notMem_halfSquare_of_mem (hP σ h) (hP _ h')
  have hside : ∀ σ j (x : ℝ × ℝ × ℝ), (x.1, x.2.1) ∉ P (!σ) →
      S j =ᶠ[𝓝 x] T₁ j σ := fun σ j x hx => by
    filter_upwards [(continuous_fst.prodMk (continuous_fst.comp
      continuous_snd)).continuousAt.preimage_mem_nhds ((hPc (!σ)).isClosed.isOpen_compl.mem_nhds
        hx)] with y hy
    have h : T₁ j (!σ) y = y.2.2 := bandSquash_eq_self (hpa j) (hbq j) (.inr (hκ0 _ _ hy))
    cases σ <;> simp only [Bool.not_false, Bool.not_true] at h <;> simp [hSdef, h]
  have hpos : ∀ j d u T, ∃ D, 0 < D ∧ HasDerivAt (fun s => S j (d, u, s)) D T := fun j d u T => by
    obtain ⟨σ, hσ⟩ : ∃ σ, ((d, u) : ℝ × ℝ) ∉ P (!σ) := by
      by_contra h
      push Not at h
      exact hoff true (d, u) (h false) (h true)
    obtain ⟨D, hD, h⟩ := hasDerivAt_bandSquash_pos (hpa j) (hab j) (hbq j) hε hε' (hκ01 σ)
      (τ := fun y => τ j σ y.2) (fun y _ => hmem j σ y.2) d u T
    exact ⟨D, hD, h.congr_of_eventuallyEq ((show ContinuousAt (fun s : ℝ => (d, u, s)) T by
      fun_prop).eventually (hside σ j (d, u, T) hσ))⟩
  have hid : ∀ j (x : ℝ × ℝ × ℝ),
      x.2.2 ∉ Ioo (p j) (q j) ∨ (x.1, x.2.1) ∉ P false ∪ P true → S j x = x.2.2 := fun j x hx => by
    have h : ∀ σ, T₁ j σ x = x.2.2 := fun σ => bandSquash_eq_self (hpa j) (hbq j)
      (hx.imp id fun h => hκ0 σ _ fun hm => h (by cases σ <;> [exact .inl hm; exact .inr hm]))
    simp [hSdef, h]
  obtain ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, hband, hout, hview⟩ :=
    exists_bandsMotion ((hPc false).union (hPc true))
      (union_subset (fun y hy => (hP false hy).1) fun y hy => (hP true hy).1) hpq h0 hsep h1 hS
      hpos hid
  have hmem' : ∀ σ (y : ℝ × ℝ), y ∈ Q σ → y ∉ P (!σ) := fun σ y hy h =>
    notMem_halfSquare_of_mem (hQ σ hy) (hP _ h)
  have hone : ∀ σ (y : ℝ × ℝ), y ∈ Q σ → κ σ =ᶠ[𝓝 y] fun _ => 1 := fun σ y hy =>
    eventually_nhdsSet_iff_forall.1 (hκ1 σ) y hy
  refine ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, hout, fun x hx => ?_,
    fun x hx => hview x fun j hj => ?_, fun j σ x hxQ hx => ?_⟩
  · by_cases hj : ∃ j, x.2.2 ∈ Icc (p j) (q j)
    · obtain ⟨j, hj⟩ := hj
      have hn : ∀ σ, ((x.1, x.2.1) : ℝ × ℝ) ∉ P σ := fun σ h => by
        have := (hP σ h).2
        cases σ <;> simp [hx] at this
      filter_upwards [(hband j x hj).1,
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.preimage_mem_nhds
          (((hPc false).union (hPc true)).isClosed.isOpen_compl.mem_nhds
            (show ((x.1, x.2.1) : ℝ × ℝ) ∈ (P false ∪ P true)ᶜ from
              fun h => h.elim (hn _) (hn _)))] with y hy hy'
      rw [hy, hid j y (.inr hy')]
      rfl
    · exact hout x fun j hT => hj ⟨j, hT⟩
  · rcases hx with ⟨σ, hσ⟩ | hT
    · rw [(hside σ j x (hmem' σ _ hσ)).fderiv_eq]
      exact fderiv_bandSquash_depth (hpa j) (hbq j) (hκ σ) (hτ j σ)
        (.inl ((hone σ _ hσ).trans (.of_eq (by rw [(hone σ _ hσ).self_of_nhds]))))
    · by_cases h : ((x.1, x.2.1) : ℝ × ℝ) ∈ P true
      · rw [(hside true j x fun h' => hoff true _ h h').fderiv_eq]
        exact fderiv_bandSquash_depth (hpa j) (hbq j) (hκ true) (hτ j true) (.inr (hT j))
      · rw [(hside false j x h).fderiv_eq]
        exact fderiv_bandSquash_depth (hpa j) (hbq j) (hκ false) (hτ j false) (.inr (hT j))
  · obtain ⟨he, hfd⟩ := hband j x hx
    have hs := hside σ j x (hmem' σ _ hxQ)
    have hGx : G 1 x = (x.1, x.2.1, T₁ j σ x) := by
      simp only [he.self_of_nhds, hs.self_of_nhds]
    have hfd' : ∀ v, fderiv ℝ (G 1) x v = (v.1, v.2.1, fderiv ℝ (T₁ j σ) x v) := fun v => by
      rw [hfd, hs.fderiv_eq]
    have h1x := hone σ _ hxQ
    refine ⟨by rw [hGx], by rw [hGx], ?_, fun hT => ?_, ?_, fun hT v => ?_⟩
    · rw [hGx]
      by_cases hT : x.2.2 ∈ Ioo (p j) (q j)
      · exact Ioo_subset_Icc_self (bandSquash_mem (hpa j) (hab j) (hbq j) hε hε' (hκ01 σ)
          (fun y _ => hmem j σ y.2) hT)
      · simp only [T₁, bandSquash_eq_self (hpa j) (hbq j) (Or.inl hT)]
        exact hx
    · rw [hGx]
      exact bandSquash_eq_level (ε := ε) (τ := fun y => τ j σ y.2) (hpa j) (hbq j) hT
        h1x.self_of_nhds
    · obtain ⟨D, hD, h⟩ := hasDerivAt_bandSquash_pos (hpa j) (hab j) (hbq j) hε hε' (hκ01 σ)
        (τ := fun y => τ j σ y.2) (fun y _ => hmem j σ y.2) x.1 x.2.1 x.2.2
      refine ⟨D, hD, fun v => ?_⟩
      rw [hfd', (fderiv_bandSquash (hpa j) (hbq j) (hκ σ) (hτ j σ) h1x v).1,
        fderiv_up_eq ((hT₁ j σ).differentiable (by simp) x) h]
    · rw [hfd', (fderiv_bandSquash (hpa j) (hbq j) (hκ σ) (hτ j σ) h1x v).2 hT]

end FurtherProofs.Orbifold

end
