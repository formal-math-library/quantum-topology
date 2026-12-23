/-
Where the curves of a pair of handles are regular somewhere on its orbit.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.RegularSewing
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.NullProjections

/-!
# A small set off which the five curves are regular on an orbit

In a family of representations with all velocities, let all handles but `k₀` fix only central
vectors and have regular letters.  The parameters at which, for a pair of neighbouring handles
with `k₀`, the field of centralisers vanishes at one of the five curves on the whole orbit of the
pair form a relatively closed set.  They lie among those at which a letter of `k₀` or the curve
through the pair is singular on that orbit, so their linear projections are null: they form a
null set which disconnects no convex open set.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_null_forall_curve_ne_zero`
-/

open Filter Function MeasureTheory Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {N : ℕ}
  {ι : G →* Matrix (Fin N) (Fin N) ℂ}
  {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛreg : ∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, Λ (ι k) w = x)

include hB hpos hΛreg in
/-- The field does not vanish at a regular element. -/
theorem field_ne_zero_of_regular [Nontrivial E] {k : G}
    (hk : ∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) : Λ (ι k) ≠ 0 := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_regular_fixed_vector B hB hpos hk
  obtain ⟨x, hx, hx0⟩ : ∃ x, chartAd 𝓘(ℝ, E) k x = x ∧ x ≠ 0 := by
    by_cases h : τ = 0
    · obtain ⟨x, hx⟩ := exists_ne (0 : E)
      exact ⟨x, hτ' x (by simp [h]), hx⟩
    · exact ⟨τ, hτ, h⟩
  obtain ⟨w, hw⟩ := hΛreg k hk x hx
  exact fun h => hx0 (by simp [← hw, h])

variable (hι : Continuous ι) (hinj : Injective ι)
  (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w)
  (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g) (hΛa : AnalyticOnNhd ℝ Λ univ)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] {ρ : X → (π →* G)}

include hι hinj hunit hB hsym hpos hΛ hΛreg hΛa in
/-- **A null set that does not disconnect and off which the five curves are regular on the orbit
of each pair with `k₀`.**  All velocities of the family are cocycles, and the handles other than
`k₀` fix only central vectors and have regular letters. -/
theorem exists_null_forall_curve_ne_zero [Nontrivial E] {V : Set X} (hV : IsOpen V)
    (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) y)
    (hfull : ∀ y ∈ V, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
      ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v)
    (k₀ : Fin g)
    (hgood : ∀ z ∈ V, ∀ l ≠ k₀,
      (∀ η, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl l)) η = η →
        chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr l)) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      (∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl l)) x = x →
        chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl l)) y = y → structureForm 𝓘(ℝ, E) G x y = 0) ∧
      ∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr l)) x = x →
        chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr l)) y = y → structureForm 𝓘(ℝ, E) G x y = 0)
    {O : Set X} (hO : Convex ℝ O) (hOo : IsOpen O) (hOV : O ⊆ V) :
    ∃ S : Set X, μ S = 0 ∧ IsOpen (O \ S) ∧ IsPreconnected (O \ S) ∧ ∀ z ∈ O \ S,
      ∀ p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}, p.1.1 = k₀ ∨ p.1.2 = k₀ →
        ∀ i, ∃ w : List ((Fin 5 × E) × ℝ), Λ (curve i (w.foldr
          (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
          (pairValues p.1 (ι ∘ genValues e (ρ z))))) ≠ 0 := by
  set S : Set X := {z ∈ V | ∃ p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1},
    (p.1.1 = k₀ ∨ p.1.2 = k₀) ∧ ∃ i, ∀ w : List ((Fin 5 × E) × ℝ), Λ (curve i (w.foldr
      (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
      (pairValues p.1 (ι ∘ genValues e (ρ z))))) = 0} with hS
  -- the null projections
  have key : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [ν.IsAddHaarMeasure] (L : X →L[ℝ] Y),
      finrank ℝ X ≤ finrank ℝ Y + 2 → ν (L '' S) = 0 := by
    intro Y _ _ _ _ _ ν _ L hdim
    -- the letters of `k₀`
    have hlet : ∀ p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}, p.1.1 = k₀ ∨ p.1.2 = k₀ →
        ∀ s : Fin g ⊕ Fin g, (s = .inl k₀ ∨ s = .inr k₀) →
        ν (L '' {z ∈ V | ¬ ∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) s) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) s) y = y → structureForm 𝓘(ℝ, E) G x y = 0}) = 0 := by
      intro p hp s hs
      obtain ⟨l, hl⟩ : ∃ l, l ≠ k₀ := hp.elim
        (fun h => ⟨p.1.2, fun h' => fst_ne_snd p (h.trans h'.symm)⟩) fun h =>
          ⟨p.1.1, fun h' => fst_ne_snd p (h'.trans h.symm)⟩
      have hs' : (s.elim id id : Fin g) ≠ l := by rcases hs with rfl | rfl <;> exact hl.symm
      refine measure_mono_null (image_mono fun z hz => ?_)
        (measure_image_singular_genValue_eq_zero e hB hsym hpos hV hρ (j := l) ⟨s, hs'⟩ ν L hdim)
      obtain ⟨hzV, hz⟩ := hz
      push Not at hz
      obtain ⟨x, y, hx, hy, hxy⟩ := hz
      refine ⟨hzV, fun u hu => ?_, fun η => (hgood z hzV l hl).1 η, x, y, hx, hy, hxy⟩
      obtain ⟨v, hv⟩ := hfull z hzV u hu
      exact ⟨v, 0, fun γ => by simp [hv γ]⟩
    have hcurve : ∀ p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}, p.1.1 = k₀ ∨ p.1.2 = k₀ →
        ν (L '' {z ∈ S | ∀ w : List ((Fin 5 × E) × ℝ), Λ (curve 4 (w.foldr
          (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
          (pairValues p.1 (ι ∘ genValues e (ρ z))))) = 0}) = 0 := by
      intro p hp
      refine measure_mono_null (fun a ha => ?_) (measure_union_null (measure_union_null
        (hlet p hp (.inl k₀) (.inl rfl)) (hlet p hp (.inr k₀) (.inr rfl)))
        (measure_image_forall_singular_sewingCurve_eq_zero hι hinj hB hsym hpos hΛ hΛreg hunit e
          hΛa hV hρ p ν L hdim))
      obtain ⟨z, ⟨hzS, hz⟩, rfl⟩ := ha
      by_cases ha : ∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl k₀)) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl k₀)) y = y → structureForm 𝓘(ℝ, E) G x y = 0
      swap; · exact .inl (.inl (mem_image_of_mem L ⟨hzS.1, ha⟩))
      by_cases hb : ∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr k₀)) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr k₀)) y = y → structureForm 𝓘(ℝ, E) G x y = 0
      swap; · exact .inl (.inr (mem_image_of_mem L ⟨hzS.1, hb⟩))
      refine .inr (mem_image_of_mem L ⟨hzS.1, hfull z hzS.1, ?_, ?_, fun w ψ hψ hreg => ?_⟩)
      · rcases hp with h | h
        · have hl := hgood z hzS.1 p.1.2 fun h' => fst_ne_snd p (h.trans h'.symm)
          exact ⟨h ▸ ha, h ▸ hb, hl.2.1, hl.2.2⟩
        · have hl := hgood z hzS.1 p.1.1 fun h' => fst_ne_snd p (h'.trans h.symm)
          exact ⟨hl.2.1, hl.2.2, h ▸ ha, h ▸ hb⟩
      · rcases hp with h | h
        · exact .inr (hgood z hzS.1 p.1.2 fun h' => fst_ne_snd p (h.trans h'.symm)).1
        · exact .inl (hgood z hzS.1 p.1.1 fun h' => fst_ne_snd p (h'.trans h.symm)).1
      -- the curve through the pair
      have hv := congrArg (pairValues p.1) hψ
      rw [pairMove_map, pairValues_withPair (fst_ne_snd p)] at hv
      set κ := (genValues e ψ (.inl p.1.2))⁻¹ * (genValues e ψ (.inr p.1.1))⁻¹ *
        genValues e ψ (.inl p.1.2) * genValues e ψ (.inr p.1.2) with hκ
      refine field_ne_zero_of_regular hB hpos hΛreg (k := κ) (fun x y hx hy => ?_) ?_
      · set c := genValues e ψ (.inl p.1.2)
        have hfix : ∀ v, chartAd 𝓘(ℝ, E) κ v = v → chartAd 𝓘(ℝ, E) ((genValues e ψ (.inr p.1.1))⁻¹ *
            (c * genValues e ψ (.inr p.1.2) * c⁻¹)) (chartAd 𝓘(ℝ, E) c v) = chartAd 𝓘(ℝ, E) c v :=
          fun v hv => by
            rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul,
              show (genValues e ψ (.inr p.1.1))⁻¹ * (c * genValues e ψ (.inr p.1.2) * c⁻¹) * c =
                c * κ by simp only [hκ]; group, chartAd_mul, ContinuousLinearMap.comp_apply, hv]
        have h := hreg _ _ (hfix x hx) (hfix y hy)
        rw [← chartAd_structureForm] at h
        rw [← chartAd_apply_inv 𝓘(ℝ, E) c⁻¹ (structureForm 𝓘(ℝ, E) G x y), inv_inv, h, map_zero]
      · have hz' := hz w
        rw [← hv] at hz'
        have : ι κ = curve 4 (pairValues p.1 (ι ∘ genValues e ψ)) := by
          simp [hκ, curve, pairValues, star_rep hunit]
        rwa [this]
    refine measure_mono_null (t := ⋃ p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1},
      ⋃ _ : p.1.1 = k₀ ∨ p.1.2 = k₀,
        L '' {z ∈ V | ¬ ∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl k₀)) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl k₀)) y = y → structureForm 𝓘(ℝ, E) G x y = 0} ∪
        L '' {z ∈ V | ¬ ∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr k₀)) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr k₀)) y = y → structureForm 𝓘(ℝ, E) G x y = 0} ∪
        L '' {z ∈ S | ∀ w : List ((Fin 5 × E) × ℝ), Λ (curve 4 (w.foldr
          (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
          (pairValues p.1 (ι ∘ genValues e (ρ z))))) = 0}) ?_
      (measure_iUnion_null fun p => measure_iUnion_null fun hp => measure_union_null
        (measure_union_null (hlet p hp _ (.inl rfl)) (hlet p hp _ (.inr rfl))) (hcurve p hp))
    rintro _ ⟨z, ⟨hzV, p, hp, i, hi⟩, rfl⟩
    refine mem_iUnion₂.2 ⟨p, hp, ?_⟩
    by_cases ha : ∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl k₀)) x = x →
        chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl k₀)) y = y → structureForm 𝓘(ℝ, E) G x y = 0
    swap; · exact .inl (.inl (mem_image_of_mem L ⟨hzV, ha⟩))
    by_cases hb : ∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr k₀)) x = x →
        chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr k₀)) y = y → structureForm 𝓘(ℝ, E) G x y = 0
    swap; · exact .inl (.inr (mem_image_of_mem L ⟨hzV, hb⟩))
    refine .inr (mem_image_of_mem L ⟨⟨hzV, p, hp, i, hi⟩, ?_⟩)
    obtain rfl : i = 4 := by
      by_contra hi4
      have h := hi []
      rcases hp with h' | h'
      · have hl := hgood z hzV p.1.2 fun h'' => fst_ne_snd p (h'.trans h''.symm)
        subst h'
        fin_cases i <;> simp [curve, pairValues] at h hi4
        exacts [field_ne_zero_of_regular hB hpos hΛreg ha h,
          field_ne_zero_of_regular hB hpos hΛreg hb h,
          field_ne_zero_of_regular hB hpos hΛreg hl.2.1 h,
          field_ne_zero_of_regular hB hpos hΛreg hl.2.2 h]
      · have hl := hgood z hzV p.1.1 fun h'' => fst_ne_snd p (h''.trans h'.symm)
        subst h'
        fin_cases i <;> simp [curve, pairValues] at h hi4
        exacts [field_ne_zero_of_regular hB hpos hΛreg hl.2.1 h,
          field_ne_zero_of_regular hB hpos hΛreg hl.2.2 h,
          field_ne_zero_of_regular hB hpos hΛreg ha h,
          field_ne_zero_of_regular hB hpos hΛreg hb h]
    exact hi
  -- the set is relatively closed
  have hopen : IsOpen (O \ S) := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hzO, hzS⟩ => ?_
    have hev : ∀ᶠ y in 𝓝 z, ∀ q : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × Fin 5,
        q.1.1.1 = k₀ ∨ q.1.1.2 = k₀ → ∃ w : List ((Fin 5 × E) × ℝ), Λ (curve q.2 (w.foldr
          (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
          (pairValues q.1.1 (ι ∘ genValues e (ρ y))))) ≠ 0 := by
      refine eventually_all.2 fun ⟨p, i⟩ => ?_
      by_cases hp : p.1.1 = k₀ ∨ p.1.2 = k₀
      swap; · exact .of_forall fun y h => absurd h hp
      obtain ⟨w, hw⟩ : ∃ w : List ((Fin 5 × E) × ℝ), Λ (curve i (w.foldr
          (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
          (pairValues p.1 (ι ∘ genValues e (ρ z))))) ≠ 0 := by
        by_contra! h
        exact hzS ⟨hOV hzO, p, hp, i, h⟩
      have hF : ∀ v, AnalyticOnNhd ℝ (fun M => Λ M v) univ := fun v M hM =>
        ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M hM)
      have hc : ∀ w : List ((Fin 5 × E) × ℝ), Continuous fun x : Fin 4 → Matrix (Fin N) (Fin N) ℂ =>
          w.foldr (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z) x := by
        intro w
        induction w with
        | nil => exact continuous_id
        | cons q w ih =>
          exact ((analyticOnNhd_twistFlow hF q.1).continuous.comp
            (continuous_const.prodMk ih)).congr fun x => rfl
      have hval : ContinuousAt (fun y => ι ∘ genValues e (ρ y)) z :=
        continuousAt_pi.2 fun s => hι.continuousAt.comp (hρ z (hOV hzO) _).continuousAt
      have hcont : ContinuousAt (fun y => Λ (curve i (w.foldr
          (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
          (pairValues p.1 (ι ∘ genValues e (ρ y)))))) z :=
        (hΛa _ (mem_univ _)).continuousAt.comp_of_eq
          (((continuous_curve i).comp ((hc w).comp (analyticOnNhd_pairValues p.1).continuous)
            ).continuousAt.comp_of_eq hval rfl) rfl
      exact (hcont.eventually_ne hw).mono fun y hy _ => ⟨w, hy⟩
    filter_upwards [hev, hOo.mem_nhds hzO] with y hy hyO
    refine ⟨hyO, ?_⟩
    rintro ⟨-, p, hp, i, hi⟩
    obtain ⟨w, hw⟩ := hy ⟨p, i⟩ hp
    exact hw (hi w)
  refine ⟨S, ?_, hopen, ?_, fun z hz p hp i => ?_⟩
  · simpa using key μ (ContinuousLinearMap.id ℝ X) (by omega)
  · rcases Nat.eq_zero_or_pos (finrank ℝ X) with h0 | h0
    · have : Subsingleton X := finrank_zero_iff.1 h0
      exact subsingleton_of_subsingleton.isPreconnected
    · exact isPreconnected_convex_sdiff_of_measure_image_eq_zero hO hopen
        (k := finrank ℝ X - 1) (by omega) fun L =>
          measure_mono_null (image_mono inter_subset_left) (key volume L (by simp; omega))
  · by_contra! h
    exact hz.2 ⟨hOV hz.1, p, hp, i, h⟩

end Goldman.CompactErgodicity.Orbit
