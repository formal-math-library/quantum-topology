/-
Limits of sets near a holomorphic curve with cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentPoints

/-!
# Limits near a curve

Let sets be near a holomorphic curve and cylinders over closed orbits, and at large heights near
cylinders over closed orbits. If their subsequences have broken limits with the ends of the curve
and the cylinders, then the sets converge to these: no level is lost at large heights, and the ends
determine the multiplicities.

## Main results

* `EmbeddedContact.isBrokenLimit_of_subseq`: broken limits can be tested on subsequences.
* `EmbeddedContact.isBrokenLimit_of_forall_near`: sets near a curve and cylinders.
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}

/-- **Broken limits can be tested on subsequences.** -/
theorem isBrokenLimit_of_subseq {k : ℕ} {a : ℕ → Fin k → ℝ} {𝒞 : Fin k → Set (ℝ × M) →₀ ℕ}
    {r : Fin (k + 1) → Set M →₀ ℕ} (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      IsBrokenLimit α X (Z ∘ φ ∘ ψ) (c ∘ φ ∘ ψ) (a ∘ φ ∘ ψ) 𝒞 r) :
    IsBrokenLimit α X Z c a 𝒞 r := by
  obtain ⟨_, _, h0⟩ := h id strictMono_id
  refine ⟨h0.isTamedCurrent, h0.action_lt, fun i j hij => tendsto_of_subseq_tendsto fun φ hφ => ?_,
    fun i => tendstoCurve_of_subseq fun φ hφ =>
      (h φ hφ).imp fun ψ hψ => ⟨hψ.1, hψ.2.tendstoCurve i⟩,
    fun χ b j hχ h1 h2 => tendstoCurve_of_subseq fun φ hφ => ?_⟩
  · obtain ⟨χ, hχ, h1⟩ := strictMono_subseq_of_tendsto_atTop hφ
    obtain ⟨ψ, -, h2⟩ := h _ h1
    exact ⟨χ ∘ ψ, h2.tendsto_sub i j hij⟩
  · obtain ⟨ψ, hψ, h3⟩ := h (χ ∘ φ) (hχ.comp hφ)
    have h4 := (hφ.comp hψ).tendsto_atTop
    exact ⟨ψ, hψ, h3.tendstoCurve_between id (b ∘ φ ∘ ψ) j strictMono_id
      (fun i hi => (h1 i hi).comp h4) fun i hi => (h2 i hi).comp h4⟩

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M} {P N q : Set M →₀ ℕ}

/-- **Sets near a curve and cylinders** converge to them if their subsequences have broken limits
with the same ends. -/
theorem isBrokenLimit_of_forall_near (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hu : u.IsTamedCurve α X)
    (hPN : u.HasEnds α P N) (hlt : action α N < action α P) (hq : IsOrbitSet α q)
    (hc : ∀ n, IsDiscCount (Z n) (c n))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ)
      (𝒞 : Fin k → Set (ℝ × M) →₀ ℕ) (r : Fin (k + 1) → Set M →₀ ℕ), StrictMono ψ ∧
        r 0 = N + q ∧ r (Fin.last k) = P + q ∧
          IsBrokenLimit α X (Z ∘ φ ∘ ψ) (c ∘ φ ∘ ψ) a 𝒞 r)
    (hZ : ∀ x ∉ u.image, (∀ C ∈ q.support, x.2 ∉ C) → ∃ W ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ W, y ∉ Z n)
    (hZ' : ∀ x : M, (∀ C ∈ (P + N + q).support, x ∉ C) → ∃ W ∈ 𝓝 x, ∃ S : ℝ,
      ∀ᶠ n in atTop, ∀ y ∈ W, ∀ t, S ≤ |t| → (t, y) ∉ Z n) :
    IsBrokenLimit α X Z c (k := 1) (fun _ _ => 0)
      (fun _ => .single u.image 1 + cylinderCurrent q) ![N + q, P + q] := by
  classical
  refine isBrokenLimit_of_subseq fun φ hφ => ?_
  obtain ⟨ψ, k, a, 𝒞, r, hψ, hr₀, hr₁, h₁⟩ := h φ hφ
  have hcyl {s : Set M →₀ ℕ} (hs : IsOrbitSet α s) (S : Set (ℝ × M))
      (hS : S ∈ s.support.image (univ ×ˢ · : Set M → Set (ℝ × M))) :
      ∃ C ∈ reebOrbits α, S = univ ×ˢ C := by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨γ, T, hγ, rfl⟩ := hs C hC
    exact ⟨_, ⟨γ, T, hγ, rfl⟩, rfl⟩
  have hcyl' {C : Set M} (hC : C ∈ reebOrbits α) :
      ∃ w : Parametrisation M, w.IsTamedCurve α X ∧ w.image = univ ×ˢ C := by
    obtain ⟨w, hw, hwC, -⟩ := exists_isTamedCurve_cylinder hα hX hC
    exact ⟨w, hw, hwC⟩
  have hPNq : IsOrbitSet α (P + N + q) := fun C hC => by
    rcases Finset.mem_union.1 (Finsupp.support_add hC) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      exacts [hPN.isOrbitSet.1 C h, hPN.isOrbitSet.2 C h]
    · exact hq C h
  -- no level is lost at large heights
  obtain ⟨t, χ, hχ, ht⟩ := CompactSpace.tendsto_subseq fun n (i : Fin k) => ((a n i : ℝ) : EReal)
  rw [tendsto_pi_nhds] at ht
  have h₂ (i : Fin k) (h₂ : Tendsto (fun n => |a (χ n) i|) atTop atTop) : False := by
    have h₃ := (h₁.isTamedCurrent i).support_subset hα hX
      (s := (P + N + q).support.image (univ ×ˢ · : Set M → Set (ℝ × M)))
      (fun S hS => by
        obtain ⟨C, hC, rfl⟩ := hcyl hPNq S hS
        exact hcyl' hC) fun x hx => by
      by_contra! h₃
      obtain ⟨W, hW, S, h₄⟩ := hZ' x.2 fun C hC hx =>
        h₃ _ (Finset.mem_image_of_mem _ hC) ⟨mem_univ _, hx⟩
      have h₅ := (h₁.isTamedCurrent i).eventually_exists_mem hα hX he (fun n => hc _)
        (h₁.tendstoCurve i) hx (prod_mem_nhds (Metric.ball_mem_nhds x.1 one_pos) hW)
      obtain ⟨n, ⟨y, hy, h₆⟩, h₇, h₈⟩ := ((hχ.tendsto_atTop.eventually h₅).and
        (((hφ.comp (hψ.comp hχ)).tendsto_atTop.eventually h₄).and
          (h₂.eventually_ge_atTop (S + |x.1| + 1)))).exists
      refine h₇ y.2 hy.2 _ ?_ h₆
      have h₉ : |y.1 - x.1| < 1 := hy.1
      have h₁₀ := abs_sub_abs_le_abs_sub (a (χ n) i) (-y.1)
      have h₁₁ := abs_sub_abs_le_abs_sub y.1 x.1
      rw [sub_neg_eq_add, abs_neg, add_comm (a _ _)] at h₁₀
      exact (by linarith : S ≤ |y.1 + a (χ n) i|)
    exact (h₁.action_lt i).ne (by
      rw [(h₁.isTamedCurrent i).eq_of_forall_cylinder hα hX fun S hS => hcyl hPNq S (h₃ hS)])
  have h₃ (i : Fin k) : ∃ s : ℝ, Tendsto (fun n => a (χ n) i) atTop (𝓝 s) := by
    have h₃ := ht i
    induction h₄ : t i with
    | bot =>
      rw [h₄] at h₃
      exact (h₂ i (tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.1 h₃))).elim
    | top =>
      rw [h₄] at h₃
      exact (h₂ i (tendsto_abs_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.1 h₃))).elim
    | coe s =>
      rw [h₄] at h₃
      exact ⟨s, EReal.tendsto_coe.1 h₃⟩
  choose s hs using h₃
  -- there is one level
  have hlt' : action α (N + q) < action α (P + q) := by simpa using hlt
  obtain rfl : k = 1 := by
    match k with
    | 0 => exact absurd (congrArg (action α) (hr₀.symm.trans hr₁)) hlt'.ne
    | 1 => rfl
    | k + 2 =>
      have h₅ := (h₁.tendsto_sub 0 1 Fin.zero_lt_one).comp hχ.tendsto_atTop
      exact (not_tendsto_nhds_of_tendsto_atTop h₅ (s 1 - s 0) ((hs 1).sub (hs 0))).elim
  obtain ⟨𝒞, rfl⟩ : ∃ 𝒞₀, 𝒞 = fun _ => 𝒞₀ :=
    ⟨𝒞 0, funext fun i => congrArg 𝒞 (Subsingleton.elim i 0)⟩
  obtain rfl : r = ![N + q, P + q] := funext fun i => by
    fin_cases i
    exacts [hr₀, hr₁]
  -- the limit at the height zero
  have h₄ := (h₁.comp hχ).add hα (fun n => hc _) fun i => (hs i).neg
  have h₅ : (fun n (i : Fin 1) => (a ∘ χ) n i + -a (χ n) i) = fun _ _ => 0 :=
    funext fun n => funext fun i => add_neg_cancel _
  rw [h₅] at h₄
  have h₆ : (fun i => translate (- -s i) 𝒞) = fun _ => translate (s 0) 𝒞 :=
    funext fun i => by rw [neg_neg, Subsingleton.elim i 0]
  rw [h₆] at h₄
  refine ⟨ψ ∘ χ, hψ.comp hχ, ?_⟩
  suffices h : translate (s 0) 𝒞 = .single u.image 1 + cylinderCurrent q from h ▸ h₄
  have h₇ := h₄.isTamedCurrent 0
  have h₈ := h₇.support_subset hα hX
    (s := insert u.image (q.support.image (univ ×ˢ · : Set M → Set (ℝ × M))))
    (fun S hS => by
      rcases Finset.mem_insert.1 hS with rfl | hS
      · exact ⟨u, hu, rfl⟩
      · obtain ⟨C, hC, rfl⟩ := hcyl hq S hS
        exact hcyl' hC) fun x hx => by
    by_contra! h₈
    obtain ⟨W, hW, h₉⟩ := hZ x (h₈ _ (Finset.mem_insert_self _ _)) fun C hC hx =>
      h₈ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hC)) ⟨mem_univ _, hx⟩
    obtain ⟨n, ⟨y, hy, h₁₀⟩, h₁₁⟩ := ((h₇.eventually_exists_mem hα hX he (fun n => hc _)
      (h₄.tendstoCurve 0) hx hW).and
        ((hφ.comp (hψ.comp hχ)).tendsto_atTop.eventually h₉)).exists
    exact h₁₁ y hy (by simpa [raise] using h₁₀)
  obtain ⟨w, P', N', hw, hPN', hw𝒞, hlt₁, -, h₉⟩ := h₇.exists_component hα hX
    fun h => hlt'.ne (congrArg (action α) h.symm)
  have h₁₀ : w.image = u.image := by
    rcases Finset.mem_insert.1 (h₈ hw𝒞) with h | h
    · exact h
    · obtain ⟨C, hC, h⟩ := hcyl hq _ h
      obtain ⟨rfl, rfl⟩ := hPN'.unique (hw.hasEnds_of_image_eq hα hX hC h)
      exact absurd hlt₁ (lt_irrefl _)
  obtain ⟨ξ, hξ⟩ := hu.exists_isReparametrisation hX.toIsInvariantStructure hw h₁₀.symm
  obtain ⟨rfl, rfl⟩ := hPN'.unique (hξ.hasEnds hPN)
  obtain ⟨q', h₁₁, h₁₂, -⟩ := h₉ (by simp)
  rw [h₁₁, h₁₀, add_left_cancel h₁₂]

end EmbeddedContact
