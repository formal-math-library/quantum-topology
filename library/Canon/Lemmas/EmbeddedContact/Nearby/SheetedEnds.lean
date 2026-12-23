/-
Curves of nearby structures do not branch near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Components
import Canon.Lemmas.EmbeddedContact.Nearby.NearSheets
import Canon.Lemmas.EmbeddedContact.Nearby.Strips
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.SheetedEnd.IndexOne
import Canon.Lemmas.EmbeddedContact.SheetedEnd.NoBranching

/-!
# Unbranched ends of nearby curves

Holomorphic curves of nearby structures tend to one curve. If the values of this curve near a closed
orbit turn round each other as often as any ends can, then the values of the nearby curves do not
come together above some height.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_isSheeted`
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes EmbeddedContact.Ends
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N q : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M} {u : Parametrisation M} {C U : Set M} {σ : ℤˣ} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}
  {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

theorem Ends.continuous_pairProduct {ι : Type*} [Fintype ι] :
    Continuous (pairProduct : (ι → ℂ) → ℂ) := by
  unfold pairProduct
  fun_prop

theorem Ends.pairProduct_ne_zero {ι : Type*} [Fintype ι] {y : ι → ℂ} (hy : Injective y) :
    pairProduct y ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.2 fun p hp =>
    sub_ne_zero.2 fun h => (Finset.mem_filter.1 hp).2 (hy h)

/-- **At large heights** the curves are unbranched, if the values of the limit turn round each other
as often as possible. -/
theorem TendstoCurrent.exists_isSheeted_of_writheBound_le (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsCompatibleStructure α J) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1))
    (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') (hy : IsSheeted K s₀ y y')
    (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x)) {W : ℤ}
    (hW : ∀ᶠ s in atTop, HasWinding (fun t => pairProduct (y (s, t))) 1 W)
    (hb : ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = n → writheBound θ b ≤ W) :
    ∃ S : ℝ, ∀ᶠ m in atTop, ∃ (Y : ℝ × ℝ → Fin n → ℂ) (Y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ),
      IsSheeted (K' m) S Y Y' ∧ (∀ x : ℝ × ℝ, S < x.1 → Injective (Y x) ∧
        {z | ‖z‖ < 1 / 2 ∧ Φ' m (x.1, x.2, z) ∈ (v m).image} = range (Y x)) ∧
      ∀ s, S < s → HasWinding (fun t => pairProduct (Y (s, t))) 1 W := by
  obtain ⟨S₁, hS₁⟩ := hy.exists_forall_injective hΦ.toIsFibredTube (hΦ.isNondegenerateTube n)
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.1 hW
  obtain ⟨S₃, hS₃⟩ := h.exists_forall_isSheeted he hs hΦ hU
  have h1 := hy.tendsto_zero.norm
  rw [norm_zero] at h1
  obtain ⟨S₄, hS₄⟩ := eventually_comap_fst.1 (h1.eventually_lt_const one_half_pos)
  obtain ⟨S, h1, h2, h3, h4, h5⟩ : ∃ S, S₁ ≤ S ∧ S₂ ≤ S ∧ S₃ ≤ S ∧ S₄ ≤ S ∧ s₀ ≤ S := by
    obtain ⟨S, hS⟩ := ({S₁, S₂, S₃, S₄, s₀} : Finset ℝ).exists_le
    exact ⟨S, hS _ (by simp), hS _ (by simp), hS _ (by simp), hS _ (by simp), hS _ (by simp)⟩
  have hT : Icc (S + 1) (S + 2) ⊆ Ioi s₀ := fun s hs => by
    rw [mem_Ioi]
    linarith [hs.1]
  have hF := h.eventually_exists_equiv hα he hJ hs hΦ isOpen_Ioi hy.toIsSheetedOn (k := 0)
    (hasValues_of_eq_range hyu) isCompact_Icc hT (r₀ := -1) (r := 1 / 2) (by simp) (by norm_num)
    (by norm_num) (fun x hx => ⟨hS₁ x (by linarith [hx.1]), fun i =>
      ⟨by linarith [norm_nonneg (y x i)], (norm_le_pi_norm (y x) i).trans_lt
        (hS₄ x (by linarith [hx.1]))⟩⟩) continuous_pairProduct (fun σ v => pairProduct_comp σ v)
    fun x hx => (hS₂ x.1 (by linarith [hx.1])).1 x.2
  refine ⟨S + 2, ?_⟩
  filter_upwards [hS₃, hF] with m ⟨l, Y, Y', hY, hYv⟩ hF
  have hF := hF l Y Y' (Ioi S₃) isOpen_Ioi hY.toIsSheetedOn
    fun x hx => hasValues_of_eq_range hYv x hx
  -- a height without singular points
  obtain ⟨s, hsY, hs1, hs2⟩ := (hY.countable_singular.image Prod.fst).dense_compl ℝ
    |>.exists_between (show S + 1 < S + 2 by linarith)
  have hsT : s ∈ Icc (S + 1) (S + 2) := ⟨hs1.le, hs2.le⟩
  have hs3 : S₃ < s := by linarith
  have hYi (t : ℝ) : Injective (Y (s, t)) := by
    by_contra hi
    exact hsY ⟨(s, t), ⟨hs3, hi⟩, rfl⟩
  obtain rfl : l = n := by
    obtain ⟨e, -⟩ := hF (s, 0) hsT hs3 (hYi 0)
    simpa using (Fintype.card_congr e).symm
  have hYc {x : ℝ × ℝ} (hx : S₃ < x.1) (hi : Injective (Y x)) :
      ContinuousAt (fun x => pairProduct (Y x)) x :=
    hY.toIsSheetedOn.continuousAt_comp hx hi continuous_pairProduct fun σ v => pairProduct_comp σ v
  have hYW : HasWinding (fun t => pairProduct (Y (s, t))) 1 W := by
    have h6 : s₀ < s := hT hsT
    refine (hS₂ s (by linarith)).of_norm_sub_lt (continuous_iff_continuousAt.2 fun t => ?_)
      (by simpa using congrArg pairProduct (hy.map_add_one s 0).1)
      (continuous_iff_continuousAt.2 fun t => ?_)
      (by simpa using congrArg pairProduct (hY.map_add_one s 0).1) (r := 1) fun t => ?_
    · exact ContinuousAt.comp (f := fun t => (s, t)) (hy.toIsSheetedOn.continuousAt_comp
        (x := (s, t)) h6 (hS₁ (s, t) (by linarith)) continuous_pairProduct
          fun σ v => pairProduct_comp σ v) (by fun_prop)
    · exact ContinuousAt.comp (f := fun t => (s, t)) (hYc hs3 (hYi t)) (by fun_prop)
    · obtain ⟨e, -, -, h7⟩ := hF (s, t) hsT hs3 (hYi t)
      have h8 := pairProduct_comp ((Equiv.sumEmpty (Fin l) (Fin 0)).symm.trans e) (Y (s, t))
      simp only [Equiv.trans_apply, Equiv.sumEmpty_symm_apply] at h8
      rw [h8] at h7
      simpa using h7
  have hinj := hY.injective_of_writheBound_le (hΦ.forall_isFibredChart m).toIsFibredTube
    (hΦ.forall_isNondegenerateTube m) (hΦ.forall_hasRotation m) hs3 hYW hb
  refine ⟨Y, Y', hY.mono (by linarith), fun x hx => ⟨hinj x (by linarith), hYv x (by linarith)⟩,
    fun s' hs' => ?_⟩
  have h6 (s' : ℝ) (hs' : s' ∈ Ici s) : S₃ < s' := hs3.trans_le hs'
  exact hYW.of_isPreconnected (S := Ici s) isPreconnected_Ici (F := fun x => pairProduct (Y x))
    (fun x hx => (hYc (h6 _ hx.1) (hinj x hx.1)).continuousWithinAt)
    (fun s' hs' t => pairProduct_ne_zero (hinj (s', t) hs')) one_pos
    (fun s' _ t => by rw [(hY.map_add_one s' t).1]) self_mem_Ici (mem_Ici.2 (by linarith))

/-- **At large heights** the curves near a curve of index one are unbranched. -/
theorem TendstoCurrent.exists_isSheeted (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hs : IsNearSequence o α J L α' X') (hu : u.IsCurve α J)
    (hc : ¬ IsOrbitCylinder α u)
    (hI : HasECHIndex α J (P + q) (N + q) (.single u.image 1 + cylinderCurrent q) 1)
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1))
    (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') : ∃ (S : ℝ) (d : ℕ),
      ∀ᶠ n in atTop, ∃ (y : ℝ × ℝ → Fin d → ℂ) (y' : ℝ × ℝ → Fin d → ℝ × ℝ →L[ℝ] ℂ),
        IsSheeted (K' n) S y y' ∧ (∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧
          {z | ‖z‖ < 1 / 2 ∧ Φ' n (x.1, x.2, z) ∈ (v n).image} = range (y x)) ∧
        ∃ W : ℤ, (∀ s, S < s → HasWinding (fun t => pairProduct (y (s, t))) 1 W) ∧
          ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = d → writheBound θ b ≤ W := by
  have hJ := hI.1
  have hut := hu.isTamedCurve hα hJ
  obtain ⟨P₀, N₀, hPN⟩ := Parametrisation.exists_hasEnds hut.2.2.2.2.2.2.1
  obtain ⟨-, -, -, h1, h2⟩ := hI.eq_add hα hn he hreg hu hc hPN
  rw [← add_right_cancel h1, ← add_right_cancel h2] at hPN
  obtain ⟨m, hm, hmu⟩ := hut.exists_isWeightedCurve hα he (isTamedStructure_complexStructure hα hJ)
  obtain ⟨d, s₀, y, y', hy, hyu⟩ := Parametrisation.exists_isSheeted hα hut hPN hm hmu
    hΦ.toIsFibredChart (fun p hp => (hΦ.mem p hp).1) hU
  obtain ⟨W, hW, hb⟩ := hI.exists_hasWinding_pairProduct hα hn he hreg hu hc (by simp)
    hΦ.hasRotation hΦ.toIsFibredChart hΦ.isNondegenerateTube hy hyu
  obtain ⟨S, hS⟩ := h.exists_isSheeted_of_writheBound_le hα he hJ hs hΦ hU hy hyu hW hb
  exact ⟨S, d, hS.mono fun m ⟨Y, Y', h1, h2, h3⟩ => ⟨Y, Y', h1, h2, W, h3, hb⟩⟩

end EmbeddedContact
