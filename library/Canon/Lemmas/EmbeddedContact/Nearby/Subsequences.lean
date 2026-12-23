/-
Subsequences and translations of sequences of holomorphic curves for nearby structures.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Subsequences of curves of nearby structures

Sequences of nearby structures, charts for them and limits of curves pass to subsequences.

## Main results

* `EmbeddedContact.IsNearSequence.comp`, `EmbeddedContact.HasCharts.comp`: structures and charts.
* `EmbeddedContact.TendstoCurrent.comp`: curves that tend to a current.
* `EmbeddedContact.TendstoCurrent.shift`: they can be moved in the direction of the line.
-/

open Filter Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- **Small numbers**: what holds for a member of each sequence of positive numbers that tends to
zero holds for all small numbers. -/
theorem exists_forall_of_forall_seq {P : ℝ → Prop}
    (h : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) → ∃ n, P (δ n)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, P δ := by
  by_contra! hc
  choose δ hδ hP using fun n : ℕ => hc (1 / (n + 1 : ℝ)) Nat.one_div_pos_of_nat
  obtain ⟨n, hn⟩ := h δ (fun n => (hδ n).1) (squeeze_zero (fun n => (hδ n).1.le)
    (fun n => (hδ n).2) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact hP n hn

/-- **Sequences in a finite set** have constant subsequences. -/
theorem exists_strictMono_forall_eq {A : Type*} {S : Set A} (hS : S.Finite) {f : ℕ → A}
    (hf : ∀ n, f n ∈ S) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x ∈ S, ∀ n, f (φ n) = x := by
  have h1 : ∃ x ∈ S, ∃ᶠ n in atTop, f n = x := by
    by_contra! h
    obtain ⟨n, hn⟩ := ((eventually_all_finite hS).2 h).exists
    exact hn _ (hf n) rfl
  obtain ⟨x, hx, h1⟩ := h1
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop h1
  exact ⟨φ, hφ, x, hx, h2⟩

/-- **Cylinders** do not change under translations. -/
theorem translate_cylinderCurrent {M : Type*} (q : Set M →₀ ℕ) (s : ℝ) :
    translate s (cylinderCurrent q) = cylinderCurrent q := by
  rw [translate, cylinderCurrent, ← Finsupp.mapDomain_comp]
  congr 1
  funext C
  ext p
  exact (mem_image_raise_iff (s := s)).trans (by simp [raise])

/-- **The multiplicity** of the cylinders over an orbit set. -/
theorem currentWeight_cylinderCurrent {M : Type*} (q : Set M →₀ ℕ) (p : ℝ × M) :
    currentWeight (cylinderCurrent q) p = cylinderWeight q p := by
  classical
  rw [currentWeight_eq_sum, cylinderCurrent, Finsupp.sum_mapDomain_index (by simp)
    fun S k l => by split_ifs <;> rfl, cylinderWeight, Finset.sum_filter]
  exact Finset.sum_congr rfl fun C _ => by simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {v : ℕ → Parametrisation M} {P N : Set M →₀ ℕ}
  {𝒟 : Set (ℝ × M) →₀ ℕ} {C : Set M} {φ : ℕ → ℕ}

private theorem tendstoLocallyUniformlyOn_comp {E F : Type*} [TopologicalSpace E]
    [UniformSpace F] {f : ℕ → E → F} {g : E → F} {s : Set E}
    (h : TendstoLocallyUniformlyOn f g atTop s) (hφ : StrictMono φ) :
    TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop s := fun u hu x hx => by
  obtain ⟨t, ht, h1⟩ := h u hu x hx
  exact ⟨t, ht, hφ.tendsto_atTop.eventually h1⟩

theorem TendstoStructure.comp (h : TendstoStructure α X α' X') (hφ : StrictMono φ) :
    TendstoStructure α X (α' ∘ φ) (X' ∘ φ) where
  tendsto_form x := tendstoLocallyUniformlyOn_comp (h.tendsto_form x) hφ
  tendsto_extDeriv x := tendstoLocallyUniformlyOn_comp (h.tendsto_extDeriv x) hφ
  tendsto_structure x := tendstoLocallyUniformlyOn_comp (h.tendsto_structure x) hφ
  exists_lipschitzOnWith x K hK hKx :=
    (h.exists_lipschitzOnWith x K hK hKx).imp fun _ h1 n => h1 (φ n)

/-- **Subsequences** of sequences of nearby structures. -/
theorem IsNearSequence.comp (h : IsNearSequence o α J L α' X') (hφ : StrictMono φ) :
    IsNearSequence o α J L (α' ∘ φ) (X' ∘ φ) where
  toTendstoStructure := h.toTendstoStructure.comp hφ
  isContactForm n := h.isContactForm (φ n)
  isTamedStructure n := h.isTamedStructure (φ n)
  isReebOrbit_iff n := h.isReebOrbit_iff (φ n)

/-- **Charts** for subsequences. -/
theorem HasCharts.comp (h : HasCharts α J α' X' C) (hφ : StrictMono φ) :
    HasCharts α J (α' ∘ φ) (X' ∘ φ) C := fun U hU => by
  obtain ⟨θ, K, Φ, K', Φ', h⟩ := h U hU
  exact ⟨θ, K, Φ, K' ∘ φ, Φ' ∘ φ, {
    toIsFibredChart := h.toIsFibredChart
    hasRotation := h.hasRotation
    isNondegenerateTube := h.isNondegenerateTube
    forall_isFibredChart n := h.forall_isFibredChart (φ n)
    forall_hasRotation n := h.forall_hasRotation (φ n)
    forall_isNondegenerateTube n := h.forall_isNondegenerateTube (φ n)
    tendsto p hp := (h.tendsto p hp).comp (hφ.tendsto_atTop.prodMap tendsto_id)
    mem p hp := ⟨(h.mem p hp).1, fun n => (h.mem p hp).2 (φ n)⟩
    eventually_exists r hr := (h.eventually_exists r hr).imp fun W hW =>
      ⟨hW.1, hφ.tendsto_atTop.eventually hW.2⟩
    exists_norm_le := h.exists_norm_le.imp fun B hB n => hB (φ n) }⟩

/-- **Subsequences** of curves that tend to a current. -/
theorem TendstoCurrent.comp (h : TendstoCurrent α J α' X' v P N 𝒟) (hφ : StrictMono φ) :
    TendstoCurrent α J (α' ∘ φ) (X' ∘ φ) (v ∘ φ) P N 𝒟 where
  isTamedCurve n := h.isTamedCurve (φ n)
  hasEnds n := h.hasEnds (φ n)
  exists_isBrokenLimit := by
    obtain ⟨c, hc, h1⟩ := h.exists_isBrokenLimit
    exact ⟨c ∘ φ, fun n => hc (φ n), h1.comp hφ⟩

theorem HasTamedIndex.isTamedCurrent {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X' : M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ} {I : ℤ}
    (h : HasTamedIndex α J α' X' p m 𝒟 I) : IsTamedCurrent α' X' p m 𝒟 := by
  obtain ⟨ψ, v, -, -, hv, ⟨P, N, hPN, hp, hm⟩, -⟩ := h
  exact ⟨v, P, N, fun k => ⟨(hv k).1, (hv k).2, hPN k⟩, hp, hm⟩

/-- **Curves that are moved** tend to the current that is moved. -/
theorem TendstoCurrent.shift [T2Space M] (hα : Manifold3.IsContactForm o α)
    (h : TendstoCurrent α J α' X' v P N 𝒟) (s : ℝ) :
    TendstoCurrent α J α' X' (fun n => (v n).shift s) P N (translate s 𝒟) where
  isTamedCurve n := (h.isTamedCurve n).shift s
  hasEnds n := (h.hasEnds n).shift s
  exists_isBrokenLimit := by
    obtain ⟨c, hc, h1⟩ := h.exists_isBrokenLimit
    refine ⟨fun n D => c n fun z => raise (-s) (D z), fun n =>
      ⟨(hc n).1.shift s, ?_⟩, ?_⟩
    · rw [image_shift]
      exact (hc n).2.image_raise s
    · have h2 := (h1.image_raise fun _ => s).add hα (fun n => (hc n).2.image_raise s)
        (b := fun _ _ => -s) (fun _ => tendsto_const_nhds)
      simp only [zero_add, add_neg_cancel, neg_neg] at h2
      simp only [image_shift]
      exact h2

end EmbeddedContact
