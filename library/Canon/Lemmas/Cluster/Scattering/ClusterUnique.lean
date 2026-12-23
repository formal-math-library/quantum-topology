/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ClusterFamily
import Canon.Lemmas.Cluster.Scattering.FamilyDiagram
import Canon.Lemmas.Cluster.Scattering.FamilyMap
import Canon.Lemmas.Cluster.Scattering.Unscale

/-!
# The cluster diagram with multipliers is unique

Two cluster diagrams with the same matrix and multipliers have, after rescaling, families that
agree far along `p*(n)` on every hyperplane, hence at all generic points. So their transports
agree, and with them their path-ordered products.

## Main statements

* `Cluster.ScatteringDiagram.IsClusterDiagram.coeff_rescale_eq`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.isEquivalent`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- Families that agree at the generic points have the same transports. -/
theorem IsConsistentFamily.pathTransport_congr {k : Type*} [CommRing k] {q : kˣ}
    {F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k} (hF : IsConsistentFamily B q F)
    (hF' : IsConsistentFamily B q F')
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
      ∀ j, PowerSeries.coeff j (F n y) = PowerSeries.coeff j (F' n y))
    {a b : ι → ℝ} (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) :
    pathTransport B q F a b = pathTransport B q F' a b := by
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self, pathTransport_self]
  obtain ⟨γ, hγ, rfl, rfl, -⟩ := exists_isGenericPath_segment hne ha hb isOpen_univ
    fun _ _ => Set.mem_univ _
  funext m
  ext ν
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  rw [hF.coeff_pathTransport_eq hγ hne hts le_rfl, hF'.coeff_pathTransport_eq hγ hne hts le_rfl]
  simpa using map_coeff_eventProduct_crossingEvent (φ := RingHom.id k) (q := q) hF.1 h hγ hts m ν

namespace ScatteringDiagram

variable {k : Type*} [Field k] [CharZero k] {𝔇 𝔇' : ScatteringDiagram B k} {d : ι → ℕ+}

omit [CharZero k] in
/-- A diagram with the initial walls has a matrix that is skew-symmetric on the exchangeable
indices. -/
theorem IsClusterDiagram.skew (h : 𝔇.IsClusterDiagram d) :
    ∀ i j : ex, B i j = -B j i :=
  fun i j => (h.2.2.1 i).choose.skew i j

/-- Two cluster diagrams have the same rescaled wall functions at the generic points. -/
theorem IsClusterDiagram.coeff_rescale_eq (h : 𝔇.IsClusterDiagram d) (h' : 𝔇'.IsClusterDiagram d)
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y)
    (j : ℕ) :
    PowerSeries.coeff j ((𝔇.rescale d).wallFunctionAt n y) =
      PowerSeries.coeff j ((𝔇'.rescale d).wallFunctionAt n y) := by
  have hB := h.skew
  have hF' := h'.isConsistentFamily_rescale hB
  have hid : Units.map (RingHom.id k).toMonoidHom (1 : kˣ) = 1 := map_one _
  refine IsConsistentFamily.map_coeff_eq (RingHom.id k) (h.isConsistentFamily_rescale hB)
    (hid.symm ▸ hF') (fun n => fun i => (wallExponent B n i : ℝ))
    (fun n => by rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hB,
      Int.cast_zero]) (fun n y hn _ j _ => ?_) hn hy j
  obtain ⟨T₁, hT₁⟩ := h.exists_coeff_rescale_eq_farSeries hB hn y j
  obtain ⟨T₂, hT₂⟩ := h'.exists_coeff_rescale_eq_farSeries hB hn y j
  refine ⟨max T₁ T₂, fun T hT hgen => ?_⟩
  rw [RingHom.id_apply, hT₁ T ((le_max_left _ _).trans hT) hgen,
    hT₂ T ((le_max_right _ _).trans hT) hgen]

/-- Two cluster diagrams with the same matrix and multipliers are equivalent. -/
theorem IsClusterDiagram.isEquivalent (h : 𝔇.IsClusterDiagram d) (h' : 𝔇'.IsClusterDiagram d) :
    𝔇.IsEquivalent d 𝔇' := by
  intro γ hγ hγ' ν l l' hl hl' m hm
  have hB := h.skew
  have htr : ∀ (D : ScatteringDiagram B k) (L : List (ℝ × Wall B k)), D.IsAdmissiblePath γ →
      D.IsCrossingList γ ν.degree L →
      ∀ x ∈ L, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0 := by
    intro D L hD hL x hx
    obtain ⟨ht0, ht1, hW, -, hmem⟩ := (hL.2.2 x).1 hx
    exact hD.2.2.2.2.2 _ ⟨ht0.le, ht1.le⟩ _ hW hmem
  rw [classicalPathOrderedProduct_eq h.1 γ l (htr 𝔇 l hγ hl) m hm,
    classicalPathOrderedProduct_eq h.1 γ l' (htr 𝔇' l' hγ' hl') m hm]
  obtain ⟨l₁, hl₁, e₁⟩ : ∃ l₁, (𝔇.rescale d).IsCrossingList γ ν.degree l₁ ∧
      l₁ = l.map fun x => (x.1, x.2.rescale d) := ⟨_, hl.rescale, rfl⟩
  obtain ⟨l₂, hl₂, e₂⟩ : ∃ l₂, (𝔇'.rescale d).IsCrossingList γ ν.degree l₂ ∧
      l₂ = l'.map fun x => (x.1, x.2.rescale d) := ⟨_, hl'.rescale, rfl⟩
  rw [← e₁, ← e₂]
  have hF := h.isConsistentFamily_rescale hB
  have hF' := h'.isConsistentFamily_rescale hB
  obtain ⟨U₀, U₁, hU₀, hU₁, hx₀, hx₁, hU⟩ := exists_agreeTo_pathOrderedProduct hB hF
    ((isAdmissiblePath_rescale_iff 𝔇 d γ).2 hγ) hl₁
  obtain ⟨U₀', U₁', hU₀', hU₁', hx₀', hx₁', hU'⟩ := exists_agreeTo_pathOrderedProduct hB hF'
    ((isAdmissiblePath_rescale_iff 𝔇' d γ).2 hγ') hl₂
  obtain ⟨a, ha, hag⟩ := exists_isGenericOn_zero_mem (hU₀.inter hU₀')
    (show γ 0 ∈ U₀ ∩ U₀' from ⟨hx₀, hx₀'⟩)
  obtain ⟨b, hb, hbg⟩ := exists_isGenericOn_zero_mem (hU₁.inter hU₁')
    (show γ 1 ∈ U₁ ∩ U₁' from ⟨hx₁, hx₁'⟩)
  rw [← hU a ha.1 b hb.1 hag hbg m ν le_rfl, ← hU' a ha.2 b hb.2 hag hbg m ν le_rfl,
    hF.pathTransport_congr hF' (fun n hn y hy => h.coeff_rescale_eq h' hn hy) hag hbg]

end ScatteringDiagram

end Cluster
