/-
Boxes with one pair of coordinate spaces over the lifted commutators of the handles.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.Chart
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.ChartDimension
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullSpanPair

/-!
# Boxes along the fibres of the lifted commutators

Near every representation of a surface group whose handles fix only central vectors the values in
a faithful representation have a box for the lifted commutators of the handles.  All box charts
have the same dimensions, so one pair of coordinate spaces serves at all these representations.

## Main results

* `Goldman.CompactErgodicity.Orbit.IsBox.congr`: the invariant matters only on the set.
* `Goldman.CompactErgodicity.Orbit.exists_boxes`: boxes at all these representations.
-/

open Filter Function Metric Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

/-- A box for an invariant is one for every map with the same values on the set. -/
theorem IsBox.congr {V U M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup M] [NormedSpace ℝ M] {α : Type*}
    {H : Set V} {F F' : V → α} {τ : U × M → V} {χ : V → U × M} {W : Set V} {I : Set U} {J : Set M}
    (hb : IsBox H F τ χ W I J) (h : ∀ x ∈ H, F x = F' x) : IsBox H F' τ χ W I J :=
  { hb with
    snd_eq := fun x hx y hy hxy => hb.snd_eq x hx y hy (by rw [h x hx.1, h y hy.1, hxy])
    eq_of_snd_eq := fun z hz z' hz' hzz => by
      rw [← h _ (hb.mapsTo hz).1, ← h _ (hb.mapsTo hz').1, hb.eq_of_snd_eq z hz z' hz' hzz] }

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {j : P →* G} [DiscreteTopology j.ker] {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hjc : ∀ a b, j (c a b) = ⁅a, b⁆)
  {F : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → Fin g → P}
  (hF : ∀ y : Fin g ⊕ Fin g → G, F (ι ∘ y) = fun i => c (y (.inl i)) (y (.inr i)))
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ x, x ≠ 0 → 0 < Bc x x)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- A representation one of whose handles fixes only central vectors has minimal infinitesimal
centraliser. -/
theorem mem_minimal_of_handle_fixed {ψ : π →* G} (i : Fin g)
    (hgen : ∀ x, chartAd 𝓘(ℝ, E) (genValues e ψ (.inl i)) x = x →
      chartAd 𝓘(ℝ, E) (genValues e ψ (.inr i)) x = x → x ∈ centerSubmodule 𝓘(ℝ, E) G) :
    ψ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π := by
  rw [minimalInfinitesimalCentralizer_eq_center]
  exact fun X => ⟨fun h => hgen X (h _) (h _), fun h γ =>
    chartAd_apply_of_mem_centerSubmodule _ h _⟩

include hc hjc hF hι hinj hB hsym hpos in
/-- **Boxes at every representation whose handles fix only central vectors**, with one pair of
coordinate spaces: smooth, with each cocycle exactly one velocity, the commutators of the handles
functions of the second coordinate, each handle a function of it and of its own first coordinate,
whose motions fill the kernel of the linearised commutator of the handle. -/
theorem exists_boxes (hg : 1 ≤ g) :
    ∃ k l : ℕ, ∀ ψ : π →* G,
      (∀ i x, chartAd 𝓘(ℝ, E) (genValues e ψ (.inl i)) x = x →
        chartAd 𝓘(ℝ, E) (genValues e ψ (.inr i)) x = x → x ∈ centerSubmodule 𝓘(ℝ, E) G) →
      ∃ (δ : ℝ) (τ : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l) → (π →* G))
        (K : Fin g → EuclideanSpace ℝ (Fin l) → G)
        (χ : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) →
          (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))
        (W : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ)),
        0 < δ ∧ τ 0 = ψ ∧ ι ∘ genValues e ψ ∈ W ∧
        IsBox (range fun ψ : π →* G => ι ∘ genValues e ψ) F
          (fun z => ι ∘ genValues e (τ z)) χ W (ball 0 δ) (ball 0 δ) ∧
        (∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt
          𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞
          (fun q => τ q γ) z) ∧
        (∀ z ∈ ball 0 δ, ∀ u : π → E,
          (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
            ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ) ∧
        (∀ z ∈ ball 0 δ, ∀ i,
          ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ = K i z.2) ∧
        (∀ z ∈ ball 0 δ, ∀ i, ∀ p : E × E,
          handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))
              p = 0 →
            ∃! w : EuclideanSpace ℝ (Fin k),
              (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (Pi.single i w, 0),
                rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (Pi.single i w, 0)) =
                  p) ∧
        (∀ ψ' : π →* G, ι ∘ genValues e ψ' ∈ W → τ (χ (ι ∘ genValues e ψ')) = ψ') ∧
        ∀ z ∈ ball 0 δ, ∀ z' ∈ ball 0 δ, z.2 = z'.2 → ∀ i, z.1 i = z'.1 i →
          genValues e (τ z) (.inl i) = genValues e (τ z') (.inl i) ∧
            genValues e (τ z) (.inr i) = genValues e (τ z') (.inr i) := by
  let _ := homTopology π G
  let i₀ : Fin g := ⟨0, hg⟩
  -- any chart has the dimensions of a fixed one
  by_cases hne : ∃ ψ₀ : π →* G,
      ∀ i x, chartAd 𝓘(ℝ, E) (genValues e ψ₀ (.inl i)) x = x →
        chartAd 𝓘(ℝ, E) (genValues e ψ₀ (.inr i)) x = x → x ∈ centerSubmodule 𝓘(ℝ, E) G
  swap
  · exact ⟨0, 0, fun ψ hψ => (hne ⟨ψ, hψ⟩).elim⟩
  obtain ⟨ψ₀, hψ₀⟩ := hne
  have hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0 := fun a ha =>
    by_contra fun h => (hpos a h).ne' (ha a)
  have hmin₀ := mem_minimal_of_handle_fixed e i₀ (hψ₀ i₀)
  set d := finrank ℝ (LinearMap.ker (relatorDifferential (adjointSurfaceRep ψ₀ e (E := E))
    (surfaceA g) (surfaceB g)))
  set k₀ := finrank ℝ (E × E) - finrank ℝ (Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G))
  refine ⟨k₀, d - g * k₀, fun ψ hψ => ?_⟩
  obtain ⟨k, l, δ, τ, K, W, χ, hδ, hτ0, hτU, hsm, han, hvel, hK, hdet, hdep, hker, hW, hχ, hleft,
    hright⟩ := exists_boxChart hι hinj e Bc hB hsym hpos isOpen_univ (mem_univ ψ)
      (mem_minimal_of_handle_fixed e i₀ (hψ i₀)) hψ
  have h0 : (0 : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) ∈ ball 0 δ :=
    mem_ball_self hδ
  obtain ⟨hk, hl⟩ := boxChart_dimensions e Bc hB hsym hpos h0 i₀ (fun γ => hsm γ 0 h0) (hvel 0 h0)
    (fun y hy => hK y hy i₀) (hker 0 h0 i₀) (by rw [hτ0]; exact hψ i₀)
  rw [finrank_ker_relatorDifferential_eq e Bc hB hsym hnd (hτU 0 h0).2 hmin₀] at hl
  obtain rfl : k = k₀ := hk
  obtain rfl : l = d - g * k₀ := by omega
  refine ⟨δ, τ, K, χ, W, hδ, hτ0, hτ0 ▸ (hleft 0 h0).1,
    (isBox_of_boxChart hι hinj e han hK j hc hjc hdet hW hχ hleft hright).congr ?_,
    hsm, hvel, hK, hker, fun ψ' h => (hright ψ' h).2, hdep⟩
  rintro _ ⟨ψ', rfl⟩
  rw [liftValues_comp hinj, hF]

end Goldman.CompactErgodicity.Orbit
