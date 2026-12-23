/-
Small graphs over an embedded holomorphic curve are immersed surfaces with the ends of the curve.
-/
import Canon.Lemmas.EmbeddedContact.Index.EndTurns
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution

/-!
# The ends of small graphs

A small normal field along an embedded holomorphic curve moves it to an immersed surface.  If the
field tends to zero at the punctures, this surface has the same ends as the curve.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.of_tendsto`: surfaces that tend to each other have the same
  ends.
* `EmbeddedContact.exists_forall_isEnd_moved`: small graphs over an embedded curve.
-/

universe u

open FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [T2Space M] in
/-- **The end of a surface** does not change if the surface moves only a little near the puncture;
the distance is that of an embedding in a vector space. -/
theorem Parametrisation.IsEnd.of_tendsto {u : Parametrisation M} {p : u.Domain} {σ : ℤˣ} {C : Set M}
    {k : ℕ} (h : u.IsEnd α p σ C k) {F : Type*} [NormedAddCommGroup F] {ι : M → F}
    (hι : IsEmbedding ι) {f : u.Domain → ℝ × M} {K : ℝ}
    (hK : ∀ᶠ z in 𝓝[≠] p, |(f z).1 - (u.map z).1| ≤ K)
    (hf : Tendsto (fun z => ι (f z).2 - ι (u.map z).2) (𝓝[≠] p) (𝓝 0)) :
    ({ u with map := f } : Parametrisation M).IsEnd α p σ C k := by
  obtain ⟨hk, γ, T, c, hγ, hC, h1, h2⟩ := h
  refine ⟨hk, γ, T, c, hγ, hC, ?_, fun W hW => ?_⟩
  · have h3 : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ (⊤ : Filter ℝ), |(f (u.endPoint p σ q)).1 -
        (u.map (u.endPoint p σ q)).1| ≤ K := by
      rw [← principal_univ, eventually_prod_principal_iff]
      exact (Parametrisation.eventually_endPoint σ hK).mono fun r hr t _ => hr t
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-K) h1)
    filter_upwards [h3] with q hq
    have h4 := abs_le.1 hq
    change _ ≤ ((σ : ℤ) : ℝ) * (f (u.endPoint p σ q)).1
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> linarith
  · let := hι.comapUniformSpace
    rw [nhdsSet_diagonal_eq_uniformity] at hW
    obtain ⟨V, hV, hVW⟩ := comp_mem_uniformity_sets hW
    obtain ⟨ε, hε, h3⟩ := ((uniformity_basis_dist (α := F)).comap (Prod.map ι ι)).mem_iff.1 hV
    filter_upwards [h2 V (nhdsSet_diagonal_eq_uniformity (α := M) ▸ hV),
      Parametrisation.eventually_endPoint σ (hf.norm.eventually_lt_const (by simpa))] with r h4 h5 t
    exact hVW ⟨_, h3 ((dist_eq_norm _ _).trans_lt (h5 t)), h4 t⟩

variable {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **Small graphs over an embedded curve** are immersed surfaces with the same ends. -/
theorem exists_forall_isEnd_moved (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    (hi : InjOn u.map u.interior) : ∃ r₀ > 0, ∀ g : u.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior → (∀ z ∈ u.interior, ‖fieldJet Y g z‖ ≤ r₀) →
      (∀ p ∈ u.punctures, Tendsto (fieldJet Y g) (𝓝[≠] p) (𝓝 0)) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (moved E u (frameSection α J u f g ())).map
        u.interior ∧
      (∀ z ∈ u.interior, Injective (curveDeriv (moved E u (frameSection α J u f g ())) z)) ∧
      (∃ z₀ ∈ u.interior, ∀ z ∈ u.interior, (moved E u (frameSection α J u f g ())).map z =
        (moved E u (frameSection α J u f g ())).map z₀ → z = z₀) ∧
      ∀ p ∈ u.punctures, ∀ σ C k, u.IsEnd α p σ C k →
        (moved E u (frameSection α J u f g ())).IsEnd α p σ C k := by
  obtain ⟨n, ι, hι, hιe, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_injective_curveDeriv hα hn hJ hE hu
  obtain ⟨r₂, hr₂, h2⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  obtain ⟨r₃, K, hr₃, h3⟩ := exists_forall_norm_constantMove_sub_le hα hn hJ hE hu hι
  obtain ⟨-, hT2, -, -, -, -, -, z₀, hz₀, -⟩ := hu.isCurve
  obtain ⟨r₄, hr₄, h4⟩ := exists_forall_eq_of_map_eq hα hn hJ hE hu hi |(u.map z₀).1|
  set r := min (min r₁ r₂) (min r₃ r₄)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  refine ⟨r / 2, half_pos hr, fun g hg hgr hg0 => ?_⟩
  have hg' (z) (hz : z ∈ u.interior) : (‖g z‖ < r₁ ∧ ‖g z‖ < r₂) ∧ ‖g z‖ < r₃ ∧ ‖g z‖ < r₄ := by
    have h5 := ((norm_fst_le _).trans (hgr z hz)).trans_lt (half_lt_self hr)
    rwa [lt_min_iff, lt_min_iff, lt_min_iff] at h5
  refine ⟨fun z hz => ?_, h1 g hg fun z hz => (hg' z hz).1.1, ⟨z₀, hz₀, fun z hz h => ?_⟩,
    fun p hp σ C k h => ?_⟩
  · exact ((h2 z hz (g z) (hg' z hz).1.2).1.comp (f := fun z => (z, g z)) z (contMDiffAt_id.prodMk
      (hg.contMDiffAt ((isOpen_punctured (v := u)).mem_nhds hz)))).contMDiffWithinAt
  · exact congrArg Prod.fst (h4 z hz z₀ hz₀ le_rfl (g z) (g z₀) (hg' z hz).2.2 (hg' z₀ hz₀).2.2 h)
  · have h5 : ∀ᶠ z in 𝓝[≠] p, z ∈ u.interior := eventually_mem_interior p
    have h6 : Tendsto (fun z => |K| * ‖g z‖) (𝓝[≠] p) (𝓝 0) := by
      simpa [fieldJet] using (hg0 p hp).fst_nhds.norm.const_mul |K|
    have h7 (z) (hz : z ∈ u.interior) := (h3 z hz (g z) (hg' z hz).2.1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
    refine h.of_tendsto hιe.isEmbedding (K := |K| * r₃) (h5.mono fun z hz => ?_)
      (squeeze_zero_norm' (h5.mono fun z hz => (norm_snd_le _).trans (h7 z hz)) h6)
    refine (norm_fst_le _).trans ((h7 z hz).trans ?_)
    gcongr
    exact (hg' z hz).2.1.le

end EmbeddedContact
