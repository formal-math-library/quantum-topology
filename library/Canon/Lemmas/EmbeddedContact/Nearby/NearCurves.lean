/-
Holomorphic curves of nearby structures that tend to a curve of index one.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Components
import Canon.Lemmas.EmbeddedContact.Nearby.GraphFromCover
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscCount
import Canon.Lemmas.EmbeddedContact.Nearby.SmallGraphs
import Canon.Lemmas.EmbeddedContact.Nearby.TangentEnds
import Canon.Lemmas.EmbeddedContact.Nearby.VerticalEnds
import Canon.Lemmas.EmbeddedContact.Nearby.WholeGraph
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Weights

/-!
# Curves near their limit

Holomorphic curves for almost complex structures that tend to that of a symplectisation may tend to
a single curve `u` of index one, also at its ends.  Then, up to translation, they are the graphs of
small functions over `u`.

The manifold `M` lies in the lowest universe, as `TendstoCurrent.exists_forall_eventually_exists`
requires.

## Main results

* `EmbeddedContact.TendstoCurrent.eventually_exists_isCarried`
-/

open FarFloer.Taubes Filter Manifold3 Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N q : Set M →₀ ℕ}
  {v : ℕ → Parametrisation M} {u : Parametrisation M}
  {E : TangentBundle (𝓡 3) M → M} {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ}
  {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ} {T : u.Domain → ℂ →L[ℝ] ℂ}
  {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **The curves** are graphs over their limit, up to translation. -/
theorem TendstoCurrent.eventually_exists_isCarried (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hs : IsNearSequence o α J L α' X')
    (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A) (hc : ¬ IsOrbitCylinder α u)
    (hI : HasECHIndex α J (P + q) (N + q) (.single u.image 1 + cylinderCurrent q) 1)
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1))
    (hC : ∀ C ∈ (P + N).support, HasCharts α J α' X' C) {z₀ : u.Domain} {θ : ℂ → ℂ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' u.interior)
    (hθu : chartPairing z₀ θ (fun z => normalQuotient α J u f z (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ (c : ℝ) (g : u.Domain → ℂ) (φ : u.Domain → (v n).Domain),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior ∧ (∀ z ∈ u.interior, ‖fieldJet Y g z‖ ≤ r) ∧
      chartPairing z₀ θ g = 0 ∧ BijOn φ u.interior (v n).interior ∧
      IsCarried (moved E u (frameSection α J u f g ())) ((v n).shift c) φ := by
  have hJ := hI.1
  have hu' := hu.isCurve
  have := hu'.2.1
  have hui : immersedPart u = u.interior :=
    (sep_subset _ _).antisymm fun z hz => ⟨hz, hu.injective_curveDeriv z hz⟩
  obtain ⟨P', N', hPN⟩ := Parametrisation.exists_hasEnds hu'.2.2.2.2.2.2.1
  have hi := (hI.eq_add hα hn he hreg hu' hc hPN).1
  have hv := hu.isTransverseFrame hα hJ
  obtain ⟨m, ι, hι, hι1, hι2⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨C₀, hC₀⟩ := IsTransverseFrame.exists_jetSize_le (J := ⟨J, hJ⟩) hα hn hv
  obtain ⟨r₀, hr₀, hb⟩ := exists_forall_bijOn hα hn hJ hE hu hi
  obtain ⟨δ₁, hδ₁, h13⟩ := IsTransverseFrame.exists_isCarried (J := ⟨J, hJ⟩) (k := 0)
    (τ := Fin.elim0) hα hn hE hι hι1.injective hι2 hv hu.isCriticalFamily hθ hθc (hui ▸ hθs)
    (fun i => i.elim0) hθu
  set δ := min r₀ (r / (|C₀| + 1))
  have hδ : 0 < δ := lt_min hr₀ (by positivity)
  obtain ⟨δ', hδ', h13⟩ := h13 0 ⟨le_rfl, hδ₁.le⟩ δ hδ
  obtain ⟨ρ₀, hρ₀, h14⟩ := exists_forall_isNear_moved hα hn hJ hE hu hι hι2 hδ'
  obtain ⟨r₁, hr₁, h32⟩ := h.exists_forall_exists_eventually hα hn hJ hE hu fun η hη =>
    h.exists_forall_isNearlyVertical hα hn he hreg hs hu' hc hI hC hη
  obtain ⟨r₂, hr₂, h33⟩ := exists_forall_exists_isCarried hα hn hJ hE hu
  set ρ := min (ρ₀ / 3) (min r₁ r₂ / 2)
  have hr₁₂ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hρ : 0 < ρ := lt_min (by positivity) (half_pos hr₁₂)
  obtain ⟨S₀, hS₀⟩ := h32 ρ hρ
  obtain ⟨S, ⟨r₃, hr₃, h33⟩, hS⟩ := ((h33 _ ⟨hr₁₂, min_le_right _ _⟩).and
    (eventually_ge_atTop S₀)).exists
  obtain ⟨r₄, hr₄, h30⟩ := h.exists_forall_eventually_exists hα he hn hJ hE hu hi hs (S + 1)
  have hr₃₄ : 0 < min r₃ r₄ := lt_min hr₃ hr₄
  filter_upwards [hS₀, h30 _ ⟨hr₃₄, min_le_right _ _⟩ (min (min r₃ r₄) ρ) (lt_min hr₃₄ hρ)]
    with n h1 h2
  obtain ⟨g, φ, hg, hgρ, hφ⟩ := h33 _ ⟨hr₃₄, min_le_left _ _⟩ ρ ⟨hρ, min_le_right _ _⟩ (α' n) (X' n)
    (v n) (h.isTamedCurve n) (fun z hz hzS => by
      obtain ⟨ζ, hζ, w, hw, h3, ⟨B, L, hL, h4⟩, h5⟩ := h2 z hz hzS
      exact ⟨ζ, hζ, w, hw, h3, ⟨B, L, hL.trans (min_le_right _ _), h4⟩, h5⟩)
    fun z hz hzS ζ hζ w hw => h1 z hz (hS.trans_lt hzS) ζ hζ w (hw.trans_le (min_le_left _ _))
  have h3 := h14 g hg fun z hz => (hgρ z hz).trans <| by
    rw [← le_div_iff₀' three_pos]
    exact min_le_left _ _
  have h4 : heightWeight u 0 = 1 := funext fun z => by simp [heightWeight]
  obtain ⟨c, g', κ, χ, hg', -, hθg, hχ⟩ := h13 _ (by simpa [h4, Pi.smul_def] using h3)
  have h5 : motion α J u f Fin.elim0 g' κ = frameSection α J u f g' () := funext fun z => by
    simp [motion]
  rw [h5] at hχ
  have h6 (z : u.Domain) (hz : z ∈ u.interior) : ‖g' z‖ ≤ δ := by
    simpa [h4] using hg'.norm_le z (hui ▸ hz)
  have h7 (η : u.Domain → ℝ × Space) (t : ℝ) : T1Space ((moved E u η).shift t).Domain :=
    inferInstanceAs (T1Space u.Domain)
  have h8 (η : u.Domain → ℝ × Space) : T1Space (moved E u η).Domain :=
    inferInstanceAs (T1Space u.Domain)
  have h9 : IsCarried (moved E u (frameSection α J u f g' ())) ((v n).shift c) (φ ∘ χ) :=
    IsCarried.trans (v := (moved E u (frameSection α J u f g ())).shift c) hχ
      ((contMDiff_raise c).comp_contMDiffOn h3.contMDiffOn) (hφ.shift c)
  refine ⟨c, g', φ ∘ χ, hui ▸ hg'.contMDiffOn, fun z hz => ?_, hθg,
    hb g' (hui ▸ hg'.contMDiffOn) (fun z hz => (h6 z hz).trans (min_le_left _ _)) (α' n) (X' n)
      ((v n).shift c) _ ((h.isTamedCurve n).shift c) h9, h9⟩
  have h10 : δ * (|C₀| + 1) ≤ r := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have h11 := hC₀ _ _ hg' z (hui ▸ hz)
  rw [h4, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h11
  calc ‖fieldJet Y g' z‖ ≤ jetSize Y g' z := max_le
        (by rw [jetSize, add_assoc]; exact le_add_of_nonneg_right (by positivity))
        (max_le (by rw [jetSize, add_right_comm]; exact le_add_of_nonneg_left (by positivity))
          (le_add_of_nonneg_left (by positivity)))
    _ ≤ C₀ * δ := h11
    _ ≤ r := by nlinarith [le_abs_self C₀]

end EmbeddedContact
