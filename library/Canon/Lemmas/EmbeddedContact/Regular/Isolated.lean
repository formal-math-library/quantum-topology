/-
Holomorphic currents of index one near a given one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.OfficialCurrents
import Canon.Lemmas.EmbeddedContact.Nearby.OfficialSolution
import Canon.Lemmas.EmbeddedContact.Regular.RegularTerm
import Canon.Lemmas.FloerApplications.Taubes.Regularity.LocalAddition

/-!
# Currents of index one are isolated

For a regular almost complex structure the holomorphic currents of index one are isolated, up to
translation: a sequence that tends to such a current consists of its translates.

## Main results

* `EmbeddedContact.IsRegularStructure.eventually_eq_translate`
-/

open FarFloer.Taubes Filter Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

set_option maxHeartbeats 4000000 in
/-- **Currents of index one are isolated** up to translation. -/
theorem IsRegularStructure.eventually_eq_translate (h : IsRegularStructure α J)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {p m : Set M →₀ ℕ}
    (hp : IsAdmissibleOrbitSet α p) (hm : IsAdmissibleOrbitSet α m)
    {𝒞 : ℕ → Set (ℝ × M) →₀ ℕ} {u : (n : ℕ) → ↥(𝒞 n).support → Parametrisation M}
    (hu : ∀ n, Parametrises α J p m (𝒞 n) (u n)) {c : ℕ → (ℂ → ℝ × M) → ℤ}
    (hI : ∀ n, HasECHIndex α J p m (𝒞 n) 1) {𝒟 : Set (ℝ × M) →₀ ℕ} (h𝒟 : HasECHIndex α J p m 𝒟 1)
    {a : ℕ → ℝ} (hlim : IsBrokenLimit α (complexStructure α J) (fun n => ⋃ k, (u n k).image) c
      (fun n (_ : Fin 1) => a n) (fun _ => 𝒟) ![m, p]) :
    ∀ᶠ n in atTop, ∃ s, 𝒞 n = translate s 𝒟 := by
  have hJ := h.isCompatibleStructure
  by_contra hG
  obtain ⟨v, hv, hc, hv𝒟, hI1, -, himm, -⟩ := (h𝒟.nonneg_and_eq_one hα hn he h.one_le).2.2 rfl
  have := hv.1
  have := hv.2.1
  have := hv.2.2.2.1
  obtain ⟨σ, l, f, Y, T, A, hF, z₀, θ, θ', ⟨hθ, hθc, hθs, hθv⟩, hθ', hθs', hθi, hR⟩ :=
    IsRegularStructure.exists_isRegularTerm hα hn h hv hc
      (fun z hz => injective_curveDeriv (J := ⟨J, hJ⟩) hα (hv.2.2.2.2.2.1 z hz) (himm z hz)) hI1
  obtain ⟨E, hE⟩ := exists_isLocalAddition (M := M)
  obtain ⟨r₀, hr₀, h1⟩ := exists_forall_isOnlySolution_zero hα hn hJ hE hF hθ' hθs' hR one_pos
    one_pos
  obtain ⟨r₁, hr₁, h2⟩ := exists_hasComplexPlanes_iff hα hn hJ hE hF
  obtain ⟨r₂, hr₂, h3⟩ := exists_forall_injective_curveDeriv hα hn hJ hE hF
  obtain ⟨r, hr, hrr₀, hrr₁, hrr₂⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ r₁ ∧ r ≤ r₂ :=
    ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨q, h𝒟q, h4⟩ := hlim.eventually_exists_isCarried (M := M) hα hn he h.one_le hE hp hm hu hI
    h𝒟 hF hc (by rw [hv𝒟]; exact one_ne_zero) hθ hθc hθs hθv (half_pos hr)
  refine hG ?_
  filter_upwards [h4] with n ⟨w, s, g, φ, hw, h𝒞, hg, hgr, hgθ, hφ, hφ'⟩
  have h5 (z) (hz : z ∈ v.interior) : ‖g z‖ < r :=
    (le_max_left _ _).trans_lt ((hgr z hz).trans_lt (half_lt_self hr))
  have h6 : HasComplexPlanes (complexStructure α J) (moved E v (frameSection α J v f g ())) := by
    have : T1Space (moved E v (frameSection α J v f g ())).Domain :=
      inferInstanceAs (T1Space v.Domain)
    exact fun z hz => hφ'.exists_eq_curveDeriv hα hJ (hw.shift s) ⟨hz, h3 g hg (fun z hz =>
      (h5 z hz).trans_le hrr₂) z hz⟩
  have h7 := (h1 (r / 2) ⟨half_pos hr, (half_lt_self hr).trans_le hrr₀⟩).1
  have h8 := h7.eq_of_isTermSolution g ⟨hg, (h2 _
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure.apply_apply g hg fun z hz =>
      (h5 z hz).trans_le hrr₁).1 h6⟩ hgr
    ((hθi g hg.continuousOn).trans hgθ)
  have h9 (z) (hz : z ∈ v.interior) : (w.shift s).map (φ z) = v.map z := by
    have h9 : frameSection α J v f g () z = 0 :=
      (congrArg (complexLine α J (v.map z).2 (f z)) (h8 z hz)).trans (map_zero _)
    refine (hφ'.map_apply z hz).trans (Prod.ext ?_ ?_)
    · exact (congrArg (fun a : ℝ × Space => (v.map z).1 + a.1) h9).trans (add_zero _)
    · exact (congrArg (fun a : ℝ × Space => E ⟨(v.map z).2, a.2⟩) h9).trans (hE.apply_zero _)
  have h10 : (w.shift s).image = v.image := by
    refine Eq.trans ?_ (image_congr h9)
    exact (congrArg _ hφ.image_eq.symm).trans (image_image _ _ _)
  refine ⟨-s, ?_⟩
  rw [h𝒞, h𝒟q, translate, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← translate,
    translate_cylinderCurrent, ← h10, image_shift, image_image]
  simp

end EmbeddedContact
