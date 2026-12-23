/-
Curves of a thin change of a contact form near given ones.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.EmbeddedContact.Nearby.NearCurves
import Canon.Lemmas.EmbeddedContact.Nearby.OneComponent
import Canon.Lemmas.EmbeddedContact.Nearby.OneCurve
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.Nearby.ThinSequence

/-!
# Curves of a thin change

Let the curves of a compatible structure have positive index, but for the cylinders over closed
orbits. After a thin change of the contact form and of the structure a current of index at most one
consists of one curve and of cylinders over closed orbits. Up to translation this curve is the graph
of a small function over one of the given curves, if these are all curves of index one.

## Main result

* `EmbeddedContact.exists_forall_isCarried`
-/

open Complex EmbeddedContact.Ends EmbeddedContact.Flat Filter Function Manifold3 Set Topology
open FarFloer.Taubes
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {E : TangentBundle (𝓡 3) M → M} {L : ℝ} {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}
  {H : ι → ℝ × ℂ → ℝ} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ} {r C : ℝ}
  (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
  (hΨγ : ∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L)
  (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0))
  (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
  (hB : ∀ i, ContDiff ℝ ∞ (B i) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t))
  (hB0 : ∀ i t, B i (0, t) = hessian (H i) t) (hr : 0 < r)
  (hG : ∀ i, HasNormalDiscs (tubeStructure (complexStructure α J) (Ψ i)) (T i) r C (G i))

include hα hJ hΨ hΨγ hL hd hB hB0 hr hG

set_option maxHeartbeats 1000000 in
/-- **The curves of a thin change** near the given ones. -/
theorem exists_forall_isCarried (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hE : IsLocalAddition E) {κ : Type*}
    {u : κ → Parametrisation M} {σ : ∀ i, (u i).Domain → ℤˣ} {l : ∀ i, (u i).Domain → ℤ}
    {f : ∀ i, (u i).Domain → ℝ × Space} {Y : ∀ i, (u i).Domain → ℂ}
    {S : ∀ i, (u i).Domain → ℂ →L[ℝ] ℂ} {A : ∀ i, (u i).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hu : ∀ i, IsFramedCurve α J (u i) (σ i) (l i) (f i) (Y i) (S i) (A i))
    {z₀ : ∀ i, (u i).Domain} {θ : κ → ℂ → ℂ}
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧
      tsupport (θ i) ⊆ (chartAt ℂ (z₀ i)).target ∩ (chartAt ℂ (z₀ i)).symm ⁻¹' (u i).interior ∧
      chartPairing (z₀ i) (θ i) (fun z => normalQuotient α J (u i) (f i) z (1, 0)) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {p m : Set M →₀ ℕ} (hp : IsAdmissibleOrbitSet α p)
    (hm : IsAdmissibleOrbitSet α m) (hpL : action α p < L)
    (hall : ∀ (𝒟 : Set (ℝ × M) →₀ ℕ) (v : Parametrisation M), HasECHIndex α J p m 𝒟 1 →
      v.IsCurve α J → ¬ IsOrbitCylinder α v → 𝒟 v.image ≠ 0 →
        ∃ i c, v.image = ((u i).shift c).image) : ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀,
      ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space),
      IsThinChange o α J L T Ψ B G r C δ α' X' → ∀ (𝒞 : Set (ℝ × M) →₀ ℕ) (k : ℤ), k ≤ 1 →
      HasTamedIndex α J α' X' p m 𝒞 k → p = m ∧ 𝒞 = cylinderCurrent p ∨
        ∃ (i : κ) (q : Set M →₀ ℕ) (v : Parametrisation M) (c : ℝ) (g : (u i).Domain → ℂ)
          (φ : (u i).Domain → v.Domain), v.IsTamedCurve α' X' ∧
          𝒞 = .single v.image 1 + cylinderCurrent q ∧
          HasECHIndex α J p m (.single (u i).image 1 + cylinderCurrent q) 1 ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (u i).interior ∧
          (∀ z ∈ (u i).interior, ‖fieldJet (Y i) g z‖ ≤ ε) ∧ chartPairing (z₀ i) (θ i) g = 0 ∧
          BijOn φ (u i).interior v.interior ∧
          IsCarried (moved E (u i) (frameSection α J (u i) (f i) g ())) (v.shift c) φ := by
  refine exists_forall_of_forall_seq fun δ hδ0 hδ => ?_
  by_contra hc
  simp only [not_exists, not_forall] at hc
  choose α' X' h 𝒞 k hk hI hnot using hc
  have hT (n : ℕ) := (hI n).isTamedCurrent
  by_cases h0 : p = m
  · exact hnot 0 (Or.inl ⟨h0, (hT 0).eq_cylinderCurrent (h 0).isContactForm (h 0).isTamedStructure
      (congrArg _ h0.symm)⟩)
  -- a near sequence with charts, a limit of the curves
  obtain ⟨n₀, hs, hC⟩ := IsThinChange.isNearSequence hα hJ hΨ hΨγ hd hB hB0 hr hG hδ0 hδ h
  obtain ⟨χ, v, a, P, N, q, 𝒟, hχ, rfl, rfl, h𝒞, h𝒟, ht⟩ :=
    hs.exists_tendstoCurrent_of_hasTamedIndex hα hn hJ he hreg h0 hpL (fun n => hk (n + n₀))
      fun n => hI (n + n₀)
  have hNL : action α (N + q) < L := by
    have h1 := isOrbitSet_and_action_eq (h 0).isReebOrbit_iff hp.1 hpL
    have h2 := (hT 0).action_le (h 0).isContactForm (h 0).isTamedStructure
    have h3 := isOrbitSet_and_action_eq (fun γ T' hT' => ((h 0).isReebOrbit_iff γ T' hT').symm)
      (hT 0).isOrbitSet.2 (h2.trans_lt (h1.2.trans_lt hpL))
    exact (h3.2.trans_le (h2.trans_eq h1.2)).trans_lt hpL
  have hC' (C) (hCPN : C ∈ (P + N).support) : HasCharts α J
      ((fun n => α' (n + n₀)) ∘ χ) ((fun n => X' (n + n₀)) ∘ χ) C := by
    have h1 {Q : Set M →₀ ℕ} (hQ : IsOrbitSet α Q) (hQL : action α Q < L) (hCQ : Q C ≠ 0) :
        ∃ i, C = range fun t => Ψ i (t, 0) := by
      obtain ⟨γ, T', hγ, rfl⟩ := hQ C (Finsupp.mem_support_iff.2 hCQ)
      exact hL γ T' hγ (lt_of_le_of_lt ((sInf_period_eq hα hγ).symm.trans_le
        (sInf_period_le_action (Finsupp.mem_support_iff.2 hCQ))) hQL)
    have h2 : P C ≠ 0 ∨ N C ≠ 0 := by
      by_contra! h2
      simp [h2] at hCPN
    obtain ⟨i, rfl⟩ := h2.elim (fun h2 => h1 hp.1 hpL (by simp [h2]))
      fun h2 => h1 hm.1 hNL (by simp [h2])
    exact (hC i).comp hχ
  obtain ⟨w, hw, hw0, rfl⟩ := ht.exists_eq_single hα hn he hreg (hs.comp hχ) h𝒟 hp hm hC'
  obtain ⟨i, c, hic⟩ := hall _ w h𝒟 hw hw0 (by simp)
  -- move the curves so that they tend to a given one
  have h1 : translate (-c) (.single w.image 1) = .single (u i).image 1 := by
    rw [translate, Finsupp.mapDomain_single, hic, image_shift, image_image]
    simp
  have h2 := h𝒟.translate (-c)
  rw [translate, Finsupp.mapDomain_add, ← translate, ← translate, h1,
    translate_cylinderCurrent] at h2
  have h3 : ¬IsOrbitCylinder α (u i) := by
    rintro ⟨C, hC, h3⟩
    refine hw0 ⟨C, hC, ?_⟩
    rw [hic, image_shift, h3]
    ext p
    refine (mem_image_raise_iff (s := c)).trans ?_
    simp [raise]
  obtain ⟨n, c', g, φ', hg, hg', hgθ, hφ', hφ''⟩ := (TendstoCurrent.eventually_exists_isCarried hα
    hn he hreg (hs.comp hχ) hE (hu i) h3 h2 (h1 ▸ ht.shift hα (-c)) hC' (hθ i).1 (hθ i).2.1
    (hθ i).2.2.1 (hθ i).2.2.2 hε).exists
  refine hnot (χ n + n₀) (Or.inr ⟨i, q, v n, a n + -c + c', g, φ', ?_, h𝒞 n, h2, hg, hg', hgθ,
    hφ', ?_⟩)
  · have h4 := (ht.isTamedCurve n).shift (-a n)
    rwa [Parametrisation.shift_shift, add_neg_cancel, Parametrisation.shift_zero] at h4
  · refine ⟨hφ''.mapsTo, hφ''.contMDiffAt, fun z hz => Eq.trans ?_ (hφ''.map_apply z hz)⟩
    exact Prod.ext (by simp only [Parametrisation.shift, add_assoc]) rfl

end EmbeddedContact
