/-
Transport between operators on a punctured surface that are switched in two ways.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.FarSigns

/-!
# Transport between switched operators

Two functions with the same constants near the punctures deform an operator to two others.  Along
the segment between them framings are carried to each other with the product of their signs.

## Main result

* `FarFloer.Taubes.transportSign_deformed`
-/

universe u

open Complex EmbeddedContact Filter Set Topology
open FurtherProofs.InstantonKnot
open SingularInstanton (Border TransportSign)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

/-- A function on a surface is determined by its values off the punctures. -/
theorem eq_zero_of_surfaceForms {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
    {f : v.Domain → ℂ} (hf : f ∈ surfaceSpace v σ) (h : ∀ q ∈ surfaceForms v, q f = 0) : f = 0 := by
  funext z
  by_cases hz : z ∈ v.punctures
  · exact hf.1 z hz
  · exact Complex.ext (h _ ⟨z, hz, reCLM, rfl⟩) (h _ ⟨z, hz, imCLM, rfl⟩)

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {G c b₀ b₁ : v.Domain → ℝ} {r δ : ℝ} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) (hG : IsHeight v σ (fun _ => -r) G)
  (hr : 0 < r) (hrδ : r < δ) (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A p t - c • .id ℝ ℂ) ∧
    IsNondegeneratePotential fun t => complexPart (A p t) - c • .id ℝ ℂ)
include hT hA

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] hT hA in
/-- Functions on the segment between two switches are switches. -/
theorem IsSwitch.segment (h₀ : IsSwitch v c b₀) (h₁ : IsSwitch v c b₁) (t : ℝ) :
    IsSwitch v c fun z => (1 - t) * b₀ z + t * b₁ z :=
  ⟨(contMDiffOn_const.mul h₀.contMDiffOn).add (contMDiffOn_const.mul h₁.contMDiffOn), fun p hp => by
    filter_upwards [h₀.eventually_eq p hp, h₁.eventually_eq p hp] with z h h'
    rw [h, h']
    ring⟩

omit [IsManifold 𝓘(ℂ) ω v.Domain] hA in
/-- Deformed potentials depend continuously on the place on a segment. -/
theorem eventually_norm_segment_sub_le (h₀ : IsSwitch v c b₀)
    (h₁ : IsSwitch v c b₁) {I : Set ℝ} (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝[I] t₀, ∀ z,
      ‖partlyComplex ((1 - t) * b₀ z + t * b₁ z) (T z) -
        partlyComplex ((1 - t₀) * b₀ z + t₀ * b₁ z) (T z)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := (hT.partlyComplex h₀.contMDiffOn h₀.eventually_eq).exists_norm_le
  obtain ⟨C', hC'⟩ := (hT.partlyComplex h₁.contMDiffOn h₁.eventually_eq).exists_norm_le
  have h2 : Tendsto (fun t => |t - t₀| * (C' + C)) (𝓝[I] t₀) (𝓝 0) := by
    have h := ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto
      (f := fun t => |t - t₀| * (C' + C)) t₀
    simpa using h.mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually_le_const hε] with t ht z
  have h3 : partlyComplex ((1 - t) * b₀ z + t * b₁ z) (T z) -
      partlyComplex ((1 - t₀) * b₀ z + t₀ * b₁ z) (T z) =
        (t - t₀) • (partlyComplex (b₁ z) (T z) - partlyComplex (b₀ z) (T z)) := by
    simp only [partlyComplex]
    module
  rw [h3, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC' z) (hC z)))
    (abs_nonneg _)).trans ht

/-- **Transport between switched operators** multiplies the signs. -/
theorem transportSign_deformed (hc : ∀ p ∈ v.punctures, c p = 0 ∨ c p = 1) (h₀ : IsSwitch v c b₀)
    (h₁ : IsSwitch v c b₁) {ν : BorderFunction (testSpace hX).fields (testSpace hX).values}
    (hν : Orients (deformedOperators T c hX hG) ν) {f₀ f₁ : Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hf₀ : ∀ k, (fun u => f₀.Q u k) ∈ surfaceForms v)
    (hf₁ : ∀ k, (fun u => f₁.Q u k) ∈ surfaceForms v) {a₀ a₁ : ℤ}
    (hs₀ : (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
      (weightedPotential hX hG fun z => partlyComplex (b₀ z) (T z))) ν f₀ a₀)
    (hs₁ : (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
      (weightedPotential hX hG fun z => partlyComplex (b₁ z) (T z))) ν f₁ a₁) :
    TransportSign (fun t => surfaceOperator v X fun z =>
        partlyComplex ((1 - t) * b₀ z + t * b₁ z) (T z)) (surfaceSpace v σ) (surfaceSpace v σ)
      (surfaceForms v) f₀ f₁ (a₀ * a₁) := by
  have hTt (t : ℝ) := hT.partlyComplex (h₀.segment h₁ t).contMDiffOn (h₀.segment h₁ t).eventually_eq
  have hct (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (ε : ℝ) :=
    eventually_norm_segment_sub_le hT h₀ h₁ (I := Icc 0 1) t (ε := ε)
  have hAt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ v.punctures, ∀ c' ∈ Ioc 0 δ,
      IsNondegeneratePotential fun y => partlyComplex (c p) (A p y) - c' • .id ℝ ℂ :=
    fun _ _ p hp c' hc' => isNondegenerate_partlyComplex hA hp hc' (hc p hp)
  have hF := realisesFamily_surfaceOperator hX (fun t _ => hTt t) hct hAt hG hr hrδ
  have h𝒟 := isOperatorClass_deformedOperators hX hG hT ⟨b₀, h₀⟩ fun p hp =>
    isNondegenerate_partlyComplex hA hp ⟨hr, hrδ.le⟩ (hc p hp)
  have h4 := (hF.transportSign_iff_of_hasSign h𝒟 hν (fun t _ => ⟨_, h₀.segment h₁ t, rfl⟩)
    (fun u hu => eq_zero_of_surfaceForms hu.1) hf₀ hf₁ (s₁ := a₀) (s₂ := a₁) (by simpa using hs₀)
      (by simpa using hs₁)).2 rfl
  obtain ⟨V, W, L, hV, hW⟩ := exists_realisesScale_surfaceOperator hX (fun t _ => hTt t) hct hAt
    (hr.trans hrδ)
  rw [← hV] at h4
  refine hW.transportSign (n := 0) ?_ ?_ h4 <;> rw [hV]
  · simpa using hs₀.isFraming (realises_deformed hX hG hr hrδ hT hA h₀ hc).1 hf₀ hF.isLinearMap_form
  · simpa using hs₁.isFraming (realises_deformed hX hG hr hrδ hT hA h₁ hc).1 hf₁ hF.isLinearMap_form

end FarFloer.Taubes
