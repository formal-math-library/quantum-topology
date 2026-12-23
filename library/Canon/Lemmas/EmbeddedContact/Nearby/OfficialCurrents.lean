/-
Official currents near a current of index one are graphs over its curve.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Components
import Canon.Lemmas.EmbeddedContact.Nearby.ComponentLimit
import Canon.Lemmas.EmbeddedContact.Nearby.ConstantSequence
import Canon.Lemmas.EmbeddedContact.Nearby.NearCurves
import Canon.Lemmas.EmbeddedContact.Nearby.OneCurve

/-!
# Currents near a current of index one

Let currents of index one for a regular structure tend to another one, which is a curve and some
cylinders over closed orbits. Then for late members the curve is a translate of a graph over the
curve of the limit, and the cylinders are the same.

## Main result

* `EmbeddedContact.IsBrokenLimit.eventually_exists_isCarried`
-/

open Complex EmbeddedContact.Ends Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M} {E : TangentBundle (𝓡 3) M → M} {τ : u.Domain → ℤˣ}
  {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ} {T : u.Domain → ℂ →L[ℝ] ℂ}
  {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

set_option maxHeartbeats 1000000 in
/-- **Currents near a current of index one** are graphs over its curve, with the same cylinders. -/
theorem IsBrokenLimit.eventually_exists_isCarried (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hE : IsLocalAddition E) {p m : Set M →₀ ℕ}
    (hp : IsAdmissibleOrbitSet α p) (hm : IsAdmissibleOrbitSet α m)
    {𝒞 : ℕ → Set (ℝ × M) →₀ ℕ} {w : (n : ℕ) → ↥(𝒞 n).support → Parametrisation M}
    (hw : ∀ n, Parametrises α J p m (𝒞 n) (w n)) {c : ℕ → (ℂ → ℝ × M) → ℤ}
    (hI : ∀ n, HasECHIndex α J p m (𝒞 n) 1) {𝒟 : Set (ℝ × M) →₀ ℕ} (h𝒟 : HasECHIndex α J p m 𝒟 1)
    {a : ℕ → ℝ} (h : IsBrokenLimit α (complexStructure α J) (fun n => ⋃ k, (w n k).image) c
      (fun n (_ : Fin 1) => a n) (fun _ => 𝒟) ![m, p])
    (hu : IsFramedCurve α J u τ l f Y T A) (hc : ¬ IsOrbitCylinder α u) (hu𝒟 : 𝒟 u.image ≠ 0)
    {z₀ : u.Domain} {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' u.interior)
    (hθu : chartPairing z₀ θ (fun z => normalQuotient α J u f z (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ q, 𝒟 = .single u.image 1 + cylinderCurrent q ∧ ∀ᶠ n in atTop, ∃ (v : Parametrisation M)
      (s : ℝ) (g : u.Domain → ℂ) (φ : u.Domain → v.Domain), v.IsCurve α J ∧
        𝒞 n = .single v.image 1 + cylinderCurrent q ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior ∧ (∀ z ∈ u.interior, ‖fieldJet Y g z‖ ≤ r) ∧
        chartPairing z₀ θ g = 0 ∧ BijOn φ u.interior v.interior ∧
        IsCarried (moved E u (frameSection α J u f g ())) (v.shift s) φ := by
  have hJ := h𝒟.1
  obtain ⟨q, rfl⟩ := h𝒟.exists_eq_single_add hα hn he hreg hc hu𝒟
  obtain ⟨P₀, N₀, hPN₀⟩ :=
    Parametrisation.exists_hasEnds (α := α) (u := u) hu.isCurve.2.2.2.2.2.2.1
  obtain ⟨-, hq, hd, hp₀, hm₀⟩ := h𝒟.eq_add hα hn he hreg hu.isCurve hc hPN₀
  refine ⟨q, rfl, ?_⟩
  by_contra hnot
  obtain ⟨χ, hχ, hnot⟩ := extraction_of_frequently_atTop (not_eventually.1 hnot)
  choose v P N q₁ hv hv0 hPN hinj himm hq₁ hd₁ h𝒞 hp₁ hm₁ using
    fun n => (hI (χ n)).exists_eq_add hα hn he hreg
  have hX := isTamedStructure_complexStructure hα hJ
  have hact {v : Parametrisation M} {P N : Set M →₀ ℕ} (hv : v.IsCurve α J)
      (hv0 : ¬ IsOrbitCylinder α v) (hPN : v.HasEnds α P N) : action α N < action α P :=
    have h1 := (hv.isTamedCurve hα hJ).action_le_of_hasEnds hα hX hPN
    h1.1.lt_of_ne fun h2 => hv0 (h1.2 h2)
  have hPp (n : ℕ) : action α (P n) ≤ action α p := by
    rw [hp₁ n, action_add]
    exact le_add_of_nonneg_right action_nonneg
  -- the ends are constant for a subsequence
  have hF := finite_setOf_action_le hα hn (action α p)
  obtain ⟨χ₂, hχ₂, ⟨P₁, N₁⟩, -, hPN₁⟩ := exists_strictMono_forall_eq (hF.prod hF)
    (f := fun n => (P n, N n)) fun n => ⟨⟨(hPN n).isOrbitSet.1, hPp n⟩, (hPN n).isOrbitSet.2,
      (hact (hv n) (hv0 n) (hPN n)).le.trans (hPp n)⟩
  simp only [Prod.mk.injEq] at hPN₁
  have hlt : action α N₁ < action α P₁ := by
    have h1 := hact (hv _) (hv0 _) (hPN (χ₂ 0))
    rwa [(hPN₁ 0).1, (hPN₁ 0).2] at h1
  have hp' (n : ℕ) : p = P₁ + q₁ (χ₂ n) := (hPN₁ n).1 ▸ hp₁ _
  have hm' (n : ℕ) : m = N₁ + q₁ (χ₂ n) := (hPN₁ n).2 ▸ hm₁ _
  have hq₁' (n : ℕ) : q₁ (χ₂ n) = q₁ (χ₂ 0) := add_left_cancel ((hp' n).symm.trans (hp' 0))
  -- the limit of the curves
  obtain ⟨hs, hC⟩ := isNearSequence_const hα hn hJ (action α p + 1)
  have h1 := h.comp (hχ.comp hχ₂)
  obtain ⟨χ₃, 𝒟', hχ₃, h𝒟', ht⟩ := hs.exists_tendstoCurrent hα hn hJ he (a := a ∘ χ ∘ χ₂) h1
    (v := v ∘ χ₂) (P := P₁) (N := N₁) (fun n => ⟨(hv _).isTamedCurve hα hJ,
      (hPN₁ n).1 ▸ (hPN₁ n).2 ▸ hPN _, by
        have h2 : (v (χ₂ n)).image ∈ (𝒞 (χ (χ₂ n))).support := by simp [h𝒞]
        exact ((hw _).image_eq ⟨_, h2⟩).symm.subset.trans
          (subset_iUnion (fun k => (w (χ (χ₂ n)) k).image) _)⟩)
    (fun h1 => (h1 ▸ hlt).false) ((hPN₁ 0).1 ▸ (hPN _).isOrbitSet.1)
    (((hPN₁ 0).1 ▸ hPp _).trans_lt (lt_add_one _))
  obtain ⟨q', h2, hP₁, hN₁⟩ := ht.exists_eq_single_add hα hJ hu.isCurve hc hPN₀ hq h𝒟'
  -- it loses as much action as the whole current
  have h3 : action α P₀ - action α N₀ = action α P₁ - action α N₁ := by
    have h3 := congrArg (action α) (hp₀.symm.trans (hp' 0))
    have h4 := congrArg (action α) (hm₀.symm.trans (hm' 0))
    rw [action_add, action_add] at h3 h4
    linarith
  have h4 : 𝒟' u.image = 1 := by
    have h4 := hact hu.isCurve hc hPN₀
    rw [hP₁, hN₁, action_add, action_add, action_nsmul, action_nsmul] at h3
    have h5 : ((𝒟' u.image : ℝ) - 1) * (action α P₀ - action α N₀) = 0 := by linarith
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (sub_pos.2 h4).ne')
  rw [h4, one_smul] at hP₁ hN₁
  rw [h4] at h2
  have h5 : q = q' + q₁ (χ₂ 0) := by
    have h5 := hp₀.symm.trans (hp' 0)
    rw [hP₁, add_assoc] at h5
    exact add_left_cancel h5
  have h6 : 𝒟' + cylinderCurrent (q₁ (χ₂ 0)) = .single u.image 1 + cylinderCurrent q := by
    rw [h2, h5, add_assoc, cylinderCurrent, cylinderCurrent, cylinderCurrent, Finsupp.mapDomain_add]
  have h7 (C : Set M) (hC' : C ∈ (P₁ + N₁).support) :
      HasCharts α J ((fun _ => α) ∘ χ₃) ((fun _ => complexStructure α J) ∘ χ₃) C := by
    classical
    have h7 := (ht.hasEnds 0).isOrbitSet
    exact (hC C ((Finset.mem_union.1 (Finsupp.support_add hC')).elim (h7.1 C) (h7.2 C))).comp hχ₃
  obtain ⟨u', -, -, h8⟩ := ht.exists_eq_single hα hn he hreg (hs.comp hχ₃)
    (q := q₁ (χ₂ 0)) (by rwa [h6, ← hp' 0, ← hm' 0]) (hp' 0 ▸ hp) (hm' 0 ▸ hm) h7
  have h9 : u'.image = u.image := by
    by_contra h9
    rw [h8, Finsupp.single_eq_of_ne (Ne.symm h9)] at h4
    exact zero_ne_one h4
  rw [h9] at h8
  obtain rfl : q' = 0 := cylinderCurrent_injective <|
    (add_left_cancel ((h2.symm.trans h8).trans (add_zero _).symm)).trans (by simp [cylinderCurrent])
  rw [zero_add] at h5
  subst h5
  obtain ⟨n, s, g, φ, hg, hg', hgθ, hφ, hφ'⟩ := (TendstoCurrent.eventually_exists_isCarried hα hn
    he hreg (hs.comp hχ₃) hE hu hc (P := P₁) (N := N₁) (by rwa [← hp' 0, ← hm' 0]) (h8 ▸ ht)
    h7 hθ hθc hθs hθu hr).exists
  refine hnot (χ₂ (χ₃ n)) ⟨v (χ₂ (χ₃ n)), -a (χ (χ₂ (χ₃ n))) + s, g, φ, hv _, ?_, hg, hg', hgθ,
    hφ, ?_⟩
  · rw [h𝒞, hq₁']
  · refine ⟨hφ'.mapsTo, hφ'.contMDiffAt, fun z hz => Eq.trans ?_ (hφ'.map_apply z hz)⟩
    exact Prod.ext (by simp [Parametrisation.shift, add_assoc]) rfl

end EmbeddedContact
