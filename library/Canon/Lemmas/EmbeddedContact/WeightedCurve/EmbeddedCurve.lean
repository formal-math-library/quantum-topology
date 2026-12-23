/-
Curves that tend to an embedded holomorphic curve meet the discs across it once.
-/
import Canon.Lemmas.EmbeddedContact.Local.Image
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DoublePoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularConvergence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SimplePoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Embedded curves with multiplicity one

Near its points an embedded holomorphic curve has one branch. Curves that tend to it, with
multiplicity one, meet each disc across it once.

## Main results

* `EmbeddedContact.TendstoCurve.eventually_eq_one`
-/

open Filter Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

/-- Near a point an embedded holomorphic curve has one branch. -/
theorem Parametrisation.IsTamedCurve.eventually_forall_mem (hu : u.IsTamedCurve α X)
    (hi : InjOn u.map u.interior) {z : u.Domain} (hz : z ∈ u.interior) {O : Set u.Domain}
    (hO : O ∈ 𝓝 z) : ∀ᶠ q in 𝓝 (u.map z), ∀ z' ∈ u.interior, u.map z' = q → z' ∈ O := by
  obtain ⟨hcp, hT2, -, -, hs, -⟩ := id hu
  exact Parametrisation.eventually_forall_mem hs.continuousOn
    (fun p hp => (hu.tendsto_abs_atTop hp).mono_left (nhdsWithin_le_iff.2
      (nhdsNE_le_cofinite p u.punctures.finite_toSet.compl_mem_cofinite)))
    fun z' hz' h => hi hz' hz h ▸ hO

/-- A disc across an embedded curve meets curves that tend to it once. -/
theorem TendstoCurve.eventually_eq_one (hu : u.IsTamedCurve α X) (hi : InjOn u.map u.interior)
    {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}
    (h : TendstoCurve α X univ Z c a (currentWeight (.single u.image 1))) {z : u.Domain}
    (hz : z ∈ u.interior) {D : ℂ → ℝ × M} (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D)
    (hD0 : D 0 = u.map z) (hDu : ∀ x, ‖x‖ ≤ 1 → D x ∈ u.image → x = 0)
    (hs : intersectionSign α D u.map 0 z = 1) :
    ∀ᶠ n in atTop, c n (fun x => raise (a n) (D x)) = 1 := by
  have hm (p : ℝ × M) : currentWeight (.single u.image 1) p ≠ 0 ↔ p ∈ u.image := by
    simp [currentWeight_ne_zero_iff]
  have hu0 : u.map z ∈ u.image := mem_image_of_mem u.map hz
  obtain ⟨φ, hφ, hφ0, h1, h2, -⟩ := hu.exists_disc hz
  have h3 : intersectionSign α φ D 0 0 = 1 := by
    rw [intersectionSign_comm (hφ0.trans hD0.symm), h2, hs]
  have h4 := h.eventually_eq φ D hφ hD (mapsTo_univ _ _) (hD0.trans hφ0.symm) (fun U hU => ?_)
    (fun x hx => ⟨fun h4 => hDu x (mem_closedBall_zero_iff.1 hx) ((hm _).1 h4), ?_⟩) (by simp [h3])
  · rwa [h3, hφ0, currentWeight_single hu0, one_mul, Nat.cast_one] at h4
  · rw [hφ0]
    filter_upwards [hu.eventually_forall_mem hi hz (h1 U hU)] with q hq hqm
    obtain ⟨z', hz', rfl⟩ := (hm q).1 hqm
    rw [currentWeight_single ((hm _).1 hqm), currentWeight_single hu0]
    exact ⟨rfl, hq z' hz' rfl⟩
  · rintro rfl
    rwa [hm, hD0]

end EmbeddedContact
