/-
Maps and functions that keep their signs.
-/
import Canon.Bridge.Proofs.Manifold.ConnectedSumPush
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Maps and functions that keep their signs

A diffeomorphism of a connected manifold that fixes a neighbourhood preserves orientation, and a
continuous function on the interval that vanishes everywhere or nowhere keeps its sign.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A diffeomorphism of a connected manifold that fixes a neighbourhood preserves orientation. -/
theorem preserves_of_eventually_eq_id [PreconnectedSpace N] (o : Manifold.Orientation (𝓡 3) N)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) {x₀ : N} (he : ∀ᶠ x in 𝓝 x₀, e x = x) : o.Preserves o e := by
  have hb : ∀ x, Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin 3))
        (E' := EuclideanSpace ℝ (Fin 3)) (o.toFun x) (o.toFun (e x)) (mfderiv (𝓡 3) (𝓡 3) e x) ∨
      Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin 3))
        (E' := EuclideanSpace ℝ (Fin 3)) (o.toFun x) (-o.toFun (e x))
        (mfderiv (𝓡 3) (𝓡 3) e x) := fun x =>
    Manifold.carriesOrientation_or_neg _ _
      (bijective_differential (e.isLocalDiffeomorph x) (by simp))
  have hopen : ∀ o' : Manifold.Orientation (𝓡 3) N, IsOpen {x | o.PreservesAt o' e x} := fun o' =>
    isOpen_iff_mem_nhds.2 fun x hx => Manifold.Orientation.eventually_carriesOrientation_mfderiv
      ((e.contMDiff x).of_le (by simp)) hx
  have hclosed : IsClosed {x | o.PreservesAt o e x} := by
    rw [← isOpen_compl_iff, show {x | o.PreservesAt o e x}ᶜ = {x | o.PreservesAt (-o) e x} from
      Set.ext fun x => ⟨fun hx => (hb x).resolve_left hx, fun hx hx' =>
        Manifold.CarriesOrientation.not_neg
          (Manifold.Orientation.preservesAt_iff_carriesOrientation.1 hx')
          (Manifold.Orientation.preservesAt_iff_carriesOrientation.1 hx)⟩]
    exact hopen (-o)
  exact fun x => (IsClopen.eq_univ ⟨hclosed, hopen o⟩ ⟨x₀,
    (o.preservesAt_id x₀).congr_of_eventuallyEq
    (he.mono fun z hz => hz.symm)⟩).ge (mem_univ x)

/-- A function on the interval that vanishes everywhere or nowhere keeps its sign. -/
theorem pos_iff_of_zero_iff {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, g t = 0 ↔ g 0 = 0) : 0 < g 1 ↔ 0 < g 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  by_cases h : g 0 = 0
  · rw [h, (hz 1 h1).2 h]
  constructor <;> intro hpos <;> by_contra hle
  · obtain ⟨t, ht, htz⟩ := isPreconnected_Icc.intermediate_value h0 h1 hg
      ⟨(not_lt.1 hle), hpos.le⟩
    exact h ((hz t ht).1 htz)
  · obtain ⟨t, ht, htz⟩ := isPreconnected_Icc.intermediate_value h1 h0 hg
      ⟨(not_lt.1 hle), hpos.le⟩
    exact h ((hz t ht).1 htz)

end Canon.Sutured
