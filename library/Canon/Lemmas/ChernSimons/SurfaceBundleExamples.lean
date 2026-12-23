/-
A bundle over the torus that is no product, and counterexamples to being a connection or a gauge
transformation.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.ChernSimons.TorusSlab
import Canon.Lemmas.ChernSimons.UnitsTorusGauge

/-!
# Examples of bundles over surfaces

The bundle of the lattice over the torus has no continuous section, while a product has one. On
`T² × ℝˣ` the zero form is no connection, and the diffeomorphism `(x, g) ↦ (x, g⁻¹)` over the
identity is no gauge transformation.

## Main results

* `ChernSimons.ThreeLattice.slabBundle`, `ChernSimons.ThreeLattice.not_exists_section_slab`
* `ChernSimons.UnitsGauge.not_isConnection_zero`
* `ChernSimons.UnitsGauge.not_exists_gauge_inv`
-/

open Bundle MulOpposite Set
open Manifold (FlatTorus)
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

namespace ThreeLattice

attribute [local instance] charts lieGroup intCharts isManifold_int slabAction

/-- The bundle of the lattice over the torus as a bundle over a surface. -/
@[reducible] def slabBundle : SurfaceBundle (𝓡 0) Lattice where
  surface := ⟨FlatTorus 2, FlatTorus.orientation 2⟩
  EQ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 0)
  HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 0))
  IQ := (𝓡 2).prod (𝓡 0)
  bundle := slab
  isSmooth := isSmooth_slab

/-- The bundle of the lattice over the torus has no continuous section, so it is no product. -/
theorem not_exists_section_slab :
    ¬ ∃ s : FlatTorus 2 → slab.E, Continuous s ∧ ∀ x, slab.proj (s x) = x := by
  rintro ⟨s, hs, hsec⟩
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let u : ℝ → ℝ := fun t => (s (FlatTorus.proj (t • e))).1 0 - t
  have hu : Continuous u :=
    ((PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp (hs.comp
      ((FlatTorus.contMDiff_proj 1).continuous.comp (continuous_id.smul continuous_const))))).sub
      continuous_id
  have hint : ∀ t, ∃ n : ℤ, (n : ℝ) = u t := fun t => by
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 (hsec (FlatTorus.proj (t • e))) 0
    have he : (t • e : EuclideanSpace ℝ (Fin 2)) 0 = t := by simp [e]
    refine ⟨-n, ?_⟩
    push_cast
    show -(n : ℝ) = (s (FlatTorus.proj (t • e))).1 0 - t
    linarith [hn, he]
  choose m hm using hint
  have hcast : Topology.IsClosedEmbedding (fun n : ℤ => (n : ℝ)) := Int.isClosedEmbedding_coe_real
  have hmc : Continuous m := by
    refine hcast.isEmbedding.continuous_iff.2 ?_
    show Continuous fun t => (m t : ℝ)
    rw [funext hm]
    exact hu
  have h01 : u 0 = u 1 := by
    rw [← hm, ← hm, PreconnectedSpace.constant inferInstance hmc]
  have hp : FlatTorus.proj ((1 : ℝ) • e) = FlatTorus.proj ((0 : ℝ) • e) := by
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨-1, by simp [e]⟩
    · exact ⟨0, by simp [e]⟩
  simp only [u, hp] at h01
  linarith

end ThreeLattice

namespace UnitsGauge

open UnitsTorus

attribute [local instance] PrincipalBundle.rightMulAction

/-- A product has a section. -/
theorem exists_section_product :
    ∃ s : FlatTorus 2 → (product ℝ).E, Continuous s ∧ ∀ x, (product ℝ).proj (s x) = x :=
  ⟨fun x => (x, 1), continuous_id.prodMk continuous_const, fun _ => rfl⟩

/-- The zero form on `T² × ℝˣ` is no connection. -/
theorem not_isConnection_zero :
    ¬ (product ℝ).IsConnection 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (isSmooth_product ℝ) 0 := fun h =>
  one_ne_zero (α := ℝ) (h.vertical ((FlatTorus.proj 0, 1) : (product ℝ).E) (1 : ℝ)).symm

/-- The diffeomorphism `(x, g) ↦ (x, g⁻¹)` keeps the fibres but is no gauge transformation. -/
theorem not_exists_gauge_inv :
    ¬ ∃ φ : (torusUnits ℝ).Gauge, ∀ q : (product ℝ).E, φ.toDiffeomorph q = (q.1, q.2⁻¹) := by
  rintro ⟨φ, hφ⟩
  let g : ℝˣ := Units.mk0 2 two_ne_zero
  have h := φ.map_smul g ((FlatTorus.proj 0, 1) : (product ℝ).E)
  rw [hφ, hφ] at h
  have h2 : (((1 : ℝˣ) * g)⁻¹ : ℝˣ) = (1 : ℝˣ)⁻¹ * g := congrArg Prod.snd h
  have h3 := congrArg Units.val h2
  simp [g] at h3
  norm_num at h3

end UnitsGauge

end ChernSimons
