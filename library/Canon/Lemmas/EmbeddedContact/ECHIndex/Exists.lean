/-
The index of embedded contact homology exists.
-/
import Canon.Lemmas.EmbeddedContact.ChernNumber.Exists
import Canon.Lemmas.EmbeddedContact.ECHIndex.Unique
import Canon.Lemmas.EmbeddedContact.PlaneField

/-!
# The ECH index exists

On a closed three-manifold with a nondegenerate contact form some smooth field in the contact planes
has no zero on the orbits that a current joins.  In this trivialisation the relative first Chern
numbers and the relative intersection numbers of the components exist, and so do the
Conley–Zehnder indices of all covers of the orbits.

## Main results

* `EmbeddedContact.exists_hasOrbitIndex`: the Conley–Zehnder indices exist.
* `EmbeddedContact.existsUnique_hasECHIndex`: each current has exactly one index.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}

/-- A compatible structure takes smooth vector fields to smooth ones. -/
theorem IsCompatibleStructure.contMDiff_apply (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, J x (ψ x)⟩ : TangentBundle (𝓡 3) M) := by
  intro x₀
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x₀
  have hx' := mem_extChartAt_source (I := 𝓡 3) x₀
  have h1 : ∀ X : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) x₀ ↔
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ id x₀ ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun x => tangentCoordChange (𝓡 3) x x₀ x (X x)) x₀ := fun X =>
    Bundle.Trivialization.contMDiffAt_iff (n := ∞) (IM := 𝓡 3) (IB := 𝓡 3)
      (e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀)
      (f := fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) hx
  let A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    (tangentCoordChange (𝓡 3) x x₀ x).comp ((show EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) from J x).comp (tangentCoordChange (𝓡 3) x₀ x x))
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞
      (fun x => A ((extChartAt (𝓡 3) x₀).symm (extChartAt (𝓡 3) x₀ x))) x₀ :=
    ((hJ.1 x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀))).contMDiffAt.comp x₀ contMDiffAt_extChartAt
  refine (h1 _).2 ⟨contMDiffAt_id, (h2.clm_apply ((h1 _).1 (hψ x₀)).2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx'] with x hx
  rw [(extChartAt (𝓡 3) x₀).left_inv hx]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => tangentCoordChange (𝓡 3) x x₀ x
    ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J x) v))
      (GaugeAnalysis.coordChange_cancel hx (ψ x)).symm

/-- **The Conley–Zehnder indices exist**: a nondegenerate form has an index for each cover of each
closed orbit that is framed. -/
theorem exists_hasOrbitIndex [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hN : Manifold3.IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    {C : Set M} (hC : C ∈ Manifold3.reebOrbits α) (hf : IsFrameOn α ψ C) {k : ℕ} (hk : 0 < k) :
    ∃ n, HasOrbitIndex α J ψ C k n := by
  obtain ⟨φ, hφ, hφn⟩ := hN
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  have hp : ∀ y ∈ range γ, 0 < Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] := fun y hy =>
    (hJ.2.2.2 y (ψ y) (hf y hy).1).2 (hf y hy).2
  refine ⟨_, hk, hf, hp, hψ.continuous.continuousOn,
    (hJ.contMDiff_apply hψ).continuous.continuousOn, φ, γ, T, hφ, hγ, rfl, fun v hv => ?_, rfl⟩
  have h1 : φ (k * T) (γ 0) = γ 0 := by
    rw [flow_orbit hα hφ hγ, add_zero]
    exact hγ.2.2.1.nat_mul_eq k
  have h2 : IsPositiveFrame α J ψ (γ 0) :=
    isPositiveFrame_of_isFrameOn hJ.2.2.1 hf hp _ (mem_range_self 0)
  have h3 := flowDifferential_frameVector (t := k * T) hα hφ h2 (h1.symm ▸ h2) v
  rw [hv, h1] at h3
  have h4 := hφn (γ 0) (k * T) (mul_pos (Nat.cast_pos.2 hk) hγ.1).ne' h1 _
    ((GaugeAnalysis.covector_apply _ _).symm.trans (formAt_frameVector h2 v)) h3
  exact injective_frameVector hα h2 (h4.trans (map_zero _).symm)

/-- **The ECH index exists and is unique**: on a closed three-manifold with a nondegenerate contact
form each current has exactly one index. -/
theorem existsUnique_hasECHIndex [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hN : Manifold3.IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (h : IsCurrent α J p m 𝒞) : ∃! I, HasECHIndex α J p m 𝒞 I := by
  classical
  obtain ⟨u, hu⟩ := h
  choose γ T hγ hγC using fun C (hC : C ∈ p.support ∪ m.support) => hu.mem_reebOrbits hC
  obtain ⟨ψ, hψ, hψ0⟩ := exists_isPlaneField_ne_zero hα
    (γ := fun C : ↥(p.support ∪ m.support) => γ C C.2) (K := ⋃ C ∈ p.support ∪ m.support, C)
    (fun C => Manifold3.Reeb.contMDiff_trajectory hα (hγ C C.2).2.1)
    (Finset.isCompact_biUnion _ fun C hC => hγC C hC ▸ isCompact_range_of_isReebOrbit (hγ C hC))
    (iUnion₂_subset fun C hC => (hγC C hC).symm.subset.trans
      (subset_iUnion (fun C : ↥(p.support ∪ m.support) => range (γ C C.2)) ⟨C, hC⟩))
  have hf : ∀ C ∈ p.support ∪ m.support, IsFrameOn α ψ C := fun C hC y hy =>
    ⟨hψ.2 y, hψ0 y (mem_biUnion hC hy)⟩
  have hfs : ∀ i, IsFramedSurface α ψ (u i) := fun i => by
    obtain ⟨h1, h2, -, h3, h4, -, h5, -⟩ := hu.isCurve i
    refine ⟨h3, h1, h2, h4, fun z hz => ?_⟩
    obtain ⟨σ, C, k, h⟩ := h5 z hz
    exact ⟨σ, C, k, h, hf C (Finset.mem_union.2 (hu.mem_support hz h)),
      fun y _ => hψ.1.continuous.continuousAt⟩
  choose c hc using fun i => (existsUnique_hasRelativeChernNumber hα hψ.1 hψ.2 (hfs i)).exists
  choose q hq using fun i j =>
    (existsUnique_hasRelativeIntersection hα hψ.1 (hfs i) (hfs j)).exists
  choose! n hn using fun C (hC : C ∈ p.support ∪ m.support) k (hk : 0 < k) =>
    exists_hasOrbitIndex hα hN hJ hψ.1 (hu.mem_reebOrbits hC) (hf C hC) hk
  exact existsUnique_of_exists_of_unique ⟨_, hJ, ψ, hψ.1, hψ.2, u, hu, c, q, n, hc, hq,
    fun C hC k hk => hn C hC k (Finset.mem_Icc.1 hk).1, rfl⟩ fun I I' h h' => h.unique hα h'

end EmbeddedContact
