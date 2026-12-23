/-
The index of a family of holomorphic curves in a symplectisation exists.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernExists
import Canon.Lemmas.EmbeddedContact.Index.GenericSection
import Canon.Lemmas.EmbeddedContact.Index.IntersectionExists
import Canon.Lemmas.EmbeddedContact.Index.OrbitIndex
import Canon.Lemmas.EmbeddedContact.IndexLimits.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action

/-!
# Families of curves have an index

A nondegenerate contact form has countably many closed Reeb orbits, so its planes have a section
without zeros on all of them.  In this frame every family of holomorphic curves has an index.

## Main results

* `EmbeddedContact.exists_isFrameOn_reebOrbits`: the section.
* `EmbeddedContact.exists_hasFamilyIndex`: the index.
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}

/-- The orbit of an end is a closed orbit. -/
theorem Parametrisation.IsEnd.mem_reebOrbits {v : Parametrisation M} {z : v.Domain} {σ : ℤˣ}
    {C : Set M} {k : ℕ} (h : v.IsEnd α z σ C k) : C ∈ reebOrbits α := by
  obtain ⟨-, γ, T, -, hγ, hC, -⟩ := h
  exact ⟨γ, T, hγ, hC⟩

/-- The ends of a family of surfaces are orbit sets. -/
theorem HasFamilyEnds.isOrbitSet {K : Type*} [Fintype K] {u : K → Parametrisation M} {d : K → ℕ}
    (h : HasFamilyEnds α u d p m) : IsOrbitSet α p ∧ IsOrbitSet α m := by
  classical
  obtain ⟨P, N, hPN, rfl, rfl⟩ := h
  have key {Q : K → Set M →₀ ℕ} (hQ : ∀ k, IsOrbitSet α (Q k)) :
      IsOrbitSet α (∑ k, d k • Q k) := fun D hD => by
    obtain ⟨k, -, hD⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hD)
    exact hQ k D (Finsupp.support_smul hD)
  exact ⟨key fun k => (hPN k).isOrbitSet.1, key fun k => (hPN k).isOrbitSet.2⟩

/-- A current goes from an orbit set to an orbit set. -/
theorem Parametrises.isOrbitSet {u : ↥𝒞.support → Parametrisation M}
    (h : Parametrises α J p m 𝒞 u) : IsOrbitSet α p ∧ IsOrbitSet α m :=
  HasFamilyEnds.isOrbitSet h.exists_ends

/-- In a section of the planes without zeros on the closed orbits every curve is framed. -/
theorem Parametrisation.IsCurve.isFramedSurface {v : Parametrisation M} (hv : v.IsCurve α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψC : ∀ C ∈ reebOrbits α, IsFrameOn α ψ C) : IsFramedSurface α ψ v := by
  obtain ⟨h1, h2, -, h3, h4, -, h5, -⟩ := hv
  refine ⟨h3, h1, h2, h4, fun z hz => ?_⟩
  obtain ⟨σ, C, k, hC⟩ := h5 z hz
  exact ⟨σ, C, k, hC, hψC C hC.mem_reebOrbits, fun y _ => hψ.continuous.continuousAt⟩

/-- In such a section every framed surface is framed. -/
theorem IsFramedSurface.of_isFrameOn {ψ' : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M}
    (hv : IsFramedSurface α ψ' v)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψC : ∀ C ∈ reebOrbits α, IsFrameOn α ψ C) : IsFramedSurface α ψ v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  refine ⟨h1, h2, h3, h4, fun z hz => ?_⟩
  obtain ⟨σ, C, k, hC, -⟩ := h5 z hz
  exact ⟨σ, C, k, hC, hψC C hC.mem_reebOrbits, fun y _ => hψ.continuous.continuousAt⟩

variable [T2Space M] [CompactSpace M]

/-- A nondegenerate contact form has countably many closed orbits. -/
theorem countable_reebOrbits (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) :
    (reebOrbits α).Countable := by
  refine (countable_iUnion fun n : ℕ =>
    (Flat.finite_setOf_isReebOrbit hα hn n).countable).mono ?_
  rintro C ⟨γ, T, hγ, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt T
  exact mem_iUnion.2 ⟨n, γ, T, hγ, hn, hC⟩

/-- The planes of a nondegenerate contact form have a section without zeros on the closed orbits. -/
theorem exists_isFrameOn_reebOrbits (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) :
    ∃ ψ : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => ψ x) = 0) ∧ ∀ C ∈ reebOrbits α, IsFrameOn α ψ C := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_section_ne_zero hα (countable_reebOrbits hα hn) subset_rfl
  exact ⟨ψ, h1, h2, fun C hC y hy => ⟨h2 y, h3 C hC y hy⟩⟩

omit [CompactSpace M] in
/-- In a section of the planes without zeros on the closed orbits these have indices. -/
theorem exists_forall_hasOrbitIndex (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψC : ∀ C ∈ reebOrbits α, IsFrameOn α ψ C) :
    ∃ n : Set M → ℕ → ℤ, ∀ C ∈ reebOrbits α, ∀ k, 0 < k → HasOrbitIndex α J ψ C k (n C k) := by
  have h (C : Set M) (k : ℕ) : ∃ n : ℤ, C ∈ reebOrbits α → 0 < k → HasOrbitIndex α J ψ C k n := by
    by_cases hC : C ∈ reebOrbits α ∧ 0 < k
    · obtain ⟨n, hn⟩ := exists_hasOrbitIndex hα hn hJ hψ hC.1 (hψC C hC.1) hC.2
      exact ⟨n, fun _ _ => hn⟩
    · exact ⟨0, fun h1 h2 => (hC ⟨h1, h2⟩).elim⟩
  choose n hn' using h
  exact ⟨n, fun C hC k => hn' C k hC⟩

/-- A family of framed surfaces has an index. -/
theorem exists_hasFamilyIndex_of_isFramedSurface (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hψC : ∀ C ∈ reebOrbits α, IsFrameOn α ψ C)
    {K : Type*} [Fintype K] {u : K → Parametrisation M} (hu : ∀ k, IsFramedSurface α ψ (u k))
    (d : K → ℕ) (hp : IsOrbitSet α p) (hm : IsOrbitSet α m) :
    ∃ I, HasFamilyIndex α J ψ u d p m I := by
  choose c hc using fun k => exists_hasRelativeChernNumber hα hψ hψα (hu k)
  choose q hq using fun k l => exists_hasRelativeIntersection hα he hψ (hu k) (hu l)
  obtain ⟨n, hn'⟩ := exists_forall_hasOrbitIndex hα hn hJ hψ hψC
  refine ⟨_, c, q, n, hc, hq, fun C hC k hk => hn' C ?_ k (Finset.mem_Icc.1 hk).1, rfl⟩
  rcases Finset.mem_union.1 hC with h | h
  exacts [hp C h, hm C h]

/-- **A family of curves has an index.** -/
theorem exists_hasFamilyIndex (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hψC : ∀ C ∈ reebOrbits α, IsFrameOn α ψ C)
    {K : Type*} [Fintype K] {u : K → Parametrisation M} (hu : ∀ k, (u k).IsCurve α J) (d : K → ℕ)
    (hp : IsOrbitSet α p) (hm : IsOrbitSet α m) : ∃ I, HasFamilyIndex α J ψ u d p m I :=
  exists_hasFamilyIndex_of_isFramedSurface hα hn hJ he hψ hψα hψC
    (fun k => (hu k).isFramedSurface hψ hψC) d hp hm

end EmbeddedContact
