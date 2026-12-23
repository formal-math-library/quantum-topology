/-
The index of cylinders over closed orbits, for a changed contact form.
-/
import Canon.Lemmas.EmbeddedContact.Index.ReparametrisedEnds
import Canon.Lemmas.EmbeddedContact.Index.Unique
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCurve

/-!
# The index of cylinders

A contact form with an almost complex structure is changed, and the short closed orbits stay the
same.  The cylinders over these orbits are holomorphic for both structures, so their index for the
second structure is the one for the first.

## Main results

* `EmbeddedContact.HasTamedIndex.isOrbitSet`: the ends of a current with an index.
* `EmbeddedContact.HasTamedIndex.hasECHIndex_of_cylinders`: **the index of cylinders**.
-/

universe u

open Filter Function Manifold3 Set
open FarFloer.Taubes Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : M → ℝ × Space →L[ℝ] ℝ × Space}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {p m q : Set M →₀ ℕ} {L : ℝ} {I : ℤ}

/-- **The ends of a current** with an index are orbit sets. -/
theorem HasTamedIndex.isOrbitSet {𝒞 : Set (ℝ × M) →₀ ℕ} (h : HasTamedIndex α J α' X' p m 𝒞 I) :
    IsOrbitSet α p ∧ IsOrbitSet α m := by
  classical
  obtain ⟨ψ, v, -, -, -, -, c, q, n, -, -, h1, -⟩ := h
  have h2 (C : Set M) (hC : C ∈ p.support ∪ m.support) : C ∈ reebOrbits α := by
    have h3 : 1 ≤ max (p C) (m C) := (Finset.mem_union.1 hC).elim
      (fun h => le_max_of_le_left (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)))
      fun h => le_max_of_le_right (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h))
    obtain ⟨-, -, -, -, -, -, γ, T, -, hγ, rfl, -⟩ := h1 C hC 1 (Finset.mem_Icc.2 ⟨le_rfl, h3⟩)
    exact ⟨γ, T, hγ, rfl⟩
  exact ⟨fun C hC => h2 C (Finset.mem_union_left _ hC),
    fun C hC => h2 C (Finset.mem_union_right _ hC)⟩

variable [T2Space M]

/-- The periods of the orbits of an orbit set are at most its action. -/
theorem exists_isReebOrbit_lt (hα : IsContactForm o α) (hq : IsOrbitSet α q) (hqL : action α q < L)
    {C : Set M} (hC : C ∈ q.support) : ∃ γ T, IsReebOrbit α γ T ∧ T < L ∧ range γ = C := by
  obtain ⟨γ, T, hγ, rfl⟩ := hq C hC
  exact ⟨γ, T, hγ, (sInf_period_eq hα hγ ▸ sInf_period_le_action hC).trans_lt hqL, rfl⟩

/-- **The index of cylinders** over closed orbits is that for the first contact form. -/
theorem HasTamedIndex.hasECHIndex_of_cylinders [CompactSpace M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hα' : IsContactForm o α') (hX' : IsTamedStructure α' X')
    (hL : ∀ γ T, T < L → (IsReebOrbit α' γ T ↔ IsReebOrbit α γ T))
    (hq : ∀ C ∈ q.support, ∃ γ T, IsReebOrbit α γ T ∧ T < L ∧ range γ = C)
    (h : HasTamedIndex α J α' X' p m (cylinderCurrent q) I) :
    HasECHIndex α J p m (cylinderCurrent q) I := by
  classical
  obtain ⟨ψ, v, hψ, hψα, hv, ⟨P, N, hPN, hp, hm⟩, hI⟩ := h
  have h1 (k : ↥(cylinderCurrent q).support) : ∃ γ T, IsReebOrbit α γ T ∧ T < L ∧
      (k : Set (ℝ × M)) = univ ×ˢ range γ := by
    obtain ⟨C, hC, hk⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support k.2)
    obtain ⟨γ, T, hγ, hT, rfl⟩ := hq C hC
    exact ⟨γ, T, hγ, hT, hk.symm⟩
  choose γ T hγ hT hk using h1
  have hw k := isCurve_orbitCylinder hα hJ (hγ k)
  have hw' k := isTamedCurve_orbitCylinder hα' hX' ((hL _ _ (hT k)).2 (hγ k))
  choose φ hφ using fun k => (hv k).1.exists_isReparametrisation hX'.toIsInvariantStructure
    (hw' k).1 ((hv k).2.trans ((hk k).trans (hw k).2.1.symm))
  have h2 k := Parametrisation.HasEnds.unique ((hφ k).hasEnds (hPN k)) (hw' k).2.2
  exact ⟨hJ, ψ, hψ, hψα, _, ⟨fun k => (hw k).1, fun k => (hw k).2.1.trans (hk k).symm, _, _,
    fun k => (hw k).2.2, hp.trans (Finset.sum_congr rfl fun k _ => by rw [(h2 k).1]),
    hm.trans (Finset.sum_congr rfl fun k _ => by rw [(h2 k).2])⟩,
    HasFamilyIndex.of_isReparametrisation hφ (fun k => (hw k).1.2.2.2.1) hI⟩

end EmbeddedContact
