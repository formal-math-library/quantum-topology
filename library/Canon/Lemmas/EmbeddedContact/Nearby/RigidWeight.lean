/-
The multiplicities of rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderEnds
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderOrbit
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight

/-!
# Multiplicities of rigid currents

A rigid current has multiplicity one, except on some of the cylinders over closed orbits. These
orbits have at least this multiplicity at both ends.

## Main results

* `EmbeddedContact.IsTamedCurrent.apply_prod_le`: the multiplicity of a cylinder.
* `EmbeddedContact.RigidCurrent.rest_le`: the cylinders of a rigid current.
* `EmbeddedContact.RigidCurrent.currentWeight_eq_rest`: their multiplicity.
* `EmbeddedContact.RigidCurrent.exists_mem_of_one_lt`: the points that are not simple.
-/

open FarFloer.Taubes Manifold3 SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The multiplicity of the cylinder over an orbit. -/
theorem cylinderCurrent_apply {M : Type*} (q : Set M →₀ ℕ) (C : Set M) :
    cylinderCurrent q (univ ×ˢ C) = q C :=
  Finsupp.mapDomain_apply
    (fun C C' h => by simpa using congrArg (Prod.mk (0 : ℝ) ⁻¹' ·) h) q C

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {ι : Type*}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {d : OrientationData α J}
  {E : TangentBundle (𝓡 3) M → M} {T : ι → LinearTube e} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ}
  {l : List ℝ} {p m : Set M →₀ ℕ}

/-- **Cylinders over closed orbits** have at most the multiplicity of the orbits at the ends. -/
theorem IsTamedCurrent.apply_prod_le [CompactSpace M] (hα : IsContactForm o α')
    (hX : IsTamedStructure α' X) {𝒞 : Set (ℝ × M) →₀ ℕ} (h : IsTamedCurrent α' X p m 𝒞) {C : Set M}
    (hC : C ∈ reebOrbits α') :
    𝒞 (univ ×ˢ C) ≤ p C ∧ 𝒞 (univ ×ˢ C) ≤ m C := by
  classical
  by_cases h0 : 𝒞 (univ ×ˢ C) = 0
  · simp [h0]
  obtain ⟨u, P, N, hu, rfl, rfl⟩ := h
  let k : ↥𝒞.support := ⟨univ ×ˢ C, Finsupp.mem_support_iff.2 h0⟩
  obtain ⟨h1, h2, h3⟩ := hu k
  obtain ⟨h4, h5⟩ := h3.unique (h1.hasEnds_of_image_eq hα hX hC h2)
  have h6 {Q : ↥𝒞.support → Set M →₀ ℕ} (hQ : Q k = .single C 1) :
      𝒞 (univ ×ˢ C) ≤ (∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • Q k) C := by
    rw [Finsupp.finsetSum_apply]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    simp [hQ, k]
  exact ⟨h6 h4, h6 h5⟩

namespace RigidCurrent

variable (C : RigidCurrent d α' X E T B η l p m)

omit [T2Space M] in
theorem rest_le_toCurrent (D : Set M) : C.rest D ≤ C.toCurrent (univ ×ˢ D) := by
  rw [toCurrent, Finsupp.add_apply, cylinderCurrent_apply]
  exact Nat.le_add_left _ _

variable (hα : IsContactForm o α')

include hα

/-- The cylinders of a rigid current lie over closed orbits. -/
theorem isOrbitSet_rest : IsOrbitSet α' C.rest := by
  intro D hD
  obtain ⟨u, P, N, hu, -, -⟩ := HasTamedIndex.isTamedCurrent C.hasTamedIndex
  have h1 : univ ×ˢ D ∈ C.toCurrent.support := Finsupp.mem_support_iff.2
    ((Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hD)).trans_le (C.rest_le_toCurrent D)).ne'
  exact (hu ⟨_, h1⟩).1.mem_reebOrbits hα (hu ⟨_, h1⟩).2.1

/-- **The cylinders of a rigid current** have at most the multiplicity of the orbits at its ends. -/
theorem rest_le [CompactSpace M] (hX : IsTamedStructure α' X) (D : Set M) :
    C.rest D ≤ p D ∧ C.rest D ≤ m D := by
  by_cases h : C.rest D = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := (HasTamedIndex.isTamedCurrent C.hasTamedIndex).apply_prod_le hα hX
      (C.isOrbitSet_rest hα D (Finsupp.mem_support_iff.2 h))
    exact ⟨(C.rest_le_toCurrent D).trans h1, (C.rest_le_toCurrent D).trans h2⟩

/-- The multiplicity on a cylinder of a rigid current. -/
theorem currentWeight_eq_rest {D : Set M} (hD : D ∈ C.rest.support) {x : ℝ × M} (hx : x.2 ∈ D) :
    currentWeight C.toCurrent x = C.rest D := by
  have h1 : currentWeight (.single C.graphCurve.image 1) x = 0 := by
    by_contra h
    obtain ⟨S, hS, hxS⟩ := currentWeight_ne_zero_iff.1 h
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hS)] at hxS
    exact disjoint_left.1 (C.disjoint D hD) hxS ⟨mem_univ _, hx⟩
  rw [toCurrent, currentWeight_add, h1, zero_add, currentWeight_cylinderCurrent,
    cylinderWeight_eq hα (C.isOrbitSet_rest hα) (C.isOrbitSet_rest hα D hD) hx]

/-- **The points of a rigid current that are not simple** lie on cylinders with multiplicity. -/
theorem exists_mem_of_one_lt {x : ℝ × M} (hx : 1 < currentWeight C.toCurrent x) :
    ∃ D ∈ C.rest.support, x.2 ∈ D ∧ 1 < C.rest D := by
  have h1 : currentWeight (.single C.graphCurve.image 1) x ≤ 1 := by
    by_cases h : x ∈ C.graphCurve.image
    · exact (currentWeight_single h).le
    · refine le_of_eq_of_le (not_not.1 fun h' => ?_) zero_le_one
      obtain ⟨S, hS, hxS⟩ := currentWeight_ne_zero_iff.1 h'
      exact h (Finset.mem_singleton.1 (Finsupp.support_single_subset hS) ▸ hxS)
  have h2 := hx
  rw [toCurrent, currentWeight_add, currentWeight_cylinderCurrent] at h2
  obtain ⟨D, hD, hxD⟩ := cylinderWeight_ne_zero_iff.1 (by omega : cylinderWeight C.rest x ≠ 0)
  exact ⟨D, hD, hxD, C.currentWeight_eq_rest hα hD hxD ▸ hx⟩

end RigidCurrent

end EmbeddedContact
