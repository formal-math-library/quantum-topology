/-
The ends of the curve of a rigid current.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderOrbit

/-!
# The ends of a rigid current

A rigid current consists of an embedded curve and of cylinders over closed orbits.  The curve has
the ends of the current but for these orbits.

## Main result

* `EmbeddedContact.RigidCurrent.exists_hasEnds_graphCurve`
-/

open FarFloer.Taubes SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {ι : Type*}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {d : OrientationData α J}
  {E : TangentBundle (𝓡 3) M → M} {T : ι → LinearTube e} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ}
  {l : List ℝ} {p m : Set M →₀ ℕ}

/-- **The ends** of the curve of a rigid current are those of the current without the cylinders. -/
theorem RigidCurrent.exists_hasEnds_graphCurve (hα : Manifold3.IsContactForm o α')
    (hX : IsTamedStructure α' X) (C : RigidCurrent d α' X E T B η l p m) :
    ∃ p' m' : Set M →₀ ℕ, C.graphCurve.HasEnds α' p' m' ∧ p = p' + C.rest ∧ m = m' + C.rest := by
  obtain ⟨-, v, -, -, hv, ⟨P, N, hPN, hp, hm⟩, -⟩ := C.hasTamedIndex
  obtain ⟨z, hz, -⟩ := C.isTamedCurve.2.2.2.2.2.2.2
  have hcyl {S : Set (ℝ × M)} (hS : cylinderCurrent C.rest S ≠ 0) :
      ∃ O ∈ C.rest.support, univ ×ˢ O = S :=
    Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hS))
  have h0 : cylinderCurrent C.rest C.graphCurve.image = 0 := by
    by_contra h
    obtain ⟨O, hO, h1⟩ := hcyl h
    have h2 := mem_image_of_mem C.graphCurve.map hz
    exact disjoint_left.1 (C.disjoint O hO) h2 (h1 ▸ h2)
  have h1 : (.single C.graphCurve.image 1 + cylinderCurrent C.rest : Set (ℝ × M) →₀ ℕ)
      C.graphCurve.image = 1 := by simp [h0]
  let k₀ : ↥(.single C.graphCurve.image 1 + cylinderCurrent C.rest : Set (ℝ × M) →₀ ℕ).support :=
    ⟨C.graphCurve.image, Finsupp.mem_support_iff.2 (h1.trans_ne one_ne_zero)⟩
  have h2 (k) (hk : k ≠ k₀) : ∃ O : Set M, (k : Set (ℝ × M)) = univ ×ˢ O ∧
      P k = .single O 1 ∧ N k = .single O 1 := by
    obtain ⟨O, -, hO⟩ := hcyl (S := k) fun h => Finsupp.mem_support_iff.1 k.2 (by
      rw [Finsupp.add_apply, h, Finsupp.single_eq_of_ne fun e => hk (Subtype.ext e), add_zero])
    have h3 := (hv k).2.trans hO.symm
    exact ⟨O, hO.symm, (hPN k).unique ((hv k).1.hasEnds_of_image_eq hα hX
      ((hv k).1.mem_reebOrbits hα h3) h3)⟩
  choose! O hO using h2
  obtain ⟨q, -, h3, h4, h5⟩ := exists_eq_single_add_of_forall_ne (k₀ := k₀) h1 hO
  obtain rfl : C.rest = q := cylinderCurrent_injective (add_left_cancel h3)
  obtain ⟨φ, hφ⟩ := (hv k₀).1.exists_isReparametrisation hX.toIsInvariantStructure C.isTamedCurve
    (hv k₀).2
  exact ⟨P k₀, N k₀, hφ.hasEnds (hPN k₀), hp.trans h4, hm.trans h5⟩

end EmbeddedContact
