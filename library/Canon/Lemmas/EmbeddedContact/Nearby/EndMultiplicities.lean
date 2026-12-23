/-
The multiplicities of the ends of rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderOrbit

/-!
# The multiplicities of the ends of a rigid current

A rigid current consists of a curve and of cylinders over closed orbits.  At plus infinity the
multiplicity of an orbit is the number of sheets of the curve there, added to the multiplicity of
its cylinder, and so at minus infinity.

## Main results

* `EmbeddedContact.RigidCurrent.sum_cover_add_rest`
* `EmbeddedContact.RigidCurrent.isEndCover`: the ends are simple at the hyperbolic orbits.
-/

open FarFloer.Taubes Manifold3 SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

universe u

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : Type*}
  {d : OrientationData α J} {E : TangentBundle (𝓡 3) M → M} {T : ι → LinearTube e}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set M →₀ ℕ}

open Classical in
/-- **The multiplicities of the ends** of a rigid current: those of the curve and of the cylinders
add up. -/
theorem RigidCurrent.sum_cover_add_rest (hα : IsContactForm o α)
    (C : RigidCurrent d α' X E T B η l p m) (O : Set M) (s : ℤˣ) :
    ∑ z ∈ C.curve.punctures with C.side z = s ∧ (T (C.orbit z)).orbit = O, C.cover z + C.rest O =
      (if s = 1 then p else m) O := by
  have hJ := C.hasECHIndex.1
  obtain ⟨-, -, -, -, u, hu, -⟩ := C.hasECHIndex
  have hq : IsOrbitSet α C.rest := fun D hD => by
    have h1 : univ ×ˢ D ∈
        (.single C.curve.image 1 + cylinderCurrent C.rest : Set (ℝ × M) →₀ ℕ).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, cylinderCurrent, Finsupp.mapDomain_apply
        fun D D' h => by simpa using congrArg (Prod.mk (0 : ℝ) ⁻¹' ·) h]
      exact (Nat.add_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hD))).ne'
    exact ((hu.isCurve ⟨_, h1⟩).isTamedCurve hα hJ).mem_reebOrbits hα (hu.image_eq ⟨_, h1⟩)
  have h1 (s : ℤˣ) : (∑ z ∈ C.curve.punctures with C.side z = s,
      Finsupp.single (T (C.orbit z)).orbit (C.cover z)) O =
        ∑ z ∈ C.curve.punctures with C.side z = s ∧ (T (C.orbit z)).orbit = O, C.cover z := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite, Finset.filter_filter]
  obtain ⟨hp, hm⟩ := IsCurrent.eq_smul_add hα hJ C.isFramedCurve.isCurve
    ⟨C.side, fun z => (T (C.orbit z)).orbit, C.cover, C.isEnd, rfl, rfl⟩ hq ⟨u, hu⟩
  rw [one_smul] at hp hm
  rw [← h1]
  obtain rfl | rfl := Int.units_eq_one_or s
  · exact (DFunLike.congr_fun hp O).symm
  · exact (DFunLike.congr_fun hm O).symm

/-- **The ends of a rigid current** between admissible orbit sets are simple at the hyperbolic
orbits. -/
theorem RigidCurrent.isEndCover (hα : IsContactForm o α) (hp : IsAdmissibleOrbitSet α p)
    (hm : IsAdmissibleOrbitSet α m) (C : RigidCurrent d α' X E T B η l p m) {z : C.curve.Domain}
    (hz : z ∈ C.curve.punctures) : IsEndCover α (T (C.orbit z)).orbit (C.cover z) := by
  classical
  have h1 := (C.isEnd z hz).1
  refine ⟨h1, fun h => ?_⟩
  have h2 := C.sum_cover_add_rest hα (T (C.orbit z)).orbit (C.side z)
  have h3 := Finset.single_le_sum (f := C.cover) (fun _ _ => Nat.zero_le _)
    (show z ∈ C.curve.punctures.filter fun w => C.side w = C.side z ∧
      (T (C.orbit w)).orbit = (T (C.orbit z)).orbit by simp [hz])
  have h4 : (if C.side z = 1 then p else m) (T (C.orbit z)).orbit ≤ 1 := by
    split_ifs
    exacts [hp.2 _ h, hm.2 _ h]
  omega

end EmbeddedContact
