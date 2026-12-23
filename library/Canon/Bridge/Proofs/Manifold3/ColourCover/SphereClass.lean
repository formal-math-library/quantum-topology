/-
The local class of an injective continuous map of space.
-/
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign

/-!
# The local class of an injective continuous map of `ℝⁿ`

For `n ≥ 2` a class of small spheres with a left inverse is that of the identity or that of a
reflection, self-maps of spheres invertible up to homotopy being of two kinds only.  In particular
so is the class of an injective continuous map of an open set.

## Main results

* `Canon.HasLocalClass.sphereToPunctured_or_coordReflection`.
-/

noncomputable section

open Filter Topology Metric Set

namespace Canon

variable {n : ℕ} [NeZero n]

/-- For `n ≥ 2` a class with a left inverse is that of the identity or that of a reflection. -/
theorem homotopic_sphereToPunctured_or_coordReflection (hn : 2 ≤ n)
    {K F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (h : (sphereClassComp K F).Homotopic (sphereToPunctured n)) :
    F.Homotopic (sphereToPunctured n) ∨ F.Homotopic (linearSphereClass (coordReflection n)) := by
  let r := unitSphereRetraction (EuclideanSpace ℝ (Fin n))
  let R := linearSphereClass (coordReflection n)
  have hr : r.comp (sphereToPunctured n) = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    rw [ContinuousMap.comp_apply, coe_unitSphereRetraction, ContinuousMap.id_apply,
      show ((sphereToPunctured n u : {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :
        EuclideanSpace ℝ (Fin n)) = u from rfl,
      mem_sphere_zero_iff_norm.1 u.2, inv_one, one_smul]
  have hKF : ((r.comp K).comp (r.comp F)).Homotopic (ContinuousMap.id _) := by
    rw [← hr, ContinuousMap.comp_assoc]
    exact (ContinuousMap.Homotopic.refl r).comp h
  have hRR : ((r.comp R).comp (r.comp R)).Homotopic (ContinuousMap.id _) := by
    rw [← hr, ContinuousMap.comp_assoc]
    exact (ContinuousMap.Homotopic.refl r).comp
      (sphereClassComp_linearSphereClass_self (coordReflection n))
  have key : ∀ {G : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})} {f}, (r.comp G).Homotopic f →
      G.Homotopic ((sphereToPunctured n).comp f) := fun {G} _ hf =>
    (sphereClassComp_left_homotopic G).symm.trans ((ContinuousMap.Homotopic.refl _).comp hf)
  have hR : ¬(r.comp R).Homotopic (ContinuousMap.id _) := fun hR => by
    have h1 := key hR
    rw [ContinuousMap.comp_id] at h1
    exact det_coordReflection.not_gt ((linearSphereClass_homotopic_iff (coordReflection n)).1 h1)
  have hE : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  refine (SphereCollapse.homotopic_id_or_of_comp_homotopic_id hE (f := r.comp F) (k := r.comp K)
    hKF hRR hR).imp (fun hF => ?_) fun hF => ?_
  · have h1 := key hF
    rwa [ContinuousMap.comp_id] at h1
  · exact (key hF).trans (sphereClassComp_left_homotopic R)

/-- For `n ≥ 2` the class of an injective continuous map of an open set is that of the identity
or that of a reflection. -/
theorem HasLocalClass.sphereToPunctured_or_coordReflection (hn : 2 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hg : ContinuousOn g U)
    (hi : InjOn g U) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U)
    {F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (hF : HasLocalClass g p F) :
    F.Homotopic (sphereToPunctured n) ∨ F.Homotopic (linearSphereClass (coordReflection n)) := by
  let G := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv g U) hg
    (fun V hV ↦ by
      rw [Set.domRestrict_eq, image_comp]
      exact isOpen_image_of_continuousOn_injOn (hU.isOpenMap_subtype_val V hV)
        (hg.mono (Subtype.coe_image_subset _ _)) (hi.mono (Subtype.coe_image_subset _ _))) hU
  obtain ⟨K, hK⟩ := exists_left_inverse_class G (p := p) hp hF
  exact homotopic_sphereToPunctured_or_coordReflection hn hK

end Canon

end
