/-
The state sum of trivially braided ℤ/2-graded vector spaces on the four-sphere.
-/
import Canon.Lemmas.CraneYetter.Representatives
import Canon.Lemmas.CraneYetter.VecGTrivialBetti
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.EulerStructure.Canonical

/-!
# The four-sphere and trivially braided `ℤ/2`-graded vector spaces

The boundary of the five-simplex gives the four-sphere a triangulation of class `C¹`. Over an
algebraically closed field of characteristic zero it has a state sum for trivially braided
`ℤ/2`-graded vector spaces, and all state sums of the four-sphere are `2`; its Euler
characteristic is `2`.

## Main results

* `AlgebraicTopology.eulerCharacteristic_sphere_four`
* `CraneYetter.isOfClass_one_sphereTriangulation_four`
* `CraneYetter.exists_isStateSum_sphereTriangulation_four`
* `CraneYetter.IsStateSum.eq_two_of_sphere_four`
-/

universe u

open CategoryTheory TensorCat TensorCat.VecG AlgebraicTopology Manifold Metric Module
open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold ContDiff

/-- The Euler characteristic of the four-sphere is two. -/
theorem AlgebraicTopology.eulerCharacteristic_sphere_four :
    eulerCharacteristic (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) = 2 := by
  have hb : ∀ n, (bettiNumber n (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)).toNat =
      if n = 0 ∨ n = 3 + 1 then 1 else 0 := fun n =>
    (toNat_bettiNumber n _).trans (finrank_singularHomology_sphere_succ ULift.moduleEquiv 3 n)
  unfold eulerCharacteristic
  rw [finsum_eq_sum_of_support_subset (s := ({0, 4} : Finset ℕ)) _ fun n hn => by
    by_contra h
    refine hn ?_
    rw [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    simp [hb, h], Finset.sum_pair (by norm_num), hb, hb]
  norm_num

namespace CraneYetter

/-- The boundary of the five-simplex triangulates the four-sphere in class `C¹`. -/
theorem isOfClass_one_sphereTriangulation_four :
    (sphereTriangulation 4).IsOfClass (𝓡 4) 1 :=
  ⟨le_rfl, fun _ hs => ⟨sphereTriangulationMap 4, fun y _ => sphereTriangulationMap_eq y,
    (contMDiffOn_sphereTriangulationMap.mono fun _ hw =>
      simplexPoint_ne_zero (closedFace_subset_simplexBoundary hs hw)).of_le (mod_cast le_top),
    fun _ hy _ hL _ hv hsum hLv => eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs
      (fun w _ => sphereTriangulationMap_eq w) hy hL hv hsum hLv⟩⟩

/-- The triangulated four-sphere has a state sum for trivially braided `ℤ/2`-graded vector
spaces. -/
theorem exists_isStateSum_sphereTriangulation_four {k : Type} [Field k] [IsAlgClosed k]
    [CharZero k] :
    ∃ z : k, IsStateSum k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))
      (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) (sphereOrientation 4)
      (sphereTriangulation 4) z := by
  have hθ := isPremodular_twist (k := k)
    (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)
  have := hθ.1
  obtain ⟨S, B, hS, h1, hend, hdim⟩ := exists_representatives_of_isFusion k
    (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))
  refine ⟨_, S, B, sphereTriangulationOrientation 4, hθ, hS, h1, hend, hdim, ?_,
    isFundamentalCycle_sphereTriangulation 4, rfl⟩
  have hcongr : ∀ a, ribbonScalarDim k (twist _) (S a) ^ 2 =
      ribbonScalarDim k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)) a.out ^ 2 :=
    fun a => by
      obtain ⟨hs, ha⟩ := hS a
      obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (S a)
      rw [ha] at e
      rw [ribbonScalarDim_eq_of_iso k _ e]
  rw [finsum_congr hcongr, ← premodularDimAux, ← hθ.premodularDim_eq, premodularDim_twist,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  norm_num

/-- Every state sum of the four-sphere for trivially braided `ℤ/2`-graded vector spaces is
two. -/
theorem IsStateSum.eq_two_of_sphere_four {k : Type} [Field k] [CharZero k]
    {o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)}
    {T : TriangulationB (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)} {z : k}
    (h : IsStateSum k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))
      (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) o T z) : z = 2 := by
  rw [h.eq_two_zpow_bettiModTwo]
  simp only [finrank_singularHomology_sphere_succ (M := ModuleCat.of (ZMod 2) (ZMod 2))
    (LinearEquiv.refl (ZMod 2) (ZMod 2)) 3]
  norm_num

end CraneYetter
