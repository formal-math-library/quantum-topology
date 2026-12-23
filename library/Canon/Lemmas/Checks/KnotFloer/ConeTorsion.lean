/-
The torsion of the homology of a complex and of a subcomplex with an acyclic cone.
-/
import Canon.Lemmas.Grid.Torsion.Matching
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Torsion and an acyclic block cone

Let a projection `π` cut a subcomplex out of a complex of torsion free modules and let the
component of an anticommuting map `f` from the subcomplex to the rest have an acyclic cone.  Then
every cycle is the sum of a cycle of the subcomplex, the image under `f` of such a cycle and a
boundary, and torsion classes have torsion classes as their parts.  So an element kills the
torsion of the homology of the complex as soon as it kills that of the subcomplex.

## Main results

* `Checks.smul_mem_range_of_blockCone`.
-/

namespace Checks

open LinearMap

variable {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
  [Module.IsTorsionFree R V] {d f π : V →ₗ[R] V}

/-- **From a subcomplex to the complex.** -/
theorem smul_mem_range_of_blockCone (hππ : ∀ w, π (π w) = π w) (hdd : ∀ w, d (d w) = 0)
    (hanti : ∀ w, d (f w) + f (d w) = 0) (hsub : ∀ w, π (d (π w)) = d (π w))
    (hac : ∀ w, blockCone d f π w = 0 → w ∈ range (blockCone d f π)) {r : R}
    (hr : ∀ (p : R) (z : V), p ≠ 0 → (∃ u, d (π u) = p • π z) → ∃ u, d (π u) = r • π z)
    {p : R} {z : V} (hp : p ≠ 0) (hz : p • z ∈ range d) : r • z ∈ range d := by
  obtain ⟨v, hv⟩ := hz
  have hdz : d z = 0 := by
    have h := congrArg d hv
    rw [hdd, map_smul] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hp
  have hfd : ∀ w, f (d w) = -d (f w) := fun w => eq_neg_of_add_eq_zero_right (hanti w)
  -- the parts of the cycle
  obtain ⟨u, hu⟩ := hac (z - π z) (by
    simp only [blockCone_apply, map_sub, hππ, sub_self, map_zero, hsub, hdz])
  have hdu : d (π u) = 0 := by
    have h := congrArg π hu
    simpa only [blockCone_apply, map_add, map_sub, hππ, sub_self, add_zero, hsub] using h
  rw [blockCone_apply, hdu, zero_add] at hu
  set b := z - f (π u) - d (u - π u) with hb
  have hπb : π b = b := by
    rw [← sub_eq_zero, hb, map_sub, map_sub]
    rw [eq_comm, ← sub_eq_zero] at hu
    rw [← neg_eq_zero, ← hu]
    abel
  -- the torsion of the second part
  set m := v - p • (u - π u) with hm
  have hdm : d m = p • b + p • f (π u) := by
    rw [hm, map_sub, hv, map_smul, hb]
    simp only [smul_sub]
    abel
  obtain ⟨u', hu'⟩ := hac (p • π u - (m - π m)) (by
    have h1 : d (m - π m) - π (d (m - π m)) = p • f (π u) - p • π (f (π u)) := by
      simp only [map_sub, hsub, hdm, map_add, map_smul, hπb]
      abel
    have h2 : π (p • π u - (m - π m)) = p • π u := by
      rw [map_sub, map_sub, map_smul, hππ, hππ, sub_self, sub_zero]
    rw [blockCone_apply, h2, map_smul, hdu, smul_zero, zero_add, sub_sub_cancel_left, map_neg,
      map_neg, map_smul, map_smul, ← sub_eq_zero.2 h1.symm]
    abel)
  have hpu : d (π u') = p • π u := by
    have h := congrArg π hu'
    simpa only [blockCone_apply, map_add, map_sub, map_smul, hππ, sub_self, sub_zero, add_zero,
      hsub] using h
  obtain ⟨a, ha⟩ := hr p u hp ⟨u', hpu⟩
  -- the torsion of the first part
  have hpb : d (m + f (π u')) = p • b := by
    rw [map_add, hdm, ← map_smul, ← hpu, hfd]
    abel
  obtain ⟨c, hc, hdc⟩ := exists_eq_apply_of_blockCone hππ hdd hanti hsub hac (m + f (π u'))
    (by rw [hpb, map_smul, hπb])
  obtain ⟨a', ha'⟩ := hr p b hp ⟨c, by rw [hc, hdc, hpb, hπb]⟩
  refine ⟨π a' - f (π a) + r • (u - π u), ?_⟩
  rw [map_add, map_sub, ha', hπb, ← neg_eq_iff_eq_neg.2 (hfd (π a)), ha, map_smul, map_smul, hb]
  simp only [smul_sub]
  abel

end Checks
