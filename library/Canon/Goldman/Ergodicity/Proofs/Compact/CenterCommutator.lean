/-
Central products of commutators in a compact group of unitary matrices.
-/
import Canon.Lemmas.Lie.FaithfulRepresentation
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Separation.Lemmas

/-!
# The central elements of the commutator subgroup

On each eigenspace of a central element of a group of matrices the determinant of the group is a
character, so for an element of the commutator subgroup every eigenvalue is a root of unity of
order at most the size of the matrices and the trace takes finitely many values.  For unitary
matrices the trace is maximal only at `1`, so in a compact Lie group the central elements of the
commutator subgroup contain no connected set with two points.

## Main results

* `Goldman.CompactErgodicity.pow_factorial_eq_one_of_isRoot_charpoly`: the roots of unity.
* `Goldman.CompactErgodicity.subsingleton_of_subset_center_inter_commutator`: the connected sets.
-/

open Matrix Set
open scoped Manifold ContDiff ComplexOrder

noncomputable section

namespace Goldman.CompactErgodicity

variable {G : Type*} [Group G]

/-- The eigenvalues of a central element of the commutator subgroup are roots of unity of bounded
order. -/
theorem pow_factorial_eq_one_of_isRoot_charpoly {N : ℕ} (ι : G →* Matrix (Fin N) (Fin N) ℂ)
    {z : G} (hc : z ∈ Subgroup.center G) (hz : z ∈ commutator G) {l : ℂ}
    (hl : (ι z).charpoly.IsRoot l) : l ^ N.factorial = 1 := by
  let f : Module.End ℂ (Fin N → ℂ) := Matrix.toLinAlgEquiv' (ι z)
  let W := f.eigenspace l
  have hev : f.HasEigenvalue l := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    exact (AlgEquiv.spectrum_eq Matrix.toLinAlgEquiv' (ι z)).symm ▸
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 hl
  have hinv : ∀ k, ∀ w ∈ W, Matrix.toLinAlgEquiv' (ι k) w ∈ W := fun k w hw => by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    show (f * Matrix.toLinAlgEquiv' (ι k)) w = _
    rw [← map_mul, ← map_mul, ← Subgroup.mem_center_iff.1 hc k, map_mul, map_mul,
      Module.End.mul_apply, hw, map_smul]
  let r : G →* Module.End ℂ W :=
    { toFun := fun k => (Matrix.toLinAlgEquiv' (ι k)).restrict (hinv k)
      map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun w => Subtype.ext (by simp [map_mul]) }
  let χ : G →* ℂˣ := (LinearMap.det.comp r).toHomUnits
  have h1 : LinearMap.det (r z) = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker χ hz))
  have hrz : r z = l • LinearMap.id := LinearMap.ext fun w =>
    Subtype.ext (Module.End.mem_eigenspace_iff.1 w.2)
  rw [hrz, LinearMap.det_smul, LinearMap.det_id, mul_one] at h1
  have hpos : 0 < Module.finrank ℂ W :=
    Nat.pos_of_ne_zero fun h => hev (Submodule.finrank_eq_zero.1 h)
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hpos
    ((Submodule.finrank_le W).trans (Module.finrank_fin_fun ℂ).le)
  rw [hm, pow_mul, h1, one_pow]

variable [TopologicalSpace G]

/-- In a group of unitary matrices a preconnected set of central elements of the commutator
subgroup has at most one point. -/
theorem subsingleton_of_subset_center_inter_commutator_of_unitary [IsTopologicalGroup G] {N : ℕ}
    (ι : G →* Matrix (Fin N) (Fin N) ℂ) (hι : Continuous ι) (hinj : Function.Injective ι)
    (hu : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ) {s : Set G} (hs : IsPreconnected s)
    (hsub : s ⊆ (Subgroup.center G ⊓ commutator G : Subgroup G)) : s.Subsingleton := by
  intro a ha b hb
  let R : Set ℂ := {l | l ^ N.factorial = 1}
  have hR : R.Finite := by
    refine ((Polynomial.X ^ N.factorial - Polynomial.C (1 : ℂ)).finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_C_ne_zero N.factorial_pos 1)).subset fun l (hl : _ = _) => ?_
    simp [hl]
  let S : Set ℂ := (fun m : Sym R N => (m.1.map Subtype.val).sum) '' univ
  have hS : S.Finite := by
    have : Finite R := hR
    let _ : Fintype R := Fintype.ofFinite R
    let _ := Classical.decEq R
    exact finite_univ.image _
  let τ : G → ℂ := fun k => (ι (k * b⁻¹)).trace
  have hτS : τ '' s ⊆ S := by
    rintro _ ⟨k, hk, rfl⟩
    have hkb := (Subgroup.center G ⊓ commutator G).mul_mem (hsub hk)
      ((Subgroup.center G ⊓ commutator G).inv_mem (hsub hb))
    have hroot : ∀ l ∈ (ι (k * b⁻¹)).charpoly.roots, l ∈ R := fun l hl =>
      pow_factorial_eq_one_of_isRoot_charpoly ι hkb.1 hkb.2 (Polynomial.mem_roots'.1 hl).2
    refine ⟨⟨(ι (k * b⁻¹)).charpoly.roots.pmap Subtype.mk hroot, ?_⟩, mem_univ _, ?_⟩
    · rw [Multiset.card_pmap, IsAlgClosed.card_roots_eq_natDegree,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    · dsimp only [τ]
      rw [Matrix.trace_eq_sum_roots_charpoly, Multiset.map_pmap, Multiset.pmap_eq_map,
        Multiset.map_id']
  have hτ : Continuous τ := (hι.comp (continuous_mul_const b⁻¹)).matrix_trace
  have hab : τ a = τ b := hS.countable.isTotallyDisconnected _ hτS (hs.image τ hτ.continuousOn)
    (mem_image_of_mem τ ha) (mem_image_of_mem τ hb)
  set M := ι (a * b⁻¹)
  have htr : M.trace = (N : ℂ) := by
    rw [show M.trace = τ a from rfl, hab]
    simp only [τ, mul_inv_cancel, map_one, trace_one, Fintype.card_fin]
  have hM : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.1 (hu _)
  have h0 : ((M - 1)ᴴ * (M - 1)).trace = 0 := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, hM, mul_one, one_mul,
      trace_sub, trace_sub, trace_sub, trace_conjTranspose, htr, trace_one, Fintype.card_fin,
      Complex.star_def, Complex.conj_natCast]
    ring
  refine eq_of_mul_inv_eq_one (hinj ?_)
  rw [map_one]
  exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 h0)

/-- **Central products of commutators.** In a compact Lie group a preconnected set of central
elements of the commutator subgroup has at most one point. -/
theorem subsingleton_of_subset_center_inter_commutator (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [T2Space G] {s : Set G} (hs : IsPreconnected s)
    (hsub : s ⊆ (Subgroup.center G ⊓ commutator G : Subgroup G)) : s.Subsingleton := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨N, ι, hι, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  exact subsingleton_of_subset_center_inter_commutator_of_unitary ι hι hinj hu hs hsub

end Goldman.CompactErgodicity
