/-
The type and the first homology of the torus without `n` open discs.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Paths
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.MapCoefficients
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TorusType
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-!
# The type of the torus without discs

The torus without `n` open discs is a surface of genus one with `n` boundary circles, so its first
homology is free, of rank `n + 1` if `n > 0` and of rank `2` if `n = 0`.

## Main results

* `ComplementaryLemmas.TorusFrame.isOfType_holed`
* `ComplementaryLemmas.TorusFrame.exists_linearEquiv`
-/

open Set Topology TorusWinding AlgebraicTopology CategoryTheory

noncomputable section

namespace ComplementaryLemmas.TorusFrame

variable {n : ℕ}

/-- The torus without `n` open discs has genus one and `n` boundary circles. -/
theorem isOfType_holed (n : ℕ) : Surface.IsOfType (Holed n) 1 n 0 := by
  let e : T2 ≃ₜ Surface.standard 1 := ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
    (AddCircle.homeomorphCircle one_ne_zero)).trans Surface.torusHomeomorphStandard
  let r : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let A (j : Fin n) : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (1 / 4 : ℂ) (by norm_num)).trans
    (Homeomorph.addLeft ((j : ℕ) + 1 : ℂ))
  have hA (j : Fin n) (v : EuclideanSpace ℝ (Fin 2)) :
      ‖A j (r v) - ((j : ℕ) + 1 : ℂ)‖ = 1 / 4 * ‖v‖ := by
    show ‖((j : ℕ) + 1 : ℂ) + 1 / 4 * r v - ((j : ℕ) + 1 : ℂ)‖ = _
    rw [add_sub_cancel_left, norm_mul, r.norm_map]
    norm_num
  refine ⟨fun j v => e (plane (A j (r v))), ∅, fun j => ?_, fun i j hij => ?_, fun j => by simp,
    rfl, ⟨e.sets ?_⟩⟩
  · exact e.isOpenEmbedding.comp (isOpenEmbedding_plane.comp
      ((A j).isOpenEmbedding.comp r.toHomeomorph.isOpenEmbedding))
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    have h1 : A j (r w) = A i (r v) := isOpenEmbedding_plane.injective (e.injective h)
    rw [mem_closedBall_zero_iff] at hv hw
    have h2 := hA i v
    have h3 := hA j w
    rw [h1] at h3
    have h4 := one_le_norm_sub (k := i) (l := j) fun h => hij (Fin.ext h)
    have h5 : ((i : ℕ) + 1 : ℂ) - ((j : ℕ) + 1) = (A i (r v) - ((j : ℕ) + 1)) -
        (A i (r v) - ((i : ℕ) + 1)) := by ring
    rw [h5] at h4
    linarith [norm_sub_le (A i (r v) - ((j : ℕ) + 1) : ℂ) (A i (r v) - ((i : ℕ) + 1))]
  · ext p
    rw [mem_preimage, mem_compl_iff, mem_compl_iff, not_iff_not]
    constructor
    · rintro ⟨z, ⟨k, hk⟩, rfl⟩
      have h1 : A k (r (r.symm ((A k).symm z))) = z := by
        rw [r.apply_symm_apply, Homeomorph.apply_symm_apply]
      refine .inl (mem_iUnion.2 ⟨k, r.symm ((A k).symm z), ?_, congrArg (fun z => e (plane z)) h1⟩)
      have h2 := hA k (r.symm ((A k).symm z))
      rw [h1] at h2
      rw [mem_ball_zero_iff]
      linarith
    · rintro (h | h)
      · obtain ⟨k, v, hv, h⟩ := mem_iUnion.1 h
        rw [mem_ball_zero_iff] at hv
        exact ⟨A k (r v), ⟨k, by rw [hA]; linarith⟩, e.injective h⟩
      · simp at h

/-- The first homology of the torus without `n` open discs is free of rank `2 + (n - 1)`. -/
theorem exists_linearEquiv (n : ℕ) :
    Nonempty (integralSingularHomology 1 (Holed n) ≃ₗ[ℤ] (Fin (2 * 1 + (n - 1)) → ℤ)) := by
  obtain ⟨r, ⟨E⟩, h1, h2⟩ := (isOfType_holed n).exists_addEquiv_abelianization (ground 0)
  have hr : r = 2 * 1 + (n - 1) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h2 h, h]
    · have := h1 h
      omega
  subst hr
  let F := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (ground (n := n) 0)
  let e := (singularHomologyMapIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) 1
    (ModuleCat.of ℤ (ULift.{0} ℤ))).app (TopCat.of (Holed n))
  exact ⟨(e.symm.addCommGroupIsoToAddEquiv.trans (F.symm.trans E)).toIntLinearEquiv⟩

end ComplementaryLemmas.TorusFrame
