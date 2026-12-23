/-
The homogeneous parts of families of elements of a complex of graded bimodules.
-/
import Canon.Lemmas.Soergel.KoszulGrading
import Canon.Soergel.Hochschild
import Canon.Soergel.HochschildHomology

/-!
# The homogeneous parts of Koszul chains

The differentials of the Koszul complexes of a complex of graded bimodules raise the internal degree
of the coefficients by two, so they commute with the projections onto the parts of the different
degrees.

## Main definitions

* `Checks.Hochschild.degreePart M a b`: the part of internal degree `a` and homological degree `b`
  of a family of elements.
-/

open Soergel BimoduleComplex

noncomputable section

namespace Checks.Hochschild

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The part of internal degree `a` and homological degree `b` of an element. -/
def part (a b : ℤ) : Module.End k M.carrier :=
  Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b)

/-- The part of internal degree `a` and homological degree `b` of a family of elements. -/
def degreePart (a b : ℤ) : Module.End k (Finset (Fin n) → M.carrier) :=
  (part M a b).compLeft (Finset (Fin n))

variable {M}

/-- The part of given degrees of an element has these degrees. -/
theorem part_mem (a b : ℤ) (m : M.carrier) : part M a b m ∈ M.piece a b :=
  Internal.proj_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b) m

/-- An element of given degrees is its own part of these degrees. -/
theorem part_of_mem {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) : part M a b m = m :=
  Internal.proj_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal hm

/-- An element has no part of another internal degree than its own. -/
theorem part_of_mem_ne {a a' b : ℤ} (h : a ≠ a') {m : M.carrier} (hm : m ∈ M.piece a' b) :
    part M a b m = 0 :=
  Internal.proj_of_mem_ne (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (j := (a', b))
    (fun he => h (congrArg Prod.fst he)) hm

/-- The operator `theta i` takes the part of internal degree `a` of an element to the part of degree
`a + 2` of its image. -/
theorem theta_part (i : Fin n) (a b : ℤ) (m : M.carrier) :
    M.theta i (part M a b m) = part M (a + 2) b (M.theta i m) :=
  (Internal.proj_apply_of_mapsTo (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (f := M.theta i)
    (Equiv.prodCongr (Equiv.addRight 2) (Equiv.refl ℤ))
    (fun p m hm => sub_mem (M.xl_mem i p.1 p.2 m hm) (M.xr_mem i p.1 p.2 m hm)) (a, b) m).symm

/-- An element of a term is the sum of its homogeneous parts. -/
theorem exists_sum_part {b : ℤ} {m : M.carrier} (hm : m ∈ ⨆ a, M.piece a b) :
    ∃ s : Finset ℤ, ∀ t, s ⊆ t → ∑ a ∈ t, part M a b m = m := by
  classical
  induction hm using Submodule.iSup_induction' with
  | mem a m hm =>
    refine ⟨{a}, fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem a (ht (by simp)) fun a' _ h => part_of_mem_ne h hm,
      part_of_mem hm]
  | zero => exact ⟨∅, fun t _ => by simp⟩
  | add m m' _ _ h h' =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨s', hs'⟩ := h'
    refine ⟨s ∪ s', fun t ht => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]

/-- A family of elements of a term is the sum of its homogeneous parts. -/
theorem exists_sum_degreePart {b : ℤ} {φ : Finset (Fin n) → M.carrier}
    (hφ : ∀ I, φ I ∈ ⨆ a, M.piece a b) : ∃ s : Finset ℤ, ∑ a ∈ s, degreePart M a b φ = φ := by
  classical
  choose s hs using fun I => exists_sum_part (hφ I)
  refine ⟨Finset.univ.biUnion s, funext fun I => ?_⟩
  rw [Finset.sum_apply]
  exact hs I _ (Finset.subset_biUnion_of_mem s (Finset.mem_univ I))

/-- The differential of the Koszul cochains raises the internal degree of the values by two. -/
theorem koszulD_degreePart (a b : ℤ) (φ : Finset (Fin n) → M.carrier) :
    M.koszulD (degreePart M a b φ) = degreePart M (a + 2) b (M.koszulD φ) := by
  funext I
  simp only [koszulD, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, degreePart, LinearMap.compLeft_apply,
    Function.comp_apply, map_sum, map_zsmul, theta_part]

/-- The differential of the Koszul chains raises the internal degree of the coefficients by two. -/
theorem hochschildDiff_degreePart (a b : ℤ) (φ : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (degreePart M a b φ) = degreePart M (a + 2) b (M.hochschildDiff φ) := by
  funext J
  refine (Finset.sum_congr rfl fun i _ =>
    congrArg (_ • ·) (theta_part i a b (φ (insert i J)))).trans ?_
  simp only [hochschildDiff, koszulDiff, degreePart, LinearMap.compLeft_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply, map_sum, map_zsmul]
  rfl

end Checks.Hochschild
