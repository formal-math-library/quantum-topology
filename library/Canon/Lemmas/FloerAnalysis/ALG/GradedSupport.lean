/-
Degrees on a homology carried by a graded set of generators.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Degrees from a graded set of generators

Let a set of generators of a differential module be closed under the differential, carry the
homology and have an integer function on it.  The classes of the cycles at generators of one value
form the part of that degree.  A chain map whose terms between two such sets change the function
by one number shifts these parts by that number.

## Main definitions

* `FloerAnalysis.degreePart`: the classes of one degree.

## Main results

* `FloerAnalysis.map_degreePart_le`: a homogeneous chain map shifts degrees.
* `FloerAnalysis.exists_entry_of_homologyMap_ne_zero`: a map that is not zero has a term.
* `FloerAnalysis.map_degreePart_equiv`: degrees along an isomorphism of generators.
-/

namespace FloerAnalysis

open HeegaardFloer Finsupp

variable {X Y : Type*} {δ : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  {δ' : (Y →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)}

/-- The classes of the cycles at the generators of `T` of value `j`. -/
noncomputable def degreePart (δ : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) (T : Set X)
    (gr : X → ℤ) (j : ℤ) :
    Submodule (ZMod 2) (differentialHomology δ) :=
  ((Finsupp.supported (ZMod 2) (ZMod 2) {x | x ∈ T ∧ gr x = j}).comap
    (LinearMap.ker δ).subtype).map (homologyMk δ)

/-- The class of a cycle at generators of one value lies in that degree. -/
theorem homologyMk_mem_degreePart {T : Set X} {gr : X → ℤ} {j : ℤ} {c : LinearMap.ker δ}
    (hc : ∀ x, c.1 x ≠ 0 → x ∈ T ∧ gr x = j) : homologyMk δ c ∈ degreePart δ T gr j :=
  ⟨c, (Finsupp.mem_supported (ZMod 2) _).2 fun x hx => hc x (Finsupp.mem_support_iff.1 hx), rfl⟩

/-- The part in a set that the differential does not mix with its complement commutes with it. -/
theorem filter_apply_of_closed {T : Set X} [DecidablePred (· ∈ T)]
    (hclosed : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → (x ∈ T ↔ y ∈ T)) (c : X →₀ ZMod 2) :
    δ (c.filter (· ∈ T)) = (δ c).filter (· ∈ T) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, filter_zero, map_zero]
  | add f g hf hg => rw [filter_add, map_add, map_add, filter_add, hf, hg]
  | single x r =>
    rw [← mul_one r, ← smul_eq_mul, ← smul_single, filter_smul, map_smul, map_smul, filter_smul]
    congr 1
    by_cases hx : x ∈ T
    · rw [filter_single_of_pos _ hx]
      refine ((filter_eq_self_iff _ _).2 fun y hy => ?_).symm
      exact (hclosed x y hy).1 hx
    · rw [filter_single_of_neg _ hx, map_zero]
      refine ((filter_eq_zero_iff _ _).2 fun y hy => ?_).symm
      by_contra hne
      exact hx ((hclosed x y hne).2 hy)

variable {T : Set Y} [DecidablePred (· ∈ T)]
  (hclosed : ∀ x y, δ' (Finsupp.single x 1) y ≠ 0 → (x ∈ T ↔ y ∈ T))
  (hsupp : ∀ c, δ' c = 0 → ∃ c', (∀ x, c' x ≠ 0 → x ∈ T) ∧ δ' c' = 0 ∧
    c' - c ∈ LinearMap.range δ')

include hclosed hsupp

/-- A cycle is homologous to its part in a closed set that carries the homology. -/
theorem homologyMk_eq_filter (c : LinearMap.ker δ') :
    homologyMk δ' c = homologyMk δ' ⟨c.1.filter (· ∈ T), by
      rw [LinearMap.mem_ker, filter_apply_of_closed hclosed, LinearMap.mem_ker.1 c.2,
        filter_zero]⟩ := by
  obtain ⟨c', hc', -, b, hb⟩ := hsupp c c.2
  rw [homologyMk_eq_iff]
  refine ⟨b.filter (· ∈ T) - b, ?_⟩
  rw [map_sub, filter_apply_of_closed hclosed, hb, filter_sub,
    (filter_eq_self_iff _ _).2 hc']
  change c' - c.1.filter (· ∈ T) - (c' - c.1) = c.1 - c.1.filter (· ∈ T)
  abel

variable {S : Set X} {gr : X → ℤ} {gr' : Y → ℤ}
  (f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (hf : f ∘ₗ δ = δ' ∘ₗ f)

/-- **A homogeneous chain map shifts degrees.** -/
theorem map_degreePart_le {σ : ℤ}
    (hσ : ∀ x ∈ S, ∀ y ∈ T, f (Finsupp.single x 1) y ≠ 0 → gr' y = gr x + σ) (j : ℤ) :
    (degreePart δ S gr j).map (homologyMap f hf) ≤ degreePart δ' T gr' (j + σ) := by
  classical
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  rw [homologyMap_homologyMk, homologyMk_eq_filter hclosed hsupp]
  refine homologyMk_mem_degreePart fun y hy => ?_
  change (f c.1).filter (· ∈ T) y ≠ 0 at hy
  rw [Finsupp.filter_apply] at hy
  split_ifs at hy with hyT
  · refine ⟨hyT, ?_⟩
    rw [Counts.apply_eq_sum_support] at hy
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨hxS, hxj⟩ := (Finsupp.mem_supported (ZMod 2) _).1 hc hx
    rw [hσ x hxS y hyT (right_ne_zero_of_mul hne), hxj]
  · exact absurd rfl hy

/-- **A map that is not zero on a degree has a term there.** -/
theorem exists_entry_of_homologyMap_ne_zero {j : ℤ} {a : differentialHomology δ}
    (ha : a ∈ degreePart δ S gr j) (hne : homologyMap f hf a ≠ 0) :
    ∃ x ∈ S, ∃ y ∈ T, gr x = j ∧ f (Finsupp.single x 1) y ≠ 0 := by
  classical
  obtain ⟨c, hc, rfl⟩ := ha
  rw [homologyMap_homologyMk, homologyMk_eq_filter hclosed hsupp] at hne
  by_contra hno
  push Not at hno
  refine hne ((homologyMk_eq_zero_iff).2 ?_)
  have h0 : (f c.1).filter (· ∈ T) = 0 := (filter_eq_zero_iff _ _).2 fun y hy => by
    rw [Counts.apply_eq_sum_support]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hxS, hxj⟩ := (Finsupp.mem_supported (ZMod 2) _).1 hc hx
    rw [hno x hxS y hy hxj, mul_zero]
  show (f c.1).filter (· ∈ T) ∈ _
  rw [h0]
  exact Submodule.zero_mem _

omit hclosed hsupp in
/-- Degrees along an isomorphism of the generators. -/
theorem map_degreePart_equiv (e : X ≃ Y)
    (he : (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).toLinearMap ∘ₗ δ =
      δ' ∘ₗ (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).toLinearMap)
    (T : Set Y) (gr : Y → ℤ) (j : ℤ) :
    (degreePart δ (e ⁻¹' T) (gr ∘ e) j).map (homologyEquivOfEquiv _ he).toLinearMap =
      degreePart δ' T gr j := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine homologyMk_mem_degreePart (c := ⟨_, mem_ker_of_chainMap _ he c⟩) fun y hy => ?_
    change Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e c.1 y ≠ 0 at hy
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] at hy
    simpa using (Finsupp.mem_supported (ZMod 2) _).1 hc (Finsupp.mem_support_iff.2 hy)
  · rintro _ ⟨c, hc, rfl⟩
    have hcyc : δ ((Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).symm c.1) = 0 := by
      apply (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).injective
      have h := LinearMap.congr_fun he ((Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).symm c.1)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
      rw [h, map_zero]
      exact LinearMap.mem_ker.1 c.2
    refine ⟨homologyMk δ ⟨_, hcyc⟩, homologyMk_mem_degreePart fun x hx => ?_, ?_⟩
    · change (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).symm c.1 x ≠ 0 at hx
      rw [Finsupp.domLCongr_symm, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply, Equiv.symm_symm] at hx
      exact (Finsupp.mem_supported (ZMod 2) _).1 hc (Finsupp.mem_support_iff.2 hx)
    · refine congrArg (homologyMk δ') (Subtype.ext ?_)
      exact (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).apply_symm_apply c.1

end FloerAnalysis
