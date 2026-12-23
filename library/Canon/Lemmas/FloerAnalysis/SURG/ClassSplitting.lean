/-
The homology of a complex whose differential respects labels of the generators.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.FloerAnalysis.ALG.LabelledSum
import Canon.Lemmas.FloerAnalysis.ALG.LevelPieces
import Canon.Lemmas.Homology.DifferentialModule
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Splitting by the labels of the generators

When every non-zero entry of the differential of a finitely generated complex joins generators
with one label, the homology is the product of the homologies of the label classes.  A class with
an odd number of generators has homology of odd dimension.  This is how the `Spin^c` classes of
the generators enter the count of the hat homology of a surgery.

## Main results

* `FloerAnalysis.Surgery.finrank_differentialHomology_eq_sum_classes`.
* `FloerAnalysis.Surgery.odd_finrank_classHomology`.
-/

open HeegaardFloer Finsupp Module

namespace FloerAnalysis.Surgery

open LabelledSum

variable {G L : Type*} {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {lab : G → L}

/-- The homology of a sum of finitely many differentials is the product of their homologies. -/
theorem nonempty_differentialHomology_sum_equiv {ι : Type*} [Fintype ι] {α : ι → Type*}
    (φ : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (α i →₀ ZMod 2)) :
    Nonempty (differentialHomology (LabelledSum.sum φ) ≃ₗ[ZMod 2]
      ∀ i, differentialHomology (φ i)) := by
  classical
  have hc : ∀ i, proj α i ∘ₗ LabelledSum.sum φ = φ i ∘ₗ proj α i := fun i =>
    LinearMap.ext (proj_sum φ i)
  let Ψ := LinearMap.pi fun i => homologyMap (proj α i) (hc i)
  have hall : ∀ v : (Σ j, α j) →₀ ZMod 2, v = ∑ i, incl α i (proj α i v) := fun v =>
    eq_sum_incl v _ fun p _ => Finset.mem_univ p.1
  refine ⟨LinearEquiv.ofBijective Ψ ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hcz
    obtain ⟨v, rfl⟩ := homologyMk_surjective _ c
    have h : ∀ i, ∃ u, φ i u = proj α i v := fun i => by
      have h1 : homologyMap (proj α i) (hc i) (homologyMk _ v) = 0 :=
        congrFun (LinearMap.mem_ker.1 hcz) i
      rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at h1
      exact h1
    choose u hu using h
    rw [Submodule.mem_bot, homologyMk_eq_zero_iff]
    exact ⟨∑ i, incl α i (u i), by simp only [map_sum, sum_incl, hu]; exact (hall v.1).symm⟩
  · intro c
    choose z hz using fun i => homologyMk_surjective (φ i) (c i)
    have hd : LabelledSum.sum φ (∑ i, incl α i (z i).1) = 0 := by
      simp only [map_sum, sum_incl, LinearMap.mem_ker.1 (z _).2, map_zero, Finset.sum_const_zero]
    refine ⟨homologyMk _ ⟨∑ i, incl α i (z i).1, LinearMap.mem_ker.2 hd⟩, funext fun i => ?_⟩
    simp only [Ψ, LinearMap.pi_apply]
    rw [homologyMap_homologyMk, ← hz i]
    congr 1
    refine Subtype.ext ?_
    show proj α i (∑ j, incl α j (z j).1) = (z i).1
    rw [map_sum, Finset.sum_eq_single i (fun j _ hji => proj_incl_of_ne hji.symm _)
      (fun h => absurd (Finset.mem_univ i) h), proj_incl]

/-- **The homology is the sum over the labels.** -/
theorem finrank_differentialHomology_eq_sum_classes [Finite G] [Fintype L]
    (hlab : ∀ x y, δ (single x 1) y ≠ 0 → lab y = lab x) :
    finrank (ZMod 2) (differentialHomology δ) =
      ∑ l, finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l} δ)) := by
  classical
  let α : L → Type _ := fun l => {x : G // lab x ∈ ({l} : Set L)}
  let e : (Σ l, α l) ≃ G :=
    { toFun := fun p => p.2.1
      invFun := fun x => ⟨lab x, x, rfl⟩
      left_inv := fun ⟨l, x, hx⟩ => by obtain rfl : lab x = l := hx; rfl
      right_inv := fun x => rfl }
  obtain ⟨Φ⟩ := nonempty_differentialHomology_sum_equiv (α := α)
    fun l => levelComponent lab lab {l} δ
  have hconj : (Finsupp.domLCongr (R := ZMod 2) e).toLinearMap ∘ₗ
      LabelledSum.sum (fun l => levelComponent lab lab {l} δ) =
        δ ∘ₗ (Finsupp.domLCongr (R := ZMod 2) e).toLinearMap := by
    refine Counts.ext_entries fun p y => ?_
    obtain ⟨⟨l, x⟩, rfl⟩ : ∃ q, q = p := ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single,
      Equiv.symm_apply_apply]
    rw [show single (⟨l, x⟩ : Σ l, α l) (1 : ZMod 2) = incl α l (single x 1) by
      simp [incl], sum_incl]
    obtain ⟨m, z⟩ := q
    by_cases hml : m = l
    · subst hml
      rw [incl_apply, levelComponent_single]
      rfl
    · rw [incl_apply_of_ne hml]
      symm
      by_contra hne
      exact hml (z.2.symm.trans ((hlab _ _ hne).trans x.2))
  have := (homologyEquivOfEquiv _ hconj).finrank_eq
  rw [← this, Φ.finrank_eq]
  have hfin : ∀ l, Module.Finite (ZMod 2) (differentialHomology (levelComponent lab lab {l} δ)) :=
    fun l => finite_differentialHomology _
  exact finrank_pi_fintype (ZMod 2)

/-- The part of a labelled differential on one class squares to zero. -/
theorem classMap_sq (hlab : ∀ x y, δ (single x 1) y ≠ 0 → lab y = lab x) (hd : δ ∘ₗ δ = 0)
    (l : L) : levelComponent lab lab {l} δ ∘ₗ levelComponent lab lab {l} δ = 0 := by
  classical
  refine Counts.ext_entries fun x z => ?_
  have h0 : δ (δ (single (x : G) 1)) (z : G) = 0 := by rw [← LinearMap.comp_apply, hd]; rfl
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.zero_apply,
    Counts.apply_eq_sum_support, ← h0, Counts.apply_eq_sum_support δ]
  refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn (fun y hy => ?_)
    (fun y hy hne => ?_) fun y _ => ?_
  · rw [Finset.mem_coe, mem_support_iff, levelComponent_single] at hy
    exact mem_support_iff.2 hy
  · rw [mem_support_iff] at hy
    have hyl : lab y ∈ ({l} : Set L) := (hlab _ _ hy).trans x.2
    exact absurd ⟨⟨y, hyl⟩, mem_support_iff.2 (by rwa [levelComponent_single]), rfl⟩ hne
  · rw [levelComponent_single, levelComponent_single]

/-- A class with an odd number of generators has homology of odd dimension. -/
theorem odd_finrank_classHomology [Finite G]
    (hlab : ∀ x y, δ (single x 1) y ≠ 0 → lab y = lab x) (hd : δ ∘ₗ δ = 0) {l : L}
    (hodd : Odd (Nat.card {x : G // lab x ∈ ({l} : Set L)})) :
    Odd (finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l} δ))) := by
  have := Fintype.ofFinite {x : G // lab x ∈ ({l} : Set L)}
  have h := DifferentialModule.finrank_homology_add _ (classMap_sq hlab hd l)
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card] at h
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k - finrank (ZMod 2) (LinearMap.range (levelComponent lab lab {l} δ)), ?_⟩
  change finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l} δ)) + _ = _ at h
  omega

end FloerAnalysis.Surgery
