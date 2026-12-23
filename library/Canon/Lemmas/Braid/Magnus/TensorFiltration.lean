/-
The filtration of the tensor square of the group algebra of pure braids.
-/
import Canon.Lemmas.Braid.UniversalVassiliev
import Canon.Lemmas.ChordDiagram.Horizontal
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Universal Vassiliev invariants and the tensor square of the group algebra

The tensor square of the group algebra of the pure braid group is filtered by the sums of the
products of powers of the augmentation ideal with a given total exponent, and the tensor square
of the algebra of horizontal chord diagrams by the total degree. The tensor square of a universal
Vassiliev invariant respects and detects the filtration, so it decides which elements of the
completed group algebra are group-like or primitive.

## Main results

* `Braid.augTensor k G n`: the filtration.
* `Braid.IsUniversalVassiliev.tensorTerm_eq_zero`,
  `Braid.IsUniversalVassiliev.mem_augTensor_of_tensorTerm_eq_zero`.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram GradedCompletion
open TensorProduct

namespace Braid

variable (k : Type*) [Field k]

/-- The elements of the tensor square of a group algebra of total exponent at least `n`. -/
noncomputable def augTensor (G : Type*) [Group G] (n : ℕ) :
    Submodule k (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) :=
  ⨆ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    Submodule.map₂ (TensorProduct.mk k _ _) (augPow k G p.1) (augPow k G p.2)

variable {k}

/-- A product of elements of two powers of the augmentation ideal. -/
theorem tmul_mem_augTensor {G : Type*} [Group G] {i j n : ℕ} (h : n ≤ i + j)
    {a b : MonoidAlgebra k G} (ha : a ∈ augPow k G i) (hb : b ∈ augPow k G j) :
    a ⊗ₜ[k] b ∈ augTensor k G n := by
  have hmem : (min i n, n - min i n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp only; omega)
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hmem
    (Submodule.apply_mem_map₂ _ (augPow_antitone _ _ (min_le_left i n) ha)
      (augPow_antitone _ _ (by omega) hb)))

variable {m : ℕ} {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}

/-- The term of total degree `d` of the tensor square of the linear extension of `Z`. -/
noncomputable def tensorTerm
    (Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)) (d : ℕ) :
    MonoidAlgebra k ↥(PureBraidGroup m) ⊗[k] MonoidAlgebra k ↥(PureBraidGroup m) →ₗ[k]
      HorizontalAlgebra k m ⊗[k] HorizontalAlgebra k m :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, TensorProduct.map
    (component (HorizontalAlgebra.gradedPart k m) p.1 ∘ₗ lin k Z)
    (component (HorizontalAlgebra.gradedPart k m) p.2 ∘ₗ lin k Z)

/-- The term of total degree `d` of a tensor of two elements. -/
theorem tensorTerm_tmul (d : ℕ) (a b : MonoidAlgebra k ↥(PureBraidGroup m)) :
    tensorTerm Z d (a ⊗ₜ[k] b) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
      component (HorizontalAlgebra.gradedPart k m) p.1 (lin k Z a) ⊗ₜ[k]
        component (HorizontalAlgebra.gradedPart k m) p.2 (lin k Z b) := by
  simp [tensorTerm, LinearMap.sum_apply]

namespace IsUniversalVassiliev

/-- The tensor square respects the filtrations. -/
theorem tensorTerm_eq_zero (hZ : IsUniversalVassiliev Z) {d n : ℕ} (hd : d < n)
    {z : MonoidAlgebra k ↥(PureBraidGroup m) ⊗[k] MonoidAlgebra k ↥(PureBraidGroup m)}
    (hz : z ∈ augTensor k ↥(PureBraidGroup m) n) : tensorTerm Z d z = 0 := by
  suffices h : augTensor k ↥(PureBraidGroup m) n ≤ LinearMap.ker (tensorTerm Z d) from h hz
  refine iSup₂_le fun q hq => Submodule.map₂_le.mpr fun a ha b hb => ?_
  rw [LinearMap.mem_ker, TensorProduct.mk_apply, tensorTerm_tmul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rcases Nat.lt_or_ge p.1 q.1 with h | h
  · rw [mem_degreeGE.1 (hZ.lin_mem_degreeGE ha) _ h, zero_tmul]
  · rw [mem_degreeGE.1 (hZ.lin_mem_degreeGE hb) p.2 (by omega), tmul_zero]

/-- In each degree the leading term has a linear section into the power of the augmentation
ideal. -/
theorem exists_leading_section (hZ : IsUniversalVassiliev Z) (i : ℕ) :
    ∃ s : HorizontalAlgebra k m →ₗ[k] MonoidAlgebra k ↥(PureBraidGroup m),
      (∀ D, s D ∈ augPow k ↥(PureBraidGroup m) i) ∧
      (∀ a ∈ augPow k ↥(PureBraidGroup m) i,
        a - s (component (HorizontalAlgebra.gradedPart k m) i (lin k Z a)) ∈
          augPow k ↥(PureBraidGroup m) (i + 1)) ∧
      ∀ e, e ≠ i → ∀ D ∈ HorizontalAlgebra.gradedPart k m e, s D = 0 := by
  let lead : ↥(augPow k ↥(PureBraidGroup m) i) →ₗ[k] ↥(HorizontalAlgebra.gradedPart k m i) :=
    ((component (HorizontalAlgebra.gradedPart k m) i ∘ₗ lin k Z).domRestrict _).codRestrict _
      fun _ => component_mem i _
  have hlead : Function.Surjective lead := fun D => by
    obtain ⟨x, hx, hx'⟩ := exists_leading_eq (k := k) D.2
    exact ⟨⟨x, hx⟩, Subtype.ext ((hZ.component_lin_eq_leading hx).trans hx')⟩
  obtain ⟨r, hr⟩ := lead.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hlead)
  let proj : HorizontalAlgebra k m →ₗ[k] ↥(HorizontalAlgebra.gradedPart k m i) :=
    (GradedAlgebra.proj (HorizontalAlgebra.gradedPart k m) i).codRestrict _
      fun _ => Subtype.coe_prop _
  refine ⟨(augPow k ↥(PureBraidGroup m) i).subtype ∘ₗ r ∘ₗ proj, fun D => Subtype.coe_prop _,
    fun a ha => ?_, fun e he D hD => ?_⟩
  · have hp : proj (component (HorizontalAlgebra.gradedPart k m) i (lin k Z a)) = lead ⟨a, ha⟩ :=
      Subtype.ext (DirectSum.decompose_of_mem_same _ (component_mem i _))
    have hr' := LinearMap.congr_fun hr (lead ⟨a, ha⟩)
    refine mem_augPow_succ_of_leading_eq_zero (sub_mem ha (Subtype.coe_prop _)) ?_
    have hs' : ((augPow k ↥(PureBraidGroup m) i).subtype ∘ₗ r ∘ₗ proj)
        (component (HorizontalAlgebra.gradedPart k m) i (lin k Z a)) ∈
          augPow k ↥(PureBraidGroup m) i := Subtype.coe_prop _
    rw [← hZ.component_lin_eq_leading (sub_mem ha hs')]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hr').symm
  · have hp : proj D = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne _ hD he)
    simp [hp]

/-- The tensor square detects the filtration. -/
theorem mem_augTensor_of_tensorTerm_eq_zero (hZ : IsUniversalVassiliev Z) {n : ℕ}
    {z : MonoidAlgebra k ↥(PureBraidGroup m) ⊗[k] MonoidAlgebra k ↥(PureBraidGroup m)}
    (h : ∀ d < n, tensorTerm Z d z = 0) : z ∈ augTensor k ↥(PureBraidGroup m) n := by
  induction n with
  | zero =>
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a b =>
      exact tmul_mem_augTensor (i := 0) (j := 0) (Nat.zero_le _) Submodule.mem_top Submodule.mem_top
    | add u v hu hv =>
      exact add_mem (hu fun _ hd => absurd hd (Nat.not_lt_zero _))
        (hv fun _ hd => absurd hd (Nat.not_lt_zero _))
  | succ n ih =>
    have hz := ih fun d hd => h d (hd.trans (Nat.lt_succ_self n))
    choose s hs hsub hzero using hZ.exists_leading_section
    let S : HorizontalAlgebra k m ⊗[k] HorizontalAlgebra k m →ₗ[k]
        MonoidAlgebra k ↥(PureBraidGroup m) ⊗[k] MonoidAlgebra k ↥(PureBraidGroup m) :=
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, TensorProduct.map (s p.1) (s p.2)
    suffices H : augTensor k ↥(PureBraidGroup m) n ≤
        (augTensor k ↥(PureBraidGroup m) (n + 1)).comap
          (LinearMap.id - S ∘ₗ tensorTerm Z n) by
      have h2 := H hz
      simpa [h n (Nat.lt_succ_self n)] using h2
    refine iSup₂_le fun q hq => Submodule.map₂_le.mpr fun a ha b hb => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    set A := component (HorizontalAlgebra.gradedPart k m) q.1 (lin k Z a)
    set B := component (HorizontalAlgebra.gradedPart k m) q.2 (lin k Z b)
    have hD : tensorTerm Z n (a ⊗ₜ[k] b) = A ⊗ₜ[k] B := by
      rw [tensorTerm_tmul]
      refine Finset.sum_eq_single q (fun p hp hne => ?_) fun hn => absurd hq hn
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Nat.lt_or_ge p.1 q.1 with h | h
      · rw [mem_degreeGE.1 (hZ.lin_mem_degreeGE ha) _ h, zero_tmul]
      · have h' : p.2 < q.2 := by
          by_contra h'
          exact hne (Prod.ext (by omega) (by omega))
        rw [mem_degreeGE.1 (hZ.lin_mem_degreeGE hb) _ h', tmul_zero]
    have hS : S (A ⊗ₜ[k] B) = s q.1 A ⊗ₜ[k] s q.2 B := by
      simp only [S, LinearMap.sum_apply, TensorProduct.map_tmul]
      refine Finset.sum_eq_single q (fun p hp hne => ?_) fun hn => absurd hq hn
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have h1 : q.1 ≠ p.1 := fun e => hne (Prod.ext e.symm (by omega))
      rw [hzero p.1 q.1 h1 A (component_mem _ _), zero_tmul]
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
      LinearMap.comp_apply, TensorProduct.mk_apply, hD, hS]
    have e : a ⊗ₜ[k] b - s q.1 A ⊗ₜ[k] s q.2 B =
        (a - s q.1 A) ⊗ₜ[k] b + s q.1 A ⊗ₜ[k] (b - s q.2 B) := by
      rw [sub_tmul, tmul_sub]
      abel
    rw [e]
    exact add_mem (tmul_mem_augTensor (by omega) (hsub _ a ha) hb)
      (tmul_mem_augTensor (by omega) (hs _ _) (hsub _ b hb))

end IsUniversalVassiliev

end Braid
