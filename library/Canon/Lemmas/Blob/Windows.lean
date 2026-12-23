import Canon.Lemmas.Blob.Oriented
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.List.Basic

/-! # Contracting blob chains by windows

A window is a large blob `A`, a predicate singling out the blobs inside it, and a linear map `π`
composing the labels inside it. Adjoining the window, with coefficient `x - π x` when it has no
blob inside, is a homotopy between the identity and the projection keeping only the configurations
with no blob in the window and applying `π` to them. Applying this to finitely many windows that
contain all blobs shows that a cycle bounds.
-/

namespace BlobComplex

open Finsupp

variable {k β F : Type*} [CommRing k] [LinearOrder β] [AddCommGroup F] [Module k F]

open Classical in
/-- The coefficient of the new blob when a window is adjoined to a configuration. -/
noncomputable def windowLabel (inside : β → Prop) (π : F →ₗ[k] F) (S : Finset β) : F →ₗ[k] F :=
  if ∃ b ∈ S, inside b then LinearMap.id else LinearMap.id - π

/-- The homotopy adjoining a window. -/
noncomputable def windowHomotopy (A : β) (inside : β → Prop) (π : F →ₗ[k] F) :
    (Finset β →₀ F) →ₗ[k] (Finset β →₀ F) :=
  (insertVertex k F A).comp
    (Finsupp.lsum k fun S : Finset β ↦ (Finsupp.lsingle S).comp (windowLabel inside π S))

open Classical in
/-- The projection to configurations without a blob in the window, composing the labels there. -/
noncomputable def windowProjection (inside : β → Prop) (π : F →ₗ[k] F) :
    (Finset β →₀ F) →ₗ[k] (Finset β →₀ F) :=
  Finsupp.lsum k fun S : Finset β ↦
    if ∃ b ∈ S, inside b then 0 else (Finsupp.lsingle S).comp π

/-- The homotopy on a single configuration. -/
theorem windowHomotopy_single (A : β) (inside : β → Prop) (π : F →ₗ[k] F) (S : Finset β) (x : F) :
    windowHomotopy A inside π (single S x) =
      insertVertex k F A (single S (windowLabel inside π S x)) := by
  simp [windowHomotopy]

open Classical in
/-- The projection evaluated at a configuration. -/
theorem windowProjection_apply (inside : β → Prop) (π : F →ₗ[k] F) (c : Finset β →₀ F)
    (S : Finset β) :
    windowProjection inside π c S = if ∃ b ∈ S, inside b then 0 else π (c S) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single T x =>
    rw [windowProjection, Finsupp.lsum_single]
    by_cases h : T = S
    · subst h
      split_ifs <;> simp
    · split_ifs <;> simp [h]

/-- Adjoining a window is a homotopy between the identity and the projection, provided `π` kills
the coefficients of configurations with exactly one blob inside. -/
theorem boundary_windowHomotopy (A : β) (inside : β → Prop) (π : F →ₗ[k] F) (c : Finset β →₀ F)
    (hone : ∀ S, ∀ b ∈ S, inside b → (∀ b' ∈ S, b' ≠ b → ¬inside b') → π (c S) = 0) :
    boundary k β F (windowHomotopy A inside π c) + windowHomotopy A inside π (boundary k β F c) =
      c - windowProjection inside π c := by
  classical
  have key : ∀ (S : Finset β) (x : F),
      (∀ b ∈ S, inside b → (∀ b' ∈ S, b' ≠ b → ¬inside b') → π x = 0) →
      boundary k β F (windowHomotopy A inside π (single S x)) +
        windowHomotopy A inside π (boundary k β F (single S x)) =
      single S x - windowProjection inside π (single S x) := by
    intro S x hx
    have hb : windowHomotopy A inside π (boundary k β F (single S x)) =
        insertVertex k F A (boundary k β F (single S (windowLabel inside π S x))) := by
      rw [boundary_single, boundary_single, map_sum, map_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [windowHomotopy_single, ← map_smul]
      congr 2
      rw [map_smul, windowLabel, windowLabel]
      by_cases h : ∃ b ∈ S.erase v, inside b
      · obtain ⟨b, hb, hib⟩ := h
        rw [if_pos ⟨b, hb, hib⟩, if_pos ⟨b, Finset.mem_of_mem_erase hb, hib⟩]
        simp
      rw [if_neg h]
      push Not at h
      by_cases h' : ∃ b ∈ S, inside b
      · rw [if_pos h']
        obtain ⟨b, hb, hib⟩ := h'
        have hbv : b = v := by
          by_contra hne
          exact h b (Finset.mem_erase.2 ⟨hne, hb⟩) hib
        subst hbv
        simp [hx b hb hib fun b' hb' hne ↦ h b' (Finset.mem_erase.2 ⟨hne, hb'⟩)]
      · rw [if_neg h']
        simp [smul_sub]
    rw [hb, windowHomotopy_single, boundary_insertVertex]
    simp only [windowProjection, Finsupp.lsum_single, windowLabel]
    by_cases h : ∃ b ∈ S, inside b <;> simp [h, Finsupp.single_sub]
  conv_rhs => rw [← Finsupp.sum_single c]
  conv_lhs => rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ key S (c S) (hone S)

/-- A cycle whose blobs all lie in finitely many windows bounds, if composing the labels in all
windows kills its part without blobs. -/
theorem exists_boundary_eq_of_windows {ι : Type*} (A : ι → β) (inside : ι → β → Prop)
    (π : ι → F →ₗ[k] F) (U V : Finset β → Submodule k F)
    (hin : ∀ i S, A i ∉ S → (∃ b ∈ S, inside i b) → U S ≤ V (insert (A i) S))
    (hlabel : ∀ i S, A i ∉ S → (∀ b ∈ S, ¬inside i b) → ∀ x ∈ U S,
      x - π i x ∈ V (insert (A i) S))
    (hproj : ∀ i S, (∀ b ∈ S, ¬inside i b) → ∀ x ∈ U S, π i x ∈ U S)
    (hone : ∀ i S, ∀ b ∈ S, inside i b → (∀ b' ∈ S, b' ≠ b → ¬inside i b') →
      ∀ x ∈ U S, π i x = 0)
    (l : List ι) (c : Finset β →₀ F) (hc : ∀ S, c S ∈ U S) (hd : boundary k β F c = 0)
    (hcover : ∀ S, c S ≠ 0 → ∀ b ∈ S, ∃ i ∈ l, inside i b)
    (h0 : l.foldl (fun x i ↦ π i x) (c ∅) = 0) :
    ∃ y : Finset β →₀ F, (∀ S, y S ∈ V S) ∧ boundary k β F y = c := by
  classical
  induction l generalizing c with
  | nil =>
    refine ⟨0, fun S ↦ zero_mem _, ?_⟩
    rw [map_zero]
    ext1 S
    by_contra hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact hne h0.symm
    · obtain ⟨i, hi, -⟩ := hcover S (Ne.symm hne) b hb
      exact absurd hi (List.not_mem_nil)
  | cons i l ih =>
    have hhom := boundary_windowHomotopy (A i) (inside i) (π i) c
      fun S b hb hib ho ↦ hone i S b hb hib ho _ (hc S)
    rw [hd, map_zero, add_zero] at hhom
    obtain ⟨y, hy, hdy⟩ := ih (windowProjection (inside i) (π i) c) (fun S ↦ by
        rw [windowProjection_apply]
        split_ifs with h
        · exact zero_mem _
        · push Not at h
          exact hproj i S h _ (hc S))
      (by
        have := congrArg (boundary k β F) hhom
        rw [boundary_boundary, map_sub, hd, zero_sub, eq_comm, neg_eq_zero] at this
        exact this)
      (fun S hne b hb ↦ by
        rw [windowProjection_apply] at hne
        split_ifs at hne with h
        · exact absurd rfl hne
        obtain ⟨j, hj, hjb⟩ := hcover S (fun h' ↦ hne (by rw [h', map_zero])) b hb
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd ⟨b, hb, hjb⟩ h
        · exact ⟨j, hj, hjb⟩)
      (by simpa [windowProjection_apply] using h0)
    refine ⟨windowHomotopy (A i) (inside i) (π i) c + y, fun S ↦ add_mem ?_ (hy S),
      by rw [map_add, hhom, hdy, sub_add_cancel]⟩
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun T _ ↦ ?_
    rw [windowHomotopy_single]
    by_cases hA : A i ∈ T
    · simp [insertVertex_single_of_mem hA]
    rw [insertVertex_single_of_notMem hA, Finsupp.single_apply]
    split_ifs with hS
    · subst hS
      refine Submodule.smul_mem _ _ ?_
      rw [windowLabel]
      split_ifs with h
      · exact hin i T hA h (hc T)
      · push Not at h
        exact hlabel i T hA h _ (hc T)
    · exact zero_mem _

end BlobComplex
