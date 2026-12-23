/-
Changing the first function inside a slab.
-/
import Canon.Lemmas.Bordism.Torus.SlabCuts

/-!
# Changing the first function inside a slab

If the first function of a cell is changed only in a closed set whose part of the manifold lies,
before and after the change, strictly between the values it is cut at, the cell stays in its path
component.

## Main results

* `HigherBord.StructuredSubset.IsTame.exists_refunction`: this change.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {N : StructuredSubset F E n V} {s s' t : V → ℝ}
  {x y : Fin (1 + 1) →o ℝ} {δ : ℝ}

/-- **Changing the first function.** -/
theorem StructuredSubset.IsTame.exists_refunction (h : N.IsTame s t x y δ) (hs : ContDiff ℝ ∞ s)
    (hs' : ContDiff ℝ ∞ s') (ht : ContDiff ℝ ∞ t) (hδ : 0 < δ) {Z : Set V} (hZ : IsClosed Z)
    (hout : ∀ v ∉ Z, s' v = s v)
    (hin : ∀ v ∈ N.carrier ∩ Z, s v ∈ Ioo (x 0 + δ / 4) (x 1 - δ / 4) ∧
      s' v ∈ Ioo (x 0 + δ / 4) (x 1 - δ / 4))
    {r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ / 4) :
    ∃ h' : N.IsTame s' t x y r,
      SSet.π₀.mk (N.cell (pairMap s t) (contDiff_pairMap hs ht) _ (h.fits hs ht hδ)) =
        SSet.π₀.mk (N.cell (pairMap s' t) (contDiff_pairMap hs' ht) _ (h'.fits hs' ht hr)) := by
  let sp : ℝ → V → ℝ := fun p v => (1 - p) * s v + p * s' v
  have hsp : ∀ p, ∀ v ∉ Z, sp p v = s v ∧ fderiv ℝ (sp p) v = fderiv ℝ s v := fun p v hv => by
    have he : sp p =ᶠ[𝓝 v] s := by
      filter_upwards [hZ.isOpen_compl.mem_nhds hv] with w hw
      simp only [sp, hout w hw]
      ring
    exact ⟨he.eq_of_nhds, he.fderiv_eq⟩
  have hspZ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ N.carrier ∩ Z,
      sp p v ∈ Ioo (x 0 + δ / 4) (x 1 - δ / 4) := fun p hp v hv => by
    obtain ⟨h₁, h₂⟩ := hin v hv
    exact convex_Ioo _ _ h₁ h₂ (sub_nonneg.2 hp.2) hp.1 (sub_add_cancel 1 p)
  have key : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ N.closedBox (sp p) t x y r,
      v ∈ N.closedBox s t x y δ ∧
      (∀ j, |sp p v - x j| ≤ r → N.IsJointlySubmersiveAt (sp p) t v) ∧
      ∀ j, |t v - y j| ≤ r → N.IsSubmersiveAt t v := by
    intro p hp v ⟨hv, hsv, htv⟩
    have hx1 : x (Fin.last 1) = x 1 := rfl
    have hmem : v ∈ N.closedBox s t x y δ := by
      refine ⟨hv, ?_, ⟨by linarith [htv.1], by linarith [htv.2]⟩⟩
      by_cases hvZ : v ∈ Z
      · obtain ⟨⟨h₁, h₂⟩, -⟩ := hin v ⟨hv, hvZ⟩
        exact ⟨by linarith, by rw [hx1]; linarith⟩
      · rw [← (hsp p v hvZ).1]
        exact ⟨by linarith [hsv.1], by linarith [hsv.2]⟩
    refine ⟨hmem, fun j hj => ?_, fun j hj => h.submersive v hmem ⟨j, by linarith⟩⟩
    have hvZ : v ∉ Z := fun hvZ => by
      obtain ⟨h₁, h₂⟩ := hspZ p hp v ⟨hv, hvZ⟩
      obtain ⟨hj₁, hj₂⟩ := abs_le.1 hj
      fin_cases j
      · simp only [Fin.zero_eta] at hj₂
        linarith
      · simp only [Fin.mk_one] at hj₁
        linarith
    obtain ⟨he, hd⟩ := hsp p v hvZ
    simp only [IsJointlySubmersiveAt, hd]
    exact h.jointly v hmem ⟨j, by rw [he] at hj; linarith⟩
  have e1 : sp 1 = s' := funext fun v => by simp [sp]
  have k1 := key 1 (right_mem_Icc.2 zero_le_one)
  rw [e1] at k1
  have h' : N.IsTame s' t x y r :=
    ⟨N.isCompact_setOf_mem_Icc hs'.continuous ht.continuous h.isCompact (fun v hv => hv.1)
      fun v hv h₁ h₂ => (k1 v ⟨hv, h₁, h₂⟩).1,
      fun v hv ⟨j, hj⟩ => (k1 v hv).2.1 j hj, fun v hv ⟨j, hj⟩ => (k1 v hv).2.2 j hj⟩
  have hfit : N.IsTame s t x y r :=
    h.comp hs.continuous ht.continuous OrderHom.id OrderHom.id (by linarith)
  refine ⟨h', (h.piZero_mk_cell_eq hs ht hr (by linarith) hδ (hfit.fits hs ht hr)).trans
    (N.piZero_mk_cell_pairMap_eq hs ht hs' ht hr hr _ _ h.isCompact (fun v hv => hv.1)
      fun p hp v hv hsv htv => ?_)⟩
  simp only [← add_mul, sub_add_cancel, one_mul] at hsv htv ⊢
  exact key p hp v ⟨hv, hsv, htv⟩

end HigherBord
