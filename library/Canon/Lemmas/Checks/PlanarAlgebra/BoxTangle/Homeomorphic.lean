import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Parts
import Canon.Lemmas.Planar.NetworkUnion

/-!
# Labelled tangles that are carried onto each other by homeomorphisms

The tangles in the standard box are considered up to smooth isotopies that fix the boundary of the
box. Here two of them are compared by homeomorphisms of the plane, which are smooth only on the
boxes of the tangles.

## Main definitions

* `Checks.BoxTangle.IsHomeomorphic`: a homeomorphism that fixes the boundary of the standard box
  carries one tangle onto the other one.

## Main results

* `Checks.BoxTangle.ConsistsOf.isHomeomorphic`: the parts of a tangle are carried onto those of
  another one.
-/

open Set PlanarAlgebra LabelledBoxTangle.Isotopic
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T T' T'' : LabelledBoxTangle L k} {ι : Type} {f : ι → Sigma L}
  {c c' : ι → ℂ ≃ₜ ℂ} {A A' : Set ℂ}

/-- A homeomorphism of the plane that fixes the boundary of the standard box carries the strings of
`T` onto the strings of `T'` and the boxes, with their marked points and labels, onto the boxes. On
each box it is the restriction of an orientation-preserving diffeomorphism. -/
def IsHomeomorphic (T T' : LabelledBoxTangle L k) : Prop :=
  ∃ φ : ℂ ≃ₜ ℂ, (∀ z ∈ frontier (standardBox k), φ z = z) ∧
    (∀ i, ∃ ψ : ℂ ≃ₜ ℂ, IsOrientedDiffeo ψ ∧ EqOn φ ψ (T.box i)) ∧
    ConsistsOf T' T.boxLabel (fun i => (T.chart i.1).trans φ) (φ '' T.strings)

/-- The parts of a tangle are carried onto those of the other one. -/
theorem ConsistsOf.exists_of_isHomeomorphic (h : ConsistsOf T f c A) (hT : IsHomeomorphic T T') :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z ∈ frontier (standardBox k), φ z = z) ∧
      (∀ i, ∃ ψ : ℂ ≃ₜ ℂ, IsOrientedDiffeo ψ ∧ EqOn φ ψ (c i '' standardBox (f i).1)) ∧
      ConsistsOf T' f (fun i => (c i).trans φ) (φ '' A) := by
  obtain ⟨rfl, τ, hτ⟩ := h
  obtain ⟨φ, h1, h2, h3, σ, hσ⟩ := hT
  refine ⟨φ, h1, fun i => (hτ i).2.1 ▸ h2 (τ i), h3, τ.trans σ, fun i => ?_⟩
  obtain ⟨h6, h7, h8⟩ := hτ i
  obtain ⟨h9, h10, h11⟩ := hσ (τ i)
  refine ⟨h9.trans h6, ?_, fun j j' hj => ?_⟩
  · rw [Equiv.trans_apply, h10]
    exact (image_comp φ _ _).trans ((congrArg (φ '' ·) h7).trans (image_comp φ _ _).symm)
  · have hs : T.size (τ i).1 = (f i).1 := congrArg Sigma.fst h6
    exact (h11 (j.cast (by rw [← hs]; rfl)) j' hj).trans (congrArg φ (h8 j _ rfl))

/-- If a homeomorphism carries the parts of one tangle onto those of another one, the tangles are
homeomorphic. -/
theorem ConsistsOf.isHomeomorphic (h : ConsistsOf T f c A) (h' : ConsistsOf T' f c' A')
    (hc : ∀ i, IsOrientedDiffeo (c i)) (hc' : ∀ i, IsOrientedDiffeo (c' i))
    {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z ∈ frontier (standardBox k), φ z = z) (hA : φ '' A = A')
    (hφc : ∀ i, ∀ z ∈ standardBox (f i).1, φ (c i z) = c' i z) : IsHomeomorphic T T' := by
  obtain ⟨rfl, τ, hτ⟩ := h
  obtain ⟨rfl, σ, hσ⟩ := h'
  refine ⟨φ, hφ, fun i => ?_, hA.symm, τ.symm.trans σ, fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := τ.surjective i
    refine ⟨(c i).symm.trans (c' i), isOrientedDiffeo_iff.2
      ((isOrientedDiffeo_iff.1 (hc i)).symm.trans (isOrientedDiffeo_iff.1 (hc' i))), ?_⟩
    rw [(hτ i).2.1]
    rintro _ ⟨z, hz, rfl⟩
    rw [hφc i z hz, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  · obtain ⟨i, rfl⟩ := τ.surjective i
    obtain ⟨h1, h2, h3⟩ := hτ i
    obtain ⟨h1', h2', h3'⟩ := hσ i
    rw [Equiv.trans_apply, τ.symm_apply_apply]
    have hs : T.size (τ i).1 = (f i).1 := congrArg Sigma.fst h1
    refine ⟨h1'.trans h1.symm, ?_, fun j j' hj => ?_⟩
    · rw [h2']
      refine (image_congr fun z hz => (hφc i z hz).symm).trans ?_
      rw [← image_image, ← h2]
      exact image_image _ _ _
    · exact (h3' (j.cast (by rw [← hs]; rfl)) j' hj).trans
        ((hφc i _ (standardBoxMark_mem _ _)).symm.trans (congrArg φ (h3 _ j rfl).symm))

namespace IsHomeomorphic

/-- Isotopic tangles are homeomorphic. -/
theorem of_isotopic (h : T.Isotopic T') : IsHomeomorphic T T' := by
  obtain ⟨Φ, hΦ, hT⟩ := (ConsistsOf.self T).exists_of_isotopic h
  exact ⟨Φ 1, hΦ.boundary 1, fun _ => ⟨Φ 1, hΦ.diffeo 1, fun _ _ => rfl⟩, hT⟩

/-- One homeomorphism after the other. -/
theorem trans (h : IsHomeomorphic T T') (h' : IsHomeomorphic T' T'') : IsHomeomorphic T T'' := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  obtain ⟨φ', h1', h2', h3'⟩ := h3.exists_of_isHomeomorphic h'
  refine ⟨φ.trans φ', fun z hz => ?_, fun i => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, h1 z hz, h1' z hz]
  · obtain ⟨ψ, hψ, hψφ⟩ := h2 i
    obtain ⟨ψ', hψ', hψφ'⟩ := h2' i
    refine ⟨ψ.trans ψ', isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 hψ).trans
      (isOrientedDiffeo_iff.1 hψ')), fun z hz => ?_⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ← hψφ hz]
    obtain ⟨q, hq, rfl⟩ := hz
    exact hψφ' ⟨q, hq, rfl⟩
  · rw [← image_comp] at h3'
    exact h3'

end IsHomeomorphic

end Checks.BoxTangle

end
