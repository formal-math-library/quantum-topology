/-
The types of smooth disoriented surfaces.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Classification
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Realisation
import Canon.Lemmas.Checks.DisorientedCobordism.TypeUnique

/-!
# Smooth disoriented surfaces and their types

The combinatorial types `ClarkMorrisonWalker.DisorientedSurface` are exactly the types of the
compact smooth surfaces with a disorientation whose boundary is made of two disoriented
one-manifolds, and these surfaces are classified by their types up to homeomorphism relative to the
boundary.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.smoothCobordism_classification`: the classification.
* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_iff_exists_homeomorph`: types are
  homeomorphic if and only if surfaces of these types are.
-/

open Set Topology Sum

namespace ClarkMorrisonWalker

variable {S T : DisorientedSmoothing} {M M' : SmoothCobordism S T} {Y Y' : DisorientedSurface S T}

theorem SmoothCobordism.HasType.of_isHomeomorphic (h : M.HasType Y) (hY : Y.IsHomeomorphic Y') :
    M.HasType Y' := by
  obtain ⟨s, r, hm, hc, hs, he⟩ := h
  obtain ⟨eZ, eR, hz, hp, hχ, hd⟩ := hY
  refine ⟨s.trans eZ, r.trans eR, fun m h => ?_, fun c z h => ?_, fun x => ?_, fun R => ?_⟩
  · rw [Equiv.trans_apply, hm, hz]
  · rw [Equiv.trans_apply, hc, hp]
    cases c <;> rfl
  · obtain ⟨φ, hφ, hr⟩ := hs x
    refine ⟨φ, hφ, hr.mono fun y hy h => ?_⟩
    rw [Equiv.trans_apply, hy, hp]
    rfl
  · rw [Equiv.trans_apply, hχ, hd]
    exact he R

/-- **Types and homeomorphisms.**  The types `Y` and `Y'` of the smooth disoriented surfaces `M` and
`M'` are homeomorphic if and only if there is a homeomorphism from `M` to `M'` which is the identity
on the two ends and carries seams to seams, fringes to fringes and dots to dots.  A function that
defines a seam is positive on the side of the fringe. -/
theorem DisorientedSurface.isHomeomorphic_iff_exists_homeomorph (h : M.HasType Y)
    (h' : M'.HasType Y') : Y.IsHomeomorphic Y' ↔ ∃ f : M.carrier ≃ₜ M'.carrier,
      (∀ c z, f (M.circle c z) = M'.circle c z) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, f (M.interval i t) = M'.interval i t) ∧
      (∀ x, f x ∈ M'.seam ↔ x ∈ M.seam) ∧
      (∀ x φ ψ, IsDefiningFunction M.disorientation φ x →
        IsDefiningFunction M'.disorientation ψ (f x) → ∀ᶠ y in 𝓝 x, 0 < ψ (f y) ↔ 0 < φ y) ∧
      ∀ x h h', M'.dots (M'.region (f x) h') = M.dots (M.region x h) :=
  ⟨fun hY => (h.of_isHomeomorphic hY).homeomorphic h',
    fun hM => (h.of_homeomorphic hM).isHomeomorphic h'⟩

/-- **Disoriented surfaces are the types of smooth disoriented surfaces.**  A `SmoothCobordism S T`
is a compact smooth surface with a disorientation and with dots on its regions, whose boundary is
made of the disoriented one-manifolds `S` and `T`.  Each of them has a type, each
`DisorientedSurface S T` is the type of one, and two of them are homeomorphic, relative to the
boundary and with seams, fringes and dots, if and only if their types are homeomorphic. -/
theorem DisorientedSurface.smoothCobordism_classification (S T : DisorientedSmoothing) :
    (∀ M : SmoothCobordism S T, ∃ Y : DisorientedSurface S T, M.HasType Y) ∧
    (∀ Y : DisorientedSurface S T, ∃ M : SmoothCobordism S T, M.HasType Y) ∧
    ∀ (M M' : SmoothCobordism S T) (Y Y' : DisorientedSurface S T), M.HasType Y → M'.HasType Y' →
      (M.Homeomorphic M' ↔ Y.IsHomeomorphic Y') :=
  ⟨fun M => M.exists_hasType, SmoothCobordism.exists_smoothCobordism, fun _ _ _ _ h h' =>
    (isHomeomorphic_iff_exists_homeomorph h h').symm⟩

end ClarkMorrisonWalker
