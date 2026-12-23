import Canon.AlgebraicTopology.TQFT.TCFT.Chains

open Set

universe w

namespace OpenClosedBoundary

variable {Λ : Type w}

/-- The interval object `{λ₁, λ₂}` (one open boundary) lies in `O^d_Λ`. -/
theorem openObjects_interval (l₁ l₂ : Λ) :
    (⟨0, 1, fun _ => l₁, fun _ => l₂⟩ : OpenClosedBoundary Λ) ∈ openObjects :=
  rfl

/-- The circle object (one closed boundary) does not lie in `O^d_Λ`. -/
theorem not_openObjects_circle :
    (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Λ) ∉ openObjects := by
  simp only [openObjects, Set.mem_ofPred_eq, one_ne_zero, not_false_eq_true]

/-- The objects of `O^d_Λ` are closed under `⊗ = ⊔`. -/
theorem openObjects_tensorObj {α β : OpenClosedBoundary Λ} (hα : α ∈ openObjects)
    (hβ : β ∈ openObjects) :
    (⟨α.numClosed + β.numClosed, α.numOpen + β.numOpen, Fin.append α.src β.src,
      Fin.append α.tgt β.tgt⟩ : OpenClosedBoundary Λ) ∈ openObjects := by
  simp only [openObjects, Set.mem_ofPred_eq] at hα hβ ⊢
  rw [hα, hβ]

end OpenClosedBoundary

namespace CappedOpenClosedSurface

variable {cIn cOut oIn oOut : ℕ} (S : CappedOpenClosedSurface cIn cOut oIn oOut)

/-- The cap (a genus-`0` component with one hole, which is closed) is unit-like. -/
theorem mem_unitLikeLocus_of_cap (x : S.carrier) (hg : Surface.HasGenus (connectedComponent x) 0)
    (hh : Nat.card {i // S.coords.point i ∈ connectedComponent x} = 1)
    (hc : Nat.card {c // S.coords.point (S.closed c) ∈ connectedComponent x} = 1) :
    x ∈ S.unitLikeLocus :=
  ⟨hg, Or.inr (Or.inl ⟨hh, hc⟩)⟩

/-- A point whose component does not have genus `0` (a one-holed torus, say) is not unit-like. -/
theorem notMem_unitLikeLocus_of_not_hasGenus_zero (x : S.carrier)
    (hg : ¬ Surface.HasGenus (connectedComponent x) 0) : x ∉ S.unitLikeLocus :=
  fun h => hg h.1

/-- The open strip (one hole, no closed, two open boundaries) is not unit-like. -/
theorem not_mem_unitLikeLocus_of_strip (x : S.carrier)
    (hh : Nat.card {i // S.coords.point i ∈ connectedComponent x} = 1)
    (hc : Nat.card {c // S.coords.point (S.closed c) ∈ connectedComponent x} = 0)
    (ho : Nat.card {o // S.coords.point (S.openHole o) ∈ connectedComponent x} = 2) :
    x ∉ S.unitLikeLocus := by
  rintro ⟨-, h⟩
  simp only [hh, hc, ho] at h
  omega

/-- A component with three holes (a pair of pants) is not unit-like. -/
theorem not_mem_unitLikeLocus_of_three_holes (x : S.carrier)
    (hh : Nat.card {i // S.coords.point i ∈ connectedComponent x} = 3) :
    x ∉ S.unitLikeLocus := by
  rintro ⟨-, h⟩
  simp only [hh] at h
  omega

/-- A genus-`0` annulus with one closed boundary, one free boundary circle and no open boundary
(`(h, c, o) = (2, 1, 0)`) is unit-like. -/
theorem mem_unitLikeLocus_of_annulus_closed_free (x : S.carrier)
    (hg : Surface.HasGenus (connectedComponent x) 0)
    (hh : Nat.card {i // S.coords.point i ∈ connectedComponent x} = 2)
    (hc : Nat.card {c // S.coords.point (S.closed c) ∈ connectedComponent x} = 1)
    (ho : Nat.card {o // S.coords.point (S.openHole o) ∈ connectedComponent x} = 0) :
    x ∈ S.unitLikeLocus := by
  refine ⟨hg, ?_⟩
  simp only [hh, hc, ho]
  decide

/-- An annulus with two closed boundaries (`(h, c) = (2, 2)`, the shape of the closed identity)
is not unit-like. -/
theorem not_mem_unitLikeLocus_of_annulus_two_closed (x : S.carrier)
    (hh : Nat.card {i // S.coords.point i ∈ connectedComponent x} = 2)
    (hc : Nat.card {c // S.coords.point (S.closed c) ∈ connectedComponent x} = 2) :
    x ∉ S.unitLikeLocus := by
  rintro ⟨-, h⟩
  simp only [hh, hc] at h
  omega

/-- An annulus with one closed boundary and one open boundary (`(h, c, o) = (2, 1, 1)`) is not
unit-like. -/
theorem not_mem_unitLikeLocus_of_annulus_closed_open (x : S.carrier)
    (hh : Nat.card {i // S.coords.point i ∈ connectedComponent x} = 2)
    (hc : Nat.card {c // S.coords.point (S.closed c) ∈ connectedComponent x} = 1)
    (ho : Nat.card {o // S.coords.point (S.openHole o) ∈ connectedComponent x} = 1) :
    x ∉ S.unitLikeLocus := by
  rintro ⟨-, h⟩
  simp only [hh, hc, ho] at h
  omega

end CappedOpenClosedSurface
