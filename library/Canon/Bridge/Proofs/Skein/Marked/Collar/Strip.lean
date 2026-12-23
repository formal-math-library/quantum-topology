/-
Periodic strips along boundary circles of a marked surface.
-/
import Canon.Other.Proofs.Manifold.Surface.Marked
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Strips along the boundary of a marked surface

A collar of a boundary circle is given by its universal cover: a map of the plane into the
surface that is periodic of period one in the first coordinate on the strip `0 ≤ r < 2`.

## Main definitions

* `Skein.MarkedBridge.IsBoundaryStrip`: such a cover of a collar.
* `Skein.MarkedBridge.outerCircle`, `Skein.MarkedBridge.innerCircle`: the images of the lines
  `r = 0` and `r = 1`.
* `Skein.MarkedBridge.closedCollar`: the image of the closed strip between them.

## Main results

* `Skein.MarkedBridge.IsBoundaryStrip.isClosed_closedCollar`: the closed collar is closed.
* `Skein.MarkedBridge.IsBoundaryStrip.mem_outerCircle_iff`: the outer circle is the part of the
  collar in the boundary of the surface.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- The open strip `0 ≤ r < 2` over a collar. -/
def stripDomain : Set (ℝ × ℝ) := univ ×ˢ Ico 0 2

variable (S) in
/-- The map `π` restricted to the strip `0 ≤ r < 2` is the universal cover of an open collar of a
boundary circle: it is open, it identifies exactly the points that differ by a whole number in
the first coordinate, it is a local diffeomorphism off the boundary line, and the boundary line
is what it sends into the boundary of the surface. -/
structure IsBoundaryStrip (π : ℝ × ℝ → S.carrier) : Prop where
  continuousOn : ContinuousOn π stripDomain
  eq_iff : ∀ p ∈ stripDomain, ∀ q ∈ stripDomain,
    π p = π q ↔ p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n
  isOpen_image : ∀ U : Set (ℝ × ℝ), IsOpen U → IsOpen (π '' (U ∩ stripDomain))
  mem_boundary_iff : ∀ p ∈ stripDomain, π p ∈ S.boundary ↔ p.2 = 0
  isLocalDiffeomorphAt : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) 2 →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π p

/-- The boundary circle of a collar. -/
def outerCircle (π : ℝ × ℝ → S.carrier) : Set S.carrier := π '' (univ ×ˢ {0})

/-- The circle at depth one in a collar. -/
def innerCircle (π : ℝ × ℝ → S.carrier) : Set S.carrier := π '' (univ ×ˢ {1})

/-- The closed collar between the boundary circle and the circle at depth one. -/
def closedCollar (π : ℝ × ℝ → S.carrier) : Set S.carrier := π '' (univ ×ˢ Icc 0 1)

/-- The closed strip lies in the strip. -/
lemma closedStrip_subset : (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ stripDomain :=
  prod_mono_right fun _ h => ⟨h.1, h.2.trans_lt one_lt_two⟩

namespace IsBoundaryStrip

/-- Translation by a whole number does not change the point of the collar. -/
lemma apply_add_int (h : IsBoundaryStrip S π) {p : ℝ × ℝ} (hp : p ∈ stripDomain) (n : ℤ) :
    π (p.1 + n, p.2) = π p :=
  ((h.eq_iff p hp (p.1 + n, p.2) ⟨trivial, hp.2⟩).2 ⟨rfl, n, rfl⟩).symm

/-- The image of a horizontal closed strip is compact. -/
lemma isCompact_image_prod (h : IsBoundaryStrip S π) {J : Set ℝ} (hJ : IsCompact J)
    (hJs : J ⊆ Ico 0 2) : IsCompact (π '' (univ ×ˢ J)) := by
  have e : π '' (univ ×ˢ J) = π '' (Icc (0 : ℝ) 1 ×ˢ J) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨x, r⟩, ⟨-, hr⟩, rfl⟩
    refine ⟨(x + ((-⌊x⌋ : ℤ) : ℝ), r), ⟨?_, hr⟩, h.apply_add_int ⟨trivial, hJs hr⟩ _⟩
    push_cast
    exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  exact e ▸ (isCompact_Icc.prod hJ).image_of_continuousOn
    (h.continuousOn.mono fun _ hp => ⟨trivial, hJs hp.2⟩)

/-- The closed collar is closed. -/
lemma isClosed_closedCollar (h : IsBoundaryStrip S π) : IsClosed (closedCollar π) :=
  (h.isCompact_image_prod isCompact_Icc fun _ hr => ⟨hr.1, hr.2.trans_lt one_lt_two⟩).isClosed

/-- The circle at depth one is closed. -/
lemma isClosed_innerCircle (h : IsBoundaryStrip S π) : IsClosed (innerCircle π) :=
  (h.isCompact_image_prod isCompact_singleton (singleton_subset_iff.2
    ⟨zero_le_one, one_lt_two⟩)).isClosed

/-- The boundary circle lies in the boundary of the surface. -/
lemma outerCircle_subset_boundary (h : IsBoundaryStrip S π) : outerCircle π ⊆ S.boundary := by
  rintro _ ⟨⟨x, r⟩, ⟨-, rfl : r = 0⟩, rfl⟩
  exact (h.mem_boundary_iff _ ⟨trivial, le_rfl, two_pos⟩).2 rfl

/-- In the closed collar the boundary of the surface is the outer circle. -/
lemma mem_outerCircle_iff (h : IsBoundaryStrip S π) {x : S.carrier} :
    x ∈ outerCircle π ↔ x ∈ closedCollar π ∧ x ∈ S.boundary := by
  refine ⟨fun hx => ⟨image_mono ?_ hx, h.outerCircle_subset_boundary hx⟩, ?_⟩
  · exact prod_mono_right (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)
  · rintro ⟨⟨p, hp, rfl⟩, hb⟩
    exact ⟨p, ⟨trivial, (h.mem_boundary_iff p (closedStrip_subset hp)).1 hb⟩, rfl⟩

/-- The collar below depth one is open. -/
lemma isOpen_collar_lt_one (h : IsBoundaryStrip S π) :
    IsOpen (π '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  have e : (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 = (Prod.snd ⁻¹' Iio 1) ∩ stripDomain := by
    ext ⟨x, r⟩
    simp only [stripDomain, mem_prod, mem_univ, true_and, mem_Ico, mem_inter_iff, mem_preimage,
      mem_Iio]
    exact ⟨fun hr => ⟨hr.2, hr.1, hr.2.trans one_lt_two⟩, fun hr => ⟨hr.2.1, hr.1⟩⟩
  exact e ▸ h.isOpen_image _ (isOpen_Iio.preimage continuous_snd)

/-- The closed collar off the circle at depth one is the collar below depth one. -/
lemma closedCollar_sdiff_innerCircle (h : IsBoundaryStrip S π) :
    closedCollar π \ innerCircle π = π '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hne⟩
    exact ⟨p, ⟨trivial, hp.2.1, lt_of_le_of_ne hp.2.2 fun e => hne ⟨p, ⟨trivial, e⟩, rfl⟩⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, ⟨trivial, hp.2.1, hp.2.2.le⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨-, hq : q.2 = 1⟩, hqp⟩
    have hps : p ∈ stripDomain := ⟨trivial, hp.2.1, hp.2.2.trans one_lt_two⟩
    have hqs : q ∈ stripDomain := ⟨trivial, by rw [hq]; exact ⟨zero_le_one, one_lt_two⟩⟩
    exact hp.2.2.ne (((h.eq_iff q hqs p hps).1 hqp).1.symm.trans hq)

end IsBoundaryStrip

end Skein.MarkedBridge
