/-
A collar of the boundary of the product of a segment and a manifold, bent at the corners.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.BordismPresentation.Signature.CornerChart
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# A bent collar of the boundary of a product

Let `F` be an oriented manifold with boundary `Y`.  The boundary of `[0, 1] × F` is made of the
two copies of `F` and of `[0, 1] × Y`, meeting at two creases.  Let `K` be a smooth manifold made
of these three pieces in which the two creases have two-sided collars formed by the collars of
the pieces.  Away from the creases the collar of the boundary is the product one; near them it is
bent by the straightening of a corner.  Below the height `1 / 4` this is a well defined map
`[0, ∞) × K → [0, 1] × F`.

## Main definitions

* `BordismPresentation.Signature.IsProductBoundary F K ιin ιtop ιside β₀ β₁`: the manifold `K`
  with its pieces and its two seams.
* `BordismPresentation.Signature.inCorner`, `outCorner`, `sideBend`: the bent collars of the
  creases and the collar of the side.

## Main results

* `IsProductBoundary.exists_boundaryMap`: the map, with its values on the five kinds of points.
-/

open Set Function Filter Topology BordismB
open Manifold (halfLineMk halfLineCoord)
open BordismB.ClosedOrientedManifold (empty)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable {m : ℕ} {Y : ClosedOrientedManifold m} (F : BordismB (empty m) Y)

/-- The bent collar of the crease over the incoming end of the segment. -/
def inCorner (p : EuclideanHalfSpace 1 × (ℝ × Y.carrier)) : Icc (0 : ℝ) 1 × F.carrier :=
  cylinderInCollar F.carrier
    ((cornerHomeomorph Y.carrier p).1, F.outCollar (cornerHomeomorph Y.carrier p).2)

/-- The bent collar of the crease over the outgoing end of the segment. -/
def outCorner (p : EuclideanHalfSpace 1 × (ℝ × Y.carrier)) : Icc (0 : ℝ) 1 × F.carrier :=
  cylinderOutCollar F.carrier
    ((cornerHomeomorph Y.carrier p).1, F.outCollar (cornerHomeomorph Y.carrier p).2)

/-- The collar of the side. -/
def sideBend (p : EuclideanHalfSpace 1 × (Icc (0 : ℝ) 1 × Y.carrier)) :
    Icc (0 : ℝ) 1 × F.carrier :=
  (p.2.1, F.outCollar (p.1, p.2.2))

/-- The middle of the segment. -/
def midPoint : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The manifold `K` is the boundary of `[0, 1] × F`: it is made of the bottom `ιin`, the top
`ιtop`, both copies of `F`, and the side `ιside`, a copy of `[0, 1] × Y`; the bottom meets the
side along `{0} × Y` and the top along `{1} × Y`, and `β₀`, `β₁` are two-sided collars of these
seams, made of the collars of the pieces.  The bottom keeps the orientation of `F` and the top
reverses it. -/
structure IsProductBoundary (K : BordismB (empty m) (empty m)) (ιin ιtop : F.carrier → K.carrier)
    (ιside : Icc (0 : ℝ) 1 × Y.carrier → K.carrier) (β₀ β₁ : ℝ × Y.carrier → K.carrier) :
    Prop where
  injective_in : Injective ιin
  injective_top : Injective ιtop
  injective_side : Injective ιside
  cover : ∀ k, k ∈ range ιin ∨ k ∈ range ιtop ∨ k ∈ range ιside
  in_ne_top : ∀ p q, ιin p ≠ ιtop q
  in_eq_side : ∀ p q, ιin p = ιside q ↔ ∃ y, p = F.outEnd y ∧ q = (0, y)
  top_eq_side : ∀ p q, ιtop p = ιside q ↔ ∃ y, p = F.outEnd y ∧ q = (1, y)
  isLocalDiffeomorphAt_in : ∀ p, p ∉ range F.outEnd →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ιin p
  isLocalDiffeomorphAt_top : ∀ p, p ∉ range F.outEnd →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ιtop p
  preservesAt_in : ∀ p, p ∉ range F.outEnd → F.orientation.PreservesAt K.orientation ιin p
  reversesAt_top : ∀ p, p ∉ range F.outEnd → F.orientation.PreservesAt (-K.orientation) ιtop p
  isLocalDiffeomorphAt_side : ∀ q, q.1 ≠ 0 → q.1 ≠ 1 →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ ιside q
  isLocalDiffeomorph_inSeam :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β₀
  isLocalDiffeomorph_outSeam :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β₁
  inSeam_neg : ∀ t y, β₀ (-halfLineCoord t, y) = ιin (F.outCollar (t, y))
  inSeam_pos : ∀ t y, β₀ (halfLineCoord t, y) = ιside (cylinderInCollar Y.carrier (t, y))
  outSeam_neg : ∀ t y, β₁ (-halfLineCoord t, y) = ιtop (F.outCollar (t, y))
  outSeam_pos : ∀ t y, β₁ (halfLineCoord t, y) = ιside (cylinderOutCollar Y.carrier (t, y))

variable {F}

/-- In the cone at the bottom the bent collar is the product one. -/
theorem inCorner_of_le_neg {h : EuclideanHalfSpace 1} {a : ℝ}
    (ha : a ≤ -(4 * halfLineCoord h)) (y : Y.carrier) :
    inCorner F (h, (a, y)) = cylinderInCollar F.carrier (h, F.outCollar (halfLineMk (-a), y)) := by
  rw [inCorner, cornerHomeomorph_of_le_neg ha]

/-- In the cone at the top the bent collar is the product one. -/
theorem outCorner_of_le_neg {h : EuclideanHalfSpace 1} {a : ℝ}
    (ha : a ≤ -(4 * halfLineCoord h)) (y : Y.carrier) :
    outCorner F (h, (a, y)) = cylinderOutCollar F.carrier (h, F.outCollar (halfLineMk (-a), y)) :=
  by rw [outCorner, cornerHomeomorph_of_le_neg ha]

/-- In the cone at the side the bent collar of the bottom crease is the collar of the side. -/
theorem inCorner_of_le {h : EuclideanHalfSpace 1} {a : ℝ}
    (ha : 4 * halfLineCoord h ≤ a) (y : Y.carrier) :
    inCorner F (h, (a, y)) =
      sideBend F (h, cylinderInCollar Y.carrier (halfLineMk a, y)) := by
  rw [inCorner, cornerHomeomorph_of_le ha]
  rfl

/-- In the cone at the side the bent collar of the top crease is the collar of the side. -/
theorem outCorner_of_le {h : EuclideanHalfSpace 1} {a : ℝ}
    (ha : 4 * halfLineCoord h ≤ a) (y : Y.carrier) :
    outCorner F (h, (a, y)) =
      sideBend F (h, cylinderOutCollar Y.carrier (halfLineMk a, y)) := by
  rw [outCorner, cornerHomeomorph_of_le ha]
  rfl

namespace IsProductBoundary

variable {K : BordismB (empty m) (empty m)} {ιin ιtop : F.carrier → K.carrier}
  {ιside : Icc (0 : ℝ) 1 × Y.carrier → K.carrier} {β₀ β₁ : ℝ × Y.carrier → K.carrier}
  (h : IsProductBoundary F K ιin ιtop ιside β₀ β₁)
include h

/-- The two signs of the parameter of the seam at the bottom. -/
theorem inSeam_cases (a : ℝ) (y : Y.carrier) :
    (a ≤ 0 ∧ β₀ (a, y) = ιin (F.outCollar (halfLineMk (-a), y))) ∨
      (0 < a ∧ β₀ (a, y) = ιside (cylinderInCollar Y.carrier (halfLineMk a, y))) := by
  rcases le_or_gt a 0 with ha | ha
  · refine Or.inl ⟨ha, ?_⟩
    rw [← h.inSeam_neg, Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 ha), neg_neg]
  · refine Or.inr ⟨ha, ?_⟩
    rw [← h.inSeam_pos, Manifold.halfLineCoord_mk_of_nonneg ha.le]

/-- The two signs of the parameter of the seam at the top. -/
theorem outSeam_cases (a : ℝ) (y : Y.carrier) :
    (a ≤ 0 ∧ β₁ (a, y) = ιtop (F.outCollar (halfLineMk (-a), y))) ∨
      (0 < a ∧ β₁ (a, y) = ιside (cylinderOutCollar Y.carrier (halfLineMk a, y))) := by
  rcases le_or_gt a 0 with ha | ha
  · refine Or.inl ⟨ha, ?_⟩
    rw [← h.outSeam_neg, Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 ha), neg_neg]
  · refine Or.inr ⟨ha, ?_⟩
    rw [← h.outSeam_pos, Manifold.halfLineCoord_mk_of_nonneg ha.le]

/-- A point of the collar at a positive parameter is not on the seam. -/
theorem side_ne_in {a : ℝ} (ha : 0 < a) (y : Y.carrier) (p : F.carrier) :
    ιin p ≠ ιside (cylinderInCollar Y.carrier (halfLineMk a, y)) := fun he => by
  obtain ⟨y', -, hq⟩ := (h.in_eq_side _ _).1 he
  have h0 := congrArg (fun q : Icc (0 : ℝ) 1 × Y.carrier => (q.1 : ℝ)) hq
  simp only [Set.Icc.coe_zero] at h0
  rw [cylinderInCollar_fst_eq_zero_iff, Manifold.halfLineCoord_mk_of_nonneg ha.le] at h0
  exact ha.ne' h0

/-- A point of the collar at a positive parameter is not on the seam at the top. -/
theorem side_ne_top {a : ℝ} (ha : 0 < a) (y : Y.carrier) (p : F.carrier) :
    ιtop p ≠ ιside (cylinderOutCollar Y.carrier (halfLineMk a, y)) := fun he => by
  obtain ⟨y', -, hq⟩ := (h.top_eq_side _ _).1 he
  have h0 := congrArg (fun q : Icc (0 : ℝ) 1 × Y.carrier => (q.1 : ℝ)) hq
  simp only [Set.Icc.coe_one] at h0
  rw [cylinderOutCollar_fst_eq_one_iff, Manifold.halfLineCoord_mk_of_nonneg ha.le] at h0
  exact ha.ne' h0

/-- The seam at the bottom is injective. -/
theorem injective_inSeam : Injective β₀ := by
  rintro ⟨a, y⟩ ⟨b, z⟩ he
  rcases h.inSeam_cases a y with ⟨ha, hay⟩ | ⟨ha, hay⟩ <;>
    rcases h.inSeam_cases b z with ⟨hb, hbz⟩ | ⟨hb, hbz⟩ <;> rw [hay, hbz] at he
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (F.injective_outCollar (h.injective_in he))
    have h3 := congrArg halfLineCoord h1
    rw [Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 ha),
      Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hb), neg_inj] at h3
    exact Prod.ext h3 h2
  · exact absurd he (h.side_ne_in hb z _)
  · exact absurd he.symm (h.side_ne_in ha y _)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (injective_cylinderInCollar (h.injective_side he))
    have h3 := congrArg halfLineCoord h1
    rw [Manifold.halfLineCoord_mk_of_nonneg ha.le, Manifold.halfLineCoord_mk_of_nonneg hb.le]
      at h3
    exact Prod.ext h3 h2

/-- The seam at the top is injective. -/
theorem injective_outSeam : Injective β₁ := by
  rintro ⟨a, y⟩ ⟨b, z⟩ he
  rcases h.outSeam_cases a y with ⟨ha, hay⟩ | ⟨ha, hay⟩ <;>
    rcases h.outSeam_cases b z with ⟨hb, hbz⟩ | ⟨hb, hbz⟩ <;> rw [hay, hbz] at he
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (F.injective_outCollar (h.injective_top he))
    have h3 := congrArg halfLineCoord h1
    rw [Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 ha),
      Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hb), neg_inj] at h3
    exact Prod.ext h3 h2
  · exact absurd he (h.side_ne_top hb z _)
  · exact absurd he.symm (h.side_ne_top ha y _)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (injective_cylinderOutCollar (h.injective_side he))
    have h3 := congrArg halfLineCoord h1
    rw [Manifold.halfLineCoord_mk_of_nonneg ha.le, Manifold.halfLineCoord_mk_of_nonneg hb.le]
      at h3
    exact Prod.ext h3 h2

/-- The two seams do not meet. -/
theorem inSeam_ne_outSeam (q r : ℝ × Y.carrier) : β₀ q ≠ β₁ r := fun he => by
  rcases h.inSeam_cases q.1 q.2 with ⟨hq, hqy⟩ | ⟨hq, hqy⟩ <;>
    rcases h.outSeam_cases r.1 r.2 with ⟨hr, hry⟩ | ⟨hr, hry⟩ <;> rw [hqy, hry] at he
  · exact h.in_ne_top _ _ he
  · obtain ⟨y, -, hy⟩ := (h.in_eq_side _ _).1 he
    have h1 := cylinderOutCollar_fst_gt (halfLineMk r.1, r.2)
    rw [hy] at h1
    norm_num at h1
  · obtain ⟨y, -, hy⟩ := (h.top_eq_side _ _).1 he.symm
    have h1 := cylinderInCollar_fst_lt (halfLineMk q.1, q.2)
    rw [hy] at h1
    norm_num at h1
  · exact (Set.disjoint_iff_forall_ne.1 disjoint_range_cylinderCollars (mem_range_self _)
      (mem_range_self _)) (h.injective_side he)

/-- A point of the side lies in the seam at the bottom exactly before the middle. -/
theorem side_mem_inSeam_iff (u : Icc (0 : ℝ) 1) (y : Y.carrier) :
    ιside (u, y) ∈ range β₀ ↔ (u : ℝ) < 1 / 2 := by
  constructor
  · rintro ⟨⟨a, z⟩, hq⟩
    rcases h.inSeam_cases a z with ⟨-, hqy⟩ | ⟨-, hqy⟩ <;> rw [hqy] at hq
    · obtain ⟨y', -, hy'⟩ := (h.in_eq_side _ _).1 hq
      rw [(Prod.mk.inj hy').1]
      norm_num
    · rw [show u = _ from congrArg Prod.fst (h.injective_side hq.symm)]
      exact cylinderInCollar_fst_lt _
  · intro hu
    obtain ⟨⟨t, z⟩, hz⟩ : (u, y) ∈ range (cylinderInCollar Y.carrier) := by
      rw [range_cylinderInCollar]; exact hu
    exact ⟨(halfLineCoord t, z), by rw [h.inSeam_pos, hz]⟩

/-- A point of the side lies in the seam at the top exactly after the middle. -/
theorem side_mem_outSeam_iff (u : Icc (0 : ℝ) 1) (y : Y.carrier) :
    ιside (u, y) ∈ range β₁ ↔ 1 / 2 < (u : ℝ) := by
  constructor
  · rintro ⟨⟨a, z⟩, hq⟩
    rcases h.outSeam_cases a z with ⟨-, hqy⟩ | ⟨-, hqy⟩ <;> rw [hqy] at hq
    · obtain ⟨y', -, hy'⟩ := (h.top_eq_side _ _).1 hq
      rw [(Prod.mk.inj hy').1]
      norm_num
    · rw [show u = _ from congrArg Prod.fst (h.injective_side hq.symm)]
      exact cylinderOutCollar_fst_gt _
  · intro hu
    obtain ⟨⟨t, z⟩, hz⟩ : (u, y) ∈ range (cylinderOutCollar Y.carrier) := by
      rw [range_cylinderOutCollar]; exact hu
    exact ⟨(halfLineCoord t, z), by rw [h.outSeam_pos, hz]⟩

/-- A point of the bottom lies in the seam there exactly in the collar. -/
theorem in_mem_inSeam_iff (p : F.carrier) : ιin p ∈ range β₀ ↔ p ∈ range F.outCollar := by
  constructor
  · rintro ⟨⟨a, z⟩, hq⟩
    rcases h.inSeam_cases a z with ⟨-, hqy⟩ | ⟨ha, hqy⟩ <;> rw [hqy] at hq
    · exact ⟨_, h.injective_in hq⟩
    · exact absurd hq.symm (h.side_ne_in ha z p)
  · rintro ⟨⟨t, y⟩, rfl⟩
    exact ⟨_, h.inSeam_neg t y⟩

/-- A point of the top lies in the seam there exactly in the collar. -/
theorem top_mem_outSeam_iff (p : F.carrier) : ιtop p ∈ range β₁ ↔ p ∈ range F.outCollar := by
  constructor
  · rintro ⟨⟨a, z⟩, hq⟩
    rcases h.outSeam_cases a z with ⟨-, hqy⟩ | ⟨ha, hqy⟩ <;> rw [hqy] at hq
    · exact ⟨_, h.injective_top hq⟩
    · exact absurd hq.symm (h.side_ne_top ha z p)
  · rintro ⟨⟨t, y⟩, rfl⟩
    exact ⟨_, h.outSeam_neg t y⟩

/-- The bottom does not meet the seam at the top. -/
theorem in_notMem_outSeam (p : F.carrier) : ιin p ∉ range β₁ := by
  rintro ⟨⟨a, z⟩, hq⟩
  rcases h.outSeam_cases a z with ⟨-, hqy⟩ | ⟨-, hqy⟩ <;> rw [hqy] at hq
  · exact h.in_ne_top _ _ hq.symm
  · obtain ⟨y, -, hy⟩ := (h.in_eq_side _ _).1 hq.symm
    have h1 := cylinderOutCollar_fst_gt (halfLineMk a, z)
    rw [hy] at h1
    norm_num at h1

/-- The top does not meet the seam at the bottom. -/
theorem top_notMem_inSeam (p : F.carrier) : ιtop p ∉ range β₀ := by
  rintro ⟨⟨a, z⟩, hq⟩
  rcases h.inSeam_cases a z with ⟨-, hqy⟩ | ⟨-, hqy⟩ <;> rw [hqy] at hq
  · exact h.in_ne_top _ _ hq
  · obtain ⟨y, -, hy⟩ := (h.top_eq_side _ _).1 hq.symm
    have h1 := cylinderInCollar_fst_lt (halfLineMk a, z)
    rw [hy] at h1
    norm_num at h1

/-- Every point of the boundary is in a seam, on the middle line of the side, or on the bottom or
the top outside the collar of the manifold. -/
theorem point_cases (k : K.carrier) :
    k ∈ range β₀ ∨ k ∈ range β₁ ∨ (∃ y, ιside (midPoint, y) = k) ∨
      (∃ p ∉ range F.outCollar, ιin p = k) ∨ ∃ p ∉ range F.outCollar, ιtop p = k := by
  rcases h.cover k with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨⟨u, y⟩, rfl⟩
  · by_cases hp : p ∈ range F.outCollar
    · exact Or.inl ((h.in_mem_inSeam_iff p).2 hp)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))
  · by_cases hp : p ∈ range F.outCollar
    · exact Or.inr (Or.inl ((h.top_mem_outSeam_iff p).2 hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩)))
  · rcases lt_trichotomy (u : ℝ) (1 / 2) with hu | hu | hu
    · exact Or.inl ((h.side_mem_inSeam_iff u y).2 hu)
    · exact Or.inr (Or.inr (Or.inl ⟨y, by rw [show u = midPoint from Subtype.ext hu]⟩))
    · exact Or.inr (Or.inl ((h.side_mem_outSeam_iff u y).2 hu))

omit h in
/-- A point of the manifold outside the collar below height one is, in the collar, at height at
least one. -/
theorem one_le_of_notMem {p : F.carrier} {t : EuclideanHalfSpace 1} {y : Y.carrier}
    (hp : p ∉ F.outCollar '' {q | halfLineCoord q.1 < 1}) (he : F.outCollar (t, y) = p) :
    1 ≤ halfLineCoord t :=
  le_of_not_gt fun hlt => hp ⟨(t, y), hlt, he⟩

/-- **The bent collar of the boundary of a product**, as a map of points: on the seams it is the
straightening of the corner, and below the height `1 / 4` it is the product collar on the middle
third of the side and on the bottom and the top outside the collar of height one. -/
theorem exists_boundaryMap :
    ∃ G : EuclideanHalfSpace 1 × K.carrier → Icc (0 : ℝ) 1 × F.carrier,
      (∀ t q, G (t, β₀ q) = inCorner F (t, q)) ∧
      (∀ t q, G (t, β₁ q) = outCorner F (t, q)) ∧
      (∀ t (u : Icc (0 : ℝ) 1) y, halfLineCoord t < 1 / 4 → 1 / 3 < (u : ℝ) → (u : ℝ) < 2 / 3 →
        G (t, ιside (u, y)) = sideBend F (t, (u, y))) ∧
      (∀ t p, halfLineCoord t < 1 / 4 → p ∉ F.outCollar '' {q | halfLineCoord q.1 < 1} →
        G (t, ιin p) = cylinderInCollar F.carrier (t, p)) ∧
      (∀ t p, halfLineCoord t < 1 / 4 → p ∉ F.outCollar '' {q | halfLineCoord q.1 < 1} →
        G (t, ιtop p) = cylinderOutCollar F.carrier (t, p)) ∧
      Injective G := by
  let R : EuclideanHalfSpace 1 × K.carrier → Icc (0 : ℝ) 1 × F.carrier → Prop := fun r x =>
    (∃ q, β₀ q = r.2 ∧ x = inCorner F (r.1, q)) ∨ (∃ q, β₁ q = r.2 ∧ x = outCorner F (r.1, q)) ∨
      (∃ y, ιside (midPoint, y) = r.2 ∧ x = sideBend F (r.1, (midPoint, y))) ∨
      (∃ p ∉ range F.outCollar, ιin p = r.2 ∧ x = cylinderInCollar F.carrier (r.1, p)) ∨
      ∃ p ∉ range F.outCollar, ιtop p = r.2 ∧ x = cylinderOutCollar F.carrier (r.1, p)
  have hex : ∀ r, ∃ x, R r x := fun r => by
    rcases h.point_cases r.2 with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨y, hy⟩ | ⟨p, hp, hk⟩ | ⟨p, hp, hk⟩
    · exact ⟨_, Or.inl ⟨q, hq, rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨q, hq, rfl⟩)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hk, rfl⟩)))⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hk, rfl⟩)))⟩
  choose G hG using hex
  have hmid : ∀ y, ιside (midPoint, y) ∉ range β₀ ∧ ιside (midPoint, y) ∉ range β₁ := fun y =>
    ⟨fun hm => ((h.side_mem_inSeam_iff _ y).1 hm).ne rfl,
      fun hm => ((h.side_mem_outSeam_iff _ y).1 hm).ne' rfl⟩
  have hmid_in : ∀ y p, ιin p ≠ ιside (midPoint, y) := fun y p he => by
    obtain ⟨y', -, hy'⟩ := (h.in_eq_side _ _).1 he
    have h1 := congrArg Subtype.val (Prod.mk.inj hy').1
    norm_num [midPoint] at h1
  have hmid_top : ∀ y p, ιtop p ≠ ιside (midPoint, y) := fun y p he => by
    obtain ⟨y', -, hy'⟩ := (h.top_eq_side _ _).1 he
    have h1 := congrArg Subtype.val (Prod.mk.inj hy').1
    norm_num [midPoint] at h1
  have h₀ : ∀ t q, G (t, β₀ q) = inCorner F (t, q) := fun t q => by
    rcases hG (t, β₀ q) with ⟨q', hq', hx⟩ | ⟨q', hq', -⟩ | ⟨y, hy, -⟩ | ⟨p, hp, hk, -⟩ |
      ⟨p, hp, hk, -⟩
    · rw [hx, h.injective_inSeam hq']
    · exact absurd hq'.symm (h.inSeam_ne_outSeam q q')
    · exact absurd ⟨q, hy.symm⟩ (hmid y).1
    · exact absurd ((h.in_mem_inSeam_iff p).1 ⟨q, hk.symm⟩) hp
    · exact absurd ⟨q, hk.symm⟩ (h.top_notMem_inSeam p)
  have h₁ : ∀ t q, G (t, β₁ q) = outCorner F (t, q) := fun t q => by
    rcases hG (t, β₁ q) with ⟨q', hq', -⟩ | ⟨q', hq', hx⟩ | ⟨y, hy, -⟩ | ⟨p, hp, hk, -⟩ |
      ⟨p, hp, hk, -⟩
    · exact absurd hq' (h.inSeam_ne_outSeam q' q)
    · rw [hx, h.injective_outSeam hq']
    · exact absurd ⟨q, hy.symm⟩ (hmid y).2
    · exact absurd ⟨q, hk.symm⟩ (h.in_notMem_outSeam p)
    · exact absurd ((h.top_mem_outSeam_iff p).1 ⟨q, hk.symm⟩) hp
  have hside : ∀ t (u : Icc (0 : ℝ) 1) y, halfLineCoord t < 1 / 4 → 1 / 3 < (u : ℝ) →
      (u : ℝ) < 2 / 3 →
      G (t, ιside (u, y)) = sideBend F (t, (u, y)) := by
    intro t u y ht hu1 hu2
    rcases lt_trichotomy (u : ℝ) (1 / 2) with hu | hu | hu
    · obtain ⟨⟨s, z⟩, hz⟩ : (u, y) ∈ range (cylinderInCollar Y.carrier) := by
        rw [range_cylinderInCollar]; exact hu
      have h1 : (u : ℝ) = halfLineCoord s / (1 + 2 * halfLineCoord s) :=
        (congrArg (fun q => (q.1 : ℝ)) hz).symm.trans (cylinderInCollar_fst _)
      have hs : 1 < halfLineCoord s := by
        have h0 := Manifold.halfLineCoord_nonneg s
        rw [h1, lt_div_iff₀ (by linarith)] at hu1
        linarith
      rw [← hz, ← h.inSeam_pos, h₀, inCorner_of_le (by linarith), Manifold.halfLineMk_coord]
    · have hx := hG (t, ιside (u, y))
      obtain rfl : u = midPoint := Subtype.ext hu
      rcases hx with ⟨q', hq', -⟩ | ⟨q', hq', -⟩ | ⟨y', hy, hx⟩ | ⟨p, hp, hk, -⟩ | ⟨p, hp, hk, -⟩
      · exact absurd ⟨q', hq'⟩ (hmid y).1
      · exact absurd ⟨q', hq'⟩ (hmid y).2
      · rw [hx, show y' = y from (Prod.mk.inj (h.injective_side hy)).2]
      · exact absurd hk (hmid_in y p)
      · exact absurd hk (hmid_top y p)
    · obtain ⟨⟨s, z⟩, hz⟩ : (u, y) ∈ range (cylinderOutCollar Y.carrier) := by
        rw [range_cylinderOutCollar]; exact hu
      have h1 : (u : ℝ) = 1 - halfLineCoord s / (1 + 2 * halfLineCoord s) :=
        (congrArg (fun q => (q.1 : ℝ)) hz).symm.trans (cylinderOutCollar_fst _)
      have hs : 1 < halfLineCoord s := by
        have h0 := Manifold.halfLineCoord_nonneg s
        have h2 : 1 / 3 < halfLineCoord s / (1 + 2 * halfLineCoord s) := by linarith
        rw [lt_div_iff₀ (by linarith)] at h2
        linarith
      rw [← hz, ← h.outSeam_pos, h₁, outCorner_of_le (by linarith), Manifold.halfLineMk_coord]
  have hin : ∀ t p, halfLineCoord t < 1 / 4 → p ∉ F.outCollar '' {q | halfLineCoord q.1 < 1} →
      G (t, ιin p) = cylinderInCollar F.carrier (t, p) := by
    intro t p ht hp
    by_cases hr : p ∈ range F.outCollar
    · obtain ⟨⟨s, y⟩, rfl⟩ := hr
      have hs := one_le_of_notMem hp rfl
      rw [← h.inSeam_neg, h₀, inCorner_of_le_neg (by linarith), neg_neg,
        Manifold.halfLineMk_coord]
    · rcases hG (t, ιin p) with ⟨q', hq', -⟩ | ⟨q', hq', -⟩ | ⟨y', hy, -⟩ | ⟨p', hp', hk, hx⟩ |
        ⟨p', hp', hk, -⟩
      · exact absurd ((h.in_mem_inSeam_iff p).1 ⟨q', hq'⟩) hr
      · exact absurd ⟨q', hq'⟩ (h.in_notMem_outSeam p)
      · exact absurd hy.symm (hmid_in y' p)
      · rw [hx, h.injective_in hk]
      · exact absurd hk.symm (h.in_ne_top p p')
  have htop : ∀ t p, halfLineCoord t < 1 / 4 → p ∉ F.outCollar '' {q | halfLineCoord q.1 < 1} →
      G (t, ιtop p) = cylinderOutCollar F.carrier (t, p) := by
    intro t p ht hp
    by_cases hr : p ∈ range F.outCollar
    · obtain ⟨⟨s, y⟩, rfl⟩ := hr
      have hs := one_le_of_notMem hp rfl
      rw [← h.outSeam_neg, h₁, outCorner_of_le_neg (by linarith), neg_neg,
        Manifold.halfLineMk_coord]
    · rcases hG (t, ιtop p) with ⟨q', hq', -⟩ | ⟨q', hq', -⟩ | ⟨y', hy, -⟩ | ⟨p', hp', hk, -⟩ |
        ⟨p', hp', hk, hx⟩
      · exact absurd ⟨q', hq'⟩ (h.top_notMem_inSeam p)
      · exact absurd ((h.top_mem_outSeam_iff p).1 ⟨q', hq'⟩) hr
      · exact absurd hy.symm (hmid_top y' p)
      · exact absurd hk (h.in_ne_top p' p)
      · rw [hx, h.injective_top hk]
  refine ⟨G, h₀, h₁, hside, hin, htop, ?_⟩
  -- the five kinds of values are told apart by the segment and by the collar of the manifold
  have hlow : ∀ r q, (inCorner F (r, q)).1.1 < 1 / 2 := fun r q => cylinderInCollar_fst_lt _
  have hhigh : ∀ r q, 1 / 2 < (outCorner F (r, q)).1.1 := fun r q => cylinderOutCollar_fst_gt _
  have hinl : Injective (inCorner F) := fun a b he => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (injective_cylinderInCollar he)
    exact (cornerHomeomorph Y.carrier).injective (Prod.ext e1 (F.injective_outCollar e2))
  have hinr : Injective (outCorner F) := fun a b he => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (injective_cylinderOutCollar he)
    exact (cornerHomeomorph Y.carrier).injective (Prod.ext e1 (F.injective_outCollar e2))
  rintro ⟨t, k⟩ ⟨t', k'⟩ he
  rcases hG (t, k) with ⟨q, hq, hx⟩ | ⟨q, hq, hx⟩ | ⟨y, hy, hx⟩ | ⟨p, hp, hk, hx⟩ |
      ⟨p, hp, hk, hx⟩ <;>
    rcases hG (t', k') with ⟨q', hq', hx'⟩ | ⟨q', hq', hx'⟩ | ⟨y', hy', hx'⟩ |
      ⟨p', hp', hk', hx'⟩ | ⟨p', hp', hk', hx'⟩ <;> rw [hx, hx'] at he
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinl he)
    exact Prod.ext rfl (hq.symm.trans hq')
  · exact absurd (congrArg (fun x => (x.1 : ℝ)) he) (((hlow _ _).trans (hhigh _ _)).ne)
  · exact absurd (congrArg (fun x => (x.1 : ℝ)) he) (hlow _ _).ne
  · exact absurd ⟨_, congrArg Prod.snd he⟩ hp'
  · exact absurd ⟨_, congrArg Prod.snd he⟩ hp'
  · exact absurd (congrArg (fun x => (x.1 : ℝ)) he.symm) (((hlow _ _).trans (hhigh _ _)).ne)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinr he)
    exact Prod.ext rfl (hq.symm.trans hq')
  · exact absurd (congrArg (fun x => (x.1 : ℝ)) he) (hhigh _ _).ne'
  · exact absurd ⟨_, congrArg Prod.snd he⟩ hp'
  · exact absurd ⟨_, congrArg Prod.snd he⟩ hp'
  · exact absurd (congrArg (fun x => (x.1 : ℝ)) he).symm (hlow _ _).ne
  · exact absurd (congrArg (fun x => (x.1 : ℝ)) he).symm (hhigh _ _).ne'
  · obtain ⟨e1, e2⟩ := Prod.mk.inj (F.injective_outCollar (congrArg Prod.snd he))
    exact Prod.ext e1 (hy.symm.trans ((congrArg (fun z => ιside (midPoint, z)) e2).trans hy'))
  · exact absurd ⟨_, congrArg Prod.snd he⟩ hp'
  · exact absurd ⟨_, congrArg Prod.snd he⟩ hp'
  · exact absurd ⟨_, congrArg Prod.snd he.symm⟩ hp
  · exact absurd ⟨_, congrArg Prod.snd he.symm⟩ hp
  · exact absurd ⟨_, congrArg Prod.snd he.symm⟩ hp
  · obtain ⟨e1, e2⟩ := Prod.mk.inj (injective_cylinderInCollar he)
    exact Prod.ext e1 (hk.symm.trans ((congrArg ιin e2).trans hk'))
  · exact absurd he (Set.disjoint_iff_forall_ne.1 disjoint_range_cylinderCollars
      (mem_range_self _) (mem_range_self _))
  · exact absurd ⟨_, congrArg Prod.snd he.symm⟩ hp
  · exact absurd ⟨_, congrArg Prod.snd he.symm⟩ hp
  · exact absurd ⟨_, congrArg Prod.snd he.symm⟩ hp
  · exact absurd he.symm (Set.disjoint_iff_forall_ne.1 disjoint_range_cylinderCollars
      (mem_range_self _) (mem_range_self _))
  · obtain ⟨e1, e2⟩ := Prod.mk.inj (injective_cylinderOutCollar he)
    exact Prod.ext e1 (hk.symm.trans ((congrArg ιtop e2).trans hk'))

end IsProductBoundary

end BordismPresentation.Signature

end
