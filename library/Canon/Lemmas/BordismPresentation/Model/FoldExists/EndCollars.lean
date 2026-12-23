/-
The four collars of the square piece over an end of a fold.
-/
import Canon.Bordism.TwoCylinder
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Collars of the square piece over an end

Over the incoming end `M` of a surface, a fold is the product of the square and `M`, written
`[0, 1] × ([0, 1] × M)` with height `v` and position `w`.  Its four edges carry collars of width
`1 / 8`: the collars of the cylinder over the cylinder over `M`, cut down.  The source is the edge
`v = 0`, the two sides are `w = 0` and `w = 1`, and the edge `v = 1` runs into the target.

## Main definitions

* `BordismPresentation.Fold.endSource`, `endTop`, `endLeft`, `endRight`: the collars of the edges
  `v = 0`, `v = 1`, `w = 0` and `w = 1`.

## Main results

* For each of them: it is an injective local diffeomorphism, its range lies within `1 / 8` of
  its edge, and its points of half-line coordinate `0` make up the edge.
* `preserves_endSource`: the collar of the source preserves orientation.
* `endSource_inCollar`, `endSource_outCollar`, `endTop_inCollar`, `endTop_outCollar`: the four
  corners.
-/

open scoped Manifold ContDiff
open Set Function BordismB
open Manifold (halfLineMk halfLineCoord shrunkCollar)

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-- The collar of the source edge `v = 0` of the square piece over `M`. -/
def endSource : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier →
    Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier :=
  shrunkCollar (cylinderInCollar (BordismB.cylinder M).carrier) (1 / 8)

/-- The collar of the edge `v = 1` of the square piece over `M`. -/
def endTop : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier →
    Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier :=
  shrunkCollar (cylinderOutCollar (BordismB.cylinder M).carrier) (1 / 8)

/-- The collar of the edge `w = 0` of the square piece over `M`, read along the height. -/
def endLeft : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier →
    Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier :=
  shrunkCollar
    (fun p => sideCollar (BordismB.cylinder M).inCollar (p.1, cylinderDiffeomorph M p.2)) (1 / 8)

/-- The collar of the edge `w = 1` of the square piece over `M`, read along the height. -/
def endRight : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier →
    Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier :=
  shrunkCollar
    (fun p => sideCollar (BordismB.cylinder M).outCollar (p.1, cylinderDiffeomorph M p.2)) (1 / 8)

/-! ### Local diffeomorphisms, injectivity, orientation -/

/-- The collar of the source edge is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endSource :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (endSource M) :=
  Manifold.isLocalDiffeomorph_shrunkCollar isLocalDiffeomorph_cylinderInCollar (by norm_num)

/-- The collar of the edge `v = 1` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endTop :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (endTop M) :=
  Manifold.isLocalDiffeomorph_shrunkCollar isLocalDiffeomorph_cylinderOutCollar (by norm_num)

/-- The collar of the edge `w = 0` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endLeft :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (endLeft M) :=
  Manifold.isLocalDiffeomorph_shrunkCollar (isLocalDiffeomorph_sideCollar_comp
    (cylinderDiffeomorph M) (BordismB.cylinder M).isLocalDiffeomorph_inCollar) (by norm_num)

/-- The collar of the edge `w = 1` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endRight :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (endRight M) :=
  Manifold.isLocalDiffeomorph_shrunkCollar (isLocalDiffeomorph_sideCollar_comp
    (cylinderDiffeomorph M) (BordismB.cylinder M).isLocalDiffeomorph_outCollar) (by norm_num)

/-- The collar of the source edge is injective. -/
theorem injective_endSource : Injective (endSource M) :=
  Manifold.injective_shrunkCollar injective_cylinderInCollar (by norm_num)

/-- The collar of the edge `v = 1` is injective. -/
theorem injective_endTop : Injective (endTop M) :=
  Manifold.injective_shrunkCollar injective_cylinderOutCollar (by norm_num)

/-- The collar of the edge `w = 0` is injective. -/
theorem injective_endLeft : Injective (endLeft M) :=
  Manifold.injective_shrunkCollar
    (injective_sideCollar_comp (cylinderDiffeomorph M) (BordismB.cylinder M).injective_inCollar)
    (by norm_num)

/-- The collar of the edge `w = 1` is injective. -/
theorem injective_endRight : Injective (endRight M) :=
  Manifold.injective_shrunkCollar
    (injective_sideCollar_comp (cylinderDiffeomorph M) (BordismB.cylinder M).injective_outCollar)
    (by norm_num)

/-- The collar of the source edge preserves orientation. -/
theorem preserves_endSource :
    (BordismB.halfLine.prod (BordismB.cylinder M).orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod (BordismB.cylinder M).orientation) (endSource M) :=
  Manifold.Orientation.Preserves.shrunkCollar isLocalDiffeomorph_cylinderInCollar
    (preserves_cylinderInCollar (BordismB.cylinder M).orientation) (by norm_num)

/-! ### Ranges -/

/-- The profile of the collars lies below the diagonal. -/
theorem collarProfile_le_self {t : ℝ} (ht : 0 ≤ t) : collarProfile t ≤ t :=
  div_le_self ht (by linarith)

/-- The collar of the source edge lies in `v < 1 / 8`. -/
theorem range_endSource_subset :
    range (endSource M) ⊆ {z | (z.1 : ℝ) < 1 / 8} := by
  rintro _ ⟨p, rfl⟩
  show ((cylinderInCollar _ _).1 : ℝ) < 1 / 8
  rw [cylinderInCollar_fst]
  exact (collarProfile_le_self (Manifold.halfLineCoord_nonneg _)).trans_lt
    (Manifold.halfLineCoord_halfLineMap_shrink_lt (by norm_num) p.1)

/-- The collar of the edge `v = 1` lies in `7 / 8 < v`. -/
theorem range_endTop_subset :
    range (endTop M) ⊆ {z | 1 - 1 / 8 < (z.1 : ℝ)} := by
  rintro _ ⟨p, rfl⟩
  show 1 - 1 / 8 < ((cylinderOutCollar _ _).1 : ℝ)
  rw [cylinderOutCollar_fst, sub_lt_sub_iff_left]
  exact (collarProfile_le_self (Manifold.halfLineCoord_nonneg _)).trans_lt
    (Manifold.halfLineCoord_halfLineMap_shrink_lt (by norm_num) p.1)

/-- The collar of the edge `w = 0` lies in `w < 1 / 8`. -/
theorem range_endLeft_subset :
    range (endLeft M) ⊆ {z | ((cylinderDiffeomorph M z.2).1 : ℝ) < 1 / 8} := by
  rintro _ ⟨p, rfl⟩
  show ((cylinderInCollar M.carrier _).1 : ℝ) < 1 / 8
  rw [cylinderInCollar_fst]
  exact (collarProfile_le_self (Manifold.halfLineCoord_nonneg _)).trans_lt
    (Manifold.halfLineCoord_halfLineMap_shrink_lt (by norm_num) p.1)

/-- The collar of the edge `w = 1` lies in `7 / 8 < w`. -/
theorem range_endRight_subset :
    range (endRight M) ⊆ {z | 1 - 1 / 8 < ((cylinderDiffeomorph M z.2).1 : ℝ)} := by
  rintro _ ⟨p, rfl⟩
  show 1 - 1 / 8 < ((cylinderOutCollar M.carrier _).1 : ℝ)
  rw [cylinderOutCollar_fst, sub_lt_sub_iff_left]
  exact (collarProfile_le_self (Manifold.halfLineCoord_nonneg _)).trans_lt
    (Manifold.halfLineCoord_halfLineMap_shrink_lt (by norm_num) p.1)

/-- The collars of the edges `v = 0` and `v = 1` are disjoint. -/
theorem disjoint_range_endSource_endTop :
    Disjoint (range (endSource M)) (range (endTop M)) :=
  disjoint_left.2 fun z h h' => by
    have h₁ : (z.1 : ℝ) < 1 / 8 := range_endSource_subset M h
    have h₂ : 1 - 1 / 8 < (z.1 : ℝ) := range_endTop_subset M h'
    linarith

/-- The collars of the edges `w = 0` and `w = 1` are disjoint. -/
theorem disjoint_range_endLeft_endRight :
    Disjoint (range (endLeft M)) (range (endRight M)) :=
  disjoint_left.2 fun z h h' => by
    have h₁ : ((cylinderDiffeomorph M z.2).1 : ℝ) < 1 / 8 := range_endLeft_subset M h
    have h₂ : 1 - 1 / 8 < ((cylinderDiffeomorph M z.2).1 : ℝ) := range_endRight_subset M h'
    linarith

/-! ### The edges -/

/-- At depth zero the collar of the source edge covers `v = 0`. -/
theorem image_endSource_zero :
    endSource M '' {p | p.1.1 0 = 0} = {z | (z.1 : ℝ) = 0} := by
  refine Subset.antisymm ?_ fun z (hz : (z.1 : ℝ) = 0) =>
    ⟨(halfLineMk 0, z.2), by simp [halfLineMk], ?_⟩
  · rintro _ ⟨p, hp : p.1.1 0 = 0, rfl⟩
    show ((endSource M p).1 : ℝ) = 0
    rw [endSource, Manifold.shrunkCollar_of_lt (by norm_num) (by rw [hp]; norm_num)]
    exact (cylinderInCollar_fst_eq_zero_iff p).2 hp
  · rw [endSource, Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
    exact Prod.ext (Subtype.ext (by rw [(cylinderInCollar_fst_eq_zero_iff _).2 (by simp), hz])) rfl

/-- At depth zero the collar of the edge `w = 0` covers `w = 0`. -/
theorem image_endLeft_zero :
    endLeft M '' {p | p.1.1 0 = 0} = {z | ((cylinderDiffeomorph M z.2).1 : ℝ) = 0} := by
  refine Subset.antisymm ?_ fun z (hz : ((cylinderDiffeomorph M z.2).1 : ℝ) = 0) =>
    ⟨(halfLineMk 0, (cylinderDiffeomorph M).symm (z.1, (cylinderDiffeomorph M z.2).2)),
      by simp [halfLineMk], ?_⟩
  · rintro _ ⟨p, hp : p.1.1 0 = 0, rfl⟩
    show ((cylinderDiffeomorph M (endLeft M p).2).1 : ℝ) = 0
    rw [endLeft, Manifold.shrunkCollar_of_lt (by norm_num) (by rw [hp]; norm_num)]
    exact (cylinderInCollar_fst_eq_zero_iff (X := M.carrier)
      (p.1, (cylinderDiffeomorph M p.2).2)).2 hp
  · rw [endLeft, Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
    refine Prod.ext (by simp [sideCollar]) ((cylinderDiffeomorph M).injective ?_)
    simp only [sideCollar, Diffeomorph.apply_symm_apply]
    exact Prod.ext (Subtype.ext
      (((cylinderInCollar_fst_eq_zero_iff (X := M.carrier) _).2 (by simp)).trans hz.symm)) rfl

/-- At depth zero the collar of the edge `w = 1` covers `w = 1`. -/
theorem image_endRight_zero :
    endRight M '' {p | p.1.1 0 = 0} = {z | ((cylinderDiffeomorph M z.2).1 : ℝ) = 1} := by
  refine Subset.antisymm ?_ fun z (hz : ((cylinderDiffeomorph M z.2).1 : ℝ) = 1) =>
    ⟨(halfLineMk 0, (cylinderDiffeomorph M).symm (z.1, (cylinderDiffeomorph M z.2).2)),
      by simp [halfLineMk], ?_⟩
  · rintro _ ⟨p, hp : p.1.1 0 = 0, rfl⟩
    show ((cylinderDiffeomorph M (endRight M p).2).1 : ℝ) = 1
    rw [endRight, Manifold.shrunkCollar_of_lt (by norm_num) (by rw [hp]; norm_num)]
    exact (cylinderOutCollar_fst_eq_one_iff (X := M.carrier)
      (p.1, (cylinderDiffeomorph M p.2).2)).2 hp
  · rw [endRight, Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
    refine Prod.ext (by simp [sideCollar]) ((cylinderDiffeomorph M).injective ?_)
    simp only [sideCollar, Diffeomorph.apply_symm_apply]
    exact Prod.ext (Subtype.ext
      (((cylinderOutCollar_fst_eq_one_iff (X := M.carrier) _).2 (by simp)).trans hz.symm)) rfl

/-! ### Corners -/

/-- The corner `v = w = 0`. -/
theorem endSource_inCollar {s t : EuclideanHalfSpace 1} (x : M.carrier)
    (hs : s.1 0 < 1 / 32) (ht : t.1 0 < 1 / 32) :
    endSource M (s, (BordismB.cylinder M).inCollar (t, x)) =
      endLeft M (t, (BordismB.cylinder M).inCollar (s, x)) := by
  rw [endSource, endLeft, Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num; linarith),
    Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num; linarith)]
  rfl

/-- The corner `v = 0`, `w = 1`. -/
theorem endSource_outCollar {s t : EuclideanHalfSpace 1} (x : M.carrier)
    (hs : s.1 0 < 1 / 32) (ht : t.1 0 < 1 / 32) :
    endSource M (s, (BordismB.cylinder M).outCollar (t, x)) =
      endRight M (t, (BordismB.cylinder M).inCollar (s, x)) := by
  rw [endSource, endRight, Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num; linarith),
    Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num; linarith)]
  rfl

/-- The corner `v = 1`, `w = 0`. -/
theorem endTop_inCollar {s t : EuclideanHalfSpace 1} (x : M.carrier)
    (hs : s.1 0 < 1 / 32) (ht : t.1 0 < 1 / 32) :
    endTop M (s, (BordismB.cylinder M).inCollar (t, x)) =
      endLeft M (t, (BordismB.cylinder M).outCollar (s, x)) := by
  rw [endTop, endLeft, Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num; linarith),
    Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num; linarith)]
  rfl

/-- The corner `v = w = 1`. -/
theorem endTop_outCollar {s t : EuclideanHalfSpace 1} (x : M.carrier)
    (hs : s.1 0 < 1 / 32) (ht : t.1 0 < 1 / 32) :
    endTop M (s, (BordismB.cylinder M).outCollar (t, x)) =
      endRight M (t, (BordismB.cylinder M).outCollar (s, x)) := by
  rw [endTop, endRight, Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num; linarith),
    Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num; linarith)]
  rfl

end BordismPresentation.Fold
