/-
The collars of a cylinder `[0, 1] × X`: local diffeomorphisms onto the two halves.
-/
import Canon.Bordism.CylinderCollar
import Canon.Lemmas.Manifold.HalfLineProd
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The collars of a cylinder

For a manifold `X`, the maps `BordismB.cylinderInCollar X` and `BordismB.cylinderOutCollar X` from
`[0, ∞) × X` to `[0, 1] × X` are injective local diffeomorphisms with the disjoint images
`[0, 1/2) × X` and `(1/2, 1] × X`, and when `X` has no boundary the boundary of `[0, 1] × X`
consists of the images of `{0} × X` under the two maps.  All statements are for the product
model `(𝓡∂ 1).prod I`.
-/

open scoped ContDiff Topology Manifold
open Set Manifold

noncomputable section

namespace BordismB

/-! ### The profile -/

/-- The collar profile is nonnegative on `[0, ∞)`. -/
theorem collarProfile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ collarProfile t := by
  unfold collarProfile; positivity

/-- The collar profile is less than `1/2` on `[0, ∞)`. -/
theorem collarProfile_lt_half {t : ℝ} (ht : 0 ≤ t) : collarProfile t < 1 / 2 := by
  unfold collarProfile
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The collar profile vanishes at `0`. -/
theorem collarProfile_zero : collarProfile 0 = 0 := by simp [collarProfile]

/-- On `[0, ∞)` the collar profile vanishes only at `0`. -/
theorem collarProfile_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) : collarProfile t = 0 ↔ t = 0 := by
  unfold collarProfile
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · intro h; exact Or.inl h

/-- The inverse `s ↦ s / (1 - 2 s)` of the collar profile. -/
def collarProfileInv (s : ℝ) : ℝ := s / (1 - 2 * s)

/-- `collarProfileInv` is a left inverse of the collar profile on `(-1/2, ∞)`. -/
theorem collarProfileInv_collarProfile {t : ℝ} (ht : -(1 / 2) < t) :
    collarProfileInv (collarProfile t) = t := by
  unfold collarProfileInv collarProfile
  have h1 : (1 + 2 * t) ≠ 0 := by linarith
  have h2 : 1 - 2 * (t / (1 + 2 * t)) = 1 / (1 + 2 * t) := by field_simp; ring
  rw [h2, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h1]

/-- `collarProfileInv` is a right inverse of the collar profile on `(-∞, 1/2)`. -/
theorem collarProfile_collarProfileInv {s : ℝ} (hs : s < 1 / 2) :
    collarProfile (collarProfileInv s) = s := by
  unfold collarProfileInv collarProfile
  have h1 : (1 - 2 * s) ≠ 0 := by linarith
  have h2 : 1 + 2 * (s / (1 - 2 * s)) = 1 / (1 - 2 * s) := by field_simp; ring
  rw [h2, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h1]

/-- The collar profile is smooth on `(-1/2, ∞)`. -/
theorem contDiffOn_collarProfile : ContDiffOn ℝ ∞ collarProfile (Ioi (-(1 / 2))) := by
  unfold collarProfile
  refine contDiffOn_id.div (by fun_prop) ?_
  intro t ht
  have : -(1/2) < t := ht
  linarith

/-- The inverse of the collar profile is smooth on `(-∞, 1/2)`. -/
theorem contDiffOn_collarProfileInv : ContDiffOn ℝ ∞ collarProfileInv (Iio (1 / 2)) := by
  unfold collarProfileInv
  refine contDiffOn_id.div (by fun_prop) ?_
  intro t ht
  have : t < 1/2 := ht
  linarith

/-- The inverse of the collar profile is nonnegative on `[0, 1/2)`. -/
theorem collarProfileInv_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2) : 0 ≤ collarProfileInv s := by
  unfold collarProfileInv
  exact div_nonneg hs (by linarith)

/-! ### The collars of the cylinder -/

section Formulas

variable {X : Type}

/-- The interval coordinate of `cylinderInCollar X (t, x)` is `t / (1 + 2 t)`. -/
theorem cylinderInCollar_fst (p : EuclideanHalfSpace 1 × X) :
    ((cylinderInCollar X p).1 : ℝ) = collarProfile (halfLineCoord p.1) := by
  have h0 := collarProfile_nonneg (halfLineCoord_nonneg p.1)
  have h1 := collarProfile_lt_half (halfLineCoord_nonneg p.1)
  simp only [cylinderInCollar]
  rw [projIcc_of_mem zero_le_one ⟨h0, by linarith⟩]

/-- The in-collar of the cylinder does not move the `X` coordinate. -/
theorem cylinderInCollar_snd (p : EuclideanHalfSpace 1 × X) : (cylinderInCollar X p).2 = p.2 := rfl

/-- The interval coordinate of `cylinderOutCollar X (t, x)` is `1 - t / (1 + 2 t)`. -/
theorem cylinderOutCollar_fst (p : EuclideanHalfSpace 1 × X) :
    ((cylinderOutCollar X p).1 : ℝ) = 1 - collarProfile (halfLineCoord p.1) := by
  have h0 := collarProfile_nonneg (halfLineCoord_nonneg p.1)
  have h1 := collarProfile_lt_half (halfLineCoord_nonneg p.1)
  simp only [cylinderOutCollar]
  rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

/-- The out-collar of the cylinder does not move the `X` coordinate. -/
theorem cylinderOutCollar_snd (p : EuclideanHalfSpace 1 × X) : (cylinderOutCollar X p).2 = p.2 :=
  rfl

/-- The in-collar of the cylinder stays in the lower half `[0, 1/2) × X`. -/
theorem cylinderInCollar_fst_lt (p : EuclideanHalfSpace 1 × X) :
    ((cylinderInCollar X p).1 : ℝ) < 1 / 2 := by
  rw [cylinderInCollar_fst]
  exact collarProfile_lt_half (halfLineCoord_nonneg p.1)

/-- The out-collar of the cylinder stays in the upper half `(1/2, 1] × X`. -/
theorem cylinderOutCollar_fst_gt (p : EuclideanHalfSpace 1 × X) :
    1 / 2 < ((cylinderOutCollar X p).1 : ℝ) := by
  rw [cylinderOutCollar_fst]
  have := collarProfile_lt_half (halfLineCoord_nonneg p.1)
  linarith

/-- The in-collar of the cylinder is injective. -/
theorem injective_cylinderInCollar : Function.Injective (cylinderInCollar X) := by
  intro p q h
  have h1 : ((cylinderInCollar X p).1 : ℝ) = ((cylinderInCollar X q).1 : ℝ) := by rw [h]
  have h2 : (cylinderInCollar X p).2 = (cylinderInCollar X q).2 := by rw [h]
  rw [cylinderInCollar_fst, cylinderInCollar_fst] at h1
  have h3 := congrArg collarProfileInv h1
  rw [collarProfileInv_collarProfile (lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg p.1)),
    collarProfileInv_collarProfile (lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg q.1))] at h3
  exact Prod.ext (halfLine_ext h3) h2

/-- The out-collar of the cylinder is injective. -/
theorem injective_cylinderOutCollar : Function.Injective (cylinderOutCollar X) := by
  intro p q h
  have h1 : ((cylinderOutCollar X p).1 : ℝ) = ((cylinderOutCollar X q).1 : ℝ) := by rw [h]
  have h2 : (cylinderOutCollar X p).2 = (cylinderOutCollar X q).2 := by rw [h]
  rw [cylinderOutCollar_fst, cylinderOutCollar_fst] at h1
  have h1' : collarProfile (halfLineCoord p.1) = collarProfile (halfLineCoord q.1) := by linarith
  have h3 := congrArg collarProfileInv h1'
  rw [collarProfileInv_collarProfile (lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg p.1)),
    collarProfileInv_collarProfile (lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg q.1))] at h3
  exact Prod.ext (halfLine_ext h3) h2

/-- The image of the in-collar of the cylinder is `[0, 1/2) × X`. -/
theorem range_cylinderInCollar :
    range (cylinderInCollar X) = {q : Icc (0 : ℝ) 1 × X | (q.1 : ℝ) < 1 / 2} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact cylinderInCollar_fst_lt p
  · intro hq
    have hq' : (q.1 : ℝ) < 1 / 2 := hq
    have h0 : 0 ≤ collarProfileInv (q.1 : ℝ) := collarProfileInv_nonneg q.1.2.1 hq'
    refine ⟨(halfLineMk (collarProfileInv (q.1 : ℝ)), q.2), ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [cylinderInCollar_fst]
    simp only [halfLineCoord_mk_of_nonneg h0]
    exact collarProfile_collarProfileInv hq'

/-- The image of the out-collar of the cylinder is `(1/2, 1] × X`. -/
theorem range_cylinderOutCollar :
    range (cylinderOutCollar X) = {q : Icc (0 : ℝ) 1 × X | 1 / 2 < (q.1 : ℝ)} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact cylinderOutCollar_fst_gt p
  · intro hq
    have hq' : 1 / 2 < (q.1 : ℝ) := hq
    have hq1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    have h0 : 0 ≤ collarProfileInv (1 - (q.1 : ℝ)) :=
      collarProfileInv_nonneg (by linarith) (by linarith)
    refine ⟨(halfLineMk (collarProfileInv (1 - (q.1 : ℝ))), q.2), ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [cylinderOutCollar_fst]
    simp only [halfLineCoord_mk_of_nonneg h0]
    rw [collarProfile_collarProfileInv (by linarith)]
    ring

/-- The two collars of the cylinder have disjoint images. -/
theorem disjoint_range_cylinderCollars :
    Disjoint (range (cylinderInCollar X)) (range (cylinderOutCollar X)) := by
  rw [range_cylinderInCollar, range_cylinderOutCollar, Set.disjoint_left]
  intro q h1 h2
  have h1' : (q.1 : ℝ) < 1 / 2 := h1
  have h2' : 1 / 2 < (q.1 : ℝ) := h2
  linarith

/-- The in-collar of the cylinder sends `(0, x)` to `(0, x)`. -/
theorem cylinderInCollar_fst_eq_zero_iff (p : EuclideanHalfSpace 1 × X) :
    ((cylinderInCollar X p).1 : ℝ) = 0 ↔ halfLineCoord p.1 = 0 := by
  rw [cylinderInCollar_fst, collarProfile_eq_zero_iff (halfLineCoord_nonneg p.1)]

/-- The out-collar of the cylinder sends `(0, x)` to `(1, x)`. -/
theorem cylinderOutCollar_fst_eq_one_iff (p : EuclideanHalfSpace 1 × X) :
    ((cylinderOutCollar X p).1 : ℝ) = 1 ↔ halfLineCoord p.1 = 0 := by
  rw [cylinderOutCollar_fst, ← collarProfile_eq_zero_iff (halfLineCoord_nonneg p.1)]
  constructor <;> intro h <;> linarith

end Formulas

section Collars

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- The in-collar of the cylinder is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cylinderInCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (cylinderInCollar X) := by
  intro p
  refine isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := I) (N := X)
    (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioi (-(1 / 2))) (V := Iio (1 / 2)) isOpen_Ioi
    isOpen_Iio contDiffOn_collarProfile contDiffOn_collarProfileInv ?_ ?_ ?_ ?_ ?_
  · intro t _ ht0
    have h0 := collarProfile_nonneg (mem_Ici.1 ht0)
    have h1 := collarProfile_lt_half (mem_Ici.1 ht0)
    exact ⟨h1, h0, by linarith⟩
  · intro s hs hs01
    have h0 := collarProfileInv_nonneg hs01.1 hs
    exact ⟨lt_of_lt_of_le (by norm_num) h0, h0⟩
  · intro t ht _
    exact collarProfileInv_collarProfile ht
  · intro s hs _
    exact collarProfile_collarProfileInv hs
  · exact lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg p.1)

/-- The out-collar of the cylinder is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cylinderOutCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (cylinderOutCollar X) := by
  intro p
  have hφ : ContDiffOn ℝ ∞ (fun t => 1 - collarProfile t) (Ioi (-(1 / 2))) :=
    contDiffOn_const.sub contDiffOn_collarProfile
  have hψ : ContDiffOn ℝ ∞ (fun s => collarProfileInv (1 - s)) (Ioi (1 / 2)) := by
    refine contDiffOn_collarProfileInv.comp (contDiffOn_const.sub contDiffOn_id) ?_
    intro s hs
    have : 1 / 2 < s := hs
    show 1 - s < 1 / 2
    linarith
  refine isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := I) (N := X)
    (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioi (-(1 / 2))) (V := Ioi (1 / 2)) isOpen_Ioi
    isOpen_Ioi hφ hψ ?_ ?_ ?_ ?_ ?_
  · intro t _ ht0
    have h0 := collarProfile_nonneg (mem_Ici.1 ht0)
    have h1 := collarProfile_lt_half (mem_Ici.1 ht0)
    exact ⟨by show 1 / 2 < 1 - collarProfile t; linarith, by linarith, by linarith⟩
  · intro s hs hs01
    have hs' : 1 / 2 < s := hs
    have h0 : 0 ≤ collarProfileInv (1 - s) :=
      collarProfileInv_nonneg (by linarith [hs01.2]) (by linarith)
    exact ⟨lt_of_lt_of_le (by norm_num) h0, h0⟩
  · intro t ht _
    show collarProfileInv (1 - (1 - collarProfile t)) = t
    rw [sub_sub_cancel]
    exact collarProfileInv_collarProfile ht
  · intro s hs _
    have hs' : 1 / 2 < s := hs
    show 1 - collarProfile (collarProfileInv (1 - s)) = s
    rw [collarProfile_collarProfileInv (by linarith)]
    ring
  · exact lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg p.1)

/-- The boundary of the cylinder `[0, 1] × X` over a manifold without boundary consists of the
images of `{0} × X` under its two collars. -/
theorem boundary_cylinder [BoundarylessManifold I X] :
    ((𝓡∂ 1).prod I).boundary (Icc (0 : ℝ) 1 × X) =
      cylinderInCollar X '' {p | p.1.1 0 = 0} ∪ cylinderOutCollar X '' {p | p.1.1 0 = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  ext q
  constructor
  · rintro ⟨hq, -⟩
    rcases hq with hq | hq
    · left
      refine ⟨(halfLineMk 0, q.2), by simp [halfLineMk], ?_⟩
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [cylinderInCollar_fst]
      simp [collarProfile_zero, hq]
    · right
      refine ⟨(halfLineMk 0, q.2), by simp [halfLineMk], ?_⟩
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [cylinderOutCollar_fst]
      have hq' : q.1 = ⊤ := hq
      simp [collarProfile_zero, hq']
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · refine ⟨Or.inl (Subtype.ext ?_), mem_univ _⟩
      exact (cylinderInCollar_fst_eq_zero_iff p).2 hp
    · refine ⟨Or.inr (Subtype.ext ?_), mem_univ _⟩
      exact (cylinderOutCollar_fst_eq_one_iff p).2 hp

end Collars

end BordismB
