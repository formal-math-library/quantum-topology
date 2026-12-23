import Canon.Geometry.Hyperbolic.PlaneIsometryKind
import Canon.Lemmas.Geometry.Hyperbolic.PlaneIsometry

/-!
# Tests of `UpperHalfPlane.IsometryKind`

* The classification: an isometry has at most one kind (`subsingleton_isometryKind`), and it has
  one exactly when it is not the identity (`nonempty_isometryKind_iff`).
* The kind is read off from the discriminant `(tr g)² - 4 det g` of the matrix, through the
  classes of matrices in Mathlib: negative for the elliptic kind, positive for the hyperbolic one,
  zero for the parabolic one (`isometryKind_eq_elliptic_iff` and its two companions).
* Examples: the dilations `z ↦ a² z` are hyperbolic, the translations `z ↦ z + b` parabolic, the
  half turn `z ↦ -1/z` elliptic, and `1`, `-1` have no kind.
-/

namespace UpperHalfPlane

open scoped MatrixGroups
open Matrix

/-- The three kinds exclude one another: an isometry has at most one kind. -/
theorem subsingleton_isometryKind (g : SL(2, ℝ)) : Subsingleton (IsometryKind g) := by
  refine ⟨fun k k' => ?_⟩
  cases k with
  | elliptic h =>
    have hd := (existsUnique_smul_eq_self_iff g).mp h
    cases k' with
    | elliptic h' => rfl
    | hyperbolic h' => exact absurd hd (not_lt_of_gt ((existsUnique_line_iff g).mp h'))
    | parabolic h' =>
      exact absurd ((existsUnique_smul_onePoint_eq_self_iff g).mp h').2 (ne_of_lt hd)
  | hyperbolic h =>
    have hd := (existsUnique_line_iff g).mp h
    cases k' with
    | elliptic h' => exact absurd hd (not_lt_of_gt ((existsUnique_smul_eq_self_iff g).mp h'))
    | hyperbolic h' => rfl
    | parabolic h' =>
      exact absurd ((existsUnique_smul_onePoint_eq_self_iff g).mp h').2 (ne_of_gt hd)
  | parabolic h =>
    have hd := ((existsUnique_smul_onePoint_eq_self_iff g).mp h).2
    cases k' with
    | elliptic h' => exact absurd hd (ne_of_lt ((existsUnique_smul_eq_self_iff g).mp h'))
    | hyperbolic h' => exact absurd hd (ne_of_gt ((existsUnique_line_iff g).mp h'))
    | parabolic h' => rfl

/-- An isometry has a kind if and only if it is not the identity: every orientation-preserving
isometry other than the identity is elliptic, hyperbolic or parabolic. -/
theorem nonempty_isometryKind_iff (g : SL(2, ℝ)) :
    Nonempty (IsometryKind g) ↔ ∃ z : ℍ, g • z ≠ z := by
  have hcen : (∃ z : ℍ, g • z ≠ z) ↔
      (g : GL (Fin 2) ℝ) ∉ Subgroup.center (GL (Fin 2) ℝ) := by
    rw [← forall_smul_eq_self_iff_mem_center, not_forall]
    rfl
  rw [hcen]
  constructor
  · rintro ⟨k⟩ hc
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hc
    obtain ⟨a, ha⟩ := hc
    have hdiscr : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr = 0 := by
      rw [← ha, Matrix.discr_fin_two]
      simp
      ring
    cases k with
    | elliptic h => exact absurd hdiscr (ne_of_lt ((existsUnique_smul_eq_self_iff g).mp h))
    | hyperbolic h => exact absurd hdiscr (ne_of_gt ((existsUnique_line_iff g).mp h))
    | parabolic h => exact ((existsUnique_smul_onePoint_eq_self_iff g).mp h).1 ⟨a, ha⟩
  · intro hc
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hc
    rcases lt_trichotomy ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr 0 with h | h | h
    · exact ⟨.elliptic ((existsUnique_smul_eq_self_iff g).mpr h)⟩
    · exact ⟨.parabolic ((existsUnique_smul_onePoint_eq_self_iff g).mpr ⟨hc, h⟩)⟩
    · exact ⟨.hyperbolic ((existsUnique_line_iff g).mpr h)⟩

/-- The kind of `g` is the elliptic one exactly when the matrix `g` has negative discriminant. -/
theorem isometryKind_eq_elliptic_iff (g : SL(2, ℝ)) (k : IsometryKind g) :
    (∃ h, k = .elliptic h) ↔ (g : GL (Fin 2) ℝ).IsElliptic := by
  constructor
  · rintro ⟨h, -⟩
    exact (existsUnique_smul_eq_self_iff g).mp h
  · intro hd
    have h := (existsUnique_smul_eq_self_iff g).mpr hd
    exact ⟨h, (subsingleton_isometryKind g).elim _ _⟩

/-- The kind of `g` is the hyperbolic one exactly when the matrix `g` has positive
discriminant. -/
theorem isometryKind_eq_hyperbolic_iff (g : SL(2, ℝ)) (k : IsometryKind g) :
    (∃ h, k = .hyperbolic h) ↔ (g : GL (Fin 2) ℝ).IsHyperbolic := by
  constructor
  · rintro ⟨h, -⟩
    exact (existsUnique_line_iff g).mp h
  · intro hd
    have h := (existsUnique_line_iff g).mpr hd
    exact ⟨h, (subsingleton_isometryKind g).elim _ _⟩

/-- The kind of `g` is the parabolic one exactly when the matrix `g` is not scalar and has
discriminant zero. -/
theorem isometryKind_eq_parabolic_iff (g : SL(2, ℝ)) (k : IsometryKind g) :
    (∃ h, k = .parabolic h) ↔ (g : GL (Fin 2) ℝ).IsParabolic := by
  constructor
  · rintro ⟨h, -⟩
    exact (existsUnique_smul_onePoint_eq_self_iff g).mp h
  · intro hd
    have h := (existsUnique_smul_onePoint_eq_self_iff g).mpr hd
    exact ⟨h, (subsingleton_isometryKind g).elim _ _⟩

/-- The sign attached to a kind by its place in the list elliptic, hyperbolic, parabolic: negative
for the elliptic kind, positive for the hyperbolic one, zero for the parabolic one. -/
def kindSign {g : SL(2, ℝ)} (k : IsometryKind g) : SignType :=
  if k.ctorIdx = 0 then .neg else if k.ctorIdx = 1 then .pos else .zero

/-- The kind of an isometry is read off from the sign of the discriminant `(tr g)² - 4 det g` of
its matrix: elliptic when it is negative, hyperbolic when it is positive, parabolic when it is
zero. -/
theorem kindSign_eq_sign_discr (g : SL(2, ℝ)) (k : IsometryKind g) :
    kindSign k = SignType.sign ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr := by
  cases k with
  | elliptic h => exact (sign_neg ((existsUnique_smul_eq_self_iff g).mp h)).symm
  | hyperbolic h => exact (sign_pos ((existsUnique_line_iff g).mp h)).symm
  | parabolic h =>
    rw [((existsUnique_smul_onePoint_eq_self_iff g).mp h).2, sign_zero]
    rfl

/-- A dilation `z ↦ a² z` with `a² ≠ 1` is hyperbolic, its axis being the imaginary axis, and has
no other kind. -/
theorem isometryKind_slDilation {a : ℝ} (ha : a ≠ 0) (ha1 : a ^ 2 ≠ 1) :
    ∃ h, ∀ k : IsometryKind (slDilation a ha), k = .hyperbolic h :=
  ⟨existsUnique_line_slDilation ha ha1, fun _ => (subsingleton_isometryKind _).elim _ _⟩

/-- A translation `z ↦ z + b` with `b ≠ 0` is parabolic, its fixed boundary point being `∞`, and
has no other kind. -/
theorem isometryKind_slTranslation {b : ℝ} (hb : b ≠ 0) :
    ∃ h, ∀ k : IsometryKind (slTranslation b), k = .parabolic h :=
  ⟨(existsUnique_smul_onePoint_eq_self_iff _).mpr (isParabolic_slTranslation hb),
    fun _ => (subsingleton_isometryKind _).elim _ _⟩

/-- The half turn `z ↦ -1/z` about `i` is elliptic and has no other kind, although it maps every
line through `i` onto itself. -/
theorem isometryKind_slHalfTurn : ∃ h, ∀ k : IsometryKind slHalfTurn, k = .elliptic h := by
  have hell : (slHalfTurn : GL (Fin 2) ℝ).IsElliptic := by
    rw [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, discr_coe_slHalfTurn]
    norm_num
  exact ⟨(existsUnique_smul_eq_self_iff _).mpr hell,
    fun _ => (subsingleton_isometryKind _).elim _ _⟩

/-- The identity matrix has no kind. -/
theorem isEmpty_isometryKind_one : IsEmpty (IsometryKind (1 : SL(2, ℝ))) := by
  rw [← not_nonempty_iff, nonempty_isometryKind_iff]
  simp

/-- The matrix `-1`, which also acts as the identity map, has no kind. -/
theorem isEmpty_isometryKind_neg_one : IsEmpty (IsometryKind (-1 : SL(2, ℝ))) := by
  rw [← not_nonempty_iff, nonempty_isometryKind_iff]
  simp [sl_neg_smul]

end UpperHalfPlane
