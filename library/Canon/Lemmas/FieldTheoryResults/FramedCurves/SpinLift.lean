/-
Lifts of curves of matrices of positive determinant to the spin group.
-/
import Canon.Lemmas.FurtherNotions.SpinReduction.EquivariantDeformation
import Canon.Lemmas.FurtherNotions.SpinReduction.SpinGroup

/-!
# Lifts of matrices to the spin group

A continuous curve of matrices of positive determinant has two lifts to the spin group, which differ
by the sign.  Both are multiplied by the same element of the spin group from the time `0` to the
time `1`.  This element does not change under homotopies that keep the ends, and a full turn changes
its sign.

## Main definitions

* `FieldTheoryResults.FramedCurves.polar A`: the orthogonal part of the matrix `A`.
* `FieldTheoryResults.FramedCurves.HasTurning γ r`: the lifts of the curve `γ` are multiplied by `r`.

## Main results

* `FieldTheoryResults.FramedCurves.exists_lift`
* `FieldTheoryResults.FramedCurves.HasTurning.of_homotopy_of_ends`
* `FieldTheoryResults.FramedCurves.HasTurning.mul_planeRotation`
-/

open Set Matrix InnerProductSpace FurtherNotions.SpinReduction

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {n : ℕ}

attribute [local instance] isTopologicalGroup_spin

/-- The orthogonal part of a matrix of positive determinant in its polar decomposition. -/
def polar (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * invSqrt (Aᵀ * A)

section Polar

variable {A O : Matrix (Fin n) (Fin n) ℝ}

theorem posDef_transpose_mul (hA : A ∈ DetPos (Fin n)) : (Aᵀ * A).PosDef := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).2 (ne_of_gt hA).isUnit
  simpa using Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_of_isUnit hu)

/-- The orthogonal part is a rotation. -/
theorem polar_mem (hA : A ∈ DetPos (Fin n)) : polar A ∈ specialOrthogonalGroup (Fin n) ℝ := by
  have hG := posDef_transpose_mul hA
  have hS : (invSqrt (Aᵀ * A))ᵀ = invSqrt (Aᵀ * A) := by
    simpa using (posDef_invSqrt hG).isHermitian.eq
  have h1 : (polar A)ᵀ * polar A = 1 := by
    rw [polar, Matrix.transpose_mul, hS, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ,
      ← Matrix.mul_assoc, invSqrt_mul_mul hG]
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ ℝ).2 h1, ?_⟩
  have h2 := congrArg Matrix.det h1
  have h3 : 0 < (polar A).det := by
    rw [polar, Matrix.det_mul]
    exact mul_pos hA (posDef_invSqrt hG).det_pos
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
  nlinarith

/-- The orthogonal part commutes with rotations from the right. -/
theorem polar_mul (hA : A ∈ DetPos (Fin n)) (hO : O ∈ specialOrthogonalGroup (Fin n) ℝ) :
    polar (A * O) = polar A * O := by
  have hO' := (mem_specialOrthogonalGroup_iff.1 hO).1
  have h := invSqrt_conj (posDef_transpose_mul hA) hO'
  have h1 : O * Oᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).1 hO'
  rw [polar, polar, Matrix.transpose_mul, Matrix.mul_assoc Oᵀ, ← Matrix.mul_assoc Aᵀ,
    ← Matrix.mul_assoc Oᵀ, h, Matrix.mul_assoc, ← Matrix.mul_assoc O, ← Matrix.mul_assoc O, h1,
    Matrix.one_mul, Matrix.mul_assoc]

/-- The orthogonal part commutes with rotations from the left. -/
theorem polar_mul_left (hO : O ∈ specialOrthogonalGroup (Fin n) ℝ) :
    polar (O * A) = O * polar A := by
  have h1 : Oᵀ * O = 1 := (mem_orthogonalGroup_iff' _ ℝ).1 (mem_specialOrthogonalGroup_iff.1 hO).1
  rw [polar, polar, Matrix.transpose_mul, Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Oᵀ, h1,
    Matrix.one_mul, Matrix.mul_assoc]

theorem continuousOn_polar : ContinuousOn polar (DetPos (Fin n)) := by
  have h1 : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => Aᵀ * A :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  exact continuousOn_id.mul (continuousOn_invSqrt.comp h1.continuousOn fun A hA =>
    posDef_transpose_mul hA)

end Polar

/-- The lifts of a matrix differ by the sign. -/
theorem exists_eq_spinSign_mul {g h : spin (EuclideanSpace ℝ (Fin n))}
    (hgh : rotation n g = rotation n h) : ∃ ε, h = spinSign n ε * g := by
  obtain ⟨ε, hε⟩ := (rotation_eq_one_iff_exists_spinSign (h * g⁻¹)).1 (by
    rw [map_mul, map_inv, hgh, mul_inv_cancel])
  exact ⟨ε, by rw [hε, inv_mul_cancel_right]⟩

section Lift

variable {X : Type*} [TopologicalSpace X] {γ : X → Matrix (Fin n) (Fin n) ℝ}

/-- Continuous matrices of positive determinant over a simply connected space have a continuous
lift. -/
theorem exists_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (hγ : Continuous γ)
    (hp : ∀ x, γ x ∈ DetPos (Fin n)) {x₀ : X} {g₀ : spin (EuclideanSpace ℝ (Fin n))}
    (h₀ : (rotation n g₀).1 = polar (γ x₀)) :
    ∃ δ : C(X, spin (EuclideanSpace ℝ (Fin n))), δ x₀ = g₀ ∧
      ∀ x, (rotation n (δ x)).1 = polar (γ x) := by
  obtain ⟨δ, ⟨h1, h2⟩, -⟩ := (isCoveringMap_rotation n).existsUnique_continuousMap_lifts
    (⟨fun x => ⟨polar (γ x), polar_mem (hp x)⟩,
      (continuousOn_polar.comp_continuous hγ hp).subtype_mk _⟩ :
        C(X, specialOrthogonalGroup (Fin n) ℝ)) x₀ g₀ (Subtype.ext h₀)
  exact ⟨δ, h1, fun x => congrArg Subtype.val (congrFun h2 x)⟩

/-- Two continuous lifts over a connected space differ by one sign. -/
theorem exists_lift_eq [PreconnectedSpace X] [Nonempty X]
    {δ δ' : X → spin (EuclideanSpace ℝ (Fin n))} (hδ : Continuous δ) (hδ' : Continuous δ')
    (h : ∀ x, rotation n (δ x) = rotation n (δ' x)) : ∃ ε, ∀ x, δ' x = spinSign n ε * δ x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨ε, hε⟩ := exists_eq_spinSign_mul (h x₀)
  refine ⟨ε, congrFun ((isCoveringMap_rotation n).eq_of_comp_eq hδ' (continuous_const.mul hδ)
    (funext fun x => ?_) x₀ hε)⟩
  simp [h]

end Lift

/-- The lifts of the matrices `γ t` are multiplied by `r` from the time `0` to the time `1`. -/
def HasTurning (γ : ℝ → Matrix (Fin n) (Fin n) ℝ) (r : spin (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ δ : ℝ → spin (EuclideanSpace ℝ (Fin n)), Continuous δ ∧
    (∀ t, (rotation n (δ t)).1 = polar (γ t)) ∧ δ 1 = r * δ 0

namespace HasTurning

variable {γ : ℝ → Matrix (Fin n) (Fin n) ℝ} {r r' : spin (EuclideanSpace ℝ (Fin n))}

/-- Every lift is multiplied by the same element. -/
theorem apply_one (h : HasTurning γ r) {δ : ℝ → spin (EuclideanSpace ℝ (Fin n))} (hδ : Continuous δ)
    (hγ : ∀ t, (rotation n (δ t)).1 = polar (γ t)) : δ 1 = r * δ 0 := by
  obtain ⟨δ', hδ', hγ', h1⟩ := h
  obtain ⟨ε, hε⟩ := exists_lift_eq hδ' hδ fun t => Subtype.ext ((hγ' t).trans (hγ t).symm)
  rw [hε, hε, h1, ← mul_assoc, ← mul_assoc, (commute_spinSign ε r).eq]

theorem unique (h : HasTurning γ r) (h' : HasTurning γ r') : r = r' := by
  obtain ⟨δ, hδ, hγ, h1⟩ := h
  exact mul_right_cancel (h1.symm.trans (h'.apply_one hδ hγ))

/-- The element does not change under a homotopy that keeps the relative position of the ends. -/
theorem of_homotopy {H : ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    (hp : ∀ x, H x ∈ DetPos (Fin n)) {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ s, polar (H (s, 1)) = c * polar (H (s, 0))) {s : ℝ}
    (h : HasTurning (fun t => H (s, t)) r) (s' : ℝ) : HasTurning (fun t => H (s', t)) r := by
  obtain ⟨g, hg⟩ := rotation_surjective n ⟨polar (H (0, 0)), polar_mem (hp _)⟩
  obtain ⟨δ, -, hδ⟩ := exists_lift hH hp (congrArg Subtype.val hg)
  have h1 : ∀ s, (rotation n (δ (s, 1) * (δ (s, 0))⁻¹)).1 = c := fun s => by
    have h2 : (rotation n (δ (s, 0))).1 * ((rotation n (δ (s, 0)))⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (rotation n (δ (s, 0))))
    rw [map_mul, map_inv]
    show (rotation n (δ (s, 1))).1 * ((rotation n (δ (s, 0)))⁻¹).1 = c
    rw [hδ, hc, ← hδ (s, 0), Matrix.mul_assoc, h2, Matrix.mul_one]
  have h3 := congrFun ((isCoveringMap_rotation n).eq_of_comp_eq
    (g₁ := fun s => δ (s, 1) * (δ (s, 0))⁻¹) (g₂ := fun _ => δ (s, 1) * (δ (s, 0))⁻¹)
    (by fun_prop) continuous_const (funext fun s' => Subtype.ext ((h1 s').trans (h1 s).symm)) s rfl)
      s'
  have h4 := h.apply_one (δ := fun t => δ (s, t)) (by fun_prop) fun t => hδ (s, t)
  refine ⟨fun t => δ (s', t), by fun_prop, fun t => hδ (s', t), ?_⟩
  rw [← mul_inv_eq_iff_eq_mul] at h4 ⊢
  exact h3.trans h4

/-- The element does not change under a homotopy that keeps the ends, or keeps them equal. -/
theorem of_homotopy_of_ends {H : ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    (hp : ∀ x, H x ∈ DetPos (Fin n))
    (h01 : (∀ s, H (s, 1) = H (0, 1) ∧ H (s, 0) = H (0, 0)) ∨ ∀ s, H (s, 1) = H (s, 0)) {s : ℝ}
    (h : HasTurning (fun t => H (s, t)) r) (s' : ℝ) : HasTurning (fun t => H (s', t)) r := by
  have hO : ∀ x, (polar (H x))ᵀ * polar (H x) = 1 := fun x =>
    (mem_orthogonalGroup_iff' _ ℝ).1 (mem_specialOrthogonalGroup_iff.1 (polar_mem (hp x))).1
  rcases h01 with h01 | h01
  · refine of_homotopy hH hp (c := polar (H (0, 1)) * (polar (H (0, 0)))ᵀ) (fun s => ?_) h s'
    rw [(h01 s).1, (h01 s).2, Matrix.mul_assoc, hO, Matrix.mul_one]
  · exact of_homotopy hH hp (c := 1) (fun s => by rw [h01, Matrix.one_mul]) h s'

/-- A full turn changes the sign. -/
theorem mul_planeRotation (h : HasTurning γ r) (hp : ∀ t, γ t ∈ DetPos (Fin n)) {i j : Fin n}
    (hij : i ≠ j) : HasTurning (fun t => γ t * (rotationLoop i j hij
      (Circle.exp (2 * Real.pi * projIcc (0 : ℝ) 1 zero_le_one t))).1) (spinSign n (-1) * r) := by
  obtain ⟨δ, hδ, hγ, h1⟩ := h
  obtain ⟨η, hη⟩ := exists_path_planeRotation i j hij
  refine ⟨fun t => δ t * η (projIcc 0 1 zero_le_one t),
    hδ.mul (η.continuous.comp continuous_projIcc), fun t => ?_, ?_⟩
  · show _ = polar (γ t * planeRotation i j _)
    rw [← hη, polar_mul (hp t) (rotation n _).2, map_mul]
    exact congrArg (· * (rotation n _).1) (hγ t)
  · show δ 1 * η (projIcc 0 1 _ 1) = _ * _ * (δ 0 * η (projIcc 0 1 _ 0))
    rw [projIcc_left, projIcc_right]
    show δ 1 * η 1 = _ * _ * (δ 0 * η 0)
    rw [η.source, η.target, h1, mul_one, ← (commute_spinSign (-1) _).eq, mul_assoc]

end HasTurning

end FieldTheoryResults.FramedCurves
