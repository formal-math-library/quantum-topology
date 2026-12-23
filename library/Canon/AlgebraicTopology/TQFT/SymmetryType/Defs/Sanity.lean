/-
Tests for symmetry types.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Defs
import Canon.AlgebraicTopology.TQFT.SymmetryType.LorentzianRealForm.Sanity
import Canon.Lemmas.SymmetryType.Examples

/-!
# Tests for symmetry types

The groups `O(n)` and `SO(n)` and the closed subgroups between them are symmetry types, and so are
`Spin(2)` and the group `{±1}` acting trivially in dimension `1`.  The trivial group in dimension
`2`, the threefold covering of `SO(2)`, a group that is not compact and a group that is not
Hausdorff are not.  The image of `ρ` is `SO(n)` or `O(n)`.
-/

namespace SymmetryType.DefsSanity

open Matrix

/-! ### Examples -/

/-- The group `O(n)` with the identity homomorphism is a symmetry type. -/
theorem exists_symmetryType_ρ_eq_id (n : ℕ) :
    ∃ S : SymmetryType n (orthogonalGroup (Fin n) ℝ),
      S.ρ = MonoidHom.id (orthogonalGroup (Fin n) ℝ) :=
  ⟨SymmetryType.full n, rfl⟩

/-- The group `SO(n)` with the inclusion in `O(n)` is a symmetry type. -/
theorem exists_symmetryType_ρ_eq_toOrthogonalGroup (n : ℕ) :
    ∃ S : SymmetryType n (specialOrthogonalGroup (Fin n) ℝ),
      S.ρ = specialOrthogonalGroup.toOrthogonalGroup n :=
  ⟨SymmetryType.special n, rfl⟩

/-- A closed subgroup of `O(n)` that contains the matrices of determinant `1`, with the
inclusion in `O(n)`, is a symmetry type. -/
theorem exists_symmetryType_ρ_eq_subtype {n : ℕ} (G : Subgroup (orthogonalGroup (Fin n) ℝ))
    (hG : IsClosed (G : Set (orthogonalGroup (Fin n) ℝ)))
    (hSO : ∀ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 → A ∈ G) :
    ∃ S : SymmetryType n G, S.ρ = G.subtype :=
  ⟨SymmetryType.ofSubgroup G hG hSO, rfl⟩

/-- A symmetry type with an internal symmetry: the group `{±1}` with the trivial homomorphism to
`O(1)`. -/
theorem exists_symmetryType_ρ_eq_one : ∃ S : SymmetryType 1 ℤˣ, S.ρ = 1 :=
  ⟨{ isTopologicalGroup := inferInstance
     compactSpace := inferInstance
     exists_faithful := ⟨1, LorentzSanity.signGL, continuous_of_discreteTopology,
       LorentzSanity.signGL_injective⟩
     ρ := 1
     continuous_ρ := continuous_of_discreteTopology
     specialOrthogonal_le := fun A hA => ⟨1, by
       have h1 : A.det = 1 := (mem_specialOrthogonalGroup_iff.mp hA).2
       rw [det_unique, Fin.default_eq_zero] at h1
       ext i j
       rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1]
       rfl⟩
     exists_lorentzianRealForm :=
       LorentzSanity.nonempty_lorentzianRealForm_units 1 fun _ => rfl }, rfl⟩

/-- The circle with the twofold covering of `SO(2)`, that is `Spin(2)`, is a symmetry type. -/
theorem exists_symmetryType_ρ_eq_circleCover_two :
    ∃ S : SymmetryType 2 Circle, S.ρ = circleCover 2 :=
  exists_symmetryType_circleCover_two

/-! ### Groups that are not symmetry types -/

/-- The circle with the threefold covering of `SO(2)` is not a symmetry type: the covering is a
homomorphism onto `SO(2)` from a compact Lie group, but it has no Lorentzian real form. -/
theorem ρ_ne_circleCover_three (S : SymmetryType 2 Circle) : S.ρ ≠ circleCover 3 := fun h =>
  let ⟨D⟩ := h ▸ S.exists_lorentzianRealForm
  (isEmpty_lorentzianRealForm_circleCover le_rfl).false D

/-- The trivial group is not a symmetry type in dimension `2`: the image of `ρ` must contain the
quarter turn. -/
theorem isEmpty_symmetryType_two_punit : IsEmpty (SymmetryType 2 PUnit) := by
  refine ⟨fun S => ?_⟩
  have hA : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, by rw [det_fin_two_of]; norm_num⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨h, hh⟩ := S.specialOrthogonal_le _ hA
  rw [Subsingleton.elim h 1, map_one] at hh
  have h00 := congrFun (congrFun hh 0) 0
  simp at h00

/-- The discrete group `ℤ` is not a symmetry type: it is not compact. -/
theorem isEmpty_symmetryType_int (n : ℕ) : IsEmpty (SymmetryType n (Multiplicative ℤ)) :=
  ⟨fun S => not_compactSpace_iff.mpr inferInstance S.compactSpace⟩

/-- The indiscrete group with two elements is not a symmetry type: it has no faithful continuous
representation, since it is not Hausdorff. -/
theorem isEmpty_symmetryType_indiscrete (n : ℕ) : IsEmpty (@SymmetryType n ℤˣ _ ⊤) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨N, f, hf, hinj⟩ := @SymmetryType.exists_faithful n ℤˣ _ ⊤ S
  have ht2 : @T2Space ℤˣ ⊤ := @T2Space.of_injective_continuous ℤˣ (GL (Fin N) ℂ) ⊤ _ _ f hinj hf
  obtain ⟨u, v, hu, hv, h1u, h1v, huv⟩ := @t2_separation ℤˣ ⊤ ht2 1 (-1) (by decide)
  rw [TopologicalSpace.isOpen_top_iff] at hu hv
  rcases hu with rfl | rfl
  · exact h1u
  · rcases hv with rfl | rfl
    · exact h1v
    · exact Set.disjoint_left.mp huv (Set.mem_univ (1 : ℤˣ)) (Set.mem_univ _)

/-! ### Properties -/

/-- A compact group with a homomorphism to `O(n)` whose image contains `SO(n)` is a symmetry type as
soon as the homomorphism has a Lorentzian real form: it is then a topological group with a faithful
representation, and the homomorphism is continuous. -/
theorem exists_symmetryType_of_lorentzianRealForm {n : ℕ} {H : Type*} [Group H]
    [TopologicalSpace H] [CompactSpace H] {ρ : H →* orthogonalGroup (Fin n) ℝ}
    (D : LorentzianRealForm ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix _ _ ℝ) = A) :
    ∃ S : SymmetryType n H, S.ρ = ρ :=
  ⟨{ isTopologicalGroup := D.isTopologicalGroup
     compactSpace := inferInstance
     exists_faithful := D.exists_faithful
     ρ := ρ
     continuous_ρ := D.continuous_ρ
     specialOrthogonal_le := hSO
     exists_lorentzianRealForm := ⟨D⟩ }, rfl⟩

/-- The group of a symmetry type is a Hausdorff space. -/
theorem t2Space_of_symmetryType {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    (S : SymmetryType n H) : T2Space H := by
  obtain ⟨N, f, hf, hinj⟩ := S.exists_faithful
  exact T2Space.of_injective_continuous hinj hf

/-- The image of `ρ` is `SO(n)` or `O(n)`: either every `ρ h` has determinant `1`, or `ρ` is
surjective. -/
theorem det_ρ_eq_one_or_surjective {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    (S : SymmetryType n H) :
    (∀ h, (S.ρ h : Matrix (Fin n) (Fin n) ℝ).det = 1) ∨ Function.Surjective S.ρ := by
  by_cases hdet : ∀ h, (S.ρ h : Matrix (Fin n) (Fin n) ℝ).det = 1
  · exact Or.inl hdet
  · right
    obtain ⟨h₀, hh₀⟩ := not_forall.mp hdet
    have hsq : ∀ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨
        (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
      intro A
      have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2)
      rw [det_mul, det_transpose, det_one] at h
      exact mul_self_eq_one_iff.1 h
    have hSO : ∀ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
        ∃ h, S.ρ h = A := by
      intro A hA
      obtain ⟨h, hh⟩ := S.specialOrthogonal_le A (mem_specialOrthogonalGroup_iff.mpr ⟨A.2, hA⟩)
      exact ⟨h, Subtype.ext hh⟩
    intro A
    rcases hsq A with hA | hA
    · exact hSO A hA
    · have h0 : (S.ρ h₀ : Matrix (Fin n) (Fin n) ℝ).det = -1 := (hsq _).resolve_left hh₀
      obtain ⟨h, hh⟩ := hSO (A * (S.ρ h₀)⁻¹) (by
        have h1 : ((A * (S.ρ h₀)⁻¹ : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
            (A : Matrix (Fin n) (Fin n) ℝ) * (S.ρ h₀ : Matrix (Fin n) (Fin n) ℝ)ᵀ := rfl
        rw [h1, det_mul, det_transpose, hA, h0]
        norm_num)
      exact ⟨h * h₀, by rw [map_mul, hh, inv_mul_cancel_right]⟩

/-- In dimension `2` the image of `ρ` contains the quarter turn, so the group is not trivial. -/
theorem exists_ρ_eq_quarterTurn {H : Type*} [Group H] [TopologicalSpace H]
    (S : SymmetryType 2 H) :
    ∃ h, (S.ρ h : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  refine S.specialOrthogonal_le _ ?_
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, by rw [det_fin_two_of]; norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SymmetryType.DefsSanity
