import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.Connected

namespace Aliases.AlgebraF

open Matrix WithLp

/-- The connected component of `1` in `O(d)` lies in `SO(d)`: `det` is continuous and
takes only the values `1` and `-1` on `O(d)`.
Catalogue: ht-def-special-orthogonal-group. -/
theorem connectedComponentIn_orthogonalGroup_subset (d : ℕ) :
    connectedComponentIn (orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) 1 ⊆
      (specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) := by
  intro A hA
  have hAO : A ∈ orthogonalGroup (Fin d) ℝ := connectedComponentIn_subset _ _ hA
  refine mem_specialOrthogonalGroup_iff.mpr ⟨hAO, ?_⟩
  have hpm : ∀ B ∈ orthogonalGroup (Fin d) ℝ, B.det = 1 ∨ B.det = -1 := by
    intro B hB
    rw [mem_orthogonalGroup_iff] at hB
    have h := congr_arg Matrix.det hB
    rw [det_mul, det_transpose, det_one] at h
    have : (B.det - 1) * (B.det + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl (by linear_combination h1)
    · exact Or.inr (by linear_combination h1)
  have hpre := (isPreconnected_connectedComponentIn (F :=
    (orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ))) (x := 1)).image
    (fun B : Matrix (Fin d) (Fin d) ℝ => B.det) continuous_id.matrix_det.continuousOn
  rcases hpm A hAO with h | h
  · exact h
  · exfalso
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ connectedComponentIn
        (orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) 1 :=
      mem_connectedComponentIn (one_mem _)
    obtain ⟨B, hB, hB0⟩ := hpre.Icc_subset ⟨A, hA, h⟩ ⟨1, h1, det_one⟩
      (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
    have hB0' : B.det = 0 := hB0
    rcases hpm B (connectedComponentIn_subset _ _ hB) with h' | h' <;>
      (rw [hB0'] at h'; norm_num at h')

/-- For `5 ≤ d`, `SO(d)` is the connected component of the identity `1` in `O(d)`. The proof
uses the hypothesis only through `2 ≤ d`.
Catalogue: ht-def-special-orthogonal-group. -/
theorem specialOrthogonalGroup_eq_identityComponent (d : ℕ) (hd : 5 ≤ d) :
    ((Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ))) =
      connectedComponentIn
        (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) 1 := by
  refine Set.Subset.antisymm ?_ (connectedComponentIn_orthogonalGroup_subset d)
  set O : Set (Matrix (Fin d) (Fin d) ℝ) :=
    (orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) with hO
  set C := connectedComponentIn O 1 with hC
  let T := toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  let Ψ : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) →*
      Matrix (Fin d) (Fin d) ℝ :=
    T.symm.toRingEquiv.toMonoidHom.comp ((unitary _).subtype.comp
      (Unitary.linearIsometryEquiv (𝕜 := ℝ) (H := EuclideanSpace ℝ (Fin d))).symm.toMonoidHom)
  have hΨO : ∀ φ, Ψ φ ∈ O := by
    intro φ
    have hu := (Unitary.linearIsometryEquiv (𝕜 := ℝ)
      (H := EuclideanSpace ℝ (Fin d))).symm φ |>.prop
    refine ⟨?_, ?_⟩
    · change star (T.symm _) * T.symm _ = 1
      rw [← map_star, ← map_mul]
      exact (congrArg T.symm hu.1).trans (map_one _)
    · change T.symm _ * star (T.symm _) = 1
      rw [← map_star, ← map_mul]
      exact (congrArg T.symm hu.2).trans (map_one _)
  have hentry : ∀ (X : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      T.symm X i j = ofLp (X (EuclideanSpace.single j 1)) i := by
    intro X i j
    obtain ⟨A, rfl⟩ := T.surjective X
    change T.symm (T A) i j = ofLp (T A (EuclideanSpace.single j 1)) i
    rw [T.symm_apply_apply, ofLp_toEuclideanCLM]
    simp
  let M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun v => Ψ (Submodule.reflection (ℝ ∙ v)ᗮ)
  have hMO : ∀ v, M v ∈ O := fun v => hΨO _
  have hMsq : ∀ v, M v * M v = 1 := by
    intro v
    simp only [M, ← map_mul, Submodule.reflection_mul_reflection, map_one]
  have hent : ∀ v (i j : Fin d),
      M v i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j - 2 / ‖v‖ ^ 2 * (ofLp v i * ofLp v j) := by
    intro v i j
    change T.symm _ i j = _
    rw [hentry]
    simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      EuclideanSpace.inner_single_right, one_apply, eq_comm]
    ring
  have hMcont : ContinuousOn M {0}ᶜ := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    refine ContinuousOn.congr ?_ (fun v _ => hent v i j)
    have hc : ∀ k : Fin d, Continuous fun v : EuclideanSpace ℝ (Fin d) => ofLp v k :=
      fun k => (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
    exact continuousOn_const.sub ((continuousOn_const.div (continuous_norm.pow 2).continuousOn
      fun v hv => pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)).mul
      ((hc i).mul (hc j)).continuousOn)
  have h1C : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ C := mem_connectedComponentIn (one_mem _)
  have hmulC : ∀ X ∈ C, ∀ Y ∈ C, X * Y ∈ C := by
    intro X hX Y hY
    have hXO : X ∈ O := connectedComponentIn_subset _ _ hX
    have hsub : (fun Z => X * Z) '' C ⊆ connectedComponentIn O X :=
      (isPreconnected_connectedComponentIn.image _
        (continuous_const.mul continuous_id).continuousOn).subset_connectedComponentIn
        ⟨1, h1C, mul_one X⟩ (by
          rintro _ ⟨Z, hZ, rfl⟩
          exact mul_mem hXO (connectedComponentIn_subset _ _ hZ))
    rw [← connectedComponentIn_eq hX] at hsub
    exact hsub ⟨Y, hY, rfl⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d)
  have hpair : ∀ v w : EuclideanSpace ℝ (Fin d), v ≠ 0 → w ≠ 0 → M v * M w ∈ C := by
    intro v w hv hw
    have hsub : (fun x => M v * M x) '' {0}ᶜ ⊆ C :=
      ((isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected.image _
        (continuousOn_const.mul hMcont)).subset_connectedComponentIn
        ⟨v, hv, hMsq v⟩ (by
          rintro _ ⟨x, -, rfl⟩
          exact mul_mem (hMO v) (hMO x))
    exact hsub ⟨w, hw, rfl⟩
  have hM0 : M 0 = 1 := by
    ext i j
    rw [hent]
    simp
  have hd0 : 0 < d := by omega
  let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd0⟩ 1
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) => ofLp v ⟨0, hd0⟩) h
    simp [u₀] at this
  have hind : ∀ l : List (EuclideanSpace ℝ (Fin d)),
      (l.map M).prod ∈ C ∨ M u₀ * (l.map M).prod ∈ C := by
    intro l
    induction l with
    | nil => exact Or.inl (by simpa using h1C)
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons]
      by_cases hv : v = 0
      · rw [hv, hM0, one_mul]
        exact ih
      · rcases ih with h | h
        · right
          rw [← mul_assoc]
          exact hmulC _ (hpair u₀ v hu₀ hv) _ h
        · left
          have : M v * (l.map M).prod = (M v * M u₀) * (M u₀ * (l.map M).prod) := by
            rw [mul_assoc, ← mul_assoc (M u₀), hMsq, one_mul]
          rw [this]
          exact hmulC _ (hpair v u₀ hv hu₀) _ h
  have hdetu : (M u₀).det = -1 := by
    have : M u₀ = diagonal fun i => if i = ⟨0, hd0⟩ then -1 else 1 := by
      ext i j
      rw [hent]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = ⟨0, hd0⟩
        · subst hi
          simp [u₀]
          norm_num
        · simp [u₀, hi]
      · simp [u₀, hij, one_apply]
        intro h1 h2
        exact absurd (h1.trans h2.symm) (Ne.symm hij)
    rw [this, det_diagonal]
    simp
  intro A hA
  obtain ⟨hAO, hAdet⟩ := mem_specialOrthogonalGroup_iff.mp hA
  have hTA : T A ∈ unitary (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, hAO.1, map_one]
    · rw [← map_star, ← map_mul, hAO.2, map_one]
  let φ := Unitary.linearIsometryEquiv (𝕜 := ℝ) (H := EuclideanSpace ℝ (Fin d)) ⟨T A, hTA⟩
  have hΨφ : Ψ φ = A := by
    change T.symm ((Unitary.linearIsometryEquiv.symm (Unitary.linearIsometryEquiv ⟨T A, hTA⟩) :
      unitary _) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = A
    rw [MulEquiv.symm_apply_apply]
    exact T.symm_apply_apply A
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  have hAl : A = (l.map M).prod := by
    rw [← hΨφ, hl, map_list_prod, List.map_map]
    rfl
  rcases hind l with h | h
  · rw [hAl]
    exact h
  · exfalso
    have hdet := (mem_specialOrthogonalGroup_iff.mp
      (connectedComponentIn_orthogonalGroup_subset d h)).2
    rw [det_mul, hdetu, ← hAl, hAdet] at hdet
    norm_num at hdet

end Aliases.AlgebraF
