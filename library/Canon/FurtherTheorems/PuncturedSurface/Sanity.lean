/-
Tests for the open cell of a connected reductive group.
-/
import Canon.FurtherTheorems.PuncturedSurface
import Canon.Lemmas.FurtherTheorems.OpenCell.Dense
import Canon.Lemmas.FurtherTheorems.OpenCell.GlPoints
import Canon.Lemmas.FurtherTheorems.OpenCell.Open
import Canon.QuantumGroup.QuantumQuiver.BigCell

/-!
# Tests for the open cell

* its complex points are the products of a point of `B₊` and one of `B₋`;
* for `GL_N` their matrices are the members of the big cell of matrices;
* for `GL₂` the lower right entry has no zero on it, while the upper left one has;
* the points of the torus, in particular the identity, lie in it, and for a torus it is everything;
* it is open and dense in `G`.
-/

noncomputable section

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra
  ChainFactorization AffineGroup ShortProofs.GoodLocus

namespace FurtherTheorems.PuncturedSurface.OpenCell

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- A point kills the ideal of a subgroup exactly when it is a point of the subgroup. -/
theorem borelIdeal_le_ker_iff (x : I → G.lieAlgebra ℂ) (p : Points ℂ (ClassicalFunctions G) ℂ) :
    borelIdeal G x ≤ RingHom.ker p.hom ↔
      IsPointOf (Algebra.adjoin ℂ (Set.range (fun μ => ι G ℂ (lieAlgebra.h G ℂ μ)) ∪
        Set.range fun i => ι G ℂ (x i))) p :=
  Ideal.span_le

/-- The complex points of the open cell are the products of a point of `B₊` and one of `B₋`. -/
theorem toPrime_mem_openCell_iff (x : Points ℂ (ClassicalFunctions G) ℂ) :
    toPrime x ∈ openCell G ↔ ∃ b c : Points ℂ (ClassicalFunctions G) ℂ,
      borelIdeal G (lieAlgebra.e G ℂ) ≤ RingHom.ker b.hom ∧
        borelIdeal G (lieAlgebra.f G ℂ) ≤ RingHom.ker c.hom ∧ x = b * c :=
  have := finiteType_classicalFunctions G
  toPrime_mem_range_comap_iff _ _ x

/-- The matrices of the complex points of the open cell of `GL_N` are the members of the big cell
of matrices. -/
theorem image_toMatrix_openCell (N : ℕ) :
    toMatrix '' {x | toPrime x ∈ openCell (gl N)} = bigCell ℂ N := by
  ext M
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, c, hb, hc, rfl⟩ := (toPrime_mem_openCell_iff x).1 hx
    refine ⟨toMatrix b, toMatrix c, ?_, ?_, isUnit_det_toMatrix b, isUnit_det_toMatrix c,
      toMatrix_mul b c⟩
    · refine blockTriangular_toMatrix (fun p => ?_) ((borelIdeal_le_ker_iff _ b).1 hb)
      rw [QuiverFrobenius.lieVectorRep_e]
      exact Matrix.blockTriangular_single (by simp [Fin.le_def]) 1
    · refine blockTriangular_toMatrix (fun p => ?_) ((borelIdeal_le_ker_iff _ c).1 hc)
      rw [QuiverFrobenius.lieVectorRep_f]
      exact Matrix.blockTriangular_single (by simp [Fin.le_def]) 1
  · rintro ⟨U, L, hU, hL, hUd, hLd, rfl⟩
    obtain ⟨b, hb, rfl⟩ := exists_toMatrix_eq_upper hU hUd
    obtain ⟨c, hc, rfl⟩ := exists_toMatrix_eq_lower hL hLd
    exact ⟨b * c, (toPrime_mem_openCell_iff _).2 ⟨b, c, (borelIdeal_le_ker_iff _ b).2 hb,
      (borelIdeal_le_ker_iff _ c).2 hc, rfl⟩, toMatrix_mul b c⟩

/-- The lower right entry of `GL₂` has no zero on the open cell. -/
theorem toMatrix_one_one_ne_zero (x : Points ℂ (ClassicalFunctions (gl 2)) ℂ)
    (hx : toPrime x ∈ openCell (gl 2)) : toMatrix x 1 1 ≠ 0 := by
  have h : toMatrix x ∈ bigCell ℂ 2 := image_toMatrix_openCell 2 ▸ ⟨x, hx, rfl⟩
  obtain ⟨U, L, hU, hL, hUd, hLd, h⟩ := h
  have a : U 1 0 = 0 := hU (by decide)
  have b : L 0 1 = 0 := hL (by decide)
  have hU2 : U 0 0 * U 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, a] using hUd.ne_zero
  have hL2 : L 0 0 * L 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, b] using hLd.ne_zero
  rw [h]
  simpa [Matrix.mul_apply, a] using
    mul_ne_zero (right_ne_zero_of_mul hU2) (right_ne_zero_of_mul hL2)

/-- The upper left entry of `GL₂` has a zero on the open cell. -/
theorem exists_toMatrix_zero_zero_eq_zero :
    ∃ x : Points ℂ (ClassicalFunctions (gl 2)) ℂ,
      toPrime x ∈ openCell (gl 2) ∧ toMatrix x 0 0 = 0 := by
  have h : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ bigCell ℂ 2 := by
    refine ⟨!![-1, 1; 0, 1], !![1, 0; 1, 1], ?_, ?_, by simp [Matrix.det_fin_two],
      by simp [Matrix.det_fin_two], ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      replace hij : i < j := hij
      fin_cases i <;> fin_cases j <;> simp_all
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [← image_toMatrix_openCell] at h
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, hx, by rw [h]; rfl⟩

/-- The points of the torus lie in the open cell. -/
theorem toPrime_mem_openCell_of_torus (x : Points ℂ (ClassicalFunctions G) ℂ)
    (hx : IsPointOf (Algebra.adjoin ℂ (Set.range fun μ => ι G ℂ (lieAlgebra.h G ℂ μ))) x) :
    toPrime x ∈ openCell G :=
  (toPrime_mem_openCell_iff x).2 ⟨x, 1,
    (borelIdeal_le_ker_iff _ x).2 (hx.mono (Algebra.adjoin_mono Set.subset_union_left)),
    (borelIdeal_le_ker_iff _ 1).2 fun _ hf => hf 1 (Subalgebra.one_mem _), (mul_one x).symm⟩

/-- The open cell of a torus is the torus. -/
theorem openCell_torus : openCell (torus Λ) = Set.univ := by
  have hbot : ∀ x, borelIdeal (torus Λ) x = ⊥ := fun x => by
    refine Ideal.span_eq_bot.2 fun f hf => functional_injective _ (LinearMap.ext fun a => ?_)
    rw [map_zero, LinearMap.zero_apply]
    exact hf a (mem_of_torus _ (fun μ => Algebra.subset_adjoin (.inl ⟨μ, rfl⟩)) a)
  exact Set.eq_univ_of_forall fun p => mem_range_comap_of_le _ _
    ((hbot _).trans_le bot_le) p ((hbot _).trans_le bot_le)

/-- The open cell is dense. -/
theorem dense_openCell : Dense (openCell G) :=
  (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 fun f hf => by
    rw [show f = 0 from (injective_iff_map_eq_zero _).1 injective_restriction f hf]
    exact zero_mem _

/-- The open cell is open. -/
theorem isOpen_openCell : IsOpen (openCell G) :=
  have := finiteType_classicalFunctions G
  have h (x : I → G.lieAlgebra ℂ) : (Set.range (fun μ => ι G ℂ (lieAlgebra.h G ℂ μ)) ∪
      Set.range fun i => ι G ℂ (x i)) ⊆ Set.range (ι G ℂ) :=
    Set.union_subset (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _)
  isOpen_range_comap (A := pointSubgroup (h _)) (B := pointSubgroup (h _))
    (fun b => (borelIdeal_le_ker_iff _ b).symm) (fun c => (borelIdeal_le_ker_iff _ c).symm)
    dense_openCell

end FurtherTheorems.PuncturedSurface.OpenCell

end
