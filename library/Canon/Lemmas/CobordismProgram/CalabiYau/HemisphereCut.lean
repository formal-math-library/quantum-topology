import Canon.CobordismProgram.CalabiYau

/-!
# The equator of a cut of a circle

The circle of a round disc of tilt `c` has a point of time `0` in the direction of composition:
the times there are `c · w`.  At a cut into hemispheres it lies in both factors, hence in the
middle.

## Main results

* `CobordismProgram.discFace_app`
* `CobordismProgram.IsCircleCut.exists_equator`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The faces of the round discs are the restrictions along the maps from the top. -/
theorem discFace_app (j : Fin 2) (w : UnitalArrowShape) :
    (discFace E j).app w = (roundDiscs E).ι ≫
      (Functor.uncurry.obj (ncPart E)).map (topHom ((some j : Ends), w)) :=
  (congrArg (_ ≫ ·) ((Functor.uncurry.obj (ncPart E)).map_id _)).trans (Category.comp_id _)

variable {E}

/-- For every vector `c` of the plane some vector orthogonal to it has square `9 / 4`. -/
theorem exists_orthogonal_sq (c : Fin 2 → ℝ) :
    ∃ w : Fin 2 → ℝ, c 0 * w 0 + c 1 * w 1 = 0 ∧ w 0 ^ 2 + w 1 ^ 2 = 9 / 4 := by
  rcases eq_or_ne (c 0 ^ 2 + c 1 ^ 2) 0 with h | h
  · have h₀ : c 0 = 0 := by nlinarith [sq_nonneg (c 1)]
    exact ⟨![3 / 2, 0], by simp [h₀], by norm_num⟩
  · have hr := Real.sq_sqrt (add_nonneg (sq_nonneg (c 0)) (sq_nonneg (c 1)))
    have hr₀ : Real.sqrt (c 0 ^ 2 + c 1 ^ 2) ≠ 0 := fun e => by simp [e] at hr; exact h hr.symm
    refine ⟨![-(3 / 2) * c 1 / Real.sqrt (c 0 ^ 2 + c 1 ^ 2),
      3 / 2 * c 0 / Real.sqrt (c 0 ^ 2 + c 1 ^ 2)], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, hr]
      field_simp
      ring

/-- **The middle of a cut into hemispheres contains a point of the equator.** -/
theorem IsCircleCut.exists_equator {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌} (h : IsCircleCut E k T) :
    ∃ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
      (((((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
          zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T).1.1.2 (0 : Fin 1)),
      z.2.1 0 = 0 := by
  obtain ⟨hcomp, hhalf⟩ := h
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨v, c, x, b, -, -, -, hiff⟩ := k.2.2 s
  obtain ⟨w, hw₀, hw₁⟩ := exists_orthogonal_sq c
  let g := roundPoint E v c x b s w 0
  have ht : g.1.1.2.1 0 = 0 := by simp [g, roundPoint, hw₀]
  have ht' : g.1.1.2.1 1 = -(9 / 4) := by simp [g, roundPoint, hw₁]
  have hk : g ∈ k.1.1.1.2 (0 : Fin 1) := (hiff g rfl).2 ⟨w, 0, by linarith, rfl⟩
  have hc : g.1.1 ∈ cutSide E T 1 := by
    unfold cutSide
    rw [hcomp, discFace_app E 0]
    refine ⟨g, ⟨Set.mem_iUnion.2 ⟨(0 : Fin 1), Set.mem_iUnion.2 ⟨rfl, hk⟩⟩,
      Fin.forall_fin_two.2 ⟨⟨(k.2.1 0 0 s).1.trans_lt ?_,
          lt_of_lt_of_eq (b := (4 : ℝ)) ?_ (k.2.1 0 1 s).2.symm⟩,
        ⟨(k.2.1 1 0 s).1.trans_lt ?_,
          lt_of_lt_of_eq (b := (-2 : ℝ)) ?_ (k.2.1 1 0 s).2.symm⟩⟩⟩, rfl⟩ <;>
      simp [ht, ht'] <;> norm_num
  obtain ⟨y, ⟨hy, hy'⟩, ey⟩ := (hhalf _ hc).1 ht.le
  obtain ⟨y', ⟨-, hy''⟩, ey'⟩ := (hhalf _ hc).2 ht.ge
  have e : y.1.1.2 = y'.1.1.2 := congrArg Prod.snd (ey.trans ey'.symm)
  refine ⟨y.1.1, ⟨y, ⟨hy, Fin.forall_fin_two.2 ⟨⟨?_, (hy' 0).2⟩, hy' 1⟩⟩, rfl⟩, ?_⟩
  · rw [e]
    exact (hy'' 0).1
  · exact (congrArg (fun p => p.2.1 0) ey).trans ht

end CobordismProgram
