/-
Lemmas only: the designed grid with all crossings, among the states of its boxes.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CubeEndgame
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedBoxes

/-!
# The designed grid with the crossing at every box

With the crossing at every box the designed grid with boxes weighs the marks of the designed
diagram and gives one to every other cell.  So, over polynomials with the parameter zero, when the
diagram presents a knot, some strand weighs zero and the strands generate the variables, the
tilde complex of the diagram is `2 ^ |τ|` times as large as the cube of smoothings.

## Main results

* `Grid.BraidGrid.designedBox_map`: naturality in the coefficients.
* `Grid.BraidGrid.slotWeight_crossingSlots`: the weights of the crossings.
* `Grid.BraidGrid.finrank_homologyIn_tilde_eq_cube`: the tilde complex against the cube.
-/

open Finset FarFloer.KhovanovRank

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {R : Type*} [CommRing R] (y : Fin m → ℕ → R)
  (T : R)

/-- A change of the coefficients of the scalars of the rows. -/
theorem map_rowVar {R' : Type*} [CommRing R'] (φ : R →+* R') (x : Row w) :
    φ (rowVar w y x) = rowVar w (fun k i => φ (y k i)) x := by
  cases x <;> rfl

/-- **Naturality in the coefficients** of the designed grid with boxes. -/
theorem designedBox_map {R' : Type*} [CommRing R'] (φ : R →+* R') :
    (designedBox w y T).map φ = designedBox w (fun k i => φ (y k i)) (φ T) := by
  have hwt : ∀ t k, φ (boxVar w y T t k) = boxVar w (fun k i => φ (y k i)) (φ T) t k :=
    fun t k => by
    fin_cases k <;> simp [boxVar, map_rowVar]
  have hc : ∀ c x, φ (crossingWeight w y T c x) =
      crossingWeight w (fun k i => φ (y k i)) (φ T) c x := fun c x => by
    simp only [crossingWeight]
    split_ifs <;> simp [map_rowVar]
  simp only [BoxGrid.map, designedBox, hwt, hc]

/-- The relations pass along a change of the coefficients. -/
theorem HeightRelations.map {R' : Type*} [CommRing R'] (φ : R →+* R') {y : Fin m → ℕ → R}
    (hy : HeightRelations w y) : HeightRelations w fun k i => φ (y k i) where
  stay t k h₁ h₂ := congrArg φ (hy.stay t k h₁ h₂)
  wrap k := congrArg φ (hy.wrap k)
  balance t := by rw [← map_add, ← map_add, ← map_add, hy.balance t, map_zero]

variable {y} (hy : HeightRelations w y) [CharP R 2]

include hy in
/-- **The weights with the crossing at every box** are those of the marks of the diagram. -/
theorem slotWeight_crossingSlots (c : Col w) (x : Row w) :
    (designedBox w y T).slotWeight (designedBox w y T).crossingSlots (colIdx w c, rowIdx w x) =
      crossingWeight w y T c x := by
  classical
  set G := designedBox w y T
  have hσ : ∀ t, G.crossingSlots (G.mid t) = 2 := fun t => if_pos ⟨t, rfl⟩
  have hoff : ∀ t e, (¬∃ k, x = boxRow w t k) →
      crossingWeight w y T (.exit t e) x = 1 := by
    intro t e hx
    rw [crossingWeight, if_neg, if_neg]
    · intro h
      rw [← rowX_colX w (crossings w) x, h] at hx
      simp only [rowX, crossings, Bool.xor_false] at hx
      cases hu : (sgn w t ^^ e) <;> rw [hu] at hx
      exacts [hx ⟨1, rfl⟩, hx ⟨2, rfl⟩]
    · intro h
      rw [← rowO_colO w x, h] at hx
      cases hu : (!(sgn w t ^^ e)) <;> simp only [rowO, hu, side] at hx
      exacts [hx ⟨0, rfl⟩, hx ⟨3, rfl⟩]
  by_cases hbox : ∃ t e, c = .exit t e
  · obtain ⟨t, e, rfl⟩ := hbox
    cases e
    · rw [show colIdx w (.exit t false) = (finRotate (size w)).symm (G.mid t) from
        (Equiv.symm_apply_eq _).2 (finRotate_colW w t).symm |>.symm, G.slotWeight_left, hσ]
      by_cases hx : ∃ k, x = boxRow w t k
      · obtain ⟨k, rfl⟩ := hx
        rw [show G.marks t = boxMarks w t from rfl,
          show rowIdx w (boxRow w t k) = (boxMarks w t).row (k - boxBase w t) by
            rw [row_boxMarks, sub_add_cancel],
          FourMarks.next_row, if_pos rfl, boxWeight_designedBox w T hy, sub_add_cancel]
        cases hs : sgn w t <;> fin_cases k <;>
          simp [BoxGrid.leftMarks, boxBase, hs, boxRow, boxVar, crossingWeight, colO, colX,
            crossings, rowVar, (lo_ne_hi w t).symm, show (-1 : Fin 4) = 3 by decide] <;>
          split_ifs <;> simp_all
      · rw [if_neg, hoff t false hx]
        rw [show G.marks t = boxMarks w t from rfl, row_boxMarks]
        exact fun h => hx ⟨_, ((rowIdx w).injective h).symm⟩
    · rw [show colIdx w (.exit t true) = G.mid t from rfl, G.slotWeight_mid, hσ]
      by_cases hx : ∃ k, x = boxRow w t k
      · obtain ⟨k, rfl⟩ := hx
        rw [show G.marks t = boxMarks w t from rfl,
          show rowIdx w (boxRow w t k) = (boxMarks w t).row (k - boxBase w t) by
            rw [row_boxMarks, sub_add_cancel],
          FourMarks.next_row, if_pos rfl, boxWeight_designedBox w T hy, sub_add_cancel]
        cases hs : sgn w t <;> fin_cases k <;>
          simp [BoxGrid.leftMarks, boxBase, hs, boxRow, boxVar, crossingWeight, colO, colX,
            crossings, rowVar, (lo_ne_hi w t).symm, show (-1 : Fin 4) = 3 by decide] <;>
          split_ifs <;> simp_all
      · rw [if_neg, hoff t true hx]
        rw [show G.marks t = boxMarks w t from rfl, row_boxMarks]
        exact fun h => hx ⟨_, ((rowIdx w).injective h).symm⟩
  · rw [G.slotWeight_of_ne]
    · simp [G, designedBox]
    · refine fun t => ⟨fun h => hbox ⟨t, true, ((colIdx w).injective h).symm⟩, fun h => ?_⟩
      exact hbox ⟨t, false, (colIdx w).injective ((finRotate (size w)).injective
        (h.symm.trans (finRotate_colW w t).symm))⟩

omit [CharP R 2] in
/-- The weight of the `O` of a row. -/
theorem crossingWeight_colO (x : Row w) : crossingWeight w y T (colO w x) x = rowVar w y x :=
  if_pos rfl

omit [CharP R 2] in
/-- The weight of the `X` of a row. -/
theorem crossingWeight_colX (x : Row w) :
    crossingWeight w y T (colX w (crossings w) x) x = rowVar w y x + T := by
  rw [crossingWeight, if_neg, if_pos rfl]
  intro h
  exact rowO_ne_rowX w (crossings w) _ (((congrArg (rowO w) h).symm.trans (rowO_colO w x)).trans
    (rowX_colX w _ x).symm)

omit [CharP R 2] in
/-- The weight off the marks. -/
theorem crossingWeight_of_ne {c : Col w} {x : Row w} (hO : x ≠ rowO w c)
    (hX : x ≠ rowX w (crossings w) c) : crossingWeight w y T c x = 1 := by
  rw [crossingWeight, if_neg fun h => hO (by rw [← h, rowO_colO]),
    if_neg fun h => hX (by rw [← h, rowX_colX])]

end BraidGrid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

open MvPolynomial in
/-- **The tilde complex against the cube.**  Over polynomials, with the parameter zero, let the
scalars of the strands be without constant term, one of them zero, and let them generate the
variables.  If the designed diagram presents a knot, its tilde complex has `2 ^ |τ|` times the
homology of the cube of smoothings, which is finite-dimensional. -/
theorem finrank_homologyIn_tilde_eq_cube {k τ : Type} [Field k] [CharP k 2] [Fintype τ]
    [DecidableEq τ] {y : Fin m → ℕ → MvPolynomial τ k} (hy : HeightRelations w y)
    (hn : 2 ≤ size w)
    (hD : ∀ i j, (diagram w (crossings w)).comp i = (diagram w (crossings w)).comp j)
    (S : SignAssignment (size w)) {w₀ : Fin (size w) × Fin (size w) → k}
    (hO : ∀ i, w₀ (i, (diagram w (crossings w)).O i) = 0)
    (hX : ∀ i, w₀ (i, (diagram w (crossings w)).X i) = 0)
    (h1 : ∀ p : Fin (size w) × Fin (size w), p.2 ≠ (diagram w (crossings w)).O p.1 →
      p.2 ≠ (diagram w (crossings w)).X p.1 → w₀ p = 1)
    (hconst : ∀ x, constantCoeff (rowVar w y x) = 0) (hzero : ∃ x, rowVar w y x = 0)
    (hvar : ∀ j, X j ∈ Ideal.span (Set.range (rowVar w y))) :
    Module.Finite k (SubquotientHomology.homologyIn ((Matrix.vecMulLinear
        ((designedBox w y 0).blockMatrix 0 ((designedBox w y 0).cubeSlots univ))).restrictScalars k)
          ⊤ ⊤) ∧
      Module.finrank k (SubquotientHomology.homologyIn (Grid.weightedBoundary S w₀) ⊤ ⊤) =
        2 ^ Fintype.card τ * Module.finrank k (SubquotientHomology.homologyIn
          ((Matrix.vecMulLinear ((designedBox w y 0).blockMatrix 0
            ((designedBox w y 0).cubeSlots univ))).restrictScalars k) ⊤ ⊤) := by
  classical
  set D := diagram w (crossings w)
  set G := designedBox w y (0 : MvPolynomial τ k) with hG
  set W := G.slotWeight G.crossingSlots with hW
  have hW' : ∀ c x, W (colIdx w c, rowIdx w x) = crossingWeight w y 0 c x :=
    slotWeight_crossingSlots w 0 hy
  have hWO : ∀ x, W (colIdx w (colO w x), D.O (colIdx w (colO w x))) = rowVar w y x := fun x => by
    rw [diagram_O, rowO_colO, hW', crossingWeight_colO]
  have hWX : ∀ x, W (colIdx w (colX w (crossings w) x),
      D.X (colIdx w (colX w (crossings w) x))) = rowVar w y x := fun x => by
    rw [diagram_X, rowX_colX, hW', crossingWeight_colX, add_zero]
  have hW1 : ∀ p : Fin (size w) × Fin (size w), p.2 ≠ D.O p.1 → p.2 ≠ D.X p.1 → W p = 1 := by
    rintro ⟨i, j⟩ hi hj
    obtain ⟨c, rfl⟩ := (colIdx w).surjective i
    obtain ⟨x, rfl⟩ := (rowIdx w).surjective j
    rw [diagram_O, ne_eq, EmbeddingLike.apply_eq_iff_eq] at hi
    rw [diagram_X, ne_eq, EmbeddingLike.apply_eq_iff_eq] at hj
    rw [hW', crossingWeight_of_ne w 0 hi hj]
  have hw₀ : constantCoeff ∘ W = w₀ := by
    funext p
    obtain ⟨i, j⟩ := p
    obtain ⟨c, rfl⟩ := (colIdx w).surjective i
    obtain ⟨x, rfl⟩ := (rowIdx w).surjective j
    by_cases hi : x = rowO w c
    · subst hi
      rw [Function.comp_apply, hW', ← diagram_O w (crossings w), hO]
      conv_lhs => arg 2; arg 4; rw [← colO_rowO w c]
      rw [crossingWeight_colO, hconst]
    by_cases hj : x = rowX w (crossings w) c
    · subst hj
      rw [Function.comp_apply, hW', ← diagram_X, hX]
      conv_lhs => arg 2; arg 4; rw [← colX_rowX w (crossings w) c]
      rw [crossingWeight_colX, map_add, hconst, map_zero, add_zero]
    have hi' : rowIdx w x ≠ D.O (colIdx w c) := by
      rwa [diagram_O, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    have hj' : rowIdx w x ≠ D.X (colIdx w c) := by
      rwa [diagram_X, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rw [Function.comp_apply, hW1 (_, _) hi' hj', h1 (_, _) hi' hj', map_one]
  obtain ⟨x₀, hx₀⟩ := hzero
  have hL : constantCoeff (G.slotScalar G.crossingSlots) = 0 := by
    rw [BoxGrid.slotScalar, map_sum]
    refine sum_eq_zero fun t _ => ?_
    have hwt : ∀ i, constantCoeff (G.wt t i) = 0 := fun i => by
      change constantCoeff (boxVar w y 0 t (i.castSucc + boxBase w t)) = 0
      generalize i.castSucc + boxBase w t = l
      fin_cases l <;> simp [boxVar, hconst]
    generalize G.crossingSlots (G.mid t) = s
    fin_cases s <;> simp [hwt, show G.deform = 0 from rfl]
  have hsub : Set.range (rowVar w y) ⊆
      Set.range (fun i => W (i, D.O i)) ∪ Set.range fun i => W (i, D.X i) := by
    rintro _ ⟨x, rfl⟩
    exact Or.inl ⟨colIdx w (colO w x), hWO x⟩
  obtain ⟨hfin, hrank⟩ := G.finrank_homologyIn_weightedBoundary_eq_cube hn
    (potential_designedBox w 0 hy) hD S hW1 hL ⟨_, (hWO x₀).trans hx₀⟩ ⟨_, (hWX x₀).trans hx₀⟩
    fun j => Ideal.span_mono hsub (hvar j)
  rw [hw₀] at hrank
  exact ⟨hfin, hrank⟩

end BraidGrid

end Grid
