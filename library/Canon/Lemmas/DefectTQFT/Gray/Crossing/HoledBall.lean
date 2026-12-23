/-
Bordisms in normal form in movies of two lanes with a hole in each.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.HoledMovie
import Canon.Lemmas.DefectTQFT.Gray.Builder.Realisation

/-!
# Holed balls

A bordism from two spheres to a sphere is a holed ball when it is in normal form in a movie of two
lanes with the two spheres in the holes. Holed balls with the same shares at both ends are equal.

## Main definitions and results

* `DefectTQFT.Presentation.IsHoledBall`, `DefectTQFT.Presentation.IsHoledBall.eq`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

namespace Presentation

variable (P : Presentation glyph) {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}
  {d e : D.Label 3} {F F' : SurfaceWord A.data d e} {U W : StepSequence G F F'}

/-- The morphism is in normal form in a movie of two lanes with the spheres in the holes; `p` and
`q` are the shares of the lanes near the two ends at the times of the two sequences of its
sphere. -/
def IsHoledBall (s : P.sphere X X' ⊗ P.sphere Y Y' ⟶ P.sphere U W) (p q : ℕ → ℝ → ℝ) : Prop :=
  ∃ (δ : ℝ) (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (k : ℝ → ℝ)
    (ρ : (P.sphere X X' ⊗ P.sphere Y Y').complex.Space → Fin 3 → ℝ) (ε : ℝ),
    IsHoledFrame h E k ∧
    IsNormal s δ (fun x => ((P.sphereChart U W).toHomeomorph x).1) (holedPart h E k)
      (holedMovie glyph X X' Y Y' h E k) ρ ∧
    (∀ z, holedPoint h E k (ρ z) = tensorPlace
      (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner)
      (fun x => ((P.sphereChart Y Y').toHomeomorph x).1) z) ∧
    EqOn (holedMovie glyph X X' Y Y' h E k) (sphereMark glyph U W) cubeBoundary ∧
    0 < ε ∧ (k ε ≤ 0 ∧ 1 ≤ k (1 - ε)) ∧ ∀ l ≤ 1, ∀ y z,
      (z ≤ ε → cellShare (laneLength X Y l) (E l (y, z)) = p l ((1 - y) * U.gens.length)) ∧
      (1 - ε ≤ z → cellShare (laneLength X' Y' l) (E l (y, z)) = q l ((1 - y) * W.gens.length))

variable {P} {s s' : P.sphere X X' ⊗ P.sphere Y Y' ⟶ P.sphere U W} {p q : ℕ → ℝ → ℝ}

/-- Holed balls with the same shares are equal. -/
theorem IsHoledBall.eq (hs : P.IsHoledBall s p q) (hs' : P.IsHoledBall s' p q) : s = s' := by
  obtain ⟨δ, h, E, k, ρ, ε, hF, hn, hρ, hb, hε, hk, hsh⟩ := hs
  obtain ⟨δ', h', E', k', ρ', ε', hF', hn', hρ', hb', hε', hk', hsh'⟩ := hs'
  have hm : 0 < min ε ε' := lt_min hε hε'
  have lo : ∀ {z : ℝ}, z ≤ min ε ε' → z ≤ ε ∧ z ≤ ε' := fun hz =>
    ⟨hz.trans (min_le_left _ _), hz.trans (min_le_right _ _)⟩
  have hi : ∀ {z : ℝ}, 1 - min ε ε' ≤ z → 1 - ε ≤ z ∧ 1 - ε' ≤ z := fun hz =>
    ⟨le_trans (by linarith [min_le_left ε ε']) hz, le_trans (by linarith [min_le_right ε ε']) hz⟩
  obtain ⟨T, hT, hX, hc, hc', hl, hpt⟩ := hF.exists_map glyph hF' hm
    ⟨(hF.level_mono.monotone (min_le_left _ _)).trans hk.1,
      hk.2.trans (hF.level_mono.monotone (by linarith [min_le_left ε ε']))⟩
    (X := X) (X' := X') (Y := Y) (Y' := Y')
    (fun l hl y z z' hz hz' => ((hsh' l hl y z').1 (lo hz').2).trans
      ((hsh l hl y z).1 (lo hz).1).symm)
    fun l hl y z z' hz hz' => ((hsh' l hl y z').2 (hi hz').2).trans
      ((hsh l hl y z).2 (hi hz).1).symm
  refine hn.eq_of_map hn' hT hX hc hc' hl (fun r hr => ?_) fun x => hF'.holedPoint_injective ?_
  · have hr' := mem_cubeBoundary_iff_mem_cubeFrontier.2 hr
    rw [hb hr', hb' hr']
  have key := hρ x
  rw [hρ' x, ← key]
  have e0 := congrFun key 0
  have e2 := congrFun key 2
  simp only [holedPoint, Matrix.cons_val_zero, Matrix.cons_val] at e0 e2
  refine hpt _ ?_ ?_
  · rw [e2]
    rcases exists_tensor_point _ _ x with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [tensorPlace_left u x hu]
      simpa [laneCorner] using ((P.sphereChart X X').toHomeomorph u).2.1 2
    · rw [tensorPlace_right u x hu]
      exact ((P.sphereChart Y Y').toHomeomorph u).2.1 2
  · rw [e0]
    rcases exists_tensor_point _ _ x with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [tensorPlace_left u x hu]
      have := ((P.sphereChart X X').toHomeomorph u).2.1 0
      simp only [mem_Icc] at this
      exact .inr ⟨by simp [laneCorner]; linarith, by simp [laneCorner]; linarith⟩
    · rw [tensorPlace_right u x hu]
      exact .inl (((P.sphereChart Y Y').toHomeomorph u).2.1 0)

end Presentation

end DefectTQFT

end
