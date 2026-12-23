import Canon.Lemmas.DefectTQFT.Gray.Drawing.FlatMargins
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Strips
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereTrack

/-!
# The sphere of two sequences seen through margins

For small margins the sphere of two parallel sequences only depends on a point of the boundary
through its face and its clamped point. A flat picture of the cube that shows this sphere on the
boundary is a sphere diagram when generators are drawn as lines.

## Main results

* `DefectTQFT.exists_sphereMargin`: a margin for a sphere.
* `DefectTQFT.isSphereDiagram_of_eqOn`: flat pictures that show a sphere are sphere diagrams.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

/-- The coordinates of the clamped point. -/
theorem flatPoint_apply (δ : ℝ) (q : Fin 3 → ℝ) (i : Fin 3) :
    flatPoint δ q i = marginClamp (2 * δ) (q i) :=
  rfl

/-- Small margins of a word. -/
theorem SurfaceWord.exists_margin (f : SurfaceWord A.data a b) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 4 ∧ ∀ η, η ≤ η₀ → ∀ x,
      f.drawing x = f.drawing (marginClamp η x) := by
  obtain ⟨η₀, h0, h1, h⟩ := StepSequence.exists_margin (G := fun _ _ => PEmpty)
    (fun _ _ _ _ e => e.elim) (.nil (f := f))
  exact ⟨η₀, h0, h1, fun η hη x => h η hη x 0⟩

/-- For small margins the sphere of two sequences only sees, on each face, the clamped point. -/
theorem exists_sphereMargin (X X' : StepSequence G f g) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧ ∀ δ, δ ≤ δ₀ → ∀ (i : Fin 3 × Bool),
      ∀ p ∈ cubeFacet i, ∀ q ∈ cubeFacet i, flatPoint δ p = flatPoint δ q →
        sphereMark glyph X X' p = sphereMark glyph X X' q := by
  obtain ⟨η, hη, hη', hX⟩ := X.exists_margin glyph
  obtain ⟨η', hη₁, -, hX'⟩ := X'.exists_margin glyph
  obtain ⟨ξ, hξ, -, hf⟩ := f.exists_margin
  obtain ⟨ξ', hξ₁, -, hg⟩ := g.exists_margin
  set m := min (min η η') (min ξ ξ') with hm
  have hm0 : 0 < m := lt_min (lt_min hη hη₁) (lt_min hξ hξ₁)
  refine ⟨m / 2, half_pos hm0, ?_, fun δ hδ i p hp q hq e => ?_⟩
  · have : m ≤ 1 / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans hη'
    linarith
  have h2 : 2 * δ ≤ m := by linarith
  have hc : ∀ j, marginClamp (2 * δ) (p j) = marginClamp (2 * δ) (q j) := fun j => congrFun e j
  have val : ∀ r ∈ cubeFacet i, sphereMark glyph X X' r =
      match i with
      | (0, c) => if c then .bulk a else .bulk b
      | (1, c) => if c then f.drawing (marginClamp (2 * δ) (r 0))
          else g.drawing (marginClamp (2 * δ) (r 0))
      | (2, c) => if c then
            X'.drawing glyph (marginClamp (2 * δ) (r 0)) (marginClamp (2 * δ) (r 1))
          else X.drawing glyph (marginClamp (2 * δ) (r 0)) (marginClamp (2 * δ) (r 1)) := by
    obtain ⟨j, c⟩ := i
    intro r hr
    conv_lhs => rw [← cubeClamp_of_mem hr.1]
    have hr' := hr.2
    fin_cases j <;> cases c <;> simp at hr' ⊢
    · exact sphereMark_behind glyph X X' hr'.le
    · exact sphereMark_front glyph X X' hr'.ge
    · exact (sphereMark_low glyph X X' hr'.le).trans (hg _ (h2.trans (by grind)) _)
    · exact (sphereMark_high glyph X X' hr'.ge).trans (hf _ (h2.trans (by grind)) _)
    · exact (sphereMark_below glyph X X' hr'.le).trans (hX _ (h2.trans (by grind)) _ _)
    · exact (sphereMark_above glyph X X' hr'.ge).trans (hX' _ (h2.trans (by grind)) _ _)
  rw [val p hp, val q hq, hc 0, hc 1]

/-- A flat picture that shows the sphere of two sequences on the boundary of the cube is a sphere
diagram. -/
theorem isSphereDiagram_of_eqOn
    (hglyph : glyph.IsLineOrTurn) {δ : ℝ} {μ : (Fin 3 → ℝ) → Mark D.Label} (hflat : IsFlat δ μ)
    {X X' : StepSequence G f g} (e : EqOn μ (sphereMark glyph X X') cubeBoundary) :
    IsSphereDiagram δ μ := by
  have hb : ∀ {i : Fin 3 × Bool} {q : Fin 3 → ℝ}, q ∈ cubeFacet i → q ∈ cubeBoundary :=
    fun {i} {q} hq => ⟨fun j => ⟨hq.1.1 j, hq.1.2 j⟩, i.1, by
      rcases i with ⟨j, c⟩; cases c <;> simp_all [cubeFacet]⟩
  have hval : ∀ {i : Fin 3 × Bool} {q : Fin 3 → ℝ}, q ∈ cubeFacet i →
      μ q = sphereMark glyph X X' (cubeClamp q) := fun {i} {q} hq => by
    rw [e (hb hq), cubeClamp_of_mem hq.1]
  refine ⟨hflat, ?_, fun c q hq => ?_, fun c q hq q' hq' => ?_, fun k => ?_⟩
  · refine ((isRegularPicture_sphereCell glyph hglyph X X').mono ?_).congr
      (fun q hq => ?_) |>.steady
    · exact fun q hq => hq.2.imp fun i hi => hi.imp le_of_eq ge_of_eq
    · rw [e hq, sphereCell, cubeClamp_of_mem ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩]
  · rw [hval hq]
    cases c
    · rw [sphereMark_behind glyph X X' (le_of_eq (by simpa using hq.2))]; rfl
    · rw [sphereMark_front glyph X X' (ge_of_eq (by simpa using hq.2))]; rfl
  · rw [hval hq, hval hq']
    cases c
    · rw [sphereMark_behind glyph X X' (le_of_eq (by simpa using hq.2)),
        sphereMark_behind glyph X X' (le_of_eq (by simpa using hq'.2))]
    · rw [sphereMark_front glyph X X' (ge_of_eq (by simpa using hq.2)),
        sphereMark_front glyph X X' (ge_of_eq (by simpa using hq'.2))]
  · have hk : ∀ x t, μ (cubeClamp (facePoint k x t)) =
        sphereMark glyph X X' (cubeClamp (facePoint k x t)) := fun x t =>
      e ⟨fun j => ⟨cubeClamp_nonneg _ j, cubeClamp_le_one _ j⟩, k.1.succ, by
        obtain ⟨i, c⟩ := k
        fin_cases i <;> cases c <;> simp [cubeClamp, facePoint, levelCoord]⟩
    simp only [hk]
    obtain ⟨i, c⟩ := k
    fin_cases i <;> cases c
    · have he : ∀ x t, sphereMark glyph X X' (cubeClamp (facePoint ((0 : Fin 2), false) x t)) =
          g.drawing x := fun x t => by
        rw [sphereMark_low glyph X X' (by simp [facePoint, levelCoord]), facePoint_zero]
      obtain ⟨m, σ, N, π, h⟩ := g.exists_isStrips
      exact ⟨m, σ, N, π, by simpa [he] using h,
        fun _ _ t _ x _ => he x t ▸ stackMark_ne_crease _ _ _ _⟩
    · have he : ∀ x t, sphereMark glyph X X' (cubeClamp (facePoint ((0 : Fin 2), true) x t)) =
          f.drawing x := fun x t => by
        rw [sphereMark_high glyph X X' (by simp [facePoint, levelCoord]), facePoint_zero]
      obtain ⟨m, σ, N, π, h⟩ := f.exists_isStrips
      exact ⟨m, σ, N, π, by simpa [he] using h,
        fun _ _ t _ x _ => he x t ▸ stackMark_ne_crease _ _ _ _⟩
    · have he : ∀ x t, sphereMark glyph X X' (cubeClamp (facePoint ((1 : Fin 2), false) x t)) =
          X.drawing glyph x t := fun x t => by
        rw [sphereMark_below glyph X X' (by simp [facePoint, levelCoord])]
        simp [facePoint, levelCoord]
      simpa [he] using X.exists_isStrips glyph hglyph
    · have he : ∀ x t, sphereMark glyph X X' (cubeClamp (facePoint ((1 : Fin 2), true) x t)) =
          X'.drawing glyph x t := fun x t => by
        rw [sphereMark_above glyph X X' (by simp [facePoint, levelCoord])]
        simp [facePoint, levelCoord]
      simpa [he] using X'.exists_isStrips glyph hglyph

end DefectTQFT

end
