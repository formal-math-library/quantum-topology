import Canon.Lemmas.DefectTQFT.Gray.Crossing.Columns
import Canon.Lemmas.DefectTQFT.Gray.Frame.Atoms

/-!
# Lane balls as cells

After a small stretch of the margins a lane ball is in normal form around the cube in a picture
that only sees the nearest point of the cube and shows its sphere outside the open cube.

## Main results

* `DefectTQFT.stretch_symm_clamp`, `DefectTQFT.Presentation.IsLaneBall.exists_atom`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- Nearest points of the cube seen through a stretch are nearest points of a smaller cube. -/
theorem stretch_symm_clamp {c : ℝ} (hc : c ≤ 1 / 4) (h0 : 0 ≤ c)
    {σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hσ : ∀ q i, σ q i = stretchCoord c (q i))
    (p : Fin 3 → ℝ) :
    σ.symm (cubeClamp (σ p)) = fun i => max c (min (1 - c) (p i)) := by
  rw [Homeomorph.symm_apply_eq]
  funext i
  rw [hσ, cubeClamp, hσ, (strictMono_stretchCoord c).monotone.map_max,
    (strictMono_stretchCoord c).monotone.map_min,
    le_antisymm (stretchCoord_of_le le_rfl) (by simp only [stretchCoord]; grind),
    le_antisymm (show stretchCoord c (1 - c) ≤ 1 by simp only [stretchCoord]; grind)
      (le_stretchCoord hc le_rfl)]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

namespace Presentation

variable {P : Presentation glyph} {d e : D.Label 3} {F F' : SurfaceWord A.data d e}
  {U W : StepSequence G F F'} {s : 𝟙_ (DefectObj D) ⟶ P.sphere U W} {p q : ℕ → ℝ → ℝ}

/-- A lane ball is, after small stretches, a cell which only sees the nearest point of the cube,
shows the sphere outside it and, through the stretch, a movie of the two lanes on it. -/
theorem IsLaneBall.exists_atom (hs : P.IsLaneBall X Y s p q) :
    ∃ (c₀ : ℝ) (h : ℝ × ℝ × ℝ → ℝ) (σ : ℕ → ℝ × ℝ → ℝ), 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧
      IsLaneFrame X Y h σ ∧
      (∀ l ≤ 1, ∀ y, stepShare (laneLength X Y l) (σ l (y, 0)) = p l ((1 - y) * U.gens.length) ∧
        stepShare (laneLength X Y l) (σ l (y, 1)) = q l ((1 - y) * W.gens.length)) ∧
      EqOn (laneMovie glyph X Y h σ) (sphereMark glyph U W) cubeBoundary ∧
      ∀ c, 0 < c → c ≤ c₀ → ∀ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox T →
        (∀ r i, T r i = stretchCoord c (r i)) →
        (∀ r ∈ offCube, laneMovie glyph X Y h σ (T.symm (cubeClamp (T r))) =
            sphereCell glyph U W r) ∧
        (∀ r ∈ Icc (0 : Fin 3 → ℝ) 1, laneMovie glyph X Y h σ (T.symm (cubeClamp (T r))) =
            laneMovie glyph X Y h σ r) ∧
        ∀ o : (DefectObj.empty D).complex.Space → Fin 3 → ℝ,
          IsFrameNormal s (fun x => ((P.sphereChart U W).toHomeomorph x).1)
            (sphereMark glyph U W) T 0 1
            (fun r => laneMovie glyph X Y h σ (T.symm (cubeClamp r))) univ o := by
  obtain ⟨δ, h, σ, hh, hn, hb, hsh⟩ := hs.exists_movie
  have hδ := (hn fun _ => 0).margin_pos
  refine ⟨min δ (1 / 8), h, σ, lt_min hδ (by norm_num), min_le_right _ _, hh, hsh, hb,
    fun c hc hle T hTA hT => ?_⟩
  have hcδ := hle.trans (min_le_left _ _)
  have hc8 := hle.trans (min_le_right _ _)
  have hδ4 := (hn fun _ => 0).margin_le
  have flat := (hn fun _ => 0).isDiagram.flat
  have hsame : ∀ r : Fin 3 → ℝ, laneMovie glyph X Y h σ (T.symm (cubeClamp (T r))) =
      laneMovie glyph X Y h σ (cubeClamp r) := fun r => by
    rw [stretch_symm_clamp (by linarith) hc.le hT r]
    refine (flat _ fun i => ?_).trans ((congrArg _ (funext fun i => ?_)).trans
      (flat _ fun i => ?_).symm)
    · exact ⟨le_max_of_le_left hc.le, max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩
    · simp only [flatPoint, cubeClamp]
      grind
    · exact ⟨cubeClamp_nonneg r i, max_le zero_le_one (min_le_left _ _)⟩
  have hcube : ∀ r ∈ Icc (0 : Fin 3 → ℝ) 1,
      laneMovie glyph X Y h σ (T.symm (cubeClamp (T r))) = laneMovie glyph X Y h σ r :=
    fun r hr => by rw [hsame, cubeClamp_of_mem hr]
  have hX : {r : Fin 3 → ℝ | (∀ i, r i ∈ Icc (0 : ℝ) 1) ∧ T r ∈ univ} = Icc 0 1 :=
    Set.ext fun r => ⟨fun hr => ⟨fun i => (hr.1 i).1, fun i => (hr.1 i).2⟩,
      fun hr => ⟨fun i => ⟨hr.1 i, hr.2 i⟩, mem_univ _⟩⟩
  refine ⟨fun r hr => ?_, hcube, fun o => ⟨isCellFrame_stretch_cube hc (by linarith) hTA hT,
    ⟨δ, hX ▸ (hn fun x => T.symm (o x)).congr_picture fun r hr => hcube r hr⟩,
    fun r hr => ?_⟩⟩
  · rw [hsame, sphereCell]
    refine hb ⟨fun i => ⟨cubeClamp_nonneg r i, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    obtain ⟨i, hi⟩ := hr
    refine ⟨i, hi.imp (fun e => ?_) fun e => ?_⟩ <;> simp only [cubeClamp] <;> grind
  · exact (hcube r ⟨fun i => (hr.1 i).1, fun i => (hr.1 i).2⟩).trans (hb hr)

end Presentation

end DefectTQFT

end
