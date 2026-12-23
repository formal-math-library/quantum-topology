import Canon.Lemmas.DefectTQFT.Gray.Drawing.CrossingMovie
import Canon.Lemmas.DefectTQFT.Gray.Drawing.SphereFlat
import Canon.Lemmas.DefectTQFT.Gray.Frame.BallNormal

/-!
# The crossing in normal form

The crossings of all presentations are in normal form in one movie of two lanes, with the sphere
of the two orders of the factors on the boundary. Height and clocks are steady near both ends, where
each lane has done the share of its steps that the sequence of the end has done.

## Main results

* `DefectTQFT.exists_isNormal_crossing`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The crossings of all presentations are in normal form in one movie of two lanes. -/
theorem exists_isNormal_crossing (X : StepSequence G f f') (Y : StepSequence G g g') :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 16 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ), IsMovie 1 h E ∧
      (∀ (P : Presentation glyph) (ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ),
        IsNormal (P.crossing X Y).toHom δ (fun x => ((P.sphereChart _ _).toHomeomorph x).1)
          (Icc 0 1) (movieMark 1 (crossCells glyph X Y) crossTime h E) ρ) ∧
      EqOn (movieMark 1 (crossCells glyph X Y) crossTime h E)
        (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
          ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))) cubeBoundary ∧
      (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ y z, (∀ x, h (x, y, z) =
          h (x, y, max ε (min (1 - ε) z))) ∧ ∀ l, E l (y, z) = E l (y, max ε (min (1 - ε) z))) ∧
      (∀ e : Bool, ∀ y, let m := X.gens.length; let n := Y.gens.length
        stepShare m ((1 - crossTime 1 (E 1 (y, if e then 1 else 0))) * m) =
            stepShare m ((1 - y) * (m + n) - if e then (n : ℝ) else 0) ∧
          stepShare n ((1 - crossTime 0 (E 0 (y, if e then 1 else 0))) * n) =
            stepShare n ((1 - y) * (m + n) - if e then 0 else (m : ℝ))) ∧
      ∀ x y z z', y ≤ 0 ∨ 1 ≤ y → h (x, y, z) = h (x, y, z') := by
  obtain ⟨δ₀, h0, h1, hδ₀⟩ := exists_crossingMovie glyph hglyph X Y
  refine ⟨δ₀, h0, h1, fun δ hδ hδ' => ?_⟩
  obtain ⟨h, E, T, hM, hreg, hflat, hbd, hst, hsh, hlev, hkeep, hbox, U, hU, hUs⟩ := hδ₀ δ hδ hδ'
  refine ⟨h, E, hM, fun P ρ => ?_, hbd, hst, hsh, hlev⟩
  have hsize : ∀ i, (0 : ℝ) < (![2, 2, 1] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  obtain ⟨e, e', he, hstr, hW⟩ := (P.crossing_isBall X Y).exists_isPictured hsize
    (isTame_crossingMark glyph hglyph X Y _) ρ
  have hempty : ∀ x : (DefectObj.empty D).complex.Space, False := fun x => by
    have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
  have hfr : ∀ p ∈ cubeFrontier (Fin 3), e p ∈ cubeFrontier (Fin 3) := fun p hp => by
    obtain ⟨π, hπ⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨π, (he.facetPair π).map_mem π ⟨hπ, hπ⟩⟩
  have := DefectBordism.isNormal_of_push (ψ := fun x => ((P.sphereChart _ _).toHomeomorph x).1)
    hW hkeep hbox (hUs.comp he) (fun x => (hU _).symm) hδ (by linarith)
    (fun q hq i => ⟨hq.1 i, hq.2 i⟩)
      (fun q hq _ => ⟨fun i => (hq i).1, fun i => (hq i).2⟩) hreg.isBent
    (isSphereDiagram_of_eqOn glyph hglyph hflat hbd) (fun p hp => ?_)
    (fun x => mem_cubeBoundary_iff_mem_cubeFrontier.1 ((P.sphereChart _ _).toHomeomorph x).2)
    fun x => (hempty x).elim
  · rwa [show ρ = fun x => T (ρ x) from funext fun x => (hempty x).elim]
  · have hpb := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    have hmem : (fun i => (![2, 2, 1] : Fin 3 → ℝ) i * e p i) ∈ boxWithHoles ![2, 2, 1] [] := by
      refine ⟨fun i => ?_, fun o ho => by simp at ho⟩
      have := (mem_cubeBoundary_iff_mem_cubeFrontier.2 (hfr p hp)).1 i
      exact ⟨mul_nonneg (hsize i).le this.1, mul_le_of_le_one_right (hsize i).le this.2⟩
    rw [hU, show (![2, 2, 1] : Fin 3 → ℝ) * e p = fun i => (![2, 2, 1] : Fin 3 → ℝ) i * e p i
      from rfl, hkeep.stratum_eq _ hmem, hstr p hpb, hbd hpb]

end DefectTQFT

end
