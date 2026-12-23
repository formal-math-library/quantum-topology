import Canon.Lemmas.DefectTQFT.Gray.Crossing.Inverse
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Mirror
import Canon.Lemmas.DefectTQFT.Gray.Crossing.MovieModels
import Canon.Lemmas.DefectTQFT.Gray.Realise.PicturedBall

/-!
# The crossing is invertible

A flat movie of two lanes with the sphere of two sequences on the boundary is pictured by a closed
ball. So the movie of the crossing read downwards is a lane ball, and it is inverse to the
crossing.

## Main results

* `DefectTQFT.Presentation.exists_isLaneBall`, `DefectTQFT.Presentation.crossing_invertible`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  (P : Presentation glyph) (hglyph : glyph.IsLineOrFold)

include hglyph in
/-- Flat movies of two lanes with a sphere on the boundary are lane balls. -/
theorem Presentation.exists_isLaneBall {X : StepSequence G f f'} {Y : StepSequence G g g'}
    {d e : D.Label 3} {F F' : SurfaceWord A.data d e} {U W : StepSequence G F F'} {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) {h : ℝ × ℝ × ℝ → ℝ} {σ : ℕ → ℝ × ℝ → ℝ}
    (hh : IsLaneFrame X Y h σ) (hflat : IsFlat δ (laneMovie glyph X Y h σ))
    (hb : EqOn (laneMovie glyph X Y h σ) (sphereMark glyph U W) cubeBoundary)
    {p q : ℕ → ℝ → ℝ}
    (hsh : ∀ l ≤ 1, ∀ y, stepShare (laneLength X Y l) (σ l (y, 0)) = p l ((1 - y) * U.gens.length) ∧
      stepShare (laneLength X Y l) (σ l (y, 1)) = q l ((1 - y) * W.gens.length))
    (hp : ∀ l ≤ 1, ∀ t t',
      stepShare U.gens.length t = stepShare U.gens.length t' → p l t = p l t')
    (hq : ∀ l ≤ 1, ∀ t t',
      stepShare W.gens.length t = stepShare W.gens.length t' → q l t = q l t') :
    ∃ s : 𝟙_ (DefectObj D) ⟶ P.sphere U W, P.IsLaneBall X Y s p q := by
  set μ := laneMovie glyph X Y h σ
  set δ' := min δ (1 / 8)
  have hδ' : 0 < δ' := lt_min h0 (by norm_num)
  have hflat' : IsFlat δ' μ := hflat.mono hδ'.le (min_le_left _ _) h1
  have hcube : boxWithHoles (1 : Fin 3 → ℝ) [] = Icc 0 1 := Set.ext fun r =>
    ⟨fun hr => ⟨fun i => (hr.1 i).1, fun i => (hr.1 i).2⟩,
      fun hr => ⟨fun i => ⟨hr.1 i, hr.2 i⟩, fun o ho => by simp at ho⟩⟩
  have hreg := fun S => (hh.isRegularPicture glyph hglyph.isLineOrTurn S).isBent
  have hF : IsCollarFrame (sphereMark glyph U W) 1 μ (Homeomorph.refl _) δ' μ :=
    { image_cube := image_id _
      face := fun r _ i => ⟨id, id⟩
      pos := hδ'
      le := min_le_right _ _
      flat := hflat'
      eqOn := hb
      keeps := KeepsMarks.refl fun _ _ => rfl
      volume := (hreg _).isTame.isVolume }
  have main : ∀ ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ,
      ∃ V : DefectBordism (DefectObj.empty D) (P.sphere U W),
        V.toPrebordism.IsPictured (Icc 0 1) μ ρ
          fun x => ((P.sphereChart U W).toHomeomorph x).1 := fun ρ => by
    obtain ⟨V, hV⟩ := exists_pictured_ball hglyph (P.sphereChart U W) hF (hreg _)
      (hh.isSemilinear_laneMovie glyph) (fun r _ => hh.hasLocalModel_laneMovie glyph hglyph r) ρ
    rw [hcube] at hV
    exact ⟨V, hV⟩
  obtain ⟨V, hV⟩ := main fun _ => 0
  have hempty : ∀ x : (DefectObj.empty D).complex.Space, False := fun x => by
    have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
  refine ⟨V.toHom, ⟨δ', h, σ, hh, fun ρ => ?_, hb, hsh⟩, hp, hq⟩
  obtain rfl : ρ = fun _ => 0 := funext fun x => (hempty x).elim
  exact
    { margin_pos := hδ'
      margin_le := (min_le_right _ _).trans (by norm_num)
      mem_cube := fun r hr i => ⟨hr.1 i, hr.2 i⟩
      mem_of_depth := fun r hr _ => ⟨fun i => (hr i).1, fun i => (hr i).2⟩
      isRegular := hreg _
      isDiagram := isSphereDiagram_of_eqOn glyph hglyph.isLineOrTurn hflat' hb
      mem_frontier := fun x =>
        mem_cubeBoundary_iff_mem_cubeFrontier.1 ((P.sphereChart U W).toHomeomorph x).2
      depth_le := fun x => (hempty x).elim
      pictured := ⟨V, rfl, hV⟩ }

include hglyph in
/-- The crossing is invertible. -/
theorem Presentation.crossing_invertible (X : StepSequence G f f') (Y : StepSequence G g g') :
    ∃ t, (λ_ _).inv ≫ ((P.crossing X Y).toHom ⊗ₘ t) ≫ (P.vcomp _ _ _).toHom =
        (P.idBall ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))).toHom ∧
      (λ_ _).inv ≫ (t ⊗ₘ (P.crossing X Y).toHom) ≫ (P.vcomp _ _ _).toHom =
        (P.idBall ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))).toHom := by
  have hC := P.isLaneBall_crossing hglyph.isLineOrTurn X Y
  obtain ⟨δ, h, σ, h0, h1, hh, hflat, hb, hsh⟩ := hC.exists_mirror
  obtain ⟨t, ht⟩ := P.exists_isLaneBall hglyph h0 h1 hh hflat hb hsh hC.share_above hC.share_below
  exact ⟨t, ht.crossing_inverse hglyph.isLineOrTurn⟩

end DefectTQFT

end
