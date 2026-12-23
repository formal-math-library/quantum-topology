/-
Spheres of sequences in the engine.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Fill
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereTame
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame

/-!
# Spheres and their identities in normal form

The sphere of two sequences is regular and tame on the boundary of the cube, as holes of normal
forms need, and the identity on a sphere is in normal form in every flat picture that shows it:
its incoming end is the inner boundary of a margin.

## Main results

* `DefectTQFT.isRegularPicture_sphereMark`, `DefectTQFT.isTame_sphereMark`.
* `DefectTQFT.isNormal_id`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3}

section Sphere

variable {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b}
  (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The sphere of two sequences is regular on the boundary of the cube. -/
theorem isRegularPicture_sphereMark (X X' : StepSequence G f g) :
    IsRegularPicture (sphereMark glyph X X') cubeBoundary :=
  ((isRegularPicture_sphereCell glyph hglyph X X').mono
    fun q hq => hq.2.imp fun i hi => hi.imp le_of_eq ge_of_eq).congr fun q hq => by
      rw [sphereCell, cubeClamp_of_mem ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩]

include hglyph in
/-- The sphere of two sequences is tame for the outward normal. -/
theorem isTame_sphereMark (X X' : StepSequence G f g) :
    IsTame cubeBoundary (sphereMark glyph X X') (fun q => [cubeOutward q]) 1 := by
  have hc : ∀ q ∈ cubeBoundary, cubeClamp q = q := fun q hq =>
    cubeClamp_of_mem ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩
  have hreg := isRegularPicture_sphereMark glyph hglyph X X'
  refine hreg.steady.isTame_cubeBoundary hreg.finite_surface (fun q hq h => ?_)
    (fun q hq hl => ?_) fun q hq x hx => ?_
  · rw [← hc q hq]
    rcases h with h | h
    · rw [sphereMark_behind glyph X X' h.le]; rfl
    · rw [sphereMark_front glyph X X' h.ge]; rfl
  · obtain ⟨i, hi⟩ := hq.2
    rw [← hc q hq] at hl
    fin_cases i
    · exfalso
      rcases hi with h | h
      · rw [sphereMark_behind glyph X X' h.le] at hl; exact absurd hl (by simp [Mark.stratum])
      · rw [sphereMark_front glyph X X' h.ge] at hl; exact absurd hl (by simp [Mark.stratum])
    · exfalso
      rcases hi with h | h
      · rw [sphereMark_low glyph X X' h.le] at hl
        exact stratum_stackMark_ne_one _ _ _ hl
      · rw [sphereMark_high glyph X X' h.ge] at hl
        exact stratum_stackMark_ne_one _ _ _ hl
    · exact hi
  · have h2 : q 2 = 0 ∨ q 2 = 1 := by
      obtain ⟨i, hi⟩ := hq.2
      rw [← hc q hq] at hx
      fin_cases i
      · rcases hi with h | h
        · rw [sphereMark_behind glyph X X' h.le] at hx; cases hx
        · rw [sphereMark_front glyph X X' h.ge] at hx; cases hx
      · rcases hi with h | h
        · rw [sphereMark_low glyph X X' h.le] at hx; exact absurd hx (stackMark_ne_crease _ _ _ _)
        · rw [sphereMark_high glyph X X' h.ge] at hx; exact absurd hx (stackMark_ne_crease _ _ _ _)
      · exact hi
    refine ⟨h2, ?_⟩
    -- on a horizontal face the sphere shows a diagram, whose creases turn
    have turn : ∀ Y : StepSequence G f g,
        (∀ r : Fin 3 → ℝ, sphereMark glyph X X' ![r 0, r 1, q 2] = diagramCell glyph Y r) →
        IsDrawingTurn {r | ![r 0, r 1, q 2] ∈ cubeBoundary}
          (fun r => sphereMark glyph X X' ![r 0, r 1, q 2]) q := fun Y e => by
      have e' : sphereMark glyph X X' q = diagramCell glyph Y q := by
        rw [← e q]; exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
      exact ((Y.isRegularPicture glyph hglyph).folded q (mem_univ q) x (e' ▸ hx)).transfer
        (by rw [e q]) (.of_forall fun r _ hr => ⟨mem_univ r, by rwa [e r] at hr⟩)
    rcases h2 with h | h
    · exact turn X fun r => by simp [sphereMark, diagramCell, h]
    · exact turn X' fun r => by simp [sphereMark, diagramCell, h]

end Sphere

variable {S : DefectObj D} {δ : ℝ} {ν μ : (Fin 3 → ℝ) → Mark D.Label}

/-- The identity on a sphere is in normal form in a flat picture that shows the sphere. -/
theorem isNormal_id (ψ : S.complex.PictureIso cubeBoundary ν fun q => [cubeOutward q])
    (hν : IsTame cubeBoundary ν (fun q => [cubeOutward q]) 1) (hsteady : IsSteady cubeBoundary ν)
    (h0 : 0 < δ) (h1 : δ ≤ 1 / 8) (hμ : IsFlat (2 * δ) μ) (hd : IsSphereDiagram δ μ)
    (hbd : EqOn μ ν cubeBoundary)
    (hreg : IsBentPicture μ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ}) :
    IsNormal (𝟙 S) δ (fun x => (ψ.toHomeomorph x).1)
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ} μ
      fun x => shellMap (2 * δ) ((ψ.toHomeomorph x).1, 0) := by
  have h2 : 0 < 2 * δ := by linarith
  have h4 : 2 * δ ≤ 1 / 4 := by linarith
  have hC := Prebordism.isPictured_cylinder_shell (μ := μ) ψ hν hsteady h2 h4
    (fun p hp s _ => (hμ.shellMap_eq h2.le h4 hp.1 s).trans (hbd hp)) hreg.isTame.isVolume
  refine ⟨h0, by linarith, fun q hq => hq.1, fun q hq hq' => ⟨hq, hq'⟩, hreg, hd,
    fun x => mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2, fun x => ?_,
    DefectBordism.cylinder S, DefectBordism.toHom_cylinder S,
    hC.congr_places (fun _ => rfl) fun x => shellMap_one (ψ.toHomeomorph x).2.1⟩
  obtain ⟨hp, hpd⟩ := mem_cubeBoundary_iff.1 (mem_cubeFrontier.1
    (mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2))
  have hc := shellPush_mem h2.le (0 : ℝ)
  refine ⟨fun i => ⟨hc.1.trans (shellCoord_mem hc.1 (hc.2.trans h4) (hp i)).1,
    (shellCoord_mem hc.1 (hc.2.trans h4) (hp i)).2.trans (sub_le_self _ hc.1)⟩, ?_⟩
  rw [cubeDepth_shellMap h2.le h4 hp hpd, shellPush_of_mem (left_mem_Icc.2 zero_le_one), sub_zero,
    mul_one]

end DefectTQFT
