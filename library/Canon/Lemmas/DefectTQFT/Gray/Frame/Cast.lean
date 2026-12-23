/-
Framed normal forms with identified spheres.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Framed
import Canon.DefectTQFT.Gray.Presentation

/-!
# Framed normal forms with identified spheres

Equal words and sequences give equal spheres with equal charts, so a normal form followed by the
identification of the spheres is one for the other names.

## Main results

* `DefectTQFT.IsFrameNormal.comp_eqToHom`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} (P : Presentation glyph) {f g f' g' : SurfaceWord A.data a b}
  {X X' : StepSequence G f g} {Y Y' : StepSequence G f' g'} {M : DefectObj D}
  {m : M ⟶ P.sphere X X'} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ}
  {μ : (Fin 3 → ℝ) → Mark D.Label} {R : Set (Fin 3 → ℝ)} {π : M.complex.Space → Fin 3 → ℝ}

/-- A normal form followed by the identification of the spheres of equal sequences is one. -/
theorem IsFrameNormal.comp_eqToHom
    (h : IsFrameNormal m (fun x => ((P.sphereChart X X').toHomeomorph x).1)
      (sphereMark glyph X X') F lo hi μ R π)
    (hf : f = f') (hg : g = g') (hX : HEq X Y) (hX' : HEq X' Y')
    (e : P.sphere X X' = P.sphere Y Y') :
    IsFrameNormal (m ≫ eqToHom e) (fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
      (sphereMark glyph Y Y') F lo hi μ R π := by
  subst hf hg
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hX'
  simpa using h

end DefectTQFT

end
