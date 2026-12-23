/-
The kept edges of an octahedral splitting.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.Connected
import Canon.Lemmas.SpineCalculus.OneLoop.IncidenceDet
import Canon.Lemmas.SpineCalculus.OneLoop.SymplecticRows

/-!
# Kept edges of an octahedral splitting

An octahedral splitting has shapes of positive imaginary part and linked tetrahedra.  When the
edges whose rows are kept are basic, their rows are independent and the edges given up have
incidence determinant `2` up to sign with the cusps.

## Main results

* `SpineCalculus.im_pos_of_isOctahedralSplitting`.
* `SpineCalculus.cusp_label_eq_of_isOctahedralSplitting`.
* `SpineCalculus.det_cuspIncidence_omitted`, `SpineCalculus.linearIndependent_keptEdges`.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra FundamentalShadowLink

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : ℕ}
  {D : FundamentalShadowLink g} {z : T.Tet → ℂ}

/-- The shapes of an octahedral splitting have positive imaginary part. -/
theorem im_pos_of_isOctahedralSplitting (hD : D.IsOctahedralSplitting T z) (t : T.Tet) :
    0 < (z t).im := by
  obtain ⟨-, octa, d, vert, H⟩ := hD
  obtain ⟨-, himage, hz, -⟩ := H t
  set p : Fin 6 := Fin.castLE (by decide) (d ((octa t).1.1, (octa t).1.2))
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (show p ∈ univ.image (vert t) by simp [himage])
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (show p + 3 ∈ univ.image (vert t) by simp [himage])
  have hab : a ≠ b := fun e => by
    rw [e, hb] at ha
    exact absurd ha ((by decide : ∀ q : Fin 6, q + 3 ≠ q) p)
  rw [hz a b hab ha hb]
  have key : ∀ j : Fin 3, 0 < (rightAngleShape j).im := by
    intro j
    fin_cases j <;> simp [rightAngleShape]
  exact key _

/-- Labels of the cusps of an octahedral splitting that agree within every tetrahedron are
constant. -/
theorem cusp_label_eq_of_isOctahedralSplitting (hD : D.IsOctahedralSplitting T z) {X : Type*}
    (w : T.Cusp → X) (hw : ∀ t a b, w (T.cuspAt t a) = w (T.cuspAt t b)) (h h' : T.Cusp) :
    w h = w h' :=
  OneLoop.cusp_label_eq_of_eqvGen T (OneLoop.eqvGen_neighbour_of_isOctahedralSplitting T D hD) w
    hw h h'

variable {ι : Type*} [Fintype ι] {e : T.Tet ≃ T.Edge} {r : ι ↪ T.Tet} {Q : T.Tet → Fin 3}

open Classical in
/-- The rows of basic kept edges are independent. -/
theorem linearIndependent_keptEdges
    (hB : T.IsBasicEdges Q ((univ \ univ.map r).map e.toEmbedding)) :
    LinearIndependent ℤ fun f : {f // f ∈ OneLoop.keptEdges e r} => T.edgeEquationRow Q f.1 :=
  hB.2.1

open Classical in
/-- **The edges given up have incidence determinant `2` up to sign** with the cusps. -/
theorem det_cuspIncidence_omitted [DecidableEq ι] (hD : D.IsOctahedralSplitting T z)
    (c : ι ≃ T.Cusp) (hB : T.IsBasicEdges Q ((univ \ univ.map r).map e.toEmbedding)) :
    (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = -2 := by
  have : Nonempty ι := by
    obtain ⟨-, octa, -⟩ := hD
    exact ⟨c.symm (T.cuspAt (octa.symm ((⟨0, D.pos⟩, false), 0)) 0)⟩
  exact OneLoop.det_cuspIncidence_eq_two_or T c (fun i => e (r i))
    (e.injective.comp r.injective) hB (fun i => by simp)
    fun w hw => cusp_label_eq_of_isOctahedralSplitting hD w hw

end SpineCalculus

end
