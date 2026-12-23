/-
Khovanov's bimodule complex does not depend on the diagram of the tangle.
-/
import Canon.Khovanov.ArcAlgebra.Statements
import Canon.Lemmas.Khovanov.ArcAlgebra.Invariance
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Lemmas.Tangle.PresentsEven

/-!
# Diagram independence of the bimodule complex

The proof of Khovanov's second theorem for the complex of bimodules of a tangle.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

/-- **Diagram independence of the bimodule complex**, proved.

Route: Reidemeister's theorem for oriented tangle codes joins the two codes by relabellings and
moves through codes of plane diagrams (`TangleB.RawPD.Presents.eqvGen_isPresentedMove`, after one
rescaling of the box, `TangleB.IsotopicB.exists_rescaling`), all of them planar
(`TangleB.RawPD.Presents.isPlanar`).  For each move the cubes of the closures by all pairs of
matchings are homotopy equivalent by cancellations that commute with every action of the arc
algebras (`KhovanovArc.naturallyEquivalent_of_curl`, `KhovanovArc.naturallyEquivalent_of_bigon`,
`KhovanovArc.naturallyEquivalent_of_triangle`), so their maps and homotopies are maps of bimodules
(`KhovanovArc.NaturallyEquivalent.nonempty_homotopyEquiv`).  Departure: the source proves
invariance locally, by complexes of small tangles and their composition; here every closure is
treated, with naturality in both matchings. -/
theorem tangleComplex_invariant_proved {m n a c : ℕ} (T₁ T₂ : TangleB a c)
    (hT : T₁.IsotopicB T₂) (D₁ D₂ : PD (2 * n) (2 * m)) (o₁ : D₁.Orientation)
    (o₂ : D₂.Orientation) (h₁ : D₁.Presents o₁ T₁) (h₂ : D₂.Presents o₂ T₂) :
    Nonempty (HomotopyEquiv (tangleComplex D₁ o₁) (tangleComplex D₂ o₂)) := by
  obtain ⟨T, hr, hfe⟩ := hT.exists_rescaling
  refine nonempty_homotopyEquiv_of_eqvGen
    (fun X Y hXY => ?_)
    (((PD.presents_toRaw D₁ o₁ T₁).2 h₁).of_isRescaling hr |>.eqvGen_isPresentedMove
      ((PD.presents_toRaw D₂ o₂ T₂).2 h₂) hfe)
  obtain ⟨hm, ⟨S, hS⟩, S', hS'⟩ := hXY
  exact ⟨hm, hS.isPlanar, hS'.isPlanar⟩

end KhovanovArc
