/-
Cluster families of the levels of a movie of plane diagrams.
-/
import Canon.KnotFloer.Tau.Proofs.LevelBraid
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Grid.Concordance.Endpoints
import Canon.Lemmas.Grid.TauFunction

/-!
# Cluster families of the levels of a movie

A level of a movie of plane diagrams with clusters of its components has families of a kind and
a level `L` if every grid presentation of its link, at columns marked on the numbered components,
has one.  Isotopies and Reidemeister moves that keep the numbering keep this, and for a diagram of
a knot and cluster families it says that the knot has classes of `Ĉ` of level `L - 1`.

## Main results

* `Diagram.PlaneDiagram.NumberedEquivalentWithin.isDiagramOf_iff`: numbered moves keep the links.
* `Grid.LevelFamily`, `Grid.LevelFamily.of_equivalent`: families of a level.
* `Grid.levelFamily_of_hasHatCycle`, `Grid.LevelFamily.hasHatCycle`: the ends.
-/

open scoped Manifold

namespace Diagram.PlaneDiagram

/-- Numbered isotopies and moves keep the links of a diagram, with their numbering. -/
theorem NumberedEquivalentWithin.isDiagramOf_iff {n : ℕ} {D D' : PlaneDiagram n}
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    (h : D.NumberedEquivalentWithin S D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  induction h with
  | rel E E' hE =>
    rcases hE with h1 | ⟨τ, -, h1⟩
    · exact ⟨h1.isDiagramOf, h1.symm.isDiagramOf⟩
    · exact h1.isReidemeisterMove.isDiagramOf_iff L
  | refl E => exact Iff.rfl
  | symm E E' _ ih => exact ih.symm
  | trans E E' E'' _ _ ih ih' => exact ih.trans ih'

end Diagram.PlaneDiagram

namespace Grid

/-- Every grid presentation of the link of a level, at columns marked on the numbered components,
has a family of the kind `P` of level `L` for the clusters. -/
def LevelFamily (P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop)
    (X : _root_.Diagram.PlaneLevel) (cl : Fin X.1 → ℕ) (L : ℤ) : Prop :=
  ∀ Lk : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.1,
    X.2.IsDiagramOf Lk → ∀ (n : ℕ) (G : Diagram n) (start : Fin X.1 → Fin n),
      G.PresentsAt start Lk.toSphere → P G start cl L

/-- Numbered isotopies and moves keep the families of a level. -/
theorem LevelFamily.of_equivalent
    {P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop}
    {N : ℕ} {D D' : _root_.Diagram.PlaneDiagram N}
    (h : D.NumberedEquivalentWithin Set.univ D') {cl : Fin N → ℕ} {L : ℤ}
    (hF : LevelFamily P ⟨N, D⟩ cl L) : LevelFamily P ⟨N, D'⟩ cl L :=
  fun Lk hLk n G start hG => hF Lk ((h.isDiagramOf_iff Lk).2 hLk) n G start hG

/-- A knot with a class of level `a` gives families of level `a + 1` on its level. -/
theorem levelFamily_of_hasHatCycle {D : _root_.Diagram.PlaneDiagram 1}
    {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : D.IsDiagramOf k) (hK : K.IsotopicB k.toSphere) {n : ℕ} {G : Diagram n}
    (hG : G.Presents K) {i : Fin n} {a : ℤ} (ha : G.HasHatCycle i a) :
    LevelFamily @Diagram.HasClusterFamily ⟨1, D⟩ (fun _ => 0) (a + 1) := by
  intro Lk hLk n' G' start hG'
  have hp : G'.Presents K := ((Diagram.PresentsAt.presents hG').of_isotopic
    ((Knot.Link.isotopic_toSphere_iff.2 (hLk.isotopic hD)).trans hK.symm))
  obtain ⟨m, rfl⟩ := hp.exists_add_two
  have h := (G'.hasHatCycle_iff_hasClusterFamily hp.comp_eq (start 0) a).1
    ((Diagram.hasHatCycle_iff_of_presents hG hp i (start 0) a).1 ha)
  rwa [show (fun _ : Fin 1 => start 0) = start from funext fun t => by
    rw [Subsingleton.elim t 0]] at h

/-- Families of level `L` on the level of a knot give classes of level `L - 1`. -/
theorem LevelFamily.hasHatCycle {D : _root_.Diagram.PlaneDiagram 1} {cl : Fin 1 → ℕ} {L : ℤ}
    (hF : LevelFamily @Diagram.HasClusterFamily ⟨1, D⟩ cl L)
    {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : D.IsDiagramOf k) (hK : K.IsotopicB k.toSphere) {n : ℕ} {G : Diagram n}
    (hG : G.Presents K) (i : Fin n) : G.HasHatCycle i (L - 1) := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨start, hs⟩ := Diagram.presents_iff_exists_presentsAt.1 hG
  have h := (hF k hD _ G start (hs.of_isotopic hK)).hasHatCycle hG.comp_eq
  exact (Diagram.hasHatCycle_iff_of_presents hG hG (start 0) i (L - 1)).1 h

end Grid
