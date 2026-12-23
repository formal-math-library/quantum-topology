/-
A diagram in grid position leads to the torus diagram of a presentation of its link.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Moved
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Exchange
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareFrame
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareGridEnd
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareNormalise
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Squeeze
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Core

/-!
# From grid position to a presentation

Let steps lead from a diagram with one pair on every component of a link to a diagram in grid
position in a model of the sphere, placed for an isotopic link.  The exchange of both families for
the grid circles leads on to the torus diagram of a grid with the pairs along the columns, and as
the grid's own link is placed for the same diagram, the grid presents the link.

## Main results

* `FloerAnalysis.Link.LeadsTo.apply_castLE`: the old numbers keep their components.
* `FloerAnalysis.Link.leadsToPresentation_of_gridPosition`: the presentation.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.Link

open Canon MOV
open HeegaardFloer (AngleTorus)

variable {r : ℕ}

/-- Along steps the old numbers keep their components. -/
theorem LeadsTo.apply_castLE {st st' : OnComponents r} (h : LeadsTo st st') (i : Fin st.1) :
    st'.2.2 (Fin.castLE (LeadsTo.le h) i) = st.2.2 i := by
  induction h with
  | refl => rfl
  | @tail a b hab hs ih =>
    cases hs with
    | move => exact ih
    | @free k P j Q comp _ =>
      show (Fin.snoc comp (comp j) : Fin (k + 1) → Fin r)
        (Fin.castLE (LeadsTo.le hab) i).castSucc = _
      rw [Fin.snoc_castSucc]
      exact ih

variable {M : Canon.ClosedOrientedManifold 3} {N : SplittingNode M} {ι₀ : AngleTorus → M.carrier}
  {l k : ℕ} {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- **The end of the chain.**  A diagram in grid position, placed for a link isotopic to the image
of `L`, to which steps lead from `P₀`, leads to the torus diagram of a presentation of `L`. -/
theorem leadsToPresentation_of_gridPosition (hι : IsTorusFrame N ι₀)
    (hgrid : ∀ {l n : ℕ} (G : _root_.Grid.Diagram n) (hn : n ≠ 0) (start : Fin l → Fin n)
      (e : G.Component ≃ Fin l), (∀ i, e (G.comp (start i)) = i) →
      ∃ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
        G.PresentsAt start K' ∧ (gridColumns G hn).IsPlacedFor (K'.mapDiffeo Φ)
          (fun j => e (G.comp (G.O.symm j))) N.middle.lowSide ι₀)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {P₀ : LinkPointed l}
    {Q : LinkPointed k} {comp : Fin k → Fin l} {L' : Knot.Link (𝓡 3) M.carrier l}
    {e : Q.D.Surface → M.carrier} (hlead : LeadsTo ⟨l, P₀, id⟩ ⟨k, Q, comp⟩)
    (hiso : (L.mapDiffeo Φ).IsotopicB L') (h : Q.IsPlacedFor L' comp N.middle.lowSide e)
    {π χ ρ : Equiv.Perm (Fin k)} {ξ η : Fin k → ℂ → Q.D.Surface}
    (hgp : IsGridPosition Q e ι₀ π χ ρ ξ η) :
    LeadsToPresentation L P₀ := by
  have hn : k ≠ 0 := h.pos_and_notMem.1.ne'
  have hold : ∀ c : Fin l, comp (Fin.castLE hlead.le c) = c := hlead.apply_castLE
  have hsurj : Surjective comp := fun c => ⟨_, hold c⟩
  have hπ : ∀ i, π i ≠ i := fun i hi => h.w_ne_z i i <| h.isEmbedding.injective <| by
    have := hgp.apply_z i
    rw [hi] at this
    exact (hgp.apply_w i).trans this.symm
  obtain ⟨hcomp, hcycle⟩ := h.comp_of_upperAxes hgp.upper
  set G := squareDiagram χ ρ π hπ with hG
  obtain ⟨eC, heC⟩ : ∃ eC : G.Component ≃ Fin l, ∀ i, eC (G.comp (ρ i)) = comp i :=
    exists_squareComponentEquiv χ ρ π hπ hcomp hcycle hsurj
  have hO : ∀ j, G.O.symm j = ρ (χ.symm j) := fun j =>
    (Equiv.symm_apply_eq _).2 (by simp [hG])
  obtain ⟨φ, a, b, ha, hb, hx, -, hφe, -, hanull, hbnull, hξ', hη', hdiff, hmatch⟩ :=
    h.exists_gridFamilies hι hgp.genus hn hgp.lower hgp.upper hπ χ ρ hgp.apply_w hgp.apply_z
      hgp.row hgp.col
  obtain ⟨hlead', hplaced⟩ := h.exists_exchange_both ha hb hx hanull hbnull hξ' hη'
  obtain ⟨K', hK', hKplaced⟩ := hgrid G hn (fun c => ρ (Fin.castLE hlead.le c)) eC
    fun c => (heC _).trans (hold c)
  have hK : (Q.withFamilies ha hb hx).IsPlacedFor (K'.mapDiffeo Φ) comp N.middle.lowSide e := by
    have := LinkPointed.isPlacedFor_of_gridColumns hdiff hmatch hφe hKplaced
    convert this using 1
    funext i
    simp [hO, heC]
  have hiso' : L'.IsotopicB (K'.mapDiffeo Φ) :=
    LinkPointed.IsPlacedFor.isotopicB (P := Q.withFamilies ha hb hx) (ξ := ξ) (η := η) hplaced hK
      hsurj { hξ' with avoids := fun i => (hξ'.avoids i).mono_right subset_union_right }
      { hη' with avoids := fun i => (hη'.avoids i).mono_right subset_union_right }
  have hback : ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      (K.mapDiffeo Φ).mapDiffeo Φ.symm = K := fun K =>
    Knot.Link.ext fun i t => Φ.symm_apply_apply (K i t)
  have hKL : K'.IsotopicB L := by
    have := ((hiso.trans hiso').symm).mapDiffeo Φ.symm
    rwa [hback, hback] at this
  refine ⟨k, hn, G, _, eC, Q.withFamilies ha hb hx, comp, χ, 
    (let ⟨L₁, h₁, h₂⟩ := hK'; ⟨L₁, h₁, h₂.trans hKL⟩),
    fun c => (heC _).trans (hold c), hlead.trans hlead', fun j => ?_, fun c j hj => ?_,
    Or.inl ⟨φ, hdiff, hmatch⟩⟩
  · rw [hO, heC]
  · obtain rfl : j = Fin.castLE hlead.le c := Fin.ext hj
    simp [hG]

end FloerAnalysis.Link

end
