/-
Every diagram of a link leads to a presentation of the link, with any number of pairs.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Joined

/-!
# Diagrams with several pairs on a component are joined to grid presentations

A numbered diagram of a link in the three-sphere, every component with a pair of basepoints, is
placed for the link once the further points are paired along the lower arcs.  Moves and free
stabilisations lead it from there to the torus diagram of a grid presentation of the link
(Manolescu, Ozsváth and Sarkar, Section 3), as they do when every component has one pair.

## Main definitions

* `ComparisonTheorems.LinkGrading.LeadsToGrid`: the end of the chain.

## Main results

* `ComparisonTheorems.LinkGrading.exists_leadsToGrid`: the chain to a presentation.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace ComparisonTheorems.LinkGrading

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.MOV
open HeegaardFloer (AngleTorus)

variable {k l m : ℕ}

/-- Moves and free stabilisations lead from the numbered diagram `P`, the pair `i` on the component
`comp i`, to the torus diagram of a grid presentation of the link `L`, renumbered along the
columns. -/
def LeadsToGrid (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (P : LinkPointed k) (comp : Fin k → Fin l) : Prop :=
  ∃ (n : ℕ) (hn : n ≠ 0) (G : _root_.Grid.Diagram n) (start : Fin l → Fin n)
    (e : G.Component ≃ Fin l) (Q : LinkPointed n) (comp' : Fin n → Fin l) (σ : Equiv.Perm (Fin n)),
    G.PresentsAt start L ∧ (∀ i, e (G.comp (start i)) = i) ∧
      LeadsTo ⟨k, P, comp⟩ ⟨n, Q, comp'⟩ ∧ (∀ j, comp' (σ.symm j) = e (G.comp (G.O.symm j))) ∧
      (Q.renumber σ).IsMove (gridColumns G hn)

variable {M : Canon.ClosedOrientedManifold 3} {N : SplittingNode M} {ι₀ : AngleTorus → M.carrier}
  {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- **The end of the chain.**  A diagram in grid position, placed for a link isotopic to the image
of `L`, to which steps lead from `P`, leads to the torus diagram of a presentation of `L`. -/
theorem leadsToGrid_of_gridPosition (hι : IsTorusFrame N ι₀)
    (hgrid : ∀ {l n : ℕ} (G : _root_.Grid.Diagram n) (hn : n ≠ 0) (start : Fin l → Fin n)
      (e : G.Component ≃ Fin l), (∀ i, e (G.comp (start i)) = i) →
      ∃ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
        G.PresentsAt start K' ∧ (gridColumns G hn).IsPlacedFor (K'.mapDiffeo Φ)
          (fun j => e (G.comp (G.O.symm j))) N.middle.lowSide ι₀)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {P : LinkPointed k}
    {comp : Fin k → Fin l} (hcomp : Surjective comp)
    {Q : LinkPointed m} {comp' : Fin m → Fin l} {L' : Knot.Link (𝓡 3) M.carrier l}
    {e : Q.D.Surface → M.carrier} (hlead : LeadsTo ⟨k, P, comp⟩ ⟨m, Q, comp'⟩)
    (hiso : (L.mapDiffeo Φ).IsotopicB L') (h : Q.IsPlacedFor L' comp' N.middle.lowSide e)
    {π χ ρ : Equiv.Perm (Fin m)} {ξ η : Fin m → ℂ → Q.D.Surface}
    (hgp : IsGridPosition Q e ι₀ π χ ρ ξ η) :
    LeadsToGrid L P comp := by
  have hn : m ≠ 0 := h.pos_and_notMem.1.ne'
  set s : Fin l → Fin m := fun c => Fin.castLE hlead.le (surjInv hcomp c)
  have hs : ∀ c, comp' (s c) = c := fun c =>
    (hlead.apply_castLE (surjInv hcomp c)).trans (surjInv_eq hcomp c)
  have hsurj : Surjective comp' := fun c => ⟨_, hs c⟩
  have hπ : ∀ i, π i ≠ i := fun i hi => h.w_ne_z i i <| h.isEmbedding.injective <| by
    have := hgp.apply_z i
    rw [hi] at this
    exact (hgp.apply_w i).trans this.symm
  obtain ⟨hcomp', hcycle⟩ := h.comp_of_upperAxes hgp.upper
  set G := squareDiagram χ ρ π hπ with hG
  obtain ⟨eC, heC⟩ : ∃ eC : G.Component ≃ Fin l, ∀ i, eC (G.comp (ρ i)) = comp' i :=
    exists_squareComponentEquiv χ ρ π hπ hcomp' hcycle hsurj
  have hO : ∀ j, G.O.symm j = ρ (χ.symm j) := fun j =>
    (Equiv.symm_apply_eq _).2 (by simp [hG])
  obtain ⟨φ, a, b, ha, hb, hx, -, hφe, -, hanull, hbnull, hξ', hη', hdiff, hmatch⟩ :=
    h.exists_gridFamilies hι hgp.genus hn hgp.lower hgp.upper hπ χ ρ hgp.apply_w hgp.apply_z
      hgp.row hgp.col
  obtain ⟨hlead', hplaced⟩ := h.exists_exchange_both ha hb hx hanull hbnull hξ' hη'
  obtain ⟨K', hK', hKplaced⟩ := hgrid G hn (fun c => ρ (s c)) eC fun c => (heC _).trans (hs c)
  have hK : (Q.withFamilies ha hb hx).IsPlacedFor (K'.mapDiffeo Φ) comp' N.middle.lowSide e := by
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
  exact ⟨m, hn, G, _, eC, Q.withFamilies ha hb hx, comp', χ,
    (let ⟨L₁, h₁, h₂⟩ := hK'; ⟨L₁, h₁, h₂.trans hKL⟩),
    fun c => (heC _).trans (hs c), hlead.trans hlead', fun j => by rw [hO, heC],
    Or.inl ⟨φ, hdiff, hmatch⟩⟩

/-- **Moves and free stabilisations lead from every diagram of a link to the torus diagram of a
presentation**, once the further points are paired inside the components. -/
theorem exists_leadsToGrid {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    {P : LinkPointed k} {comp : Fin k → Fin l} (hcomp : Surjective comp)
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L comp) :
    ∃ τ : Equiv.Perm (Fin k), (∀ i, comp (τ i) = comp i) ∧
      LeadsToGrid L (P.withZ (P.z ∘ τ)) comp := by
  obtain ⟨M, Φ, hΦ⟩ := exists_smallModel (Manifold.sphereOrientation 3)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  have : ConnectedSpace M.carrier := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨N, ι₀, hι, hgrid⟩ := exists_squareFrame Φ hΦ
  obtain ⟨H₁, H₂, ι, hc, hL, hwz⟩ := hP.map_diffeomorph Φ hΦ
  obtain ⟨τ, hτ, h⟩ := LinkPointed.exists_perm_isPlacedFor hc hL hwz
  obtain ⟨k₁, Q₁, comp₁, L₁, e₁, hs₁, hL₁, h₁⟩ := h.exists_leadsTo_lowSide hcomp N
  obtain ⟨k₂, Q₂, comp₂, L₂, e₂, π, χ, ρ, ξ, η, hs₂, hL₂, h₂, hgp⟩ :=
    exists_gridPosition_of_isPlacedFor hι h₁
  exact ⟨τ, hτ, leadsToGrid_of_gridPosition hι hgrid hcomp (hs₁.trans hs₂) (hL₁.trans hL₂) h₂ hgp⟩

end ComparisonTheorems.LinkGrading

end
