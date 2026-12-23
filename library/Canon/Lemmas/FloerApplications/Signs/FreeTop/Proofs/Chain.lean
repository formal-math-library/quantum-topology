/-
Lemmas only: every diagram of a knot is joined by moves to one with one generator of greatest
level, once one doubly pointed diagram has one.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.KnotMoves
import Canon.Lemmas.FloerApplications.Signs.FreeTop.Proofs.Levels

/-!
# Reaching one generator of greatest level

Free stabilisations commute with moves and keep one generator of greatest level.  So, doing them
first on a doubly pointed diagram of the knot with one such generator, every diagram of the knot,
with any number of pairs of basepoints, is joined by moves to a diagram with one generator of
greatest level.  Whatever moves keep is then to be checked on such diagrams only, with no
comparison across a free stabilisation.

## Main results

* `FarFloer.Signs.exists_hasSingleTop_of_isKnotDiagramOf`: every diagram of the knot.
* `FarFloer.Signs.holds_torusDiagram_of_hasSingleTop`: a property kept by moves.
-/

open Set Function Relation HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- Moves join the diagram to one with one generator of greatest level and classes between all
generators. -/
def ReachesSingleTop (P : Σ E : PointedDiagram, Set E.Surface) : Prop :=
  ∃ G : MarkedDiagram, ReflTransGen MoveStep P ⟨G.1, (G.2 : Set G.1.Surface)⟩ ∧
    ClassesJoin G.1 G.2 ∧ HasSingleTop G.1 G.2

/-- Moves keep rigidity. -/
theorem exists_isRigid_of_moves {D : PointedDiagram} {z : Finset D.Surface} (hD : IsRigid D z)
    {Q : Σ E : PointedDiagram, Set E.Surface}
    (h : ReflTransGen MoveStep ⟨D, (z : Set D.Surface)⟩ Q) :
    ∃ z' : Finset Q.1.Surface, (z' : Set Q.1.Surface) = Q.2 ∧ IsRigid Q.1 z' :=
  (exists_rigid_of_moves (Form := fun _ _ => True) (fun _ _ _ _ _ _ => Iff.rfl) hD h).imp
    fun _ hz => ⟨hz.1, hz.2.1⟩

/-- **One pair of basepoints more.** -/
theorem ReachesSingleTop.stabilised {D : PointedDiagram} {z : Finset D.Surface} {p : D.Surface}
    {ψ : ℂ → D.Surface} {O : Set ℂ} (hz : IsFurtherPoints D z) (hp : p ∈ z)
    (h : IsFreeDisc D (z : Set D.Surface) p ψ O) {z' : Finset D.Surface}
    (hz' : (z' : Set D.Surface) = newPoints ψ (z : Set D.Surface) p) (hR : IsRigid h.stabilised z')
    (hD : ReachesSingleTop ⟨D, (z : Set D.Surface)⟩) :
    ReachesSingleTop ⟨h.stabilised, newPoints ψ (z : Set D.Surface) p⟩ := by
  obtain ⟨G, hG, hjG, htop⟩ := hD
  obtain ⟨y, hy, hGR⟩ := exists_isRigid_of_moves (hR.of_stabilised h hp hz') hG
  obtain rfl : y = G.2 := Finset.coe_injective hy
  obtain ⟨hfur, q, hq, hjoin⟩ := exists_stabilisationsJoined_of_moves hz hG hp
  obtain ⟨χ, O', hχ, -⟩ := hfur.exists_disc hq Filter.univ_mem
  have hchain := hjoin h hχ
  rw [← hz'] at hchain
  obtain ⟨y', hy', hR'⟩ := exists_isRigid_of_moves hR hchain
  obtain ⟨htop', hj'⟩ := hasSingleTop_freeStabilised hχ hq hy' hR' hGR hjG htop
  exact ⟨⟨hχ.stabilised, y'⟩, by rw [← hz', hy']; exact hchain, hj', htop'⟩

/-- **Every diagram of the knot.**  From one doubly pointed diagram with one generator of greatest
level every diagram of the knot reaches one. -/
theorem exists_hasSingleTop_of_isKnotDiagramOf (K : Knot.Link (𝓡 3) ThreeSphere 1)
    (D' : PointedDiagram) (z' : Fin D'.k → D'.Surface) (hk' : D'.k = 1)
    (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K) (hD' : D'.IsAdmissible)
    (htop : HasSingleTop D' (Set.finite_range z').toFinset)
    (D : PointedDiagram) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) {n : ℕ} (hk : D.k = n + 1) :
    ReachesSingleTop ⟨D, ((Set.finite_range z).toFinset : Set D.Surface)⟩ := by
  have : ConnectedSpace ThreeSphere :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨M, L, hM, hclass⟩ := exists_isClassOfKnot diagramsArcPlaced arcPlacedKnotSides K
  have hred := reducesPairs_isArcPlaced (M := M)
    (@fun _ _ _ _ _ h hz _ _ hχ hO _ _ hlt ht ht' hin hG =>
      exists_fingerChart h hz hχ hO hlt ht ht' hin hG)
    (fun D Z hZ hl hu hk m _ _ hu' hv' huv hum hvm =>
      exists_stabilisation_splitsPair D Z hZ hl hu hk m hu' hv' huv hum hvm) L
  let InClass : ∀ E : PointedDiagram, Set E.Surface → Prop :=
    fun E Z => ∃ U e, IsArcPlaced E Z (L.toCircle 0) U e
  suffices ∀ (m : ℕ) (E : PointedDiagram) (x : Finset E.Surface), InClass E x → IsRigid E x →
      E.k = m + 1 → ReachesSingleTop ⟨E, (x : Set E.Surface)⟩ by
    refine this n D _ ?_ (Diag.isRigid_of_isKnotDiagramOf_sphere K D z hK) hk
    rw [Set.Finite.coe_toFinset]
    exact hclass.of_isKnotDiagramOf D z hK
  intro m
  induction m with
  | zero =>
    intro E x hc hE hkE
    refine ⟨⟨D', (Set.finite_range z').toFinset⟩, ?_, classesJoin_of_isKnotDiagramOf K hK', htop⟩
    rw [Set.Finite.coe_toFinset]
    exact hclass.joined E x hc hE hkE D' z' hk' hK' hD'
  | succ m ih =>
    intro E x hc hE hkE
    obtain ⟨F, y, q, χ, O, h, hq, hy, hcF, hkF, hchain⟩ := hred E x hc hE (by omega)
    obtain ⟨y', hy', hS⟩ := exists_isRigid_of_moves hE hchain
    obtain ⟨G, hG, hrest⟩ := ReachesSingleTop.stabilised hy hq h hy' hS
      (ih F y hcF (hS.of_stabilised h hq hy') (by omega))
    exact ⟨G, hchain.trans hG, hrest⟩

/-- **A property kept by moves** holds on the torus diagram once it holds on the rigid diagrams
with one generator of greatest level. -/
theorem holds_torusDiagram_of_hasSingleTop {Form : MarkedDiagram → Prop}
    (hmove : IsKeptByRigidMoves fun P _ => Form P)
    (hone : ∀ P : MarkedDiagram, IsRigid P.1 P.2 → ClassesJoin P.1 P.2 → HasSingleTop P.1 P.2 →
      Form P)
    (K : Knot.Link (𝓡 3) ThreeSphere 1) (D' : PointedDiagram) (z' : Fin D'.k → D'.Surface)
    (hk' : D'.k = 1) (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K)
    (hD' : D'.IsAdmissible) (htop : HasSingleTop D' (Set.finite_range z').toFinset) {m : ℕ}
    {G₀ : _root_.Grid.Diagram (m + 1)} (hG : G₀.Presents K) :
    Form ⟨Grid.torusDiagram G₀.transpose (Nat.succ_ne_zero m),
      Grid.blackPoints G₀.transpose⟩ := by
  have hK := Grid.isKnotDiagramOf_torusDiagram (Nat.succ_ne_zero m) hG
  rw [← Grid.finite_range_squareCentre_toFinset]
  obtain ⟨P, hP, hj, htopP⟩ :=
    exists_hasSingleTop_of_isKnotDiagramOf K D' z' hk' hK' hD' htop _ _ hK rfl
  obtain ⟨y, hy, hPR, heq⟩ :=
    exists_rigid_of_moves hmove (Diag.isRigid_of_isKnotDiagramOf_sphere K _ _ hK) hP
  obtain rfl : y = P.2 := Finset.coe_injective hy
  exact (heq 0).2 (hone P hPR hj htopP)

end FarFloer.Signs

end
