/-
Lemmas only: a property kept by moves and doubled at finger models spreads over the diagrams of a
knot.
-/
import Canon.Lemmas.FloerApplications.Signs.Levels.StraightFinger
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfMoves
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison

/-!
# Properties of knot diagrams carried by moves

A property `Form P n` of marked diagrams stands for the statement: the complex of `P`, over whatever
coefficients, is that of the knot tensored with `n` copies of `V`.  It is only assumed to pass
between rigid diagrams along one move and to go up by one from a nice diagram to a finger model
over it.  Then it passes from one doubly pointed diagram of a knot in the three-sphere, with
exponent zero, to every diagram of the knot with `n + 1` pairs of basepoints, with exponent `n`.
No complex and no grading enters, so the coefficients may be the integers or any field.

## Main results

* `FarFloer.Signs.exists_rigid_of_moves`: the property along chains of moves.
* `FarFloer.Signs.form_of_isKnotDiagramOf`: the property on every diagram of the knot.
* `FarFloer.Signs.form_torusDiagram`: the property on the torus diagram of a presentation.
-/

open Set Function Relation HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {Form : MarkedDiagram → ℕ → Prop}

/-- The property passes between rigid diagrams one move apart, in both directions. -/
def IsKeptByRigidMoves (Form : MarkedDiagram → ℕ → Prop) : Prop :=
  ∀ P Q : MarkedDiagram, IsRigid P.1 P.2 → IsRigid Q.1 Q.2 →
    PointedDiagram.IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) →
      ∀ n, Form P n ↔ Form Q n

open Classical in
/-- The property goes up by one at a finger model over a nice diagram whose two circles cross as
the axes of holomorphic coordinates. -/
def IsDoubledByFingers (Form : MarkedDiagram → ℕ → Prop) : Prop :=
  ∀ (G : MarkedDiagram) (P : PairData G.1) (H V L : Set G.1.Surface) (j : Fin G.1.k)
    (x₀ y₀ zn q : G.1.Surface),
    P.IsFingerModel H V L j x₀ y₀ → P.IsFingerMarking H V L G.2 zn q →
    (∀ t : G.1.Generator, ∀ E ∈ ({H, V} : Set (Set G.1.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace G.1.Surface G.1.d), x₀))
        (appendPoint ((t : SymmetricProductSpace G.1.Surface G.1.d), y₀)) (E.indicator 1)) →
    2 ≤ G.1.d → IsNiceForW G.1 → IsNiceForW P.addPair →
    HasStraightCrossings (range P.a) (range P.b) →
    IsRigid G.1 G.2 → ClassesJoin G.1 G.2 → IsRigid P.addPair (insert zn G.2) →
      ∀ n, Form G n → Form ⟨P.addPair, insert zn G.2⟩ (n + 1)

/-- **Along a chain of moves from a rigid diagram** the property is kept. -/
theorem exists_rigid_of_moves (hmove : IsKeptByRigidMoves Form) {D : PointedDiagram}
    {z : Finset D.Surface} (hD : IsRigid D z) {Q : Σ E : PointedDiagram, Set E.Surface}
    (h : ReflTransGen MoveStep ⟨D, (z : Set D.Surface)⟩ Q) :
    ∃ z' : Finset Q.1.Surface, (z' : Set Q.1.Surface) = Q.2 ∧ IsRigid Q.1 z' ∧
      ∀ n, Form ⟨D, z⟩ n ↔ Form ⟨Q.1, z'⟩ n := by
  induction h with
  | refl => exact ⟨z, rfl, hD, fun _ => Iff.rfl⟩
  | @tail Q R _ hstep ih =>
    obtain ⟨y, hy, hQ, heq⟩ := ih
    have hfin : R.2.Finite := finite_of_isMove hstep (hy ▸ y.finite_toSet)
    have hm : PointedDiagram.IsMove Q.1 (y : Set Q.1.Surface) R.1
        (hfin.toFinset : Set R.1.Surface) := by
      rw [hy, hfin.coe_toFinset]
      exact hstep
    have hR := hQ.of_isMove hm
    exact ⟨hfin.toFinset, hfin.coe_toFinset, hR, fun n =>
      (heq n).trans (hmove ⟨Q.1, y⟩ ⟨R.1, hfin.toFinset⟩ hQ hR hm n)⟩

/-- Moves join the diagram to a rigid nice one with at least two circles in each family and with
the property at `n`. -/
def ReachesForm (Form : MarkedDiagram → ℕ → Prop) (P : Σ E : PointedDiagram, Set E.Surface)
    (n : ℕ) : Prop :=
  ∃ G : MarkedDiagram, ReflTransGen MoveStep P ⟨G.1, (G.2 : Set G.1.Surface)⟩ ∧
    2 ≤ G.1.d ∧ ClassesJoin G.1 G.2 ∧ IsNiceForW G.1 ∧ Form G n

/-- **A free stabilisation of a nice diagram** is joined by moves to a nice finger model, on which
the property has gone up by one. -/
theorem exists_finger_of_nice (hdouble : IsDoubledByFingers Form) {n : ℕ} (G : MarkedDiagram)
    (hrigid : IsRigid G.1 G.2) (hd2 : 2 ≤ G.1.d) (hjoin : ClassesJoin G.1 G.2)
    (hn : IsNiceForW G.1) (hform : Form G n) {q : G.1.Surface} (hq : q ∈ G.2)
    {ψ : ℂ → G.1.Surface} {O : Set ℂ} (g : IsFreeDisc G.1 (G.2 : Set G.1.Surface) q ψ O) :
    ∃ F : MarkedDiagram,
      ReflTransGen MoveStep ⟨g.stabilised, newPoints ψ (G.2 : Set G.1.Surface) q⟩
        ⟨F.1, (F.2 : Set F.1.Surface)⟩ ∧
      2 ≤ F.1.d ∧ ClassesJoin F.1 F.2 ∧ IsNiceForW F.1 ∧
      (IsRigid F.1 F.2 → Form F (n + 1)) := by
  classical
  obtain ⟨D, z⟩ := G
  have hoff : ∀ r ∈ z, r ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper :=
    fun r hr => notMem_circleSet_of_vanishesOnPeriodic hrigid.vanishes hr
  have hwq : q ∉ range D.w := fun hw => g.notMem (Metric.mem_closedBall_self zero_le_two)
    (Or.inl (Or.inr (g.centre.symm ▸ hw)))
  obtain ⟨φ₀, C, j, hsided₀, h₀⟩ := exists_isSidedFinger D hn (R := (z : Set D.Surface))
    z.finite_toSet (q := q) (hoff q hq) hwq
    (disjoint_left.2 fun r hr hu => hoff r hr.1 (Or.inr hu))
  obtain ⟨φ, hsided, h1, hcross⟩ := exists_straight_sidedFinger hsided₀
  rw [h₀] at h1
  obtain ⟨x₀, y₀, hmod, hbigon⟩ := hsided.exists_isFingerModel
  have hfn := hsided.isNiceForW_stabilised hn
  have hmark := hsided.isFingerMarking hoff hq h1
  have hset : ((insert (φ (-1)) z : Finset D.Surface) : Set D.Surface) =
      hsided.isStraightFinger.isFingerDisc.points := by
    rw [IsFingerDisc.points, Finset.coe_insert, h1, pair_comm, insert_union, singleton_union,
      insert_sdiff_self_of_mem (Finset.mem_coe.2 hq)]
  have hins : insert q ((z : Set D.Surface) \ {q}) = z :=
    insert_sdiff_self_of_mem (Finset.mem_coe.2 hq)
  have hR : Disjoint ((z : Set D.Surface) \ {q})
      ((⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) :=
    disjoint_left.2 fun r hr hc => hoff r hr.1 hc
  have hchain : ∀ {Z : Set D.Surface} (g : IsFreeDisc D Z q ψ O),
      Z = insert q ((z : Set D.Surface) \ {q}) →
      ReflTransGen MoveStep ⟨g.stabilised, newPoints ψ Z q⟩
        ⟨hsided.isStraightFinger.isFingerDisc.stabilised,
          hsided.isStraightFinger.isFingerDisc.points⟩ := by
    rintro Z g rfl
    exact hsided.isStraightFinger.reflTransGen_free hR h1 g
  refine ⟨⟨hsided.isStraightFinger.isFingerDisc.stabilised, insert (φ (-1)) z⟩, ?_,
    hd2.trans (Nat.le_succ _), hmod.classesJoin hmark hjoin, hfn, fun hF =>
      hdouble ⟨D, z⟩ _ _ _ _ j x₀ y₀ _ q hmod hmark hbigon hd2 hn hfn hcross hrigid hjoin hF n
        hform⟩
  rw [hset]
  exact hchain g hins.symm

/-- **One pair of basepoints more.** -/
theorem ReachesForm.stabilised (hmove : IsKeptByRigidMoves Form)
    (hdouble : IsDoubledByFingers Form) {n : ℕ} {D : PointedDiagram} {z : Finset D.Surface}
    {p : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ} (hz : IsFurtherPoints D z) (hp : p ∈ z)
    (h : IsFreeDisc D (z : Set D.Surface) p ψ O) {z' : Finset D.Surface}
    (hz' : (z' : Set D.Surface) = newPoints ψ (z : Set D.Surface) p)
    (hR : IsRigid h.stabilised z') (hD : ReachesForm Form ⟨D, (z : Set D.Surface)⟩ n) :
    ReachesForm Form ⟨h.stabilised, newPoints ψ (z : Set D.Surface) p⟩ (n + 1) := by
  obtain ⟨G, hG, hdG, hjG, hnG, hform⟩ := hD
  obtain ⟨y, hy, hGR, -⟩ := exists_rigid_of_moves hmove (hR.of_stabilised h hp hz') hG
  obtain rfl : y = G.2 := Finset.coe_injective hy
  obtain ⟨hfur, q, hq, hjoin⟩ := exists_stabilisationsJoined_of_moves hz hG hp
  obtain ⟨χ, O', hχ, -⟩ := hfur.exists_disc hq Filter.univ_mem
  obtain ⟨F, hF, hdF, hjF, hnF, hd⟩ :=
    exists_finger_of_nice hdouble G hGR hdG hjG hnG hform hq hχ
  have hchain := (hjoin h hχ).trans hF
  rw [← hz'] at hchain
  obtain ⟨y', hy', hFR, -⟩ := exists_rigid_of_moves hmove hR hchain
  obtain rfl : y' = F.2 := Finset.coe_injective hy'
  exact ⟨F, hz' ▸ hchain, hdF, hjF, hnF, hd hFR⟩

/-- **The induction on the pairs of basepoints.** -/
theorem reachesForm_of_reduction (hmove : IsKeptByRigidMoves Form)
    (hdouble : IsDoubledByFingers Form)
    {InClass : ∀ D : PointedDiagram, Set D.Surface → Prop} (hred : ReducesPairs InClass)
    (hbase : ∀ (D : PointedDiagram) (z : Finset D.Surface), InClass D z → IsRigid D z →
      D.k = 1 → ReachesForm Form ⟨D, (z : Set D.Surface)⟩ 0) :
    ∀ (n : ℕ) (D : PointedDiagram) (z : Finset D.Surface), InClass D z → IsRigid D z →
      D.k = n + 1 → ReachesForm Form ⟨D, (z : Set D.Surface)⟩ n := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro D z hc hD hk
    obtain ⟨E, y, q, χ, O, h, hq, hy, hcE, hkE, hchain⟩ := hred D z hc hD (by omega)
    obtain ⟨y', hy', hS, -⟩ := exists_rigid_of_moves hmove hD hchain
    obtain ⟨G, hG, hrest⟩ := ReachesForm.stabilised hmove hdouble hy hq h hy' hS
      (ih E y hcE (hS.of_stabilised h hq hy') (by omega))
    exact ⟨G, hchain.trans hG, hrest⟩

/-- **Every diagram of the knot.**  From one doubly pointed diagram with exponent zero the
property passes to every diagram of the knot with `n + 1` pairs of basepoints, with exponent
`n`. -/
theorem form_of_isKnotDiagramOf (hmove : IsKeptByRigidMoves Form)
    (hdouble : IsDoubledByFingers Form) (K : Knot.Link (𝓡 3) ThreeSphere 1)
    (D' : PointedDiagram) (z' : Fin D'.k → D'.Surface) (hk' : D'.k = 1)
    (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K) (hD' : D'.IsAdmissible)
    (hform : Form ⟨D', (Set.finite_range z').toFinset⟩ 0)
    (D : PointedDiagram) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) {n : ℕ} (hk : D.k = n + 1) :
    Form ⟨D, (Set.finite_range z).toFinset⟩ n := by
  have : ConnectedSpace ThreeSphere :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨M, L, hM, hclass⟩ := exists_isClassOfKnot diagramsArcPlaced arcPlacedKnotSides K
  have hred := reducesPairs_isArcPlaced (M := M)
    (@fun _ _ _ _ _ h hz _ _ hχ hO _ _ hlt ht ht' hin hG =>
      exists_fingerChart h hz hχ hO hlt ht ht' hin hG)
    (fun D Z hZ hl hu hk m _ _ hu' hv' huv hum hvm =>
      exists_stabilisation_splitsPair D Z hZ hl hu hk m hu' hv' huv hum hvm) L
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K D z hK
  obtain ⟨G, y, hkG, hgG, hKG, hAG, -, hnG⟩ :=
    exists_niceKnotDiagramOf (Manifold.sphereOrientation 3) K
  have hRG := Diag.isRigid_of_isKnotDiagramOf_sphere K G y hKG
  have hformG : Form ⟨G, (Set.finite_range y).toFinset⟩ 0 := by
    have hjoined : ReflTransGen MoveStep
        ⟨G, ((Set.finite_range y).toFinset : Set G.Surface)⟩ ⟨D', range z'⟩ := by
      rw [Set.Finite.coe_toFinset]
      exact moves_of_areJoined (knotsConnected_proved K G D' y z' hkG hk' hKG hK' hAG hD')
    obtain ⟨y', hy', -, heq⟩ := exists_rigid_of_moves hmove hRG hjoined
    obtain rfl : y' = (Set.finite_range z').toFinset :=
      Finset.coe_injective (hy'.trans (Set.Finite.coe_toFinset _).symm)
    exact (heq 0).2 hform
  have hbase : ∀ (E : PointedDiagram) (x : Finset E.Surface),
      (∃ U e, IsArcPlaced E (x : Set E.Surface) (L.toCircle 0) U e) → IsRigid E x → E.k = 1 →
        ReachesForm Form ⟨E, (x : Set E.Surface)⟩ 0 := fun E x hc hE hkE =>
    ⟨⟨G, (Set.finite_range y).toFinset⟩,
      by rw [Set.Finite.coe_toFinset]; exact hclass.joined E x hc hE hkE G y hkG hKG hAG,
      by have := G.d_add_one; change 2 ≤ G.d; omega, classesJoin_of_isKnotDiagramOf K hKG, hnG,
      hformG⟩
  have hc : ∃ U e, IsArcPlaced D (((Set.finite_range z).toFinset : Finset D.Surface) :
      Set D.Surface) (L.toCircle 0) U e := by
    rw [Set.Finite.coe_toFinset]
    exact hclass.of_isKnotDiagramOf D z hK
  obtain ⟨F, hF, -, -, -, hformF⟩ := reachesForm_of_reduction hmove hdouble hred hbase n D _ hc hR
    hk
  obtain ⟨y', hy', -, heq⟩ := exists_rigid_of_moves hmove hR hF
  obtain rfl : y' = F.2 := Finset.coe_injective hy'
  exact (heq n).2 hformF

/-- **The torus diagram of a presentation.**  The torus diagram of the transpose of a presentation
of the knot, with the centres of the `X`s as further points, has the property with exponent one
less than the grid number. -/
theorem form_torusDiagram (hmove : IsKeptByRigidMoves Form) (hdouble : IsDoubledByFingers Form)
    (K : Knot.Link (𝓡 3) ThreeSphere 1) (D' : PointedDiagram) (z' : Fin D'.k → D'.Surface)
    (hk' : D'.k = 1) (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K)
    (hD' : D'.IsAdmissible) (hform : Form ⟨D', (Set.finite_range z').toFinset⟩ 0)
    {m : ℕ} {G₀ : _root_.Grid.Diagram (m + 1)} (hG : G₀.Presents K) :
    Form ⟨Grid.torusDiagram G₀.transpose (Nat.succ_ne_zero m),
      Grid.blackPoints G₀.transpose⟩ m := by
  rw [← Grid.finite_range_squareCentre_toFinset]
  exact form_of_isKnotDiagramOf hmove hdouble K D' z' hk' hK' hD' hform _ _
    (Grid.isKnotDiagramOf_torusDiagram (Nat.succ_ne_zero m) hG) rfl

end FarFloer.Signs

end
