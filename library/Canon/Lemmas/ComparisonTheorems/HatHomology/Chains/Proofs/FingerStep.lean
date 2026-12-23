/-
Lemmas only: a free stabilisation of a nice marked diagram is joined to a nice finger model.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Proofs.NiceAdmissible
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Vanishing
import Canon.Lemmas.FloerApplications.Signs.Levels.StraightFinger
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerClosures
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfMoves

/-!
# One more pair of basepoints on a nice diagram

A property `Form P n` of marked diagrams stands for the statement: the groups of `P` are `2 ^ n`
copies of those of a doubly pointed diagram of the same knot.  It is only assumed to pass between
filtered admissible diagrams along one move and to go up by one from a nice diagram to a finger
model over it.  In a connected sum of copies of `S² × S¹` the diagrams have periodic domains, so
they need not be rigid as those of the three-sphere are.

## Main definitions

* `ComparisonTheorems.HatHomology.IsKeptByMoves`: the property passes along moves.
* `ComparisonTheorems.HatHomology.IsDoubledByFingers`: it goes up by one at finger models.

## Main results

* `ComparisonTheorems.HatHomology.exists_finger_of_nice`: the finger model of a free stabilisation.
-/

open Set Function Relation HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- The property passes between filtered admissible diagrams one move apart that have as many
further points as basepoints. -/
def IsKeptByMoves (Form : MarkedDiagram → ℕ → Prop) : Prop :=
  ∀ P Q : MarkedDiagram, P.2.card = P.1.k → IsFiltered P → IsFiltered Q →
    PointedDiagram.IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) →
      ∀ n, Form P n ↔ Form Q n

open Classical in
/-- The property goes up by one at a finger model over a nice diagram with as many further points as
basepoints, whose two new circles cross as the axes of holomorphic coordinates and whose two bigons
lie in one chart and meet only at their corners. -/
def IsDoubledByFingers (Form : MarkedDiagram → ℕ → Prop) : Prop :=
  ∀ (G : MarkedDiagram) (P : PairData G.1) (H V L : Set G.1.Surface) (j : Fin G.1.k)
    (x₀ y₀ zn q : G.1.Surface),
    P.IsFingerModel H V L j x₀ y₀ → P.IsFingerMarking H V L G.2 zn q →
    (∀ t : G.1.Generator, ∀ E ∈ ({H, V} : Set (Set G.1.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace G.1.Surface G.1.d), x₀))
        (appendPoint ((t : SymmetricProductSpace G.1.Surface G.1.d), y₀)) (E.indicator 1)) →
    (∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω G.1.Surface, closure H ∪ closure V ⊆ χ.source) →
    closure H ∩ closure V ⊆ range P.a ∩ range P.b →
    2 ≤ G.1.d → IsNiceForW G.1 → IsNiceForW P.addPair →
    FarFloer.Signs.HasStraightCrossings (range P.a) (range P.b) → G.2.card = G.1.k →
    IsFiltered G → IsFiltered ⟨P.addPair, insert zn G.2⟩ →
      ∀ n, Form G n → Form ⟨P.addPair, insert zn G.2⟩ (n + 1)

/-- **A free stabilisation of a nice diagram** is joined by moves to a nice finger model, on which
the property has gone up by one. -/
theorem exists_finger_of_nice {Form : MarkedDiagram → ℕ → Prop}
    (hdouble : IsDoubledByFingers Form) {n : ℕ} (G : MarkedDiagram) (hcard : G.2.card = G.1.k)
    (hv : G.1.VanishesOnPeriodic G.2) (hd2 : 2 ≤ G.1.d) (hn : IsNiceForW G.1)
    (hform : Form G n) {q : G.1.Surface} (hq : q ∈ G.2) {ψ : ℂ → G.1.Surface} {O : Set ℂ}
    (g : IsFreeDisc G.1 (G.2 : Set G.1.Surface) q ψ O) :
    ∃ F : MarkedDiagram,
      ReflTransGen MoveStep ⟨g.stabilised, newPoints ψ (G.2 : Set G.1.Surface) q⟩
        ⟨F.1, (F.2 : Set F.1.Surface)⟩ ∧
      2 ≤ F.1.d ∧ IsNiceForW F.1 ∧ F.1.VanishesOnPeriodic F.2 ∧ Form F (n + 1) := by
  classical
  obtain ⟨D, z⟩ := G
  have hoff : ∀ r ∈ z, r ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper :=
    fun r hr => notMem_circleSet_of_vanishesOnPeriodic hv hr
  have hwq : q ∉ range D.w := fun hw => g.notMem (Metric.mem_closedBall_self zero_le_two)
    (Or.inl (Or.inr (g.centre.symm ▸ hw)))
  obtain ⟨φ₀, C, j, hsided₀, h₀⟩ := exists_isSidedFinger D hn (R := (z : Set D.Surface))
    z.finite_toSet (q := q) (hoff q hq) hwq
    (disjoint_left.2 fun r hr hu => hoff r hr.1 (Or.inr hu))
  obtain ⟨φ, hsided, h1, hcross⟩ := FarFloer.Signs.exists_straight_sidedFinger hsided₀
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
  have hfull := hchain g hins.symm
  rw [← hset] at hfull
  have hfin : (newPoints ψ (z : Set D.Surface) q).Finite :=
    ((finite_singleton _).insert _).union z.finite_toSet.sdiff
  have hvF : PointedDiagram.VanishesOnPeriodic
      hsided.isStraightFinger.isFingerDisc.stabilised (insert (φ (-1)) z) := by
    refine vanishesOnPeriodic_of_moveSteps (P := ⟨g.stabilised, hfin.toFinset⟩)
      (Q := ⟨hsided.isStraightFinger.isFingerDisc.stabilised, insert (φ (-1)) z⟩) ?_
      (vanishesOnPeriodic_stabilised g hq hfin.coe_toFinset hv)
    rw [hfin.coe_toFinset]
    exact hfull
  exact ⟨⟨hsided.isStraightFinger.isFingerDisc.stabilised, insert (φ (-1)) z⟩, hfull,
    hd2.trans (Nat.le_succ _), hfn, hvF,
    hdouble ⟨D, z⟩ _ _ _ _ j x₀ y₀ _ q hmod hmark hbigon
      hsided.isStraightFinger.isFingerDisc.exists_chart
      hsided.isStraightFinger.isFingerDisc.closure_inter_subset hd2 hn hfn hcross hcard
      ⟨isAdmissible_of_isNiceForW hn, hv⟩ ⟨isAdmissible_of_isNiceForW hfn, hvF⟩ n hform⟩

end ComparisonTheorems.HatHomology

end
