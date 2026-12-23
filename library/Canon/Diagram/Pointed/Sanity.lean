/-
Tests for diagrams of links with a marked point on a chosen component.
-/
import Canon.Diagram.Pointed
import Canon.Diagram.Presents.Sanity
import Canon.Knot.LinkingNumber.Sanity
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.Pointed
import Canon.Lemmas.Knot.SplitExamples

namespace Diagram.PointedSanity

open scoped Manifold ContDiff

open Diagram Example

/-- Example. The trivial knot diagram, marked on its only arc, the loop, is a diagram of the
unknot of the 3-sphere with the marked point on the knot. -/
theorem isPointedDiagramOfSphere_unknot :
    ∀ (o : (unlink 1).Orientation) (l : Fin (unlink 1).loops),
      (unlink 1).IsPointedDiagramOfSphere o (Sum.inr l) Knot.unknot.toSphere 0 :=
  fun o _ => (PD.PresentsSanity.isDiagramOfSphere_unknot o).isPointedDiagramOfSphere_of_knot _

/-- Example. Every arc of the standard diagram of the left-handed trefoil lies on the trefoil:
marked at any of its arcs, the diagram is a diagram of the left-handed trefoil of the 3-sphere
with the marked point on the knot. -/
theorem isPointedDiagramOfSphere_leftTrefoil :
    ∀ p : (trefoilCode true).Edge,
      (trefoilCode true).IsPointedDiagramOfSphere (trefoilCodeOrientation true) p
        Knot.leftTrefoil.toSphere 0 :=
  fun p => PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere.isPointedDiagramOfSphere_of_knot p

/-- Example. In the diagram without crossings of the trivial link with `n` components, every
loop is an arc of every component of the link: a code does not tell its loops apart. -/
theorem isPointedDiagramOfSphere_unlink :
    ∀ (n : ℕ) (o : (unlink n).Orientation) (l : Fin (unlink n).loops) (i : Fin n),
      (unlink n).IsPointedDiagramOfSphere o (Sum.inr l) (Knot.unlink n).toSphere i := by
  intro n o l i
  have h : (unlink n).IsDiagramOfSphere o (Knot.unlink n).toSphere :=
    (PD.PresentsSanity.isDiagramOfSphere_unlink_iff n o _).2 (Knot.Link.IsotopicB.refl _)
  obtain ⟨p, hp⟩ := h.exists_isPointedDiagramOfSphere i
  rcases p with q | l'
  · induction q using Quotient.ind with
    | _ d => exact d.1.elim0
  · exact hp.inr_of_inr

/-- Values. The left trefoil with a far round circle is a link whose two components are told
apart by their knot types.  For its diagram, the standard diagram of the trefoil with one more
loop, the marked arcs are known completely: an arc lies on the component `i` exactly when it
joins two crossings and `i = 0` is the trefoil, or it is the loop and `i = 1` is the circle.  In
particular the loop does not lie on the trefoil and no arc of the trefoil lies on the circle. -/
theorem isPointedDiagramOfSphere_trefoilWithCircle_iff :
    ∃ o' : (trefoilCode true).addLoop.Orientation,
      (trefoilCode true).addLoop.IsDiagramOfSphere o' Knot.trefoilWithCircle.toSphere ∧
        ∀ (p : (trefoilCode true).addLoop.Edge) (i : Fin 2),
          (trefoilCode true).addLoop.IsPointedDiagramOfSphere o' p
              Knot.trefoilWithCircle.toSphere i ↔
            ((∃ d, p = (trefoilCode true).addLoop.edgeOf d) ∧ i = 0) ∨
              ((∃ l, p = Sum.inr l) ∧ i = 1) := by
  obtain ⟨o', ho⟩ := PD.exists_isDiagramOfSphere_trefoilWithCircle
  exact ⟨o', ho, PD.isPointedDiagramOfSphere_trefoilWithCircle_iff ho⟩

/-- Non-example. The trivial knot diagram, marked on its loop, is not a diagram of the
left-handed trefoil with a marked point. -/
theorem not_isPointedDiagramOfSphere_unlink_one_leftTrefoil :
    ∀ (o : (unlink 1).Orientation) (l : Fin (unlink 1).loops),
      ¬ (unlink 1).IsPointedDiagramOfSphere o (Sum.inr l) Knot.leftTrefoil.toSphere 0 :=
  fun o _ h =>
    (PD.PresentsSanity.not_isDiagramOfSphere_unlink_one_leftTrefoil o).1 h.isDiagramOfSphere

/-- Non-example. The standard diagram of the left-handed trefoil, marked at any of its arcs, is
not a diagram of the unknot with a marked point: the code has to draw the link. -/
theorem not_isPointedDiagramOfSphere_trefoilCode_unknot :
    ∀ p : (trefoilCode true).Edge,
      ¬ (trefoilCode true).IsPointedDiagramOfSphere (trefoilCodeOrientation true) p
        Knot.unknot.toSphere 0 :=
  fun _ h => PD.not_isDiagramOfSphere_trefoilCode_unknot h.isDiagramOfSphere

/-- Property. Forgetting the marked arc, a diagram of a link with a marked point is a diagram of
the link. -/
theorem isDiagramOfSphere_of_isPointedDiagramOfSphere :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (p : P.Edge)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (i : Fin k),
      P.IsPointedDiagramOfSphere o p K i → P.IsDiagramOfSphere o K :=
  fun _ _ _ _ _ _ h => h.isDiagramOfSphere

/-- Property. For a knot the marked point is no condition: every arc of every diagram of a knot
lies on the knot, so the diagrams of a knot with a marked arc are its diagrams, each with any of
its arcs. -/
theorem isPointedDiagramOfSphere_knot_iff :
    ∀ (P : PD) (o : P.Orientation) (p : P.Edge)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      P.IsPointedDiagramOfSphere o p K 0 ↔ P.IsDiagramOfSphere o K :=
  fun _ _ p _ => ⟨fun h => h.isDiagramOfSphere, fun h => h.isPointedDiagramOfSphere_of_knot p⟩

/-- Property. Every component of a link carries an arc of every diagram of the link. -/
theorem exists_isPointedDiagramOfSphere :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      P.IsDiagramOfSphere o K → ∀ i : Fin k, ∃ p, P.IsPointedDiagramOfSphere o p K i :=
  fun _ _ _ _ h i => h.exists_isPointedDiagramOfSphere i

/-- Property. The relation depends on the link only through its isotopy class, labels of the
components kept. -/
theorem isPointedDiagramOfSphere_of_isotopic :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (p : P.Edge)
      (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (i : Fin k),
      P.IsPointedDiagramOfSphere o p K i → K.IsotopicB K' →
        P.IsPointedDiagramOfSphere o p K' i :=
  fun _ _ _ _ _ _ _ h hK => h.of_isotopic hK

/-- Property. The marked point may slide along its component through the crossings: two arcs
that end at darts of one component of the code lie on the same component of the link. -/
theorem isPointedDiagramOfSphere_of_componentOf_eq :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (d d' : P.Dart)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (i : Fin k),
      P.IsPointedDiagramOfSphere o (P.edgeOf d) K i → P.componentOf d = P.componentOf d' →
        P.IsPointedDiagramOfSphere o (P.edgeOf d') K i :=
  fun _ _ _ _ _ _ _ h hd => h.of_componentOf_eq hd

/-- Property. A component of a link that carries a loop of one of its diagrams is unknotted. -/
theorem component_isotopic_unknot_of_isPointedDiagramOfSphere :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (l : Fin P.loops)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (i : Fin k),
      P.IsPointedDiagramOfSphere o (Sum.inr l) K i →
        (K.component i).IsotopicB Knot.unknot.toSphere :=
  fun _ _ _ _ _ _ h => h.component_isotopic_unknot

/-- Property. A component of a link that carries a loop of one of its diagrams has linking number
zero with every other component: its curve crosses neither itself nor another curve. -/
theorem sphereLinkingNumber_eq_zero_of_isPointedDiagramOfSphere :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (l : Fin P.loops)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (i j : Fin k),
      P.IsPointedDiagramOfSphere o (Sum.inr l) K i → K.sphereLinkingNumber i j = 0 := by
  rintro k P o l K i j ⟨L, D, comp, par, hK, hproj, -, -, h⟩
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hK]
  rcases eq_or_ne i j with rfl | hij
  · exact L.linkingNumber_self i
  · refine Knot.LinkingNumberSanity.linkingNumber_eq_zero_of_crossings_inter_eq_empty hproj hij
      (Set.eq_empty_of_forall_notMem ?_)
    rintro _ ⟨hx, ⟨t, rfl⟩, -⟩
    exact h l rfl t hx

/-- Values. In the diagram of the Hopf link with a far round circle, the standard diagram of the
Hopf link with one more loop, the loop lies on the circle and on neither curve of the Hopf link:
these do not cross themselves, but they cross each other. -/
theorem isPointedDiagramOfSphere_hopfWithCircle_iff :
    ∃ o' : hopf.addLoop.Orientation,
      hopf.addLoop.IsDiagramOfSphere o' Knot.hopfWithCircle.toSphere ∧
        ∀ (l : Fin hopf.addLoop.loops) (i : Fin 3),
          hopf.addLoop.IsPointedDiagramOfSphere o' (Sum.inr l) Knot.hopfWithCircle.toSphere i ↔
            i = 2 := by
  have hsub := Knot.hopfWithCircle_sublink
  obtain ⟨o', ho⟩ := Skein.KauffmanSphere.isDiagramOf_addLoop (K := Knot.hopfWithCircle)
    (K₀ := Knot.hopfLink) (q := !₂[10, 0, 0]) (r := 1)
    (fun i t => congrArg (fun L => L i t) hsub.symm) PD.isDiagramOf_hopfCode_hopfLink one_pos
    (fun t => by
      show Knot.xyCircle 10 t = _
      ext j
      fin_cases j <;> simp [Knot.xyCircle])
    (fun i t => by
      have h : Knot.hopfLink i t 0 ≤ 2 := by
        fin_cases i <;> simp [Knot.hopfLink_apply, Knot.hopfCurve] <;>
          linarith [Real.cos_le_one t]
      have h0 : (!₂[10, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 = 10 := rfl
      rw [h0]
      nlinarith [sq_nonneg (Knot.hopfLink i t 1 - (!₂[10, 0, 0] : EuclideanSpace ℝ (Fin 3)) 1)])
  have hlk : ∀ i j : Fin 2, i ≠ j →
      Knot.hopfWithCircle.toSphere.sphereLinkingNumber i.castSucc j.castSucc ≠ 0 := by
    intro i j hij h
    rw [Knot.Link.sphereLinkingNumber_toSphere] at h
    have h' := Knot.hopfWithCircle.linkingNumber_sublink (Fin.castLEEmb (by norm_num : 2 ≤ 3)) i j
    rw [hsub, Knot.Link.linkingNumber_hopfLink hij] at h'
    exact absurd (h'.trans h) (by norm_num)
  have hne : ∀ l i, hopf.addLoop.IsPointedDiagramOfSphere o' (Sum.inr l)
      Knot.hopfWithCircle.toSphere i → i = 2 := fun l i h => by
    have h' := fun j => sphereLinkingNumber_eq_zero_of_isPointedDiagramOfSphere _ _ _ l _ i j h
    fin_cases i
    · exact absurd (h' 1) (hlk 0 1 (by decide))
    · exact absurd (h' 0) (hlk 1 0 (by decide))
    · rfl
  refine ⟨o', ho.toSphere, fun l i => ⟨hne l i, ?_⟩⟩
  rintro rfl
  obtain ⟨L, D, comp, par, hK, hproj, hm⟩ := ho.toSphere.exists_isMarking
  obtain ⟨⟨j, hj⟩⟩ := (Nat.card_pos_iff.1 (l.pos.trans_eq hm.loops_eq)).1
  have h : hopf.addLoop.IsPointedDiagramOfSphere o' (Sum.inr l) Knot.hopfWithCircle.toSphere j :=
    ⟨L, D, comp, par, hK, hproj, hm, fun d hd => absurd hd Sum.inl_ne_inr, fun _ _ => hj⟩
  rwa [← hne l j h]

end Diagram.PointedSanity
