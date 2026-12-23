/-
First properties of the code of a plane diagram: number of crossings, writhe, mirror image, loops,
and diagrams of isotopic links.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Properties of the code of a plane diagram

Let the oriented code `(P, o)` be the code of the plane diagram `D`, in the sense of
`Diagram.PD.Presents`.

* `Diagram.PD.Presents.numCrossings_eq`: `P` has as many crossings as `D`.
* `Diagram.PD.Presents.writhe_eq`: the writhe of `(P, o)` is the writhe of `D`; more precisely the
  sign of a crossing of the code is the local writhe of `D` at the corresponding crossing
  (`Diagram.PD.IsMarking.localWrithe_eq`).
* `Diagram.PD.Presents.mirror`: the mirror code, with the same directions, is the code of the
  mirror diagram.
* `Diagram.PD.Presents.loops_le`: `P` has at most as many loops as `D` has components.
* `Diagram.PD.IsDiagramOf.of_isotopic`, `Diagram.PD.IsDiagramOfSphere.of_isotopic`: a diagram of a
  link is a diagram of every isotopic link; `Diagram.PD.IsDiagramOf.toSphere`: a diagram of a link
  in `ℝ³` is a diagram of its image in the 3-sphere.
* `Diagram.PD.exists_presents`: every plane diagram has a code;
  `Diagram.PD.Presents.exists_relabelling`: two codes of one plane diagram differ by a relabelling,
  which also carries the directions of the darts.
* `Diagram.PD.isDiagramOfSphere_toSphere_iff`: the diagrams of the image in the 3-sphere of a link
  in `ℝ³` are the diagrams of the link.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

namespace IsMarking

/-- The two darts of a strand through a crossing lie on the same component. -/
theorem comp_opp (h : P.IsMarking o D comp par) (d : P.Dart) : comp (P.opp d) = comp d :=
  (h.1 d).1

/-- The two darts of a strand through a crossing have the same parameter. -/
theorem par_opp (h : P.IsMarking o D comp par) (d : P.Dart) : par (P.opp d) = par d :=
  (h.1 d).2

/-- The two strands through a crossing of the code pass through the same point of the plane. -/
theorem apply_eq (h : P.IsMarking o D comp par) (c : P.Crossing) :
    D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) :=
  (h.2.1 c).1

/-- The two strands through a crossing of the code are different branches of the diagram. -/
theorem not_sameParam (h : P.IsMarking o D comp par) (c : P.Crossing) :
    ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)) :=
  (h.2.1 c).2

/-- The overcrossing strand of the code is the chosen branch of the diagram. -/
theorem oddOver_iff (h : P.IsMarking o D comp par) (c : P.Crossing) :
    P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1)) :=
  h.2.2.1 c

/-- The darts `0` and `1` at a crossing are directed alike exactly when the tangent vectors of
their branches form a positive pair. -/
theorem out_eq_iff (h : P.IsMarking o D comp par) (c : P.Crossing) :
    o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0))) (deriv (D (comp (c, 1))) (par (c, 1))) :=
  h.2.2.2.1 c

/-- The crossings of the code correspond bijectively to the crossings of the diagram. -/
theorem bijOn (h : P.IsMarking o D comp par) :
    Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings :=
  h.2.2.2.2.1

/-- The loops of the code are as many as the components of the diagram without crossings. -/
theorem loops_eq (h : P.IsMarking o D comp par) :
    P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} :=
  h.2.2.2.2.2.2

/-- A code has as many crossings as a plane diagram on which it is placed. -/
theorem numCrossings_eq (h : P.IsMarking o D comp par) : P.numCrossings = D.crossingNumber := by
  have hb := h.bijOn
  rw [PlaneDiagram.crossingNumber, ← hb.image_eq, hb.injOn.ncard_image,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The sign of a crossing of the code is the local writhe of the plane diagram at the
corresponding crossing. -/
theorem localWrithe_eq (h : P.IsMarking o D comp par) (c : P.Crossing) :
    D.localWrithe (D (comp (c, 0)) (par (c, 0))) = P.sign o c := by
  have heq := h.apply_eq c
  have hne := h.not_sameParam c
  have hdet := D.planeDet_deriv_ne_zero heq hne
  have hout := h.out_eq_iff c
  unfold PD.sign
  by_cases hodd : P.oddOver c = true
  · have ho : D.IsOver (comp (c, 1)) (par (c, 1)) := (h.oddOver_iff c).1 hodd
    have hne' : ¬ SameParam (comp (c, 1)) (comp (c, 0)) (par (c, 1)) (par (c, 0)) :=
      fun h' => hne h'.symm
    rw [heq, D.localWrithe_of_over heq.symm hne' ho, planeDet_swap, hodd]
    by_cases hpos : 0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
        (deriv (D (comp (c, 1))) (par (c, 1)))
    · rw [if_neg ((neg_nonpos.2 hpos.le).not_gt), hout.2 hpos]
      simp
    · have hneg : planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
          (deriv (D (comp (c, 1))) (par (c, 1))) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hdet
      have hb : o.out (c, 0) ≠ o.out (c, 1) := fun h' => hpos (hout.1 h')
      rw [if_pos (neg_pos.2 hneg)]
      simp [hb]
  · have hodd' : P.oddOver c = false := by simpa using hodd
    have hu : ¬ D.IsOver (comp (c, 1)) (par (c, 1)) := fun h' => hodd ((h.oddOver_iff c).2 h')
    have ho : D.IsOver (comp (c, 0)) (par (c, 0)) := (D.isOver_xor heq hne).2 hu
    rw [D.localWrithe_of_over heq hne ho, hodd']
    by_cases hpos : 0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
        (deriv (D (comp (c, 1))) (par (c, 1)))
    · rw [if_pos hpos, hout.2 hpos]
      simp
    · have hb : o.out (c, 0) ≠ o.out (c, 1) := fun h' => hpos (hout.1 h')
      rw [if_neg hpos]
      simp [hb]

/-- The writhe of a code is the writhe of a plane diagram on which it is placed. -/
theorem writhe_eq (h : P.IsMarking o D comp par) : P.writhe o = D.writhe := by
  have hb := h.bijOn
  rw [PlaneDiagram.writhe, PD.writhe, ← hb.image_eq, finsum_mem_image hb.injOn, finsum_mem_univ,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun c _ => (h.localWrithe_eq c).symm

/-- A placing of a code on a plane diagram places the mirror code, with the same directions, on
the mirror diagram. -/
theorem mirror (h : P.IsMarking o D comp par) :
    P.mirror.IsMarking ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ D.mirror comp par := by
  refine ⟨h.1, h.2.1, fun c => ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have heq := h.apply_eq c
  have hne := h.not_sameParam c
  have hodd := h.oddOver_iff c
  show (!P.oddOver c) = true ↔
    (∃ j t, D (comp (c, 1)) (par (c, 1)) = D j t ∧ ¬ SameParam (comp (c, 1)) j (par (c, 1)) t) ∧
      ¬ D.IsOver (comp (c, 1)) (par (c, 1))
  constructor
  · intro h1
    refine ⟨⟨comp (c, 0), par (c, 0), heq.symm, fun h' => hne h'.symm⟩, fun h2 => ?_⟩
    rw [hodd.2 h2] at h1
    simp at h1
  · rintro ⟨-, h2⟩
    have : P.oddOver c ≠ true := fun h' => h2 (hodd.1 h')
    simpa using this

end IsMarking

namespace Presents

/-- The code of a plane diagram has as many crossings as the diagram. -/
theorem numCrossings_eq (h : P.Presents o D) : P.numCrossings = D.crossingNumber := by
  obtain ⟨comp, par, hm⟩ := h
  exact hm.numCrossings_eq

/-- The writhe of the oriented code of a plane diagram is the writhe of the diagram. -/
theorem writhe_eq (h : P.Presents o D) : P.writhe o = D.writhe := by
  obtain ⟨comp, par, hm⟩ := h
  exact hm.writhe_eq

/-- The mirror code, with the same directions, is the code of the mirror diagram. -/
theorem mirror (h : P.Presents o D) :
    P.mirror.Presents ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ D.mirror := by
  obtain ⟨comp, par, hm⟩ := h
  exact ⟨comp, par, hm.mirror⟩

/-- The loops of the code of a plane diagram are as many as the components of the diagram that
pass through no crossing. -/
theorem loops_eq (h : P.Presents o D) :
    P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} := by
  obtain ⟨comp, par, hm⟩ := h
  exact hm.loops_eq

/-- The code of a plane diagram has at most as many loops as the diagram has components. -/
theorem loops_le (h : P.Presents o D) : P.loops ≤ k := by
  rw [h.loops_eq]
  have := Nat.card_le_card_of_injective (Subtype.val : {i : Fin k // ∀ t, D i t ∉ D.crossings} → Fin k)
    Subtype.val_injective
  simpa using this

end Presents

/-- A diagram of a link in `ℝ³` is a diagram of every link isotopic to it. -/
theorem IsDiagramOf.of_isotopic
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) (hL : L.IsotopicB L') : P.IsDiagramOf o L' := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D, h1, h2.of_isotopic hL⟩

/-- The code of the vertical projection of a link in `ℝ³` is a diagram of the link. -/
theorem Presents.isDiagramOf
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.Presents o D) (hL : D.IsProjectionOf L) : P.IsDiagramOf o L :=
  ⟨D, h, hL.isDiagramOf⟩

/-- A diagram of a link in `ℝ³` is a diagram of its image in the 3-sphere. -/
theorem IsDiagramOf.toSphere
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) : P.IsDiagramOfSphere o L.toSphere :=
  ⟨L, Knot.Link.IsotopicB.refl _, h⟩

/-- A diagram of a link in the 3-sphere is a diagram of every link isotopic to it. -/
theorem IsDiagramOfSphere.of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hK : K.IsotopicB K') : P.IsDiagramOfSphere o K' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, hK.symm.trans h1, h2⟩

/-- A code with a diagram in the 3-sphere has as many crossings as some plane diagram of a link
in `ℝ³` representing the link. -/
theorem IsDiagramOf.exists_crossingNumber_eq
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) : ∃ D : PlaneDiagram k, D.IsDiagramOf L ∧ D.crossingNumber = P.numCrossings := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D, h2, h1.numCrossings_eq.symm⟩

/-! ### Existence and uniqueness of the code -/

/-- Every plane diagram has a code. -/
theorem exists_presents (D : PlaneDiagram k) : ∃ (P : PD) (o : P.Orientation), P.Presents o D := by
  obtain ⟨P, o, comp, par, h⟩ := exists_marking D
  exact ⟨P, o, comp, par, h⟩

/-- Two oriented codes of one plane diagram differ by a relabelling of the crossings and a
rotation of the darts at each crossing, which carries the arcs, the overcrossings and the
directions of the darts of the first code to those of the second; and they have the same number
of loops. -/
theorem Presents.exists_relabelling {P' : PD} {o' : P'.Orientation} (h : P.Presents o D)
    (h' : P'.Presents o' D) :
    P.loops = P'.loops ∧ ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4),
      (∀ c i, P'.edge (e c, i + r c) =
        (e (P.edge (c, i)).1, (P.edge (c, i)).2 + r (P.edge (c, i)).1)) ∧
      (∀ c i, P'.isOver (e c, i + r c) = P.isOver (c, i)) ∧
      ∀ c i, o'.out (e c, i + r c) = o.out (c, i) := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  exact exists_relabelling_of_marking hm hm'

/-! ### The passage to the 3-sphere -/

/-- The diagrams of the image in the 3-sphere of a link in `ℝ³` are the diagrams of the link. -/
theorem isDiagramOfSphere_toSphere_iff
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} :
    P.IsDiagramOfSphere o L.toSphere ↔ P.IsDiagramOf o L := by
  constructor
  · rintro ⟨L', h1, h2⟩
    exact h2.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere h1).symm
  · exact IsDiagramOf.toSphere

/-- A code is a diagram of a link in the 3-sphere exactly when it is a diagram of every link in
`ℝ³` whose image in the 3-sphere is isotopic to it; there is such a link in `ℝ³`. -/
theorem IsDiagramOfSphere.isDiagramOf
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOfSphere o K) (hL : K.IsotopicB L.toSphere) : P.IsDiagramOf o L :=
  isDiagramOfSphere_toSphere_iff.1 (h.of_isotopic hL)

end PD

end Diagram
