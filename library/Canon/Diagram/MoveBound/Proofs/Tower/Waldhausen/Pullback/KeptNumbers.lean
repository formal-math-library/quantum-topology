/-
Numbers of flat discs of a part of their pattern.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.PartRetreat
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.PatternSurface
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatFlags
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Converse
import Canon.Lemmas.NormalSurfaces.Knottedness.CurvePinch
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern

/-!
# The numbers of a kept part

A union of components of the surface of a pattern of flat discs is again the pattern of numbers of
flat discs: no curve of it crosses an edge twice.  Discs through one place have points that steps
of the surface join, so the discs with kept points are open and closed among the placed discs, and
discs retreat into those of the new numbers.

## Main results

* `LowDimensionalTopology.Tower.exists_keptNumbers`: the numbers of a part, with the retreat.
* `LowDimensionalTopology.Tower.sum_le_card_point`: the numbers are bounded by the points.
* `LowDimensionalTopology.Tower.connectedComponentIn_meets`: components of the discs follow the steps.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A type has an edge across it. -/
theorem exists_crossingDart : ∀ k : Fin 7, ∃ z : Simplicial.EdgeDart,
    z.1 ∈ separatedCorners k ∧ Simplicial.far z ∉ separatedCorners k := by
  decide +kernel

variable {n : ℕ} {d : ℕ × List (List ℕ)} {v : Fin n → Fin 4 → Fin (d.1 + 1)} {h : IsStageData v}
  {x : Fin n × Fin 10 → ℕ} (hx : IsLabelledNumbers v x)

/-- Every disc is that of a point. -/
theorem exists_point_of_disc {t : Fin n} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) :
    ∃ p : Point (h.edgePoints x), (h.dartCoord p.1).1 = t ∧ h.pointDisc hx p = (k, j) := by
  obtain ⟨z, ha, hb⟩ := exists_crossingDart k
  obtain ⟨d, hd⟩ : ∃ d : Fin h.simplicialComplex.size, h.dartCoord d = (t, z) :=
    ⟨(Simplicial.edgeDartEquiv n).symm (t, z), (Simplicial.edgeDartEquiv n).apply_symm_apply _⟩
  obtain ⟨i, hi⟩ := h.exists_pointDisc_eq hx d (by rw [hd]; exact hj)
    (by rw [hd]; exact iff_of_true ha hb)
  exact ⟨⟨d, i⟩, by rw [hd], hi⟩

/-- The placed discs are those of the points. -/
theorem placedBand_eq_iUnion_pointPiece :
    placedBand v x {0} = ⋃ p : Point (h.edgePoints x), h.pointPiece hx p := by
  rw [placedBand_zero_eq]
  ext P
  refine ⟨?_, ?_⟩
  · rintro ⟨t, k, j, hj, z, hz, rfl⟩
    obtain ⟨p, rfl, hp⟩ := exists_point_of_disc (h := h) hx hj
    exact mem_iUnion.2 ⟨p, z, by rw [hp]; exact hz, rfl⟩
  · intro hP
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hP
    exact ⟨_, _, _, (h.discLevel_pointDisc hx p).1, z, hz, rfl⟩

/-- The numbers of a tetrahedron are at most the points. -/
theorem sum_le_card_point (t : Fin n) :
    ∑ k : Fin 10, x (t, k) ≤ Fintype.card (Point (h.numbersPattern hx).count) := by
  classical
  rw [Fin.sum_univ_add (a := 7) (b := 3)]
  have h₀ : ∀ l : Fin 3, x (t, Fin.natAdd 7 l) = 0 := fun l =>
    hx.numbers.octagon t _ (by simp)
  simp only [h₀, Finset.sum_const_zero, add_zero]
  choose f hf hf' using fun u : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num))) =>
    exists_point_of_disc (h := h) hx u.2.2
  have hinj : Injective f := by
    rintro ⟨k, i⟩ ⟨l, j⟩ e
    have := (hf' ⟨k, i⟩).symm.trans ((congrArg (h.pointDisc hx) e).trans (hf' ⟨l, j⟩))
    obtain ⟨rfl, hij⟩ := Prod.mk.inj this
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hij))
  have := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_sigma] at this
  simp only [Fintype.card_fin] at this
  exact this

/-- **The numbers of a part of the pattern**, with the retreat of discs into them. -/
theorem exists_keptNumbers (hlink : IsEdgeLinked v) (hC : h.simplicialComplex.IsTriangular)
    (hinj : Injective h.vertexLabel) {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) {O : Set (Fin (d.1 + 1) → ℝ)}
    (hO : ∀ t (z : stdSimplex ℝ (Fin 4)), placeMap v t z ∈ O)
    (hret : DiscsRetreat O (placedBand v x {0}))
    {keep : Point (h.numbersPattern hx).count → Prop}
    (hk : (h.numbersPattern hx).IsPartition keep) :
    ∃ (x' : Fin n × Fin 10 → ℕ) (hx' : IsLabelledNumbers v x'),
      Pattern.part hk = h.numbersPattern hx' ∧ DiscsRetreat O (placedBand v x' {0}) := by
  classical
  obtain ⟨x', hx', hpart⟩ := h.exists_eq_numbersPattern (Pattern.part hk) hx.eq_of_range_eq hlink
    fun d i j e => by
      have e' := ((h.sameCurve_numbersPattern_iff hx _ _).1
        ((Pattern.sameCurve_part_iff hk).1 e)).2
      exact eq_of_heq (Sigma.mk.inj (Pattern.oldPoint_injective keep
        (h.eq_of_pointDisc_eq hx (p := Pattern.oldPoint keep ⟨d, i⟩)
          (q := Pattern.oldPoint keep ⟨d, j⟩) rfl e'))).2
  refine ⟨x', hx', hpart, ?_⟩
  have hkeep : ∀ {p q : Point (h.edgePoints x)},
      Relation.ReflTransGen (h.numbersPattern hx).SurfaceStep p q → (keep p ↔ keep q) := by
    intro p q e
    induction e with
    | refl => rfl
    | tail _ s ih =>
      rcases s with rfl | rfl | rfl
      exacts [ih.trans (hk.arc _).symm, ih.trans (hk.flip _).symm, ih.trans (hk.glue _).symm]
  -- the discs of kept points and the rest
  set S := ⋃ p ∈ {p : Point (h.edgePoints x) | keep p}, h.pointPiece hx p with hSdef
  have hrest : placedBand v x {0} \ S =
      ⋃ p ∈ {p : Point (h.edgePoints x) | ¬ keep p}, h.pointPiece hx p := by
    ext P
    simp only [placedBand_eq_iUnion_pointPiece (h := h) hx, hSdef, mem_sdiff, mem_iUnion,
      mem_ofPred_eq, exists_prop, not_exists, not_and]
    refine ⟨fun ⟨⟨p, hp⟩, hn⟩ => ⟨p, fun k => hn p k hp, hp⟩,
      fun ⟨p, hp, hP⟩ => ⟨⟨p, hP⟩, fun q hq hQ => hp ?_⟩⟩
    exact (hkeep (h.reflTransGen_of_mem_pointPiece hx hC hinj hP hQ hs)).2 hq
  refine discsRetreat_placedBand_of_kept hx hx' hO (S := S) ?_ ?_ ?_ (fun t a b hab => ?_) hret
  · rw [placedBand_eq_iUnion_pointPiece (h := h) hx]
    exact iUnion₂_subset fun p _ => subset_iUnion (h.pointPiece hx) p
  · exact (Set.toFinite _).isClosed_biUnion fun p _ => h.isClosed_pointPiece hx p
  · rw [hrest]
    exact (Set.toFinite _).isClosed_biUnion fun p _ => h.isClosed_pointPiece hx p
  obtain ⟨i₀, hy₂⟩ := Fin.exists_succAbove_eq hab.symm
  obtain ⟨e, hd⟩ : ∃ d : Fin h.simplicialComplex.size, h.dartCoord d = (t, (a, i₀)) :=
    ⟨(Simplicial.edgeDartEquiv n).symm (t, (a, i₀)),
      (Simplicial.edgeDartEquiv n).apply_symm_apply _⟩
  have g := h.edgeGaps_dart x e
  have g' := h.edgeGaps_dart x' e
  rw [hd, show Simplicial.far (a, i₀) = b from hy₂] at g g'
  have hcount : Pattern.partCount keep e = h.edgePoints x' e :=
    congrFun (congrArg (fun P : h.simplicialComplex.Pattern => P.count) hpart) e
  rw [g', ← hcount, g, Nat.add_sub_cancel]
  congr 1
  refine Finset.card_bij (fun i _ => (i : ℕ)) (fun i hi => ?_)
    (fun i _ j _ e => Fin.ext e) fun i hi => ?_
  · rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨i.2, ?_⟩
    have hspot : placeMap v t (edgePoint a b (((i : ℝ) + 1) / (h.edgePoints x e + 1 : ℕ))) =
        h.pointPlace ⟨e, i⟩ := by
      simp only [IsStageData.pointPlace, IsStageData.pointSpot, hd, Simplicial.far, hy₂, g]
    rw [hspot, hSdef]
    simp only [Pattern.keptNumbers, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mem_biUnion hi (h.pointPlace_mem_pointPiece hx _)
  · rw [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
    have hspot : placeMap v t (edgePoint a b (((i : ℝ) + 1) / (h.edgePoints x e + 1 : ℕ))) =
        h.pointPlace ⟨e, ⟨i, hi.1⟩⟩ := by
      simp only [IsStageData.pointPlace, IsStageData.pointSpot, hd, Simplicial.far, hy₂, g]
    have hiS := hi.2
    rw [hspot] at hiS
    obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 hiS
    simp only [Pattern.keptNumbers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hkeep (h.reflTransGen_of_mem_pointPiece hx hC hinj
      (h.pointPlace_mem_pointPiece hx _) hq' hs)).2
      hq

/-- **A component of the discs meets what steps along the surface reach.** -/
theorem connectedComponentIn_meets {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) {F : Set (Fin (d.1 + 1) → ℝ)}
    (hF : ∀ p : Point (h.numbersPattern hx).count, ∃ q : Point (h.numbersPattern hx).count,
      Relation.ReflTransGen (h.numbersPattern hx).SurfaceStep p q ∧
        placeMap v (h.dartCoord q.1).1 (h.pointSpot q) ∈ F)
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ placedBand v x {0}) :
    (connectedComponentIn (placedBand v x {0}) z ∩ F).Nonempty := by
  rw [placedBand_eq_iUnion_pointPiece (h := h) hx] at hz
  obtain ⟨p, hp⟩ := mem_iUnion.1 hz
  obtain ⟨q, hq, hqF⟩ := hF p
  exact ⟨h.pointPlace q, (h.isPreconnected_classPart hx hs p).subset_connectedComponentIn
    (h.pointPiece_subset_classPart hx .refl hp) (h.classPart_subset_placedBand hx p)
    (h.pointPiece_subset_classPart hx hq (h.pointPlace_mem_pointPiece hx q)), hqF⟩

end LowDimensionalTopology.Tower
