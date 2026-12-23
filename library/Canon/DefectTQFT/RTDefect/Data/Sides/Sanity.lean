import Canon.DefectTQFT.RTDefect.Data.Sides
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Gray.Realise.SignedPairs
import Canon.Lemmas.DefectTQFT.RTDefect.PointSigns
import Canon.Lemmas.StatementNotions.DefectTQFT.ThreeRegionSlab
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallChart

/-!
# Tests of the sides of walls

* Every label of surfaces has one source and one target, so the relation is a pair of maps.
* The source and target of the reversed surface are exchanged.
* The rule of the source: where a surface lies in a bordism, an arrow to its target followed by a
  positive frame of the surface is a positive frame, and an arrow to its source gives a negative one.
* Of three walls between three regions each leads from one region to another and not back.
-/

noncomputable section

universe u

namespace DefectTQFT.RTDefect.SidesSanity

open StratifiedComplex FieldTheoryResults.RTDefect

variable {D : DefectData.{u} 3} {x : D.Label 2} {a b : D.Label 3}

/-- Every label of surfaces leads from one region to one region. -/
theorem existsUnique_leadsBetween (x : D.Label 2) :
    ∃! p : D.Label 3 × D.Label 3, LeadsBetween x p.1 p.2 := by
  obtain ⟨S, hS, hsph⟩ := D.exists_isDefectSphere 2 x 1
  obtain ⟨a, b, he⟩ := exists_equivalent_twoPointSphere hsph
  have h : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b) :=
    hS.symm.trans (class_mk_eq_mk_iff.2 he)
  exact ⟨(a, b), h, fun q hq => Prod.ext_iff.2 (twoPointSphere_eq_iff.1 (Eq.trans (Eq.symm hq) h))⟩

/-- The sphere around the reversed surface is that of a surface from `b` to `a`. -/
theorem adjacency_neg_of_leadsBetween (h : LeadsBetween x a b) :
    D.adjacency 2 x (-1) = Class.mk (twoPointSphere b a) :=
  (D.adjacency_neg 2 x).trans ((congrArg Class.reverse h).trans (reverse_twoPointSphere a b))

/-- The sign of the frame of an arrow from the triangle `t` towards the vertex `v` of a tetrahedron
over it, followed by a positive frame of the surface: frames with increasing vertices have the signs
of the simplices, and the arrow passes two others. -/
def frameSign (K : StratifiedComplex D.Label 0) (t : Finset ℕ) (v : ℕ) : ℤˣ :=
  K.orient t * (K.orient (insert v t) * shuffleSign t {v})

/-- **The rule for source and target.**  Beside a triangle of a surface with the label `x`, at a
vertex off the ends of the bordism, the region is the target if an arrow into it followed by a
positive frame of the surface is a positive frame, and the source if it is a negative one. -/
theorem region_beside_surface {M N : DefectObj D} (P : DefectBordism M N)
    (h : LeadsBetween x a b) {t : Finset ℕ} (ht : P.complex.label t = some ⟨2, x⟩)
    (ht3 : t.card = 3) {w : ℕ} (hwt : w ∈ t) (hw : P.complex.label {w} = some ⟨2, x⟩)
    (hin : w ∉ P.inMap '' M.complex.vertices) (hout : w ∉ P.outMap '' N.complex.vertices)
    {v : ℕ} (hv : v ∉ t) {r : D.Label 3} (hr : P.complex.label (insert v t) = some ⟨3, r⟩) :
    r = if frameSign P.complex t v = 1 then b else a := by
  obtain ⟨W⟩ := exists_wallModel (P.isModelled w (mem_faces.2 (by rw [hw]; rfl)) hin hout) hw h
    (Nat.zero_le _)
  obtain ⟨q, hq⟩ := exists_support_eq (P := P.complex) (mem_faces.2 (by rw [hr]; rfl))
  have hl : P.complex.labelAt q = some ⟨3, r⟩ := (congrArg P.complex.label hq).trans hr
  have hqw : 0 < q.1 w := (q.2.1 w).lt_of_ne'
    ((ne_zero_iff_mem_support q w).2 (hq ▸ Finset.mem_insert_of_mem hwt))
  have hpos : 0 < W.coord q 0 ↔ frameSign P.complex t v = 1 := by
    rw [W.coord_pos_iff hwt ht ht3 (Nat.zero_le _) hv hr hq, sideSign_eq, pow_zero, frameSign]
  rcases W.labelAt_coord q hqw with ⟨-, e⟩ | ⟨h0, e⟩ | ⟨h0, e⟩
  · simp [hl] at e
  · rw [if_neg fun h1 => (hpos.2 h1).not_gt h0]
    simpa [hl] using e
  · rw [if_pos (hpos.1 h0)]
    simpa [hl] using e

/-- Three walls between three regions, from the region `0` to `1`, from `1` to `2` and from `0` to
`2`: each leads between these two regions in this direction alone. -/
theorem leadsBetween_threeSides_iff (i c d : Fin 3) :
    LeadsBetween (threeSidesData.wall i) (threeSidesData.region c) (threeSidesData.region d) ↔
      threeSides i = (c, d) := by
  refine (twoPointSphere_eq_iff (L := ThreeLabel)).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact Prod.ext (congrArg (·.1) h.1) (congrArg (·.1) h.2)
  · rw [h]
    exact ⟨rfl, rfl⟩

end DefectTQFT.RTDefect.SidesSanity

end
