/-
The darts of tetrahedra as points on their edges.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CornerDarts
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut

/-!
# Tails on the edges of tetrahedra

A pattern on the complex of cells of labelled tetrahedra has on every edge the points of flat
discs.  A dart of the complex cut along it has a tetrahedron, a cell and a side, and its tail is a
point on an edge of the tetrahedron, kept by the gluing.

## Main definitions

* `LowDimensionalTopology.Tower.cutPos`: the places of the tails.

## Main results

* `LowDimensionalTopology.Tower.dartPoint_eq`: equal points are equal tails on an edge.
-/

open Set Equiv NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate
  NormalSurfaces.Knottedness
open Simplicial (EdgeDart edgeDartEquiv far apex)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern}

/-- The darts of the complex as darts of the tetrahedra. -/
def dartEquiv (h : IsStageData V) : Fin h.simplicialComplex.size ≃ Fin n × EdgeDart :=
  edgeDartEquiv n

/-- The intervals on the edge of a dart. -/
def dartGaps (x : Fin n × Fin 10 → ℕ) (d : Fin h.simplicialComplex.size) : ℕ :=
  edgeGaps x (dartEquiv h d).1 (dartEquiv h d).2.1 (far (dartEquiv h d).2)

/-- The point at `m` quarters of a gap from the tail of a dart. -/
def dartPoint (x : Fin n × Fin 10 → ℕ) (d : Fin h.simplicialComplex.size) (m : ℕ) : Fin 4 → ℝ :=
  edgePoint (dartEquiv h d).2.1 (far (dartEquiv h d).2) (m / (4 * dartGaps x d))

/-- The old dart on whose edge a dart of the cut complex begins and the quarters of a gap passed
there: segments begin behind a band, the two sides of an arc at the near and the far end of one. -/
def cutStep (P : h.simplicialComplex.Pattern) : P.CutDart → Fin h.simplicialComplex.size × ℕ
  | .seg y => (y.1, if y.2.1 = 0 then 0 else 4 * y.2.1 + 1)
  | .along p => (p.1, 4 * p.2.1 + 3)
  | .beside p => ((P.arc p).1, 4 * (P.arc p).2.1 + 5)

/-- The tetrahedron of a dart of the cut complex. -/
def cutTet (u : P.CutDart) : Fin n :=
  (dartEquiv h (cutStep P u).1).1

/-- The tail of a dart of the cut complex in its tetrahedron. -/
def cutBary (x : Fin n × Fin 10 → ℕ) (u : P.CutDart) : Fin 4 → ℝ :=
  dartPoint x (cutStep P u).1 (cutStep P u).2

/-- The cell of a dart of the cut complex. -/
def cutCell (x : Fin n × Fin 10 → ℕ) (u : P.CutDart) : Σ t, Position x t :=
  ⟨cutTet u, positionOf x (cutTet u) (cutBary x u)⟩

/-- The side of the region of a dart of the cut complex: a face of the old tetrahedron or the
plane of a band. -/
def cutDartSide (x : Fin n × Fin 10 → ℕ) : P.CutDart → Fin 4 ⊕ (Fin 7 × Bool)
  | .beside p => .inr (Classical.epsilon fun q =>
      cutForm (fullCuts (cutCell x (.beside p : P.CutDart)).2) (.inr q)
        (cutBary x (.beside p : P.CutDart)) = 0)
  | .seg y => .inl (apex (dartEquiv h y.1).2)
  | .along p => .inl (apex (dartEquiv h p.1).2)

/-- The place of the tail of a dart of the cut complex. -/
def cutPos (x : Fin n × Fin 10 → ℕ) (P : h.simplicialComplex.Pattern)
    (d : Fin (h.simplicialComplex.cut P).size) : Fin N → ℝ :=
  placeMap V (cutTet ((PatternedComplex.cutEquiv P).symm d))
    (cutBary x ((PatternedComplex.cutEquiv P).symm d))

/-! ### Darts of the tetrahedra -/

/-- The flip in coordinates. -/
theorem dartEquiv_flip (d : Fin h.simplicialComplex.size) :
    dartEquiv h (h.simplicialComplex.flip d) =
      ((dartEquiv h d).1, Simplicial.flip (dartEquiv h d).2) :=
  Simplicial.edgeDartEquiv_lift _ d

/-- The next dart in coordinates. -/
theorem dartEquiv_next (d : Fin h.simplicialComplex.size) :
    dartEquiv h (h.simplicialComplex.next d) =
      ((dartEquiv h d).1, Simplicial.rot (Simplicial.flip (dartEquiv h d).2)) := by
  refine (Simplicial.edgeDartEquiv_lift Simplicial.rot (h.simplicialComplex.flip d)).trans ?_
  show ((dartEquiv h (h.simplicialComplex.flip d)).1,
    Simplicial.rot (dartEquiv h (h.simplicialComplex.flip d)).2) = _
  rw [dartEquiv_flip]

/-- Darts of one region are in one face of one tetrahedron. -/
theorem eq_of_sameRegion_simplicial {d d' : Fin h.simplicialComplex.size}
    (hd : h.simplicialComplex.SameRegion d d') :
    (dartEquiv h d').1 = (dartEquiv h d).1 ∧
      apex (dartEquiv h d').2 = apex (dartEquiv h d).2 := by
  obtain ⟨k, rfl⟩ := hd.exists_nat_pow_eq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, dartEquiv_next]
    exact ⟨(ih ⟨k, by simp⟩).1, (Simplicial.apex_rot_flip _).1.trans (ih ⟨k, by simp⟩).2⟩

/-- The darts of a face by their ends. -/
theorem face_ends : ∀ z z' : EdgeDart, apex z = apex z' →
    z' = z ∨ z'.1 = far z ∨ far z' = z.1 := by decide +kernel

/-- Two darts in a face have all its corners among their ends. -/
theorem ends_of_apex_eq : ∀ z z' : EdgeDart, apex z' = apex z → z' ≠ z → ∀ c, c ≠ apex z →
    c = z.1 ∨ c = far z ∨ c = z'.1 ∨ c = far z' := by decide +kernel

/-- Darts with the same ends, or with exchanged ends. -/
theorem eq_of_ends : ∀ z z' : EdgeDart,
    (z.1 = z'.1 → far z = far z' → z' = z) ∧
    (z.1 = far z' → far z = z'.1 → z' = Simplicial.flip z) ∧
    (z.1 = z'.1 → apex z = apex z' → z' = z) := by decide +kernel

/-- The two faces at an edge differ. -/
theorem apex_flip_ne : ∀ z : EdgeDart, apex (Simplicial.flip z) ≠ apex z := by decide +kernel

/-- A corner is the tail of a dart, and two corners are the ends of one. -/
theorem exists_edgeDart : ∀ a b : Fin 4, a ≠ b → ∃ z : EdgeDart, z.1 = a ∧ far z = b := by
  decide +kernel

/-- The glued dart lies in the matched face and runs the other way. -/
theorem exists_matched_glue {d : Fin h.simplicialComplex.size}
    (hd : h.simplicialComplex.kind d = .glued) :
    ∃ q, Stage.Matched V ((dartEquiv h d).1, apex (dartEquiv h d).2) q ∧
      (dartEquiv h (h.simplicialComplex.glue d)).1 = q.1 ∧
      apex (dartEquiv h (h.simplicialComplex.glue d)).2 = q.2 ∧
      V q.1 (dartEquiv h (h.simplicialComplex.glue d)).2.1 =
        V (dartEquiv h d).1 (far (dartEquiv h d).2) ∧
      V q.1 (far (dartEquiv h (h.simplicialComplex.glue d)).2) =
        V (dartEquiv h d).1 (dartEquiv h d).2.1 := by
  obtain ⟨q, e⟩ := Simplicial.exists_matched_of_kind h hd
  obtain ⟨-, h₂, h₃⟩ := Simplicial.glueFun_of_matched h e
  have hg : dartEquiv h (h.simplicialComplex.glue d) = _ :=
    (Simplicial.edgeDartEquiv_gluePerm h d).trans h₂
  refine ⟨q, e, by rw [hg], by rw [hg]; exact h₃, ?_, ?_⟩
  · rw [hg]
    show V q.1 (Simplicial.mapEdge _ _).1 = _
    rw [(Simplicial.ends_mapEdge _ _).1, (Simplicial.ends_flip_rot _).1]
    exact (Stage.matchFun_spec h e (Simplicial.ends_ne _).2.2).2
  · rw [hg]
    show V q.1 (far (Simplicial.mapEdge _ _)) = _
    rw [(Simplicial.ends_mapEdge _ _).2, (Simplicial.ends_flip_rot _).2.1]
    exact (Stage.matchFun_spec h e (Simplicial.ends_ne _).2.1).2

/-- An edge has an interval. -/
theorem dartGaps_pos (d : Fin h.simplicialComplex.size) : 0 < dartGaps x d :=
  edgeGaps_pos (Simplicial.ends_ne _).1

/-- A flipped dart has as many intervals. -/
theorem dartGaps_flip (d : Fin h.simplicialComplex.size) :
    dartGaps x (h.simplicialComplex.flip d) = dartGaps x d := by
  rw [dartGaps, dartGaps, dartEquiv_flip, (Simplicial.ends_flip_rot _).1,
    (Simplicial.ends_flip_rot _).2.1, edgeGaps_comm]

/-- The coordinates at the opposite corner vanish. -/
theorem dartPoint_apex (d : Fin h.simplicialComplex.size) (m : ℕ) :
    dartPoint x d m (apex (dartEquiv h d).2) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := Simplicial.ends_ne (dartEquiv h d).2
  exact (edgePoint_apply h₁ _).2.2 _ h₂.symm h₃.symm

/-- A point of an edge is in its tetrahedron. -/
theorem dartPoint_mem (d : Fin h.simplicialComplex.size) {m : ℕ} (hm : m ≤ 4 * dartGaps x d) :
    dartPoint x d m ∈ stdSimplex ℝ (Fin 4) :=
  edgePoint_mem (Simplicial.ends_ne _).1 (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity))

/-- The start of a dart is its tail. -/
theorem dartPoint_zero (d : Fin h.simplicialComplex.size) :
    dartPoint x d 0 = Pi.single (dartEquiv h d).2.1 1 := by
  simp [dartPoint, edgePoint]

/-- The same point from the other end. -/
theorem dartPoint_flip (d : Fin h.simplicialComplex.size) {m m' : ℕ}
    (hm : m + m' = 4 * dartGaps x d) :
    dartPoint x (h.simplicialComplex.flip d) m' = dartPoint x d m := by
  have hN : (0 : ℝ) < dartGaps x d := Nat.cast_pos.2 (dartGaps_pos d)
  have hs : (m' : ℝ) / (4 * dartGaps x d) = 1 - m / (4 * dartGaps x d) := by
    have : (m : ℝ) + m' = 4 * dartGaps x d := by exact_mod_cast hm
    field_simp
    linarith
  rw [dartPoint, dartPoint, dartGaps_flip, hs, dartEquiv_flip,
    (Simplicial.ends_flip_rot _).1, (Simplicial.ends_flip_rot _).2.1, edgePoint_comm]

/-- The quarters passed at a point, in gaps. -/
theorem quarters_mul (d : Fin h.simplicialComplex.size) (m : ℕ) :
    (m : ℝ) / (4 * dartGaps x d) * dartGaps x d = m / 4 := by
  have hN : (0 : ℝ) < dartGaps x d := Nat.cast_pos.2 (dartGaps_pos d)
  field_simp

/-- **Equal points of edges of one tetrahedron.** -/
theorem dartPoint_eq {d d' : Fin h.simplicialComplex.size}
    (ht : (dartEquiv h d').1 = (dartEquiv h d).1) {m m' : ℕ}
    (hm : m < 4 * dartGaps x d) (hm' : m' < 4 * dartGaps x d')
    (e : dartPoint x d' m' = dartPoint x d m) :
    (m = 0 ∧ m' = 0 ∧ (dartEquiv h d').2.1 = (dartEquiv h d).2.1) ∨
      (0 < m ∧ d' = d ∧ m' = m) ∨
      (0 < m ∧ d' = h.simplicialComplex.flip d ∧ m' + m = 4 * dartGaps x d) := by
  obtain ⟨hab, -, -⟩ := Simplicial.ends_ne (dartEquiv h d).2
  obtain ⟨hab', -, -⟩ := Simplicial.ends_ne (dartEquiv h d').2
  have hN : (0 : ℝ) < dartGaps x d := Nat.cast_pos.2 (dartGaps_pos d)
  have hN' : (0 : ℝ) < dartGaps x d' := Nat.cast_pos.2 (dartGaps_pos d')
  set a := (dartEquiv h d).2.1
  set b := far (dartEquiv h d).2
  set a' := (dartEquiv h d').2.1
  set b' := far (dartEquiv h d').2
  set s := (m : ℝ) / (4 * dartGaps x d) with hs
  set s' := (m' : ℝ) / (4 * dartGaps x d') with hs'
  have hs1 : s < 1 := by rw [hs, div_lt_one (by positivity)]; exact_mod_cast hm
  have hs1' : s' < 1 := by rw [hs', div_lt_one (by positivity)]; exact_mod_cast hm'
  obtain ⟨ea, eb, ec⟩ := edgePoint_apply hab s
  obtain ⟨ea', eb', ec'⟩ := edgePoint_apply hab' s'
  change edgePoint a' b' s' = edgePoint a b s at e
  have hsa : a = a' ∨ a = b' := by
    by_contra hcon
    push Not at hcon
    have := congrFun e a
    rw [ea, ec' a hcon.1 hcon.2] at this
    linarith
  have hsa' : a' = a ∨ a' = b := by
    by_contra hcon
    push Not at hcon
    have := congrFun e a'
    rw [ea', ec a' hcon.1 hcon.2] at this
    linarith
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have h0 : s = 0 := by simp [hs]
    have haa : a' = a := by
      rcases hsa' with h' | h'
      · exact h'
      · exfalso
        have := congrFun e b
        rw [eb, h0, ← h', ea'] at this
        linarith
    have hm0 : s' = 0 := by
      have := congrFun e a
      rw [ea, ← haa, ea', h0] at this
      linarith
    refine Or.inl ⟨rfl, ?_, haa⟩
    rw [hs', div_eq_zero_iff] at hm0
    exact_mod_cast hm0.resolve_right (by positivity)
  have hspos : 0 < s := by rw [hs]; positivity
  have hsb : b = a' ∨ b = b' := by
    by_contra hcon
    push Not at hcon
    have := congrFun e b
    rw [eb, ec' b hcon.1 hcon.2] at this
    linarith
  rcases hsa with h₁ | h₁
  · have h₂ : b = b' := hsb.resolve_left fun h₂ => hab (h₁.trans h₂.symm)
    have hd : d' = d := (dartEquiv h).injective
      (Prod.ext ht ((eq_of_ends _ _).1 h₁ h₂))
    subst hd
    have := congrFun e b
    rw [eb] at this
    rw [show b = b' from rfl, eb'] at this
    rw [hs, hs', div_left_inj' (by positivity)] at this
    exact Or.inr (Or.inl ⟨hmpos, rfl, by exact_mod_cast this⟩)
  · have h₂ : b = a' := hsb.resolve_right fun h₂ => hab (h₁.trans h₂.symm)
    have hd : d' = h.simplicialComplex.flip d := (dartEquiv h).injective (by
      rw [dartEquiv_flip]
      exact Prod.ext ht ((eq_of_ends _ _).2.1 h₁ h₂))
    have := congrFun e b
    rw [eb, h₂, ea', hs, hs', hd, dartGaps_flip] at this
    field_simp at this
    refine Or.inr (Or.inr ⟨hmpos, hd, ?_⟩)
    have : (m' : ℝ) + m = 4 * dartGaps x d := by linarith
    exact_mod_cast this

end LowDimensionalTopology.Tower
