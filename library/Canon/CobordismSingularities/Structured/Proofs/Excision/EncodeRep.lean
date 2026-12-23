import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeTuple
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum

/-!
# Representatives at the points of the strata of a tuple

Over a point of a stratum of a tuple of bordisms with structured singularities a representative is
a frame with its preimages in the graph and the identifications of the walls read through them.
They differ by rotations, their combinations are the graph, and where the links are fibres a
vector lies over a point of a link exactly when a representative of the link spans it.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsRepAt p β j q r`: representatives over a point.
* `CobordismSingularities.Structured.Excision.highPart c a`: the components from `c` on.

## Main results

* `CobordismSingularities.Structured.Excision.isRepAt_iff_exists_smul`: one class over a point.
* `CobordismSingularities.Structured.Excision.IsRepAt.mem_strata_iff`: the graph.
* `CobordismSingularities.Structured.Excision.exists_span_fibreLink_iff`: vectors over a point of
  a link.
* `CobordismSingularities.Structured.Excision.IsRepAt.mem_walls_iff`: walls as identifications.
-/

open Bundle Set HigherBord Canon Canon.Bordism
open CobordismSingularities.Collar (sliceTime)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k}

/-! ### Components from a codimension on -/

/-- The components in the directions from `c` on. -/
def highPart (c : ℕ) (a : Fin n → ℝ) : Fin (n - c) → ℝ :=
  fun q ↦ a ⟨q + c, by omega⟩

/-- Combinations of vectors that vanish from `n - c` on see the directions from `c` on only. -/
theorem boxComb_eq_frameComb {c : ℕ} {v : Fin n → Canon.Bordism.Ambient n}
    (hv : ∀ d : Fin n, n - c ≤ d → v d = 0) (a : Fin n → ℝ) :
    boxComb c v a = frameComb c v (highPart c a) := by
  rw [← boxComb_highBox]
  unfold boxComb
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : c ≤ (d : ℕ)
  · congr 1
    rw [highBox, dif_pos hd]
    exact congrArg a (Fin.ext (Nat.sub_add_cancel hd).symm)
  · have h0 : boxFrame c v d = 0 := by
      unfold boxFrame
      rw [if_neg hd]
      split_ifs with h'
      · exact hv _ le_rfl
      · rfl
    rw [h0, smul_zero, smul_zero]

/-- Components without those before `i` are a direction of a link. -/
theorem eq_linkDirection {i : ℕ} (hi : i < n) {a : Fin n → ℝ}
    (ha : ∀ d : Fin n, (d : ℕ) < i → a d = 0) :
    a = linkDirection n i (a ⟨i, hi⟩) (WithLp.toLp 2 (highPart (i + 1) a)) := by
  funext d
  rcases lt_trichotomy (d : ℕ) i with hd | hd | hd
  · rw [ha d hd, linkDirection_of_lt _ _ _ hd]
  · obtain rfl : d = ⟨i, hi⟩ := Fin.ext hd
    simp [linkDirection]
  · rw [linkDirection, dif_pos hd]
    exact congrArg a (Fin.ext (show (d : ℕ) = (d : ℕ) - (i + 1) + (i + 1) by omega))

/-- The frame part of a direction of a link. -/
theorem highPart_linkDirection {i : ℕ} (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - (i + 1)))) :
    highPart (i + 1) (linkDirection n i b v) = v.ofLp :=
  funext fun q ↦ (dif_pos (show i < (q : ℕ) + (i + 1) by omega)).trans
    (congrArg v.ofLp (Fin.ext (Nat.add_sub_cancel _ _)))

/-! ### Representatives -/

/-- `r` is a representative over the point `q` of the stratum `j` of the part `β`: a frame with
its preimages in the graph and the walls of the part read through them. -/
def IsRepAt (p : X.Tuple m K l) (β : Fin m) (j : Fin (k + 1)) (q : TotalInf n l)
    (r : StratumRep (ofShape X) j) : Prop :=
  IsVecAt (p.strata j β) q r.frame r.vec ∧
    r.walls = tupleWalls (fun i jj ↦ p.walls i jj β) j q r.vec

variable {p : X.Tuple m K l} {β : Fin m} {j : Fin (k + 1)} {q : TotalInf n l}
  {r r' : StratumRep (ofShape X) j}

/-- The point of a representative is one of the graph, with its label. -/
theorem IsRepAt.exists_mem (h : IsRepAt p β j q r) :
    ∃ z ∈ p.strata j β, z.1.1 = q ∧ z.2.proj = (labelOf X r).proj :=
  h.1.1

/-- The point of a representative lies over the box. -/
theorem IsRepAt.mem_box (h : IsRepAt p β j q r) : q.2 ∈ boxFamily p.intervals := by
  obtain ⟨z, hz, hzq, -⟩ := h.exists_mem
  exact hzq ▸ p.subset_box j β hz

/-- A representative has as many vectors as the dimension of the stratum. -/
theorem IsRepAt.vec_eq_zero (h : IsRepAt p β j q r) (d : Fin n) (hd : n - (j : ℕ) ≤ d) :
    r.vec d = 0 := by
  have h' := h.1.2 d
  rwa [dif_neg (not_lt.2 hd)] at h'

/-- The first vectors of a representative are independent. -/
theorem IsRepAt.linearIndependent (h : IsRepAt p β j q r) :
    LinearIndependent ℝ fun d : Fin (n - (j : ℕ)) ↦ r.vec (d.castLE (Nat.sub_le _ _)) := by
  obtain ⟨R, σ, -, hσ⟩ := p.2.1 j
  exact h.1.linearIndependent (hσ β).2.2

/-- Combinations of the vectors of a representative determine their components. -/
theorem IsRepAt.injective_frameComb (h : IsRepAt p β j q r) :
    Function.Injective (frameComb (j : ℕ) r.vec) :=
  (injective_iff_map_eq_zero _).2 fun a ha ↦
    funext (Fintype.linearIndependent_iff.1 h.linearIndependent a ha)

/-- **The graph over the point of a representative**: its combinations. -/
theorem IsRepAt.mem_strata_iff (h : IsRepAt p β j q r) (e : Canon.Bordism.Ambient n)
    (b : (X.bundle j).Total) :
    ((q, e), b) ∈ p.strata j β ↔ ∃ a, e = frameComb (j : ℕ) r.vec a ∧
      b = ⟨(labelOf X r).proj, ∑ d, a d • (labelOf X r).basis d⟩ := by
  obtain ⟨R, σ, -, hσ⟩ := p.2.1 j
  rw [h.1.mem_iff (hσ β).2.2]
  constructor
  · rintro ⟨w, rfl, he⟩
    exact ⟨fun d ↦ (labelOf X r).basis.repr w d, he,
      congrArg (TotalSpace.mk _) ((labelOf X r).basis.sum_repr w).symm⟩
  · rintro ⟨a, he, rfl⟩
    refine ⟨_, rfl, he.trans ?_⟩
    show ∑ d, a d • _ = _
    exact Finset.sum_congr rfl fun d _ ↦ congrArg (· • _)
      (congrFun (eq_of_sum_smul_eq (labelOf X r).basis ((labelOf X r).basis.sum_repr _)) d).symm

/-- The rotated representative. -/
theorem IsRepAt.smul (h : IsRepAt p β j q r) (g : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ) :
    IsRepAt p β j q (g • r) := by
  obtain ⟨R, σ, -, hσ⟩ := p.2.1 j
  exact ⟨h.1.smul (hσ β).2.2 g, (congrArg (rotWalls g) h.2).trans
    (tupleWalls_padSMul _ j q g r.vec).symm⟩

/-- **Over one point there is one class of representatives.** -/
theorem isRepAt_iff_exists_smul (h : IsRepAt p β j q r) :
    IsRepAt p β j q r' ↔ ∃ g : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ, g • r = r' := by
  refine ⟨fun h' ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ h.smul g⟩
  obtain ⟨z, hz, hzq, hzp⟩ := h'.exists_mem
  obtain ⟨a, -, hza⟩ := (h.mem_strata_iff z.1.2 z.2).1 (by rw [← hzq]; exact hz)
  obtain ⟨g, hg⟩ := exists_smul_eq_frame
    (show (labelOf X r).proj = (labelOf X r').proj by rw [← hzp, hza])
  obtain ⟨R, σ, -, hσ⟩ := p.2.1 j
  have hv : padSMul g r.vec = r'.vec := by
    refine IsVecAt.unique (hσ β).2.2 (h.smul g).1 ?_
    rw [show (g • r).frame = r'.frame from hg]
    exact h'.1
  exact ⟨g, Rep.ext hg hv ((h.smul g).2.trans (by rw [Rep.smul_vec, hv]; exact h'.2.symm))⟩

/-- Every point of a stratum has a representative with a given frame at its label. -/
theorem exists_isRepAt {z : X.Graph j l} (hz : z ∈ p.strata j β)
    (α : OrthonormalFrameB (n - (j : ℕ)) (X.bundle j).Fiber) (hα : α.proj = z.2.proj) :
    ∃ r : StratumRep (ofShape X) j, IsRepAt p β j z.1.1 r ∧ labelOf X r = α := by
  obtain ⟨R, σ, -, hσ⟩ := p.2.1 j
  obtain ⟨u, hu⟩ := exists_isVecAt (hσ β).2.2 hz α hα
  exact ⟨⟨α, u, tupleWalls (fun i jj ↦ p.walls i jj β) j z.1.1 u⟩, ⟨hu, rfl⟩, rfl⟩

/-- Every point of a stratum has a representative. -/
theorem exists_isRepAt_of_mem {z : X.Graph j l} (hz : z ∈ p.strata j β) :
    ∃ r : StratumRep (ofShape X) j, IsRepAt p β j z.1.1 r := by
  obtain ⟨b⟩ := OrthonormalFrameB.nonempty_orthonormalBasis (n := n - (j : ℕ))
    (E := (X.bundle j).Fiber) z.2.proj
  exact (exists_isRepAt hz ⟨z.2.proj, b⟩ rfl).imp fun _ h ↦ h.1

/-- Representatives use the coordinates of their stratum. -/
theorem IsRepAt.support (h : IsRepAt p β j q r) {x : ℕ} (hx : x ∉ stratumCoords k (j : ℕ)) :
    q.1 x = 0 ∧ ∀ d, (r.vec d).1 x = 0 := by
  refine ⟨?_, fun d ↦ ?_⟩
  · obtain ⟨z, hz, hzq, -⟩ := h.exists_mem
    exact hzq ▸ (p.2.2.1 j β z hz x hx).1
  · by_cases hd : (d : ℕ) < n - j
    · exact (p.2.2.1 j β _ (h.1.apply_mem ⟨d, hd⟩) x hx).2
    · rw [h.vec_eq_zero d (not_lt.1 hd)]
      rfl

/-- The combinations of the vectors of a representative use the coordinates of its stratum. -/
theorem IsRepAt.frameComb_apply_eq_zero (h : IsRepAt p β j q r) {x : ℕ}
    (hx : x ∉ stratumCoords k (j : ℕ)) (a : Fin (n - (j : ℕ)) → ℝ) :
    (frameComb (j : ℕ) r.vec a).1 x = 0 := by
  show (∑ d, a d • r.vec _).1 x = 0
  simp [Prod.fst_sum, Finset.sum_apply, (h.support hx).2]

/-! ### Vectors over points of links -/

variable {i : Fin k} {jj : Fin ((i : ℕ) + 1)}
  {α : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber}

/-- A vector spanned by a representative over a point of a link is one of the link, at its radial
component and the combination of the frame with its other components. -/
theorem exists_link_of_mem_span (hi : (i : ℕ) < n) {e : ℕ → ℝ}
    {R : StratumRep (ofShape X) (jj.castLE (Nat.succ_le_succ i.isLt.le))}
    (hR : (e, R) ∈ fibreLink X i α jj) {U : Canon.Bordism.Ambient n}
    (hU : U ∈ Submodule.span ℝ (range R.vec)) :
    (∀ d : Fin n, (d : ℕ) < i → U.2 d = 0) ∧
      ∃ val, (((e, U.1), (U.2 ⟨i, hi⟩,
        (⟨α.proj, ∑ d, highPart (i.succ : ℕ) U.2 d • α.basis d⟩ : (X.bundle i.succ).Total))),
          val) ∈ X.link i jj := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hU
  obtain ⟨b, v, hd, hlink⟩ := hR.2.2 fun d ↦ c (d.castLE (Nat.sub_le _ _))
  have hsum : ∑ d : Fin (n - (jj : ℕ)), c (d.castLE (Nat.sub_le _ _)) •
      R.vec (d.castLE (Nat.sub_le _ _)) = ∑ d, c d • R.vec d :=
    Fintype.sum_of_injective (Fin.castLE (Nat.sub_le n (jj : ℕ))) (Fin.castLE_injective _)
      _ _ (fun d hd ↦ by
        rw [show R.vec d = 0 from hR.1 d (le_of_not_gt fun hlt ↦ hd ⟨⟨d, hlt⟩, rfl⟩),
          smul_zero]) fun _ ↦ rfl
  rw [hsum, hc] at hd hlink
  refine ⟨fun d hdi ↦ by rw [hd, linkDirection_of_lt _ _ _ hdi],
    (⟨(labelOf X R).proj, ∑ d, c (d.castLE (Nat.sub_le _ _)) • (labelOf X R).basis d⟩ :
      (X.bundle (jj.castLE (Nat.succ_le_succ i.isLt.le))).Total), ?_⟩
  have hb : U.2 ⟨i, hi⟩ = b := by simp [hd, linkDirection]
  have hv : ∑ d, highPart (i.succ : ℕ) U.2 d • α.basis d = α.basis.repr.symm v := by
    rw [← α.basis.sum_repr_symm, hd]
    exact Finset.sum_congr rfl fun d _ ↦ congrArg (· • _) (congrFun (highPart_linkDirection b v) d)
  rw [hb, hv]
  exact hlink

/-- A vector of a link with any components in the directions from `i` on is spanned by a
representative over its point. -/
theorem exists_span_of_mem_link (hf : X.IsLinkFibre i α) (hi : (i : ℕ) < n)
    {zE : (PointVector × (ℝ × (X.bundle i.succ).Total)) ×
      (X.bundle (jj.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (hE : zE ∈ X.link i jj) (hp : zE.1.2.2.proj = α.proj) {U : Canon.Bordism.Ambient n}
    (hU1 : zE.1.1.2 = U.1) (hU2 : ∀ d : Fin n, (d : ℕ) < i → U.2 d = 0) :
    ∃ R, (zE.1.1.1, R) ∈ fibreLink X i α jj ∧ U ∈ Submodule.span ℝ (range R.vec) := by
  obtain ⟨v', hv'⟩ := Extend.mk_repr_symm_repr (α := α) hp
  let z : (X.truncate i i.isLt.le).Graph jj 0 :=
    (((zE.1.1.1, (sliceTime n i, ExtSimplex.vertex 0)),
      (U.1, linkDirection n i zE.1.2.1 v')), zE.2)
  have hz : z ∈ X.frameCylinder i α jj := by
    refine ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, _, v', rfl, ?_⟩
    show (((zE.1.1.1, U.1), (zE.1.2.1, _)), zE.2) ∈ X.link i jj
    rw [← hv', ← hU1]
    exact hE
  obtain ⟨z', hz', h₁, h₂, h₃⟩ := Extend.exists_mem_frameCylinder_direction hf hz
    (U.2 ⟨i, hi⟩) (WithLp.toLp 2 (highPart ((i : ℕ) + 1) U.2))
  obtain ⟨R, hR⟩ := exists_mem_fibreLink hf hz
  refine ⟨R, hR, ?_⟩
  obtain ⟨ρ, σ, -, hσ⟩ := hf.1 jj
  have hz'' : (((zE.1.1.1, (sliceTime n i, ExtSimplex.vertex 0)), U), z'.2) ∈
      X.frameCylinder i α jj := by
    have e' : (((zE.1.1.1, (sliceTime n i, ExtSimplex.vertex 0)), U), z'.2) = z' :=
      Prod.ext (Prod.ext h₁.symm
        (Prod.ext h₂.symm ((eq_linkDirection hi hU2).trans h₃.symm))) rfl
    exact e' ▸ hz'
  obtain ⟨w, -, hw⟩ := ((isVecAt_of_mem_fibreLink hR).mem_iff (hσ 0).2.2 _ _).1 hz''
  rw [hw]
  exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self _))

/-- **The vectors over a point of a link**: those spanned by a representative are those of the
link with any components in the directions from `i` on. -/
theorem exists_span_fibreLink_iff (hf : X.IsLinkFibre i α) (hi : (i : ℕ) < n) {e : ℕ → ℝ}
    {U : Canon.Bordism.Ambient n} :
    (∃ R, (e, R) ∈ fibreLink X i α jj ∧ U ∈ Submodule.span ℝ (range R.vec)) ↔
      (∀ d : Fin n, (d : ℕ) < i → U.2 d = 0) ∧
        ∃ zE ∈ X.link i jj, zE.1.2.2.proj = α.proj ∧ zE.1.1 = (e, U.1) := by
  constructor
  · rintro ⟨R, hR, hU⟩
    obtain ⟨hlow, val, hval⟩ := exists_link_of_mem_span hi hR hU
    exact ⟨hlow, _, hval, rfl, rfl⟩
  · rintro ⟨hlow, zE, hE, hp, he⟩
    have := exists_span_of_mem_link hf hi hE hp (U := U) (congrArg Prod.snd he) hlow
    rwa [show zE.1.1.1 = e from congrArg Prod.fst he] at this

/-! ### Walls -/

/-- **The walls of a representative** are the identifications of the walls at combinations of its
vectors. -/
theorem IsRepAt.mem_walls_iff {r : StratumRep (ofShape X) i.succ} (h : IsRepAt p β i.succ q r)
    {j' : ℕ} {e : ℕ → ℝ} {U : Canon.Bordism.Ambient n} {pt V : ℕ → ℝ} :
    ((e, U), (pt, V)) ∈ r.walls j' ↔ ∃ jj : Fin ((i : ℕ) + 1), (jj : ℕ) = j' ∧
      (∀ d : Fin n, (d : ℕ) < i → U.2 d = 0) ∧
      (((q, frameComb (i.succ : ℕ) r.vec (highPart (i.succ : ℕ) U.2)), (e, U.1)),
        (q.1 + pt, (frameComb (i.succ : ℕ) r.vec (highPart (i.succ : ℕ) U.2)).1 + V)) ∈
        p.walls i jj β := by
  rw [h.2, ← boxComb_eq_frameComb (v := r.vec) h.vec_eq_zero U.2]
  constructor
  · rintro ⟨i', jj, hi', hjj, hlow, hw⟩
    obtain rfl := Fin.succ_injective _ hi'
    exact ⟨jj, hjj, fun d hd ↦ hlow d (Nat.succ_lt_succ hd), hw⟩
  · rintro ⟨jj, hjj, hlow, hw⟩
    exact ⟨i, jj, rfl, hjj, fun d hd ↦ hlow d (Nat.lt_of_succ_lt_succ hd), hw⟩

end CobordismSingularities.Structured.Excision
