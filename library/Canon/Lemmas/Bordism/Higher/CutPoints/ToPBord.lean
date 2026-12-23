import Canon.Lemmas.Bordism.Higher.CutPoints.Simplices
import Canon.Lemmas.Bordism.Higher.CutPoints.Wide

/-!
# Cutting closed framed manifolds down to boxes

A closed framed manifold with cut points `t_j` that is cut transversally within the distance `w` of
them, and is bounded over the box that they span with this margin, gives a framed bordism in the
model of Calaque and Scheimbauer: its part over the open box, with the intervals
`[t_j - w, t_j + w]`.  The same holds for manifolds with boundary.

## Main definitions

* `HigherBord.CutSimplex.widen`: the intervals about cut points.
* `HigherBord.wideBord.toPBord`, `HigherBord.wideBdryBord.toPBord`: the maps to the framed bordisms
  and to the framed bordisms with boundary theory.

## Main results

* `HigherBord.wideBord.toPBord_inclusion`: the maps are compatible with the inclusions.
-/

namespace HigherBord

open CategoryTheory Opposite Bundle Simplicial CobordismProgram CobordismProgram.Fold HigherCat

noncomputable section

/-- The intervals of length `2 w` about cut points. -/
def CutSimplex.widen {k l : ℕ} {w : ℝ} (hw : 0 < w) (t : CutSimplex k l) : IntSimplex k l where
  a j s := t.t j s - w
  b j s := t.t j s + w
  smooth_a j := (t.smooth_t j).sub (ExtSimplex.isSmooth_const w)
  smooth_b j := (t.smooth_t j).add (ExtSimplex.isSmooth_const w)
  lt j s := by linarith
  a_mono i j h s := sub_le_sub_right (t.mono i j h s) w
  b_mono i j h s := add_le_add_left (t.mono i j h s) w

variable {n d l m m' : ℕ} {k : Fin d → ℕ} {w : ℝ}

namespace CutData

variable {p q : CutData n d m k l}

/-- The open box of the intervals about the cut points lies in the closed box. -/
theorem boxFamily_widen_subset (hw : 0 < w) (t : ∀ i : Fin d, CutSimplex (k i) l) :
    boxFamily (fun i => (t i).widen hw) ⊆ closedBox w t :=
  fun _ hq i => ⟨(hq i).1.le, (hq i).2.le⟩

/-- A point of the open box over an interval lies near its cut point. -/
theorem nearCut_of_mem_widen (hw : 0 < w) {t : ∀ i : Fin d, CutSimplex (k i) l} {i : Fin d}
    {j : Fin (k i + 1)} {x : (Fin d → ℝ) × ExtSimplex l}
    (hx : x ∈ boxFamily fun i => (t i).widen hw) (ha : ((t i).widen hw).a j x.2 ≤ x.1 i)
    (hb : x.1 i ≤ ((t i).widen hw).b j x.2) : NearCut w t i x :=
  ⟨boxFamily_widen_subset hw t hx, j, abs_le.2
    ⟨by linarith [show (t i).t j x.2 - w ≤ x.1 i from ha],
      by linarith [show x.1 i ≤ (t i).t j x.2 + w from hb]⟩⟩

/-- The intervals about the cut points and the parts of the graphs over the open box. -/
def toBox (hw : 0 < w) (p : CutData n d m k l) :
    (∀ i : Fin d, IntSimplex (k i) l) × (Fin m → Set (FrGraph n d l)) :=
  (fun i => (p.cut i).widen hw,
    fun β => p.graph β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.cut i).widen hw})

/-- The part over the open box as a tuple of framed bordisms. -/
def toTuple (hw : 0 < w) (p : CutData n d m k l) (h : p.IsClosed ∧ p.IsWide w) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l :=
  ⟨p.toBox hw, h.1.exists_support.imp fun r hr β => exists_strSimplex_iff.2
      ⟨(h.1.isFamily β).restrict (isOpen_boxes _) (Set.subset_univ _),
        (hr β).mono le_rfl Set.inter_subset_left,
        h.2.bounded.imp fun _ hC z hz => hC β z hz.1 (boxFamily_widen_subset hw p.cut hz.2),
        fun i j z hz ha hb u => by
          obtain ⟨z', hz', hzz, hu⟩ :=
            h.2.isCutAt β i z hz.1 (nearCut_of_mem_widen hw hz.2 ha hb) u
          exact ⟨z', ⟨hz', show z'.1.1.2 ∈ boxFamily _ from hzz ▸ hz.2⟩, hzz, hu⟩⟩,
    fun β β' hβ => (h.1.disjoint hβ).mono (Set.image_mono Set.inter_subset_left)
      (Set.image_mono Set.inter_subset_left)⟩

/-- The part over the open box as a tuple of framed bordisms with boundary theory. -/
def toBdryTuple (hw : 0 < w) (p : CutData n d m k l) (h : p.HasWideBoundary w) :
    StableFrBdryTuple n d m k l :=
  ⟨⟨p.toBox hw, by
    obtain ⟨⟨q, hq, hqw, hqw'⟩, hp⟩ := h
    have hcut : (fun i => (q.cut i).widen hw) = fun i => (p.cut i).widen hw := by rw [hq.cut_eq]
    refine ⟨q.toTuple hw ⟨hq.isClosed, hqw⟩, hcut, fun β => ⟨fun z hz h0 => ?_,
      fun i j z hz h0 ha hb => ?_⟩, fun β => ?_⟩
    · obtain ⟨z', hz', hzz, h1⟩ := hq.crosses β z hz.1 h0
      exact ⟨z', ⟨hz', show z'.1.1.2 ∈ boxFamily _ from hzz ▸ hz.2⟩, hzz, h1⟩
    · have ha' : ((q.cut i).widen hw).a j z.1.1.2.2 ≤ z.1.1.2.1 i := by rwa [hq.cut_eq]
      have hb' : z.1.1.2.1 i ≤ ((q.cut i).widen hw).b j z.1.1.2.2 := by rwa [hq.cut_eq]
      obtain ⟨z', hz', hzz, h1, h2⟩ := hqw' β i z hz.1 h0 (nearCut_of_mem_widen hw hz.2 ha' hb')
      exact ⟨z', ⟨hz', show z'.1.1.2 ∈ boxFamily _ from hzz ▸ hz.2⟩, hzz, h1, h2⟩
    · show p.graph β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.cut i).widen hw} =
        q.graph β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (q.cut i).widen hw} ∩ _
      rw [hcut, hq.graph_eq β, Set.inter_right_comm]⟩,
    fun β z hz h0 => h.2 β z hz.1 h0⟩

/-- The part over the box of selected cut points is found in two steps. -/
theorem toBox_reindex {k' : Fin d → ℕ} (hw : 0 < w)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : CutData n d m k l) :
    (p.reindex g).toBox hw = (fun i => ((p.toBox hw).1 i).reindex (g i), fun β =>
      (p.toBox hw).2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => ((p.toBox hw).1 i).reindex (g i)}) := by
  refine Prod.ext rfl (funext fun β => Set.ext fun z => ?_)
  exact ⟨fun h => ⟨⟨h.1, boxFamily_reindex_subset (fun i => (p.cut i).widen hw) g h.2⟩, h.2⟩,
    fun h => ⟨h.1.1, h.2⟩⟩

/-- Unions of manifolds are cut down to the box one by one. -/
theorem toBox_gamma (hw : 0 < w) (f : Fin (m + 1) → Fin (m' + 1)) (p : CutData n d m k l) :
    (p.gamma f).toBox hw = ((p.toBox hw).1, fun j : Fin m' =>
      ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), (p.toBox hw).2 β) :=
  Prod.ext rfl (funext fun _ => Set.iUnion₂_inter _ _)

end CutData

variable (n d) in
/-- **Lurie's framed bordisms of width `w` as framed bordisms in boxes.** -/
def wideBord.toPBord (hw : 0 < w) :
    (CutCondition.wide n d w).bord ⟶ PBordFrGamma (n + 1) d where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun p => p.1.toTuple hw p.2
          naturality := fun _ _ _ => rfl }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext (p.1.toBox_reindex hw fun i => (g.unop i).toOrderHom) }
  naturality M M' f := by
    ext K L p : 6
    exact Subtype.ext (p.1.toBox_gamma hw f.hom.toFun)

variable (n d) in
/-- **Lurie's framed bordisms with boundary theory, of width `w`, as framed bordisms with boundary
theory in boxes.** -/
def wideBdryBord.toPBord (hw : 0 < w) :
    (CutCondition.wideBoundary n d w).bord ⟶ PBordFrBdryGamma n d where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun p => p.1.toBdryTuple hw p.2
          naturality := fun _ _ _ => rfl }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext (Subtype.ext (p.1.toBox_reindex hw fun i => (g.unop i).toOrderHom)) }
  naturality M M' f := by
    ext K L p : 6
    exact Subtype.ext (Subtype.ext (p.1.toBox_gamma hw f.hom.toFun))

variable (n d) in
/-- The maps to the bordisms in boxes are compatible with the inclusions of the bordisms without
boundary. -/
theorem wideBord.toPBord_inclusion (hw : 0 < w) :
    wideBord.toPBord n d hw ≫ PBordFrBdryGamma.inclusion n d =
      wideBord.inclusion n d w ≫ wideBdryBord.toPBord n d hw := by
  ext M K L p : 8
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_)))
  constructor
  · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hzB⟩
  · rintro ⟨⟨z, hz, rfl⟩, hzB⟩
    exact ⟨z, ⟨hz, hzB⟩, rfl⟩

end

end HigherBord
