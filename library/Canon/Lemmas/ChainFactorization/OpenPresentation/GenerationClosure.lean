/-
Properties of cells that are kept by gluing and hold for the generators.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabelling
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabellingRight
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains
import Canon.Lemmas.ChainFactorization.CellularUnion.GlueUnion
import Canon.Lemmas.ChainFactorization.CellularUnion.Symmetry
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationMoves

/-!
# Properties kept by gluing

A property of cells between sequences of intervals that does not see signs, is kept by gluing and
holds for permutations and for the generating discs is kept by permuting the boundaries.  Holding
beside any further intervals is another such property.

## Main definitions

* `ChainFactorization.IsGenerationClosed`: such a property.
* `ChainFactorization.CellList.besideLeft`: a cell beside strips.

## Main statements

* `ChainFactorization.IsGenerationClosed.reindex`: boundaries may be permuted.
* `ChainFactorization.IsGenerationClosed.beside`: holding beside further intervals.
-/

universe w u

namespace ChainFactorization

open CellList

variable {L : Type u}

namespace BoundaryIso

/-- Inverting twice changes nothing. -/
theorem symm_symm_eq {α β : OpenClosedBoundary L} (e : BoundaryIso α β) : e.symm.symm = e :=
  ext_apply (fun _ => rfl) fun _ => rfl

/-- An identification of sequences of intervals is a permutation of them. -/
theorem exists_intervalPerm {a b : List (L × L)}
    (e : BoundaryIso (openBoundary a) (openBoundary b)) :
    ∃ σ : IntervalPerm a b, σ.boundaryIso = e :=
  ⟨⟨e.intervals, fun i => Prod.ext (e.src_eq i) (e.tgt_eq i)⟩,
    ext_apply (fun c => c.elim0) fun _ => rfl⟩

end BoundaryIso

namespace CellList

variable {α β γ α' β' γ' : OpenClosedBoundary L}

/-- Permuting the boundaries commutes with gluing. -/
theorem openGlue_reindex (e : BoundaryIso α α') (f : BoundaryIso β β') (g : BoundaryIso γ γ')
    (l : CellList α β) (r : CellList β γ) :
    openGlue (l.reindex e f) (r.reindex f g) = (openGlue l r).reindex e g := by
  have hs : ∀ o, inSlot (r.reindex f g) (f.intervals o) = inSlot r o := fun o => by
    have := lookup_map_of_beq (f := f.intervals)
      (fun a b => Bool.eq_iff_iff.2 (by simp only [beq_iff_eq, EmbeddingLike.apply_eq_iff_eq]))
      (id : ℕ → ℕ) (r.filterMap CellItem.openInIndex) o
    rw [Option.map_id_apply] at this
    refine Eq.trans ?_ this
    rw [inSlot, CellList.reindex, List.filterMap_map, List.map_filterMap]
    refine congrArg (List.lookup _) (List.filterMap_congr fun x _ => ?_)
    cases x <;> rfl
  simp only [openGlue, CellList.reindex, List.map_append, List.filterMap_map, List.map_filterMap]
  refine congrArg₂ (· ++ ·) (List.filterMap_congr fun x _ => ?_)
    (List.filterMap_congr fun x _ => ?_)
  · cases x <;> simp [glueRightItem, CellItem.transport]
  · cases x with
    | openOut o b =>
      have h := hs o
      rw [CellList.reindex] at h
      simp only [Function.comp_apply, CellItem.transport, glueLeftItem, id_eq, h]
      cases inSlot r o <;> simp [CellItem.transport]
    | _ => simp [glueLeftItem, CellItem.transport]

/-- Permuting the boundaries of the first part of a union. -/
theorem disjointUnion_reindex_left (e : BoundaryIso α α') (f : BoundaryIso β β')
    (l : CellList α β) (r : CellList γ γ') :
    (l.reindex e f).disjointUnion r =
      (l.disjointUnion r).reindex (e.union (BoundaryIso.refl γ))
        (f.union (BoundaryIso.refl γ')) := by
  simp only [disjointUnion_eq, CellList.reindex, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => ?_)
  all_goals
    simp only [Function.comp_apply, leftItem, rightItem]
    erw [CellItem.transport_transport]
    try erw [CellItem.transport_transport]
    refine CellItem.transport_congr (fun _ => rfl) (fun c => ?_) (fun c => ?_) (fun o => ?_)
      (fun o => ?_) x
  all_goals first
    | exact (BoundaryIso.union_closed_castAdd e (BoundaryIso.refl γ) c).symm
    | exact (BoundaryIso.union_closed_castAdd f (BoundaryIso.refl γ') c).symm
    | exact (BoundaryIso.union_intervals_castAdd e (BoundaryIso.refl γ) o).symm
    | exact (BoundaryIso.union_intervals_castAdd f (BoundaryIso.refl γ') o).symm
    | exact (BoundaryIso.union_closed_natAdd e (BoundaryIso.refl γ) c).symm
    | exact (BoundaryIso.union_closed_natAdd f (BoundaryIso.refl γ') c).symm
    | exact (BoundaryIso.union_intervals_natAdd e (BoundaryIso.refl γ) o).symm
    | exact (BoundaryIso.union_intervals_natAdd f (BoundaryIso.refl γ') o).symm

/-- Permuting the boundaries of the second part of a union. -/
theorem disjointUnion_reindex_right (e : BoundaryIso α α') (f : BoundaryIso β β')
    (l : CellList γ γ') (r : CellList α β) :
    l.disjointUnion (r.reindex e f) =
      (l.disjointUnion r).reindex ((BoundaryIso.refl γ).union e)
        ((BoundaryIso.refl γ').union f) := by
  simp only [disjointUnion_eq, CellList.reindex, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => ?_)
  all_goals
    simp only [Function.comp_apply, leftItem, rightItem]
    erw [CellItem.transport_transport]
    try erw [CellItem.transport_transport]
    refine CellItem.transport_congr (fun _ => rfl) (fun c => ?_) (fun c => ?_) (fun o => ?_)
      (fun o => ?_) x
  all_goals first
    | exact (BoundaryIso.union_closed_castAdd (BoundaryIso.refl γ) e c).symm
    | exact (BoundaryIso.union_closed_castAdd (BoundaryIso.refl γ') f c).symm
    | exact (BoundaryIso.union_intervals_castAdd (BoundaryIso.refl γ) e o).symm
    | exact (BoundaryIso.union_intervals_castAdd (BoundaryIso.refl γ') f o).symm
    | exact (BoundaryIso.union_closed_natAdd (BoundaryIso.refl γ) e c).symm
    | exact (BoundaryIso.union_closed_natAdd (BoundaryIso.refl γ') f c).symm
    | exact (BoundaryIso.union_intervals_natAdd (BoundaryIso.refl γ) e o).symm
    | exact (BoundaryIso.union_intervals_natAdd (BoundaryIso.refl γ') f o).symm

/-- A cell beside the strips of the intervals `e`. -/
def besideLeft (e : List (L × L)) {a b : List (L × L)}
    (l : CellList (openBoundary a) (openBoundary b)) :
    CellList (openBoundary (e ++ a)) (openBoundary (e ++ b)) :=
  ((relabelling (openBoundary e) (openBoundary e) (Equiv.refl _)
    (Equiv.refl _)).disjointUnion l).reindex (appendIso e a) (appendIso e b)

/-- A cell beside strips is a surface. -/
theorem IsNodal.besideLeft (e : List (L × L)) {a b : List (L × L)}
    {l : CellList (openBoundary a) (openBoundary b)} (hl : l.IsNodal) :
    (l.besideLeft e).IsNodal :=
  ((isNodal_relabelling _ _ _ _ (fun _ => rfl) fun _ => rfl).disjointUnion hl).reindex _ _

variable {K : Type w} [CommRing K] {d : ℤ}

/-- Relabelling the boundaries of a relabelling gives a relabelling. -/
theorem chainClass_relabelling_reindex (h : BoundaryIso α β) (e : BoundaryIso α α')
    (f : BoundaryIso β β') :
    chainClass K d ((relabelling α β h.closed h.intervals).reindex e f) =
      chainClass K d (relabelling α' β' (e.symm.trans (h.trans f)).closed
        (e.symm.trans (h.trans f)).intervals) := by
  set k := h.trans f
  have hk : (relabelling α β h.closed h.intervals).reindex (BoundaryIso.refl α) f =
      relabelling α β' k.closed k.intervals := by
    rw [relabelling_eq_symmetryList, reindex_symmetryList, relabelling_eq_symmetryList]
  have e₁ : (relabelling α β h.closed h.intervals).reindex e f =
      (relabelling α β' k.closed k.intervals).reindex e.symm.symm (BoundaryIso.refl β') := by
    rw [← hk, reindex_reindex, BoundaryIso.symm_symm_eq, BoundaryIso.refl_trans,
      BoundaryIso.trans_refl]
  have hs : (relabelling α β' k.closed k.intervals).IsNodal :=
    isNodal_relabelling _ _ _ _ k.src_eq k.tgt_eq
  have hs' : (relabelling α' α e.symm.closed e.symm.intervals).IsNodal :=
    isNodal_relabelling _ _ _ _ e.symm.src_eq e.symm.tgt_eq
  rw [e₁, ← glueSum_relabelling_iso_left (K := K) (d := d) e.symm hs,
    glueSum_relabelling_iso_right k hs']
  exact chainClass_reindex_relabelling e.symm k

end CellList

variable (K : Type w) [CommRing K] (d : ℤ)

/-- A property of cells between sequences of intervals that does not see signs, is kept by gluing
and holds for permutations and for the discs beside intervals. -/
structure IsGenerationClosed
    (Q : ∀ a b : List (L × L), CellList (openBoundary a) (openBoundary b) → Prop) : Prop where
  upToSign : ∀ {a b : List (L × L)} {l l' : CellList (openBoundary a) (openBoundary b)},
    UpToSign K d l l' → Q a b l' → Q a b l
  glue : ∀ {a b c : List (L × L)} {l : CellList (openBoundary a) (openBoundary b)}
    {r : CellList (openBoundary b) (openBoundary c)},
    l.IsNodal → r.IsNodal → Q a b l → Q b c r → Q a c (openGlue l r)
  perm : ∀ {a b : List (L × L)} (σ : IntervalPerm a b), Q a b (relabelling (openBoundary a)
    (openBoundary b) σ.boundaryIso.closed σ.boundaryIso.intervals)
  disc : ∀ (a : List (L × L)) (g : Disc L), Q _ _ (g.cellBeside a)

variable {K d}

namespace IsGenerationClosed

variable {Q : ∀ a b : List (L × L), CellList (openBoundary a) (openBoundary b) → Prop}
  (hQ : IsGenerationClosed K d Q)
include hQ

/-- Equal chains have the property together. -/
theorem of_eq {a b : List (L × L)} {l l' : CellList (openBoundary a) (openBoundary b)}
    (hl' : l'.IsNodal) (e : chainClass K d l = chainClass K d l') (h : Q a b l') : Q a b l :=
  hQ.upToSign ⟨hl', 1, by simpa [chains_one_smul] using e⟩ h

/-- The property holds for every identification of sequences. -/
theorem iso {a b : List (L × L)} (e : BoundaryIso (openBoundary a) (openBoundary b)) :
    Q a b (relabelling _ _ e.closed e.intervals) := by
  obtain ⟨σ, rfl⟩ := e.exists_intervalPerm
  exact hQ.perm σ

/-- **Permuting boundaries keeps the property.** -/
theorem reindex {a a' b b' : List (L × L)} (e : BoundaryIso (openBoundary a) (openBoundary a'))
    (f : BoundaryIso (openBoundary b) (openBoundary b'))
    {l : CellList (openBoundary a) (openBoundary b)} (hl : l.IsNodal) (h : Q a b l) :
    Q a' b' (l.reindex e f) := by
  set i := BoundaryIso.refl (openBoundary a)
  set j := BoundaryIso.refl (openBoundary b')
  have hr : (relabelling (openBoundary b) (openBoundary b') f.closed f.intervals).IsNodal :=
    isNodal_relabelling _ _ _ _ f.src_eq f.tgt_eq
  have hl₁ := hl.reindex i f
  have h₁ : Q a b' (l.reindex i f) := by
    refine hQ.of_eq (hl.openGlue rfl hr) ?_ (hQ.glue hl hr h (hQ.iso f))
    rw [← glueSum_eq_chainClass K d rfl, glueSum_relabelling_iso_right f hl]
  have he : (relabelling (openBoundary a') (openBoundary a) e.symm.closed
      e.symm.intervals).IsNodal :=
    isNodal_relabelling _ _ _ _ e.symm.src_eq e.symm.tgt_eq
  refine hQ.of_eq (he.openGlue rfl hl₁) ?_ (hQ.glue he hl₁ (hQ.iso e.symm) h₁)
  rw [← glueSum_eq_chainClass K d rfl, glueSum_relabelling_iso_left e.symm hl₁,
    reindex_reindex, BoundaryIso.symm_symm_eq, BoundaryIso.refl_trans, BoundaryIso.trans_refl]

omit hQ in
/-- A cell glued beside strips is the composite of the two cells beside strips. -/
theorem upToSign_besideLeft_openGlue (e : List (L × L)) {a b c : List (L × L)}
    {l : CellList (openBoundary a) (openBoundary b)}
    {r : CellList (openBoundary b) (openBoundary c)} (hl : l.IsNodal) (hr : r.IsNodal) :
    UpToSign K d ((openGlue l r).besideLeft e)
      (openGlue (l.besideLeft e) (r.besideLeft e)) := by
  set I := relabelling (openBoundary e) (openBoundary e) (Equiv.refl _) (Equiv.refl _)
  have hI : I.IsNodal := isNodal_relabelling _ _ _ _ (fun _ => rfl) fun _ => rfl
  have hu : chainClass K d (openGlue (I.disjointUnion l) (I.disjointUnion r)) =
      (((I.degree d * r.degree d).negOnePow : ℤ) : K) •
        chainClass K d (I.disjointUnion (openGlue l r)) := by
    rw [← glueSum_eq_chainClass K d rfl, glueSum_disjointUnion hI hI hl hr,
      glueSum_relabelling_left hI, glueSum_eq_chainClass K d rfl, unionChains_chainClass]
  refine UpToSign.symm ((hl.besideLeft e).openGlue rfl (hr.besideLeft e))
    ⟨(hl.openGlue rfl hr).besideLeft e, (I.degree d * r.degree d).negOnePow, ?_⟩
  rw [CellList.besideLeft, CellList.besideLeft, openGlue_reindex]
  exact chainClass_reindex_congr _ _ hu

/-- The property holds for permutations beside strips. -/
theorem besideLeft_perm (e : List (L × L)) {a b : List (L × L)} (σ : IntervalPerm a b) :
    Q (e ++ a) (e ++ b) ((relabelling (openBoundary a) (openBoundary b) σ.boundaryIso.closed
      σ.boundaryIso.intervals).besideLeft e) := by
  refine hQ.of_eq ?_ ?_ (hQ.iso ((appendIso e a).symm.trans
    (((BoundaryIso.refl _).union σ.boundaryIso).trans (appendIso e b))))
  · exact isNodal_relabelling _ _ _ _ (BoundaryIso.src_eq _) (BoundaryIso.tgt_eq _)
  rw [← chainClass_relabelling_reindex, CellList.besideLeft]
  refine (chainClass_reindex_congr (c := (1 : K)) _ _ ?_).trans (chains_one_smul _)
  rw [chains_one_smul]
  exact chainClass_disjointUnion_relabelling (BoundaryIso.refl _) σ.boundaryIso

omit hQ in
/-- The union of the strips of two sequences is the strips of their concatenation, renamed. -/
theorem chainClass_strips_union (e a : List (L × L)) {γ γ' : OpenClosedBoundary L}
    (c : CellList γ γ') :
    chainClass K d (((relabelling (openBoundary e) (openBoundary e) (Equiv.refl _)
        (Equiv.refl _)).disjointUnion (relabelling (openBoundary a) (openBoundary a) (Equiv.refl _)
        (Equiv.refl _))).disjointUnion c) =
      chainClass K d (((relabelling (openBoundary (e ++ a)) (openBoundary (e ++ a)) (Equiv.refl _)
        (Equiv.refl _)).reindex (appendIso e a).symm (appendIso e a).symm).disjointUnion c) := by
  refine ((unionChains_chainClass _ c).symm.trans ?_).trans (unionChains_chainClass _ c)
  refine congrArg (fun x => unionChains K d _ _ _ _ x (chainClass K d c)) ?_
  refine (chainClass_disjointUnion_relabelling (BoundaryIso.refl (openBoundary e))
    (BoundaryIso.refl (openBoundary a))).trans ?_
  refine Eq.trans ?_ (chainClass_relabelling_reindex
    (BoundaryIso.refl (openBoundary (e ++ a))) (appendIso e a).symm (appendIso e a).symm).symm
  rw [BoundaryIso.symm_symm_eq, BoundaryIso.refl_trans, BoundaryIso.self_trans_symm,
    BoundaryIso.union_refl_refl]

/-- The property holds for a disc beside strips and further strips. -/
theorem besideLeft_disc (e a : List (L × L)) (g : Disc L) :
    Q _ _ ((g.cellBeside a).besideLeft e) := by
  set U := relabelling (openBoundary (e ++ a)) (openBoundary (e ++ a)) (Equiv.refl _)
    (Equiv.refl _)
  have hU : U.IsNodal := isNodal_relabelling _ _ _ _ (fun _ => rfl) fun _ => rfl
  set q := appendIso e a
  set F := ((((q.symm.union (BoundaryIso.refl (openBoundary g.source))).trans
    (BoundaryIso.assoc _ _ _)).trans ((BoundaryIso.refl (openBoundary e)).union
    (appendIso a g.source))).trans (appendIso e (a ++ g.source)))
  set G := ((((q.symm.union (BoundaryIso.refl (openBoundary g.target))).trans
    (BoundaryIso.assoc _ _ _)).trans ((BoundaryIso.refl (openBoundary e)).union
    (appendIso a g.target))).trans (appendIso e (a ++ g.target)))
  refine hQ.of_eq ((hU.disjointUnion g.isNodal_cell).reindex F G) ?_ ?_
  · have h₁ := chainClass_reindex_congr (c := (1 : K))
      (((BoundaryIso.refl (openBoundary e)).union (appendIso a g.source)).trans
        (appendIso e (a ++ g.source)))
      (((BoundaryIso.refl (openBoundary e)).union (appendIso a g.target)).trans
        (appendIso e (a ++ g.target)))
      ((chainClass_reindex_assoc (K := K) (d := d) (relabelling (openBoundary e) (openBoundary e)
        (Equiv.refl _) (Equiv.refl _)) (relabelling (openBoundary a) (openBoundary a)
        (Equiv.refl _) (Equiv.refl _)) g.cell).symm.trans (chains_one_smul _).symm)
    have h₂ := chainClass_reindex_congr (c := (1 : K))
      ((BoundaryIso.assoc _ _ _).trans
        (((BoundaryIso.refl (openBoundary e)).union (appendIso a g.source)).trans
          (appendIso e (a ++ g.source))))
      ((BoundaryIso.assoc _ _ _).trans
        (((BoundaryIso.refl (openBoundary e)).union (appendIso a g.target)).trans
          (appendIso e (a ++ g.target))))
      ((chainClass_strips_union (K := K) (d := d) e a g.cell).trans (chains_one_smul _).symm)
    simp only [chains_one_smul, reindex_reindex] at h₁ h₂
    rw [CellList.besideLeft, Disc.cellBeside, disjointUnion_reindex_right, reindex_reindex, h₁, h₂,
      disjointUnion_reindex_left, reindex_reindex]
    simp only [F, G, BoundaryIso.trans_assoc]
    rfl
  · have := hQ.reindex ((appendIso (e ++ a) g.source).symm.trans F)
      ((appendIso (e ++ a) g.target).symm.trans G) (g.isNodal_cellBeside _) (hQ.disc (e ++ a) g)
    rw [Disc.cellBeside, reindex_reindex] at this
    rw [← BoundaryIso.trans_assoc, ← BoundaryIso.trans_assoc] at this
    simp only [BoundaryIso.self_trans_symm, BoundaryIso.refl_trans] at this
    exact this

/-- **Holding beside any further intervals** is again such a property. -/
theorem beside : IsGenerationClosed K d fun a b l => ∀ e, Q (e ++ a) (e ++ b) (l.besideLeft e) where
  upToSign {a b l l'} h hq e := by
    obtain ⟨hl', s, hs⟩ := h
    refine hQ.upToSign ⟨hl'.besideLeft e, s, ?_⟩ (hq e)
    refine chainClass_reindex_congr _ _ ?_
    rw [← unionChains_chainClass, ← unionChains_chainClass, hs, map_smul]
  glue hl hr h h' e :=
    hQ.upToSign (upToSign_besideLeft_openGlue e hl hr)
      (hQ.glue (hl.besideLeft e) (hr.besideLeft e) (h e) (h' e))
  perm σ e := hQ.besideLeft_perm e σ
  disc a g e := hQ.besideLeft_disc e a g

end IsGenerationClosed

end ChainFactorization
