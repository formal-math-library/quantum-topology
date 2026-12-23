/-
The triangulation of a truncated ideal triangulation by chains of cells.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.TetPaths
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Collar
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Coordinates
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Weights
import Canon.Triangulation.Simplex

/-!
# The subdivided truncated triangulation

In an ideal triangulation every point of the truncated tetrahedra lies in a chamber, where an
order of the vertices sorts the coordinates.  The weights of the point on the sets of dimensions,
placed at the chains of cells of that chamber, do not depend on the order or on the tetrahedron,
and they identify the space with the realisation of the complex of chains.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.shapePoint`: the point of a simplex at a flag.
* `SpineCalculus.OneLoop.Truncated.triangulation`: the triangulation.

## Main results

* `SpineCalculus.OneLoop.Truncated.toHomeomorph_cellVec`: its map on a simplex.
-/

noncomputable section

open Finset Equiv Set TuraevViro TuraevViro.GluedTetrahedra
open SpineCalculus.Peripheral (tetMap tetMap_glue exists_tetMap_eq)

namespace SpineCalculus.OneLoop.Truncated

/-- Steps are read off from the point. -/
theorem ofDrops_injective : Function.Injective ofDrops := by
  intro a b h
  rw [ofDrops_eq, ofDrops_eq] at h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  simp at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp <;> linarith

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The point of the prism of weights `q` and height `t` at a flag. -/
def flagPoint (x : Flag T) {q : Fin 4 → ℝ} {t : ℝ} (h : IsPrismWeight q t) : M :=
  tetMap T x.1 ⟨_, h.mem_truncatedTetrahedron x.2 _⟩

/-- The point only sees the cells in its dimensions. -/
theorem flagPoint_eq_of_cls_eq {D : Finset (Fin 4)} {q : Fin 4 → ℝ} {t : ℝ}
    (h : IsPrismWeight q t) (hD : ∀ d, drop q t d ≠ 0 → d ∈ D) {x y : Flag T}
    (he : cls D x = cls D y) : flagPoint x h = flagPoint y h := by
  refine eq_of_cls_eq (fun x : Flag T => flagPoint x h) ?_ he
  rintro ⟨s, π⟩ ⟨s', π'⟩ (⟨hs, hσ⟩ | ⟨h3, hy⟩)
  · obtain rfl : s' = s := hs
    refine congrArg (tetMap T s') (Subtype.ext ?_)
    have := ofDrops_comp_eq (a := drop q t) (σ := π.symm * π') fun d hd i =>
      hσ d (hD d hd) i
    show ofDrops (drop q t) ∘ π.symm = ofDrops (drop q t) ∘ π'.symm
    funext i
    simpa [Perm.mul_apply] using congrFun this (π'.symm i)
  · obtain rfl := (Prod.ext_iff.1 hy).1
    obtain rfl := (Prod.ext_iff.1 hy).2
    refine tetMap_eq_of_glued T (b := π 3) rfl _ ?_ _ ?_
    · show ofDrops (drop q t) (π.symm (π 3)) = 0
      rw [Equiv.symm_apply_apply, ofDrops_eq]
      exact not_ne_iff.1 fun h' => h3 (hD 3 h')
    · funext i
      simp [crossFlag, Perm.mul_def]

/-- The weights on a shape give a point of the prism. -/
theorem isPrismWeight_shapeWeight {n : ℕ} (c : Shape n) {l : Fin (n + 1) → ℝ}
    (hl : l ∈ stdSimplex ℝ (Fin (n + 1))) :
    IsPrismWeight (dimWeight (shapeWeight c l)) (heightWeight (shapeWeight c l)) where
  nonneg d := by
    rw [dimWeight_shapeWeight]
    exact Finset.sum_nonneg fun i _ => by
      split_ifs <;> first | exact div_nonneg (hl.1 i) (by positivity) | exact le_rfl
  zero := by simp [dimWeight_shapeWeight]
  sum := by
    simp only [dimWeight_shapeWeight]
    rw [Finset.sum_comm, ← hl.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : ((c.1 i).1.erase 0).card ≠ 0 := by
      rw [Finset.card_ne_zero, Finset.nonempty_iff_ne_empty, ne_eq, Finset.erase_eq_empty_iff,
        not_or]
      exact ⟨(c.1 i).2.1.ne_empty, (c.1 i).2.2⟩
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hne)]
  height_nonneg := by
    rw [heightWeight_shapeWeight]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hl.1 i]
  height_le := by
    rw [heightWeight_shapeWeight, ← hl.2]
    exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hl.1 i]

/-- A step at a point of a simplex is in a set with weight, and conversely. -/
theorem drop_shapeWeight_ne_zero_iff {n : ℕ} (c : Shape n) {l : Fin (n + 1) → ℝ}
    (hl : l ∈ stdSimplex ℝ (Fin (n + 1))) (d : Fin 4) :
    drop (dimWeight (shapeWeight c l)) (heightWeight (shapeWeight c l)) d ≠ 0 ↔
      ∃ i, l i ≠ 0 ∧ d ∈ (c.1 i).1 := by
  rw [(isPrismWeight_shapeWeight c hl).drop_ne_zero_iff]
  split_ifs with hd
  · subst hd
    rw [heightWeight_shapeWeight, ← hl.2]
    constructor
    · intro h
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt h
      refine ⟨i, fun e => ?_, ?_⟩
      · simp [e] at hi
      · by_contra hm
        simp [hm] at hi
    · rintro ⟨i, hi, hm⟩
      refine Finset.sum_lt_sum (fun j _ => by split_ifs <;> simp [hl.1 j])
        ⟨i, Finset.mem_univ i, ?_⟩
      rw [if_pos hm]
      exact lt_of_le_of_ne (hl.1 i) (Ne.symm hi)
  · rw [dimWeight_shapeWeight, ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
      split_ifs <;> first | exact div_nonneg (hl.1 i) (by positivity) | exact le_rfl]
    push Not
    refine exists_congr fun i => ?_
    by_cases hm : d ∈ (c.1 i).1
    · have hne : (((c.1 i).1.erase 0).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨d, Finset.mem_erase.2 ⟨hd, hm⟩⟩)
      simp only [Finset.mem_univ, true_and, if_pos (Finset.mem_erase.2 ⟨hd, hm⟩), ne_eq,
        div_eq_zero_iff, hne, or_false, hm, and_true]
    · simp [hm]

/-- The point of a simplex at a flag. -/
def shapePoint {n : ℕ} (c : Shape n) (x : Flag T) (l : stdSimplex ℝ (Fin (n + 1))) : M :=
  flagPoint x (isPrismWeight_shapeWeight c l.2)

/-- The point of a simplex depends continuously on the weights. -/
theorem continuous_shapePoint {n : ℕ} (c : Shape n) (x : Flag T) :
    Continuous (shapePoint c x) := by
  refine (tetMap T x.1).continuous.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  have hq : ∀ d, Continuous fun l : stdSimplex ℝ (Fin (n + 1)) =>
      dimWeight (shapeWeight c l.1) d := fun d => by
    simp only [dimWeight_shapeWeight]
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact ((continuous_apply j).comp continuous_subtype_val).div_const _
    · exact continuous_const
  have ht : Continuous fun l : stdSimplex ℝ (Fin (n + 1)) =>
      heightWeight (shapeWeight c l.1) := by
    simp only [heightWeight_shapeWeight]
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact continuous_const
    · exact (continuous_apply j).comp continuous_subtype_val
  simp only [Function.comp_apply, ofDrops, drop, layer]
  refine continuous_finsetSum _ fun d _ => ?_
  split_ifs <;> fun_prop

/-- The vertex weights of a simplex, as a vector on the numbered vertices. -/
def cellVec {n : ℕ} (a : Cell T n) (l : Fin (n + 1) → ℝ) : Fin (numVertex T) → ℝ :=
  fun j => ∑ i, if number T (a.vertex i) = j then l i else 0

/-- The vertex weights lie in the face of the simplex. -/
theorem cellVec_mem_closedFace {n : ℕ} (a : Cell T n) {l : Fin (n + 1) → ℝ}
    (hl : l ∈ stdSimplex ℝ (Fin (n + 1))) :
    cellVec a l ∈ AbstractSimplicialComplex.closedFace a.support := by
  refine ⟨⟨fun j => Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hl.1 i], ?_⟩,
    fun j hj => Finset.sum_eq_zero fun i _ => if_neg fun e => hj ?_⟩
  · simp only [cellVec]
    rw [Finset.sum_comm, ← hl.2]
    exact Finset.sum_congr rfl fun i _ => by simp
  · exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩

/-- Every point of a face is a vector of vertex weights. -/
theorem exists_cellVec_eq {n : ℕ} (a : Cell T n) {w : Fin (numVertex T) → ℝ}
    (hw : w ∈ AbstractSimplicialComplex.closedFace a.support) :
    ∃ l ∈ stdSimplex ℝ (Fin (n + 1)), cellVec a l = w := by
  classical
  have hinj := (strictMono_number_vertex a).injective
  refine ⟨fun i => w (number T (a.vertex i)), ⟨fun i => hw.1.1 _, ?_⟩, funext fun j => ?_⟩
  · rw [← Finset.sum_image (f := w) hinj.injOn, ← hw.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hw.2 j hj
  · by_cases hj : j ∈ a.support
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      rw [cellVec, Finset.sum_eq_single i (fun k _ hk => if_neg fun e => hk (hinj e))
        (by simp), if_pos rfl]
    · rw [hw.2 j hj]
      exact Finset.sum_eq_zero fun i _ =>
        if_neg fun e => hj (Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩)

/-- The vertex weights are the weights of the sets at the chains of the flag. -/
theorem cellVec_number {n : ℕ} (c : Shape n) (x : Flag T) (l : Fin (n + 1) → ℝ) (v : Vertex T) :
    cellVec (cellAt c x) l (number T v) =
      open Classical in if v.2 = cls v.1.1 x then shapeWeight c l v.1.1 else 0 := by
  classical
  obtain ⟨D, q⟩ := v
  simp only [cellVec, shapeWeight, vertex_cellAt, EmbeddingLike.apply_eq_iff_eq]
  split_ifs with hq
  · subst hq
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c.1 i = D
    · subst h; simp
    · rw [if_neg fun e => h (congrArg Sigma.fst e), if_neg fun e => h (Subtype.ext e)]
  · refine Finset.sum_eq_zero fun i _ => if_neg fun e => hq ?_
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e
    exact (eq_of_heq e').symm

variable (hI : ∀ t a, T.ideal t a)

/-- A sorting of the coordinates, from the largest down. -/
private def sortDown (y : Fin 4 → ℝ) : Perm (Fin 4) :=
  Tuple.sort fun i => -y i

/-- The sorting puts the coordinates in decreasing order. -/
private theorem antitone_comp_sortDown (y : Fin 4 → ℝ) : Antitone (y ∘ sortDown y) :=
  fun _ _ h => neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -y i) h)

include hI in
/-- A point sorted has weights and a height. -/
private theorem exists_weights {t : T.Tet} (y : TuraevViro.truncatedTetrahedron (T.ideal t)) :
    ∃ p : (Fin 4 → ℝ) × ℝ, IsPrismWeight p.1 p.2 ∧
      ofDrops (drop p.1 p.2) = y.1 ∘ sortDown y.1 := by
  obtain ⟨q, s, h⟩ := exists_drop_eq (x := y.1 ∘ sortDown y.1)
    ⟨fun i => y.2.1.1 _, (Equiv.sum_comp (sortDown y.1) y.1).trans y.2.1.2⟩
    (antitone_comp_sortDown y.1) (y.2.2 _ (hI t _))
  exact ⟨(q, s), h⟩

open Classical in
/-- The weight of a point at a vertex. -/
private def vertexWeight (p : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t))
    (v : Vertex T) : ℝ :=
  if v.2 = cls v.1.1 (p.1, sortDown p.2.1) then
    setWeight (exists_weights hI p.2).choose.1 (exists_weights hI p.2).choose.2 v.1.1
  else 0

/-- The weights are those at any order that sorts the point. -/
private theorem vertexWeight_eq {p : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)}
    {π : Perm (Fin 4)} {q : Fin 4 → ℝ} {s : ℝ} (h : IsPrismWeight q s)
    (hy : ofDrops (drop q s) = p.2.1 ∘ π) (v : Vertex T) :
    vertexWeight hI p v =
      open Classical in if v.2 = cls v.1.1 (p.1, π) then setWeight q s v.1.1 else 0 := by
  classical
  obtain ⟨h', hy'⟩ := (exists_weights hI p.2).choose_spec
  have hsame : p.2.1 ∘ π = p.2.1 ∘ sortDown p.2.1 := comp_eq_comp_of_antitone
    (hy ▸ antitone_ofDrops h.drop_nonneg) (antitone_comp_sortDown _)
  obtain ⟨e1, e2⟩ := eq_of_drop_eq h' h (ofDrops_injective (hy'.trans (hsame.symm.trans hy.symm)))
  rw [vertexWeight, e1, e2]
  by_cases hw : setWeight q s v.1.1 = 0
  · simp [hw]
  suffices cls v.1.1 (p.1, sortDown p.2.1) = cls v.1.1 (p.1, π) by rw [this]
  refine cls_eq_of_step (Or.inl ⟨rfl, fun d hd i => ?_⟩)
  refine level_iff_of_antitone h.drop_nonneg (hsame.symm.trans hy.symm)
    (hy ▸ antitone_ofDrops h.drop_nonneg) ?_ i
  obtain ⟨c, l, hl, hl1, hq, hs⟩ :=
    exists_shape_weights h.nonneg h.zero h.sum h.height_nonneg h.height_le
  subst hq hs
  rw [setWeight_eq (isChainWeight_shapeWeight c hl)] at hw
  obtain ⟨j, hj⟩ := exists_of_shapeWeight_ne_zero hw
  rw [← hj, shapeWeight_apply] at hw
  exact (drop_shapeWeight_ne_zero_iff c ⟨hl, hl1⟩ d).2 ⟨j, hw, hj ▸ hd⟩

/-- Glued points have one weight. -/
private theorem vertexWeight_eq_of_glue {p p' : Σ t : T.Tet, TuraevViro.truncatedTetrahedron
    (T.ideal t)}
    (hg : GlueStep T.side T.perm T.ideal p p') : vertexWeight hI p = vertexWeight hI p' := by
  classical
  obtain ⟨f, ht, h0, ht', hy'⟩ := hg
  obtain ⟨t, y⟩ := p
  obtain ⟨t', y'⟩ := p'
  dsimp only at ht h0 ht' hy'
  subst ht ht'
  set b := (T.side (f, false)).2 with hb
  -- an order that sorts the point and ends at the apex
  set π := sortDown y.1 * swap 3 ((sortDown y.1).symm b) with hπ
  have hπ3 : π 3 = b := by simp [hπ]
  have hmin : y.1 (sortDown y.1 3) = 0 := by
    refine le_antisymm ?_ (y.2.1.1 _)
    have := antitone_comp_sortDown y.1 (Fin.le_last ((sortDown y.1).symm b))
    simpa [h0] using this
  have hsort : y.1 ∘ π = y.1 ∘ sortDown y.1 := by
    funext i
    simp only [hπ, Function.comp_apply, Perm.mul_apply, swap_apply_def]
    split_ifs with h1 h2
    · simp [h1, hmin, h0]
    · simp [h2, hmin, h0]
    · rfl
  obtain ⟨hq, hy⟩ := (exists_weights hI y).choose_spec
  set q := (exists_weights hI y).choose.1
  set s := (exists_weights hI y).choose.2
  funext v
  rw [vertexWeight_eq hI (p := ⟨_, y⟩) (π := π) hq (hy.trans hsort.symm),
    vertexWeight_eq hI (p := ⟨_, y'⟩) (π := T.perm f * π) hq (by
      show _ = y'.1 ∘ ⇑(T.perm f * π)
      rw [hy', hy.trans hsort.symm]
      funext i
      simp)]
  have hcross : crossFlag ((T.side (f, false)).1, π) = ((T.side (f, true)).1, T.perm f * π) := by
    simp [crossFlag, hπ3, hb, T.neighbourSide_side_false, T.gluingPerm_side_false]
  by_cases hw : setWeight q s v.1.1 = 0
  · simp [hw]
  have h3 : 3 ∉ v.1.1 := by
    intro h3
    obtain ⟨c, l, hl, hl1, hq', hs'⟩ :=
      exists_shape_weights hq.nonneg hq.zero hq.sum hq.height_nonneg hq.height_le
    rw [← hq', ← hs', setWeight_eq (isChainWeight_shapeWeight c hl)] at hw
    obtain ⟨j, hj⟩ := exists_of_shapeWeight_ne_zero hw
    rw [← hj, shapeWeight_apply] at hw
    have hdrop := (drop_shapeWeight_ne_zero_iff c ⟨hl, hl1⟩ 3).2 ⟨j, hw, hj ▸ h3⟩
    rw [hq', hs'] at hdrop
    refine hdrop ?_
    have := congrFun (hy.trans hsort.symm) 3
    rwa [ofDrops_eq, Function.comp_apply, hπ3, h0] at this
  rw [← hcross, cls_crossFlag h3]

/-- The weights of a point of the space. -/
private def weightMap (m : M) : Fin (numVertex T) → ℝ := fun j =>
  Quot.lift (fun p => vertexWeight hI p) (fun _ _ h => vertexWeight_eq_of_glue hI h)
    (T.homeo.symm m) ((number T).symm j)

/-- The weights of the point of a simplex are those of the simplex. -/
private theorem weightMap_shapePoint {n : ℕ} (c : Shape n) (x : Flag T)
    (l : stdSimplex ℝ (Fin (n + 1))) :
    weightMap hI (shapePoint c x l) = cellVec (cellAt c x) l.1 := by
  classical
  funext j
  obtain ⟨v, rfl⟩ := (number T).surjective j
  have h := isPrismWeight_shapeWeight c l.2
  rw [weightMap, Equiv.symm_apply_apply, cellVec_number,
    show T.homeo.symm (shapePoint c x l) = Quot.mk _
      ⟨x.1, ⟨_, h.mem_truncatedTetrahedron x.2 (T.ideal x.1)⟩⟩ from T.homeo.symm_apply_apply _]
  refine (vertexWeight_eq hI (π := x.2) h (funext fun i => by simp) v).trans ?_
  rw [setWeight_eq (isChainWeight_shapeWeight c l.2.1)]

include hI in
/-- The simplices of four sets cover the space. -/
theorem exists_shapePoint_eq (m : M) :
    ∃ (c : Shape 3) (x : Flag T) (l : stdSimplex ℝ (Fin 4)), shapePoint c x l = m := by
  obtain ⟨t, y, rfl⟩ := exists_tetMap_eq T m
  obtain ⟨⟨q, s⟩, h, hy⟩ := exists_weights hI y
  obtain ⟨c, l, hl, hl1, rfl, rfl⟩ :=
    exists_shape_weights h.nonneg h.zero h.sum h.height_nonneg h.height_le
  refine ⟨c, (t, sortDown y.1), ⟨l, hl, hl1⟩, congrArg (tetMap T t) (Subtype.ext ?_)⟩
  show ofDrops _ ∘ (sortDown y.1).symm = y.1
  rw [hy, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- Points with the same weights are equal. -/
private theorem weightMap_injective : Function.Injective (weightMap hI) := by
  classical
  intro m₁ m₂ he
  obtain ⟨c, x, l, rfl⟩ := exists_shapePoint_eq hI m₁
  obtain ⟨c', x', l', rfl⟩ := exists_shapePoint_eq hI m₂
  rw [weightMap_shapePoint, weightMap_shapePoint] at he
  have hv : ∀ v : Vertex T, (if v.2 = cls v.1.1 x then shapeWeight c l.1 v.1.1 else 0) =
      if v.2 = cls v.1.1 x' then shapeWeight c' l'.1 v.1.1 else 0 := fun v =>
    (cellVec_number c x l.1 v).symm.trans
      ((congrFun he (number T v)).trans (cellVec_number c' x' l'.1 v))
  have hW : shapeWeight c l.1 = shapeWeight c' l'.1 := by
    funext D
    by_cases hD : D.Nonempty ∧ D ≠ {0}
    · have h1 := hv ⟨⟨D, hD⟩, cls D x⟩
      have h2 := hv ⟨⟨D, hD⟩, cls D x'⟩
      simp only [if_true] at h1 h2
      by_cases e : cls D x = cls D x'
      · rwa [if_pos e] at h1
      · rw [if_neg e] at h1
        rw [if_neg (Ne.symm e)] at h2
        rw [h1, ← h2]
    · have : ∀ (k : Shape 3) (m : Fin 4 → ℝ), shapeWeight k m D = 0 := fun k m =>
        by_contra fun h => hD (by
          obtain ⟨i, rfl⟩ := exists_of_shapeWeight_ne_zero h
          exact (k.1 i).2)
      rw [this, this]
  -- the largest set with weight
  have hne : (Finset.univ.filter fun i => l.1 i ≠ 0).Nonempty := by
    by_contra hn
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, not_not] at hn
    exact zero_ne_one ((Finset.sum_eq_zero fun i hi => hn hi).symm.trans l.2.2)
  set i₀ := (Finset.univ.filter fun i => l.1 i ≠ 0).min' hne
  have hi₀ : l.1 i₀ ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have hcl : cls (c.1 i₀).1 x = cls (c.1 i₀).1 x' := by
    by_contra e
    have h1 := hv ⟨c.1 i₀, cls _ x⟩
    rw [if_pos rfl, if_neg e, shapeWeight_apply] at h1
    exact hi₀ h1
  have key : ∀ (q : Fin 4 → ℝ) (s : ℝ) (h : IsPrismWeight q s),
      q = dimWeight (shapeWeight c l.1) →
      s = heightWeight (shapeWeight c l.1) → flagPoint x h = flagPoint x' h := by
    rintro q s h rfl rfl
    refine flagPoint_eq_of_cls_eq h (fun d hd => ?_) hcl
    obtain ⟨i, hi, hdi⟩ := (drop_shapeWeight_ne_zero_iff c l.2 d).1 hd
    exact c.2.antitone (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)) hdi
  have hp := isPrismWeight_shapeWeight c' l'.2
  show flagPoint x _ = flagPoint x' hp
  rw [← key _ _ hp (by rw [hW]) (by rw [hW])]
  congr 1 <;> rw [hW]

/-- The weights depend continuously on the point: preimages of closed sets are images of compact
sets. -/
private theorem continuous_weightMap : Continuous (weightMap hI) := by
  have := SpineCalculus.t2Space T
  rw [continuous_iff_isClosed]
  intro C hC
  have : weightMap hI ⁻¹' C = ⋃ p : Shape 3 × Flag T,
      shapePoint p.1 p.2 '' {l | cellVec (cellAt p.1 p.2) l.1 ∈ C} := by
    ext m
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hm
      obtain ⟨c, x, l, rfl⟩ := exists_shapePoint_eq hI m
      exact ⟨(c, x), l, by rwa [← weightMap_shapePoint hI], rfl⟩
    · rintro ⟨p, l, hl, rfl⟩
      rwa [weightMap_shapePoint]
  rw [this]
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  refine isClosed_iUnion_of_finite fun p => (IsCompact.image ?_
      (continuous_shapePoint _ _)).isClosed
  refine (hC.preimage (continuous_pi fun j => ?_)).isCompact
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact (continuous_apply i).comp continuous_subtype_val
  · exact continuous_const

/-- The weights of a point lie in a simplex. -/
private theorem weightMap_mem (m : M) :
    weightMap hI m ∈ ⋃ s ∈ faces T, AbstractSimplicialComplex.closedFace s := by
  obtain ⟨c, x, l, rfl⟩ := exists_shapePoint_eq hI m
  rw [weightMap_shapePoint]
  exact Set.mem_biUnion ⟨3, cellAt c x, rfl⟩ (cellVec_mem_closedFace _ l.2)

/-- The space and the realisation of the complex of chains. -/
private def spaceEquiv :
    M ≃ ↥(⋃ s ∈ faces T, AbstractSimplicialComplex.closedFace s) :=
  Equiv.ofBijective (fun m => ⟨weightMap hI m, weightMap_mem hI m⟩)
    ⟨fun _ _ h => weightMap_injective hI (congrArg Subtype.val h), by
      rintro ⟨w, hw⟩
      simp only [Set.mem_iUnion] at hw
      obtain ⟨_, ⟨n, a, rfl⟩, hw⟩ := hw
      obtain ⟨l, hl, rfl⟩ := exists_cellVec_eq a hw
      obtain ⟨c, q⟩ := a
      obtain ⟨x, rfl⟩ := cls_surjective _ q
      exact ⟨shapePoint c x ⟨l, hl⟩, Subtype.ext (weightMap_shapePoint hI c x ⟨l, hl⟩)⟩⟩

/-- **The triangulation of the space by chains of cells.** -/
abbrev triangulation : TriangulationB M where
  numVertices := numVertex T
  faces := faces T
  nonempty_of_mem := nonempty_of_mem_faces
  down_closed := mem_faces_of_subset
  singleton_mem := singleton_mem_faces
  toHomeomorph :=
    haveI := TuraevViro.GluedTetrahedra.compactSpace T
    (Continuous.homeoOfEquivCompactToT2 (f := spaceEquiv hI)
      ((continuous_weightMap hI).subtype_mk _)).symm

/-- The simplices of the triangulation are finitely many. -/
instance (T : GluedTetrahedra M) (n : ℕ) :
    Fintype {s : Finset (Fin (numVertex T)) // s ∈ faces T ∧ s.card = n + 1} :=
  Fintype.ofFinite _

/-- The triangulation sends the vertex weights of a simplex to its point. -/
theorem toHomeomorph_cellVec {n : ℕ} (c : Shape n) (x : Flag T) (l : stdSimplex ℝ (Fin (n + 1)))
    (h : cellVec (cellAt c x) l.1 ∈ ⋃ s ∈ faces T, AbstractSimplicialComplex.closedFace s) :
    (triangulation hI).toHomeomorph ⟨_, h⟩ = shapePoint c x l :=
  (spaceEquiv hI).symm_apply_eq.2 (Subtype.ext (weightMap_shapePoint hI c x l).symm)

end SpineCalculus.OneLoop.Truncated

end
