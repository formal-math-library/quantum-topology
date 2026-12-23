/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.System
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarTwice
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.MovedCycle
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Image

/-!
# Pinched collars under the incoming end

Patterns laid over the incoming end of a bordism, one point over each point except where their
collars have no thickness, leave room for their collars when a system of the bordism is moved up
the collar of that end.  When the triangles of the patterns are free faces of the system with
their signs, the joined system is glued and oriented, with the same free faces.

## Main definitions

* `FieldTheoryResults.RimSystem.IsLensCover`: patterns laid over a closed surface.
* `FieldTheoryResults.RimSystem.lensMap`, `lensSystem`: their collars in the bordism.

## Main results

* `FieldTheoryResults.RimSystem.IsLensCover.exists_lens`: the joined system and its seam.
-/

open Function Set Manifold Topology AlgebraicTopology
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.Orbifold (freeFaces faceMapping)
open FieldTheoryResults.PinchCollar (Pattern)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} (V : BordismB Y₀ Y₁) {ι : Type}
  {D : ι → Type} [∀ c, TopologicalSpace (D c)] [∀ c, T2Space (D c)]
  (Pt : ∀ c, Pattern (D c)) (j : ∀ c, C(D c, Y₀.carrier))

/-- The height in the bordism of a point of the collar of a pattern. -/
def lensHeight (c : ι) (z : (Pt c).Space) : ℝ :=
  ((Pt c).moved z.1.1 - z.1.2) / ((Pt c).moved z.1.1 + 1)

/-- The collar of a pattern in the collar of the incoming end, its outer end on that end. -/
def lensMap (c : ι) : C((Pt c).Space, V.carrier) where
  toFun z := V.inCollar (halfLineMk (lensHeight Pt c z), j c z.1.1)
  continuous_toFun := by
    have hx : Continuous fun z : (Pt c).Space => z.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hm : Continuous fun z : (Pt c).Space => (Pt c).moved z.1.1 :=
      (Pt c).moved.continuous.comp hx
    refine V.isOpenEmbedding_inCollar.continuous.comp
      ((continuous_halfLineMk.comp ?_).prodMk ((j c).continuous.comp hx))
    exact (hm.sub (continuous_snd.comp continuous_subtype_val)).div (hm.add continuous_const)
      fun z => (add_pos_of_nonneg_of_pos ((Pt c).moved_mem _).1 one_pos).ne'

/-- The height lies below one. -/
theorem lensHeight_mem (c : ι) (z : (Pt c).Space) :
    0 ≤ lensHeight Pt c z ∧ lensHeight Pt c z < 1 := by
  have h₁ : 0 < (Pt c).moved z.1.1 + 1 :=
    add_pos_of_nonneg_of_pos ((Pt c).moved_mem _).1 one_pos
  exact ⟨div_nonneg (sub_nonneg.2 z.2.2) h₁.le, (div_lt_one h₁).2 (by linarith [z.2.1])⟩

/-- Over the inner points of a triangle a collar is thick. -/
theorem moved_tri_pos (c : ι) (i : Fin (Pt c).card) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ r, q r ≠ 0) : 0 < (Pt c).moved ((Pt c).tri i q) := by
  rw [(Pt c).moved_tri]
  obtain ⟨v, hv⟩ := (Pt c).exists_corner i
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hv
  have hpos : 0 < q k := (stdSimplex.zero_le q k).lt_of_ne' (hq k)
  have h₀ := (Pt c).cornerValue_nonneg false (i, q)
  have h₁ := (Pt c).cornerValue_nonneg true (i, q)
  cases v <;> rw [(Pt c).cornerValue_of_corner hk] at * <;> linarith

/-- The part of the boundary without depth. -/
def lensRest (δ : C(Y₀.carrier, ℝ)) : Set V.carrier :=
  V.inEnd '' {y | δ y = 0} ∪ range V.outEnd

/-- Patterns laid over a closed surface: they cover it off the closed set `Z` and meet each other
and `Z` only where their collars have no thickness. -/
structure IsLensCover (Z : Set Y₀.carrier) : Prop where
  isClosed : IsClosed Z
  /-- The patterns cover the surface off the closed set. -/
  cover : ∀ y ∉ Z, ∃ c x, j c x = y
  /-- Points over the closed set have no thickness over them. -/
  moved_eq_zero : ∀ c x, j c x ∈ Z → (Pt c).moved x = 0
  /-- Different points over one point have no thickness over them. -/
  eq_or_moved : ∀ c x c' x', j c x = j c' x' → (⟨c, x⟩ : Σ c, D c) = ⟨c', x'⟩ ∨
    (Pt c).moved x = 0 ∧ (Pt c').moved x' = 0

/-- **A depth for the collars** of patterns over a closed surface. -/
structure IsLensDepth (Z : Set Y₀.carrier) (δ : C(Y₀.carrier, ℝ)) : Prop where
  eq : ∀ c x, δ (j c x) = (Pt c).moved x / ((Pt c).moved x + 1)
  eq_zero : ∀ y ∈ Z, δ y = 0

variable {V Pt j} {Z : Set Y₀.carrier} {δ : C(Y₀.carrier, ℝ)}

namespace IsLensCover

/-- The depth left to the collars. -/
theorem exists_depth [Finite ι] [∀ c, CompactSpace (D c)] (hj : IsLensCover Pt j Z) :
    ∃ δ, IsLensDepth Pt j Z δ := by
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hj.isClosed.isCompact
  let p : C((Σ c, D c) ⊕ Z, Y₀.carrier) := ⟨Sum.elim (fun z => j z.1 z.2) Subtype.val,
    (continuous_sigma fun c => (j c).2).sumElim continuous_subtype_val⟩
  let f : C((Σ c, D c) ⊕ Z, ℝ) :=
    ⟨Sum.elim (fun z => (Pt z.1).moved z.2 / ((Pt z.1).moved z.2 + 1)) fun _ => 0,
      (continuous_sigma fun c => ((Pt c).moved.continuous).div
        ((Pt c).moved.continuous.add continuous_const) fun x =>
          (add_pos_of_nonneg_of_pos ((Pt c).moved_mem x).1 one_pos).ne').sumElim continuous_const⟩
  have hp : IsQuotientMap p := IsQuotientMap.of_surjective_continuous (fun y => by
    by_cases hy : y ∈ Z
    · exact ⟨.inr ⟨y, hy⟩, rfl⟩
    · obtain ⟨c, x, hx⟩ := hj.cover y hy
      exact ⟨.inl ⟨c, x⟩, hx⟩) p.continuous
  have h0 : ∀ {z : Σ c, D c} {y : Z}, j z.1 z.2 = y → f (.inl z) = 0 := fun {z y} e => by
    show (Pt z.1).moved z.2 / ((Pt z.1).moved z.2 + 1) = 0
    rw [hj.moved_eq_zero _ _ (e ▸ y.2), zero_div]
  have hf : FactorsThrough f p := by
    rintro (z | y) (z' | y') e
    · rcases hj.eq_or_moved z.1 z.2 z'.1 z'.2 e with h | ⟨h, h'⟩
      · exact congrArg (f ∘ Sum.inl) h
      · show (Pt z.1).moved z.2 / ((Pt z.1).moved z.2 + 1) =
          (Pt z'.1).moved z'.2 / ((Pt z'.1).moved z'.2 + 1)
        rw [h, h']
    · exact h0 e
    · exact (h0 e.symm).symm
    · rfl
  exact ⟨hp.lift f hf, fun c x => congrFun (congrArg (⇑) (hp.lift_comp f hf)) (.inl ⟨c, x⟩),
    fun y hy => congrFun (congrArg (⇑) (hp.lift_comp f hf)) (.inr ⟨y, hy⟩)⟩

/-- The depth is not negative and below one. -/
theorem depth_mem (hj : IsLensCover Pt j Z) (hδ : IsLensDepth Pt j Z δ) (y : Y₀.carrier) :
    0 ≤ δ y ∧ δ y < 1 := by
  by_cases hy : y ∈ Z
  · rw [hδ.eq_zero y hy]
    exact ⟨le_rfl, one_pos⟩
  · obtain ⟨c, x, rfl⟩ := hj.cover y hy
    have h₁ := ((Pt c).moved_mem x).1
    have h₂ : 0 < (Pt c).moved x + 1 := by linarith
    rw [hδ.eq]
    exact ⟨div_nonneg h₁ h₂.le, (div_lt_one h₂).2 (by linarith)⟩

/-- Points of the collars with one image in the bordism. -/
theorem eq_or_eq_zero (hj : IsLensCover Pt j Z) {c c' : ι} {z : (Pt c).Space} {z' : (Pt c').Space}
    (e : lensMap V Pt j c z = lensMap V Pt j c' z') :
    (⟨c, z⟩ : Σ c, (Pt c).Space) = ⟨c', z'⟩ ∨ (Pt c).moved z.1.1 = 0 ∧ z.1.2 = 0 := by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (V.injective_inCollar e)
  rcases hj.eq_or_moved c z.1.1 c' z'.1.1 e₂ with h | ⟨h, -⟩
  · obtain ⟨rfl, hx⟩ := Sigma.mk.inj h
    have hh := congrArg halfLineCoord e₁
    rw [halfLineCoord_mk_of_nonneg (lensHeight_mem Pt c z).1,
      halfLineCoord_mk_of_nonneg (lensHeight_mem Pt c z').1] at hh
    simp only [lensHeight, ← eq_of_heq hx,
      div_left_inj' (add_pos_of_nonneg_of_pos ((Pt c).moved_mem z.1.1).1 one_pos).ne',
      sub_right_inj] at hh
    exact .inl (Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq hx) hh))))
  · exact .inr ⟨h, le_antisymm (z.2.2.trans_eq h) z.2.1⟩

/-- Open tetrahedra and faces of the collars are alone over their points. -/
theorem isAlone (hj : IsLensCover Pt j Z) (after : Bool → Bool) :
    IsAlone (fun c => (Pt c).collarSystem after) (lensMap V Pt j) := by
  intro c t y hy c' v e
  rcases hj.eq_or_eq_zero e.symm with h | ⟨h, -⟩
  · exact h.symm
  exfalso
  change (Pt c).moved (((Pt c).cellPoint after ((Pt c).cornerIndex.symm t) y).1).1 = 0 at h
  rw [(Pt c).cellPoint_coe] at h
  dsimp only at h
  rw [(Pt c).moved_tri] at h
  have h₀ := (Pt c).cornerValue_nonneg false
    (((Pt c).cornerIndex.symm t).1.2.1,
      stdSimplex.map ((Pt c).cornerIndex.symm t).1.2.2.predAbove y)
  have h₁ := (Pt c).cornerValue_nonneg true
    (((Pt c).cornerIndex.symm t).1.2.1,
      stdSimplex.map ((Pt c).cornerIndex.symm t).1.2.2.predAbove y)
  have hpos := (Pt c).cornerValue_pos ((Pt c).cornerIndex.symm t) hy
  revert hpos
  cases ((Pt c).cornerIndex.symm t).1.1 <;> intro hpos <;> linarith

end IsLensCover

variable [Fintype ι]

/-- The collars of the patterns as a system in the bordism. -/
abbrev lensSystem (hj : IsLensCover Pt j Z) (after : Bool → Bool) :
    TetraSystem (imageSet (lensMap V Pt j))
      {w | ∃ c, ∃ v ∈ (Pt c).ends, toImage (lensMap V Pt j) c v = w} :=
  imageSystem (fun c => (Pt c).collarSystem after) (lensMap V Pt j) (hj.isAlone after)

/-- The inclusion of the union of the images. -/
def imageIncl {W : Type} [TopologicalSpace W] {V : ι → Type} [∀ c, TopologicalSpace (V c)]
    (j : ∀ c, C(V c, W)) : C(imageSet j, W) :=
  ⟨Subtype.val, continuous_subtype_val⟩

namespace IsLensCover

variable (hj : IsLensCover Pt j Z) (after : Bool → Bool)

/-- A face of the collar of one pattern, among all. -/
def lensFace (c : ι) (a : Fin ((Pt c).collarSystem after).card × Fin 4) :
    Fin (lensSystem (V := V) hj after).card × Fin 4 :=
  (imageIndex (fun c => (Pt c).collarSystem after) ⟨c, a.1⟩, a.2)

/-- A tetrahedron of the collars in the bordism. -/
theorem cell_lensSystem (c : ι) (t : Fin ((Pt c).collarSystem after).card)
    (y : stdSimplex ℝ (Fin 4)) :
    imageIncl (lensMap V Pt j) ((lensSystem hj after).cell
        (imageIndex (fun c => (Pt c).collarSystem after) ⟨c, t⟩) y) =
      lensMap V Pt j c (((Pt c).collarSystem after).cell t y) :=
  congrArg (fun f : C(stdSimplex ℝ (Fin 4), imageSet (lensMap V Pt j)) => (f y).1)
    (imageCell_index (fun c => (Pt c).collarSystem after) (lensMap V Pt j) c t)

/-- Such a face is free, lies over and has the sign of the face it comes from. -/
theorem lensFace_spec (c : ι) {a : Fin ((Pt c).collarSystem after).card × Fin 4}
    (ha : ((Pt c).collarSystem after).mate a = none) :
    (lensSystem (V := V) hj after).mate (hj.lensFace after c a) = none ∧
      (∀ q, (imageIncl (lensMap V Pt j))
          (faceMapping (lensSystem hj after) (hj.lensFace after c a) q) =
        lensMap V Pt j c (faceMapping ((Pt c).collarSystem after) a q)) ∧
      (lensSystem (V := V) hj after).outgoing (hj.lensFace after c a) =
        ((Pt c).collarSystem after).outgoing a := by
  refine ⟨?_, fun q => hj.cell_lensSystem after c a.1 _, ?_⟩
  · exact (imageMate_index (fun c => (Pt c).collarSystem after) a).trans (by rw [ha]; rfl)
  · simp only [TetraSystem.outgoing, lensFace, lensSystem, imageSystem]
    rw [Equiv.symm_apply_apply]

/-- Every free face of the collars is the inner or the outer copy of a triangle. -/
theorem exists_eq_lensFace {a : Fin (lensSystem (V := V) hj after).card × Fin 4}
    (ha : (lensSystem hj after).mate a = none) : ∃ c i,
      a = hj.lensFace after c ((Pt c).innerFace after i) ∨
      a = hj.lensFace after c ((Pt c).outerFace after i) := by
  obtain ⟨t, l⟩ := a
  obtain ⟨⟨c, t⟩, rfl⟩ := (imageIndex fun c => (Pt c).collarSystem after).surjective t
  have h : ((Pt c).collarSystem after).mate (t, l) = none := by
    have e := (imageMate_index (fun c => (Pt c).collarSystem after) (t, l)).symm.trans ha
    exact Option.map_eq_none_iff.1 e
  obtain ⟨i, hi | hi⟩ := (Pt c).eq_innerFace_or_outerFace after h
  exacts [⟨c, i, .inl (by rw [← hi]; rfl)⟩, ⟨c, i, .inr (by rw [← hi]; rfl)⟩]

omit [Fintype ι] in
/-- An inner copy lies at the depth, an outer one on the end. -/
theorem lensMap_inner_outer (hδ : IsLensDepth Pt j Z δ) (c : ι) (x : D c) :
    lensMap V Pt j c ((Pt c).inner x) =
        CollarShrink.shrink V.isOpenEmbedding_inCollar δ (V.inEnd (j c x)) ∧
      lensMap V Pt j c ((Pt c).outer x) = V.inEnd (j c x) := by
  refine ⟨?_, ?_⟩
  · show V.inCollar _ = CollarShrink.shrink V.isOpenEmbedding_inCollar δ (V.inCollar _)
    rw [CollarShrink.shrink_apply]
    refine congrArg V.inCollar (Prod.ext (congrArg halfLineMk ?_) rfl)
    simp [lensHeight, Pattern.inner, CollarShrink.raise, hδ.eq]
  · show V.inCollar _ = V.inCollar _
    refine congrArg V.inCollar (Prod.ext (congrArg halfLineMk ?_) rfl)
    simp [lensHeight, Pattern.outer]

omit [Fintype ι] in
include hj in
/-- The moved bordism and the collars meet in the inner ends only. -/
theorem eq_of_shrink_eq (hδ : IsLensDepth Pt j Z δ) {w : V.carrier} {c : ι} {z : (Pt c).Space}
    (e : CollarShrink.shrink V.isOpenEmbedding_inCollar δ w = lensMap V Pt j c z) :
    z = (Pt c).inner z.1.1 ∧ w = V.inEnd (j c z.1.1) := by
  have hc := V.isOpenEmbedding_inCollar
  have h0 := hj.depth_mem hδ
  have hr := (CollarShrink.mem_range_shrink hc δ (fun y => (h0 y).1) (fun y => (h0 y).2)
    (halfLineMk (lensHeight Pt c z), j c z.1.1)).1 ⟨w, e⟩
  rw [halfLineCoord_mk_of_nonneg (lensHeight_mem Pt c z).1, hδ.eq, lensHeight,
    div_le_div_iff_of_pos_right (add_pos_of_nonneg_of_pos ((Pt c).moved_mem _).1 one_pos)] at hr
  have hz : z = (Pt c).inner z.1.1 :=
    Subtype.ext (Prod.ext rfl (le_antisymm (show z.1.2 ≤ 0 by linarith) z.2.1))
  refine ⟨hz, CollarShrink.injective_shrink hc δ (fun y => (h0 y).1) (fun y => (h0 y).2)
    (e.trans ?_)⟩
  conv_lhs => rw [hz]
  exact (lensMap_inner_outer hδ c z.1.1).1

variable [T2Space V.carrier] {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

omit [Fintype ι] [∀ c, T2Space (D c)] in
/-- The part of the boundary without depth stays. -/
theorem shrink_eq_of_mem {w : V.carrier} (hw : w ∈ lensRest V δ) :
    CollarShrink.shrink V.isOpenEmbedding_inCollar δ w = w := by
  rcases hw with ⟨y, hy, rfl⟩ | ⟨y, rfl⟩
  · refine (CollarShrink.shrink_apply _ δ (halfLineMk 0, y)).trans ?_
    rw [show δ y = 0 from hy, CollarShrink.raise, zero_mul, add_zero, halfLineMk_coord]
    rfl
  · exact CollarShrink.shrink_eq_self _ δ fun ⟨p, _, hp⟩ => V.inCollar_ne_outCollar p _ hp

omit [Fintype ι] [T2Space V.carrier] in
/-- Over it the collars have no thickness. -/
theorem moved_eq_zero_of_mem (hδ : IsLensDepth Pt j Z δ) {c : ι} {x : D c}
    (h : V.inEnd (j c x) ∈ lensRest V δ) : (Pt c).moved x = 0 := by
  rcases h with ⟨y, hy, e⟩ | ⟨y, e⟩
  · have e : y = j c x := congrArg Prod.snd (V.injective_inCollar e)
    have h := (hδ.eq c x).symm.trans (e ▸ hy)
    exact (div_eq_zero_iff.1 h).resolve_right
      (add_pos_of_nonneg_of_pos ((Pt c).moved_mem x).1 one_pos).ne'
  · exact absurd e.symm (V.inCollar_ne_outCollar _ _)

/-- **The collars joined to the moved system.** -/
theorem exists_lens (hδ : IsLensDepth Pt j Z δ) (hT : T.IsGlued) (hor : T.IsOriented V.orientation)
    (hfree : ∀ a, T.mate a = none → (∀ q, faceMapping T a q ∈ lensRest V δ) ∨
      ∃ c i, ∀ q, faceMapping T a q = V.inEnd (j c ((Pt c).tri i q)))
    (hrim : ∀ c i, ∃ a, T.mate a = none ∧
      (∀ q, faceMapping T a q = V.inEnd (j c ((Pt c).tri i q))) ∧
      T.outgoing a = (Pt c).positive i) :
    IsSeam (lensSystem hj after) T (imageIncl (lensMap V Pt j))
        (CollarShrink.shrink V.isOpenEmbedding_inCollar δ) ∧
      ∃ (U : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
        (e : Fin (lensSystem (V := V) hj after).card ⊕ Fin T.card ≃ Fin U.card),
        IsPart (lensSystem hj after) U (imageIncl (lensMap V Pt j)) (e ∘ Sum.inl) ∧
        IsPart T U (CollarShrink.shrink V.isOpenEmbedding_inCollar δ) (e ∘ Sum.inr) ∧
        U.IsGlued ∧ U.IsOriented V.orientation ∧ freeFaces U = freeFaces T := by
  classical
  set A := lensSystem (V := V) hj after
  set incl := imageIncl (lensMap V Pt j)
  have hc := V.isOpenEmbedding_inCollar
  set shr := CollarShrink.shrink hc δ with hshr
  have h0 := hj.depth_mem hδ
  have hinj : Injective shr :=
    CollarShrink.injective_shrink hc δ (fun y => (h0 y).1) fun y => (h0 y).2
  have hout : ∀ w ∈ lensRest V δ, shr w = w := fun w hw => shrink_eq_of_mem hw
  have hmid : ∀ r, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) r ≠ 0 := fun _ =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  -- the inner and the outer copies
  have hinner : ∀ c i, A.mate (hj.lensFace after c ((Pt c).innerFace after i)) = none ∧
      (∀ q, incl (faceMapping A (hj.lensFace after c ((Pt c).innerFace after i)) q) =
        shr (V.inEnd (j c ((Pt c).tri i q)))) ∧
      A.outgoing (hj.lensFace after c ((Pt c).innerFace after i)) = !(Pt c).positive i :=
    fun c i => by
      obtain ⟨h₁, h₂, h₃⟩ := hj.lensFace_spec (V := V) after c ((Pt c).mate_innerFace after i)
      refine ⟨h₁, fun q => (h₂ q).trans ?_, h₃.trans ((Pt c).outgoing_innerFace after i)⟩
      rw [show faceMapping ((Pt c).collarSystem after) ((Pt c).innerFace after i) q = _ from
        (Pt c).cell_innerFace after i q]
      exact (lensMap_inner_outer hδ c _).1
  have houter : ∀ c i, A.mate (hj.lensFace after c ((Pt c).outerFace after i)) = none ∧
      ∀ q, incl (faceMapping A (hj.lensFace after c ((Pt c).outerFace after i)) q) =
        V.inEnd (j c ((Pt c).tri i q)) := fun c i => by
      obtain ⟨h₁, h₂, -⟩ := hj.lensFace_spec (V := V) after c ((Pt c).mate_outerFace after i)
      refine ⟨h₁, fun q => (h₂ q).trans ?_⟩
      rw [show faceMapping ((Pt c).collarSystem after) ((Pt c).outerFace after i) q = _ from
        (Pt c).cell_outerFace after i q]
      exact (lensMap_inner_outer hδ c _).2
  -- the matched faces
  have hmatch : ∀ c i a, T.mate a = none →
      (∀ q, faceMapping T a q = V.inEnd (j c ((Pt c).tri i q))) →
      IsMatched A T incl shr (hj.lensFace after c ((Pt c).innerFace after i)) a :=
    fun c i a ha hq => ⟨(hinner c i).1, ha, fun q => ((hinner c i).2.1 q).trans
      (congrArg shr (hq q).symm)⟩
  have hmoved : ∀ {c} {q : stdSimplex ℝ (Fin 3)} (i), (∀ r, q r ≠ 0) →
      δ (j c ((Pt c).tri i q)) ≠ 0 := fun {c q} i hq => by
    rw [hδ.eq]
    have := moved_tri_pos Pt c i hq
    positivity
  have houtun : ∀ c i b,
      ¬IsMatched A T incl shr (hj.lensFace after c ((Pt c).outerFace after i)) b :=
    fun c i b hab => by
      obtain ⟨h₁, h₂, -⟩ := hj.lensFace_spec (V := V) after c ((Pt c).mate_outerFace after i)
      have e := ((hab.2.2 stdSimplex.barycenter).symm.trans (h₂ _))
      rw [show faceMapping ((Pt c).collarSystem after) ((Pt c).outerFace after i)
        stdSimplex.barycenter = _ from
        (Pt c).cell_outerFace after i stdSimplex.barycenter] at e
      obtain ⟨hz, -⟩ := hj.eq_of_shrink_eq hδ e
      exact (moved_tri_pos Pt c i hmid).ne'
        (congrArg (fun z : (Pt c).Space => z.1.2) hz)
  have houtT : ∀ a b, T.mate b = none → (∀ q, faceMapping T b q ∈ lensRest V δ) →
      ¬IsMatched A T incl shr a b := fun a b hb hr hab => by
    obtain ⟨c, i, rfl | rfl⟩ := hj.exists_eq_lensFace after hab.1
    · have e := hinj (((hinner c i).2.1 stdSimplex.barycenter).symm.trans (hab.2.2 _))
      exact (moved_tri_pos Pt c i hmid).ne' (moved_eq_zero_of_mem hδ (e ▸ hr _))
    · exact houtun c i b hab
  -- open faces of the collars
  have hopen : ∀ {y : stdSimplex ℝ (Fin 4)} {l : Fin 4},
      (Finset.univ.filter fun i => y i = 0).card ≤ 1 → y l = 0 →
      ∃ q : stdSimplex ℝ (Fin 3), (∀ r, q r ≠ 0) ∧ y = stdSimplex.map l.succAbove q :=
    fun {y l} hy hl => by
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq l y hl
      exact ⟨q, FieldTheoryResults.DeltaSurface.ne_zero_of_open_face hy, rfl⟩
  -- a point of the collars in the moved bordism
  have hreach : ∀ t y, incl (A.cell t y) ∈ range shr →
      ∃ a b w, IsMatched A T incl shr a b ∧
        Relation.EqvGen A.Glue (t, y) (a.1, stdSimplex.map a.2.succAbove w) := by
    rintro t y ⟨w, hw⟩
    obtain ⟨⟨c, t⟩, rfl⟩ := (imageIndex fun c => (Pt c).collarSystem after).surjective t
    have hw' : shr w = lensMap V Pt j c (((Pt c).collarSystem after).cell t y) :=
      hw.trans (hj.cell_lensSystem after c t y)
    obtain ⟨hz, -⟩ := hj.eq_of_shrink_eq hδ hw'
    obtain ⟨i, q, hq⟩ := (Pt c).surjective (((Pt c).collarSystem after).cell t y).1.1
    obtain ⟨b, hb, hbq, -⟩ := hrim c i
    refine ⟨_, b, q, hmatch c i b hb hbq, ?_⟩
    refine eqvGen_imageSystem (fun c => (Pt c).collarSystem after) _ (hj.isAlone after)
      ((Pt c).isGlued_collarSystem after (t, y) (_, _) ?_)
    rw [hz, ← hq]
    exact ((Pt c).cell_innerFace after i q).symm
  have hseam : IsSeam A T incl shr := {
    injective₁ := Subtype.val_injective
    injective₂ := hinj
    cover := fun w => by
      by_cases hw : w ∈ range V.inCollar
      · obtain ⟨⟨s, y⟩, rfl⟩ := hw
        rcases le_or_gt (δ y) (halfLineCoord s) with hle | hlt
        · exact .inr ((CollarShrink.mem_range_shrink hc δ (fun y => (h0 y).1)
            (fun y => (h0 y).2) (s, y)).2 hle)
        · obtain ⟨c, x, rfl⟩ := hj.cover y fun hy =>
            (hδ.eq_zero y hy ▸ hlt).not_ge (halfLineCoord_nonneg s)
          rw [hδ.eq, lt_div_iff₀ (add_pos_of_nonneg_of_pos ((Pt c).moved_mem x).1 one_pos)] at hlt
          let z : (Pt c).Space := ⟨(x, (Pt c).moved x -
              halfLineCoord s * ((Pt c).moved x + 1)), sub_nonneg.2 hlt.le,
            sub_le_self _ (mul_nonneg (halfLineCoord_nonneg s)
              (by linarith [((Pt c).moved_mem x).1]))⟩
          refine .inl ⟨toImage (lensMap V Pt j) c z, congrArg V.inCollar (Prod.ext ?_ rfl)⟩
          refine (congrArg halfLineMk ?_).trans (halfLineMk_coord s)
          show ((Pt c).moved x - ((Pt c).moved x - _)) / ((Pt c).moved x + 1) = _
          rw [sub_sub_cancel, mul_div_assoc,
            div_self (by linarith [((Pt c).moved_mem x).1] : (0 : ℝ) < (Pt c).moved x + 1).ne',
            mul_one]
      · exact .inr (CollarShrink.mem_range_shrink_of_notMem hc δ hw)
    outgoing_eq := fun a b hab => by
      obtain ⟨c, i, rfl | rfl⟩ := hj.exists_eq_lensFace after hab.1
      · obtain ⟨b', hb', hbq, hbo⟩ := hrim c i
        have : b = b' := eq_of_faceMapping_eq hab.2.1 (hinj
          ((hab.2.2 stdSimplex.barycenter).symm.trans ((hmatch c i b' hb' hbq).2.2 _)))
        rw [(hinner c i).2.2, this, hbo]
      · exact absurd hab (houtun c i b)
    glued_off := fun t y t' y' h hr => by
      obtain ⟨⟨c, u⟩, rfl⟩ := (imageIndex fun c => (Pt c).collarSystem after).surjective t
      obtain ⟨⟨c', u'⟩, rfl⟩ := (imageIndex fun c => (Pt c).collarSystem after).surjective t'
      have hval := hj.cell_lensSystem (V := V) after
      have e : lensMap V Pt j c (((Pt c).collarSystem after).cell u y) =
          lensMap V Pt j c' (((Pt c').collarSystem after).cell u' y') :=
        (hval c u y).symm.trans ((congrArg incl h).trans (hval c' u' y'))
      rcases hj.eq_or_eq_zero e with e' | ⟨-, hz⟩
      · obtain ⟨rfl, e''⟩ := Sigma.mk.inj e'
        exact eqvGen_imageSystem (fun c => (Pt c).collarSystem after) _ (hj.isAlone after)
          ((Pt c).isGlued_collarSystem after (u, y) (u', y') (eq_of_heq e''))
      · refine absurd ?_ hr
        rw [hval c u y, show ((Pt c).collarSystem after).cell u y = (Pt c).inner _ from
          Subtype.ext (Prod.ext rfl hz)]
        exact ⟨_, ((lensMap_inner_outer hδ c _).1).symm⟩
    reaches := hreach
    isGlued₂ := hT }
  refine ⟨hseam, ?_⟩
  have hbd : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
      w ∈ range V.inEnd ∨ w ∈ range V.outEnd := fun w => by
    rw [← V.range_sumElim_ends, Set.Sum.elim_range, mem_union]
  have hin0 := inCollar_mem_boundary_iff V
  have hrest : ∀ w ∈ lensRest V δ, w ∈ (𝓡∂ (2 + 1)).boundary V.carrier := fun w hw =>
    (hbd w).2 (hw.imp_left fun ⟨y, _, e⟩ => ⟨y, e⟩)
  have hB₁ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (incl (A.cell t y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
        ∃ l, y l = 0 ∧ A.mate (t, l) = none ∧ ∀ b, ¬IsMatched A T incl shr (t, l) b) := by
    intro t y hy
    obtain ⟨⟨c, u⟩, rfl⟩ := (imageIndex fun c => (Pt c).collarSystem after).surjective t
    have hval := hj.cell_lensSystem (V := V) after c u y
    set z := ((Pt c).collarSystem after).cell u y with hz
    have hheight : incl (A.cell (imageIndex (fun c => (Pt c).collarSystem after) ⟨c, u⟩) y) ∈
        (𝓡∂ (2 + 1)).boundary V.carrier ↔ z.1.2 = (Pt c).moved z.1.1 := by
      rw [hval]
      refine (hin0 _).trans ?_
      rw [halfLineCoord_mk_of_nonneg (lensHeight_mem Pt c z).1, lensHeight, div_eq_zero_iff,
        or_iff_left (add_pos_of_nonneg_of_pos ((Pt c).moved_mem _).1 one_pos).ne', sub_eq_zero,
        eq_comm]
    rw [hheight]
    constructor
    · intro htop
      obtain ⟨l, hl, hm⟩ := (((Pt c).collarSystem after).mem_boundary u y hy).1
        ((Pt c).mem_ends_iff.2 (.inr htop))
      obtain ⟨q, hq, rfl⟩ := hopen hy hl
      obtain ⟨i, hi | hi⟩ := (Pt c).eq_innerFace_or_outerFace after hm
      · exfalso
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
        have ez : z = (Pt c).inner ((Pt c).tri i q) := hz.trans ((Pt c).cell_innerFace after i q)
        rw [ez] at htop
        exact (moved_tri_pos Pt c i hq).ne (by simpa [Pattern.inner] using htop)
      · refine ⟨l, hl, ?_, fun b hab => ?_⟩
        · exact (imageMate_index (fun c => (Pt c).collarSystem after) (u, l)).trans
            (by rw [hm]; rfl)
        · refine houtun c i b ?_
          rwa [← hi]
    · rintro ⟨l, hl, hm, hun⟩
      obtain ⟨c', i, hi | hi⟩ := hj.exists_eq_lensFace after hm
      · obtain ⟨b, hb, hbq, -⟩ := hrim c' i
        exact absurd (hi ▸ hmatch c' i b hb hbq) (hun b)
      · obtain ⟨q, -, rfl⟩ := hopen hy hl
        have := (houter c' i).2 q
        rw [← hi] at this
        refine hheight.1 ?_
        show incl (faceMapping A (_, l) q) ∈ _
        rw [this]
        exact (hbd _).2 (.inl (mem_range_self _))
  have hB₂ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (shr (T.cell t y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
        ∃ l, y l = 0 ∧ T.mate (t, l) = none ∧ ∀ a, ¬IsMatched A T incl shr a (t, l)) := by
    intro t y hy
    constructor
    · intro hw
      have hcase : (∃ p, T.cell t y = V.inEnd p ∧ δ p = 0) ∨ T.cell t y ∈ range V.outEnd := by
        by_cases hr : T.cell t y ∈ range V.inCollar
        · obtain ⟨p, hp⟩ := hr
          rw [← hp, hshr, CollarShrink.shrink_apply, hin0,
            halfLineCoord_mk_of_nonneg (CollarShrink.raise_nonneg (h0 _).1
              (halfLineCoord_nonneg _))] at hw
          have h₁ := mul_nonneg (h0 p.2).1 (le_max_left 0 (1 - halfLineCoord p.1))
          have h₂ := halfLineCoord_nonneg p.1
          simp only [CollarShrink.raise] at hw
          have ht : halfLineCoord p.1 = 0 := by linarith
          refine .inl ⟨p.2, ?_, ?_⟩
          · rw [← hp]
            show V.inCollar p = V.inCollar (halfLineMk 0, p.2)
            rw [← ht, halfLineMk_coord]
          · have := mul_eq_zero.1
              (show δ p.2 * max 0 (1 - halfLineCoord p.1) = 0 by linarith)
            rw [ht, sub_zero, max_eq_right zero_le_one] at this
            exact this.resolve_right one_ne_zero
        · rw [hshr, CollarShrink.shrink_eq_self hc δ fun ⟨p, _, e⟩ => hr ⟨p, e⟩, hbd] at hw
          rcases hw with ⟨z, hz⟩ | h
          · exact absurd ⟨_, hz⟩ hr
          · exact .inr h
      have hmem : T.cell t y ∈ (𝓡∂ (2 + 1)).boundary V.carrier := (hbd _).2 <| by
        rcases hcase with ⟨p, hp, -⟩ | h
        exacts [.inl ⟨p, hp.symm⟩, .inr h]
      obtain ⟨l, hl, hm⟩ := (T.mem_boundary t y hy).1 hmem
      obtain ⟨q, hq, rfl⟩ := hopen hy hl
      refine ⟨l, hl, hm, fun a => houtT a _ hm ?_⟩
      refine (hfree _ hm).resolve_right fun ⟨c, i, hi⟩ => ?_
      rcases hcase with ⟨p, hp, hp0⟩ | ⟨z, hz⟩
      · have he : V.inEnd (j c ((Pt c).tri i q)) = V.inEnd p := (hi q).symm.trans hp
        exact hmoved i hq ((congrArg δ (congrArg Prod.snd (V.injective_inCollar he))).trans hp0)
      · exact V.inCollar_ne_outCollar _ _ ((hi q).symm.trans hz.symm)
    · rintro ⟨l, hl, hm, hun⟩
      obtain ⟨q, -, rfl⟩ := hopen hy hl
      rcases hfree _ hm with ho | ⟨c, i, hi⟩
      · show shr (faceMapping T (t, l) q) ∈ _
        rw [hout _ (ho q)]
        exact hrest _ (ho q)
      · exact absurd (hmatch c i _ hm hi) (hun _)
  obtain ⟨U, e, h₁, h₂, hU, -, -, -, hfreeU⟩ :=
    hseam.exists_join ((𝓡∂ (2 + 1)).boundary V.carrier) hB₁ hB₂
  refine ⟨U, e, h₁, h₂, hU, ?_, hfreeU.trans (Set.ext fun f => ⟨?_, ?_⟩)⟩
  rotate_left
  · rintro (⟨a, ha, hun, rfl⟩ | ⟨b, hb, hun, rfl⟩)
    · obtain ⟨c, i, rfl | rfl⟩ := hj.exists_eq_lensFace after ha
      · obtain ⟨b, hb, hbq, -⟩ := hrim c i
        exact absurd (hmatch c i b hb hbq) (hun b)
      · obtain ⟨b, hb, hbq, -⟩ := hrim c i
        exact ⟨b, hb, funext fun q => (hbq q).trans ((houter c i).2 q).symm⟩
    · rcases hfree b hb with ho | ⟨c, i, hi⟩
      · exact ⟨b, hb, funext fun q => (hout _ (ho q)).symm⟩
      · exact absurd (hmatch c i b hb hi) (hun _)
  · rintro ⟨b, hb, rfl⟩
    rcases hfree b hb with ho | ⟨c, i, hi⟩
    · exact .inr ⟨b, hb, fun a => houtT a b hb ho, funext fun q => (hout _ (ho q)).symm⟩
    · exact .inl ⟨_, (houter c i).1, houtun c i,
        funext fun q => (hi q).trans ((houter c i).2 q).symm⟩
  refine isOriented_of_shrink h0 e h₁ h₂ (fun t y => ?_) hor
  obtain ⟨⟨c, t⟩, rfl⟩ := (imageIndex fun c => (Pt c).collarSystem after).surjective t
  rw [hj.cell_lensSystem after c t y]
  refine mem_image_of_mem _ ?_
  show halfLineCoord (halfLineMk _) ≤ 1
  rw [halfLineCoord_mk_of_nonneg (lensHeight_mem Pt c _).1]
  exact (lensHeight_mem Pt c _).2.le

end IsLensCover

end FieldTheoryResults.RimSystem

end
