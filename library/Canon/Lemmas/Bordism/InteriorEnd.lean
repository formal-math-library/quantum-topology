/-
The interior of a bordism, with the two collars as its end.
-/
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Duality.Oriented.EndLagrangian
import Canon.Lemmas.Manifold.CollarCollapse

/-!
# The interior of a bordism as a manifold with an end

The two collars of a bordism `W` from `M` to `N` are one collar of `M ⊔ N`.  In the interior of
`W` it becomes an end `ℝ × (M ⊔ N)`, with height the logarithm of the collar coordinate, outside
which the interior is compact.  Pushing `W` along the collar sends it into its interior and the
two ends onto a slice of this end, so what extends over the interior extends over `W`.

## Main definitions

* `BordismB.doubleCollar W`, `BordismB.interiorOpens W`, `BordismB.interiorEnd W`.

## Main results

* `BordismB.isOpenEmbedding_interiorEnd`, `BordismB.isClosed_image_interiorEnd`,
  `BordismB.isCompact_compl_band_interiorEnd`.
* `BordismB.exists_map_interior_comp_boundaryMap`: a map into the interior which carries
  `BordismB.sumEndsMap` onto a slice.
-/

open scoped Manifold ContDiff
open Topology Set Function AlgebraicTopology

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- The two collars of a bordism, as one collar of the disjoint union of the ends. -/
def doubleCollar (q : EuclideanHalfSpace 1 × (M.sum N).carrier) : W.carrier :=
  Sum.elim (fun x => W.inCollar (q.1, x)) (fun y => W.outCollar (q.1, y)) q.2

/-- The collar of the two ends is an open embedding. -/
theorem isOpenEmbedding_doubleCollar : IsOpenEmbedding W.doubleCollar := by
  have h : W.doubleCollar = Sum.elim W.inCollar W.outCollar ∘
      (Homeomorph.prodSumDistrib :
        EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) ≃ₜ _) := by
    funext ⟨t, v⟩
    cases v <;> rfl
  rw [h]
  refine IsOpenEmbedding.comp ?_ (Homeomorph.isOpenEmbedding _)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (W.continuous_inCollar.sumElim W.continuous_outCollar)
    (W.injective_inCollar.sumElim W.injective_outCollar W.inCollar_ne_outCollar) ?_
  exact isOpenMap_sumElim.2
    ⟨W.isOpenEmbedding_inCollar.isOpenMap, W.isOpenEmbedding_outCollar.isOpenMap⟩

/-- The foot of the collar of the two ends. -/
theorem doubleCollar_zero (v : (M.sum N).carrier) :
    W.doubleCollar (Manifold.halfLineMk 0, v) = W.boundaryMap v := by
  rcases v with x | y <;> rfl

/-- A point of the collar is in the boundary exactly at the coordinate `0`. -/
theorem doubleCollar_mem_boundary_iff (q : EuclideanHalfSpace 1 × (M.sum N).carrier) :
    W.doubleCollar q ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔ Manifold.halfLineCoord q.1 = 0 := by
  rw [← W.range_boundaryMap]
  constructor
  · rintro ⟨v, hv⟩
    replace hv := (W.doubleCollar_zero v).trans hv
    rw [← W.isOpenEmbedding_doubleCollar.injective hv]
    exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
  · intro hq
    refine ⟨q.2, ?_⟩
    rw [← W.doubleCollar_zero, ← hq, Manifold.halfLineMk_coord]

/-- The interior of a bordism, as an open subset. -/
def interiorOpens : TopologicalSpace.Opens W.carrier :=
  ⟨((𝓡∂ (m + 1)).boundary W.carrier)ᶜ,
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩

/-- The end of the interior of a bordism: height `t` is the collar coordinate `exp t`. -/
def interiorEnd : C(ℝ × (M.sum N).carrier, W.interiorOpens) where
  toFun p := ⟨W.doubleCollar (Manifold.halfLineMk (Real.exp p.1), p.2), fun h => by
    rw [W.doubleCollar_mem_boundary_iff,
      Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le] at h
    exact (Real.exp_pos p.1).ne' h⟩
  continuous_toFun := (W.isOpenEmbedding_doubleCollar.continuous.comp
    ((Manifold.continuous_halfLineMk.comp (Real.continuous_exp.comp continuous_fst)).prodMk
      continuous_snd)).subtype_mk _

/-- The value of the end of the interior. -/
theorem coe_interiorEnd (p : ℝ × (M.sum N).carrier) :
    (W.interiorEnd p : W.carrier) = W.doubleCollar (Manifold.halfLineMk (Real.exp p.1), p.2) :=
  rfl

/-- A collar point off the boundary is a point of the end. -/
theorem exists_interiorEnd_eq {x : W.interiorOpens} {q : EuclideanHalfSpace 1 × (M.sum N).carrier}
    (hx : W.doubleCollar q = x) :
    0 < Manifold.halfLineCoord q.1 ∧
      W.interiorEnd (Real.log (Manifold.halfLineCoord q.1), q.2) = x := by
  have hpos : 0 < Manifold.halfLineCoord q.1 :=
    (Manifold.halfLineCoord_nonneg q.1).lt_of_ne fun h =>
      x.2 (hx ▸ (W.doubleCollar_mem_boundary_iff q).2 h.symm)
  refine ⟨hpos, Subtype.ext ?_⟩
  rw [W.coe_interiorEnd, Real.exp_log hpos, Manifold.halfLineMk_coord, hx]

/-- The part of the end over a set of heights. -/
theorem image_interiorEnd (A : Set ℝ) :
    W.interiorEnd '' (A ×ˢ univ) = Subtype.val ⁻¹'
      (W.doubleCollar '' {q | Manifold.halfLineCoord q.1 ∈ Real.exp '' A}) := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨_, ⟨p.1, hp, (Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le).symm⟩, rfl⟩
  · rintro ⟨q, ⟨t, ht, htq⟩, hx⟩
    obtain ⟨hpos, h⟩ := W.exists_interiorEnd_eq hx
    refine ⟨_, ⟨?_, mem_univ _⟩, h⟩
    rwa [← htq, Real.log_exp]

/-- The end of the interior is an open embedding. -/
theorem isOpenEmbedding_interiorEnd : IsOpenEmbedding W.interiorEnd := by
  refine .of_continuous_injective_isOpenMap W.interiorEnd.continuous (fun p q h => ?_)
    fun G hG => ?_
  · have h' := Prod.ext_iff.1 (W.isOpenEmbedding_doubleCollar.injective (congrArg Subtype.val h))
    refine Prod.ext (Real.exp_injective ?_) h'.2
    simpa [Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le] using
      congrArg Manifold.halfLineCoord h'.1
  · have hT : IsOpen {q : EuclideanHalfSpace 1 × (M.sum N).carrier |
        0 < Manifold.halfLineCoord q.1 ∧ (Real.log (Manifold.halfLineCoord q.1), q.2) ∈ G} := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_lt continuous_const
        (Manifold.continuous_halfLineCoord.comp continuous_fst)) hG
      refine ContinuousOn.prodMk (Real.continuousOn_log.comp
        (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousOn fun q hq => ?_)
        continuous_snd.continuousOn
      exact (show (0 : ℝ) < _ from hq).ne'
    convert (W.isOpenEmbedding_doubleCollar.isOpenMap _ hT).preimage continuous_subtype_val using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;>
        rw [Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
      · exact Real.exp_pos _
      · rwa [Real.log_exp]
    · rintro ⟨q, ⟨-, hqG⟩, hx⟩
      exact ⟨_, hqG, (W.exists_interiorEnd_eq hx).2⟩

/-- The parts of the end below a height are closed in the interior. -/
theorem isClosed_image_interiorEnd (a : ℝ) :
    IsClosed (W.interiorEnd '' (Iic a ×ˢ univ)) := by
  have h : Subtype.val ⁻¹' (W.doubleCollar '' {q | Manifold.halfLineCoord q.1 ∈ Real.exp '' Iic a}) =
      (Subtype.val ⁻¹' (W.doubleCollar '' {q | Manifold.halfLineCoord q.1 ≤ Real.exp a}) :
        Set W.interiorOpens) := by
    refine subset_antisymm (preimage_mono (image_mono fun q hq => ?_)) fun x hx => ?_
    · obtain ⟨t, ht, htq⟩ := hq
      rw [mem_ofPred_eq, ← htq]
      exact Real.exp_le_exp.2 ht
    · obtain ⟨q, hq, hx'⟩ := hx
      obtain ⟨hpos, -⟩ := W.exists_interiorEnd_eq hx'
      exact ⟨q, ⟨_, (Real.log_le_iff_le_exp hpos).2 hq, Real.exp_log hpos⟩, hx'⟩
  rw [W.image_interiorEnd, h]
  exact (Manifold.isClosed_image_halfLineCoord_le W.isOpenEmbedding_doubleCollar.continuous
    _).preimage continuous_subtype_val

/-- The interior is compact outside the band of its end. -/
theorem isCompact_compl_band_interiorEnd : IsCompact (End.band W.interiorEnd)ᶜ := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert ((W.isOpenEmbedding_doubleCollar.isOpenMap {q | Manifold.halfLineCoord q.1 < 1}
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).isClosed_compl.isCompact) using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ ⟨q, hq, hx⟩
    obtain ⟨hpos, h⟩ := W.exists_interiorEnd_eq hx
    exact hy ⟨_, ⟨mem_Iio.2 (Real.log_neg hpos hq), mem_univ _⟩, h⟩
  · intro hx
    have hxM : x ∈ W.interiorOpens := fun hb => by
      obtain ⟨v, rfl⟩ := W.range_boundaryMap.ge hb
      exact hx ⟨(Manifold.halfLineMk 0, v), by simp, W.doubleCollar_zero v⟩
    refine ⟨⟨x, hxM⟩, fun hy => hx ?_, rfl⟩
    rw [End.band, W.image_interiorEnd] at hy
    obtain ⟨q, ⟨t, ht, htq⟩, hq⟩ := hy
    refine ⟨q, ?_, hq⟩
    rw [mem_ofPred_eq, ← htq]
    exact Real.exp_lt_one_iff.2 ht

/-- The map of the disjoint union of the ends onto the boundary, as a continuous map. -/
def sumEndsMap : C((M.sum N).carrier, W.carrier) :=
  ⟨W.boundaryMap, W.continuous_boundaryMap⟩

/-- A bordism maps into its interior so that its ends go onto the slice of height `t`. -/
theorem exists_map_interior_comp_boundaryMap (t : ℝ) :
    ∃ s : C(W.carrier, W.interiorOpens), ∀ v : (M.sum N).carrier,
      s (W.sumEndsMap v) = W.interiorEnd (t, v) := by
  set φ : ℝ → ℝ := fun u => max u (Real.exp t)
  have hφ : Continuous fun w => Manifold.collarTwist W.doubleCollar φ w :=
    (Manifold.continuous_collarTwist_family (T := ℝ) W.isOpenEmbedding_doubleCollar
      (φ := fun _ => φ) (by fun_prop) (R := Real.exp t)
      (fun _ u hu => max_eq_left hu)).comp (Continuous.prodMk_right (0 : ℝ))
  have hmem : ∀ w, Manifold.collarTwist W.doubleCollar φ w ∈ W.interiorOpens := fun w hb => by
    by_cases hw : w ∈ range W.doubleCollar
    · obtain ⟨q, rfl⟩ := hw
      rw [Manifold.collarTwist_apply W.isOpenEmbedding_doubleCollar.injective,
        W.doubleCollar_mem_boundary_iff, Manifold.halfLineCoord_map
          ((Real.exp_pos t).le.trans (le_max_right _ _))] at hb
      exact ((Real.exp_pos t).trans_le (le_max_right _ _)).ne' hb
    · rw [Manifold.collarTwist_of_notMem_range hw] at hb
      obtain ⟨v, rfl⟩ := W.range_boundaryMap.ge hb
      exact hw ⟨_, W.doubleCollar_zero v⟩
  refine ⟨⟨_, hφ.subtype_mk hmem⟩, fun v => Subtype.ext ?_⟩
  show Manifold.collarTwist W.doubleCollar φ (W.boundaryMap v) = _
  rw [← W.doubleCollar_zero, Manifold.collarTwist_apply W.isOpenEmbedding_doubleCollar.injective,
    Manifold.halfLineMap_mk φ le_rfl, W.coe_interiorEnd]
  simp [φ, (Real.exp_pos t).le]

end BordismB
