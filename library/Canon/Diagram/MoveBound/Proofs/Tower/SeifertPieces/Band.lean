/-
Bands between two tori of a level of a Seifert piece.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Canon.Lemmas.Manifold3.Retract
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Lemmas.Topology.CollaredComplement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Bands in a level

A band is a thickened annulus between two tori of a level, with the fibre as core and straight in
charts of the two tori.  Taking out its open middle gives the next level.

## Main definitions

* `LowDimensionalTopology.Tower.seifertBandBox`, `LowDimensionalTopology.Tower.seifertCut`
* `LowDimensionalTopology.Tower.IsSeifertBand`

## Main results

* `LowDimensionalTopology.Tower.IsSeifertBand.isCompact_seifertCut`,
  `LowDimensionalTopology.Tower.IsSeifertBand.frontier_seifertCut`,
  `LowDimensionalTopology.Tower.IsSeifertBand.isConnected_seifertCut`.
* `LowDimensionalTopology.Tower.IsSeifertBand.injective_map_seifertCut`: the cut piece is π₁-injective.
* `LowDimensionalTopology.Tower.IsSeifertBand.union_seifertCut`,
  `LowDimensionalTopology.Tower.IsSeifertBand.inter_seifertCut`: band and cut piece meet in the two sides.
-/

open Set Real Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The product of the circle, the unit interval and `[-r, r]`. -/
def seifertBandBox (r : ℝ) : Set (Circle × ℝ × ℝ) :=
  univ ×ˢ Icc 0 1 ×ˢ Icc (-r) r

/-- The set without the open middle of a band. -/
def seifertCut (X : Set (EuclideanSpace ℝ (Fin 3)))
    (β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  X \ β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1)

/-- A band of a level: a thickened annulus, open in the level, that meets the frontier in its two
ends, which lie on two tori and are straight in charts of them, with the fibre as core. -/
structure IsSeifertBand (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x)
    (β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  continuousOn : ContinuousOn β (seifertBandBox 2)
  injOn : InjOn β (seifertBandBox 2)
  mapsTo : MapsTo β (seifertBandBox 2) X
  mem_frontier_iff : ∀ p ∈ seifertBandBox 2, β p ∈ frontier X ↔ p.2.1 = 0 ∨ p.2.1 = 1
  exists_isOpen : ∃ O, IsOpen O ∧ O ∩ X = β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-2) 2)
  core : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = β (1, 0, 0) → ∃ l : Path x x,
    (∀ s : unitInterval,
      (l s : EuclideanSpace ℝ (Fin 3)) = β (Circle.exp (2 * π * (s : ℝ)), 0, 0)) ∧
    fromPath (qmk l) = h x
  components_ne :
    connectedComponentIn (frontier X) (β (1, 0, 0)) ≠
      connectedComponentIn (frontier X) (β (1, 1, 0))
  exists_chart : ∀ e : ℝ, e = 0 ∨ e = 1 → ∃ τ : Circle × Circle → EuclideanSpace ℝ (Fin 3),
    Continuous τ ∧ Function.Injective τ ∧
    range τ = connectedComponentIn (frontier X) (β (1, e, 0)) ∧
    ∀ z, ∀ s ∈ Icc (-2 : ℝ) 2, τ (z, Circle.exp (s * (π / 3))) = β (z, e, s)

/-- A smaller box lies in a greater one. -/
theorem seifertBandBox_mono {r r' : ℝ} (h : r ≤ r') : seifertBandBox r ⊆ seifertBandBox r' :=
  prod_mono subset_rfl (prod_mono subset_rfl (Icc_subset_Icc (neg_le_neg h) h))

/-- The boxes are compact. -/
theorem isCompact_seifertBandBox (r : ℝ) : IsCompact (seifertBandBox r) :=
  isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)

namespace IsSeifertBand

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Taking out the open middle leaves a compact set. -/
theorem isCompact_seifertCut (hb : IsSeifertBand X h β) (hX : IsCompact X) :
    IsCompact (seifertCut X β) := by
  obtain ⟨O, hO, hOX⟩ := hb.exists_isOpen
  -- the part of the wide band off the middle is compact
  have hK : IsCompact (β '' (seifertBandBox 2 ∩ {p | 1 ≤ |p.2.2|})) := by
    refine ((isCompact_seifertBandBox 2).inter_right ?_).image_of_continuousOn
      (hb.continuousOn.mono inter_subset_left)
    exact isClosed_le continuous_const (by fun_prop)
  have hsub : β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1) ⊆ β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-2) 2) :=
    image_mono (prod_mono subset_rfl (prod_mono subset_rfl
      (Ioo_subset_Ioo (by norm_num) (by norm_num))))
  have heq : seifertCut X β =
      (X \ O) ∪ β '' (seifertBandBox 2 ∩ {p | 1 ≤ |p.2.2|}) := by
    ext x
    constructor
    · rintro ⟨hx, hm⟩
      by_cases hxO : x ∈ O
      · obtain ⟨p, hp, rfl⟩ := hOX.subset ⟨hxO, hx⟩
        refine Or.inr ⟨p, ⟨⟨hp.1, hp.2.1, Ioo_subset_Icc_self hp.2.2⟩, ?_⟩, rfl⟩
        by_contra hlt
        exact hm ⟨p, ⟨hp.1, hp.2.1, abs_lt.1 (not_le.1 hlt)⟩, rfl⟩
      · exact Or.inl ⟨hx, hxO⟩
    · rintro (⟨hx, hxO⟩ | ⟨p, ⟨hp, habs⟩, rfl⟩)
      · exact ⟨hx, fun hm => hxO (hOX.superset (hsub hm)).1⟩
      · refine ⟨hb.mapsTo hp, ?_⟩
        rintro ⟨q, hq, hqp⟩
        have := hb.injOn (seifertBandBox_mono one_le_two
          ⟨hq.1, hq.2.1, Ioo_subset_Icc_self hq.2.2⟩) hp hqp
        subst this
        exact absurd (abs_lt.2 hq.2.2) (not_lt.2 habs)
  rw [heq]
  exact (hX.diff hO).union hK

/-- The band and the cut piece fill the level. -/
theorem union_seifertCut (hb : IsSeifertBand X h β) :
    seifertCut X β ∪ β '' seifertBandBox 1 = X := by
  refine subset_antisymm (union_subset sdiff_subset ?_) fun x hx => ?_
  · exact image_subset_iff.2 fun p hp => hb.mapsTo (seifertBandBox_mono one_le_two hp)
  · by_cases hm : x ∈ β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1)
    · exact Or.inr (image_mono
        (prod_mono subset_rfl (prod_mono subset_rfl Ioo_subset_Icc_self)) hm)
    · exact Or.inl ⟨hx, hm⟩

/-- The band and the cut piece meet in the two sides. -/
theorem inter_seifertCut (hb : IsSeifertBand X h β) :
    seifertCut X β ∩ β '' seifertBandBox 1 =
      β '' (univ ×ˢ Icc 0 1 ×ˢ ({-1, 1} : Set ℝ)) := by
  ext x
  constructor
  · rintro ⟨⟨-, hm⟩, p, hp, rfl⟩
    refine ⟨p, ⟨hp.1, hp.2.1, ?_⟩, rfl⟩
    rcases hp.2.2.1.lt_or_eq with hlt | heq
    · rcases hp.2.2.2.lt_or_eq with hlt' | heq'
      · exact absurd ⟨p, ⟨hp.1, hp.2.1, hlt, hlt'⟩, rfl⟩ hm
      · exact Or.inr heq'
    · exact Or.inl heq.symm
  · rintro ⟨p, ⟨hp₁, hp₂, hp₃⟩, rfl⟩
    have hp : p ∈ seifertBandBox 1 := by
      refine ⟨hp₁, hp₂, ?_⟩
      rcases hp₃ with h3 | h3 <;> rw [mem_singleton_iff.1 h3] <;>
        constructor <;> norm_num
    refine ⟨⟨hb.mapsTo (seifertBandBox_mono one_le_two hp), ?_⟩, mem_image_of_mem β hp⟩
    rintro ⟨q, hq, hqp⟩
    have := hb.injOn (seifertBandBox_mono one_le_two ⟨hq.1, hq.2.1, Ioo_subset_Icc_self hq.2.2⟩)
      (seifertBandBox_mono one_le_two hp) hqp
    subst this
    rcases hp₃ with h3 | h3 <;> have h4 := hq.2.2 <;> rw [mem_singleton_iff.1 h3] at h4 <;>
      exact absurd h4 (by simp)

/-- The open middle of a band lies in the band. -/
theorem middle_subset : β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1) ⊆ β '' seifertBandBox 1 :=
  image_mono (prod_mono subset_rfl (prod_mono subset_rfl Ioo_subset_Icc_self))

/-- The wide band lies in a component of the frontier at each of its two ends. -/
theorem end_mem_component (hb : IsSeifertBand X h β) {e : ℝ} (he : e = 0 ∨ e = 1) (z : Circle)
    {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) :
    β (z, e, s) ∈ connectedComponentIn (frontier X) (β (1, e, 0)) := by
  obtain ⟨τ, -, -, hτ, hτe⟩ := hb.exists_chart e he
  rw [← hτ, ← hτe z s hs]
  exact mem_range_self _

/-- Off the strip an end torus lies in the cut piece. -/
theorem exists_arc (hb : IsSeifertBand X h β) (hX : IsCompact X) {e : ℝ} (he : e = 0 ∨ e = 1) :
    ∃ τ : Circle × Circle → EuclideanSpace ℝ (Fin 3), Continuous τ ∧
      range τ = connectedComponentIn (frontier X) (β (1, e, 0)) ∧
      (∀ z, ∀ s ∈ Icc (-2 : ℝ) 2, τ (z, Circle.exp (s * (π / 3))) = β (z, e, s)) ∧
      ∀ z, ∀ θ ∈ Icc (π / 3) (5 * (π / 3)),
        τ (z, Circle.exp θ) ∈ frontier X ∩ seifertCut X β := by
  obtain ⟨τ, hτc, hτi, hτ, hτe⟩ := hb.exists_chart e he
  refine ⟨τ, hτc, hτ, hτe, fun z θ hθ => ?_⟩
  have hfr : τ (z, Circle.exp θ) ∈ frontier X :=
    connectedComponentIn_subset _ _ (hτ.subset (mem_range_self _))
  refine ⟨hfr, hX.isClosed.frontier_subset hfr, ?_⟩
  rintro ⟨⟨w, u, s⟩, ⟨-, hu, hs⟩, hp⟩
  have hs₂ : s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hu' := (hb.mem_frontier_iff (w, u, s) ⟨trivial, hu, hs₂⟩).1 (hp ▸ hfr)
  -- the end is that of the chart
  have hue : u = e := by
    by_contra hne
    have h₁ : β (w, u, s) ∈ connectedComponentIn (frontier X) (β (1, e, 0)) := by
      rw [← hτ, hp]
      exact mem_range_self _
    have h₂ := (connectedComponentIn_eq (hb.end_mem_component hu' w hs₂)).trans
      (connectedComponentIn_eq h₁).symm
    rcases hu' with hu' | hu' <;> rcases he with he | he <;>
      simp only at hu' <;> subst hu' he
    exacts [hne rfl, hb.components_ne h₂, hb.components_ne h₂.symm, hne rfl]
  rw [hue, ← hτe w s hs₂] at hp
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd (hτi hp))
  rcases le_or_gt m (-1) with hm₁ | hm₁
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm₁
    nlinarith [hs.1, hs.2, hθ.1, hθ.2, pi_pos]
  · have : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
    nlinarith [hs.1, hs.2, hθ.1, hθ.2, pi_pos]

/-- **The frontier of the cut piece**: what is left of the frontier, and the two sides. -/
theorem frontier_seifertCut (hb : IsSeifertBand X h β) (hX : IsCompact X) :
    frontier (seifertCut X β) =
      frontier X ∩ seifertCut X β ∪ β '' (univ ×ˢ Icc 0 1 ×ˢ ({-1, 1} : Set ℝ)) := by
  have hcl := (hb.isCompact_seifertCut hX).isClosed
  have hband : IsClosed (β '' seifertBandBox 1) :=
    ((isCompact_seifertBandBox 1).image_of_continuousOn
      (hb.continuousOn.mono (seifertBandBox_mono one_le_two))).isClosed
  refine subset_antisymm (fun x hx => ?_) (union_subset (fun x hx => ?_) ?_)
  · have hxc : x ∈ seifertCut X β := hcl.frontier_subset hx
    by_cases hxf : x ∈ frontier X
    · exact Or.inl ⟨hxf, hxc⟩
    refine Or.inr ?_
    rw [← hb.inter_seifertCut]
    refine ⟨hxc, ?_⟩
    by_contra hxb
    refine hx.2 (mem_interior.2 ⟨interior X \ β '' seifertBandBox 1, ?_,
      isOpen_interior.sdiff hband, by_contra fun h => hxf ⟨subset_closure hxc.1, ?_⟩, hxb⟩)
    · exact fun y hy => ⟨interior_subset hy.1, fun hm => hy.2 (middle_subset hm)⟩
    · exact h
  · exact ⟨subset_closure hx.2, fun hi => hx.1.2 (interior_mono sdiff_subset hi)⟩
  · rintro _ ⟨⟨w, u, s⟩, hp, rfl⟩
    have hside : β (w, u, s) ∈ seifertCut X β := by
      have hmem := mem_image_of_mem β hp
      rw [← hb.inter_seifertCut] at hmem
      exact hmem.1
    refine ⟨subset_closure hside, fun hi => ?_⟩
    -- points of the middle converge to a side
    have hs : s ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]
      rcases hp.2.2 with (rfl : s = -1) | (rfl : s = 1) <;> constructor <;> norm_num
    have hlim : β (w, u, s) ∈ closure (β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1)) := by
      have hw : (w, u, s) ∈ seifertBandBox 1 := by
        refine ⟨hp.1, hp.2.1, ?_⟩
        rwa [closure_Ioo (by norm_num)] at hs
      refine ((hb.continuousOn.mono (seifertBandBox_mono one_le_two) _ hw).mono
        (prod_mono subset_rfl (prod_mono subset_rfl Ioo_subset_Icc_self))).mem_closure_image ?_
      rw [closure_prod_eq, closure_prod_eq, closure_univ, closure_Icc]
      exact ⟨hp.1, hp.2.1, hs⟩
    obtain ⟨y, hy, hm⟩ := mem_closure_iff.1 hlim _ isOpen_interior hi
    exact (interior_subset hy).2 hm

/-- **The cut piece is connected.** -/
theorem isConnected_seifertCut (hb : IsSeifertBand X h β) (hX : IsCompact X)
    (hconn : IsConnected X) : IsConnected (seifertCut X β) := by
  have hcl := (hb.isCompact_seifertCut hX).isClosed
  have hband : IsClosed (β '' seifertBandBox 1) :=
    ((isCompact_seifertBandBox 1).image_of_continuousOn
      (hb.continuousOn.mono (seifertBandBox_mono one_le_two))).isClosed
  obtain ⟨τ, hτc, -, hτe, hτcut⟩ := hb.exists_arc hX (Or.inl rfl)
  set sides := β '' (univ ×ˢ Icc 0 1 ×ˢ ({-1, 1} : Set ℝ))
  set arc := τ '' (univ ×ˢ (Circle.exp '' Icc (π / 3) (5 * (π / 3))))
  have hbox : ∀ {z : Circle} {u s : ℝ}, u ∈ Icc (0 : ℝ) 1 → s = -1 ∨ s = 1 →
      (z, u, s) ∈ seifertBandBox 2 := fun hu hs =>
    ⟨trivial, hu, by rcases hs with rfl | rfl <;> constructor <;> norm_num⟩
  have hsub : sides ∪ arc ⊆ seifertCut X β := by
    refine union_subset (hb.inter_seifertCut.symm.subset.trans inter_subset_left) ?_
    rintro _ ⟨⟨z, _⟩, ⟨-, θ, hθ, rfl⟩, rfl⟩
    exact (hτcut z θ hθ).2
  have hjoin : IsPreconnected (sides ∪ arc) := by
    have harc : IsPreconnected arc := (isPreconnected_univ.prod
      (isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn)).image _ hτc.continuousOn
    have hside : ∀ s : ℝ, s = -1 ∨ s = 1 →
        IsPreconnected (β '' (univ ×ˢ Icc 0 1 ×ˢ {s})) := fun s hs =>
      (isPreconnected_univ.prod (isPreconnected_Icc.prod isPreconnected_singleton)).image _
        (hb.continuousOn.mono fun p hp => hbox hp.2.1 (mem_singleton_iff.1 hp.2.2 ▸ hs))
    have hmeet : ∀ s : ℝ, s = -1 ∨ s = 1 →
        (β '' (univ ×ˢ Icc 0 1 ×ˢ {s}) ∩ arc).Nonempty := fun s hs => by
      refine ⟨β (1, 0, s), mem_image_of_mem β ⟨trivial, left_mem_Icc.2 zero_le_one, rfl⟩, ?_⟩
      rw [← hτe 1 s (hbox (z := 1) (u := 0) (left_mem_Icc.2 zero_le_one) hs).2.2]
      refine mem_image_of_mem τ ⟨trivial, ?_⟩
      rcases hs with rfl | rfl
      · refine ⟨5 * (π / 3), right_mem_Icc.2 (by linarith [pi_pos]), ?_⟩
        rw [Circle.exp_eq_exp]
        exact ⟨1, by push_cast; ring⟩
      · exact ⟨π / 3, left_mem_Icc.2 (by linarith [pi_pos]), by ring_nf⟩
    have hsplit : sides ∪ arc =
        (β '' (univ ×ˢ Icc 0 1 ×ˢ {-1}) ∪ arc) ∪ (β '' (univ ×ˢ Icc 0 1 ×ˢ {1}) ∪ arc) := by
      simp only [sides, insert_eq, prod_union, image_union]
      rw [union_union_union_comm, union_self]
    rw [hsplit]
    refine ((hside _ (Or.inl rfl)).union' (hmeet _ (Or.inl rfl)) harc).union'
      ?_ ((hside _ (Or.inr rfl)).union' (hmeet _ (Or.inr rfl)) harc)
    obtain ⟨x, -, hx⟩ := hmeet 1 (Or.inr rfl)
    exact ⟨x, Or.inr hx, Or.inr hx⟩
  have hne : (sides ∪ arc).Nonempty :=
    ⟨β (1, 0, 1), Or.inl (mem_image_of_mem β ⟨trivial, left_mem_Icc.2 zero_le_one, Or.inr rfl⟩)⟩
  refine ⟨hne.mono hsub, isPreconnected_closed_iff.2 fun A B hA hB hcov hA' hB' => ?_⟩
  by_contra hAB
  rw [not_nonempty_iff_eq_empty] at hAB
  have hAB' : ∀ y ∈ seifertCut X β, y ∈ A → y ∉ B := fun y hy hyA hyB =>
    (eq_empty_iff_forall_notMem.1 hAB y) ⟨hy, hyA, hyB⟩
  -- the two sides lie in one part, the band joins it
  have key : ∀ A B : Set (EuclideanSpace ℝ (Fin 3)), IsClosed A → IsClosed B →
      seifertCut X β ⊆ A ∪ B → (∀ y ∈ seifertCut X β, y ∈ A → y ∉ B) →
      sides ∪ arc ⊆ A → ¬ (seifertCut X β ∩ B).Nonempty := by
    intro A B hA hB hcov hAB hSA hB'
    obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected
      (seifertCut X β ∩ A ∪ β '' seifertBandBox 1) (seifertCut X β ∩ B)
      ((hcl.inter hA).union hband) (hcl.inter hB)
      (fun y hy => by
        rcases hb.union_seifertCut.superset hy with hyc | hyb
        · exact (hcov hyc).imp (fun h => Or.inl ⟨hyc, h⟩) fun h => ⟨hyc, h⟩
        · exact Or.inl (Or.inr hyb))
      (hne.mono fun y hy => ⟨(hsub hy).1, Or.inl ⟨hsub hy, hSA hy⟩⟩)
      (hB'.mono fun y hy => ⟨hy.1.1, hy⟩)
    rcases hyA with hyA | hyb
    · exact hAB y hyA.1 hyA.2 hyB.2
    · exact hAB y hyB.1 (hSA (Or.inl (hb.inter_seifertCut.subset ⟨hyB.1, hyb⟩))) hyB.2
  obtain ⟨y₀, hy₀⟩ := hne
  have hside : sides ∪ arc ⊆ A ∨ sides ∪ arc ⊆ B := by
    rcases hcov (hsub hy₀) with hy | hy
    · refine Or.inl fun y hy' => (hcov (hsub hy')).resolve_right fun hyB => ?_
      obtain ⟨w, hw, hwA, hwB⟩ := isPreconnected_closed_iff.1 hjoin A B hA hB
        (hsub.trans hcov) ⟨y₀, hy₀, hy⟩ ⟨y, hy', hyB⟩
      exact hAB' w (hsub hw) hwA hwB
    · refine Or.inr fun y hy' => (hcov (hsub hy')).resolve_left fun hyA => ?_
      obtain ⟨w, hw, hwA, hwB⟩ := isPreconnected_closed_iff.1 hjoin A B hA hB
        (hsub.trans hcov) ⟨y, hy', hyA⟩ ⟨y₀, hy₀, hy⟩
      exact hAB' w (hsub hw) hwA hwB
  rcases hside with hSA | hSB
  · exact key A B hA hB hcov hAB' hSA hB'
  · exact key B A hB hA (fun y hy => (hcov hy).symm) (fun y hy hyB hyA => hAB' y hy hyA hyB)
      hSB hA'

/-- The core annulus of a band is injective on fundamental groups, as the fibre has infinite
order. -/
theorem injective_map_core (hh : IsFibreClass X h) (hb : IsSeifertBand X h β)
    (j : C(Circle × unitInterval, X)) (hj : ∀ q, (j q : EuclideanSpace ℝ (Fin 3)) =
      β (q.1, (q.2 : ℝ), 0)) (q : Circle × unitInterval) :
    Function.Injective (FundamentalGroup.map j q) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : PathConnectedSpace unitInterval := inferInstance
  refine FundamentalGroup.map_injective_of_path j
    (PathConnectedSpace.somePath ((1 : Circle), (0 : unitInterval)) q) ?_
  let ι : C(Circle, Circle × unitInterval) := ⟨fun z => (z, 0), by fun_prop⟩
  obtain ⟨l, hl, hlh⟩ := hb.core (j (1, 0)) (by rw [hj]; rfl)
  -- every class of the annulus is a power of the core
  have hsurj : ∀ a : FundamentalGroup (Circle × unitInterval) (1, 0),
      ∃ k : ℤ, a = FundamentalGroup.map ι 1 (Circle.powerLoopHom (.ofAdd 1)) ^ k := fun a => by
    obtain ⟨k, hk⟩ := Circle.bijective_powerLoopHom.2 (FundamentalGroup.map
      (⟨Prod.fst, continuous_fst⟩ : C(Circle × unitInterval, Circle)) (1, 0) a)
    refine ⟨k.toAdd, ?_⟩
    rw [← map_zpow, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, hk]
    show FundamentalGroup.toPath a = _
    rw [← Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath a),
      Subsingleton.elim (Path.Homotopic.projRight (FundamentalGroup.toPath a))
        (qmk (Path.refl (((1 : Circle), (0 : unitInterval)).2)))]
    induction a using Quotient.inductionOn with
    | _ m => rfl
  have hcore : FundamentalGroup.map j (1, 0)
      (FundamentalGroup.map ι 1 (Circle.powerLoopHom (.ofAdd 1))) = h (j (1, 0)) := by
    rw [← hlh]
    refine congrArg fromPath (congrArg qmk (Path.ext (funext fun s => Subtype.ext ?_)))
    rw [hl]
    show (j (Circle.exp (2 * π * ((1 : ℤ) : ℝ) * (s : ℝ)), 0) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hj]
    simp
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  obtain ⟨k, rfl⟩ := hsurj a
  rw [map_zpow, hcore] at ha
  rcases eq_or_ne k 0 with rfl | hk
  · exact zpow_zero _
  · exact absurd (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, ha⟩) (hh.infinite _)

/-- **The cut piece is π₁-injective**: it is a retract of the complement of the core annulus,
which is injective as the fibre has infinite order. -/
theorem injective_map_seifertCut {t : ℕ} (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β)
    (x : seifertCut X β) :
    Function.Injective (FundamentalGroup.map
      (⟨inclusion (sdiff_subset : seifertCut X β ⊆ X), continuous_inclusion _⟩ :
        C(seifertCut X β, X)) x) := by
  classical
  have hXc := hX.polyhedron.isCompact
  have hcl := (hb.isCompact_seifertCut hXc).isClosed
  have hbox : ∀ {z : Circle} {u s : ℝ}, u ∈ Icc (0 : ℝ) 1 → s ∈ Ioo (-1 : ℝ) 1 →
      (z, u, s) ∈ seifertBandBox 2 := fun hu hs =>
    ⟨trivial, hu, by linarith [hs.1], by linarith [hs.2]⟩
  -- the core annulus and its collar
  let j : C(Circle × unitInterval, X) :=
    ⟨fun q => ⟨β (q.1, (q.2 : ℝ), 0), hb.mapsTo (hbox q.2.2 (by norm_num))⟩,
      (hb.continuousOn.comp_continuous (by fun_prop)
        fun q => hbox q.2.2 (by norm_num)).subtype_mk _⟩
  have hje : IsEmbedding j := (j.continuous.isClosedEmbedding fun q q' e => by
    have := hb.injOn (hbox q.2.2 (by norm_num)) (hbox q'.2.2 (by norm_num))
      (congrArg Subtype.val e)
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (Subtype.ext this.2.1)).isEmbedding
  let L : Set X := range j
  let mid : (Circle × unitInterval) × Ioo (-1 : ℝ) 1 → X := fun p =>
    ⟨β (p.1.1, (p.1.2 : ℝ), (p.2 : ℝ)), hb.mapsTo (hbox p.1.2.2 p.2.2)⟩
  have hmid : IsOpenEmbedding mid := by
    let Kb : seifertBandBox 2 → EuclideanSpace ℝ (Fin 3) := fun p => β p
    have : CompactSpace (seifertBandBox 2) :=
      isCompact_iff_compactSpace.1 (isCompact_seifertBandBox 2)
    have hK : IsEmbedding Kb := ((hb.continuousOn.domRestrict).isClosedEmbedding
      fun p q e => Subtype.ext (hb.injOn p.2 q.2 e)).isEmbedding
    let inc : (Circle × unitInterval) × Ioo (-1 : ℝ) 1 → seifertBandBox 2 := fun p =>
      ⟨(p.1.1, (p.1.2 : ℝ), (p.2 : ℝ)), hbox p.1.2.2 p.2.2⟩
    have hinc : IsEmbedding inc := by
      refine IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_
      exact (Homeomorph.prodAssoc Circle ℝ ℝ).isEmbedding.comp
        ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal)
    refine ⟨IsEmbedding.of_comp ((hK.comp hinc).continuous.subtype_mk _) continuous_subtype_val
      (hK.comp hinc), ?_⟩
    obtain ⟨O, hO, hOX⟩ := hb.exists_isOpen
    have hclosed : IsClosed (β '' (seifertBandBox 2 ∩ {p | 1 ≤ |p.2.2|})) :=
      (((isCompact_seifertBandBox 2).inter_right (isClosed_le continuous_const (by fun_prop)))
        |>.image_of_continuousOn (hb.continuousOn.mono inter_subset_left)).isClosed
    refine isOpen_induced_iff.2 ⟨_, hO.sdiff hclosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyc⟩
      obtain ⟨⟨w, u, s⟩, ⟨-, hu, hs⟩, e⟩ := hOX.subset ⟨hy, y.2⟩
      have habs : |s| < 1 := not_le.1 fun hle =>
        hyc ⟨(w, u, s), ⟨⟨trivial, hu, Ioo_subset_Icc_self hs⟩, hle⟩, e⟩
      exact ⟨((w, ⟨u, hu⟩), ⟨s, abs_lt.1 habs⟩), Subtype.ext e⟩
    · rintro ⟨⟨⟨w, u⟩, s⟩, rfl⟩
      refine ⟨(hOX.superset (mem_image_of_mem β
        ⟨trivial, u.2, by linarith [s.2.1], by linarith [s.2.2]⟩)).1, ?_⟩
      rintro ⟨q, ⟨hq, hle⟩, e⟩
      have := hb.injOn hq (hbox u.2 s.2) e
      subst this
      exact absurd (abs_lt.2 s.2) (not_lt.2 hle)
  let jH : Circle × unitInterval ≃ₜ L := hje.toHomeomorph
  let Ω : Set (L × ℝ) := univ ×ˢ Ioo (-1) 1
  let k : Ω → X := mid ∘ ((Homeomorph.Set.prod univ (Ioo (-1 : ℝ) 1)).trans
    (((Homeomorph.Set.univ L).trans jH.symm).prodCongr (Homeomorph.refl _)))
  have hmid₀ : ∀ q, mid (q, ⟨0, by norm_num⟩) = j q := fun _ => rfl
  have hk₀ : ∀ s : L, k ⟨(s, 0), trivial, by norm_num⟩ = s := fun s =>
    (hmid₀ (jH.symm s)).trans (congrArg Subtype.val (jH.apply_symm_apply s))
  have hinj : ∀ y : L, Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)) y) := by
    intro y a b hab
    have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)) =
        j.comp (jH.symm : C(L, Circle × unitInterval)) :=
      ContinuousMap.ext fun y => (congrArg Subtype.val (jH.apply_symm_apply y)).symm
    refine (FundamentalGroup.map_homeomorph_bijective jH.symm y).1
      (injective_map_core hX.isFibreClass hb j (fun _ => rfl) _ ?_)
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
    have key : ∀ f : C(L, X), f = j.comp (jH.symm : C(L, Circle × unitInterval)) →
        FundamentalGroup.map f y a = FundamentalGroup.map f y b →
        FundamentalGroup.map (j.comp (jH.symm : C(L, Circle × unitInterval))) y a =
          FundamentalGroup.map (j.comp (jH.symm : C(L, Circle × unitInterval))) y b := by
      rintro _ rfl h
      exact h
    exact key _ hcomp hab
  have hcompl := Canon.injective_map_compl_of_collar (L := L)
    (isCompact_range j.continuous).isClosed
    (fun y O hO => by
      obtain ⟨U, hU, hUo, hyU, hUs⟩ :=
        hX.isManifold.toOther.exists_isSimplyConnected_nhds y O hO
      exact ⟨U, hUo, hyU, hU, hUs⟩) hinj (isOpen_univ.prod isOpen_Ioo)
    (fun _ => ⟨trivial, by norm_num⟩)
    (fun q hq r hr => ⟨trivial, by
      refine abs_lt.1 ?_
      show |r * q.2| < 1
      rw [abs_mul, abs_of_nonneg hr.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr.2) (abs_lt.2 hq.2)⟩)
    (k := k) (hmid.comp (Homeomorph.isOpenEmbedding _)) hk₀
  -- the push out of the middle
  let P : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun a b =>
    β '' (univ ×ˢ Icc 0 1 ×ˢ Icc a b)
  let push : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun e y =>
    β ((Function.invFunOn β (seifertBandBox 2) y).1,
      (Function.invFunOn β (seifertBandBox 2) y).2.1, e)
  let out : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    if y ∈ seifertCut X β then y else if y ∈ P 0 1 then push 1 y else push (-1) y
  have hinv : ∀ p ∈ seifertBandBox 2, Function.invFunOn β (seifertBandBox 2) (β p) = p :=
    fun p hp => hb.injOn.leftInvOn_invFunOn hp
  have hP : ∀ a b : ℝ, -2 ≤ a → b ≤ 2 →
      univ ×ˢ Icc 0 1 ×ˢ Icc a b ⊆ seifertBandBox 2 := fun a b ha hb' p hp =>
    ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  have hpush : ∀ a b e : ℝ, -2 ≤ a → b ≤ 2 → e ∈ Icc (-2 : ℝ) 2 →
      ContinuousOn (push e) (P a b) := fun a b e ha hb' he => by
    refine continuousOn_image_of_comp (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
      (hb.continuousOn.mono (hP a b ha hb')) ?_
    refine ContinuousOn.congr (f := fun p => β (p.1, p.2.1, e))
      (hb.continuousOn.comp (by fun_prop) fun p hp => ⟨trivial, hp.2.1, he⟩) fun p hp => ?_
    simp only [Function.comp_apply, push, hinv p (hP a b ha hb' hp)]
  have hside : ∀ z : Circle, ∀ u ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, e = -1 ∨ e = 1 →
      β (z, u, e) ∈ seifertCut X β := fun z u hu e he => by
    refine (hb.inter_seifertCut.superset (mem_image_of_mem β ⟨trivial, hu, ?_⟩)).1
    rcases he with rfl | rfl <;> simp
  -- the values of the push on the band
  have hout : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β p ∉ Subtype.val '' L →
      out (β p) = β (p.1, p.2.1, if 0 ≤ p.2.2 then 1 else -1) := by
    rintro ⟨z, u, s⟩ hp hL
    have hp₂ := hP (-1) 1 (by norm_num) (by norm_num) hp
    have hs0 : s ≠ 0 := fun h0 => hL ⟨j (z, ⟨u, hp.2.1⟩), mem_range_self _, by subst h0; rfl⟩
    simp only [out, push, hinv _ hp₂]
    by_cases hc : β (z, u, s) ∈ seifertCut X β
    · rw [if_pos hc]
      rcases hp.2.2.1.lt_or_eq with hlt | heq
      · rcases hp.2.2.2.lt_or_eq with hlt' | heq'
        · exact absurd ⟨(z, u, s), ⟨trivial, hp.2.1, hlt, hlt'⟩, rfl⟩ hc.2
        · simp only at heq'
          subst heq'
          rw [if_pos zero_le_one]
      · simp only at heq
        subst heq
        rw [if_neg (by norm_num)]
    rw [if_neg hc]
    by_cases h0 : 0 ≤ s
    · rw [if_pos h0, if_pos]
      exact ⟨(z, u, s), ⟨trivial, hp.2.1, h0, hp.2.2.2⟩, rfl⟩
    · rw [if_neg h0, if_neg]
      rintro ⟨q, hq, e⟩
      have := hb.injOn (hP 0 1 (by norm_num) (by norm_num) hq) hp₂ e
      subst this
      exact h0 hq.2.2.1
  have hmem : ∀ y : ↥Lᶜ, out (y : X) ∈ seifertCut X β := fun y => by
    rcases hb.union_seifertCut.superset y.1.2 with hy | ⟨p, hp, hpy⟩
    · simp only [out, if_pos hy]
      exact hy
    · rw [← hpy, hout p hp (fun ⟨w, hw, e⟩ => y.2 ((Subtype.ext (e.trans hpy) : w = y.1) ▸ hw))]
      exact hside _ _ hp.2.1 _ (by split_ifs <;> simp)
  have hcont : ∀ y ∈ X \ Subtype.val '' L,
      ContinuousWithinAt out (X \ Subtype.val '' L) y := fun y hy => by
    have hcover : X \ Subtype.val '' L ⊆ seifertCut X β ∪
        (P 0 1 ∩ (X \ Subtype.val '' L) ∪ P (-1) 0 ∩ (X \ Subtype.val '' L)) := fun w hw => by
      rcases hb.union_seifertCut.superset hw.1 with hwc | ⟨p, hp, rfl⟩
      · exact Or.inl hwc
      · rcases le_total 0 p.2.2 with h0 | h0
        · exact Or.inr (Or.inl ⟨⟨p, ⟨hp.1, hp.2.1, h0, hp.2.2.2⟩, rfl⟩, hw⟩)
        · exact Or.inr (Or.inr ⟨⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, h0⟩, rfl⟩, hw⟩)
    refine (ContinuousWithinAt.union ?_ (ContinuousWithinAt.union ?_ ?_)).mono hcover
    · by_cases hyc : y ∈ seifertCut X β
      · exact continuousWithinAt_id.congr (fun w hw => if_pos hw) (if_pos hyc)
      · exact continuousWithinAt_of_notMem_closure (by rwa [hcl.closure_eq])
    · by_cases hyP : y ∈ P 0 1
      · have heq : EqOn out (push 1) (P 0 1 ∩ (X \ Subtype.val '' L)) := by
          rintro _ ⟨⟨p, hp, rfl⟩, -, hpL⟩
          have hp' : p ∈ seifertBandBox 1 :=
            ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2⟩
          rw [hout p hp' hpL, if_pos hp.2.2.1]
          simp only [push, hinv p (seifertBandBox_mono one_le_two hp')]
        exact ((hpush 0 1 1 (by norm_num) (by norm_num) (by norm_num) y hyP).mono
          inter_subset_left).congr heq (heq ⟨hyP, hy⟩)
      · exact continuousWithinAt_of_notMem_closure fun hc => hyP
          (((isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
            (hb.continuousOn.mono (hP 0 1 (by norm_num) (by norm_num)))).isClosed.closure_subset
              (closure_mono inter_subset_left hc))
    · by_cases hyP : y ∈ P (-1) 0
      · have heq : EqOn out (push (-1)) (P (-1) 0 ∩ (X \ Subtype.val '' L)) := by
          rintro _ ⟨⟨⟨z, u, s⟩, hp, rfl⟩, -, hpL⟩
          have hs : s < 0 := hp.2.2.2.lt_of_ne fun h0 =>
            hpL ⟨j (z, ⟨u, hp.2.1⟩), mem_range_self _, by simp only at h0; subst h0; rfl⟩
          have hp' : (z, u, s) ∈ seifertBandBox 1 :=
            ⟨hp.1, hp.2.1, hp.2.2.1, by linarith⟩
          rw [hout _ hp' hpL, if_neg (not_le.2 hs)]
          simp only [push, hinv _ (seifertBandBox_mono one_le_two hp')]
        exact ((hpush (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num) y hyP).mono
          inter_subset_left).congr heq (heq ⟨hyP, hy⟩)
      · exact continuousWithinAt_of_notMem_closure fun hc => hyP
          (((isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
            (hb.continuousOn.mono (hP (-1) 0 (by norm_num) (by norm_num)))).isClosed.closure_subset
              (closure_mono inter_subset_left hc))
  let r : C(↥Lᶜ, seifertCut X β) :=
    ⟨fun y => ⟨out (y : X), hmem y⟩, Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y =>
      (hcont _ ⟨y.1.2, fun ⟨w, hw, e⟩ => y.2 ((Subtype.ext e : w = y.1) ▸ hw)⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(by fun_prop : Continuous fun y : ↥Lᶜ =>
          ((y : X) : EuclideanSpace ℝ (Fin 3))).tendsto y, Filter.Eventually.of_forall fun w =>
            ⟨w.1.2, fun ⟨v, hv, e⟩ => w.2 ((Subtype.ext e : v = w.1) ▸ hv)⟩⟩)) _⟩
  have hnotL : ∀ w : seifertCut X β,
      (⟨w.1, w.2.1⟩ : X) ∈ Lᶜ := fun w ⟨q, hq⟩ =>
    w.2.2 ⟨(q.1, (q.2 : ℝ), 0), ⟨trivial, q.2.2, by norm_num⟩, congrArg Subtype.val hq⟩
  let i : C(seifertCut X β, ↥Lᶜ) := ⟨fun w => ⟨⟨w.1, w.2.1⟩, hnotL w⟩, by fun_prop⟩
  have hi : Function.Injective (FundamentalGroup.map i x) :=
    FundamentalGroup.map_injective_of_comp_eq_id i r
      (ContinuousMap.ext fun w => Subtype.ext (if_pos w.2)) x
  intro a b hab
  refine hi (hcompl (i x) ?_)
  rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
  exact hab

end IsSeifertBand

end LowDimensionalTopology.Tower
