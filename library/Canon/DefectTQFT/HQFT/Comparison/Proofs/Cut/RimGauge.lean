/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.SlotEnds

/-!
# The gauge of a cut book that is one on the rim

When the paths to the base point on the cut book of a presentation are, at the ends of the slits of
the coupons and on their near sides, the paths of the rim along a homotopy to the map of the
filling, moved in the box along the side, a gauge that is one at these points and on the far sides
gives the two ends of the book the labels of the rows, and the way from the bottom to the near side
of a coupon the element of the coupon.

## Main results

* `FurtherProofs.HQFTComparison.exists_gauge_rim`: the gauge.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT (PathDegree)
open DefectTQFT.SurgeryHQFT.OpenBook

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {G : Type w'} [Group G]

/-- A row keeps its labels under a gauge with the same values at its vertices. -/
theorem isRowLabelledAt_gauge_congr {N : Type} [TopologicalSpace N] {ρ : PathDegree N G}
    {g : C(punctured n, N)} {m m' : N → G} {t d : Fin n → G}
    (h : IsRowLabelledAt w ((ρ.gauge m).comap g) t d)
    (e : ∀ v, m' (g (vertexPt v)) = m (g (vertexPt v))) :
    IsRowLabelledAt w ((ρ.gauge m').comap g) t d := by
  have key : ∀ z a b, ((ρ.gauge m').comap g).deg (rowPath w z a b) =
      ((ρ.gauge m).comap g).deg (rowPath w z a b) := fun z a b => by
    rw [deg_rowPath_gauge, deg_rowPath_gauge, e, e]
  exact ⟨fun l => (key _ _ _).trans (h.leg l), fun l => (key _ _ _).trans (h.lower l),
    fun l => (key _ _ _).trans (h.upper l), fun j hj => (key _ _ _).trans (h.rim j hj)⟩

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- **A gauge that is one on the rim gives the two ends the labels of the rows**, and the way
below the slots to the near side of a coupon its element. -/
theorem exists_gauge_rim (f : C(CutBook Q.word Q.layout.rects, X)) (η : ∀ p, Path (f p) x)
    (H : (f.restrict (supportFree P (bookPlace Q))).Homotopy (pulledMap P (bookPlace Q)))
    (hend : ∀ a d (p : supportFree P (bookPlace Q)),
      bookPlace Q p = rimVertex P.graph (.inr (a, d)) →
        (η p).Homotopic ((H.evalAt p).trans (rimPath P ⟨bookPlace Q p, p.2⟩)))
    (hedge : ∀ c, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ (p : supportFree P (bookPlace Q)),
      bookPlace Q p = P.graph.coupon c (u, 1 / 2, 1) →
        ∀ q : Path (⟨bookPlace Q p, p.2⟩ : ↥P.graph.supportᶜ)
          ⟨rimVertex P.graph (.inl (c, false)), rimVertex_mem P.graph _⟩,
          (∀ t, (q t : P.bare.W) = P.graph.coupon c (boxMix (u, 1 / 2, 1) (poleBox false) t)) →
            (η p).Homotopic ((H.evalAt p).trans ((q.map P.map.continuous).trans
              (rimPath P ⟨rimVertex P.graph (.inl (c, false)), rimVertex_mem P.graph _⟩)))) :
    ∃ m : CutBook Q.word Q.layout.rects → G,
      IsRowLabelledAt Q.word (((holonomyDegree φ f η).gauge m).comap
        (pageFront Q.word Q.layout.rects)) (fun i => (Q.topAt i).1) Q.slotDegree ∧
      (IsRowLabelledAt Q.word (((holonomyDegree φ f η).gauge m).comap
        (pageBack Q.word Q.layout.rects)) (fun i => (Q.bottomAt i).1)
          fun j => Q.slotDegree ((Braid.strandPerm Q.word).symm j)) ∧
      (∀ a d p, bookPlace Q p = rimVertex P.graph (.inr (a, d)) → m p = 1) ∧
      (∀ c (d : Bool), ∀ u ∈ Ioo (0 : ℝ) 1, ∀ p,
        bookPlace Q p = P.graph.coupon c (u, (poleBox d).2) → m p = 1) ∧
      ∀ c, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ (q : punctured Q.slots), (q : ℂ) = edgePoint Q c u 1 →
        ∀ p : Path (vertexPt (n := Q.slots) .bottom) q, (∀ t, (p t : ℂ).im < 0) →
          (((holonomyDegree φ f η).gauge m).comap (pageFront Q.word Q.layout.rects)).deg p =
            Q.shift c := by
  classical
  let γ : ∀ z, Path x z := fun z =>
    if h : z = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x z
  have hγ : γ x = Path.refl x := (dif_pos rfl).trans rfl
  obtain ⟨m₀, m', hm₀, hdeg, hfront, hback, hbottom⟩ := exists_gauge_viewedBook Q γ hγ f η H
  have hfront' := PathDegree.gauge_gauge (holonomyDegree φ f η) m₀ m' ▸ hfront
  have hback' := PathDegree.gauge_gauge (holonomyDegree φ f η) m₀ m' ▸ hback
  set front := pageFront Q.word Q.layout.rects
  -- the values at the ends of the slits of the arcs
  have hleft : ∀ a : P.graph.Arc, m' (front (endPt (Q.slot a) false)) =
      (pathClass φ γ (Q.homotopy.evalAt
        ⟨rimVertex P.graph (.inr (a, false)), rimVertex_mem P.graph _⟩))⁻¹ *
          pathClass φ γ (cornerPath P (.inr (a, false))) := fun a => by
    have e₀ : Stages.row (.inl (Q.slot a, false))
        (Stages.turnover (Stages.rowClockwise (.inl (Q.slot a, false))) 0) = .bottom := by
      simp [Stages.row, Stages.rowClockwise, Stages.turnover, Equiv.swap_apply_def]
    have e₁ : Stages.row (.inl (Q.slot a, false))
        (Stages.turnover (Stages.rowClockwise (.inl (Q.slot a, false))) 1) =
          Model.Vertex.leftEnd (Q.slot a) := by
      simp [Stages.row, Stages.rowClockwise, Stages.turnover]
    have h := hfront.leg (Q.slot a)
    rw [deg_rowPath_gauge, e₀, e₁, deg_rowPath_leg,
      show vertexPt (n := Q.slots) (.leftEnd (Q.slot a)) = endPt (Q.slot a) false from
        Subtype.ext (rowPoint_end (Q.slot a) false), hbottom] at h
    set η' := ((holonomyDegree φ f η).gauge m₀).comap front
    have key : η'.deg (leg (Q.slot a)) * η'.deg (quarterPath (Q.slot a)) *
        m' (front (endPt (Q.slot a) false)) = (Q.topAt (Q.slot a)).1 := by
      refine Eq.trans ?_ h
      group
    rw [deg_toLeftEnd Q γ hγ hdeg a] at key
    refine Eq.trans ?_ (b := ((Q.topAt (Q.slot a)).1 *
      (pathClass φ γ (cornerPath P (.inr (a, false))))⁻¹ * pathClass φ γ (Q.homotopy.evalAt
        ⟨rimVertex P.graph (.inr (a, false)), rimVertex_mem P.graph _⟩))⁻¹ *
          (Q.topAt (Q.slot a)).1) (by group)
    nth_rw 2 [← key]
    group
  have hright : ∀ a : P.graph.Arc, m' (front (endPt (Q.slot a) true)) =
      (pathClass φ γ (Q.homotopy.evalAt
        ⟨rimVertex P.graph (.inr (a, true)), rimVertex_mem P.graph _⟩))⁻¹ *
          pathClass φ γ (cornerPath P (.inr (a, true))) := fun a => by
    have e₁ : Stages.row (.inl (Q.slot a, false))
        (Stages.turnover (Stages.rowClockwise (.inl (Q.slot a, false))) 1) =
          Model.Vertex.leftEnd (Q.slot a) := by
      simp [Stages.row, Stages.rowClockwise, Stages.turnover]
    have e₂ : Stages.row (.inl (Q.slot a, false))
        (Stages.turnover (Stages.rowClockwise (.inl (Q.slot a, false))) 2) =
          Model.Vertex.rightEnd (Q.slot a) := by
      simp [Stages.row, Stages.rowClockwise, Stages.turnover]
    have h := hfront.lower (Q.slot a)
    rw [deg_rowPath_gauge, e₁, e₂, deg_lowerHalf Q γ hdeg a,
      show vertexPt (n := Q.slots) (.leftEnd (Q.slot a)) = endPt (Q.slot a) false from
        Subtype.ext (rowPoint_end (Q.slot a) false),
      show vertexPt (n := Q.slots) (.rightEnd (Q.slot a)) = endPt (Q.slot a) true from
        Subtype.ext (rowPoint_end (Q.slot a) true), hleft] at h
    rw [mul_eq_one_iff_inv_eq] at h
    rw [← h]
    group
  let m : CutBook Q.word Q.layout.rects → G := fun p =>
    if ∃ c d u, u ∈ Ioo (0 : ℝ) 1 ∧ bookPlace Q p = P.graph.coupon c (u, (poleBox d).2) then 1
    else m₀ p * m' p
  have habs : ∀ d : Bool, |cond d (-1) (1 : ℝ)| = 1 := fun d => by cases d <;> simp
  have hrow : ∀ v, m (front (vertexPt v)) = m₀ (front (vertexPt v)) * m' (front (vertexPt v)) :=
    fun v => if_neg (by
      rintro ⟨c, d, u, hu, h⟩
      exact pageFront_ne_edge Q v c (Ioo_subset_Icc_self hu) (habs d) h)
  have hrow' : ∀ v, m (pageBack Q.word Q.layout.rects (vertexPt v)) =
      m₀ (pageBack Q.word Q.layout.rects (vertexPt v)) *
        m' (pageBack Q.word Q.layout.rects (vertexPt v)) :=
    fun v => if_neg (by
      rintro ⟨c, d, u, hu, h⟩
      exact pageBack_ne_edge Q v c (Ioo_subset_Icc_self hu) (habs d) h)
  refine ⟨m, isRowLabelledAt_gauge_congr hfront' hrow, isRowLabelledAt_gauge_congr hback' hrow',
    fun a b p hp => ?_, fun c d u hu p hp => if_pos ⟨c, d, u, hu, hp⟩, fun c u hu q hq p hpim => ?_⟩
  · obtain rfl : p = front (endPt (Q.slot a) b) :=
      bookPlace_injective Q (hp.trans (bookPlace_pageFront_end Q a b).symm)
    have he : endPt (Q.slot a) b = vertexPt (bif b then .rightEnd (Q.slot a)
        else .leftEnd (Q.slot a)) := Subtype.ext (rowPoint_end (Q.slot a) b).symm
    refine ((congrArg (fun z => m (front z)) he).trans (hrow _)).trans ?_
    rw [← he]
    have hmem : front (endPt (Q.slot a) b) ∈ supportFree P (bookPlace Q) := by
      show bookPlace Q _ ∈ P.graph.supportᶜ
      rw [hp]
      exact rimVertex_mem P.graph _
    have hcls : ∀ q : ↥P.graph.supportᶜ, (q : P.bare.W) = rimVertex P.graph (.inr (a, b)) →
        pathClass φ γ (rimPath P q) = pathClass φ γ (cornerPath P (.inr (a, b))) ∧
        pathClass φ γ (Q.homotopy.evalAt q) = pathClass φ γ (Q.homotopy.evalAt
          ⟨rimVertex P.graph (.inr (a, b)), rimVertex_mem P.graph _⟩) := by
      rintro ⟨q, hq⟩ rfl
      exact ⟨by rw [rimPath_vertex], rfl⟩
    obtain ⟨e₁, e₂⟩ := hcls ⟨_, hmem⟩ hp
    have hη' := ((pathClass_congr φ γ (hend a b ⟨_, hmem⟩ hp)).trans
      (pathClass_trans φ γ (H.evalAt ⟨_, hmem⟩) (rimPath P ⟨_, hmem⟩))).trans
        (congrArg (pathClass φ γ (H.evalAt ⟨_, hmem⟩) * ·) e₁)
    rw [hm₀ ⟨_, hmem⟩, e₂, hη']
    cases b
    · rw [hleft]
      group
    · rw [hright]
      group
  · have hu' := Ioo_subset_Icc_self hu
    have hb := bookPlace_pageFront_edge Q c hu' (by norm_num) hq
    have hmem : front q ∈ supportFree P (bookPlace Q) := by
      show bookPlace Q _ ∈ P.graph.supportᶜ
      rw [hb]
      exact P.graph.coupon_notMem c ⟨hu', by norm_num, by norm_num⟩ one_ne_zero
    have m₁ : (u, (1 / 2 : ℝ), (1 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box :=
      ⟨hu', by norm_num, by norm_num⟩
    let l : Path (⟨bookPlace Q (front q), hmem⟩ : ↥P.graph.supportᶜ)
        ⟨rimVertex P.graph (.inl (c, false)), rimVertex_mem P.graph _⟩ :=
      (boxCurve P.graph (P.graph.isBoxEmbedding_coupon c) m₁ (poleBox_mem false)
        (couponMix_notMem P.graph c m₁ (poleBox_mem false) (by simp [poleBox])
          one_ne_zero)).cast (Subtype.ext hb) rfl
    have hη' := ((pathClass_congr φ γ (hedge c u hu ⟨_, hmem⟩ hb l fun _ => rfl)).trans
      (pathClass_trans φ γ (H.evalAt ⟨_, hmem⟩) _)).trans
        (congrArg (pathClass φ γ (H.evalAt ⟨_, hmem⟩) * ·) (pathClass_trans φ γ
          (l.map P.map.continuous) _))
    rw [rimPath_vertex, pathClass_cornerPath_pole,
      pathClass_eq_mapDegree φ γ P.map (l.map P.map.continuous) l fun _ => rfl] at hη'
    have hd := deg_toEdge Q γ hγ hdeg c hu' hq p hpim l rfl fun _ => rfl
    rw [PathDegree.comap_deg, PathDegree.gauge_deg] at hd ⊢
    have hmq : m (front q) = 1 := if_pos ⟨c, false, u, hu, hb⟩
    rw [hrow, hmq]
    calc _ = (m' (front (vertexPt .bottom)))⁻¹ *
          ((m₀ (front (vertexPt .bottom)))⁻¹ *
            (holonomyDegree φ f η).deg (p.map front.continuous) * m₀ (front q)) *
          (m₀ (front q))⁻¹ := by group
      _ = _ := by
        rw [hd, hbottom, hm₀ ⟨_, hmem⟩, hη']
        simp only [front]
        group

end FurtherProofs.HQFTComparison

end
