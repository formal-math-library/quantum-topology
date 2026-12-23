/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.ArchNontrivial
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Peel
import Canon.Lemmas.QuantumTrace.BadArc.Flat
import Canon.Lemmas.Skein.MullerBasisProof.Corners.DiagramProduct
import Canon.Lemmas.Skein.MullerBasisProof.Corners.PlusSystem

/-!
# A corner band with the states `+` times a diagram is a diagram

In a glued space of ideal triangles let a positively ordered tangle without the state `-` stand
over a simple diagram.  The standard curve of a chart deep enough in a cusp misses a straight
position of the diagram, so the products, in both orders, of the tangle and of a band with the
states `+` over this curve are, up to units, classes of positively ordered tangles without the
state `-` over the simple diagram enlarged by the curve.

## Main statements

* `Skein.StatedTangle.exists_mk_eq_smul_positivelyOrdered`: a system with the states `+` in the
  positive order.
* `Skein.StatedSkein.exists_cornerBand_mul_mem_orbit`: the product.
-/

open Set Function Surface Surface.IdealRealization Surface.ClosurePattern
open Skein.PuncturedHalfPlane (arch_ne_zero)
open scoped Topology ContDiff Manifold

universe u t

noncomputable section

namespace Skein

variable {F : Type u} {E : Type t} [Finite F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)]

/-- **The positive order.**  The class of a system with the states `+` is, up to a unit, the
class of a positively ordered tangle without the state `-` over the same curves and arcs. -/
theorem StatedTangle.exists_mk_eq_smul_positivelyOrdered (hsurj : ∀ e, ∃ f k, side f k = e)
    (R : Type*) [CommRing R] (r : Rˣ) {n m : ℕ} {δ : Fin n → ℝ → IdealRealization side}
    {α : Fin m → ℝ → IdealRealization side} (hS : IsLoopArcSystem δ α)
    (htr : ∀ p : Fin m × Bool, IsTransverseEnd (α p.1) (endParam p.2))
    {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hζp : ∀ i, Periodic (ζ i) 1)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i => verticalBand (δ i) (ζ i) ρ) fun j => verticalBand (α j) (η j) ρ) :
    ∃ D : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side),
      Prod.fst '' D.1.1 = (⋃ i, range (δ i)) ∪ ⋃ j, α j '' Icc 0 1 ∧
      (∀ z, {x : ℝ | (z, x) ∈ D.1.1}.OrdConnected) ∧
      D.IsPositivelyOrdered (orientation (side := side)) ∧ D.1.2 (-1) = ∅ ∧
      StatedSkein.mk (orientation (side := side)) R r (StatedTangle.ofParam h fun _ _ => 1) ∈
        MulAction.orbit Rˣ (StatedSkein.mk (orientation (side := side)) R r D) := by
  classical
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  set o := orientation (side := side)
  set B := (𝓡∂ 2).boundary (IdealRealization side) with hB
  -- the side and the parameter of every end
  have hplace : ∀ p : Fin m × Bool, ∃ (b : BoundarySide side) (x : idealTriangle),
      (x : Fin 3 → ℝ) (b.1.2 + 2) = 0 ∧
      IdealRealization.mk side b.1.1 x = α p.1 (endParam p.2) := fun p =>
    let ⟨b, hb⟩ := mem_iUnion.1 (boundary_eq_iUnion_sideSet.subset (hS.end_mem p))
    ⟨b, hb⟩
  choose bs X hX0 hXe using hplace
  set pos : Fin m × Bool → ℝ := fun p => (X p : Fin 3 → ℝ) ((bs p).1.2 + 1) with hposdef
  have hside : ∀ p q : Fin m × Bool,
      connectedComponentIn B (α p.1 (endParam p.2)) =
        connectedComponentIn B (α q.1 (endParam q.2)) → bs p = bs q := fun p q hpq => by
    refine eq_of_mem_sideSet (z := α q.1 (endParam q.2)) ?_ ⟨X q, hX0 q, hXe q⟩
    rw [← connectedComponentIn_boundary_eq_sideSet hsurj
      (show α p.1 (endParam p.2) ∈ sideSet (bs p) from ⟨X p, hX0 p, hXe p⟩), hpq]
    exact mem_connectedComponentIn (hS.end_mem q)
  have hend : ∀ p q : Fin m × Bool, α p.1 (endParam p.2) = α q.1 (endParam q.2) → p = q := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ e
    obtain ⟨rfl, ht⟩ := hS.eq_imp j j' _ (endParam_mem_Icc b) _ (endParam_mem_Icc b') e
    cases b <;> cases b' <;> simp_all [endParam]
  have hne : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn B (α p.1 (endParam p.2)) =
        connectedComponentIn B (α q.1 (endParam q.2)) → pos p ≠ pos q := by
    intro p q hpq e he
    have hb := hside p q e
    refine hpq (hend p q ?_)
    rw [← hXe p, ← hXe q, ← hb]
    refine congrArg _ (DiagonalExchange.ext_at (bs p).1.2 ?_ ?_ ((hX0 p).trans ?_))
    · have h0 := hX0 q
      rw [← hb] at h0
      have h1 : (X p : Fin 3 → ℝ) ((bs p).1.2 + 1) = (X q : Fin 3 → ℝ) ((bs p).1.2 + 1) := by
        simpa only [hposdef, ← hb] using he
      linarith [idealTriangle_sum (X p).2 (bs p).1.2, idealTriangle_sum (X q).2 (bs p).1.2, hX0 p]
    · simpa only [hposdef, ← hb] using he
    · rw [hb]
      exact (hX0 q).symm
  have hchart : ∀ p q : Fin m × Bool, connectedComponentIn B (α p.1 (endParam p.2)) =
        connectedComponentIn B (α q.1 (endParam q.2)) → pos q < pos p →
      ∃ ψ : EuclideanHalfSpace 2 → IdealRealization side, IsOrientedHalfDisc o ψ ∧
        α p.1 (endParam p.2) = ψ (halfPlanePt 0 (-1)) ∧
        α q.1 (endParam q.2) = ψ (halfPlanePt 0 1) := by
    intro p q e hlt
    have hb := hside p q e
    simp only [hposdef, ← hb] at hlt
    exact exists_isOrientedHalfDisc_of_isSidePoint
      (IdealTriangulation.isSmooth_ofSide (side := side) hsurj)
      (isBoundaryEdge_ofSide_side hsurj (bs p)) ⟨X p, hX0 p, rfl, hXe p⟩
      ⟨X q, hb ▸ hX0 q, rfl, hb ▸ hXe q⟩ hlt
  -- a point which comes before another on the boundary has the smaller parameter
  have hprec : ∀ p q : Fin m × Bool,
      BoundaryPrecedes o (α p.1 (endParam p.2)) (α q.1 (endParam q.2)) →
      connectedComponentIn B (α p.1 (endParam p.2)) =
        connectedComponentIn B (α q.1 (endParam q.2)) ∧ pos p < pos q := by
    intro p q hpr
    obtain ⟨ψ, hψ, v, -, w, -, hv, hw, -, hvp, hwq⟩ := id hpr
    have hqc : α q.1 (endParam q.2) ∈ connectedComponentIn B (α p.1 (endParam p.2)) := by
      refine (isPreconnected_range (hψ.1.continuous.comp
        HalfPlaneBoundary.continuous_bpt)).subset_connectedComponentIn
        ⟨v.1 1, by rw [Function.comp_apply, ← HalfPlaneBoundary.eq_bpt hv, hvp]⟩ ?_
        ⟨w.1 1, by rw [Function.comp_apply, ← HalfPlaneBoundary.eq_bpt hw, hwq]⟩
      rintro _ ⟨s, rfl⟩
      exact (hψ.2.2.2 _).2 (HalfPlaneBoundary.bpt_val_zero s)
    have e : connectedComponentIn B (α p.1 (endParam p.2)) =
        connectedComponentIn B (α q.1 (endParam q.2)) := connectedComponentIn_eq hqc
    refine ⟨e, ?_⟩
    have hnc : ¬ IsCompact (connectedComponentIn B (α p.1 (endParam p.2))) := by
      rw [hB, connectedComponentIn_boundary_eq_sideSet hsurj
        (show α p.1 (endParam p.2) ∈ sideSet (bs p) from ⟨X p, hX0 p, hXe p⟩), sideSet_eq]
      exact not_isCompact_of_sideSet_subset (r := 0) one_pos fun z hz _ => hz
    have hasymm := BoundaryDirection.not_boundaryPrecedes_symm hnc hpr
    by_contra hcon
    by_cases hpq : p = q
    · exact hasymm (hpq ▸ hpr)
    · have hlt : pos q < pos p := lt_of_le_of_ne (not_lt.1 hcon) (hne q p (Ne.symm hpq) e.symm)
      have hb := hside p q e
      simp only [hposdef, ← hb] at hlt
      refine hasymm ?_
      rw [← hXe p, ← hXe q, ← hb]
      exact MullerSmoothing.boundaryPrecedes_of_param_lt hsurj (bs p) (hX0 p) (hb ▸ hX0 q) hlt
  -- the ranks of the parameters as heights
  set rk : Fin m × Bool → ℝ := fun p =>
    ((Finset.univ.filter fun q => pos q < pos p).card : ℝ) with hrk
  have hrk1 : ∀ p q : Fin m × Bool, pos p < pos q → rk p + 1 ≤ rk q := fun p q hlt => by
    simp only [hrk]
    refine mod_cast Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hx).2.trans hlt⟩) |>.2 ⟨p, ?_, ?_⟩)
    · simpa using hlt
    · simp
  set H : Fin m → ℝ → ℝ := fun j t => (1 - t) * rk (j, false) + t * rk (j, true) with hH
  have hHe : ∀ p : Fin m × Bool, H p.1 (endParam p.2) = rk p := by
    rintro ⟨j, b⟩
    cases b <;> simp [hH, endParam]
  have hHc : ∀ j, ContDiffOn ℝ ∞ (H j) (Icc 0 1) := fun j => by
    simp only [hH]
    fun_prop
  have h' := hS.isTangleParam (ρ := 1 / 4) (by norm_num) hζ hζp hHc fun p q hpq e => by
    rw [hHe, hHe]
    rcases lt_or_gt_of_ne (hne p q hpq e) with hlt | hlt
    · rw [abs_sub_comm]
      exact lt_of_lt_of_le (by norm_num)
        ((le_sub_iff_add_le'.2 (hrk1 p q hlt)).trans (le_abs_self _))
    · exact lt_of_lt_of_le (by norm_num)
        ((le_sub_iff_add_le'.2 (hrk1 q p hlt)).trans (le_abs_self _))
  obtain ⟨u, hu⟩ := hS.exists_mk_eq_smul o R r htr hne hchart hρ (by norm_num) hζ hζp hζ hζp hη hHc
    h h'
  refine ⟨StatedTangle.ofParam h' fun _ _ => 1, image_fst_bandSystemSet_verticalBand,
    fun z => hS.ordConnected_fibre_bandSystemSet (by norm_num) hζp z, ?_, bandEnds_one_neg_one _,
    ⟨u, hu.symm⟩⟩
  -- the positive order
  intro x hx y hy hxy
  obtain ⟨ψ, hψ, v, -, w, -, hv, hw, -, hvx, hwy⟩ := id hxy
  have hfind : ∀ z ∈ (StatedTangle.ofParam h' fun _ _ => (1 : ℤˣ)).1.1, z.1 ∈ B →
      ∃ p : Fin m × Bool, z.1 = α p.1 (endParam p.2) ∧ |z.2 - rk p| ≤ 1 / 4 := by
    rintro z (⟨i, s, t, -, rfl⟩ | hz) hzB
    · exact absurd hzB (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
        (hS.isCurveSystem.isInteriorPoint i s))
    · obtain ⟨j, ⟨t, s⟩, ⟨ht, hts⟩, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨b, rfl⟩ : ∃ b, endParam b = t := by
        rcases (hS.mem_boundary_iff j t ht).1 hzB with h | h
        exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
      refine ⟨(j, b), rfl, ?_⟩
      rw [← hHe (j, b)]
      change |H j (endParam b) + 1 / 4 * s - H j (endParam b)| ≤ 1 / 4
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_of_le_one_right (by norm_num) (abs_le.2 hts)
  obtain ⟨p, hp, hp'⟩ := hfind x hx (hvx ▸ (hψ.2.2.2 _).2 hv)
  obtain ⟨q, hq, hq'⟩ := hfind y hy (hwy ▸ (hψ.2.2.2 _).2 hw)
  rw [hp, hq] at hxy
  have h1 := hrk1 p q (hprec p q hxy).2
  rw [abs_le] at hp' hq'
  linarith

open MullerSmoothing in
/-- **A corner band times a diagram.**  For a positively ordered tangle `D` without the state `-`
over a simple diagram and a chart in a cusp, deep enough, the products of `D` with a band with
the states `+`, `+` over the standard curve of the chart are, up to units, classes of such
tangles. -/
theorem StatedSkein.exists_cornerBand_mul_mem_orbit [Nonempty F]
    (hsurj : ∀ e, ∃ f k, side f k = e) (R : Type*) [CommRing R] (r : Rˣ)
    (D : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side))
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' D.1.1))
    (hf : ∀ z : IdealRealization side, {x : ℝ | (z, x) ∈ D.1.1}.OrdConnected)
    (hpos : D.IsPositivelyOrdered (orientation (side := side))) (hneg : D.1.2 (-1) = ∅) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b : BoundarySide side) (c : ℝ)
      (ψ : EuclideanHalfSpace 2 → IdealRealization side), 0 < c → c ≤ ε →
      IsCuspCorner b.1.1 b.1.2 c ψ → ∀ (η₀ : ℝ → ℝ) (ρ₀ : ℝ), 0 < ρ₀ →
      ContDiffOn ℝ ∞ η₀ (Icc 0 1) →
      ∀ (hU : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0)
        fun _ : Fin 1 => verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) η₀ ρ₀)
        (top : Bool),
      ∃ D' : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side),
        IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' D'.1.1) ∧
        (∀ z, {x : ℝ | (z, x) ∈ D'.1.1}.OrdConnected) ∧
        D'.IsPositivelyOrdered (orientation (side := side)) ∧ D'.1.2 (-1) = ∅ ∧
        (bif top then StatedSkein.mk (orientation (side := side)) R r (arcTangle hU 1 1) *
            StatedSkein.mk (orientation (side := side)) R r D
          else StatedSkein.mk (orientation (side := side)) R r D *
            StatedSkein.mk (orientation (side := side)) R r (arcTangle hU 1 1)) ∈
          MulAction.orbit Rˣ (StatedSkein.mk (orientation (side := side)) R r D') := by
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  obtain ⟨n, m, c₀, γ₀, γ, ζ, η, ρ, σ, num, hev, e, h⟩ :=
    exists_isStraightDiagram hsurj D hD hf hpos
  obtain rfl := h.state_eq_one hneg
  have hS := h.isLoopArcSystem
  have hmk : StatedSkein.mk (orientation (side := side)) R r D =
      StatedSkein.mk (orientation (side := side)) R r
        (StatedTangle.ofParam h.isTangleParam fun _ _ => (1 : ℤˣ)) := by
    unfold StatedSkein.mk
    rw [h.mk_eq]
  set K := (⋃ i, range (c₀ i)) ∪ ⋃ k, γ k '' Icc 0 1 with hKdef
  have hKsimple : IsSimpleDiagram (𝓡∂ 2) K := h.isSimpleDiagram hD
  have hKc : IsCompact K := by
    refine (isCompact_iUnion fun i => ?_).union
      (isCompact_iUnion fun k =>
        isCompact_Icc.image_of_continuousOn (hS.contMDiffOn k).continuousOn)
    rw [← (hS.isCurveSystem.periodic i).image_Icc one_pos 0]
    exact isCompact_Icc.image (hS.isCurveSystem.contMDiff i).continuous
  obtain ⟨a, ha0, ha⟩ := hKc.exists_forall_le' continuous_cuspRadius.continuousOn (a := 0)
    fun z _ => cuspRadius_pos z
  refine ⟨min (1 / 16) (a / 4), lt_min (by norm_num) (by linarith), ?_⟩
  intro b c ψ hc hcε hcusp η₀ ρ₀ hρ₀ hη₀ hU top
  have hc' : c ≤ 1 / 16 := hcε.trans (min_le_left _ _)
  have hψ : IsOrientedCorner (orientation (side := side)) ψ :=
    hcusp.isOrientedCorner hsurj b.2 hc hc'
  set g : ℝ → IdealRealization side := fun t => ψ (arch (fun t => 2 * t - 1) t) with hg
  have hgb : ∀ t ∈ Icc (0 : ℝ) 1,
      (g t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ t = 0 ∨ t = 1) := fun t ht =>
    VerticalArcTangle.curve_mem_boundary_iff hψ.isTangleParam_arch ht
  have hgs := VerticalArcTangle.contMDiffOn_curve hψ.isTangleParam_arch
  have hdis : ∀ t, g t ∉ K := fun t ht => by
    have h1 := ha _ ht
    rw [hg, hcusp.cuspRadius_eq hc hc' (arch_ne_zero t)] at h1
    linarith [norm_cuspSqueezeC_lt hc (arch (fun t => 2 * t - 1) t),
      hcε.trans (min_le_right _ _)]
  set α : Fin (m + 1) → ℝ → IdealRealization side := Fin.snoc γ g with hα
  have hSα : IsLoopArcSystem c₀ α := by
    refine ⟨hS.isCurveSystem, fun j => ?_, fun j => ?_, fun j => ?_, ?_, fun j => ?_⟩
    · cases j using Fin.lastCases with
      | last => simpa only [hα, Fin.snoc_last] using hgs
      | cast j => simpa only [hα, Fin.snoc_castSucc] using hS.contMDiffOn j
    · cases j using Fin.lastCases with
      | last =>
        rw [show α (Fin.last m) = g from Fin.snoc_last ..]
        exact fun t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero hψ.isTangleParam_arch ht
      | cast j =>
        rw [show α j.castSucc = γ j from Fin.snoc_castSucc ..]
        exact hS.mfderivWithin_ne_zero j
    · cases j using Fin.lastCases with
      | last => simpa only [hα, Fin.snoc_last] using hgb
      | cast j => simpa only [hα, Fin.snoc_castSucc] using hS.mem_boundary_iff j
    · intro j j' t ht t' ht' e
      cases j using Fin.lastCases <;> cases j' using Fin.lastCases <;>
        simp only [hα, Fin.snoc_last, Fin.snoc_castSucc] at e
      · exact ⟨rfl, hψ.injOn_arch ht ht' e⟩
      · exact (hdis t (Or.inr (mem_iUnion.2 ⟨_, t', ht', e.symm⟩))).elim
      · exact (hdis t' (Or.inr (mem_iUnion.2 ⟨_, t, ht, e⟩))).elim
      · obtain ⟨rfl, rfl⟩ := hS.eq_imp _ _ t ht t' ht' e
        exact ⟨rfl, rfl⟩
    · cases j using Fin.lastCases with
      | last =>
        simp only [hα, Fin.snoc_last]
        exact fun i s t _ e => hdis t (Or.inl (mem_iUnion.2 ⟨i, s, e.symm⟩))
      | cast j => simpa only [hα, Fin.snoc_castSucc] using hS.ne_curve j
  have htr : ∀ p : Fin (m + 1) × Bool, Skein.IsTransverseEnd (α p.1) (endParam p.2) := by
    rintro ⟨j, b'⟩
    cases j using Fin.lastCases with
    | last => simpa only [hα, Fin.snoc_last] using hψ.isTransverseEnd_arch b'
    | cast j => simpa only [hα, Fin.snoc_castSucc] using (h.isTransverseEnd (j, b')).toLead
  obtain ⟨H, hH, hHc, hprod⟩ := hSα.exists_mk_mul_mk_eq (o := orientation (side := side)) (R := R)
    (r := r) h.pos h.contDiff h.periodic h.contDiffOn h.isTangleParam hρ₀ hη₀ hU top
  obtain ⟨D', hD', hord, hposD, hnegD, horb⟩ := StatedTangle.exists_mk_eq_smul_positivelyOrdered
    hsurj R r hSα htr h.pos h.contDiff h.periodic hHc hH
  refine ⟨D', ?_, hord, hposD, hnegD, ?_⟩
  · have hset : (⋃ j, α j '' Icc 0 1) = (⋃ k, γ k '' Icc 0 1) ∪ g '' Icc 0 1 := by
      ext z
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ', hα, Fin.snoc_last, Fin.snoc_castSucc]
    rw [hD', hset, ← union_assoc, ← hKdef]
    refine hKsimple.union_arc hKc.isClosed hgs.continuousOn hψ.injOn_arch hgb
      (Set.disjoint_left.2 fun z hz ⟨t, _, e⟩ => hdis t (e.symm ▸ hz)) ?_
    exact IsCornerChart.not_isTrivialArc_arch hsurj
      ⟨hψ.1.continuousOn, hψ.2.2.1, hψ.2.2.2.1⟩
  · have harc : arcTangle hU (1 : ℤˣ) 1 = StatedTangle.ofParam hU fun _ _ => (1 : ℤˣ) := by
      unfold arcTangle
      congr 1
    rw [harc, hmk, hprod]
    exact horb

end Skein
