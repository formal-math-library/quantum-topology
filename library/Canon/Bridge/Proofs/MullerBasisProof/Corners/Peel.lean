/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Normal.StraightSimple
import Canon.Lemmas.Skein.MullerBasisProof.Class.Heights
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Reorder
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Stacking
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.Wall.EndOrder

/-!
# The components with the states `-` are factors of a diagram

In a straight position of a positively ordered tangle over a simple diagram, with one state on
the two ends of every arc, the arcs with the states `-` can be lifted above all the others, each
one to a layer of its own: the ends with the state `+` which this moves down are earlier on the
boundary, so the class changes by a unit.  So the class of the tangle is, up to a unit, the
product of the single arcs with the states `-`, `-` and of the positively ordered diagram of the
closed curves and the arcs with the states `+`.

## Main statements

* `Skein.MullerSmoothing.IsStraightDiagram.exists_mk_ofParam_eq_prod_mul`: any set of arcs.
-/

open Set Function Surface Surface.IdealRealization Surface.ClosurePattern
open scoped Topology ContDiff Manifold

universe u t

noncomputable section

namespace Skein.MullerSmoothing

variable {F : Type u} {E : Type t} [Finite F] {side₀ : F → Fin 3 → E}
  [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)} {P : ClosurePattern side₀} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ₀ γ : Fin m → ℝ → IdealRealization side₀}
  {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} {σ : Fin m → Bool → ℤˣ}
  {e : Fin m × Bool ≃ P.End}

namespace IsStraightDiagram

/-- The curves and arcs are a system of curves and arcs. -/
theorem isLoopArcSystem (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e) :
    IsLoopArcSystem c γ :=
  ⟨h.isFanInput.isCurveSystem, h.isFanInput.contMDiffOn, h.isFanInput.mfderivWithin_ne_zero,
    h.isFanInput.mem_boundary_iff, h.isFanInput.eq_imp,
    fun j i s t ht => h.isFanInput.ne_curve j i s t ht⟩

/-- Two ends on one component of the boundary, the second lower, lie in a chart in which the
second is the earlier. -/
theorem exists_chart (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e) (p q : Fin m × Bool)
    (hpq : connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀))
        (γ p.1 (endParam p.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀)) (γ q.1 (endParam q.2)))
    (hlt : η q.1 (endParam q.2) < η p.1 (endParam p.2)) :
    ∃ ψ : EuclideanHalfSpace 2 → IdealRealization side₀,
      IsOrientedHalfDisc (orientation (side := side₀)) ψ ∧
        γ p.1 (endParam p.2) = ψ (halfPlanePt 0 (-1)) ∧
        γ q.1 (endParam q.2) = ψ (halfPlanePt 0 1) := by
  have hmem := h.isLoopArcSystem.end_mem p
  obtain ⟨b, xa, ha, hxa⟩ := mem_iUnion.1
    (ClosurePattern.boundary_eq_iUnion_sideSet (side₀ := side₀) ▸ hmem)
  have hq : γ q.1 (endParam q.2) ∈ ClosurePattern.sideSet b := by
    rw [← ClosurePattern.connectedComponentIn_boundary_eq_sideSet hsurj
      (show γ p.1 (endParam p.2) ∈ ClosurePattern.sideSet b from ⟨xa, ha, hxa⟩), hpq]
    exact mem_connectedComponentIn (h.isLoopArcSystem.end_mem q)
  obtain ⟨xb, hb, hxb⟩ := hq
  have hlt' : (xb : Fin 3 → ℝ) (b.1.2 + 1) < (xa : Fin 3 → ℝ) (b.1.2 + 1) := by
    rcases lt_trichotomy ((xb : Fin 3 → ℝ) (b.1.2 + 1)) ((xa : Fin 3 → ℝ) (b.1.2 + 1)) with
      h1 | h1 | h1
    · exact h1
    · have he : xb = xa := DiagonalExchange.ext_at b.1.2
        (by linarith [idealTriangle_sum xa.2 b.1.2, idealTriangle_sum xb.2 b.1.2]) h1
        (hb.trans ha.symm)
      obtain ⟨hk, ht⟩ := h.isLoopArcSystem.eq_imp q.1 p.1 _ (endParam_mem_Icc q.2) _
        (endParam_mem_Icc p.2) (by rw [← hxa, ← hxb, he])
      have : q = p := Prod.ext hk (by rcases q with ⟨_, _ | _⟩ <;> rcases p with ⟨_, _ | _⟩ <;>
        simp_all [endParam])
      exact absurd hlt (this ▸ lt_irrefl _)
    · exact absurd (h.lt_of_precedes p q
        (hxa ▸ hxb ▸ boundaryPrecedes_of_param_lt hsurj b hb ha h1)) (lt_asymm hlt)
  exact exists_isOrientedHalfDisc_of_isSidePoint
    (IdealTriangulation.isSmooth_ofSide (side := side₀) hsurj)
    (isBoundaryEdge_ofSide_side hsurj b) ⟨xa, ha, rfl, hxa⟩ ⟨xb, hb, rfl, hxb⟩ hlt'

/-- **The arcs of a set are factors.**  Give the state `ε` to the ends of the arcs of a set `K`
and `+` to all the others.  Up to a unit the class is the product of the single arcs of `K` with
the states `ε`, `ε` and the class of the bands over the closed curves and the other arcs, which
are an input of fans over a simple diagram with the ends numbered by decreasing height. -/
theorem exists_mk_ofParam_eq_prod_mul (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) (K : Set (Fin m))
    (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (L : List (Fin m))
      (hs : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
        (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand (γ k) (η k) ρ)
      (m' : ℕ) (f : Fin m' → Fin m) (num : BoundarySide side₀ → ℕ)
      (hev : Even (Nat.card (Σ b, Fin (num b))))
      (e' : Fin m' × Bool ≃ (ClosurePattern.ofNum num hev).End)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
        (fun i => verticalBand (c i) (ζ i) ρ) fun l => verticalBand (γ (f l)) (η (f l)) ρ),
      (L.Nodup ∧ ∀ k, k ∈ L ↔ k ∈ K) ∧
      (Injective f ∧ ∀ k, k ∈ range f ↔ k ∉ K) ∧
      (ClosurePattern.ofNum num hev).IsFanInput hsurj c (fun l => γ (f l)) e' ∧
      IsSimpleDiagram (𝓡∂ 2) ((⋃ i, range (c i)) ∪ ⋃ l, γ (f l) '' Icc 0 1) ∧
      (∀ q q', (e' q).1 = (e' q').1 → ((e' q).2 : ℕ) < (e' q').2 →
        η (f q'.1) (endParam q'.2) < η (f q.1) (endParam q.2)) ∧
      ∀ (ε : ℤˣ) [DecidablePred (· ∈ K)], StatedSkein.mk (orientation (side := side₀)) R r
          (StatedTangle.ofParam h.isTangleParam fun k _ => if k ∈ K then ε else 1) ∈
        MulAction.orbit Rˣ ((L.map fun k => StatedSkein.mk (orientation (side := side₀)) R r
            (arcTangle (hs k) ε ε)).prod *
          StatedSkein.mk (orientation (side := side₀)) R r
            (StatedTangle.ofParam h' fun _ _ => (1 : ℤˣ))) := by
  classical
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  set o := orientation (side := side₀)
  have hS := h.isLoopArcSystem
  have hρ := h.pos
  -- the arcs with the states `-`, their ranks, and the arcs with the states `+`
  set L := (List.finRange m).filter fun k => k ∈ K with hLdef
  set N := (List.finRange m).filter fun k => k ∉ K with hNdef
  have hLmem : ∀ k, k ∈ L ↔ k ∈ K := fun k => by simp [hLdef]
  have hNmem : ∀ k, k ∈ N ↔ k ∉ K := fun k => by simp [hNdef]
  have hLnd : L.Nodup := (List.nodup_finRange m).filter _
  have hNnd : N.Nodup := (List.nodup_finRange m).filter _
  have hor : ∀ k, k ∈ L ∨ k ∈ N := fun k => by
    rw [hLmem, hNmem]
    exact em _
  have hex : ∀ k, k ∈ L → k ∉ N := fun k h1 h2 =>
    (hNmem k).1 h2 ((hLmem k).1 h1)
  obtain ⟨hf, hfN⟩ : Injective N.get ∧ ∀ k, k ∈ range N.get ↔ k ∉ K :=
    ⟨List.nodup_iff_injective_get.1 hNnd, fun k => by rw [Set.range_list_get]; exact hNmem k⟩
  -- a bound of the heights
  have hbound : ∀ k, ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, |η k t| ≤ B := fun k => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.contDiffOn k).continuousOn
    exact ⟨B, fun t ht => by simpa using hB t ht⟩
  choose Bk hBk using hbound
  set B := ∑ k, |Bk k|
  have hB : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, |η k t| ≤ B := fun k t ht => (hBk k t ht).trans
    ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Bk j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  set D := 2 * (B + ρ) + 1 with hDdef
  -- the levels and the new heights
  set lev : Fin m → ℝ := fun k => ((L.length - L.idxOf k : ℕ) : ℝ) * D with hlev
  set η' : Fin m → ℝ → ℝ := fun k t => η k t + lev k with hη'def
  have hlevN : ∀ k ∈ N, lev k = 0 := fun k hk => by
    rw [hlev]
    simp [List.idxOf_eq_length fun h' => hex k h' hk]
  have hlevL : ∀ k ∈ L, D ≤ lev k := fun k hk => by
    have h1 : 1 ≤ L.length - L.idxOf k := by
      have := List.idxOf_lt_length_iff.2 hk
      omega
    calc D = 1 * D := (one_mul D).symm
      _ ≤ ((L.length - L.idxOf k : ℕ) : ℝ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  have hstep : ∀ k k', L.idxOf k < L.idxOf k' → k ∈ L → lev k' + D ≤ lev k := by
    intro k k' hlt hk
    have h1 : L.length - L.idxOf k' + 1 ≤ L.length - L.idxOf k := by
      have := List.idxOf_lt_length_iff.2 hk
      omega
    calc lev k' + D = ((L.length - L.idxOf k' + 1 : ℕ) : ℝ) * D := by
          simp only [hlev]; push_cast; ring
      _ ≤ ((L.length - L.idxOf k : ℕ) : ℝ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  have hη' : ∀ k, ContDiffOn ℝ ∞ (η' k) (Icc 0 1) := fun k =>
    (h.contDiffOn k).add contDiffOn_const
  have hη'lev : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, |η' k t - lev k| ≤ B := fun k t ht => by
    simpa [hη'def] using hB k t ht
  -- the arcs alone
  have hA : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i : Fin 0 => i.elim0) fun j => verticalBand (γ j) (η j) ρ := by
    have h0 := h.isTangleParam.reindex (e := (Fin.elim0 : Fin 0 → Fin n)) (fun i => i.elim0)
      (e' := id) Function.injective_id
    rwa [show (fun l : Fin 0 => verticalBand (c l.elim0) (ζ l.elim0) ρ) =
      fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h0
  have hgap := fun p q hpq e => hA.two_mul_lt_abs_sub_of_verticalBand hρ (p := p) (q := q) hpq e
  have hA' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i : Fin 0 => i.elim0) fun j => verticalBand (γ j) (η' j) ρ := by
    refine isTangleParam_verticalBand_of_ends hρ hS.contMDiffOn hS.mfderivWithin_ne_zero hη'
      hS.eq_imp hS.mem_boundary_iff hS.end_mem fun p q hpq he => ?_
    have hbp := hB p.1 _ (endParam_mem_Icc p.2)
    have hbq := hB q.1 _ (endParam_mem_Icc q.2)
    rw [abs_le] at hbp hbq
    rcases lt_trichotomy (L.idxOf p.1) (L.idxOf q.1) with hlt | heq | hgt
    · have := hstep _ _ hlt (List.idxOf_lt_length_iff.1
        (hlt.trans_le (List.idxOf_le_length)))
      simp only [hη'def]
      rw [abs_of_pos (by linarith)]
      linarith
    · have : lev p.1 = lev q.1 := by simp only [hlev, heq]
      simpa [hη'def, this] using hgap p q hpq he
    · have := hstep _ _ hgt (List.idxOf_lt_length_iff.1
        (hgt.trans_le (List.idxOf_le_length)))
      simp only [hη'def]
      rw [abs_of_neg (by linarith)]
      linarith
  -- the curves below all the arcs
  set ζ₀ : Fin n → ℝ → ℝ := fun _ _ => -D
  have h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i => verticalBand (c i) (ζ₀ i) ρ) fun j => verticalBand (γ j) (η j) ρ :=
    hS.isTangleParam hρ (fun _ => contDiff_const) (fun _ _ => rfl) h.contDiffOn hgap
  have hl : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i => verticalBand (c i) (ζ₀ i) ρ) (fun i : Fin 0 => i.elim0) := by
    have h0 := h₀.reindex (e := id) Function.injective_id (e' := (Fin.elim0 : Fin 0 → Fin m))
      fun i => i.elim0
    rwa [show (fun l : Fin 0 => verticalBand (γ l.elim0) (η l.elim0) ρ) =
      fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h0
  have hlx : ∀ p ∈ bandSet (fun i => verticalBand (c i) (ζ₀ i) ρ), p.2 ≤ -D + ρ := by
    rintro _ ⟨i, s, t, ht, rfl⟩
    show -D + ρ * t ≤ -D + ρ
    nlinarith [le_abs_self t]
  have hay : ∀ p ∈ arcBandSet (fun j => verticalBand (γ j) (η j) ρ), -B - ρ ≤ p.2 := by
    intro p hp
    obtain ⟨j, t, ht, h1, -⟩ := snd_mem_Icc_of_mem_arcBandSet hρ hp
    linarith [(abs_le.1 (hB j t ht)).1]
  have hemp : ∀ l, bandEnds (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → IdealRealization side₀ × ℝ))
      (fun i : Fin 0 => (i.elim0 : Bool → ℤˣ)) l = ∅ := fun l =>
    eq_empty_of_forall_notMem fun p ⟨j, _⟩ => j.elim0
  -- the arcs of each part
  have hLA : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i : Fin 0 => i.elim0) fun j : Fin L.length =>
        verticalBand (γ (L.get j)) (η' (L.get j)) ρ :=
    hA'.reindex (e := id) Function.injective_id (List.nodup_iff_injective_get.1 hLnd)
  have hNA : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i : Fin 0 => i.elim0) fun j : Fin N.length =>
        verticalBand (γ (N.get j)) (η (N.get j)) ρ :=
    hA.reindex (e := id) Function.injective_id hf
  have hs : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand (γ k) (η k) ρ := fun k =>
    hA.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => k)
      fun a b _ => Subsingleton.elim a b
  have hs' : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand (γ k) (η' k) ρ := fun k =>
    hA'.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => k)
      fun a b _ => Subsingleton.elim a b
  have hPc : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i => verticalBand (c i) (ζ i) ρ)
      fun l : Fin N.length => verticalBand (γ (N.get l)) (η (N.get l)) ρ :=
    h.isTangleParam.reindex (e := id) Function.injective_id hf
  have hP0 : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i => verticalBand (c i) (ζ₀ i) ρ)
      fun l : Fin N.length => verticalBand (γ (N.get l)) (η (N.get l)) ρ :=
    h₀.reindex (e := id) Function.injective_id hf
  have hSN : IsLoopArcSystem c fun l => γ (N.get l) :=
    ⟨hS.isCurveSystem, fun l => hS.contMDiffOn _, fun l => hS.mfderivWithin_ne_zero _,
      fun l => hS.mem_boundary_iff _,
      fun l l' t ht t' ht' e => ⟨hf (hS.eq_imp _ _ t ht t' ht' e).1,
        (hS.eq_imp _ _ t ht t' ht' e).2⟩,
      fun l => hS.ne_curve _⟩
  -- the numbering of the arcs with the states `+`
  obtain ⟨num, hev, e', hside, hord⟩ := exists_numbering_verticalBand hPc
  have hfan := IsArcFamily.isFanInput (η := fun l => η (N.get l)) hsurj hS.isCurveSystem
    (γ := fun l => γ (N.get l))
    ⟨fun l => hS.contMDiffOn _, fun l => hS.mfderivWithin_ne_zero _,
      fun l => hS.mem_boundary_iff _, hSN.eq_imp, fun l x hx hm => by
        obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
        exact hS.ne_curve _ i t x hx ht.symm⟩
    (fun q => h.isTransverseEnd (N.get q.1, q.2))
    (fun q q' => h.lt_of_precedes (N.get q.1, q.2) (N.get q'.1, q'.2)) _ e' hside hord
  refine ⟨L, hs, N.length, N.get, num, hev, e', hPc, ⟨hLnd, hLmem⟩, ⟨hf, hfN⟩, hfan,
    h.isSimpleDiagram_comp hD hfan, hord, fun ε _ => ?_⟩
  set σ' : Fin m → Bool → ℤˣ := fun k _ => if k ∈ K then ε else 1 with hσ'
  have hσL : ∀ k ∈ L, ∀ b, σ' k b = ε := fun k hk b => if_pos ((hLmem k).1 hk)
  have hσN : ∀ k ∈ N, ∀ b, σ' k b = 1 := fun k hk b => if_neg ((hNmem k).1 hk)
  -- the classes
  have e1 : StatedSkein.mk o R r (StatedTangle.ofParam h.isTangleParam σ') =
      StatedSkein.mk o R r (StatedTangle.ofParam h₀ σ') :=
    StatedSkein.mk_eq_of_isotopic (hS.isotopicB hρ hρ h.contDiff h.periodic
      (fun _ => contDiff_const) (fun _ _ => rfl) h.contDiffOn h.contDiffOn h.isTangleParam h₀
      (fun _ _ _ hlt => hlt) σ')
  have e2 : StatedSkein.mk o R r (StatedTangle.ofParam h₀ σ') =
      StatedSkein.mk o R r (StatedTangle.ofParam hA σ') *
        StatedSkein.mk o R r (StatedTangle.ofParam hl fun i => i.elim0) := by
    refine StatedSkein.mk_ofParam_eq_mul o R r h₀ hA hl ?_ (fun l => ?_) (x := -D + ρ)
      (y := -B - ρ) (by linarith) (fun p hp => ?_) fun p hp => ?_
    · rw [bandSystemSet_elim0, bandSystemSet_fin_zero_right, bandSystemSet, union_comm]
    · rw [hemp, union_empty]
    · exact hay p (by rwa [bandSystemSet_elim0] at hp)
    · exact hlx p (by rwa [bandSystemSet_fin_zero_right] at hp)
  have e3 : StatedSkein.mk o R r (StatedTangle.ofParam hA σ') ∈ MulAction.orbit Rˣ
      (StatedSkein.mk o R r (StatedTangle.ofParam hA' σ')) := by
    refine ⟨_, (Units.smul_def _ _).trans (StatedSkein.mk_verticalBand_reorder
      (γ := γ) (pos := fun p => η p.1 (endParam p.2)) o R r hS.contMDiffOn
      hS.mfderivWithin_ne_zero hS.eq_imp (fun p => (h.isTransverseEnd p).toLead)
      (fun p q hpq he hpos => ?_) (fun p q he hlt => h.exists_chart p q he hlt) hρ hρ
      h.contDiffOn hη' hA hA' σ' (fun p q he hlt hq hp => ?_)).symm⟩
    · have := hgap p q hpq he
      rw [hpos, sub_self, abs_zero] at this
      linarith
    · have hp' : p.1 ∈ L := (hor p.1).resolve_right fun h1 =>
        absurd ((hσN _ h1 p.2).symm.trans hp) (by decide)
      have hq' : q.1 ∈ N := (hor q.1).resolve_left fun h1 =>
        absurd ((hq.symm.trans (hσL _ h1 q.2)).trans ((hσL _ hp' p.2).symm.trans hp)) (by decide)
      have hbp := abs_le.1 (hB p.1 _ (endParam_mem_Icc p.2))
      have hbq := abs_le.1 (hB q.1 _ (endParam_mem_Icc q.2))
      refine iff_of_false (lt_asymm hlt) (not_lt.2 ?_)
      simp only [hη'def, hlevN _ hq']
      linarith [hlevL _ hp']
  -- the parts of the arcs
  have hηN : (fun j : Fin N.length => verticalBand (γ (N.get j)) (η' (N.get j)) ρ) =
      fun j : Fin N.length => verticalBand (γ (N.get j)) (η (N.get j)) ρ :=
    funext fun j => by simp only [hη'def, hlevN _ (N.get_mem j), add_zero]
  have hcov : ∀ j, j ∈ range L.get ∨ j ∈ range N.get := fun j => by
    simp only [Set.range_list_get]
    exact hor j
  have e4 : StatedSkein.mk o R r (StatedTangle.ofParam hA' σ') =
      StatedSkein.mk o R r (StatedTangle.ofParam hLA fun j => σ' (L.get j)) *
        StatedSkein.mk o R r (StatedTangle.ofParam hNA fun j => σ' (N.get j)) := by
    refine StatedSkein.mk_ofParam_eq_mul o R r hA' hLA hNA ?_ (fun l => ?_) (x := B + ρ)
      (y := D - B - ρ) (by linarith) (fun p hp => ?_) fun p hp => ?_
    · rw [← hηN]
      exact bandSystemSet_eq_union (e₁ := fun i : Fin 0 => i) (e₂ := fun i => i)
        (fun i => i.elim0) hcov
    · rw [← hηN]
      exact bandEnds_eq_union hcov _ _
    · rw [bandSystemSet_elim0] at hp
      obtain ⟨j, t, ht, h1, -⟩ := snd_mem_Icc_of_mem_arcBandSet hρ hp
      linarith [(abs_le.1 (hη'lev (L.get j) t ht)).1, hlevL _ (L.get_mem j)]
    · rw [bandSystemSet_elim0] at hp
      obtain ⟨j, t, ht, -, h1⟩ := snd_mem_Icc_of_mem_arcBandSet hρ hp
      linarith [(abs_le.1 (hB (N.get j) t ht)).2]
  have e5 : StatedSkein.mk o R r (StatedTangle.ofParam hLA fun j => σ' (L.get j)) =
      (L.map fun k => StatedSkein.mk o R r (arcTangle (hs k) ε ε)).prod := by
    rw [StatedSkein.mk_verticalBand_eq_prod o R r hρ (B := B) (D := D) (by linarith)
      hη'lev σ' hs' L (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_) hLA]
    · refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
      have hst : (fun _ : Fin 1 => σ' k) = fun _ b => bif b then ε else ε := by
        funext _ b
        cases b <;> simp [hσL k hk]
      rw [show arcTangle (hs k) ε ε = StatedTangle.ofParam (hs k)
        (fun _ b => bif b then ε else ε) from rfl, ← hst]
      refine StatedSkein.mk_eq_of_isotopic (isotopicB_ofParam_verticalBand_of_order hρ hρ
        (fun _ => hS.contMDiffOn k) (fun _ => hS.mfderivWithin_ne_zero k) (fun _ => hη' k)
        (fun _ => h.contDiffOn k) (fun j j' t ht t' ht' e =>
          ⟨Subsingleton.elim j j', (hS.eq_imp k k t ht t' ht' e).2⟩) (hs' k) (hs k)
        (fun p q _ => ?_) _)
      simp [hη'def]
    · refine hstep _ _ ?_ (List.getElem_mem hi)
      rwa [hLnd.idxOf_getElem i hi, hLnd.idxOf_getElem j hj]
  -- the curves with the arcs with the states `+`
  have e6 : StatedSkein.mk o R r (StatedTangle.ofParam hNA fun j => σ' (N.get j)) *
      StatedSkein.mk o R r (StatedTangle.ofParam hl fun i => i.elim0) =
        StatedSkein.mk o R r (StatedTangle.ofParam hPc fun _ _ => (1 : ℤˣ)) := by
    have hst : (fun j : Fin N.length => σ' (N.get j)) = fun _ _ => (1 : ℤˣ) := by
      funext j b
      exact hσN _ (N.get_mem j) b
    rw [hst, ← StatedSkein.mk_eq_of_isotopic (hSN.isotopicB hρ hρ (fun _ => contDiff_const)
      (fun _ _ => rfl) h.contDiff h.periodic (fun l => h.contDiffOn _) (fun l => h.contDiffOn _)
      hP0 hPc (fun _ _ _ hlt => hlt) _)]
    refine (StatedSkein.mk_ofParam_eq_mul o R r hP0 hNA hl ?_ (fun l => ?_) (x := -D + ρ)
      (y := -B - ρ) (by linarith) (fun p hp => ?_) fun p hp => ?_).symm
    · rw [bandSystemSet_elim0, bandSystemSet_fin_zero_right, bandSystemSet, union_comm]
    · rw [hemp, union_empty]
    · rw [bandSystemSet_elim0] at hp
      obtain ⟨j, t, ht, h1, -⟩ := snd_mem_Icc_of_mem_arcBandSet hρ hp
      linarith [(abs_le.1 (hB (N.get j) t ht)).1]
    · exact hlx p (by rwa [bandSystemSet_fin_zero_right] at hp)
  obtain ⟨u, hu⟩ := e3
  refine ⟨u, ?_⟩
  rw [e1, e2, ← hu, e4, e5, smul_mul_assoc, mul_assoc, e6]

end IsStraightDiagram

end Skein.MullerSmoothing
