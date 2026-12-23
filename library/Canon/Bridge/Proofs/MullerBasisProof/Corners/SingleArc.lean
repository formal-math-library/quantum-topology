/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.ArchNontrivial
import Canon.Bridge.Proofs.MullerBasisProof.Corners.AroundCuspArch
import Canon.Bridge.Proofs.MullerBasisProof.Corners.CuspTotals
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Decomposition
import Canon.Lemmas.Skein.MullerBasisProof.Corners.InverseArcs
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Stacking

/-!
# A single arc around a cusp

An embedded band over an arc around a cusp, with one state on its two ends, has up to a unit the
class of a straight band in the positive order, and this band has the totals with the excesses
`2` in the fan of the cusp and `0` elsewhere.  So the class depends up to a unit only on the cusp
and the state, and with the state `+` it is that of a diagram with these totals.

## Main statements

* `Surface.IdealRealization.exists_boundaryPos`: positions along the boundary.
* `Skein.exists_straight_arc`: a single band made straight.
* `Skein.exists_cuspArc_totals`: the totals of the arcs around a cusp.
* `Skein.arcTangle_mem_orbit_of_isAroundCusp`: the classes of two arcs around one cusp.
-/

universe u t

open scoped Manifold ContDiff
open Set Function MulAction Surface Surface.IdealRealization Surface.ClosurePattern
  Skein Skein.MullerSmoothing Skein.CornerFamily Skein.PuncturedHalfPlane

noncomputable section

namespace Surface.IdealRealization

variable {F : Type u} {E : Type t} [Finite F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)]

/-- **Positions along the boundary.**  There is a number on every point of the boundary which
tells the points of a boundary side apart and increases along it. -/
theorem exists_boundaryPos (hsurj : ∀ e, ∃ f k, side f k = e) :
    ∃ pos : IdealRealization side → ℝ,
      ∀ v ∈ (𝓡∂ 2).boundary (IdealRealization side),
      ∀ w ∈ (𝓡∂ 2).boundary (IdealRealization side),
        (connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side)) v =
          connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side)) w →
          (pos v = pos w → v = w) ∧
          (pos w < pos v → ∃ ψ : EuclideanHalfSpace 2 → IdealRealization side,
            IsOrientedHalfDisc (orientation (side := side)) ψ ∧
              v = ψ (halfPlanePt 0 (-1)) ∧ w = ψ (halfPlanePt 0 1))) ∧
        (BoundaryPrecedes (orientation (side := side)) v w → pos v < pos w) := by
  classical
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  set B := (𝓡∂ 2).boundary (IdealRealization side)
  choose bs X hX0 hXe using fun v : B =>
    mem_iUnion.1 ((boundary_eq_iUnion_sideSet (side₀ := side)).subset v.2)
  refine ⟨fun v => if hv : v ∈ B then (X ⟨v, hv⟩ : Fin 3 → ℝ) ((bs ⟨v, hv⟩).1.2 + 1) else 0,
    fun v hv w hw => ?_⟩
  simp only [dif_pos hv, dif_pos hw]
  set x := X ⟨v, hv⟩
  set b := bs ⟨v, hv⟩
  have hvb : v ∈ ClosurePattern.sideSet b := ⟨x, hX0 _, hXe _⟩
  have hside : connectedComponentIn B v = connectedComponentIn B w → bs ⟨w, hw⟩ = b := fun e => by
    refine eq_of_mem_sideSet (z := w) ⟨X ⟨w, hw⟩, hX0 _, hXe _⟩ ?_
    rw [← connectedComponentIn_boundary_eq_sideSet hsurj hvb, e]
    exact mem_connectedComponentIn hw
  set y := X ⟨w, hw⟩
  have hy0 : connectedComponentIn B v = connectedComponentIn B w →
      (y : Fin 3 → ℝ) (b.1.2 + 2) = 0 ∧ IdealRealization.mk side b.1.1 y = w := fun e =>
    hside e ▸ ⟨hX0 _, hXe _⟩
  have heq : connectedComponentIn B v = connectedComponentIn B w →
      (x : Fin 3 → ℝ) (b.1.2 + 1) = (y : Fin 3 → ℝ) (b.1.2 + 1) → v = w := fun e h => by
    have hxy : x = y := DiagonalExchange.ext_at b.1.2
      (by linarith [idealTriangle_sum x.2 b.1.2, idealTriangle_sum y.2 b.1.2, hX0 ⟨v, hv⟩,
        (hy0 e).1]) h ((hX0 ⟨v, hv⟩).trans (hy0 e).1.symm)
    rw [← (hy0 e).2, ← hxy]
    exact (hXe ⟨v, hv⟩).symm
  refine ⟨fun e => ⟨fun h => heq e (by rwa [hside e] at h), fun h => ?_⟩, fun hpr => ?_⟩
  · rw [hside e] at h
    exact exists_isOrientedHalfDisc_of_isSidePoint
      (IdealTriangulation.isSmooth_ofSide (side := side) hsurj)
      (isBoundaryEdge_ofSide_side hsurj b) ⟨x, hX0 _, rfl, hXe _⟩ ⟨y, (hy0 e).1, rfl, (hy0 e).2⟩ h
  · -- a point which precedes another has the smaller position
    have hc : connectedComponentIn B v = connectedComponentIn B w := by
      obtain ⟨ψ, hψ, p, -, q, -, hp, hq, -, hpv, hqw⟩ := id hpr
      refine connectedComponentIn_eq ((isPreconnected_range (hψ.1.continuous.comp
        HalfPlaneBoundary.continuous_bpt)).subset_connectedComponentIn
        ⟨p.1 1, by rw [Function.comp_apply, ← HalfPlaneBoundary.eq_bpt hp, hpv]⟩ ?_
        ⟨q.1 1, by rw [Function.comp_apply, ← HalfPlaneBoundary.eq_bpt hq, hqw]⟩)
      rintro _ ⟨s, rfl⟩
      exact (hψ.2.2.2 _).2 (HalfPlaneBoundary.bpt_val_zero s)
    have hnc : ¬ IsCompact (connectedComponentIn B v) := by
      rw [connectedComponentIn_boundary_eq_sideSet hsurj hvb, sideSet_eq]
      exact not_isCompact_of_sideSet_subset (r := 0) one_pos fun z hz _ => hz
    have hasymm := BoundaryDirection.not_boundaryPrecedes_symm hnc hpr
    rw [hside hc]
    rcases lt_trichotomy ((x : Fin 3 → ℝ) (b.1.2 + 1)) ((y : Fin 3 → ℝ) (b.1.2 + 1)) with
      h | h | h
    · exact h
    · obtain rfl := heq hc h
      exact absurd hpr hasymm
    · have := boundaryPrecedes_of_param_lt hsurj b (hX0 ⟨v, hv⟩) (hy0 hc).1 h
      rw [hXe ⟨v, hv⟩, (hy0 hc).2] at this
      exact absurd this hasymm

end Surface.IdealRealization

namespace Skein

variable {F : Type u} {E : Type t} [Finite F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)]

/-- **A single band made straight.**  A band over an embedded arc with one state on its two ends
has up to a unit the class of a band over an arc which is homotopic to it with fixed ends and is
an input of fans, with heights in the order of the boundary. -/
theorem exists_straight_arc (hsurj : ∀ e, ∃ f k, side f k = e) (R : Type*) [CommRing R] (r : Rˣ)
    {g : ℝ → IdealRealization side} {η : ℝ → ℝ} {ρ : ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand g η ρ)
    (hg : InjOn g (Icc 0 1)) :
    ∃ (num : BoundarySide side → ℕ) (hev : Even (Nat.card (Σ b, Fin (num b))))
      (γ : Fin 1 → ℝ → IdealRealization side) (η' : Fin 1 → ℝ → ℝ) (ρ' : ℝ)
      (e : Fin 1 × Bool ≃ (ClosurePattern.ofNum num hev).End)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => verticalBand ((Fin.elim0 : Fin 0 → ℝ → IdealRealization side) i)
          ((Fin.elim0 : Fin 0 → ℝ → ℝ) i) ρ')
        fun k => verticalBand (γ k) (η' k) ρ'),
      0 < ρ' ∧ (∀ k, ContDiffOn ℝ ∞ (η' k) (Icc 0 1)) ∧
      (ClosurePattern.ofNum num hev).IsFanInput hsurj
        (Fin.elim0 : Fin 0 → ℝ → IdealRealization side) γ e ∧
      (∀ q q' : Fin 1 × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
        η' q'.1 (endParam q'.2) < η' q.1 (endParam q.2)) ∧
      HomotopicRelEnds g (γ 0) ∧
      ∀ (ε : ℤˣ),
        StatedSkein.mk (orientation (side := side)) R r (arcTangle h ε ε) ∈
          orbit Rˣ (StatedSkein.mk (orientation (side := side)) R r
            (StatedTangle.ofParam h' fun _ _ => ε)) := by
  classical
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  set o := orientation (side := side)
  set B := (𝓡∂ 2).boundary (IdealRealization side)
  have hρ : 0 < ρ := VerticalArcTangle.halfWidth_pos h
  have hη : ContDiffOn ℝ ∞ η (Icc 0 1) := VerticalArcTangle.contDiffOn_height h
  have hG : IsArcFamily (𝓡∂ 2) ∅ (fun _ : Fin 1 => g) :=
    ⟨fun _ => VerticalArcTangle.contMDiffOn_curve h,
      fun _ x hx => VerticalArcTangle.mfderivWithin_curve_ne_zero h hx,
      fun _ x hx => VerticalArcTangle.curve_mem_boundary_iff h hx,
      fun k k' x hx x' hx' e => ⟨Subsingleton.elim k k', hg hx hx' e⟩, fun _ _ _ => notMem_empty _⟩
  obtain ⟨γ, hγ0, hγ, htr, -, hhom, hmk⟩ :=
    hG.exists_mk_eq_transverse (o := o) (fun p hp => exists_isOrientedHalfDisc_centre hsurj hp)
      isClosed_empty (fun p ⟨i, _⟩ => i.elim0) hρ (fun _ => hη) h
  obtain ⟨pos, hpos⟩ := exists_boundaryPos hsurj (side := side)
  have hmem : ∀ q : Fin 1 × Bool, γ q.1 (endParam q.2) ∈ B := fun q =>
    (hγ.mem_boundary_iff q.1 _ (endParam_mem_Icc q.2)).2
      (by cases q.2 <;> simp [endParam])
  -- heights in the order of the boundary
  set a : ℝ := pos (γ 0 0)
  set a' : ℝ := pos (γ 0 1)
  set ρ' : ℝ := if a = a' then 1 else |a - a'| / 4 with hρ'def
  have hρ' : 0 < ρ' := by
    rw [hρ'def]
    split_ifs with e
    · exact one_pos
    · have := abs_pos.2 (sub_ne_zero.2 e)
      linarith
  set η' : Fin 1 → ℝ → ℝ := fun _ t => a + (a' - a) * t with hη'def
  have hη' : ∀ k, ContDiffOn ℝ ∞ (η' k) (Icc 0 1) := fun k => by fun_prop
  have hval : ∀ q : Fin 1 × Bool, η' q.1 (endParam q.2) = pos (γ q.1 (endParam q.2)) := by
    rintro ⟨k, d⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    cases d <;> simp [hη'def, endParam, a, a']
  have hendinj : ∀ q q' : Fin 1 × Bool, γ q.1 (endParam q.2) = γ q'.1 (endParam q'.2) → q = q' := by
    rintro ⟨k, d⟩ ⟨k', d'⟩ e
    obtain ⟨rfl, ht⟩ := hγ.eq_imp k k' _ (endParam_mem_Icc d) _ (endParam_mem_Icc d') e
    cases d <;> cases d' <;> simp_all [endParam]
  have hne : ∀ p q : Fin 1 × Bool, p ≠ q →
      connectedComponentIn B (γ p.1 (endParam p.2)) =
        connectedComponentIn B (γ q.1 (endParam q.2)) →
      η' p.1 (endParam p.2) ≠ η' q.1 (endParam q.2) := fun p q hpq e he => by
    rw [hval, hval] at he
    exact hpq (hendinj p q ((((hpos _ (hmem p) _ (hmem q)).1 e).1) he))
  have h'' : IsTangleParam (𝓡∂ 2) B (fun i : Fin 0 => i.elim0)
      fun k => verticalBand (γ k) (η' k) ρ' := by
    refine isTangleParam_verticalBand_of_ends hρ' hγ.contMDiffOn hγ.mfderivWithin_ne_zero hη'
      hγ.eq_imp hγ.mem_boundary_iff hmem fun p q hpq e => ?_
    have hd := hne p q hpq e
    obtain ⟨k, d⟩ := p
    obtain ⟨k', d'⟩ := q
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : k' = 0 := Subsingleton.elim _ _
    cases d <;> cases d' <;> simp [hη'def, endParam] at hd hpq ⊢
    · have hne : a ≠ a' := fun e => hd (by rw [e])
      rw [hρ'def, if_neg hne]
      linarith [abs_pos.2 (sub_ne_zero.2 hne)]
    · have hne : a ≠ a' := fun e => hd (by rw [e])
      rw [hρ'def, if_neg hne, abs_sub_comm a']
      linarith [abs_pos.2 (sub_ne_zero.2 hne)]
  obtain ⟨num, hev, e, hside, hord⟩ := exists_numbering_verticalBand h''
  have he : (fun i : Fin 0 => verticalBand ((Fin.elim0 : Fin 0 → ℝ → IdealRealization side) i)
      ((Fin.elim0 : Fin 0 → ℝ → ℝ) i) ρ') = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  refine ⟨num, hev, γ, η', ρ', e, he.symm ▸ h'', hρ', hη', ?_, hord, hhom 0, fun ε => ?_⟩
  · refine IsArcFamily.isFanInput (η := η') hsurj
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      ⟨hγ.contMDiffOn, hγ.mfderivWithin_ne_zero, hγ.mem_boundary_iff, hγ.eq_imp,
        fun _ _ _ => by simp⟩ htr (fun q q' hpr => ?_) _ e hside hord
    rw [hval, hval]
    exact (hpos _ (hmem q) _ (hmem q')).2 hpr
  · have e1 : StatedSkein.mk o R r (arcTangle h ε ε) =
        StatedSkein.mk o R r (StatedTangle.ofParam hγ0 fun _ _ => ε) := by
      rw [show arcTangle h ε ε = StatedTangle.ofParam h (fun _ _ => ε) from
        Subtype.ext (Prod.ext rfl (by
          show bandEnds _ (fun _ b => bif b then ε else ε) = bandEnds _ fun _ _ => ε
          simp only [Bool.cond_self]))]
      unfold StatedSkein.mk
      rw [hmk]
    rw [e1, StatedSkein.mk_verticalBand_reorder o R r hγ.contMDiffOn hγ.mfderivWithin_ne_zero
      hγ.eq_imp (fun q => (htr q).toLead) (pos := fun q => η' q.1 (endParam q.2))
      hne (fun p q hc hlt => ?_) hρ hρ'
      (fun _ => hη) hη' hγ0 h'' (fun _ _ => ε) fun p q _ _ h1 h2 =>
        absurd (h1.symm.trans h2) (by decide)]
    · refine ⟨_, (congrArg _ ?_).trans (Units.smul_def _ _)⟩
      exact congrArg (StatedSkein.mk o R r) (Subtype.ext (by
        simp only [StatedTangle.ofParam, he]))
    · rw [hval, hval] at hlt
      exact ((hpos _ (hmem p) _ (hmem q)).1 hc).2 hlt

variable [Nonempty F]

/-- An arc around a cusp, made straight, has totals with the excesses `2` in the fan of the cusp
and `0` elsewhere. -/
theorem exists_straight_arc_totals (hsurj : ∀ e, ∃ f k, side f k = e) (R : Type*) [CommRing R]
    (r : Rˣ) (b : BoundarySide side)
    {g : ℝ → IdealRealization side} {η : ℝ → ℝ} {ρ : ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand g η ρ)
    (hg : InjOn g (Icc 0 1))
    (hb : ∃ d, IsAroundCusp b (IdealTriangulation.arcEnd (fun _ : Fin 1 => g) (0, d))) :
    ∃ (num : BoundarySide side → ℕ) (hev : Even (Nat.card (Σ b, Fin (num b))))
      (γ : Fin 1 → ℝ → IdealRealization side) (η' : Fin 1 → ℝ → ℝ) (ρ' : ℝ)
      (e : Fin 1 × Bool ≃ (ClosurePattern.ofNum num hev).End)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => verticalBand ((Fin.elim0 : Fin 0 → ℝ → IdealRealization side) i)
          ((Fin.elim0 : Fin 0 → ℝ → ℝ) i) ρ')
        fun k => verticalBand (γ k) (η' k) ρ')
      (tot : E → ℕ),
      0 < ρ' ∧ (∀ k, ContDiffOn ℝ ∞ (η' k) (Icc 0 1)) ∧
      HasTotals hsurj (Fin.elim0 : Fin 0 → ℝ → IdealRealization side) γ e tot ∧
      (∀ q q' : Fin 1 × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
        η' q'.1 (endParam q'.2) < η' q.1 (endParam q.2)) ∧
      (∀ d, (d ∈ cuspCorners hs.out b → cornerExcess side (fun l => (tot l : ℤ)) d = 2) ∧
        (d ∉ cuspCorners hs.out b → cornerExcess side (fun l => (tot l : ℤ)) d = 0)) ∧
      ∀ (ε : ℤˣ),
        StatedSkein.mk (orientation (side := side)) R r (arcTangle h ε ε) ∈
          orbit Rˣ (StatedSkein.mk (orientation (side := side)) R r
            (StatedTangle.ofParam h' fun _ _ => ε)) := by
  classical
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  obtain ⟨num, hev, γ, η', ρ', e, h', hρ', hη', hF, hord, hhom, hmk⟩ :=
    exists_straight_arc hsurj R r h hg
  obtain ⟨d, hd⟩ := hb
  have har : IsAroundCusp b (IdealTriangulation.arcEnd γ (0, d)) :=
    (isAroundCusp_arcEnd_iff (γ := fun _ : Fin 1 => g) (γ' := γ) b (0, d) hhom).1 hd
  have hcont : ContinuousOn (γ 0) (Icc 0 1) := (hF.contMDiffOn 0).continuousOn
  have hinj : InjOn (γ 0) (Icc 0 1) := fun x hx y hy e' => (hF.eq_imp 0 0 x hx y hy e').2
  obtain ⟨tot, ht⟩ := hF.exists_hasTotals (fun ⟨k, b', G, hG, hG0, hG1, hGe⟩ => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain ⟨χ, hχ⟩ := exists_isCuspCorner b.2 (by norm_num : (0 : ℝ) < 1 / 16) le_rfl
    obtain ⟨χ', hχ', -, himg⟩ :=
      har.isCornerCurveAt hχ (by norm_num) le_rfl hcont hinj (hF.mem_boundary_iff 0)
    refine hχ'.not_isTrivialArc_arch hsurj ?_
    rw [show (fun t => χ' (arch (fun t => 2 * t - 1) t)) '' Icc 0 1 = γ 0 '' Icc 0 1 by
      rw [← himg, TwoPunctures.cornerCurve_eq_image_arch, image_image]]
    exact isTrivialArc_image_of_homotopy_boundary hsurj hcont hinj (hF.mem_boundary_iff 0) hG hG0
      (fun t ht => boundary_eq_iUnion_sideSet.superset (mem_iUnion.2 ⟨b', hG1 t ht⟩)) hGe)
    (fun ⟨i, _⟩ => i.elim0)
  refine ⟨num, hev, γ, η', ρ', e, h', tot, hρ', hη', ht, hord, ?_, hmk⟩
  -- the excesses
  obtain ⟨hb', hpos⟩ := (ht.isAroundCusp_iff b (0, d)).1 har
  obtain ⟨c₀, n, a, k, hfan, hab⟩ := exists_isBoundaryFan_first hs.out b
  have : Finite E := Finite.of_surjective (fun p : F × Fin 3 => side p.1 p.2) fun l => by
    obtain ⟨f, j, hfj⟩ := hsurj l
    exact ⟨(f, j), hfj⟩
  have := Fintype.ofFinite E
  have := Fintype.ofFinite (BoundarySide side)
  have hlt := (e (0, d)).2.2
  have hsum := ht.sum_tot_le (0, d) hfan (by rw [hb', hab])
    (r := (ClosurePattern.ofNum num hev).num (e (0, d)).1 - (e (0, d)).2 - 1) (by omega)
    fun i hi => by
      have := hpos _ ((hfan.mem_cuspCorners_iff hab).2 ⟨i, hi, rfl⟩)
      rw [← hb'] at this
      omega
  have hbd : ∑ b' : BoundarySide side, (tot (side b'.1.1 b'.1.2) : ℤ) = 2 := by
    have h1 : Nat.card (Σ b', Fin (num b')) = 2 := by
      exact (Nat.card_congr e).symm.trans (by simp)
    rw [Nat.card_sigma] at h1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    calc ∑ b' : BoundarySide side, (tot (side b'.1.1 b'.1.2) : ℤ)
        = ∑ b', (num b' : ℤ) := Finset.sum_congr rfl fun b' _ => by rw [← ht.num_eq b']; rfl
      _ = 2 := by exact_mod_cast h1
  have key := cornerExcess_eq_ite hs.out hsurj hfan hab (ν := fun l => (tot l : ℤ))
    ht.exists_cornerExcess_eq (fun c hc => by
      have := hpos c hc
      rw [← hb'] at this
      omega) hbd (by exact_mod_cast hsum)
  exact fun c => ⟨fun hc => by rw [key, if_pos hc], fun hc => by rw [key, if_neg hc]⟩

/-- **The totals of the arcs around a cusp.** -/
theorem exists_cuspArc_totals (hsurj : ∀ e, ∃ f k, side f k = e) {R : Type*} [CommRing R] (r : Rˣ)
    (b : BoundarySide side) :
    ∃ v : E → ℤ, (∀ d, (d ∈ cuspCorners hs.out b → cornerExcess side v d = 2) ∧
      (d ∉ cuspCorners hs.out b → cornerExcess side v d = 0)) ∧
      ∀ {g : ℝ → IdealRealization side} {η : ℝ → ℝ} {ρ : ℝ}
        (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
          (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand g η ρ),
        InjOn g (Icc 0 1) →
        (∃ d, IsAroundCusp b (IdealTriangulation.arcEnd (fun _ : Fin 1 => g) (0, d))) →
        ∃ z, HasPlusType hsurj r z v ∧ reducedClass r (arcTangle h 1 1) ∈ orbit Rˣ z := by
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  obtain ⟨ψ, c, hc, hc', -, hcusp, -⟩ :=
    exists_isCuspCorner_of_isBoundaryEdge hsurj (isBoundaryEdge_ofSide_side hsurj b) one_pos
  have hor := hcusp.isOrientedCorner hsurj b.2 hc hc'
  obtain ⟨num₀, hev₀, γ₀, η₀, ρ₀, e₀, h₀, tot₀, -, -, -, -, hexc₀, -⟩ :=
    exists_straight_arc_totals hsurj R r b hor.isTangleParam_arch hor.injOn_arch
      ⟨false, hcusp.isAroundCusp hc hc' hsurj (z := arch (fun t => 2 * t - 1))
        (contMDiffOn_arch (by fun_prop)).continuousOn (fun t _ => arch_ne_zero t) one_pos one_pos
        arch_zero_eq_halfPlanePt arch_one_eq_halfPlanePt
        fun t _ => by simp [IdealTriangulation.arcEnd]⟩
  refine ⟨fun l => (tot₀ l : ℤ), hexc₀, fun {g η ρ} h hg hb => ?_⟩
  obtain ⟨num, hev, γ, η', ρ', e, h', tot, hρ', hη', ht, hord, hexc, hmk⟩ :=
    exists_straight_arc_totals hsurj R r b h hg hb
  have hv : (fun l => (tot l : ℤ)) = fun l => (tot₀ l : ℤ) := eq_of_cornerExcess_eq hsurj
    fun d => by
    by_cases hd : d ∈ cuspCorners hs.out b
    · rw [(hexc d).1 hd, (hexc₀ d).1 hd]
    · rw [(hexc d).2 hd, (hexc₀ d).2 hd]
  refine ⟨_, hv ▸ hasPlusType_of_hasTotals ht hρ' (fun i => i.elim0) (fun i => i.elim0) hη' h' hord,
    ofStatedSkein_mem_orbit (hmk 1)⟩

/-- **The classes of two arcs around one cusp** with one state agree up to a unit. -/
theorem arcTangle_mem_orbit_of_isAroundCusp (hsurj : ∀ e, ∃ f k, side f k = e) {R : Type*}
    [CommRing R] (r : Rˣ) (b : BoundarySide side) (ε : ℤˣ)
    {g g' : ℝ → IdealRealization side} {η η' : ℝ → ℝ} {ρ ρ' : ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand g η ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand g' η' ρ')
    (hg : InjOn g (Icc 0 1)) (hg' : InjOn g' (Icc 0 1))
    (hb : ∃ d, IsAroundCusp b (IdealTriangulation.arcEnd (fun _ : Fin 1 => g) (0, d)))
    (hb' : ∃ d, IsAroundCusp b (IdealTriangulation.arcEnd (fun _ : Fin 1 => g') (0, d))) :
    reducedClass r (arcTangle h ε ε) ∈ orbit Rˣ (reducedClass r (arcTangle h' ε ε)) := by
  obtain ⟨num₁, hev₁, γ₁, η₁, ρ₁, e₁, h₁, tot₁, hρ₁, hη₁, ht₁, hord₁, hexc₁, hmk₁⟩ :=
    exists_straight_arc_totals hsurj R r b h hg hb
  obtain ⟨num₂, hev₂, γ₂, η₂, ρ₂, e₂, h₂, tot₂, hρ₂, hη₂, ht₂, hord₂, hexc₂, hmk₂⟩ :=
    exists_straight_arc_totals hsurj R r b h' hg' hb'
  obtain rfl : tot₁ = tot₂ := funext fun l => Nat.cast_injective (congrFun
    (eq_of_cornerExcess_eq hsurj (ν := fun l => (tot₁ l : ℤ)) (ν' := fun l => (tot₂ l : ℤ))
      fun d => by
        by_cases hd : d ∈ cuspCorners hs.out b
        · rw [(hexc₁ d).1 hd, (hexc₂ d).1 hd]
        · rw [(hexc₁ d).2 hd, (hexc₂ d).2 hd]) l)
  obtain rfl : num₁ = num₂ := funext fun b => (ht₁.num_eq b).trans (ht₂.num_eq b).symm
  refine mem_orbit_trans (ofStatedSkein_mem_orbit (hmk₁ ε))
    (mem_orbit_symm.1 ?_)
  rw [ht₁.mk_eq_mk ht₂ R r (fun _ => ε) hρ₁ (fun i => i.elim0) (fun i => i.elim0) hη₁ h₁ hord₁
    hρ₂ (fun i => i.elim0) (fun i => i.elim0) hη₂ h₂ hord₂]
  exact ofStatedSkein_mem_orbit (hmk₂ ε)

end Skein
