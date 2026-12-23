/-
Tests for closures of balanced tangles and for their sutured Khovanov homology.
-/
import Canon.Khovanov.TangleHomology
import Canon.Diagram.AnnularPresents.Sanity
import Canon.Khovanov.AnnularHomology.Sanity
import Canon.Knot.BalancedTangle.Sanity
import Canon.Lemmas.FurtherTheory.TangleClosure.AntiparallelTwist
import Canon.Lemmas.FurtherTheory.TangleClosure.CircleLinking
import Canon.Lemmas.FurtherTheory.TangleClosure.ClosureUnique
import Canon.Lemmas.FurtherTheory.TangleClosure.OrientedExists
import Canon.Lemmas.FurtherTheory.TangleClosure.SeamDirection
import Canon.Lemmas.Khovanov.AnnularInvariance
import Canon.Lemmas.Knot.TangleClosure.ClosureMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for sutured Khovanov homology of tangles

The gluing map carries the cylinder into the thickened annulus, identifies exactly the two end
discs and keeps the orientation of space.  A vertical strand closes to a round circle about the
axis, in either direction; every closure lies in the thickened annulus and meets a meridional disc
in as many points as there are strands.  Vertical strands with their upward orientation close to
counterclockwise circles, and to these alone: with any of the circles reversed the link is a
closure but no oriented closure.  The half twist run downwards closes to the clockwise closed braid
with one crossing and its code, and the code with the other orientation is no diagram of its
oriented closure.  The ends stay where they are, and two linked circles keep their linking number,
so that neither may be reversed alone.

The summand of annular degree `n` is one-dimensional for the closed braids on one and two strands,
also with a kink, and not for a closed circle or a closed cup and cap.  Its parts are found for a
vertical strand, the half twist and the full twist of two antiparallel strands, and all diagrams of
all oriented closures of a tangle give isomorphic parts.
-/

namespace KhovanovB

open Set
open scoped Manifold ContDiff

namespace TangleHomologySanity

open Knot Knot.BalancedTangle Knot.BalancedTangle.BalancedTangleSanity Diagram Diagram.Example
  AnnularComplexSanity AnnularHomologySanity
open FurtherTheory.TangleClosure (annularIsotopic_of_isOrientedClosure antiparallelTwist
  annularTwist card_eq_of_isOrientedClosure isDiagramOf_twistLink twistLink twistLink_two_pi_mul
  twistOrientation)

noncomputable section

/-! ### The gluing map -/

/-- The coordinates of the image of a point. -/
theorem closureMap_apply (z : ℂ) (t : ℝ) :
    closureMap (z, t) 0 = (3 / 2 + z.re / 2) * Real.cos (2 * Real.pi * t) ∧
      closureMap (z, t) 1 = (3 / 2 + z.re / 2) * Real.sin (2 * Real.pi * t) ∧
      closureMap (z, t) 2 = 1 / 2 - z.im / 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Property. The cylinder over the open disc goes into the interior of the thickened annulus. -/
theorem closureMap_mem {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    closureMap (z, t) ∈ thickenedAnnulus := by
  obtain ⟨h0, h1, h2⟩ := closureMap_apply z t
  have hre := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have him := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  simp only [thickenedAnnulus, mem_ofPred_eq, h0, h1, h2]
  have h : ((3 / 2 + z.re / 2) * Real.cos (2 * Real.pi * t)) ^ 2 +
      ((3 / 2 + z.re / 2) * Real.sin (2 * Real.pi * t)) ^ 2 = (3 / 2 + z.re / 2) ^ 2 := by
    linear_combination (3 / 2 + z.re / 2) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [h]
  exact ⟨⟨by nlinarith [hre.1], by nlinarith [hre.1, hre.2]⟩, by linarith, by linarith⟩

/-- Property. The bottom is glued to the top, point over point. -/
theorem closureMap_zero_eq_one (z : ℂ) : closureMap (z, 0) = closureMap (z, 1) := by
  simp [closureMap]

/-- Property. Over the open disc nothing else is identified. -/
theorem closureMap_injOn : InjOn closureMap (Metric.ball 0 1 ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩ ⟨w, s⟩ ⟨hw, hs⟩ h
  rw [mem_ball_zero_iff] at hz hw
  obtain ⟨a0, a1, a2⟩ := closureMap_apply z t
  obtain ⟨b0, b1, b2⟩ := closureMap_apply w s
  rw [h] at a0 a1 a2
  have hre := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have hre' := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  have hr : 3 / 2 + z.re / 2 = 3 / 2 + w.re / 2 := by
    refine (sq_eq_sq₀ (by linarith) (by linarith)).1 ?_
    have e0 := congrArg (· ^ 2) (a0.symm.trans b0)
    have e1 := congrArg (· ^ 2) (a1.symm.trans b1)
    simp only [mul_pow] at e0 e1
    linear_combination e0 + e1
      - (3 / 2 + z.re / 2) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      + (3 / 2 + w.re / 2) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hpos : 3 / 2 + w.re / 2 ≠ 0 := by linarith
  have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * s) :=
    mul_left_cancel₀ hpos (by
      have e := a0.symm.trans b0
      rwa [hr] at e)
  have hsn : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * s) :=
    mul_left_cancel₀ hpos (by
      have e := a1.symm.trans b1
      rwa [hr] at e)
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hsn
  have hk' : t - s = k := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
  have hlt : (k : ℝ) < 1 := by linarith [ht.2, hs.1]
  have hgt : (-1 : ℝ) < k := by linarith [ht.1, hs.2]
  obtain rfl : k = 0 := by
    have e : k < 1 := by exact_mod_cast hlt
    have e' : -1 < k := by exact_mod_cast hgt
    omega
  simp only [Int.cast_zero] at hk'
  exact Prod.ext (Complex.ext (by linarith) (by linarith [a2.symm.trans b2])) (by linarith)

/-- Property. The gluing map keeps the orientation of space: at the centre of the bottom the
velocities of the three coordinate lines `x`, `y`, `t` form a positive frame. -/
theorem closureMap_orientation :
    0 < (Matrix.of ![
      fun i : Fin 3 => deriv (fun s : ℝ => closureMap ((s : ℂ), 0) i) 0,
      fun i : Fin 3 => deriv (fun s : ℝ => closureMap ((s : ℂ) * Complex.I, 0) i) 0,
      fun i : Fin 3 => deriv (fun s : ℝ => closureMap (0, s) i) 0]).det := by
  have hx : (fun i : Fin 3 => deriv (fun s : ℝ => closureMap ((s : ℂ), 0) i) 0) =
      ![1 / 2, 0, 0] := by
    funext i
    fin_cases i <;> simp [closureMap]
  have hy : (fun i : Fin 3 => deriv (fun s : ℝ => closureMap ((s : ℂ) * Complex.I, 0) i) 0) =
      ![0, 0, -(1 / 2)] := by
    funext i
    fin_cases i <;> simp [closureMap]
  have ht : (fun i : Fin 3 => deriv (fun s : ℝ => closureMap (0, s) i) 0) =
      ![0, 3 / 2 * (2 * Real.pi), 0] := by
    funext i
    fin_cases i
    · have h : HasDerivAt (fun s : ℝ => 3 / 2 * Real.cos (2 * Real.pi * s)) 0 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.pi)).cos).const_mul (3 / 2 : ℝ)
      simpa [closureMap] using h.deriv
    · have h : HasDerivAt (fun s : ℝ => 3 / 2 * Real.sin (2 * Real.pi * s))
          (3 / 2 * (2 * Real.pi)) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.pi)).sin).const_mul (3 / 2 : ℝ)
      simpa [closureMap] using h.deriv
    · simp [closureMap]
  rw [hx, hy, ht, Matrix.det_fin_three]
  simp
  positivity

/-! ### Closures -/

/-- The carrier of the vertical strand over a point. -/
theorem carrier_strandOver (a : ℂ) (ha : ‖a‖ < 1) :
    (strandOver a ha).carrier = (fun t : ℝ => (a, t)) '' Icc 0 1 := by
  simp [carrier, strandOver, vertical, iUnion_const]

/-- The round circle about the axis that the vertical strand over `a` closes to. -/
def strandCircle (a : ℂ) (ha : ‖a‖ < 1) : Knot.AnnularLinkSanity.SpaceLink 1 :=
  Knot.AnnularLinkSanity.circleLink 0 (3 / 2 + a.re / 2) (1 / 2 - a.im / 2)
    (by linarith [(abs_lt.1 ((Complex.abs_re_le_norm a).trans_lt ha)).1])

/-- The circle of a vertical strand is the image of the strand. -/
theorem carrier_strandCircle (a : ℂ) (ha : ‖a‖ < 1) :
    (strandCircle a ha).carrier = closureMap '' (strandOver a ha).carrier := by
  ext p
  simp only [carrier_strandOver, Link.carrier, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨_, t, rfl⟩
    refine ⟨_, ⟨Int.fract (t / (2 * Real.pi)),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
    have h : 2 * Real.pi * Int.fract (t / (2 * Real.pi)) =
        t - (⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      rw [Int.fract]; field_simp
    ext i
    fin_cases i <;> simp [closureMap, strandCircle, Knot.AnnularLinkSanity.circleLink_apply,
      Knot.AnnularLinkSanity.circleCurve, h]
  · rintro ⟨_, ⟨t, -, rfl⟩, rfl⟩
    refine ⟨0, 2 * Real.pi * t, ?_⟩
    ext i
    fin_cases i <;> simp [closureMap, strandCircle, Knot.AnnularLinkSanity.circleLink_apply,
      Knot.AnnularLinkSanity.circleCurve]

/-- Example. A vertical strand closes to a round circle about the axis, run in either
direction. -/
theorem isClosure_strandOver (a : ℂ) (ha : ‖a‖ < 1) :
    (strandOver a ha).IsClosure (strandCircle a ha) ∧
      (strandOver a ha).IsClosure (strandCircle a ha).reverse := by
  have hcar := carrier_strandCircle a ha
  have hrev : (strandCircle a ha).reverse.carrier = (strandCircle a ha).carrier := by
    ext p
    simp only [Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, -t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, -t, congrArg (strandCircle a ha i) (neg_neg t)⟩
  exact ⟨⟨_, isotopicRelBoundary_refl _, hcar⟩, _, isotopicRelBoundary_refl _, hrev.trans hcar⟩

/-- Example. The code of the circle around the puncture is a diagram of the closure of every
vertical strand. -/
theorem isClosureDiagram_strandOver (a : ℂ) (ha : ‖a‖ < 1) :
    (strandOver a ha).IsClosureDiagram (annularCore true) := by
  have hre := abs_lt.1 ((Complex.abs_re_le_norm a).trans_lt ha)
  have him := abs_lt.1 ((Complex.abs_im_le_norm a).trans_lt ha)
  exact ⟨1, strandCircle a ha, _, (isClosure_strandOver a ha).1,
    Diagram.AnnularPresentsSanity.isDiagramOf_circleLink _ _
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩

/-- All points of a tangle lie over the open disc. -/
theorem norm_fst_lt_of_mem_carrier {n c : ℕ} (T : BalancedTangle n c) {x : ℂ × ℝ}
    (hx : x ∈ T.carrier) : ‖x.1‖ < 1 := by
  by_cases ho : x ∈ openCylinder
  · exact mem_ball_zero_iff.1 ho.1
  · obtain ⟨q, rfl⟩ := mem_range_endOf T hx ho
    exact mem_ball_zero_iff.1 (endOf_mem T q).2.1

/-- Property. Every closure of a tangle lies in the interior of the thickened annulus. -/
theorem isAnnular_of_isClosure {n c m : ℕ} (T : BalancedTangle n c)
    (L : Knot.AnnularLinkSanity.SpaceLink m) (h : T.IsClosure L) : L.IsAnnular := fun i t => by
  obtain ⟨T', -, hcar⟩ := h
  obtain ⟨x, hx, hxp⟩ := hcar.subset (mem_iUnion.2 ⟨i, t, rfl⟩ : L i t ∈ L.carrier)
  exact hxp ▸ closureMap_mem (norm_fst_lt_of_mem_carrier T' hx) x.2

/-- Property. A closure of a tangle with matched ends meets the meridional disc at angle `0` in
exactly as many points as there are strands. -/
theorem isClosure_meridian {n c m : ℕ} (T : BalancedTangle n c) (hP : T.HasMatchedEnds)
    (L : Knot.AnnularLinkSanity.SpaceLink m) (h : T.IsClosure L) :
    {p ∈ L.carrier | p 1 = 0 ∧ 0 < p 0}.ncard = n := by
  obtain ⟨T', hrel, hcar⟩ := h
  have hball : ∀ x ∈ T'.carrier, ‖x.1‖ < 1 := fun _ => norm_fst_lt_of_mem_carrier T'
  have hset : {p ∈ L.carrier | p 1 = 0 ∧ 0 < p 0} =
      closureMap '' {x ∈ T'.carrier | x.2 = 0} := by
    ext p
    simp only [hcar, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨z, t⟩, hx, rfl⟩, h1, h0⟩
      have ht : t ∈ Icc (0 : ℝ) 1 := (carrier_subset T' hx).2
      have hpos : 0 < 3 / 2 + z.re / 2 := by
        linarith [(abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (hball _ hx))).1]
      rw [(closureMap_apply z t).2.1] at h1
      rw [(closureMap_apply z t).1] at h0
      have hs : Real.sin (2 * Real.pi * t) = 0 := (mul_eq_zero.1 h1).resolve_left hpos.ne'
      have hc : 0 < Real.cos (2 * Real.pi * t) := pos_of_mul_pos_right h0 hpos.le
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 (show Real.cos (2 * Real.pi * t) = 1 by
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)])
      have hk' : (k : ℝ) = t := mul_left_cancel₀
        (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
      rcases ht.1.eq_or_lt with ht0 | ht0
      · exact ⟨(z, t), ⟨hx, ht0.symm⟩, rfl⟩
      · have ht1 : t = 1 := by
          have e : (0 : ℤ) < k := by exact_mod_cast hk'.symm ▸ ht0
          have e' : k ≤ 1 := by exact_mod_cast hk'.symm ▸ ht.2
          rw [← hk']
          exact_mod_cast (le_antisymm e' e)
        subst ht1
        have hmem := (mem_carrier_iff_of_isotopicRelBoundary hrel (x := (z, 1))
          ⟨(carrier_subset T' hx), fun ho => lt_irrefl _ ho.2.2⟩).2 hx
        refine ⟨(z, 0), ⟨(mem_carrier_iff_of_isotopicRelBoundary hrel (x := (z, 0))
          ⟨⟨(carrier_subset T' hx).1, by simp⟩, fun ho => lt_irrefl _ ho.2.1⟩).1
            ((hP z).2 hmem), rfl⟩, closureMap_zero_eq_one z⟩
    · rintro ⟨⟨z, t⟩, ⟨hx, rfl⟩, rfl⟩
      refine ⟨⟨_, hx, rfl⟩, ?_, ?_⟩
      · simp [(closureMap_apply z 0).2.1]
      · have := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (hball _ hx))).1
        simp [(closureMap_apply z 0).1]
        linarith
  rw [hset, InjOn.ncard_image (closureMap_injOn.mono ?_), (ncard_levels T').1]
  rintro ⟨z, t⟩ ⟨hx, rfl⟩
  exact ⟨mem_ball_zero_iff.2 (hball _ hx), by simp⟩

/-- Example. A closure is taken up to isotopy of the cylinder fixing the boundary: the bent strand
closes to the round circle of the straight one, although its own image is another set. -/
theorem isClosure_bent :
    bent.IsClosure (strandCircle (1 / 2) norm_half_lt) := by
  exact ⟨strandOver (1 / 2) norm_half_lt, strandOver_isotopicRelBoundary_bent.2.1,
    carrier_strandCircle (1 / 2) norm_half_lt⟩

/-- Example. The empty code is no diagram of the closure of a strand: a closure has a component. -/
theorem not_isClosureDiagram_empty :
    ¬ (strandOver 0 norm_zero_lt).IsClosureDiagram annularEmpty := by
  rintro ⟨m, L, o, hL, K, P, -, -, -, comp, par, loop, hm, -, -⟩
  obtain ⟨-, -, -, -, hbij, -, hloops⟩ := hm
  have hcross : P.crossings = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨c, -, -⟩ := hbij.2.2 hx
      exact Fin.elim0 c
  rw [hcross] at hloops
  have hm0 : (0 : ℕ) = m := by
    simpa [annularEmpty, Diagram.Example.empty] using hloops
  subst hm0
  have h1 := isClosure_meridian _ (vertical_isBraid _ _ _).2.2 L hL
  rw [show {p ∈ L.carrier | p 1 = 0 ∧ 0 < p 0} = ∅ from by
    ext p; simp [Link.carrier], ncard_empty] at h1
  exact zero_ne_one h1

/-- Example. The core of the thickened annulus is no closure of a tangle without arcs. -/
theorem not_isClosure_loop :
    ¬ loop.IsClosure Knot.AnnularLinkSanity.core := fun h => by
  have hP : loop.HasMatchedEnds := fun z => by
    simp only [carrier, loop, iUnion_of_empty, empty_union, mem_iUnion, mem_range]
    constructor <;> rintro ⟨j, t, ht⟩ <;> have h2 := congrArg Prod.snd ht <;> simp at h2 <;>
      linarith [Real.neg_one_le_sin (2 * Real.pi * t), Real.sin_le_one (2 * Real.pi * t)]
  have hfin := isClosure_meridian loop hP _ h
  have hne : ({p ∈ Knot.AnnularLinkSanity.core.carrier | p 1 = 0 ∧ 0 < p 0} :
      Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
    ⟨Knot.AnnularLinkSanity.core 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩, by
      simp [Knot.AnnularLinkSanity.core, Knot.AnnularLinkSanity.circleLink_apply,
        Knot.AnnularLinkSanity.circleCurve]⟩
  have hsub : ({p ∈ Knot.AnnularLinkSanity.core.carrier | p 1 = 0 ∧ 0 < p 0} :
      Set (EuclideanSpace ℝ (Fin 3))).Subsingleton := by
    rintro p ⟨hp, hp1, hp0⟩ q ⟨hq, hq1, hq0⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
    simp [Knot.AnnularLinkSanity.core, Knot.AnnularLinkSanity.circleLink_apply,
      Knot.AnnularLinkSanity.circleCurve] at hp1 hp0 hq1 hq0 ⊢
    have hs : Real.cos s = 1 := by nlinarith [Real.sin_sq_add_cos_sq s]
    have ht : Real.cos t = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    exact ⟨by rw [hs, ht], by linarith⟩
  obtain ⟨x, hx⟩ := hne
  rw [hsub.eq_singleton_of_mem hx, ncard_singleton] at hfin
  exact one_ne_zero hfin

/-! ### The summand of annular degree `n` -/

/-- Property. Sutured Khovanov homology of a tangle is the summand of annular degree `n` of the
sutured annular homology, spanned by the classes of the cycles in that degree. -/
theorem mem_tangleSKh_iff (R : Type) [CommRing R] (n : ℕ) (A : AnnularPD) (v : SKh R A) :
    v ∈ tangleSKh R n A ↔ ∃ z : LinearMap.ker (annularDifferential R A),
      (∀ x, z.1 x ≠ 0 → kDegree A x = n) ∧ SKh.class R A z = v := by
  simp only [tangleSKh, skhWeightPiece, Submodule.mem_map, Submodule.submoduleOf,
    Submodule.mem_comap, Submodule.subtype_apply,
    (Pi.basisFun R (EnhancedState A.toPD)).mem_span_image, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr, mem_ofPred_eq]

/-- Property. The homological and quantum gradings are kept: for every orientation the summand
splits into the parts `SKh^i(T̂; j, n)` of the closure, all `i` and `j` and only annular degree
`n`. -/
theorem tangleSKh_eq_iSup_skhPiece (R : Type) [CommRing R] (n : ℕ) (A : AnnularPD)
    (o : A.toPD.Orientation) :
    tangleSKh R n A = ⨆ (i : ℤ) (j : ℤ), skhPiece R A o i j n := by
  have hle : (⨆ (i : ℤ) (j : ℤ), skhPiece R A o i j n) ≤ skhWeightPiece R A n :=
    iSup₂_le fun i j => skhPiece_le_skhWeightPiece R A o i j n
  have hdis := (isInternal_weights R A).submodule_iSupIndep (n : ℤ)
  have htop : ⊤ ≤ (⨆ (i : ℤ) (j : ℤ), skhPiece R A o i j n) ⊔
      ⨆ (k : ℤ) (_ : k ≠ (n : ℤ)), skhWeightPiece R A k := by
    rw [← (isInternal_trigraded R A o).submodule_iSup_eq_top]
    refine iSup_le fun ⟨i, j, k⟩ => ?_
    by_cases hk : k = n
    · subst hk
      exact le_sup_of_le_left (le_iSup₂_of_le i j le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le k hk (skhPiece_le_skhWeightPiece R A o i j k))
  calc tangleSKh R n A = ((⨆ (i : ℤ) (j : ℤ), skhPiece R A o i j n) ⊔
        ⨆ (k : ℤ) (_ : k ≠ (n : ℤ)), skhWeightPiece R A k) ⊓ skhWeightPiece R A n := by
        rw [eq_top_iff.2 htop, top_inf_eq]; rfl
    _ = ⨆ (i : ℤ) (j : ℤ), skhPiece R A o i j n := by
        rw [sup_inf_assoc_of_le _ hle, inf_comm, hdis.eq_bot, sup_bot_eq]

/-- The image of a chain under the sutured differential, at one generator. -/
theorem annularDifferential_apply (R : Type) [CommRing R] (A : AnnularPD)
    (f : EnhancedState A.toPD → R) (y : EnhancedState A.toPD) :
    annularDifferential R A f y = ∑ x, f x * if kDegree A y = kDegree A x then
      (cubeIncidence mulCoeff comulCoeff A.toPD x y : R) else 0 := by
  simp only [annularDifferential, kComponent, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    Matrix.of_apply, add_zero]

/-- If no edge of the cube joins two generators of annular degree `n`, the homology in that degree
has the generators as a basis. -/
theorem finrank_tangleSKh_of_isolated (R : Type) [Field R] (n : ℕ) (A : AnnularPD)
    (h : ∀ x y, kDegree A x = n → kDegree A y = n →
      cubeIncidence mulCoeff comulCoeff A.toPD x y = 0) :
    Module.finrank R (tangleSKh R n A) =
      Fintype.card {x : EnhancedState A.toPD // kDegree A x = n} := by
  classical
  let e : ({x : EnhancedState A.toPD // kDegree A x = n} → R) →ₗ[R] (EnhancedState A.toPD → R) :=
    { toFun := fun f x => if hx : kDegree A x = n then f ⟨x, hx⟩ else 0
      map_add' := fun f g => by funext x; by_cases hx : kDegree A x = n <;> simp [hx]
      map_smul' := fun r f => by funext x; by_cases hx : kDegree A x = n <;> simp [hx] }
  have he : ∀ f x, kDegree A x ≠ n → e f x = 0 := fun f x hx => dif_neg hx
  have hker : ∀ f, e f ∈ LinearMap.ker (annularDifferential R A) := fun f => by
    rw [LinearMap.mem_ker]
    funext y
    rw [annularDifferential_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : kDegree A x = n
    · split_ifs with hy
      · simp [h x y hx (hy.trans hx)]
      · simp
    · simp [he f x hx]
  let φ : ({x : EnhancedState A.toPD // kDegree A x = n} → R) →ₗ[R] SKh R A :=
    (SKh.class R A).comp (e.codRestrict _ hker)
  have hrange : LinearMap.range φ = tangleSKh R n A := by
    ext v
    rw [mem_tangleSKh_iff]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨e.codRestrict _ hker f, fun x hx => by_contra fun hk => hx (he f x hk), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨fun x => z.1 x.1, congrArg (SKh.class R A) (Subtype.ext (funext fun x => ?_))⟩
      show e _ x = z.1 x
      by_cases hx : kDegree A x = n
      · exact dif_pos hx
      · rw [he _ x hx]
        exact (not_not.1 (mt (hz x) hx)).symm
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    obtain ⟨u, hu⟩ := (class_eq_iff R A _ 0).1 (hf.trans (map_zero _).symm)
    funext ⟨y, hy⟩
    have hu' := congrFun hu y
    simp only [ZeroMemClass.coe_zero, sub_zero] at hu'
    rw [show (e.codRestrict _ hker f : EnhancedState A.toPD → R) y = e f y from rfl,
      show e f y = f ⟨y, hy⟩ from dif_pos hy, annularDifferential_apply] at hu'
    rw [← hu']
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hk
    · simp [h x y (hk.symm.trans hy) hy]
    · simp
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

/-- Values. On the closed strand the top degree is that of the label `v₊`: the class of that
generator lies in the summand and is not zero, and the label `v₋` has another degree. -/
theorem tangleSKh_core_label :
    (∀ z : LinearMap.ker (annularDifferential ℤ (annularCore true)),
      SKh.class ℤ (annularCore true) z ∈ tangleSKh ℤ 1 (annularCore true) →
        z.1 (coreGen true true) = 0) := by
  intro z hz
  obtain ⟨w, hw, hwz⟩ := (mem_tangleSKh_iff ℤ 1 _ _).1 hz
  obtain ⟨u, hu⟩ := (class_eq_iff ℤ (annularCore true) w z).1 hwz
  have h0 : annularDifferential ℤ (annularCore true) u (coreGen true true) = 0 := by
    rw [annularDifferential_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have : cubeIncidence mulCoeff comulCoeff (annularCore true).toPD x (coreGen true true) = 0 := by
      revert x; decide +kernel
    simp [this]
  have hw0 : w.1 (coreGen true true) = 0 := by
    by_contra hne
    have := hw _ hne
    revert this
    decide +kernel
  have := congrFun hu (coreGen true true)
  rw [Pi.sub_apply, h0, hw0] at this
  linarith

/-- Values. The closed braid on one strand, those on two strands without crossing and with one
crossing of either sign have one-dimensional homology, whatever the field. -/
theorem finrank_tangleSKh_braids (R : Type) [Field R] :
    Module.finrank R (tangleSKh R 1 (annularCore true)) = 1 ∧
      Module.finrank R (tangleSKh R 2 annularTwoCores) = 1 ∧
      Module.finrank R (tangleSKh R 2 annularBraid) = 1 ∧
      Module.finrank R (tangleSKh R 2 annularBraidNeg) = 1 ∧
      Module.finrank R (tangleSKh R 0 annularEmpty) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [finrank_tangleSKh_of_isolated R _ _ (by decide +kernel)]
    decide +kernel

/-- Example. A closed circle in the cylinder without strands has two dimensions; the circle that
a cup and a cap close to has none in degree `2`. -/
theorem finrank_tangleSKh_not_braids (R : Type) [Field R] :
    Module.finrank R (tangleSKh R 0 annularSmall) = 2 ∧
      Module.finrank R (tangleSKh R 2 annularSmallCrossed) = 0 := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [finrank_tangleSKh_of_isolated R _ _ (by decide +kernel)]
    decide +kernel

/-- Values. A kink in the closed strand cancels: of the three generators of degree `1` one class
is left. -/
theorem finrank_tangleSKh_kink (R : Type) [Field R] :
    Module.finrank R (tangleSKh R 1 annularKink) = 1 := by
  classical
  set A := annularKink
  set a := kinkGen false [] with ha
  set b := kinkGen false [2] with hb
  set f := kinkGen true [] with hf
  have hnot : ∀ x, kDegree A x = 1 → x = a ∨ x = b ∨ x = f := by
    rw [ha, hb, hf]; decide +kernel
  have hentry : ∀ x y, kDegree A y = kDegree A x → kDegree A x = 1 →
      cubeIncidence mulCoeff comulCoeff A.toPD x y = if x = a ∧ y = f then 1 else 0 := by
    rw [ha, hf]; decide +kernel
  have hd : ∀ (z : EnhancedState A.toPD → R) (y : EnhancedState A.toPD), kDegree A y = 1 →
      annularDifferential R A z y = if y = f then z a else 0 := by
    intro z y hy
    rw [annularDifferential_apply, Finset.sum_eq_single a]
    · have hka : kDegree A a = 1 := by rw [ha]; decide +kernel
      rw [if_pos (hy.trans hka.symm), hentry a y (hy.trans hka.symm) hka]
      split_ifs <;> simp_all
    · intro x _ hx
      split_ifs with hk
      · simp [hentry x y hk (hk.symm.trans hy), hx]
      · simp
    · simp
  have hbcyc : Pi.single b (1 : R) ∈ LinearMap.ker (annularDifferential R A) := by
    rw [LinearMap.mem_ker]
    funext y
    rw [annularDifferential, kComponent_single]
    have h0 : kDegree A y = kDegree A b + 0 → cubeIncidence mulCoeff comulCoeff A.toPD b y = 0 := by
      revert y; rw [hb]; decide +kernel
    split_ifs with hk
    · simp [h0 hk]
    · rfl
  set v := SKh.class R A ⟨_, hbcyc⟩
  have hspan : tangleSKh R 1 A = Submodule.span R {v} := by
    refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · obtain ⟨z, hz, rfl⟩ := (mem_tangleSKh_iff R 1 A w).1 hw
      refine Submodule.mem_span_singleton.2 ⟨z.1 b, ?_⟩
      rw [← map_smul, class_eq_iff]
      refine ⟨Pi.single a (-(z.1 f)), funext fun y => ?_⟩
      by_cases hy : kDegree A y = 1
      · have hza : z.1 a = 0 := by
          have hkf : kDegree A f = 1 := by rw [hf]; decide +kernel
          have := congrFun (LinearMap.mem_ker.1 z.2) f
          rwa [hd _ f hkf, if_pos rfl] at this
        have hne : a ≠ b ∧ a ≠ f ∧ b ≠ f := by rw [ha, hb, hf]; decide +kernel
        rw [hd _ y hy]
        rcases hnot y hy with rfl | rfl | rfl <;>
          simp [hne.1, hne.2.1, hne.2.2, hne.2.2.symm, hza]
      · have hzy : z.1 y = 0 := not_not.1 (mt (hz y) (by simpa using hy))
        have hka : kDegree A a = 1 := by rw [ha]; decide +kernel
        have hyb : y ≠ b := fun e => hy (by rw [e, hb]; decide +kernel)
        rw [annularDifferential_apply, Finset.sum_eq_single a]
        · simp [hka, hy, hzy, hyb]
        · intro x _ hx; simp [hx]
        · simp
    · refine (mem_tangleSKh_iff R 1 A v).2 ⟨⟨_, hbcyc⟩, fun x hx => ?_, rfl⟩
      obtain rfl : x = b := by
        by_contra hne
        exact hx (Pi.single_eq_of_ne hne 1)
      rw [hb]
      decide +kernel
  have hv : v ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := (class_eq_iff R A _ 0).1 (h0.trans (map_zero _).symm)
    have := congrFun hu b
    have hkb : kDegree A b = 1 := by rw [hb]; decide +kernel
    have hne : b ≠ f := by rw [hb, hf]; decide +kernel
    simp [hd u b hkb, hne] at this
  rw [hspan, finrank_span_singleton hv]

/-- Example. The vertical strand has a closure diagram on which its homology is one-dimensional
over the field with two elements. -/
theorem strandOver_rank_one (a : ℂ) (ha : ‖a‖ < 1) :
    ∃ A : AnnularPD, (strandOver a ha).IsClosureDiagram A ∧
      Module.finrank (ZMod 2) (tangleSKh (ZMod 2) 1 A) = 1 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨annularCore true, isClosureDiagram_strandOver a ha, (finrank_tangleSKh_braids (ZMod 2)).1⟩

/-! ### Oriented closures -/

/-- The identity is an isotopy fixing the boundary. -/
theorem isBoundaryFixingIsotopy_fst : IsBoundaryFixingIsotopy Prod.fst :=
  ⟨contDiff_fst.contDiffOn, fun _ _ => ⟨contDiff_id.contDiffOn, mapsTo_id _, id,
    contDiff_id.contDiffOn, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩

/-- Property. Isotopy relative to the boundary is an isotopy fixing the boundary that carries one
set of points onto the other. -/
theorem isotopicRelBoundary_iff {n c : ℕ} (T T' : BalancedTangle n c) :
    T.IsotopicRelBoundary T' ↔ ∃ H, IsBoundaryFixingIsotopy H ∧
      (fun x => H (x, 1)) '' T.carrier = T'.carrier :=
  ⟨fun ⟨H, h1, h2, h3, h4, h5⟩ => ⟨H, ⟨h1, h2, h3, h4⟩, h5⟩,
    fun ⟨H, ⟨h1, h2, h3, h4⟩, h5⟩ => ⟨H, h1, h2, h3, h4, h5⟩⟩

/-- Property. Without its directions an oriented closure is a closure, and its diagrams are
diagrams of the closure. -/
theorem isClosure_of_isOrientedClosure {n c m : ℕ} (T : BalancedTangle n c)
    (L : Knot.AnnularLinkSanity.SpaceLink m) (h : T.IsOrientedClosure L) : T.IsClosure L := by
  obtain ⟨T', ⟨H, hH, harc, hcirc⟩, hcar, -, -⟩ := h
  refine ⟨T', (isotopicRelBoundary_iff T T').2 ⟨H, hH, ?_⟩, hcar⟩
  simp only [carrier, image_union, image_iUnion, image_image]
  refine congrArg₂ _ (iUnion_congr fun i => image_congr fun t ht => (harc i t ht).symm)
    (iUnion_congr fun j => ?_)
  rw [← range_comp]
  exact congrArg range (funext fun t => (hcirc j t).symm)

/-- Property. Every oriented closure of a tangle lies in the interior of the thickened annulus. -/
theorem isAnnular_of_isOrientedClosure {n c m : ℕ} (T : BalancedTangle n c)
    (L : Knot.AnnularLinkSanity.SpaceLink m) (h : T.IsOrientedClosure L) : L.IsAnnular :=
  isAnnular_of_isClosure T L (isClosure_of_isOrientedClosure T L h)

/-- Property. An oriented closure of a tangle with matched ends meets the meridional disc at angle
`0` in exactly as many points as there are strands. -/
theorem isOrientedClosure_meridian {n c m : ℕ} (T : BalancedTangle n c) (hP : T.HasMatchedEnds)
    (L : Knot.AnnularLinkSanity.SpaceLink m) (h : T.IsOrientedClosure L) :
    {p ∈ L.carrier | p 1 = 0 ∧ 0 < p 0}.ncard = n :=
  isClosure_meridian T hP L (isClosure_of_isOrientedClosure T L h)

/-- Property. A diagram of the oriented closure is a diagram of the closure. -/
theorem isClosureDiagram_of_isOrientedClosureDiagram {n c : ℕ} (T : BalancedTangle n c)
    (A : AnnularPD) (o : A.toPD.Orientation) (h : T.IsOrientedClosureDiagram A o) :
    T.IsClosureDiagram A := by
  obtain ⟨m, L, hL, hA⟩ := h
  exact ⟨m, L, o, isClosure_of_isOrientedClosure T L hL, hA⟩

/-- The radius and the height of the circle to which the vertical strand over `a` closes. -/
def closedData (a : ℂ) : ℝ × ℝ := (3 / 2 + a.re / 2, 1 / 2 - a.im / 2)

theorem closedData_pos {a : ℂ} (ha : ‖a‖ < 1) : 0 < (closedData a).1 := closureRadius_pos ha

theorem closedData_injective : Function.Injective closedData := fun a b h => by
  simp only [closedData, Prod.mk.injEq] at h
  exact Complex.ext (by linarith [h.1]) (by linarith [h.2])

/-- The image of the vertical line over `a` runs once around its circle, counterclockwise, while
the height goes from `0` to `1`. -/
theorem closureMap_line (a : ℂ) (t : ℝ) : closureMap (a, t) =
    Knot.AnnularLinkSanity.circleCurve 0 (closedData a).1 (closedData a).2 (2 * Real.pi * t) := by
  simp [closureMap, Knot.AnnularLinkSanity.circleCurve, closedData]

/-- The velocity of the image of a curve over one point of the disc. -/
theorem hasDerivAt_closureMap_line (a : ℂ) {h : ℝ → ℝ} {h' t : ℝ} (hh : HasDerivAt h h' t) :
    HasDerivAt (fun x => closureMap (a, h x)) ((2 * Real.pi * h') •
      deriv (Knot.AnnularLinkSanity.circleCurve 0 (closedData a).1 (closedData a).2)
        (2 * Real.pi * h t)) t := by
  simp only [closureMap_line]
  refine HasDerivAt.scomp (h := fun x => 2 * Real.pi * h x)
    (g₁ := Knot.AnnularLinkSanity.circleCurve 0 (closedData a).1 (closedData a).2) t ?_
    (hh.const_mul (2 * Real.pi))
  exact ((Knot.AnnularLinkSanity.contDiff_circleCurve _ _ _).differentiable (by simp) _).hasDerivAt

variable {n : ℕ} (x : Fin n → ℂ) (hx : Function.Injective x) (hb : ∀ i, ‖x i‖ < 1)

/-- The counterclockwise circles to which vertical strands close. -/
def verticalCircles : Knot.AnnularLinkSanity.SpaceLink n :=
  Link.ofContDiff
    (fun i => Knot.AnnularLinkSanity.circleCurve 0 (closedData (x i)).1 (closedData (x i)).2)
    (fun _ => Knot.AnnularLinkSanity.contDiff_circleCurve _ _ _)
    (fun _ t => by simp [Knot.AnnularLinkSanity.circleCurve, Real.cos_add_two_pi,
      Real.sin_add_two_pi])
    (fun i t => Knot.AnnularLinkSanity.deriv_circleCurve_ne_zero (closedData_pos (hb i)) _ _ _)
    (fun i j s t h => by
      have hπ : 2 * Real.pi ≠ 0 := by positivity
      rw [show s = 2 * Real.pi * (s / (2 * Real.pi)) by field_simp,
        show t = 2 * Real.pi * (t / (2 * Real.pi)) by field_simp, ← closureMap_line,
        ← closureMap_line] at h
      obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff (hb i) (hb j)).1 h
      refine ⟨hx h1, k, ?_⟩
      simp only at hk
      field_simp at hk
      linarith)

theorem verticalCircles_apply (i : Fin n) (t : ℝ) : verticalCircles x hx hb i t =
    Knot.AnnularLinkSanity.circleCurve 0 (closedData (x i)).1 (closedData (x i)).2 t :=
  rfl

/-- The circles are the image of the strands. -/
theorem carrier_verticalCircles :
    (verticalCircles x hx hb).carrier = closureMap '' (vertical x hx hb).carrier := by
  ext p
  simp only [Link.carrier, carrier, vertical, iUnion_of_empty, union_empty, mem_iUnion, mem_range,
    mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨_, ⟨i, Int.fract (t / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      rfl⟩, ?_⟩
    rw [← closureMap_add_int (x i, _) ⌊t / (2 * Real.pi)⌋, Int.fract_add_floor, closureMap_line,
      verticalCircles_apply]
    congr 1
    field_simp
  · rintro ⟨_, ⟨i, t, -, rfl⟩, rfl⟩
    exact ⟨i, 2 * Real.pi * t, (closureMap_line _ _).symm⟩

/-- Each circle runs along the image of its strand. -/
theorem runsAlong_verticalCircles (i : Fin n) (S : Set ℝ) :
    RunsAlong (verticalCircles x hx hb) (closureMap ∘ (vertical x hx hb).arc i) S := by
  intro t _ k s hks
  obtain ⟨rfl, l, hl⟩ := (verticalCircles x hx hb).injective
    (hks.trans ((closureMap_line (x i) t).trans (verticalCircles_apply x hx hb i _).symm))
  show SameRay ℝ _ (deriv (fun u => closureMap (x k, u)) t)
  rw [(hasDerivAt_closureMap_line (x k) (hasDerivAt_id' t)).deriv, mul_one,
    show s = 2 * Real.pi * t + (l : ℤ) * (2 * Real.pi) by linarith, ← deriv_comp_add_const]
  have hp : (fun u => verticalCircles x hx hb k (u + (l : ℤ) * (2 * Real.pi))) =
      verticalCircles x hx hb k := funext ((verticalCircles x hx hb).periodic k |>.int_mul l)
  rw [hp]
  exact SameRay.sameRay_pos_smul_right _ Real.two_pi_pos

/-- Example. Vertical strands, oriented upwards, close to the counterclockwise circles, for any
number of strands. -/
theorem isOrientedClosure_vertical :
    (vertical x hx hb).IsOrientedClosure (verticalCircles x hx hb) :=
  ⟨_, ⟨Prod.fst, isBoundaryFixingIsotopy_fst, fun _ _ _ => rfl, fun j => j.elim0⟩,
    carrier_verticalCircles x hx hb, fun i => runsAlong_verticalCircles x hx hb i _,
    fun j => j.elim0⟩

/-- The points of a link do not depend on the directions of its components. -/
theorem carrier_reorient {m : ℕ} (L : Knot.AnnularLinkSanity.SpaceLink m) (ε : Fin m → Bool) :
    (L.reorient ε).carrier = L.carrier := by
  refine iUnion_congr fun i => ?_
  show range (L i ∘ Link.flip (ε i)) = _
  refine Function.Surjective.range_comp (fun t => ?_) _
  exact ⟨Link.flip (ε i) t, by cases ε i <;> simp [Link.flip]⟩

/-- Example. The oriented closure knows the direction of each strand: with one or more of the
circles reversed the link is no oriented closure of the upward strands. -/
theorem not_isOrientedClosure_reorient (ε : Fin n → Bool) (hε : ∃ i, ε i = true) :
    ¬ (vertical x hx hb).IsOrientedClosure ((verticalCircles x hx hb).reorient ε) := by
  obtain ⟨i, hi⟩ := hε
  rintro ⟨T', ⟨H, ⟨-, -, -, hfix⟩, harc, -⟩, hcar, hrun, -⟩
  set γ := T'.arc i
  have hends : ∀ t ∈ ({0, 1} : Set ℝ), γ t = (x i, t) := fun t ht => by
    rcases ht with rfl | rfl
    · show T'.arc i 0 = _
      rw [harc i 0 (by simp)]
      exact hfix 1 (by simp) _ ⟨⟨mem_closedBall_zero_iff.2 (hb i).le, by simp [vertical]⟩,
        fun ho => lt_irrefl (0 : ℝ) ho.2.1⟩
    · show T'.arc i 1 = _
      rw [harc i 1 (by simp)]
      exact hfix 1 (by simp) _ ⟨⟨mem_closedBall_zero_iff.2 (hb i).le, by simp [vertical]⟩,
        fun ho => lt_irrefl (1 : ℝ) ho.2.2⟩
  have hrev : ((verticalCircles x hx hb).reorient ε).carrier =
      (verticalCircles x hx hb).carrier := carrier_reorient _ ε
  have hover : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 ∈ range x := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · exact ⟨i, by rw [hends 0 (by simp)]⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact ⟨i, by rw [hends 1 (by simp)]⟩
    have hγ := T'.arc_mem_openCylinder i t ⟨h0, h1⟩
    have hmem : closureMap (γ t) ∈ ((verticalCircles x hx hb).reorient ε).carrier :=
      hcar ▸ mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
    rw [hrev, carrier_verticalCircles] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    rw [carrier, show (⋃ j : Fin 0, range ((vertical x hx hb).circle j)) = ∅ from iUnion_of_empty _,
      union_empty] at hq
    obtain ⟨j, u, -, rfl⟩ := mem_iUnion.1 hq
    exact ⟨j, ((closureMap_eq_iff (hb j) (mem_ball_zero_iff.1 hγ.1)).1 hqe).1⟩
  have hcst : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = x i := fun t ht => by
    have h0 : (γ 0).1 = x i := by rw [hends 0 (by simp)]
    rw [← h0]
    exact isPreconnected_Icc.constant_of_mapsTo (finite_range x).isDiscrete
      (continuous_fst.comp (T'.arc_contDiff i).continuous).continuousOn hover ht (by simp)
  set h := fun t => (γ t).2
  have hd : Differentiable ℝ h :=
    ((contDiff_snd.comp (T'.arc_contDiff i)).differentiable (by simp))
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope h zero_lt_one hd.continuous.continuousOn
    hd.differentiableOn
  have hh : deriv h t = 1 := by simpa [h, hends 0, hends 1] using hslope
  have heq : closureMap ∘ γ =ᶠ[nhds t] fun u => closureMap (x i, h u) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    simp only [Function.comp_apply, h, ← hcst u (Ioo_subset_Icc_self hu)]
  set C := Knot.AnnularLinkSanity.circleCurve 0 (closedData (x i)).1 (closedData (x i)).2
  set L := (verticalCircles x hx hb).reorient ε
  have hL : (L i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun s => C (-s) := funext fun s => by
    show verticalCircles x hx hb i (Link.flip (ε i) s) = _
    simp [C, hi, Link.flip, verticalCircles_apply]
  have hray := hrun i t ht i (-(2 * Real.pi * h t))
    (by rw [hL]; simp only [neg_neg]; exact (closureMap_line _ _).symm.trans heq.self_of_nhds.symm)
  rw [hL, deriv_comp_neg, neg_neg, heq.deriv_eq,
    (hasDerivAt_closureMap_line (x i) (hd t).hasDerivAt).deriv, hh, mul_one] at hray
  have h0 := Knot.AnnularLinkSanity.deriv_circleCurve_ne_zero (closedData_pos (hb i))
    (0 : ℝ) (closedData (x i)).2 (2 * Real.pi * h t)
  exact h0 (eq_zero_of_sameRay_self_neg
    ((SameRay.sameRay_pos_smul_right _ Real.two_pi_pos).trans hray.symm fun hz => absurd hz
      (smul_ne_zero Real.two_pi_pos.ne' h0)))

/-- Example. The reversed circle is a closure of the vertical strand, but no oriented closure of
it. -/
theorem isClosure_and_not_isOrientedClosure_reverse (a : ℂ) (ha : ‖a‖ < 1) :
    (strandOver a ha).IsClosure (strandCircle a ha).reverse ∧
      ¬ (strandOver a ha).IsOrientedClosure (strandCircle a ha).reverse :=
  ⟨(isClosure_strandOver a ha).2,
    not_isOrientedClosure_reorient (fun _ => a) _ _ (fun _ => true) ⟨0, rfl⟩⟩

/-- Example. At the start of the strand too: the reversed circle does not run along it there. -/
theorem not_runsAlong_reverse_start :
    ¬ RunsAlong (strandCircle 0 norm_zero_lt).reverse
      (closureMap ∘ (strandOver 0 norm_zero_lt).arc 0) {0} := fun h => by
  set C := Knot.AnnularLinkSanity.circleCurve 0 (closedData 0).1 (closedData 0).2
  have hL : ((strandCircle 0 norm_zero_lt).reverse 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun s => C (-s) := rfl
  have heq : (closureMap ∘ (strandOver 0 norm_zero_lt).arc 0) = fun u => closureMap ((0 : ℂ), u) :=
    rfl
  have hray := h 0 rfl 0 0 (by
    rw [hL, heq]
    simp only [neg_zero, closureMap_line, mul_zero]
    rfl)
  rw [hL, heq, deriv_comp_neg, neg_zero,
    (hasDerivAt_closureMap_line 0 (hasDerivAt_id' (0 : ℝ))).deriv, mul_one, mul_zero] at hray
  have h0 := Knot.AnnularLinkSanity.deriv_circleCurve_ne_zero (closedData_pos norm_zero_lt)
    (0 : ℝ) (closedData 0).2 0
  exact h0 (eq_zero_of_sameRay_self_neg
    ((SameRay.sameRay_pos_smul_right _ Real.two_pi_pos).trans hray.symm fun hz => absurd hz
      (smul_ne_zero Real.two_pi_pos.ne' h0)))

/-- Example. The code of the circle around the puncture, run counterclockwise, is a diagram of the
oriented closure of every upward vertical strand. -/
theorem isOrientedClosureDiagram_strandOver (a : ℂ) (ha : ‖a‖ < 1) :
    (strandOver a ha).IsOrientedClosureDiagram (annularCore true)
      (Diagram.AnnularPresentsSanity.coreOrientation true) := by
  have hre := abs_lt.1 ((Complex.abs_re_le_norm a).trans_lt ha)
  have him := abs_lt.1 ((Complex.abs_im_le_norm a).trans_lt ha)
  exact ⟨1, strandCircle a ha,
    isOrientedClosure_vertical (fun _ => a) (fun i j _ => Subsingleton.elim i j) (fun _ => ha),
    Diagram.AnnularPresentsSanity.isDiagramOf_circleLink (3 / 2 + a.re / 2) (1 / 2 - a.im / 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩

/-- The twists of all times up to `a` are an isotopy fixing the boundary. -/
theorem isBoundaryFixingIsotopy_twist (a : ℝ) :
    IsBoundaryFixingIsotopy fun q => twist (a * q.2) q.1 := by
  refine ⟨?_, fun u _ => ?_, fun p _ => by simp [twist], fun u _ p hp => twist_eq_self _ hp⟩
  · have hp : ContDiff ℝ ∞ fun q : (ℂ × ℝ) × ℝ => (q.1, a * q.2) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    have hc : ContDiff ℝ ∞ ((fun p : (ℂ × ℝ) × ℝ => twist p.2 p.1) ∘
        fun q : (ℂ × ℝ) × ℝ => (q.1, a * q.2)) := contDiff_twist.comp hp
    exact hc.contDiffOn
  · show IsCylinderDiffeomorphism (twist (a * u))
    refine ⟨(contDiff_twist_at (a * u)).contDiffOn, mapsTo_twist (a * u), twist (-(a * u)),
      (contDiff_twist_at (-(a * u))).contDiffOn, mapsTo_twist (-(a * u)),
      fun p _ => twist_neg_twist (a * u) p, fun p _ => ?_⟩
    have h' := twist_neg_twist (-(a * u)) p
    rwa [neg_neg] at h'

/-- Example. A closure is taken after an isotopy fixing the boundary: the bent strand closes to
the counterclockwise circle of the straight one. -/
theorem isOrientedClosure_bent :
    bent.IsOrientedClosure (strandCircle (1 / 2) norm_half_lt) := by
  refine ⟨strandOver (1 / 2) norm_half_lt, ⟨fun q => twist (-1 * q.2) q.1, ?_, fun i t _ => ?_,
    fun j => j.elim0⟩, carrier_strandCircle (1 / 2) norm_half_lt,
    fun i => runsAlong_verticalCircles (fun _ => (1 / 2 : ℂ)) (fun i j _ => Subsingleton.elim i j)
      (fun _ => norm_half_lt) i _,
    fun j => j.elim0⟩
  · exact isBoundaryFixingIsotopy_twist (-1)
  · simp only [mul_one]
    exact (twist_neg_twist 1 _).symm

/-- Example. The empty code is no diagram of the oriented closure of a strand, whatever the
orientation. -/
theorem not_isOrientedClosureDiagram_empty (o : annularEmpty.toPD.Orientation) :
    ¬ (strandOver 0 norm_zero_lt).IsOrientedClosureDiagram annularEmpty o := fun h =>
  not_isClosureDiagram_empty (isClosureDiagram_of_isOrientedClosureDiagram _ _ _ h)

/-- The image of the closed component of `loop`, run in its direction with period `2π`. -/
def loopCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  closureMap (loop.circle 0 ((2 * Real.pi)⁻¹ * s))

/-- The closed component of `loop` as a link of the thickened annulus. -/
def loopLink : Knot.AnnularLinkSanity.SpaceLink 1 :=
  Link.ofContDiff (fun _ => loopCurve)
    (fun _ => contDiff_closureMap.comp ((loop.circle_contDiff 0).comp
      (contDiff_const.mul contDiff_id)))
    (fun _ s => by
      simp only [loopCurve, mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne', loop.circle_periodic 0 _])
    (fun _ s => by
      refine deriv_closureMap_comp_ne_zero (e := fun s => loop.circle 0 ((2 * Real.pi)⁻¹ * s))
        (((loop.circle_contDiff 0).comp (contDiff_const.mul contDiff_id)).differentiable
          (by simp) s)
        (mem_ball_zero_iff.1 (loop.circle_mem_openCylinder 0 _).1) ?_
      rw [deriv_comp_mul_left]
      exact smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') (loop.circle_deriv_ne_zero 0 _))
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have hfr : ∀ u : ℝ, loop.circle 0 u = loop.circle 0 (Int.fract u) := fun u => by
        conv_lhs => rw [← Int.fract_add_floor u]
        simpa using (loop.circle_periodic 0).int_mul ⌊u⌋ (Int.fract u)
      have hmem := fun u => loop.circle_mem_openCylinder 0 u
      simp only [loopCurve] at h
      rw [hfr ((2 * Real.pi)⁻¹ * s), hfr ((2 * Real.pi)⁻¹ * t)] at h
      have h' := eq_of_closureMap_eq (mem_ball_zero_iff.1 (hmem _).1)
        (mem_ball_zero_iff.1 (hmem _).1) (Ioo_subset_Ico_self (hmem _).2)
        (Ioo_subset_Ico_self (hmem _).2) h
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (loop.circle_injective 0 0 _
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h').2
      refine ⟨k, ?_⟩
      field_simp at hk
      linarith)

/-- Example. A closed component of the tangle keeps its direction: the tangle of one circle closes
to that circle, run the same way. -/
theorem isOrientedClosure_loop : loop.IsOrientedClosure loopLink := by
  refine ⟨loop, ⟨Prod.fst, isBoundaryFixingIsotopy_fst, fun i => i.elim0, fun _ _ => rfl⟩, ?_,
    fun i => i.elim0, fun j t _ k s hks => ?_⟩
  · ext p
    simp only [Link.carrier, carrier, iUnion_of_empty, empty_union, mem_iUnion, mem_range,
      mem_image]
    constructor
    · rintro ⟨_, s, rfl⟩
      exact ⟨_, ⟨0, _, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, t, rfl⟩, rfl⟩
      refine ⟨0, 2 * Real.pi * t, ?_⟩
      show loopCurve _ = _
      rw [loopCurve, inv_mul_cancel_left₀ Real.two_pi_pos.ne', Subsingleton.elim j 0]
  · have hfun : (closureMap ∘ loop.circle j) = fun u => loopLink k (2 * Real.pi * u) := by
      funext u
      show _ = loopCurve _
      rw [loopCurve, inv_mul_cancel_left₀ Real.two_pi_pos.ne', Subsingleton.elim j 0]
      rfl
    rw [hfun] at hks
    obtain ⟨-, l, hl⟩ := loopLink.injective hks
    rw [hfun, deriv_comp_mul_left,
      show s = 2 * Real.pi * t + (l : ℤ) * (2 * Real.pi) by linarith, ← deriv_comp_add_const,
      show (fun u => loopLink k (u + (l : ℤ) * (2 * Real.pi))) = loopLink k from
        funext ((loopLink.periodic k).int_mul l)]
    exact SameRay.sameRay_pos_smul_right _ Real.two_pi_pos

/-- The point of the disc on the downward half twist at the phase `u`. -/
def twistPoint (u : ℝ) : ℂ :=
  (Real.cos u / 2) • (1 : ℂ) + (-(Real.sin u / 2)) • Complex.I

theorem twistPoint_re_im (u : ℝ) :
    (twistPoint u).re = Real.cos u / 2 ∧ (twistPoint u).im = -(Real.sin u / 2) := by
  constructor <;> simp [twistPoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem norm_twistPoint_lt (u : ℝ) : ‖twistPoint u‖ < 1 := by
  obtain ⟨hre, him⟩ := twistPoint_re_im u
  rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply, hre, him]
  nlinarith [Real.sin_sq_add_cos_sq u]

/-- The phase of the `i`-th strand of the half twist at the parameter `t`. -/
def twistPhase (i : Fin 2) (t : ℝ) : ℝ := Real.pi * (t + (i : ℕ))

/-- The velocity of a strand of the half twist is downwards. -/
theorem deriv_halfTwist_snd (i : Fin 2) (t : ℝ) :
    (deriv (fun u : ℝ => (twistPoint (twistPhase i u), 1 - u)) t).2 = -1 := by
  have hz : DifferentiableAt ℝ (fun u : ℝ => twistPoint (twistPhase i u)) t := by
    unfold twistPoint twistPhase; fun_prop
  rw [(hz.hasDerivAt.prodMk ((hasDerivAt_id' t).const_sub 1)).deriv]

/-- The half twist of two strands, both run downwards from the top to the bottom. -/
def halfTwist : BalancedTangle 2 0 where
  arc i t := (twistPoint (twistPhase i t), 1 - t)
  circle j := j.elim0
  arc_contDiff i := by unfold twistPoint twistPhase; fun_prop
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h := by
    have h2 := deriv_halfTwist_snd i t
    rw [h] at h2
    norm_num at h2
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h := by
    have ht : t = t' := by
      have h2 := congrArg Prod.snd h
      simp only at h2
      linarith
    subst ht
    have h1 := congrArg Prod.fst h
    simp only at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [(twistPoint_re_im _).1, (twistPoint_re_im _).2] at hre him
    obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
      (a := twistPhase i t) (b := twistPhase i' t) (by linarith) (by linarith)
    refine ⟨?_, rfl⟩
    have hk' : ((i : ℕ) : ℝ) - (i' : ℕ) = 2 * k :=
      mul_left_cancel₀ Real.pi_ne_zero (by simp only [twistPhase] at hk; linarith)
    have hz : ((i : ℕ) : ℤ) - (i' : ℕ) = 2 * k := by exact_mod_cast hk'
    exact Fin.ext (by omega)
  circle_injective j := j.elim0
  arc_ne_circle i j := j.elim0
  arc_mem_openCylinder i t ht :=
    mem_openCylinder.2 ⟨norm_twistPoint_lt _, by linarith [ht.2], by linarith [ht.1]⟩
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem i := mem_endDiscs.2 ⟨norm_twistPoint_lt _, Or.inr (by norm_num)⟩
  arc_one_mem i := mem_endDiscs.2 ⟨norm_twistPoint_lt _, Or.inl (by norm_num)⟩
  arc_zero_transverse i := by rw [deriv_halfTwist_snd i 0]; norm_num
  arc_one_transverse i := by rw [deriv_halfTwist_snd i 1]; norm_num
  balanced := by
    have h : {p : Fin 2 × Bool | (1 : ℝ) - (bif p.2 then (1 : ℝ) else 0) = 0} =
        (fun i => (i, true)) '' univ := by
      ext ⟨i, b⟩
      cases b <;> simp
    rw [h, ncard_image_of_injective _ fun a b hab => congrArg Prod.fst hab, ncard_univ,
      Nat.card_fin]

/-- The closed braid is the image of the half twist, phase by phase. -/
theorem braidLink_twistPhase (i : Fin 2) (t : ℝ) :
    Diagram.AnnularPresentsSanity.braidLink 0 (twistPhase i t) =
      closureMap (halfTwist.arc i t) := by
  have h : 2 * Real.pi * (1 - t) = -(2 * twistPhase i t) + ((i : ℕ) + 1 : ℕ) * (2 * Real.pi) := by
    simp only [twistPhase]; push_cast; ring
  have hc : Real.cos (2 * Real.pi * (1 - t)) = Real.cos (2 * twistPhase i t) := by
    rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hs : Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * twistPhase i t) := by
    rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  show !₂[Diagram.AnnularPresentsSanity.braidCurve _ 0,
    Diagram.AnnularPresentsSanity.braidCurve _ 1, 1 / 2 + Real.sin _ / 4] = _
  ext a
  fin_cases a <;> simp [halfTwist, closureMap, (twistPoint_re_im _).1, (twistPoint_re_im _).2,
    hc, hs, Diagram.AnnularPresentsSanity.braidCurve,
    Diagram.AnnularPresentsSanity.braidRadius] <;>
    ring_nf <;> simp

/-- Example. The oriented code follows the tangle at a crossing: the closed braid with one
crossing and its clockwise orientation is a diagram of the oriented closure of the half twist
run downwards. -/
theorem isOrientedClosureDiagram_halfTwist :
    halfTwist.IsOrientedClosureDiagram annularBraid kinkOrientation := by
  refine ⟨1, Diagram.AnnularPresentsSanity.braidLink, ⟨halfTwist, ⟨Prod.fst,
    isBoundaryFixingIsotopy_fst, fun _ _ _ => rfl, fun j => j.elim0⟩, ?_,
    fun i t _ k s hks => ?_, fun j => j.elim0⟩, Diagram.AnnularPresentsSanity.isDiagramOf_braid⟩
  · ext p
    simp only [Link.carrier, carrier, iUnion_of_empty, union_empty, mem_iUnion, mem_range,
      mem_image]
    constructor
    · rintro ⟨k, s, rfl⟩
      set u := s / Real.pi
      obtain ⟨i, l, hl⟩ : ∃ (i : Fin 2) (l : ℤ), ⌊u⌋ = 2 * l + (i : ℕ) := by
        rcases Int.even_or_odd ⌊u⌋ with ⟨l, hl⟩ | ⟨l, hl⟩
        · exact ⟨0, l, by simp [hl]; ring⟩
        · exact ⟨1, l, by simp [hl]⟩
      refine ⟨_, ⟨i, Int.fract u, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
      rw [← braidLink_twistPhase, Subsingleton.elim k 0]
      have hs : s = twistPhase i (Int.fract u) + l * (2 * Real.pi) := by
        have hu : u * Real.pi = s := div_mul_cancel₀ _ Real.pi_ne_zero
        have hf : Int.fract u = u - (2 * l + (i : ℕ) : ℤ) := by rw [Int.fract, hl]
        simp only [twistPhase, hf]
        push_cast
        linarith
      rw [hs]
      exact ((Diagram.AnnularPresentsSanity.braidLink.periodic 0).int_mul l _).symm
    · rintro ⟨_, ⟨i, t, -, rfl⟩, rfl⟩
      exact ⟨0, twistPhase i t, braidLink_twistPhase i t⟩
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    have hfun : (closureMap ∘ halfTwist.arc i) = fun u =>
        Diagram.AnnularPresentsSanity.braidLink 0 (Real.pi * u + Real.pi * (i : ℕ)) := by
      funext u
      rw [← mul_add]
      exact (braidLink_twistPhase i u).symm
    rw [hfun] at hks
    obtain ⟨-, l, hl⟩ := Diagram.AnnularPresentsSanity.braidLink.injective hks
    rw [hfun, deriv_comp_mul_left (Real.pi) (fun v =>
        Diagram.AnnularPresentsSanity.braidLink 0 (v + Real.pi * (i : ℕ))) t, deriv_comp_add_const,
      show s = Real.pi * t + Real.pi * (i : ℕ) + (l : ℤ) * (2 * Real.pi) by linarith,
      ← deriv_comp_add_const,
      show (fun u => Diagram.AnnularPresentsSanity.braidLink 0 (u + (l : ℤ) * (2 * Real.pi))) =
        Diagram.AnnularPresentsSanity.braidLink 0 from
          funext ((Diagram.AnnularPresentsSanity.braidLink.periodic 0).int_mul l)]
    exact SameRay.sameRay_pos_smul_right _ Real.pi_pos

/-- The counterclockwise orientation of the closed braid with one crossing. -/
def braidOrientationRev : annularBraid.toPD.Orientation :=
  ⟨outOf fun _ => 3, by decide, by decide, fun i => i.elim0⟩

/-- Example. The orientation of the code must be the induced one: with the other orientation the
same code is no diagram of the oriented closure of the half twist run downwards, although with
one of them it is. -/
theorem not_isOrientedClosureDiagram_halfTwist_rev :
    ¬ halfTwist.IsOrientedClosureDiagram annularBraid braidOrientationRev :=
  FurtherTheory.TangleClosure.not_isOrientedClosureDiagram_of_downward
    (fun i => by simp [halfTwist]) (by decide) fun σ hσ => by
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact ⟨_, rfl, by decide⟩
    rcases List.mem_singleton.1 hσ with rfl
    exact ⟨_, rfl, by decide⟩

/-- If each arc closes up by itself, the link of the closed arcs is an oriented closure. -/
theorem isOrientedClosure_of_closed_arcs {n : ℕ} (T : BalancedTangle n 0)
    (L : Knot.AnnularLinkSanity.SpaceLink n)
    (h : ∀ i t, L i (2 * Real.pi * t) = closureMap (T.arc i t)) : T.IsOrientedClosure L := by
  refine ⟨T, ⟨Prod.fst, isBoundaryFixingIsotopy_fst, fun _ _ _ => rfl, fun j => j.elim0⟩, ?_,
    fun i t _ k s hks => ?_, fun j => j.elim0⟩
  · ext p
    simp only [Link.carrier, carrier, iUnion_of_empty, union_empty, mem_iUnion, mem_range,
      mem_image]
    constructor
    · rintro ⟨i, s, rfl⟩
      refine ⟨_, ⟨i, Int.fract (s / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        rfl⟩, ?_⟩
      rw [← h, show 2 * Real.pi * Int.fract (s / (2 * Real.pi)) =
        s - (⌊s / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by rw [Int.fract]; field_simp]
      exact (L.periodic i).sub_int_mul_eq _
    · rintro ⟨_, ⟨i, t, -, rfl⟩, rfl⟩
      exact ⟨i, 2 * Real.pi * t, h i t⟩
  · have hfun : closureMap ∘ T.arc i = fun u => L i (2 * Real.pi * u) :=
      funext fun u => (h i u).symm
    rw [hfun] at hks
    obtain ⟨rfl, l, hl⟩ := L.injective hks
    rw [hfun, deriv_comp_mul_left, show s = 2 * Real.pi * t + (l : ℤ) * (2 * Real.pi) by linarith,
      ← deriv_comp_add_const, show (fun u => L k (u + (l : ℤ) * (2 * Real.pi))) = L k from
        funext ((L.periodic k).int_mul l)]
    exact SameRay.sameRay_pos_smul_right _ Real.two_pi_pos

/-- Example. The strands may run in opposite directions: the full twist of an upward and a downward
strand closes to two circles that go around the axis in opposite directions and cross twice,
positively. -/
theorem isOrientedClosureDiagram_antiparallelTwist :
    antiparallelTwist.IsOrientedClosureDiagram annularTwist twistOrientation :=
  ⟨2, twistLink, isOrientedClosure_of_closed_arcs _ _ twistLink_two_pi_mul, isDiagramOf_twistLink⟩

/-- Property. The ends are glued where they are: an oriented closure passes through the image of
every end of the tangle, as the isotopy does not move them. -/
theorem closureMap_end_mem {n c m : ℕ} (T : BalancedTangle n c)
    (L : Knot.AnnularLinkSanity.SpaceLink m) (h : T.IsOrientedClosure L) (i : Fin n) :
    closureMap (T.arc i 0) ∈ L.carrier ∧ closureMap (T.arc i 1) ∈ L.carrier := by
  obtain ⟨T', ⟨H, ⟨-, -, -, hfix⟩, harc, -⟩, hcar, -, -⟩ := h
  have he : ∀ x ∈ endDiscs, x ∈ cylinder \ openCylinder := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    refine ⟨⟨Metric.ball_subset_closedBall hz, ?_⟩, fun ho => ?_⟩ <;> rcases ht with rfl | rfl
    · simp
    · simp
    · exact lt_irrefl _ ho.2.1
    · exact lt_irrefl _ ho.2.2
  rw [hcar, ← hfix 1 (right_mem_Icc.2 zero_le_one) _ (he _ (T.arc_zero_mem i)),
    ← harc i 0 (left_mem_Icc.2 zero_le_one),
    ← hfix 1 (right_mem_Icc.2 zero_le_one) _ (he _ (T.arc_one_mem i)),
    ← harc i 1 (right_mem_Icc.2 zero_le_one)]
  exact ⟨mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩)),
    mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨i, 1, right_mem_Icc.2 zero_le_one, rfl⟩))⟩

/-- Property. Every upward oriented tangle with matched ends has an oriented closure, with an
oriented diagram on the annulus, whatever its arcs and closed components are. -/
theorem exists_isOrientedClosureDiagram {n c : ℕ} (T : BalancedTangle n c)
    (hT : T.IsUpwardOriented) (hP : T.HasMatchedEnds) :
    ∃ (A : AnnularPD) (o : A.toPD.Orientation), T.IsOrientedClosureDiagram A o :=
  FurtherTheory.TangleClosure.exists_isOrientedClosureDiagram hT hP

/-! ### Two linked circles -/

/-- A vertical circle through the centre of the middle disc and a horizontal one linked with
it, in the open cylinder. -/
def linkedCircles (j : Fin 2) (t : ℝ) : ℂ × ℝ :=
  if j = 0 then (⟨-(Real.cos (2 * Real.pi * t)) / 8, 0⟩, 1 / 2 - Real.sin (2 * Real.pi * t) / 8)
  else (⟨-(1 + Real.cos (2 * Real.pi * t)) / 8, -(Real.sin (2 * Real.pi * t)) / 8⟩, 1 / 2)

/-- The two circles are smooth, of period one, and inside the open cylinder. -/
theorem linkedCircles_spec (j : Fin 2) :
    ContDiff ℝ ∞ (linkedCircles j) ∧ Function.Periodic (linkedCircles j) 1 ∧
      ∀ t, linkedCircles j t ∈ openCylinder := by
  have hmk : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = a + b * Complex.I := Complex.mk_eq_add_mul_I
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · unfold linkedCircles
    have hof : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun u => (f u : ℂ) := fun f hf =>
      Complex.ofRealCLM.contDiff.comp hf
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, if_true, if_false, hmk] <;>
      refine ContDiff.prodMk ((hof _ ?_).add ((hof _ ?_).mul contDiff_const)) ?_ <;> fun_prop
  · have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    fin_cases j <;> simp [linkedCircles, h]
  · have := Real.neg_one_le_cos (2 * Real.pi * t)
    have := Real.cos_le_one (2 * Real.pi * t)
    have := Real.neg_one_le_sin (2 * Real.pi * t)
    have := Real.sin_le_one (2 * Real.pi * t)
    fin_cases j <;> simp only [linkedCircles, mem_openCylinder, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, if_true, if_false]
    · refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, by linarith, by linarith⟩
      show |_| + |(0 : ℝ)| < 1
      rw [abs_zero, add_zero, abs_lt]
      constructor <;> linarith
    · refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, by norm_num, by norm_num⟩
      show |_| + |_| < (1 : ℝ)
      rw [abs_of_nonpos (by linarith : -(1 + Real.cos (2 * Real.pi * t)) / 8 ≤ 0)]
      have : |-(Real.sin (2 * Real.pi * t)) / 8| ≤ 1 / 8 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      linarith

/-- The two circles meet only at a whole period. -/
theorem linkedCircles_injective {j j' : Fin 2} {t t' : ℝ}
    (h : linkedCircles j t = linkedCircles j' t') : j = j' ∧ ∃ k : ℤ, t - t' = k := by
  have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) h
  have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) h
  have h3 := congrArg Prod.snd h
  have key : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t') →
      Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') → ∃ k : ℤ, t - t' = k :=
    fun hc hs => by
    obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs
    exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  have s1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have s2 := Real.sin_sq_add_cos_sq (2 * Real.pi * t')
  fin_cases j <;> fin_cases j' <;> simp [linkedCircles] at h1 h2 h3 ⊢
  · exact key (by linarith) (by linarith)
  · rw [h3] at s1
    rw [show Real.sin (2 * Real.pi * t') = 0 by linarith] at s2
    rcases sq_eq_one_iff.1 (show Real.cos (2 * Real.pi * t) ^ 2 = 1 by linarith) with h4 | h4 <;>
      rcases sq_eq_one_iff.1 (show Real.cos (2 * Real.pi * t') ^ 2 = 1 by linarith) with h5 | h5 <;>
        linarith
  · rw [h2] at s1
    rw [show Real.sin (2 * Real.pi * t') = 0 by linarith] at s2
    rcases sq_eq_one_iff.1 (show Real.cos (2 * Real.pi * t) ^ 2 = 1 by linarith) with h4 | h4 <;>
      rcases sq_eq_one_iff.1 (show Real.cos (2 * Real.pi * t') ^ 2 = 1 by linarith) with h5 | h5 <;>
        linarith
  · exact key (by linarith) (by linarith)

/-- The two circles are immersed. -/
theorem deriv_linkedCircles_ne_zero (j : Fin 2) (t : ℝ) : deriv (linkedCircles j) t ≠ 0 := by
  intro h
  have hd := ((linkedCircles_spec j).1.differentiable (by simp) t).hasDerivAt
  rw [h] at hd
  have hre : HasDerivAt (fun u => (linkedCircles j u).1.re) 0 t := by
    simpa [Function.comp_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd.hasFDerivAt.fst.hasDerivAt
  have him : HasDerivAt (fun u => (linkedCircles j u).1.im) 0 t := by
    simpa [Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd.hasFDerivAt.fst.hasDerivAt
  have ht : HasDerivAt (fun u => (linkedCircles j u).2) 0 t := by
    simpa using hd.hasFDerivAt.snd.hasDerivAt
  have hc := ((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos
  have hs := ((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin
  have s1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  fin_cases j <;> simp [linkedCircles] at hre him ht
  · have e1 := (hc.neg.div_const 8).unique hre
    have e2 := ((hs.div_const 8).const_sub (1 / 2)).unique (by simpa using ht)
    simp [hpi] at e1 e2
    rw [e1, e2] at s1
    norm_num at s1
  · have e1 := ((hc.const_add 1).neg.div_const 8).unique (by simpa using hre)
    have e2 := (hs.neg.div_const 8).unique (by simpa using him)
    simp [hpi] at e1 e2
    rw [e1, e2] at s1
    norm_num at s1

/-- The tangle of two linked circles. -/
def linkedTangle : BalancedTangle 0 2 where
  arc i := i.elim0
  circle := linkedCircles
  arc_contDiff i := i.elim0
  circle_contDiff j := (linkedCircles_spec j).1
  circle_periodic j := (linkedCircles_spec j).2.1
  arc_deriv_ne_zero i := i.elim0
  circle_deriv_ne_zero := deriv_linkedCircles_ne_zero
  arc_injective i := i.elim0
  circle_injective j j' t ht t' ht' h := by
    obtain ⟨rfl, k, hk⟩ := linkedCircles_injective h
    have h1 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have h2 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
    have a : k < 1 := by exact_mod_cast h1
    have b : -1 < k := by exact_mod_cast h2
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨rfl, by simpa [sub_eq_zero] using hk⟩
  arc_ne_circle i := i.elim0
  arc_mem_openCylinder i := i.elim0
  circle_mem_openCylinder j := (linkedCircles_spec j).2.2
  arc_zero_mem i := i.elim0
  arc_one_mem i := i.elim0
  arc_zero_transverse i := i.elim0
  arc_one_transverse i := i.elim0
  balanced := by rw [eq_empty_of_isEmpty {p : Fin 0 × Bool | _}, ncard_empty]

/-- The two circles after the gluing, with period `2π`, the second one run backwards. -/
def linkedReversed (j : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  closureMap (linkedCircles j (if j = 0 then (2 * Real.pi)⁻¹ * s else (2 * Real.pi)⁻¹ * -s))

/-- The two circles after the gluing with the second one reversed, as a link. -/
def linkedReversedLink : Knot.AnnularLinkSanity.SpaceLink 2 :=
  Link.ofContDiff linkedReversed
    (fun j => by
      refine contDiff_closureMap.comp ((linkedCircles_spec j).1.comp ?_)
      fin_cases j <;> simp <;> fun_prop)
    (fun j s => congrArg closureMap (by
      have h : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, if_true, if_false]
      · rw [mul_add, h, (linkedCircles_spec 0).2.1 _]
      · rw [neg_add, mul_add, mul_neg _ (2 * Real.pi), h, ← sub_eq_add_neg,
          (linkedCircles_spec 1).2.1.sub_eq]))
    (fun j s => by
      refine deriv_closureMap_comp_ne_zero
        (e := fun s => linkedCircles j
          (if j = 0 then (2 * Real.pi)⁻¹ * s else (2 * Real.pi)⁻¹ * -s))
        (((linkedCircles_spec j).1.comp ?_).differentiable (by simp) s)
        (mem_ball_zero_iff.1 ((linkedCircles_spec j).2.2 _).1) ?_
      · fin_cases j <;> simp <;> fun_prop
      · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, if_true, if_false]
        · rw [deriv_comp_mul_left]
          exact smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') (deriv_linkedCircles_ne_zero 0 _)
        · simp only [mul_neg, ← neg_mul]
          rw [deriv_comp_mul_left]
          exact smul_ne_zero (neg_ne_zero.2 (inv_ne_zero Real.two_pi_pos.ne'))
            (deriv_linkedCircles_ne_zero 1 _))
    (fun i j s t h => by
      have h' := eq_of_closureMap_eq (mem_ball_zero_iff.1 ((linkedCircles_spec i).2.2 _).1)
        (mem_ball_zero_iff.1 ((linkedCircles_spec j).2.2 _).1)
        (Ioo_subset_Ico_self ((linkedCircles_spec i).2.2 _).2)
        (Ioo_subset_Ico_self ((linkedCircles_spec j).2.2 _).2) h
      obtain ⟨rfl, k, hk⟩ := linkedCircles_injective h'
      refine ⟨rfl, ?_⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, if_true, if_false] at hk
      · exact ⟨k, by field_simp at hk; linarith⟩
      · exact ⟨-k, by field_simp at hk; push_cast; linarith⟩)

/-- The closure of the circle `0` becomes a round circle as the angle is straightened. -/
def linkedStraighten (u s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-((1 - u) * ((3 / 2 - Real.cos s / 16) * Real.cos (Real.pi / 4 * Real.sin s)) +
      u * (3 / 2 - Real.cos s / 16)),
    (1 - u) * ((3 / 2 - Real.cos s / 16) * Real.sin (Real.pi / 4 * Real.sin s)) +
      u * (Real.sin s / 16), 1 / 2]

/-- The linking of the two circles after the gluing is that of the Hopf link. -/
theorem linkingIntegral_linkedTangle :
    Knot.linkingIntegral (FloerLinks.GrigsbyNi.closedCircle linkedTangle.circle 0)
      (FloerLinks.GrigsbyNi.closedCircle linkedTangle.circle 1) = -(4 * Real.pi) := by
  have hπ : ∀ s : ℝ, 2 * Real.pi * ((2 * Real.pi)⁻¹ * s) = s :=
    fun s => mul_inv_cancel_left₀ Real.two_pi_pos.ne' s
  set V : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => !₂[-(3 / 2) + (1 + Real.cos t) / 16, 0, 1 / 2 + Real.sin t / 16] with hV
  have h0 : FloerLinks.GrigsbyNi.closedCircle linkedTangle.circle 0 = linkedStraighten 0 := by
    funext s
    have hh : 2 * Real.pi * (1 / 2 - Real.sin s / 8) = Real.pi - Real.pi / 4 * Real.sin s := by
      ring
    simp only [FloerLinks.GrigsbyNi.closedCircle, linkedTangle, linkedCircles, hπ, if_true]
    ext a
    fin_cases a <;> simp [linkedStraighten, closureMap] <;>
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] <;>
      simp only [hh, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring
  have h1 : FloerLinks.GrigsbyNi.closedCircle linkedTangle.circle 1 = V := by
    funext s
    simp only [FloerLinks.GrigsbyNi.closedCircle, linkedTangle, linkedCircles, hπ, one_ne_zero,
      if_false]
    ext a
    fin_cases a <;> simp [hV, closureMap, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring] <;>
      ring
  have hne : ∀ u s t, linkedStraighten (Real.smoothTransition u) s ≠ V t := by
    intro u s t h
    set w := Real.smoothTransition u
    have hw0 : 0 ≤ w := Real.smoothTransition.nonneg u
    have hw1 : w ≤ 1 := Real.smoothTransition.le_one u
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [linkedStraighten, hV] at e0 e1 e2
    have hc1 := Real.cos_le_one s
    have hc2 := Real.neg_one_le_cos s
    have hR : 0 < 3 / 2 - Real.cos s / 16 := by linarith
    have hpi := Real.pi_pos
    have hsin : Real.sin s = 0 := by
      rcases lt_trichotomy (Real.sin s) 0 with hs | hs | hs
      · have hneg : Real.sin (Real.pi / 4 * Real.sin s) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith [Real.neg_one_le_sin s])
        rcases hw0.eq_or_lt with hw | hw
        · rw [← hw] at e1; nlinarith
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw1)
            (mul_nonpos_of_nonneg_of_nonpos hR.le hneg.le), mul_neg_of_pos_of_neg hw hs]
      · exact hs
      · have hpos : 0 < Real.sin (Real.pi / 4 * Real.sin s) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.sin_le_one s])
        rcases hw0.eq_or_lt with hw | hw
        · rw [← hw] at e1; nlinarith
        · nlinarith [mul_nonneg (sub_nonneg.2 hw1) (mul_nonneg hR.le hpos.le), mul_pos hw hs]
    rw [hsin, mul_zero, Real.cos_zero] at e0
    have s1 := Real.sin_sq_add_cos_sq s
    have s2 := Real.sin_sq_add_cos_sq t
    rw [hsin] at s1
    rw [e2] at s2
    rcases sq_eq_one_iff.1 (show Real.cos s ^ 2 = 1 by linarith) with h4 | h4 <;>
      rcases sq_eq_one_iff.1 (show Real.cos t ^ 2 = 1 by linarith) with h5 | h5 <;>
        rw [h4, h5] at e0 <;> linarith
  have hsmooth : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      linkedStraighten (Real.smoothTransition p.1) p.2 := by
    have hφ : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    rw [contDiff_euclidean]
    intro a
    fin_cases a <;> simp [linkedStraighten] <;> fun_prop
  have hVc : ContDiff ℝ 2 V := by
    rw [contDiff_euclidean]
    intro a
    fin_cases a <;> simp [hV] <;> fun_prop
  have hfam := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u => linkedStraighten (Real.smoothTransition u)) (g₂ := fun _ => V) hsmooth
    (hVc.comp contDiff_snd) (fun u s => by simp [linkedStraighten])
    (fun u s => by simp [hV]) hne 0 1
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at hfam
  rw [h0, h1, hfam, ← Knot.linkingIntegral_hopfCurve (show (0 : Fin 2) ≠ 1 by decide)]
  unfold Knot.linkingIntegral
  rw [← GaussLinking.gaussLinking_const_smul (k := 1 / 16) (by norm_num) (2 * Real.pi)
      (fun s => coords3 (hopfCurve 0 s)),
    ← GaussLinking.gaussLinking_add_const (2 * Real.pi) (fun s => (1 / 16 : ℝ) • coords3 _) _
      (-(3 / 2), 0, 1 / 2)]
  congr 1 <;> funext s <;> simp [coords3_apply, linkedStraighten, hV, hopfCurve] <;> ring_nf <;>
    simp

/-- The two linked circles as closed curves of space, the cylinder having the coordinates `x`, `y`
and `t`. -/
def linkedInSpace (j : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(linkedTangle.circle j ((2 * Real.pi)⁻¹ * s)).1.re,
    (linkedTangle.circle j ((2 * Real.pi)⁻¹ * s)).1.im,
    (linkedTangle.circle j ((2 * Real.pi)⁻¹ * s)).2]

/-- The two circles are a Hopf link in the cylinder. -/
theorem linkingIntegral_linkedInSpace :
    Knot.linkingIntegral (linkedInSpace 0) (linkedInSpace 1) = -(4 * Real.pi) := by
  let e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (-v.1, -v.2.2, -v.2.1)
  have he : ∀ j s, HasDerivAt (fun s => e (coords3 (hopfCurve j s)))
      (e (deriv (fun s => coords3 (hopfCurve j s)) s)) s := fun j s => by
    have h := ((coords3.contDiff.comp (contDiff_hopfCurve j)).differentiable (by simp) s).hasDerivAt
    exact (GaussLinking.hasDerivAt_c1 h).neg.prodMk
      ((GaussLinking.hasDerivAt_c3 h).neg.prodMk (GaussLinking.hasDerivAt_c2 h).neg)
  have hc : ∀ j, (fun s => coords3 (linkedInSpace j s)) =
      fun s => (1 / 8 : ℝ) • e (coords3 (hopfCurve j s)) + (0, 0, 1 / 2) := fun j => by
    funext s
    fin_cases j <;>
      simp [coords3_apply, linkedInSpace, linkedTangle, linkedCircles, hopfCurve, e] <;> ring_nf <;>
      simp
  rw [← Knot.linkingIntegral_hopfCurve (show (0 : Fin 2) ≠ 1 by decide)]
  unfold Knot.linkingIntegral
  rw [hc, hc, GaussLinking.gaussLinking_add_const,
    GaussLinking.gaussLinking_const_smul (by norm_num)]
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
  simp only [(he 0 s).deriv, (he 1 t).deriv]
  simp only [e, GaussLinking.gaussIntegrand, GaussLinking.det3, GaussLinking.dot3, Prod.fst_sub,
    Prod.snd_sub]
  congr 1 <;> ring_nf

/-- Property. The closure keeps the handedness of space: in every oriented closure two linked
circles have the linking number `-1` that they have in the cylinder. -/
theorem linkingIntegral_of_isOrientedClosure_linkedTangle (L : Knot.AnnularLinkSanity.SpaceLink 2)
    (h : linkedTangle.IsOrientedClosure L) :
    Knot.linkingIntegral (L 0) (L 1) = -(4 * Real.pi) ∧
      Knot.linkingIntegral (linkedInSpace 0) (linkedInSpace 1) = -(4 * Real.pi) :=
  ⟨(FurtherTheory.TangleClosure.linkingIntegral_eq_of_isOrientedClosure h).trans
    linkingIntegral_linkedTangle, linkingIntegral_linkedInSpace⟩

/-- Example. The closed components keep their directions: with one of two linked circles
reversed the image is still a closure, but no oriented closure, as the linking changes sign. -/
theorem isClosure_and_not_isOrientedClosure_linked :
    linkedTangle.IsClosure linkedReversedLink ∧
      ¬ linkedTangle.IsOrientedClosure linkedReversedLink := by
  refine ⟨⟨linkedTangle, isotopicRelBoundary_refl _, ?_⟩, fun h => ?_⟩
  · ext p
    simp only [Link.carrier, carrier, iUnion_of_empty, empty_union, mem_iUnion, mem_range,
      mem_image]
    constructor
    · rintro ⟨j, s, rfl⟩
      exact ⟨_, ⟨j, _, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, t, rfl⟩, rfl⟩
      refine ⟨j, if j = 0 then 2 * Real.pi * t else -(2 * Real.pi * t), ?_⟩
      show linkedReversed j _ = _
      fin_cases j <;> simp [linkedReversed, linkedTangle] <;>
        congr 2 <;> field_simp
  · have hlk := FurtherTheory.TangleClosure.linkingIntegral_eq_of_isOrientedClosure h
    have e0 : (linkedReversedLink 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
        FloerLinks.GrigsbyNi.closedCircle linkedTangle.circle 0 := rfl
    have e1 : (linkedReversedLink 1 : ℝ → EuclideanSpace ℝ (Fin 3)) =
        fun s => FloerLinks.GrigsbyNi.closedCircle linkedTangle.circle 1 (-s) := rfl
    rw [e0, e1, Knot.linkingIntegral_comp_neg_right _
      (FurtherTheory.TangleClosure.periodic_closedCircle linkedTangle 1),
      linkingIntegral_linkedTangle] at hlk
    linarith [Real.pi_pos]

/-! ### The gradings -/

/-- Property. The parts of the homology of an oriented tangle are independent and together make up
the summand of annular degree `n`: forgetting the two gradings gives that summand back. -/
theorem iSup_tangleSKhPiece (R : Type) [CommRing R] {n c : ℕ} (T : BalancedTangle n c)
    {A : AnnularPD} {o : A.toPD.Orientation} (hA : T.IsOrientedClosureDiagram A o) :
    (⨆ p : ℤ × ℤ, tangleSKhPiece R T hA p.1 p.2) = tangleSKh R n A ∧
      iSupIndep fun p : ℤ × ℤ => tangleSKhPiece R T hA p.1 p.2 := by
  refine ⟨?_, (isInternal_trigraded R A o).submodule_iSupIndep.comp
    (f := fun p : ℤ × ℤ => (p.1, p.2, (n : ℤ))) fun p q h => ?_⟩
  · rw [tangleSKh_eq_iSup_skhPiece R n A o, iSup_prod]
    rfl
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1

/-- Property. The choices are no part of the answer: all diagrams of all oriented closures of the
tangle give isomorphic parts, degree by degree. -/
theorem nonempty_tangleSKhPiece_linearEquiv (R : Type) [CommRing R] {n c : ℕ}
    (T : BalancedTangle n c) {A A' : AnnularPD} {o : A.toPD.Orientation}
    {o' : A'.toPD.Orientation} (hA : T.IsOrientedClosureDiagram A o)
    (hA' : T.IsOrientedClosureDiagram A' o') (i j : ℤ) :
    Nonempty (tangleSKhPiece R T hA i j ≃ₗ[R] tangleSKhPiece R T hA' i j) := by
  obtain ⟨m, L, hL, hLA⟩ := hA
  obtain ⟨m', L', hL', hLA'⟩ := hA'
  obtain rfl := card_eq_of_isOrientedClosure hL hL'
  obtain ⟨e, he⟩ := exists_linearEquiv_map_skhPiece_of_planarEquiv (isAnnularWeight_arcSign A)
    (isAnnularWeight_arcSign A') o o'
    (planarEquiv_of_annularIsotopic (R := R) (annularIsotopic_of_isOrientedClosure hL hL') hLA hLA')
  exact nonempty_skhPiece_linearEquiv e he i j n

/-- Values. A vertical strand has its class in homological degree `0` and quantum degree `1`, the
one of the label `v₊`, and none in quantum degree `-1` or with the two degrees exchanged. -/
theorem tangleSKhPiece_strandOver (a : ℂ) (ha : ‖a‖ < 1) :
    tangleSKhPiece ℤ (strandOver a ha) (isOrientedClosureDiagram_strandOver a ha) 0 1 ≠ ⊥ ∧
      tangleSKhPiece ℤ (strandOver a ha) (isOrientedClosureDiagram_strandOver a ha) 0 (-1) = ⊥ ∧
      tangleSKhPiece ℤ (strandOver a ha) (isOrientedClosureDiagram_strandOver a ha) 1 0 = ⊥ :=
  ⟨(skhPiece_core true).1, skhPiece_eq_bot ℤ _ _ _ _ _ (by decide),
    skhPiece_eq_bot ℤ _ _ _ _ _ (by decide)⟩

/-- Values. The positive crossing of the half twist shifts the quantum degree: its class lies in
degree `(0, 3)`, not in `(0, 2)` or `(1, 3)`. -/
theorem tangleSKhPiece_halfTwist :
    tangleSKhPiece ℤ halfTwist isOrientedClosureDiagram_halfTwist 0 3 ≠ ⊥ ∧
      tangleSKhPiece ℤ halfTwist isOrientedClosureDiagram_halfTwist 0 2 = ⊥ ∧
      tangleSKhPiece ℤ halfTwist isOrientedClosureDiagram_halfTwist 1 3 = ⊥ :=
  ⟨skhPiece_braid.1, skhPiece_eq_bot ℤ _ _ _ _ _ (by decide), skhPiece_braid.2.2.2.2⟩

/-- Values. Both gradings are counted with the orientation of the tangle: as one strand of the full
twist runs downwards, both crossings are positive, and the class lies in degree `(2, 6)`, not in
`(0, 0)`, `(-2, 6)` or `(6, 2)`. -/
theorem tangleSKhPiece_antiparallelTwist :
    tangleSKhPiece ℤ antiparallelTwist isOrientedClosureDiagram_antiparallelTwist 2 6 ≠ ⊥ ∧
      tangleSKhPiece ℤ antiparallelTwist isOrientedClosureDiagram_antiparallelTwist 0 0 = ⊥ ∧
      tangleSKhPiece ℤ antiparallelTwist isOrientedClosureDiagram_antiparallelTwist (-2) 6 = ⊥ ∧
      tangleSKhPiece ℤ antiparallelTwist isOrientedClosureDiagram_antiparallelTwist 6 2 = ⊥ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let g : EnhancedState annularTwist.toPD := ⟨fun _ => true, fun _ => false⟩
    refine skhPiece_ne_bot _ _ _ _ _ (Pi.single g 1) ?_ ?_ g ?_ ?_
    · funext y
      rw [annularDifferential, kComponent_single]
      revert y
      decide +kernel
    all_goals
      try simp only [Pi.single_apply]
      decide +kernel
  all_goals exact skhPiece_eq_bot ℤ _ _ _ _ _ (by decide +kernel)

/-- Example. Over the field with two elements the parts of a vertical strand add up to one
dimension. -/
theorem finrank_iSup_tangleSKhPiece_strandOver (a : ℂ) (ha : ‖a‖ < 1) :
    Module.finrank (ZMod 2) ↥(⨆ p : ℤ × ℤ, tangleSKhPiece (ZMod 2) (strandOver a ha)
      (isOrientedClosureDiagram_strandOver a ha) p.1 p.2) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [(iSup_tangleSKhPiece (ZMod 2) (strandOver a ha) _).1]
  exact (finrank_tangleSKh_braids (ZMod 2)).1

end

end TangleHomologySanity

end KhovanovB
