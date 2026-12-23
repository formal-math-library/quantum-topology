/-
Caps in the plane of the centres with one maximum, carried onto expressions.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Carry
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.RightArc
import Canon.ModifiedTrace

/-!
# Planar caps

An arc in the plane of the centres, framed across the plane, which goes up from the point of
colour `(B, +)` at the left of the bottom face, has one maximum and comes down to the point
`(B, -)` at the right, is carried by a diffeomorphism supported in the cube onto the drawing of an
expression whose value is the evaluation of `B` on the side that the twist gives.

## Main definitions

* `FieldTheoryResults.DGGPR.IsCapProfile`: the coordinates of such an arc in the plane.
* `FieldTheoryResults.DGGPR.capFigure`: its figure.

## Main results

* `FieldTheoryResults.DGGPR.exists_capExpression`.
-/

open scoped ContDiff Manifold Topology
open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB.RibbonCat Autonomous
  Autonomous.WordCat

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- The two coordinates in the plane of the centres of a cap with one maximum, which rests at
`1 / 4` and `3 / 4` near its ends. -/
structure IsCapProfile (y z : ℝ → ℝ) : Prop where
  contDiff_side : ContDiff ℝ ∞ y
  contDiff_height : ContDiff ℝ ∞ z
  height_zero : z 0 = 0
  height_one : z 1 = 0
  side_zero : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, y s = 1 / 4
  side_one : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 1, y s = 3 / 4
  mem : ∀ s ∈ Ioo (0 : ℝ) 1, y s ∈ Ioo (0 : ℝ) 1 ∧ z s ∈ Ioo (0 : ℝ) 1
  injOn : InjOn (fun s => (y s, z s)) (Icc 0 1)
  deriv_height_ne : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 → deriv z s ≠ 0
  deriv_height_half : deriv z (1 / 2) = 0
  concave_half : iteratedDeriv 2 z (1 / 2) < 0
  deriv_side_half : 0 < deriv y (1 / 2)

namespace IsCapProfile

variable {y z : ℝ → ℝ} (h : IsCapProfile y z)
include h

theorem side_at_zero : y 0 = 1 / 4 :=
  h.side_zero.self_of_nhdsWithin ⟨le_rfl, zero_le_one⟩

theorem side_at_one : y 1 = 3 / 4 :=
  h.side_one.self_of_nhdsWithin ⟨zero_le_one, le_rfl⟩

/-- The maximum is the only point at its height. -/
theorem eq_half_of_height_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (e : z s = z (1 / 2)) :
    s = 1 / 2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero h' h.contDiff_height.continuous.continuousOn e
    exact h.deriv_height_ne c ⟨by linarith [hs.1, hc.1], by linarith [hc.2]⟩
      (by linarith [hc.2]) hc0
  · obtain ⟨c, hc, hc0⟩ :=
      exists_deriv_eq_zero h' h.contDiff_height.continuous.continuousOn e.symm
    exact h.deriv_height_ne c ⟨by linarith [hc.1], by linarith [hs.2, hc.2]⟩
      (by linarith [hc.1]) hc0

/-- The velocity of the arc. -/
theorem hasDerivAt_strand (s : ℝ) :
    HasDerivAt (fun s => ((1 / 2 : ℝ), y s, z s)) (0, deriv y s, deriv z s) s :=
  (hasDerivAt_const s (1 / 2 : ℝ)).prodMk
    (((h.contDiff_side.differentiable (by simp) s).hasDerivAt).prodMk
      (h.contDiff_height.differentiable (by simp) s).hasDerivAt)

end IsCapProfile

variable {C : Type u} [Category.{v} C]

/-- The figure of the arc `(1 / 2, y, z)` of colour `B`, directed along its parameter and framed
across the plane. -/
def capFigure (y z : ℝ → ℝ) (B : C) : Figure C :=
  ({w | ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    w = (((1 / 2 : ℝ), y s, z s), a • ((0 : ℝ), deriv y s, deriv z s),
      b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), deriv y s, deriv z s), B)}, ∅)

variable [MonoidalCategory C] [RightRigidCategory C] {y z : ℝ → ℝ}

/-- The row under the cap. -/
abbrev capRow (B : C) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (B, true)).tensor (FreeMonoidalCategory.of (B, false))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_pts_capRow (B : C) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (RibbonDiagramB.boundary (capRow B)).pts ↔
      a = (((1 / 2 : ℝ), 1 / 4), ((1 : ℝ), 0), B, true) ∨
        a = (((1 / 2 : ℝ), 3 / 4), ((1 : ℝ), 0), B, false) := by
  simp only [RibbonDiagramB.boundary]
  rw [Boundary.mem_tensor_pts_iff]
  simp [RibbonDiagramB.point]
  norm_num

/-- The diagram of a cap profile. -/
def planarCap (h : IsCapProfile y z) (B : C) :
    Diagram (RibbonDiagramB.boundary (capRow B))
      (RibbonDiagramB.boundary (C := C) FreeMonoidalCategory.unit) where
  graph := strands 1 fun _ => true
  colouring := { ribbon := fun _ => B, coupon := fun c => c.elim0 }
  strand := fun _ s => ((1 / 2 : ℝ), y s, z s)
  framing := fun _ _ => (1, 0, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top
    · simp only [Bool.false_eq_true, if_false] at ha
      rcases (mem_pts_capRow B).1 ha with rfl | rfl
      · exact ⟨((0 : Fin 1), false), strands_isFree _ _ _,
          by simp [level, h.side_at_zero, h.height_zero]⟩
      · exact ⟨((0 : Fin 1), true), strands_isFree _ _ _,
          by simp [level, h.side_at_one, h.height_one]⟩
    · exact absurd ha (Set.notMem_empty a)
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ =>
    contDiff_const.prodMk (h.contDiff_side.prodMk h.contDiff_height)
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro r s hs
    rw [(h.hasDerivAt_strand s).deriv]
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    have hb : b = 0 := by simpa using congrArg Prod.fst e
    subst hb
    simp only [zero_smul, add_zero, Prod.smul_mk, smul_eq_mul, mul_zero] at e
    refine ⟨?_, rfl⟩
    by_cases hh : s = 1 / 2
    · subst hh
      exact (mul_eq_zero.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e)).resolve_right
        h.deriv_side_half.ne'
    · exact (mul_eq_zero.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e)).resolve_right
        (h.deriv_height_ne s hs hh)
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r hr => by cases hr
  strand_injective := by
    intro r r' s s' hs hs' e
    exact ⟨Subsingleton.elim (α := Fin 1) r r', Or.inl (h.injOn hs hs' (congrArg Prod.snd e))⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s hs hfree
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    obtain ⟨hy, hz⟩ := h.mem s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
    exact ⟨⟨⟨by norm_num, by norm_num⟩, hy⟩, hz⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    cases e
    · refine ⟨false, (((1 / 2 : ℝ), 1 / 4), ((1 : ℝ), 0), B, true),
        (mem_pts_capRow B).2 (Or.inl rfl), rfl, rfl, ?_, rfl, ?_⟩
      · simp [level, h.side_at_zero, h.height_zero]
      · filter_upwards [h.side_zero] with s hs using ⟨rfl, hs, rfl⟩
    · refine ⟨false, (((1 / 2 : ℝ), 3 / 4), ((1 : ℝ), 0), B, false),
        (mem_pts_capRow B).2 (Or.inr rfl), rfl, rfl, ?_, rfl, ?_⟩
      · simp [level, h.side_at_one, h.height_one]
      · filter_upwards [h.side_one] with s hs using ⟨rfl, hs, rfl⟩

theorem figure_planarCap (h : IsCapProfile y z) (B : C) :
    (planarCap h B).figure = capFigure y z B := by
  refine Prod.ext ?_ (Set.eq_empty_of_forall_notMem fun w hw => ?_)
  · ext w
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨s, hs, a, ha, b, hb, c, by
        show (_, _, _, _) = _
        simp only [planarCap]
        rw [(h.hasDerivAt_strand s).deriv]
        simp [strands, outward]⟩
    · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨(0 : Fin 1), s, hs, a, ha, b, hb, c,
        by
          simp only [planarCap]
          rw [(h.hasDerivAt_strand s).deriv]
          simp [strands, outward]⟩
  · obtain ⟨c, -⟩ := hw
    exact c.elim0

/-- The cap lies in the plane of the centres. -/
theorem inCentrePlane_planarCap (h : IsCapProfile y z) (B : C) :
    (planarCap h B).InCentrePlane :=
  fun _ _ _ => ⟨rfl, one_pos⟩

/-- **The word of the cap**: one maximum, passed from right to left. -/
theorem isMorseWord_planarCap (h : IsCapProfile y z) (B : C)
    (h0 : (planarCap h B).graph.coupons = 0)
    (hA : (RibbonDiagramB.boundary (capRow B)).IsCentred)
    (hB : (RibbonDiagramB.boundary (C := C) FreeMonoidalCategory.unit).IsCentred) :
    ((planarCap h B).tangle h0 hA hB).toTangleB.IsMorseWord
      [⟨[], Gen.cap (S := sig) false, []⟩] := by
  set D := planarCap h B
  set T := (D.tangle h0 hA hB).toTangleB with hT
  have hann : ∀ r, D.graph.annular r = false := fun _ => rfl
  have harc : ∀ i, T.arc i = fun t => (y (1 - t), (0 : ℝ), z (1 - t)) := fun i => funext fun t => by
    show toBox ((1 / 2 : ℝ), y (1 - t), z (1 - t)) = _
    simp [toBox]
  have hvel : ∀ i t, deriv (T.arc i) t = (-deriv y (1 - t), (0 : ℝ), -deriv z (1 - t)) :=
      fun i t => by
    rw [harc i]
    refine (((h.contDiff_side.differentiable (by simp) (1 - t)).hasDerivAt.comp_const_sub 1 t
      ).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
        ((h.contDiff_height.differentiable (by simp) (1 - t)).hasDerivAt.comp_const_sub 1 t))
      ).deriv.trans ?_
    simp
  have hjets : ∀ j ∈ T.jets, ∃ s ∈ Icc (0 : ℝ) 1,
      j = ((y s, (0 : ℝ), z s), (-deriv y s, (0 : ℝ), -deriv z s)) := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [hvel i, harc i]⟩
    · exact (Diagram.InCentrePlane.isEmpty_circles (D := D) hann).elim k
  obtain ⟨i⟩ : Nonempty (Fin D.graph.numArcs) :=
    ⟨D.graph.arcEquiv.symm ⟨⟨0, Nat.one_pos⟩, rfl⟩⟩
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  obtain ⟨hy, hz⟩ := h.mem (1 / 2) ⟨by norm_num, by norm_num⟩
  refine TangleB.isMorseWord_singleton T (x := y (1 / 2)) (z₀ := z (1 / 2)) hy hz ?_ ?_ ?_
  · refine ⟨Sum.inl i, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, fun j hj hq => ?_⟩
    · show TangleB.proj (T.arc i (1 / 2)) = _
      rw [harc i]
      simp only [TangleB.proj, hhalf]
    · show (deriv (T.arc i) (1 / 2)).2.2 = 0
      rw [hvel i, hhalf, h.deriv_height_half, neg_zero]
    · show if true = true then iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) (1 / 2) < 0
        else 0 < iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) (1 / 2)
      rw [if_pos rfl, harc i, iteratedDeriv_comp_const_sub]
      simp only [hhalf, even_two.neg_one_pow, one_smul]
      exact h.concave_half
    · show (deriv (T.arc i) (1 / 2)).1 ≠ 0
      rw [hvel i, hhalf]
      exact neg_ne_zero.2 h.deriv_side_half.ne'
    · show false = true ↔ 0 < (deriv (T.arc i) (1 / 2)).1
      rw [hvel i, hhalf]
      simpa using h.deriv_side_half.le
    · obtain ⟨s, hs, rfl⟩ := hjets j hj
      show (y s, (0 : ℝ), z s) = T.arc i (1 / 2)
      rw [harc i, h.eq_half_of_height_eq hs (congrArg Prod.snd hq)]
      simp only [hhalf]
  · intro j hj hjz
    obtain ⟨s, hs, rfl⟩ := hjets j hj
    exact congrArg y (h.eq_half_of_height_eq hs hjz)
  · intro j hj hjz
    obtain ⟨s, hs, rfl⟩ := hjets j hj
    refine ⟨neg_ne_zero.2 (h.deriv_height_ne s hs fun e => hjz (by rw [e])),
      fun j' hj' hp => ?_⟩
    obtain ⟨s', hs', rfl⟩ := hjets j' hj'
    exact TangleB.eq_of_proj_eq_of_depth_eq hp rfl

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of the cap.** -/
theorem presentedVal_planarCap (h : IsCapProfile y z) (hθ : TensorCat.IsRibbon θ) (B : C) :
    (planarCap h B).presentedVal hθ (RibbonDiagramB.isCentred_boundary _)
        (RibbonDiagramB.isCentred_boundary _) =
      (RibbonDiagramB.rowEval _).hom ≫ ModifiedTrace.twistedEvaluation θ B ≫
        (RibbonDiagramB.rowEval _).inv := by
  have hann : ∀ r, (planarCap h B).graph.annular r = false := fun _ => rfl
  have h0 : (planarCap h B).graph.coupons = 0 := rfl
  have hA := RibbonDiagramB.isCentred_boundary (capRow B)
  have hB := RibbonDiagramB.isCentred_boundary (C := C) FreeMonoidalCategory.unit
  refine Eq.trans ?_ (BordismPresentation.ModularFunctor.presentedVal_rightArc hθ B)
  rw [Diagram.presentedVal_centreArc false false B _ _ rfl
      (BordismPresentation.ModularFunctor.pts_rightArc B) hθ, if_neg Bool.false_ne_true,
    Diagram.presentedVal_eq_val hθ hA hB hann, Diagram.val_eq_freeVal hθ h0 hA hB]
  exact (inCentrePlane_planarCap h B).freeVal_eq_cval_genClass hθ h0 hA hB hann
    (isMorseWord_planarCap h B h0 hA hB)

/-- **A planar cap is carried onto an expression** whose value is the twisted evaluation. -/
theorem exists_capExpression (h : IsCapProfile y z) (hθ : TensorCat.IsRibbon θ) (B : C) :
    ∃ D : RibbonDiagramB C (capRow B) FreeMonoidalCategory.unit,
      RibbonDiagramB.eval θ D = ModifiedTrace.twistedEvaluation θ B ∧
      ∃ (Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
        (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ openCube ∧ (∀ x ∉ K, Θ x = x) ∧
          (∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
            (fderiv ℝ Θ x (0, 0, 1))) ∧
          D.figure = (capFigure y z B).map Θ := by
  obtain ⟨D, -, hD, Θ, K, hK, hKo, hfix, hdet, hfig⟩ :=
    BordismPresentation.ModularFunctor.exists_drawn_carry hθ (planarCap h B) rfl
  refine ⟨D, ?_, Θ, K, hK, hKo, hfix, hdet, figure_planarCap h B ▸ hfig⟩
  rw [presentedVal_planarCap h hθ] at hD
  exact ((cancel_mono _).1 ((cancel_epi _).1 hD)).symm

end FieldTheoryResults.DGGPR

end
