import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Bridge.Proofs.Knot.Movie.DrawnCrossings
import Canon.Bridge.Proofs.Knot.Movie.StillDirection

/-!
# Crossings where a cobordism between frames rests

Where a cobordism between two frames rests over a place of the plane at which both draw a
crossing, the two crossings have the same strands above and below, running the same way, so they
have the same sign, and two of their darts leave in the same direction exactly when they are the
same slot.

## Main results

* `Knot.Frame.RestsOver`: a cobordism from a frame rests over a place of the plane.
* `Knot.Frame.RestsOver.isPositiveAt_eq`, `Knot.Frame.RestsOver.sameRay_dartDir_iff`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter Diagram

namespace Knot.Frame

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}

/-- The cobordism keeps, from time `0` to time `1`, the points of the first link over the places
near `p`. -/
def RestsOver (E : LinkCobordism F.link G.link) (p : ℝ × ℝ) : Prop :=
  ∀ᶠ q in 𝓝 p, ∀ y : EuclideanSpace ℝ (Fin 3), (y 0, y 1) = q →
    ∀ t ∈ Icc (0 : ℝ) 1, (y, t) ∈ E.carrier ↔ y ∈ F.link.carrier

variable {E : LinkCobordism F.link G.link} {k : Fin X.1.numCrossings} {k' : Fin Y.1.numCrossings}

/-- The velocities of the strands of two crossings at one place where the cobordism rests point
the same way, upper with upper and lower with lower. -/
theorem RestsOver.sameRay_deriv_shadow (hk : G.toDrawing.crossingPoint k' =
      F.toDrawing.crossingPoint k) (h : RestsOver E (F.toDrawing.crossingPoint k)) (b : Bool) :
    SameRay ℝ (deriv (F.link.toPeriodOne.shadow (F.toDrawing.strand (k, b)).1)
        (F.toDrawing.strand (k, b)).2)
      (deriv (G.link.toPeriodOne.shadow (G.toDrawing.strand (k', b)).1)
        (G.toDrawing.strand (k', b)).2) := by
  let K := F.link.toPeriodOne
  let K' := G.link.toPeriodOne
  let V : (X.1.toLinkDiagram X.2).Drawing K := F.toDrawing
  let V' : (Y.1.toLinkDiagram Y.2).Drawing K' := G.toDrawing
  have hP : ∀ b, K.shadow (V.strand (k, b)).1 (V.strand (k, b)).2 = V.crossingPoint k := fun b => by
    cases b
    · exact (V.meets k).symm
    · rfl
  -- the two points of the first link are points of the last one
  have hend : ∀ b, ∃ p : Fin K'.numComponents × ℝ, K'.curve p.1 p.2 = K.curve (V.strand (k, b)).1
      (V.strand (k, b)).2 := by
    intro b
    set x := K.curve (V.strand (k, b)).1 (V.strand (k, b)).2
    have hx : x ∈ F.link.carrier := by
      rw [← F.link.image_toPeriodOne]
      exact mem_iUnion.2 ⟨_, _, rfl⟩
    have h1 : (x, (1 : ℝ)) ∈ E.toSlab.carrier :=
      ⟨(h.self_of_nhds x (hP b) 1 (right_mem_Icc.2 zero_le_one)).2 hx, zero_le_one, le_rfl⟩
    obtain ⟨i, t, hit⟩ := mem_iUnion.1 (E.toSlab.slice_one.1.subset h1)
    exact ⟨(i, t), hit⟩
  choose p hp using hend
  have hP' : ∀ b, K'.shadow (p b).1 (p b).2 = V'.crossingPoint k' := fun b => by
    refine Eq.trans ?_ hk.symm
    show _ = V.crossingPoint k
    rw [← hP b]
    simp only [Canon.Link.shadow, hp]
  obtain ⟨hT, hB⟩ := V'.sameParam_strand (hP' true) (hP' false) (by
    rw [hp, hp]
    exact V.higher k)
  have hpt : K'.curve (V'.strand (k', b)).1 (V'.strand (k', b)).2 =
      K.curve (V.strand (k, b)).1 (V.strand (k, b)).2 := by
    rw [← hp b]
    cases b
    exacts [(K'.curve_eq_of_sameParam hB).symm, (K'.curve_eq_of_sameParam hT).symm]
  have hstill : ∀ᶠ y in 𝓝 (K.curve (V.strand (k, b)).1 (V.strand (k, b)).2),
      ∀ t ∈ Icc (0 : ℝ) 1, (y, t) ∈ E.toSlab.carrier ↔ y ∈ K.image := by
    have hc : Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => (y 0, y 1))
        (𝓝 (K.curve (V.strand (k, b)).1 (V.strand (k, b)).2)) (𝓝 (V.crossingPoint k)) :=
      Continuous.tendsto' (by fun_prop) _ _ (hP b)
    filter_upwards [hc.eventually h] with y hy t ht
    rw [F.link.image_toPeriodOne]
    exact ⟨fun hm => (hy y rfl t ht).1 hm.1, fun hm => ⟨(hy y rfl t ht).2 hm, ht⟩⟩
  have hray := E.toSlab.sameRay_deriv_of_still hpt hstill
  let π₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have hd : ∀ (L : Canon.Link) (i : Fin L.numComponents) (t : ℝ),
      deriv (L.shadow i) t = π₀ (deriv (L.curve i) t) := fun L i t =>
    (π₀.hasFDerivAt.comp_hasDerivAt t
      (((L.smooth i).differentiable (by simp)) t).hasDerivAt).deriv
  rw [hd, hd]
  exact hray.map (π₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ)

/-- Two crossings at one place where the cobordism rests have one sign. -/
theorem RestsOver.isPositiveAt_eq (hk : G.toDrawing.crossingPoint k' =
      F.toDrawing.crossingPoint k) (h : RestsOver E (F.toDrawing.crossingPoint k)) :
    Y.1.isPositiveAt Y.2 k' = X.1.isPositiveAt X.2 k := by
  have hne : ∀ {Z : Σ P : PD, P.Orientation} (H : Frame Z) (z : Fin H.n × ℝ),
      deriv (H.link.toPeriodOne.shadow z.1) z.2 ≠ 0 := fun H z =>
    H.isProjectionOf.isGeneric_toPeriodOne.immersed _ _
  obtain ⟨r₁, hr₁, e₁⟩ :=
    (h.sameRay_deriv_shadow hk true).exists_pos_left (hne F _) (hne G _)
  obtain ⟨r₀, hr₀, e₀⟩ :=
    (h.sameRay_deriv_shadow hk false).exists_pos_left (hne F _) (hne G _)
  refine Bool.eq_iff_iff.2 ((G.toDrawing.positive k').trans
    (Iff.trans ?_ (F.toDrawing.positive k).symm))
  rw [← e₁, ← e₀]
  simp only [Canon.Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> intro h'
  · by_contra hle
    nlinarith [mul_nonneg (mul_pos hr₁ hr₀).le (neg_nonneg.2 (not_lt.1 hle))]
  · nlinarith [mul_pos (mul_pos hr₁ hr₀) h']

/-- The dart of a slot leaves along, or against, the velocity of its strand. -/
theorem coordPairL_dartDir (F : Frame X) (d : X.1.Dart) :
    coordPairL (F.dartDir d) = ((if X.2.out d = true then 1 else -1) / (2 * π)) •
      deriv (F.link.toPeriodOne.shadow (F.toDrawing.strand (d.1, X.1.isOver d)).1)
        (F.toDrawing.strand (d.1, X.1.isOver d)).2 := by
  refine Eq.trans ?_ (congrArg _
    (F.link.toPeriodOne.deriv_shadow_eq_of_sameParam (F.sameParam_dartParam d)))
  show coordPairL (F.dartDir d) = ((if X.2.out d = true then 1 else -1) / (2 * π)) •
    deriv (F.link.toPeriodOne.shadow (F.comp d)) (F.par d / (2 * π))
  rw [deriv_shadow_toPeriodOne F.isProjectionOf, mul_div_cancel₀ _ (by positivity),
    smul_smul, div_mul_cancel₀ _ (by positivity), dartDir]
  split_ifs <;> simp

/-- At two crossings at one place where the cobordism rests two darts leave in the same direction
exactly when they are the same slot. -/
theorem RestsOver.sameRay_dartDir_iff (hk : G.toDrawing.crossingPoint k' =
      F.toDrawing.crossingPoint k) (h : RestsOver E (F.toDrawing.crossingPoint k)) (a a' : Fin 4) :
    SameRay ℝ (F.dartDir (X.1.slotDart X.2 (k, a))) (G.dartDir (Y.1.slotDart Y.2 (k', a'))) ↔
      a' = a := by
  set d := X.1.slotDart X.2 (k, a) with hd
  set d' := Y.1.slotDart Y.2 (k', a') with hd'
  set U : Bool → ℝ × ℝ := fun b => deriv (F.link.toPeriodOne.shadow (F.toDrawing.strand (k, b)).1)
    (F.toDrawing.strand (k, b)).2
  have hU : ∀ b, U b ≠ 0 := fun b => F.isProjectionOf.isGeneric_toPeriodOne.immersed _ _
  have hind : ∀ c : ℝ, U true ≠ c • U false := fun c hc => by
    refine F.isProjectionOf.isGeneric_toPeriodOne.transverse (F.toDrawing.strand (k, true))
      (F.toDrawing.strand (k, false)) ((F.toDrawing.mem_range _).1 ⟨_, rfl⟩).1
      ((F.toDrawing.mem_range _).1 ⟨_, rfl⟩).1
      (fun he => Bool.false_ne_true (congrArg Prod.snd (F.toDrawing.injective he)).symm)
      (F.toDrawing.meets k) ?_
    show Canon.Link.planeCross (U true) (U false) = 0
    simp only [hc, Canon.Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring_nf
  choose r hr er using fun b => (h.sameRay_deriv_shadow hk b).exists_pos_left (hU b)
    (G.isProjectionOf.isGeneric_toPeriodOne.immersed _ _)
  have h₀ : coordPairL (F.dartDir d) =
      ((if X.2.out d = true then 1 else -1) / (2 * π)) • U (X.1.isOver d) :=
    F.coordPairL_dartDir d
  have h₁ : coordPairL (G.dartDir d') =
      ((if Y.2.out d' = true then 1 else -1) / (2 * π) * r (Y.1.isOver d')) •
        U (Y.1.isOver d') := by
    rw [G.coordPairL_dartDir d', mul_smul, er]
    rfl
  have hcode : (X.1.isOver d = Y.1.isOver d' ∧ X.2.out d = Y.2.out d') ↔ a' = a := by
    rw [hd, hd', PD.isOver_slotDart, PD.isOver_slotDart, PD.out_slotDart, PD.out_slotDart,
      h.isPositiveAt_eq hk]
    have key : ∀ (p : Bool) (u w : Fin 4),
        (decide (u = 1 ∨ u = 3) = decide (w = 1 ∨ w = 3) ∧
          ![false, p, true, !p] u = ![false, p, true, !p] w) ↔ w = u := by decide
    exact key _ a a'
  refine Iff.trans ?_ hcode
  rw [← (Diagram.coordPairL_injective).sameRay_map_iff, h₀, h₁]
  set s : ℝ := if X.2.out d = true then 1 else -1
  set s' : ℝ := if Y.2.out d' = true then 1 else -1
  have hs : s ≠ 0 := by simp only [s]; split_ifs <;> norm_num
  have hs' : s' ≠ 0 := by simp only [s']; split_ifs <;> norm_num
  have hπ : (2 : ℝ) * π ≠ 0 := by positivity
  constructor
  · intro hray
    obtain ⟨c, hc, ec⟩ := hray.exists_pos_left (smul_ne_zero (div_ne_zero hs hπ) (hU _))
      (smul_ne_zero (mul_ne_zero (div_ne_zero hs' hπ) (hr _).ne') (hU _))
    rw [smul_smul] at ec
    have hA : c * (s / (2 * π)) ≠ 0 := mul_ne_zero hc.ne' (div_ne_zero hs hπ)
    have hB : ∀ b, s' / (2 * π) * r b ≠ 0 := fun b =>
      mul_ne_zero (div_ne_zero hs' hπ) (hr b).ne'
    have hb : X.1.isOver d = Y.1.isOver d' := by
      cases hb₀ : X.1.isOver d <;> cases hb₁ : Y.1.isOver d' <;> rw [hb₀, hb₁] at ec
      · exact absurd (by rw [mul_smul, ec, smul_smul, inv_mul_cancel₀ (hB true), one_smul])
          (hind ((s' / (2 * π) * r true)⁻¹ * (c * (s / (2 * π)))))
      · exact absurd (by rw [mul_smul, ← ec, smul_smul, inv_mul_cancel₀ hA, one_smul])
          (hind ((c * (s / (2 * π)))⁻¹ * (s' / (2 * π) * r false)))
    refine ⟨hb, ?_⟩
    rw [← hb] at ec
    have e := smul_left_injective ℝ (hU _) ec
    have e' : c * s = s' * r (X.1.isOver d) := by field_simp at e; linarith
    have hpos := mul_pos hc (hr (X.1.isOver d))
    simp only [s, s'] at e'
    cases h₂ : X.2.out d <;> cases h₃ : Y.2.out d' <;>
      simp only [h₂, h₃, Bool.false_eq_true, if_false, if_true] at e' ⊢ <;>
      nlinarith [hr (X.1.isOver d)]
  · rintro ⟨hb, ho⟩
    have hss : s' = s := by simp only [s, s', ho]
    rw [hb, hss, mul_comm (s / (2 * π)), mul_smul]
    exact SameRay.sameRay_pos_smul_right _ (hr _)

end Knot.Frame

end
