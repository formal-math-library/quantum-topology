/-
The class of a unit ball is determined by the colour of its ribbon.
-/
import Canon.Lemmas.CGP.AxisDisc
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.QuantumGroup.TypicalDegree

/-!
# The class of a unit ball

The complement of the ribbon in a unit ball retracts by deformation onto a circle around the
ribbon, and a meridian of the ribbon winds once around it.  So a class of the complement relative
to the base point for which the colour of the ribbon is compatible is the class of the ball.

## Main results

* `CGP.DecoratedCobordism.exists_retraction_of_isSpaceModel`,
  `CGP.DecoratedCobordism.IsUnitBall.exists_retraction`: the points of the graph are those on
  the first axis, and the complement of the graph is deformed to a circle around the axis.
* `CGP.DecoratedCobordism.IsUnitBall.cohomologyClass_eq`: uniqueness of the class.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}

/-- In a unit ball with map `ι` to space, the graph is drawn by ribbons coloured by `V_0` only,
running along the first axis towards negative first coordinate, and its points are the points of
the first axis. -/
theorem support_eq_of_unitBall {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ} {ε : ℝ}
    (hι : IsSpaceModel M.toBordismB ι {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1}) (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (1 - u.1 0) x)
    (hfig : M.graph.figure.image ι =
      (planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) (typicalModule r 0), ∅)) :
    ∃ hn : M.graph.nhd.Nonempty, 0 < M.graph.diagram.graph.ribbons ∧
      (∀ (ρ : Fin M.graph.diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
        M.graph.diagram.colouring.ribbon ρ = typicalModule r 0 ∧
        (M.spaceMap ι hn (M.graph.diagram.strand ρ s)).2 = 0 ∧
        ∃ a > (0 : ℝ), fderiv ℝ (M.spaceMap ι hn) (M.graph.diagram.strand ρ s)
          (outward (M.graph.diagram.graph.dir ρ) • deriv (M.graph.diagram.strand ρ) s) =
            (-a, 0, 0)) ∧
      ∀ w, w ∈ M.graph.support ↔ (ι w).2 = 0 := by
  obtain ⟨hs, hinj, hrange, -⟩ := hι
  -- the points of the straight ribbon
  have hrib : ∀ z ∈ planarRibbon (Ioo 0 1) (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ))
      (typicalModule r 0), z.2.2.2 = typicalModule r 0 ∧ z.1.2 = 0 ∧
        ∃ a > (0 : ℝ), z.2.1 = (-a, 0, 0) := by
    rintro z ⟨s, -, a, ha, b, -, c, rfl⟩
    have hd : deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s = ((-2 : ℝ), 0, 0) :=
      HasDerivAt.deriv <| by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const s _)
        simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1
    refine ⟨rfl, rfl, 2 * a, by linarith, ?_⟩
    show a • deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s = _
    rw [hd]
    simp [mul_comm]
  have hne : M.graph.nhd.Nonempty := by
    by_contra hne
    have h1 : M.graph.figure = ⊥ := iSup_neg hne
    have h2 : (M.graph.figure.image ι).1 = ∅ := by
      rw [h1]
      exact image_empty _
    rw [hfig] at h2
    have h3 : (planarRibbon (Ioo 0 1) (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ))
        (typicalModule r 0)).Nonempty :=
      ⟨_, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩
    exact h3.ne_empty h2
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hne)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hne
  have h1 : (M.graph.figure.image ι).1 =
      planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) (typicalModule r 0) := by rw [hfig]
  have hcoup : IsEmpty (Fin M.graph.diagram.graph.coupons) := by
    have h3 : (M.graph.figure.image ι).2 = ∅ := by rw [hfig]
    rw [h2] at h3
    exact range_eq_empty_iff.1 (image_eq_empty.1 (image_eq_empty.1 h3))
  -- a point of the ball on the open segment comes from the drawing
  have hseg : ∀ w, (ι w).2 = 0 → -1 < (ι w).1 → (ι w).1 < 1 →
      ∃ (ρ : Fin M.graph.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
        M.graph.diagram.strand ρ s ∈ openCube ∧
        M.graph.chart hne (M.graph.diagram.strand ρ s) = w := by
    intro w h0 hl hr
    have hmem : ((((1 - 2 * ((1 - (ι w).1) / 2), 0, 0) : ℝ × ℝ × ℝ),
        (1 : ℝ) • deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) ((1 - (ι w).1) / 2),
        (1 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + (0 : ℝ) •
          deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) ((1 - (ι w).1) / 2),
        typicalModule r 0)) ∈ (M.graph.figure.image ι).1 := by
      rw [h1]
      exact ⟨_, ⟨by linarith, by linarith⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [h2] at hmem
    obtain ⟨_, ⟨_, ⟨⟨ρ, s, hs', a, -, b, -, c, rfl⟩, hq⟩, rfl⟩, hz⟩ := hmem
    refine ⟨ρ, s, hs', hq, hinj ((congrArg Prod.fst hz).trans ?_)⟩
    exact Prod.ext (by ring) h0.symm
  have hout : ∀ x, ι (M.toBordismB.outEnd x) = spherePoint 0 1 x := fun x => by
    have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
    have h := hcol (Manifold.halfLineMk 0) (by rw [h0]; exact hε) x
    rwa [h0, sub_zero] at h
  refine ⟨hne, ?_, fun ρ s hs' => ?_, fun w => ⟨?_, fun h0 => ?_⟩⟩
  · obtain ⟨w, hw⟩ : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ range ι := by
      rw [hrange]
      show (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ 1
      norm_num
    obtain ⟨ρ, -⟩ := hseg w (by rw [hw]; rfl) (by rw [hw]; norm_num) (by rw [hw]; norm_num)
    exact lt_of_le_of_lt (Nat.zero_le _) ρ.2
  · have h := strand_mem_image_figure hne hs ρ hs'
    rw [h1] at h
    exact hrib _ h
  · rintro ((hw | ⟨x, -, rfl⟩) | ⟨x, ⟨m, hm, rfl⟩, rfl⟩)
    · obtain ⟨hn', q, ⟨hq, hqc⟩, rfl⟩ := mem_iUnion.1 hw
      rcases hq with hq | hq
      · obtain ⟨ρ, s, hs', rfl⟩ := mem_iUnion.1 hq
        have h : (ι (M.graph.chart hne (M.graph.diagram.strand ρ s)),
            mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι _
              (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart hne)
                (M.graph.diagram.strand ρ s)
                ((1 * outward (M.graph.diagram.graph.dir ρ)) •
                  deriv (M.graph.diagram.strand ρ) s)),
            mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι _
              (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart hne)
                (M.graph.diagram.strand ρ s)
                ((1 : ℝ) • M.graph.diagram.framing ρ s +
                  (0 : ℝ) • deriv (M.graph.diagram.strand ρ) s)),
            M.graph.diagram.colouring.ribbon ρ) ∈ (M.graph.figure.image ι).1 := by
          rw [h2]
          exact ⟨_, ⟨_, ⟨⟨ρ, s, hs', 1, one_pos, 1, one_pos, 0, rfl⟩, hqc⟩, rfl⟩, rfl⟩
        rw [h1] at h
        exact (hrib _ h).2.1
      · obtain ⟨c, -⟩ := mem_iUnion.1 hq
        exact hcoup.elim c
    · exact isEmptyElim x
    · rw [hout]
      rcases hm with (rfl | rfl) | ⟨h, -⟩
      · show (spherePoint 0 1 leftPole).2 = 0
        simp [spherePoint, leftPole]
      · show (spherePoint 0 1 rightPole).2 = 0
        simp [spherePoint, rightPole]
      · exact absurd rfl h
  · have hw : ι w ∈ range ι := mem_range_self w
    rw [hrange] at hw
    have hw' : (ι w).1 ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 ≤ 1 := hw
    have h0' : (ι w).2.1 = 0 ∧ (ι w).2.2 = 0 :=
      ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩
    rw [h0'.1, h0'.2] at hw'
    obtain ⟨hl, hr⟩ : -1 ≤ (ι w).1 ∧ (ι w).1 ≤ 1 := by constructor <;> nlinarith
    rcases eq_or_lt_of_le hl with hl | hl
    · refine Or.inr ⟨leftPole, leftPole_mem_sphereMarks r 0, hinj ((hout leftPole).trans ?_)⟩
      refine Prod.ext ?_ ?_
      · simp [spherePoint, leftPole, ← hl]
      · rw [h0]
        simp [spherePoint, leftPole]
    rcases eq_or_lt_of_le hr with hr | hr
    · refine Or.inr ⟨rightPole, rightPole_mem_sphereMarks r 0, hinj ((hout rightPole).trans ?_)⟩
      refine Prod.ext ?_ ?_
      · simp [spherePoint, rightPole, hr]
      · rw [h0]
        simp [spherePoint, rightPole]
    obtain ⟨ρ, s, hs', hq, rfl⟩ := hseg w h0 hl hr
    exact Or.inl (Or.inl (mem_iUnion.2 ⟨hne, _,
      ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs', rfl⟩), hq⟩, rfl⟩))

/-- In a ball with the map `ι` to space, the points of the graph are those on the first axis,
and the complement of the graph is deformed to a circle around the axis: the direction `ℓ` of the
part of `ι` across the axis has a section `f` with `f ∘ ℓ` homotopic to the identity, and `ℓ` winds
once clockwise along the boundary of every meridian disc of a ribbon, all of which are coloured by
`V_0`. -/
theorem exists_retraction_of_isSpaceModel {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ} {ε : ℝ}
    (hmodel : IsSpaceModel M.toBordismB ι {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1}) (hε : 0 < ε)
    (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (1 - u.1 0) x)
    (hfig : M.graph.figure.image ι =
      (planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) (typicalModule r 0), ∅)) :
    0 < M.graph.diagram.graph.ribbons ∧ (∀ w, w ∈ M.graph.support ↔ (ι w).2 = 0) ∧
      ∃ (ℓ : C(↥(M.graph.support)ᶜ, Circle)) (f : C(Circle, ↥(M.graph.support)ᶜ))
        (K : C(unitInterval × ↥(M.graph.support)ᶜ, ↥(M.graph.support)ᶜ)),
        (∀ y, (ℓ y : ℂ) = (⟨(ι y).2.1, (ι y).2.2⟩ : ℂ) /
          (‖(⟨(ι y).2.1, (ι y).2.2⟩ : ℂ)‖ : ℂ)) ∧
        (∀ y, K (0, y) = y) ∧ (∀ y, K (1, y) = f (ℓ y)) ∧
        ∀ ρ, M.graph.diagram.colouring.ribbon ρ = typicalModule r 0 ∧
          ∀ (hn : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ)
            (γ : Path y y), M.graph.diagram.IsMeridianDisc ρ p u v →
            (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd) →
            (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = M.graph.chart hn
              (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) →
            Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk (γ.map ℓ.continuous))) =
                Multiplicative.ofAdd (-1) := by
  obtain ⟨hne, hpos, hrib, hsupp⟩ := support_eq_of_unitBall hmodel hε hcol hfig
  have hout : ∀ x, ι (M.toBordismB.outEnd x) = spherePoint 0 1 x := fun x => by
    have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
    have h := hcol (Manifold.halfLineMk 0) (by rw [h0]; exact hε) x
    rwa [h0, sub_zero] at h
  have sphereSq : ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := fun x => by
    have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have h := EuclideanSpace.real_norm_sq_eq x.1
    rw [hx, Fin.sum_univ_three] at h
    linarith
  obtain ⟨hs, hinj, hrange, ho⟩ := hmodel
  let T : ℝ × ℝ × ℝ → ℂ := fun q => ⟨q.2.1, q.2.2⟩
  have hTc : Continuous T := Complex.equivRealProdCLM.symm.continuous.comp continuous_snd
  have hT0 : ∀ q : ℝ × ℝ × ℝ, T q = 0 ↔ q.2 = 0 := fun q => by
    simp [T, Complex.ext_iff, Prod.ext_iff]
  have hy : ∀ y : ↥(M.graph.support)ᶜ, T (ι y) ≠ 0 := fun y h0 =>
    y.2 ((hsupp _).2 ((hT0 _).1 h0))
  let ℓ : C(↥(M.graph.support)ᶜ, Circle) := Circle.unitVectorMap (fun y => T (ι y))
    (hTc.comp (hs.continuous.comp continuous_subtype_val)) hy
  let e : M.toBordismB.carrier ≃ₜ ↥(range ι) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hinj) (hs.continuous.subtype_mk _)
  have he : ∀ p, ι (e.symm p) = p := fun p => congrArg Subtype.val (e.apply_symm_apply p)
  -- the point of space to which `y` is moved at the time `t`
  let H : unitInterval × ↥(M.graph.support)ᶜ → ℝ × ℝ × ℝ := fun q =>
    ((1 - (q.1 : ℝ)) * (ι q.2).1,
      ((1 - (q.1 : ℝ)) + (q.1 : ℝ) / (2 * ‖T (ι q.2)‖)) * (ι q.2).2.1,
      ((1 - (q.1 : ℝ)) + (q.1 : ℝ) / (2 * ‖T (ι q.2)‖)) * (ι q.2).2.2)
  have hn2 : ∀ q : ℝ × ℝ × ℝ, ‖T q‖ ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 := fun q => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    show q.2.1 * q.2.1 + q.2.2 * q.2.2 = _
    ring
  have hHr : ∀ q, H q ∈ range ι := by
    rintro ⟨t, y⟩
    rw [hrange]
    have hb : ι y ∈ range ι := mem_range_self _
    rw [hrange] at hb
    have hb' : (ι y).1 ^ 2 + ((ι y).2.1 ^ 2 + (ι y).2.2 ^ 2) ≤ 1 := by
      have : (ι y).1 ^ 2 + (ι y).2.1 ^ 2 + (ι y).2.2 ^ 2 ≤ 1 := hb
      linarith
    rw [← hn2] at hb'
    have hN : 0 < ‖T (ι y)‖ := norm_pos_iff.2 (hy y)
    obtain ⟨N, hNdef⟩ : ∃ N, N = ‖T (ι y)‖ := ⟨_, rfl⟩
    show ((1 - (t : ℝ)) * (ι y).1) ^ 2 +
      (((1 - (t : ℝ)) + (t : ℝ) / (2 * ‖T (ι y)‖)) * (ι y).2.1) ^ 2 +
      (((1 - (t : ℝ)) + (t : ℝ) / (2 * ‖T (ι y)‖)) * (ι y).2.2) ^ 2 ≤ 1
    have hm : (((1 - (t : ℝ)) + (t : ℝ) / (2 * ‖T (ι y)‖)) * ‖T (ι y)‖) =
        (1 - (t : ℝ)) * ‖T (ι y)‖ + (t : ℝ) / 2 := by
      field_simp
    have e2 : (((1 - (t : ℝ)) + (t : ℝ) / (2 * ‖T (ι y)‖)) * (ι y).2.1) ^ 2 +
        (((1 - (t : ℝ)) + (t : ℝ) / (2 * ‖T (ι y)‖)) * (ι y).2.2) ^ 2 =
          ((1 - (t : ℝ)) * ‖T (ι y)‖ + (t : ℝ) / 2) ^ 2 := by
      rw [← hm, mul_pow, mul_pow, mul_pow, hn2]
      ring
    rw [add_assoc, e2, ← hNdef]
    rw [← hNdef] at hb' hN
    have ht0 := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    have hN1 : N ≤ 1 := by nlinarith [sq_nonneg (ι y).1]
    nlinarith [mul_nonneg (mul_nonneg ht0 ht1) hN.le, mul_nonneg ht0 ht1,
      mul_le_mul_of_nonneg_left hb' (mul_self_nonneg (1 - (t : ℝ))),
      mul_nonneg (mul_nonneg ht0 ht1) (sub_nonneg.2 hN1)]
  have hHc : Continuous H := by
    have h1 : Continuous fun q : unitInterval × ↥(M.graph.support)ᶜ => ι q.2 :=
      hs.continuous.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun q : unitInterval × ↥(M.graph.support)ᶜ =>
        (1 - (q.1 : ℝ)) + (q.1 : ℝ) / (2 * ‖T (ι q.2)‖) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).div
          (continuous_const.mul (hTc.comp h1).norm)
          fun q => mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 (hy q.2)))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul h1.fst).prodMk
      ((h2.mul h1.snd.fst).prodMk (h2.mul h1.snd.snd))
  have hH0 : ∀ q : unitInterval × ↥(M.graph.support)ᶜ, (H q).2 ≠ 0 := by
    rintro ⟨t, y⟩ h0
    have hN : 0 < ‖T (ι y)‖ := norm_pos_iff.2 (hy y)
    have hfac : 0 < (1 - (t : ℝ)) + (t : ℝ) / (2 * ‖T (ι y)‖) := by
      rcases eq_or_lt_of_le t.2.1 with h | h
      · rw [← h]; norm_num
      · have := t.2.2
        have : 0 < (t : ℝ) / (2 * ‖T (ι y)‖) := by positivity
        linarith
    refine hy y ((hT0 _).2 (Prod.ext ?_ ?_))
    · exact (mul_eq_zero.1 (congrArg Prod.fst h0)).resolve_left hfac.ne'
    · exact (mul_eq_zero.1 (congrArg Prod.snd h0)).resolve_left hfac.ne'
  have hKm : ∀ q, e.symm ⟨H q, hHr q⟩ ∈ (M.graph.support)ᶜ := fun q hm =>
    by
      have h1 := (hsupp _).1 hm
      rw [he] at h1
      exact hH0 q h1
  let K : C(unitInterval × ↥(M.graph.support)ᶜ, ↥(M.graph.support)ᶜ) :=
    ⟨fun q => ⟨e.symm ⟨H q, hHr q⟩, hKm q⟩,
      (e.symm.continuous.comp (hHc.subtype_mk hHr)).subtype_mk _⟩
  have hzr : ∀ z : Circle, ((0, (z : ℂ).re / 2, (z : ℂ).im / 2) : ℝ × ℝ × ℝ) ∈ range ι := by
    intro z
    rw [hrange]
    have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      linarith
    show (0 : ℝ) ^ 2 + ((z : ℂ).re / 2) ^ 2 + ((z : ℂ).im / 2) ^ 2 ≤ 1
    linarith
  have hzm : ∀ z : Circle, e.symm ⟨_, hzr z⟩ ∈ (M.graph.support)ᶜ := fun z hm => by
    have h1 := (hsupp _).1 hm
    rw [he] at h1
    refine Circle.coe_ne_zero z (Complex.ext ?_ ?_)
    · have h2 : (z : ℂ).re / 2 = 0 := congrArg Prod.fst h1
      show (z : ℂ).re = 0
      linarith
    · have h2 : (z : ℂ).im / 2 = 0 := congrArg Prod.snd h1
      show (z : ℂ).im = 0
      linarith
  let f : C(Circle, ↥(M.graph.support)ᶜ) :=
    ⟨fun z => ⟨e.symm ⟨_, hzr z⟩, hzm z⟩,
      (e.symm.continuous.comp ((by fun_prop : Continuous fun z : Circle =>
        ((0, (z : ℂ).re / 2, (z : ℂ).im / 2) : ℝ × ℝ × ℝ)).subtype_mk hzr)).subtype_mk _⟩
  refine ⟨hpos, hsupp, ℓ, f, K, fun y => rfl, fun y => Subtype.ext (hinj ?_), fun y => Subtype.ext (hinj ?_),
    fun ρ => ⟨(hrib ρ (1 / 2) (by norm_num)).1, fun hn p u v y γ hdisc hnhd hγ => ?_⟩⟩
  · show ι (e.symm ⟨H (0, y), hHr _⟩) = ι y
    rw [he]
    simp [H]
  · show ι (e.symm ⟨H (1, y), hHr _⟩) = ι (e.symm ⟨_, hzr (ℓ y)⟩)
    rw [he, he]
    show H (1, y) = _
    have hℓ : ((ℓ y : Circle) : ℂ) = T (ι y) / (‖T (ι y)‖ : ℂ) := rfl
    simp only [H, hℓ, Complex.div_ofReal_re, Complex.div_ofReal_im]
    simp only [T, Set.Icc.coe_one, sub_self, zero_mul, zero_add]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  · obtain ⟨s, hs', rfl, hmeet, hdet⟩ := hdisc
    obtain ⟨-, h0, a, ha, hτ⟩ := hrib ρ s hs'
    refine winding_transverse_of_disc hne hs ho hnhd hdet h0 ha hτ ?_ _ fun t =>
      ⟨‖T (ι (γ t : M.toBordismB.carrier))‖, norm_pos_iff.2 (hy _), ?_⟩
    · intro x y hxy hzero
      obtain ⟨hn', q, hq, heq⟩ : ∃ hn', ∃ q ∈ M.graph.diagram.support ∩ openCube,
          M.graph.chart hn' q =
            M.graph.chart hne (M.graph.diagram.strand ρ s + x • u + y • v) := by
        have hm := (hsupp _).2 hzero
        rcases hm with (hm | ⟨z, -, -⟩) | ⟨z, -, hm⟩
        · obtain ⟨hn', q, hq, he'⟩ := mem_iUnion.1 hm
          exact ⟨hn', q, hq, he'⟩
        · exact isEmptyElim z
        · -- a point of the open neighbourhood is in the interior of the ball
          exfalso
          have hlt := spaceMap_sq_lt hne hs ho (q := 0) (R := 1) one_pos (fun w => by
            have hw : ι w ∈ range ι := mem_range_self w
            rw [hrange] at hw
            simpa using (hw : (ι w).1 ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 ≤ 1)) (hnhd x y hxy)
          have he' : M.spaceMap ι hne (M.graph.diagram.strand ρ s + x • u + y • v) =
              spherePoint 0 1 z := by
            rw [← hout z, hm]
            rfl
          have h1 := sphereSq z
          rw [he'] at hlt
          simp [spherePoint] at hlt
          linarith
      exact hmeet x y hxy (M.graph.injOn_chart hne (M.graph.support_subset_nhd hq)
        (hnhd x y hxy) heq ▸ hq.1)
    · exact Eq.trans (congrArg T (congrArg ι (hγ t).symm))
        (Circle.norm_mul_unitVector (T (ι (γ t : M.toBordismB.carrier))) (hy (γ t)))

/-- In a unit ball the complement of the graph is deformed to a circle around the ribbon: there
are the direction `ℓ` of the part across the axis and a map `f` of the circle into the
complement with `f ∘ ℓ` homotopic to the identity, and `ℓ` winds once clockwise along the
boundary of every meridian disc of a ribbon, all of which are coloured by `V_0`. -/
theorem IsUnitBall.exists_retraction (h : M.IsUnitBall) :
    0 < M.graph.diagram.graph.ribbons ∧
      ∃ (ℓ : C(↥(M.graph.support)ᶜ, Circle)) (f : C(Circle, ↥(M.graph.support)ᶜ))
        (K : C(unitInterval × ↥(M.graph.support)ᶜ, ↥(M.graph.support)ᶜ)),
        (∀ y, K (0, y) = y) ∧ (∀ y, K (1, y) = f (ℓ y)) ∧
        ∀ ρ, M.graph.diagram.colouring.ribbon ρ = typicalModule r 0 ∧
          ∀ (hn : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ)
            (γ : Path y y), M.graph.diagram.IsMeridianDisc ρ p u v →
            (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd) →
            (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = M.graph.chart hn
              (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) →
            Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk (γ.map ℓ.continuous))) =
                Multiplicative.ofAdd (-1) := by
  obtain ⟨ι, hmodel, ⟨ε, hε, hcol⟩, hfig, -⟩ := h
  obtain ⟨hpos, -, ℓ, f, K, -, hK⟩ := exists_retraction_of_isSpaceModel hmodel hε hcol hfig
  exact ⟨hpos, ℓ, f, K, hK⟩

/-- **The class of a unit ball is unique**: a class of the complement of the graph relative to
the base point for which the colour of the ribbon is compatible, by the condition in the
definition of a decorated cobordism, is the class of the ball. -/
theorem IsUnitBall.cohomologyClass_eq (h : M.IsUnitBall)
    (c : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1)
    (hc : ∀ ρ : Fin M.graph.diagram.graph.ribbons,
      ∃ (hn : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
        M.graph.diagram.IsMeridianDisc ρ p u v ∧
        (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd) ∧
        (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = M.graph.chart hn
          (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
        WeightModuleB.hasDegree r
          (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ c)
          (M.graph.diagram.colouring.ribbon ρ)) :
    c = M.cohomologyClass := by
  obtain ⟨hpos, ℓ, f, K, hK0, hK1, hdisc⟩ := h.exists_retraction
  -- every class takes on a loop its value on the image of the direction of the loop
  have hret : ∀ (e : relativeCohomology ℤ ↥(M.graph.support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) M.graph.basePoints 1)
      (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ e =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          ((γ.map ℓ.continuous).map f.continuous) e := fun e y γ =>
    relativeCohomology.evalLoop_eq_of_freeHomotopy _
      ⟨fun q => K (q.1, γ q.2), K.continuous.comp (continuous_fst.prodMk
        (γ.continuous.comp continuous_snd))⟩
      (fun t => by
        show K (t, γ 0) = K (t, γ 1)
        rw [γ.source, γ.target])
      _ _ (fun s => (hK0 (γ s)).symm) (fun s => (hK1 (γ s)).symm) e
  obtain ⟨hn, p, u, v, y, γ, h1, h2, h3, hdeg⟩ := hc ⟨0, hpos⟩
  obtain ⟨hn', p', u', v', y', γ', h1', h2', h3', hdeg'⟩ := M.compatible ⟨0, hpos⟩
  obtain ⟨hcol, hw⟩ := hdisc ⟨0, hpos⟩
  rw [hcol, hasDegree_typicalModule_iff] at hdeg hdeg'
  have hL := hw hn p u v y γ h1 h2 h3
  have hd0 : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
      ((γ.map ℓ.continuous).map f.continuous) (c - M.cohomologyClass) = 0 := by
    rw [map_sub, ← hret c, puncturedDisc.evalLoop_map_circle_eq_of_winding_eq _ f
      (γ.map ℓ.continuous) (γ'.map ℓ.continuous)
      (hL.trans (hw hn' p' u' v' y' γ' h1' h2' h3').symm) M.cohomologyClass,
      ← hret M.cohomologyClass, sub_eq_zero]
    exact neg_injective (hdeg.trans hdeg'.symm)
  have hsub : M.graph.basePoints.Subsingleton := by
    rintro a (⟨z, -, -⟩ | ⟨z, hz, haz⟩) b (⟨z', -, -⟩ | ⟨z', hz', hbz⟩)
    · exact isEmptyElim z
    · exact isEmptyElim z
    · exact isEmptyElim z'
    · obtain ⟨i, rfl⟩ := hz
      obtain ⟨i', rfl⟩ := hz'
      exact Subtype.ext (haz.symm.trans hbz)
  have hloop : ∀ (x : ↥(M.graph.support)ᶜ) (δ : Path x x),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ δ
        (c - M.cohomologyClass) = 0 := fun x δ => by
    rw [hret]
    exact relativeCohomology.evalLoop_map_eq_zero_of_winding_neg_one _ f _ hL _ hd0 _
  refine sub_eq_zero.1 (relativeCohomology.eq_zero_of_evalLoop_of_evalPath _ _ hloop ?_)
  intro a b ha hb δ
  obtain rfl : a = b := hsub ha hb
  rw [relativeCohomology.evalPath_eq_evalLoop]
  exact hloop a δ

end CGP.DecoratedCobordism
