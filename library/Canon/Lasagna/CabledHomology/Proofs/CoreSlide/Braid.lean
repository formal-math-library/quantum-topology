/-
The braid relation for fillings by flat cores.
-/
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Evaluation
import Canon.Lemmas.Lasagna.CableBraid.Reduction.FixedPush
import Canon.Models.LasagnaBall.Evaluate
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.OneBallClass
import Canon.Lemmas.Lasagna.SurfaceOrientation
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Swept
import Canon.Lemmas.Lasagna.TwoHandle.Moves

/-!
# Cores and braids

The class of a filling by flat cores does not depend on the radius of its ball, and it is
unchanged when its label is replaced by the value of a braid cobordism: the braid can be undone
by moving the cores inside the handle charts.

## Main results

* `Lasagna.Diagram.IsBraid.of_evaluate_eq_swept`: two schedules of one braid have the same value.
* `Lasagna.HandleChart.IsCores.exists_isStandard`: cores with a smaller ball are standard.
* `Lasagna.HandleChart.IsCores.mk_eq_of_lt`: the radius does not matter.
* `Lasagna.HandleChart.IsCores.mk_evaluate_isBraid`: **the braid relation**.
-/

open scoped Manifold ContDiff Topology DirectSum RealInnerProductSpace
open Metric Set Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {R : Type} [CommRing R] {N : ℕ}
  {A : Theory.{0} R N}

/-- **The value of a braid cobordism does not depend on the schedule.**  A diagram made of the
cylinders of the braid with the schedule `sweepTime` has the value of the braid cobordism. -/
theorem Diagram.IsBraid.of_evaluate_eq_swept {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b)
    {Φ : Fin m → ℝ → ℂ → ℂ} (hΦ : ∀ i, Manifold.IsSupportedFamily (Metric.ball (0 : ℂ) 1) (Φ i))
    (hΦb : ∀ a : Strand k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 a.point,
      Φ a.1 s z = z + (b.path a ((1 + s) / 2) - a.point))
    (D : Diagram (fun _ : Fin 1 => cable T k) (cable T k))
    (hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball 0).toFun p = (1 / 2 : ℝ) • p)
    (hcar : D.surface.carrier = {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
      x = ρ • (T a.1 (t, b.path a ((1 + sweepTime ρ) / 2)) : EuclideanSpace ℝ (Fin 4))})
    (hn : D.surface.normal = {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
      x = radialField ρ (T.parallelField (b.path a ((1 + sweepTime ρ) / 2)) Complex.I a.1 t)})
    (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    DirectSum.of (fun q => A.space (cable T k) q) (D.surface.degree N fun _ => d)
        (A.evaluate D (fun _ => d) fun _ => v) =
      DirectSum.of (fun q => A.space (cable T k) q) (E.surface.degree N fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => v) := by
  obtain ⟨hEb, hEc, hEn⟩ := hE
  obtain ⟨f, hfo, hfn, hfs, hfp, hfv⟩ := exists_shellTwist T hΦ contDiff_sweepTime
    (s₂ := fun ρ => 2 * ρ - 1) ((contDiff_const.mul contDiff_id).sub contDiff_const)
    (by rw [sweepTime_eq_zero (by norm_num)]; norm_num)
    (by rw [sweepTime_eq_one (by norm_num)]; norm_num)
  have hs : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, 2 * ρ - 1 ∈ Icc (0 : ℝ) 1 := fun ρ hρ =>
    ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hpath : ∀ (a : Strand k), ∀ s ∈ Icc (0 : ℝ) 1,
      Φ a.1 s a.point = b.path a ((1 + s) / 2) := fun a s hs' => by
    rw [(hΦb a s hs').self_of_nhds, add_sub_cancel]
  have hpt : ∀ (a : Strand k) (t : ℝ), ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
      f (ρ • (T a.1 (t, b.path a ((1 + sweepTime ρ) / 2)) : EuclideanSpace ℝ (Fin 4))) =
        ρ • (T a.1 (t, b.path a ρ) : EuclideanSpace ℝ (Fin 4)) := fun a t ρ hρ => by
    have e := hfp a.1 ρ hρ t a.point a.norm_point_lt
    rwa [hpath a _ (sweepTime_mem_Icc ρ), hpath a _ (hs ρ hρ),
      show (1 + (2 * ρ - 1)) / 2 = ρ by ring] at e
  have hvec : ∀ (a : Strand k) (t : ℝ), ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
      tangentMap (𝓡 4) (𝓡 4) f
          (radialField ρ (T.parallelField (b.path a ((1 + sweepTime ρ) / 2)) Complex.I a.1 t)) =
        radialField ρ (T.parallelField (b.path a ρ) Complex.I a.1 t) := fun a t ρ hρ => by
    have hev := translate_near (hΦ a.1) (hΦb a _ (sweepTime_mem_Icc ρ)) (hΦb a _ (hs ρ hρ))
    simp only [add_sub_cancel, sub_sub_sub_cancel_right] at hev
    have e := hfv a.1 ρ hρ t _ _ Complex.I (b.norm_path_lt a (sweepTime_mem_Icc ρ)) hev
    rwa [add_sub_cancel, show 2 * ρ / 2 = ρ by ring] at e
  have hfc : f '' D.surface.carrier = E.surface.carrier := by
    rw [hcar, hEc]
    ext x
    constructor
    · rintro ⟨_, ⟨a, t, ρ, hρ, rfl⟩, rfl⟩
      exact ⟨a, t, ρ, hρ, hpt a t ρ hρ⟩
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨a, t, ρ, hρ, rfl⟩, hpt a t ρ hρ⟩
  have hfn' : tangentMap (𝓡 4) (𝓡 4) f '' D.surface.normal = E.surface.normal := by
    rw [hn, hEn]
    ext x
    constructor
    · rintro ⟨_, ⟨a, t, ρ, hρ, rfl⟩, rfl⟩
      exact ⟨a, t, ρ, hρ, hvec a t ρ hρ⟩
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨a, t, ρ, hρ, rfl⟩, hvec a t ρ hρ⟩
  have hff : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' D.surface.frames =
      E.surface.frames := by
    refine (Surface.frames_eq_of_side (S := E.surface) (S' := D.surface.push f) hfc.symm
      fun x hx => ?_).symm
    rw [hEc] at hx ⊢
    obtain ⟨a, t, ρ, hρ, rfl⟩ := hx
    refine ⟨(fun p : ℝ × ℝ => p.2 • (T a.1 (p.1, b.path a p.2) : EuclideanSpace ℝ (Fin 4))) ''
      (univ ×ˢ Icc (1 / 2 : ℝ) 1), ?_, (isPreconnected_univ.prod isPreconnected_Icc).image _ ?_,
      ⟨(t, ρ), ⟨trivial, hρ⟩, rfl⟩, ?_⟩
    · rintro _ ⟨⟨t', ρ'⟩, ⟨-, hρ'⟩, rfl⟩
      exact ⟨a, t', ρ', hρ', rfl⟩
    · exact (continuous_snd.smul ((T.contDiff_coe a.1).continuous.comp (continuous_fst.prodMk
        ((b.isBraidPath.1 a).continuous.comp continuous_snd)))).continuousOn
    set w : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ⟨strandCurve T (b.perm.onStrands a) 0,
        (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T (b.perm.onStrands a)) 0 (1 : ℝ)⟩
    have hw : w ∈ (cable T k).tangents := ⟨b.perm.onStrands a, 0, 1, one_pos, rfl⟩
    obtain ⟨a₁, ha₁, hq⟩ := E.crosses_standard'.2.1 w hw
    obtain ⟨a₂, ha₂, hq'⟩ := D.crosses_standard'.2.1 w hw
    set p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := w.proj
    have hp : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f y = y := fun y =>
      hfs y (Or.inr (norm_eq_of_mem_sphere y))
    refine ⟨_, hq, _, mem_image_of_mem _ hq', ?_, ?_, (innerSL ℝ (p : EuclideanSpace ℝ (Fin 4))
      : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ), ?_, ?_, ?_⟩
    · show tangentMap (𝓡 4) (𝓡 4) f (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap w) = _
      rw [← tangentMap_comp_at w (f.mdifferentiable (by simp) _)
        (Ball.standard.mdifferentiableAt_sphereMap w.proj)]
      exact congrArg (fun F => tangentMap (𝓡 3) (𝓡 4) F w) (funext hp)
    · refine ⟨(0, 1), ⟨trivial, by norm_num⟩, ?_⟩
      show (1 : ℝ) • (T a.1 (0, b.path a 1) : EuclideanSpace ℝ (Fin 4)) =
        (T (b.perm.onStrands a).1 ((b.perm.onStrands a).direction * 0,
          (b.perm.onStrands a).point) : EuclideanSpace ℝ (Fin 4))
      rw [one_smul, mul_zero, (b.isBraidPath.2.1 a).2]
      rfl
    · show ⟪(p : EuclideanSpace ℝ (Fin 4)), _⟫ = (0 : ℝ)
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
        ((range_mvfderiv_subtypeVal (n := 3) p).le ⟨w.snd, rfl⟩)
    · show 0 < ⟪(p : EuclideanSpace ℝ (Fin 4)),
        mfderiv (𝓡 4) (𝓡 4) _root_.id (p : EuclideanSpace ℝ (Fin 4)) a₁⟫
      rw [mfderiv_id]
      exact lt_of_lt_of_eq ha₁ (real_inner_comm (p : EuclideanSpace ℝ (Fin 4)) a₁)
    · show 0 < ⟪(p : EuclideanSpace ℝ (Fin 4)), mfderiv (𝓡 4) (𝓡 4) f (p : EuclideanSpace ℝ (Fin 4))
        (mfderiv (𝓡 4) (𝓡 4) _root_.id (p : EuclideanSpace ℝ (Fin 4)) a₂)⟫
      rw [mfderiv_id, mfderiv_eq_fderiv]
      exact lt_of_lt_of_eq ha₂ ((real_inner_comm _ _).trans (inner_fderiv_of_norm_eq
        ((f.contMDiff.contDiff).differentiable (by simp) _) hfn (hp p) a₂).symm)
  have hB : ∀ {c : ℝ}, f '' closedBall 0 c = closedBall 0 c := fun {c} => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_closedBall_zero_iff, hfn]
      exact mem_closedBall_zero_iff.1 hy
    · intro hx
      obtain ⟨y, rfl⟩ := f.surjective x
      refine ⟨y, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rw [← hfn]
      exact mem_closedBall_zero_iff.1 hx
  have himg : ∀ φ : Ball (Manifold.Orientation.euclidean 4), (∀ p ∈ closedBall
      (0 : EuclideanSpace ℝ (Fin 4)) 1, φ.toFun p = (1 / 2 : ℝ) • p) →
      φ.image = closedBall 0 (1 / 2) := fun φ hφ => by
    refine (image_congr hφ).trans ?_
    rw [image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero,
      Real.norm_of_nonneg (by norm_num), mul_one]
  refine ((A.of_evaluate_eq_of_isCarriedTo D E (f := f) (e := Equiv.ofUnique (Fin 1) Unit)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨hfc, hff, hfn', fun j => ?_, fun j p => ?_,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun _ => (cable T k).isMappedTo_refl⟩
    hfo hB (fun p hp => hfs p (Or.inr (mem_sphere_zero_iff_norm.1 hp)))
    (d := fun _ => d) (v := fun _ => v) (d' := fun _ => d) (v' := fun _ => v)
    fun j => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
    (by rw [koszulSign_of_subsingleton, Units.val_one, one_smul])).symm
  · rw [Subsingleton.elim j 0, himg _ hball, hB]
    exact (himg _ hEb).symm
  · have hp1 := sphere_subset_closedBall p.2
    rw [Subsingleton.elim j 0]
    show f ((D.ball 0).toFun p) = (E.ball ()).toFun p
    rw [hball p hp1, hEb p hp1, hfs _ (Or.inl ?_)]
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by norm_num)]

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}

namespace HandleChart

/-- Cores with a smaller ball are standard, with a diagram that fixes every label. -/
theorem IsCores.exists_isStandard (h : IsHandleMaps o T g η) {r' r : ℝ}
    {C' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC' : H.IsCores r' C') (hr : r ∈ Ioo (0 : ℝ) 1) (hlt : r' < r) :
    ∃ D : Diagram (fun _ : Fin 1 => cable T k) (cable T k), H.IsStandard r D C' ∧
      ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
        DirectSum.of (fun p => A.space (cable T k) p) (D.surface.degree N fun _ => d)
            (A.evaluate D (fun _ => d) fun _ => v) =
          DirectSum.of (fun p => A.space (cable T k) p) d v := by
  obtain ⟨hr', hCb, hCc, hCf, hCn⟩ := hC'
  have hle : 2 - r ≤ 2 - r' := by linarith
  have hq : r' / r < 1 := (div_lt_one hr.1).2 hlt
  have hin : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r' →
      H a.1 (w, a.point) ∉ (fun x => g (r • x)) '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        ‖w‖ ≤ 2 - r := fun a w hw hx => not_lt.1 fun h' =>
    hx (H.mem_image_ball a.1 hr.1 hr.2 h' (by linarith [hr'.1]) a.norm_point_lt)
  obtain ⟨D, hD⟩ := H.exists_isStandard_of_outside h hr (k := k) C'
    (by
      rintro j _ ⟨p, hp, rfl⟩
      refine ⟨(r' / r) • p, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr'.1.le hr.1.le)]
        exact (mul_le_of_le_one_right (div_nonneg hr'.1.le hr.1.le)
          (mem_closedBall_zero_iff.1 hp)).trans_lt hq
      · show g (r • (r' / r) • p) = _
        rw [Subsingleton.elim j 0, hCb p hp, smul_smul, mul_div_cancel₀ _ hr.1.ne'])
    (fun x hx => by
      rw [hCc]
      constructor
      · rintro ⟨a, w, hw, rfl⟩
        exact ⟨a, w, hin a w hw hx, rfl⟩
      · rintro ⟨a, w, hw, rfl⟩
        exact ⟨a, w, hw.trans hle, rfl⟩)
    (fun q hq => by
      rw [hCf]
      constructor
      · rintro ⟨a, w, u, v, hw, hpos, rfl⟩
        exact ⟨a, w, u, v, hin a w hw hq, hpos, rfl⟩
      · rintro ⟨a, w, u, v, hw, hpos, rfl⟩
        exact ⟨a, w, u, v, hw.trans hle, hpos, rfl⟩)
    fun x hx => by
      rw [hCn]
      constructor
      · rintro ⟨a, w, hw, rfl⟩
        exact ⟨a, w, hin a w hw hx, rfl⟩
      · rintro ⟨a, w, hw, rfl⟩
        exact ⟨a, w, hw.trans hle, rfl⟩
  obtain ⟨hDc, hDn⟩ := hD.surface_eq_of_swept h hr'.1 (c := fun a _ => a.point)
    (fun a _ => a.norm_point_lt) hCc hCn
  have hrad : (D.reindex (Equiv.ofUnique Unit (Fin 1))).IsRadial := by
    refine ⟨r' / r, div_pos hr'.1 hr.1, hq, fun p hp => ?_, ?_, ?_⟩
    · have hs : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
          r • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y hy => by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
        exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hy)).trans hr.2.le
      show (D.ball 0).toFun p = _
      refine smul_right_injective (EuclideanSpace ℝ (Fin 4)) hr.1.ne' (h.injOn_ball
        (hs _ (ball_subset_closedBall (D.image_subset' 0 (mem_image_of_mem _ hp))))
        (hs _ ?_) ?_)
      · rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr'.1.le hr.1.le)]
        exact (mul_le_of_le_one_right (div_nonneg hr'.1.le hr.1.le)
          (mem_closedBall_zero_iff.1 hp)).trans hq.le
      · show g (r • (D.ball 0).toFun p) = g (r • (r' / r) • p)
        rw [← hD.2.1 0 p hp, hCb p hp, smul_smul, mul_div_cancel₀ _ hr.1.ne']
    · refine hDc.trans ?_
      ext x
      constructor
      · rintro ⟨a, t, ρ, hρ, rfl⟩
        exact ⟨_, mem_carrier_cable.2 ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
      · rintro ⟨p, hp, ρ, hρ, rfl⟩
        obtain ⟨a, t, rfl⟩ := mem_carrier_cable.1 hp
        exact ⟨a, t, ρ, hρ, rfl⟩
    · refine hDn.trans ?_
      ext x
      constructor
      · rintro ⟨a, t, ρ, hρ, rfl⟩
        exact ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
      · rintro ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
        exact ⟨a, t, ρ, hρ, rfl⟩
  exact ⟨D, hD, fun d v => (A.of_evaluate_reindex D _
    (fun a b hab => absurd (Subsingleton.elim a b) hab.ne) (fun _ => d) fun _ => v).symm.trans
    (A.evaluate_radial' _ hrad d v)⟩

/-- **The radius of the ball of the cores does not matter.** -/
theorem IsCores.mk_eq_of_lt (h : IsHandleMaps o T g η) {r' r : ℝ}
    {C' C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC' : H.IsCores r' C') (hC : H.IsCores r C) (hlt : r' < r) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    (SkeinModule.mk ⟨1, fun _ => cable T k, C', fun _ => d, fun _ => v⟩ : SkeinModule A o _) =
      SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => d, fun _ => v⟩ := by
  obtain ⟨D, hD, he⟩ := hC'.exists_isStandard (A := A) h hC.1 hlt
  rw [hD.mk_eq h hC, ← SkeinModule.oneBallClass_of C, ← SkeinModule.oneBallClass_of C]
  exact congrArg _ (he d v)

/-- **The braid relation.**  The cores labelled by a class and by its image under a braid
cobordism have the same class in the skein lasagna module. -/
theorem IsCores.mk_evaluate_isBraid (h : IsHandleMaps o T g η) {r : ℝ}
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C) (b : CableBraid k)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    (SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => d, fun _ => v⟩ : SkeinModule A o _) =
      SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => E.surface.degree N fun _ => d,
        fun _ => A.evaluate E (fun _ => d) fun _ => v⟩ := by
  have hr := hC.1
  obtain ⟨C', hC'⟩ := H.exists_isCores h k (r := r / 2) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨Φ, hΦ, hΦb⟩ := b.exists_motion
  obtain ⟨G, D, hD, ⟨ψ, hψ⟩, hball, hcar, hn⟩ := hC'.exists_swept h hr b hΦ hΦb
  rw [← hC'.mk_eq_of_lt h hC (by linarith [hr.1]), hψ.mk_eq, hD.mk_eq h hC,
    ← SkeinModule.oneBallClass_of C, ← SkeinModule.oneBallClass_of C]
  exact congrArg _ (hE.of_evaluate_eq_swept hΦ hΦb D hball hcar hn d v)

end HandleChart

end Lasagna

end
