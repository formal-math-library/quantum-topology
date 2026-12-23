import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Canon.Slope.BoundarySlope

/-!
# Curves of a given slope on the boundary torus

A curve on the standard torus of the slope of `p μ + q λ` has lifts that grow by `q` and `p` turns;
read on the boundary torus of a `Knot.Tube` of a knot, with the coordinates kept or both inverted,
it is a curve of slope `p / q` in the sense of `Knot.Tube.IsSlopeCurve`.
-/

noncomputable section

open Set Topology unitInterval
open scoped Manifold Real

namespace Knot

/-- A map of the circle homotopic to the `q`-th power has a lift growing by `q` turns per turn. -/
theorem exists_lift_of_homotopic_zpow {c : C(Circle, Circle)} {q : ℤ}
    (h : (⟨fun z => z ^ q, by fun_prop⟩ : C(Circle, Circle)).Homotopic c) :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ t, Circle.exp (a t) = c (Circle.exp t)) ∧
      ∀ t, a (t + 2 * π) = a t + q * (2 * π) := by
  obtain ⟨H⟩ := h
  let H' : C(I × ℝ, Circle) := ⟨fun x => H (x.1, Circle.exp x.2), by fun_prop⟩
  let a₀ : C(ℝ, ℝ) := ⟨fun t => q * t, by fun_prop⟩
  have h₀ : ∀ t, H' (0, t) = Circle.exp (a₀ t) := fun t => by
    change H (0, Circle.exp t) = Circle.exp (q * t)
    rw [H.apply_zero]
    change Circle.exp t ^ q = Circle.exp (q * t)
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  let G := Circle.isCoveringMap_exp.liftHomotopy H' a₀ h₀
  have hG : ∀ x, Circle.exp (G x) = H' x := fun x =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H' a₀ h₀) x
  have hG0 : ∀ t, G (0, t) = q * t := fun t =>
    Circle.isCoveringMap_exp.liftHomotopy_zero H' a₀ h₀ t
  refine ⟨fun t => G (1, t), by fun_prop, fun t => (hG _).trans (H.apply_one _), fun t => ?_⟩
  have key : (fun x : I × ℝ => G (x.1, x.2 + 2 * π)) = fun x => G x + q * (2 * π) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun x => ?_)
      (0, 0) ?_
    · simp only [Function.comp_apply]
      rw [hG, Circle.exp_add, hG, (Circle.exp_eq_one).2 ⟨q, rfl⟩, mul_one]
      simp [H', Circle.periodic_exp x.2]
    · simp only [hG0]
      ring
  exact congr_fun key (1, t)

/-- A subset of the slope of `p μ + q λ` is an embedded circle whose two coordinates are homotopic
to the `q`-th and the `p`-th powers. -/
theorem exists_parametrisation_of_isRepresentedBy {p q : ℤ} {h : IsCoprime p q}
    {C : Set Canon.Torus} (hC : (Canon.Slope.ofCoprime p q h).IsRepresentedBy C) :
    ∃ c : C(Circle, Canon.Torus), Function.Injective c ∧ range c = C ∧
      (⟨fun z => z ^ q, by fun_prop⟩ : C(Circle, Circle)).Homotopic (ContinuousMap.fst.comp c) ∧
      (⟨fun z => z ^ p, by fun_prop⟩ : C(Circle, Circle)).Homotopic (ContinuousMap.snd.comp c) := by
  obtain ⟨_, hmk⟩ := hC
  obtain ⟨g, hg, himg⟩ := Canon.slopeSetoid.symm' (Quotient.exact hmk)
  refine ⟨(g : C(Canon.Torus, Canon.Torus)).comp (Canon.torusCurve p q),
    g.injective.comp (Canon.torusCurve_injective h), ?_, ?_, ?_⟩
  · simp only at himg
    rw [← himg, ← range_comp]
    rfl
  · exact (hg.homotopic_comp ContinuousMap.fst).comp
      (ContinuousMap.Homotopic.refl (Canon.torusCurve p q))
  · exact (hg.homotopic_comp ContinuousMap.snd).comp
      (ContinuousMap.Homotopic.refl (Canon.torusCurve p q))

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The boundary parametrisation of a component of a tube with both angles raised to the power
`s`. -/
def boundaryParam (T : Tube L) (i : Fin n) (s : ℤ) (p : Canon.Torus) : M :=
  T.circleTube i (p.1 ^ s, ((p.2 ^ s : Circle) : ℂ))

/-- The boundary parametrisation at a pair of angles. -/
theorem boundaryParam_exp (T : Tube L) (i : Fin n) (s : ℤ) (u v : ℝ) :
    T.boundaryParam i s (Circle.exp u, Circle.exp v) =
      T i (s * u, Complex.exp (((s : ℝ) * v : ℝ) * Complex.I)) := by
  rw [boundaryParam, ← Circle.exp_zsmul, ← Circle.exp_zsmul, circleTube_exp, Circle.coe_exp,
    zsmul_eq_mul, zsmul_eq_mul]

/-- With exponent `1` or `-1` the boundary parametrisation is injective. -/
theorem injective_boundaryParam (T : Tube L) (i : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Function.Injective (T.boundaryParam i s) := fun p p' h => by
  have h' := T.injective_circleTube i h
  simp only [Prod.mk.injEq, Circle.coe_inj] at h'
  rcases hs with rfl | rfl <;> simpa [Prod.ext_iff] using h'

/-- With exponent `1` or `-1` the image of the boundary parametrisation is the boundary torus. -/
theorem range_boundaryParam (T : Tube L) (i : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    range (T.boundaryParam i s) = T.boundaryTorus i := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩, rfl⟩
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    let z : Circle := ⟨w, by simpa [Submonoid.unitSphere] using hw⟩
    refine ⟨(Circle.exp t ^ s, z ^ s), ?_⟩
    have hz : (z : ℂ) = w := rfl
    rcases hs with rfl | rfl <;> simp [boundaryParam, hz]

/-- A curve of the slope of `p μ + q λ`, carried to the boundary torus with the coordinates kept
or both inverted, is a curve of slope `p / q` there. -/
theorem isSlopeCurve_image_of_isRepresentedBy (T : Tube L) (i : Fin n) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {p q : ℤ} {h : IsCoprime p q} {C : Set Canon.Torus}
    (hC : (Canon.Slope.ofCoprime p q h).IsRepresentedBy C) :
    T.IsSlopeCurve i (T.boundaryParam i s '' C) p q := by
  obtain ⟨c, hci, rfl, hc₁, hc₂⟩ := exists_parametrisation_of_isRepresentedBy hC
  obtain ⟨a, ha, hea, hpa⟩ := exists_lift_of_homotopic_zpow hc₁
  obtain ⟨b, hb, heb, hpb⟩ := exists_lift_of_homotopic_zpow hc₂
  have hc : ∀ t, T i ((s : ℝ) * a (s * t), Complex.exp (((s : ℝ) * b (s * t) : ℝ) * Complex.I)) =
      T.boundaryParam i s (c (Circle.exp (s * t))) := fun t => by
    rw [← T.boundaryParam_exp i s]
    exact congrArg _ (Prod.ext (hea _) (heb _))
  refine ⟨h, fun t => s * a (s * t), fun t => s * b (s * t), by fun_prop, by fun_prop,
    fun t => ?_, fun t => ?_, fun u t e => ?_, ?_⟩
  · rcases hs with rfl | rfl
    · simpa using hpa t
    · have := hpa (-t - 2 * π)
      simp only [sub_add_cancel] at this
      push_cast
      ring_nf at this ⊢
      linarith
  · rcases hs with rfl | rfl
    · simpa using hpb t
    · have := hpb (-t - 2 * π)
      simp only [sub_add_cancel] at this
      push_cast
      ring_nf at this ⊢
      linarith
  · obtain ⟨m, hm⟩ :=
      Circle.exp_eq_exp.1 (hci (T.injective_boundaryParam i hs
          ((hc u).symm.trans (e.trans (hc t)))))
    rcases hs with rfl | rfl
    · exact ⟨m, by push_cast at hm; linarith⟩
    · exact ⟨-m, by push_cast at hm ⊢; linarith⟩
  · rw [← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      refine ⟨s * t, (hc _).trans ?_⟩
      rcases hs with rfl | rfl <;> simp
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, (hc t).symm⟩

end Tube

namespace Tube

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A surface whose boundary circles have slope `p / q` on a preferred tame tube is carried to
one with slope curves `p / q` on a zero-framed tube. -/
theorem hasSlopeCurves_image (T : Tube K)
    {τ : Canon.SolidTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : Canon.IsTube τ)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (e : Canon.knotExterior τ ≃ₜ ↥T.exterior)
    (he : ∀ x : Canon.Torus, (e (hτ.isTubeFamily.boundaryTorus () x) : Metric.sphere _ _) =
      T 0 (Complex.arg ((x.1 ^ s : Circle) : ℂ), ((x.2 ^ s : Circle) : ℂ)))
    {S : Set (Canon.knotExterior τ)} {p q : ℤ} {h : IsCoprime p q}
    (hne : (hτ.isTubeFamily.boundaryTorus () ⁻¹' S).Nonempty)
    (hrep : ∀ x ∈ hτ.isTubeFamily.boundaryTorus () ⁻¹' S,
      (Canon.Slope.ofCoprime p q h).IsRepresentedBy
        (connectedComponentIn (hτ.isTubeFamily.boundaryTorus () ⁻¹' S) x)) :
    T.HasSlopeCurves (Subtype.val '' (e '' S)) p q := by
  set P := hτ.isTubeFamily.boundaryTorus () ⁻¹' S
  set Φ := T.boundaryParam 0 s
  have hΦ : ∀ x, Φ x = (e (hτ.isTubeFamily.boundaryTorus () x)).1 := fun x => (he x).symm
  have hset : Subtype.val '' (e '' S) ∩ T.boundaryTorus 0 = Φ '' P := by
    rw [← T.range_boundaryParam 0 hs]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, ⟨y, hy, rfl⟩, hyx⟩, x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      change _ ∈ S
      rwa [← e.injective (Subtype.ext (hyx.trans (hΦ x)))]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨_, ⟨_, hx, rfl⟩, (hΦ x).symm⟩, x, rfl⟩
  have hval : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hemb : IsEmbedding Φ :=
    (Continuous.isClosedEmbedding
      ((T.isOpenEmbedding_circleTube 0).continuous.comp
        ((continuous_fst.zpow s).prodMk
          (hval.comp (continuous_snd.zpow s))))
      (T.injective_boundaryParam 0 hs)).isEmbedding
  rw [HasSlopeCurves, hset]
  refine ⟨hne.image Φ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hcomp : connectedComponentIn (Φ '' P) (Φ x) = Φ '' connectedComponentIn P x := by
    refine Subset.antisymm ?_ ?_
    · have hsub : connectedComponentIn (Φ '' P) (Φ x) ⊆ Φ '' P := connectedComponentIn_subset _ _
      have himg : Φ '' (P ∩ Φ ⁻¹' connectedComponentIn (Φ '' P) (Φ x)) =
          connectedComponentIn (Φ '' P) (Φ x) := by
        rw [image_inter_preimage, inter_eq_right.2 hsub]
      have hpre : IsPreconnected (P ∩ Φ ⁻¹' connectedComponentIn (Φ '' P) (Φ x)) := by
        rw [← hemb.isInducing.isPreconnected_image, himg]
        exact isPreconnected_connectedComponentIn
      conv_lhs => rw [← himg]
      exact image_mono (hpre.subset_connectedComponentIn
        ⟨hx, mem_connectedComponentIn (mem_image_of_mem Φ hx)⟩ inter_subset_left)
    · exact (isPreconnected_connectedComponentIn.image Φ hemb.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem Φ (mem_connectedComponentIn hx))
          (image_mono (connectedComponentIn_subset _ _))
  rw [hcomp]
  exact T.isSlopeCurve_image_of_isRepresentedBy 0 hs (hrep x hx)

end Tube

end Knot
