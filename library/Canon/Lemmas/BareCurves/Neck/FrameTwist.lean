/-
Frames along the boundary of a curve that are turned in their normal planes.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryFrames
import Canon.Lemmas.BareCurves.Linear.FrameSigns
import Canon.Lemmas.BareCurves.Neck.AdaptedSection
import Canon.Lemmas.Manifold.FrameRotationMap

/-!
# Twists of adapted frames

The last two vectors of the frames along the boundary of a curve may be turned, together with the
section that shows that a rotation is adapted to them.  A full turn changes the sign of a frame, so
the signs near two points of the curve may be changed independently of each other.

## Main results

* `BareCurves.IsSpinTest.sign_rotationLoop`: the sign of a full turn.
* `BareCurves.IsAdaptedWith.turn`: the rotation is adapted to the turned frames, too.
* `BareCurves.IsAdaptedWith.exists_twist`: frames whose signs change near one point only.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {s : ∀ x y : OrientedFrameBundle o, Path x y → ℤˣ}

/-- One full turn of the last two vectors of a frame changes its sign. -/
theorem IsSpinTest.sign_rotationLoop (hc : IsSpinTest closes) (hs : VanKampen.IsCocycleOn univ s)
    (hsc : ∀ c, closes c ↔ s _ _ (FundamentalGroup.circleLoop c) = 1) (F : OrientedFrameBundle o)
    (h : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 2) :
    s _ _ (FundamentalGroup.circleLoop (OrientedFrameBundle.rotationLoop F _ _ h)) = -1 := by
  refine Int.units_ne_iff_eq_neg.1 fun h1 => ?_
  have h2 : closes (.const Circle F) :=
    (hsc _).2 (hs.of_forall_eq_const (mem_univ F) _ fun _ => rfl)
  have h3 := (hc.turn (.const Circle F) (OrientedFrameBundle.rotationLoop F _ _ h) 1 fun z => by
    rw [zpow_one]
    rfl).1 ((hsc _).2 h1)
  exact Int.not_even_one (h3.1 h2)

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : EndoField E X} {u : S → X} {Z : Set S} {I : S → E →L[ℝ] E}
  {f f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} {n : S → E}

/-- A rotation that is adapted to frames is adapted to the turned frames, too. -/
theorem IsAdaptedWith.turn (hA : IsAdaptedWith J u i Z I f n) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) {a b : S → ℝ} (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ a)
    (hb : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ b) (hab : ∀ p, a p * a p + b p * b p = 1)
    (h1 : ∀ p, frameVector (E := E) i (f' p) 1 =
      a p • frameVector i (f p) 1 + b p • frameVector i (f p) 2)
    (h2 : ∀ p, frameVector (E := E) i (f' p) 2 =
      -b p • frameVector i (f p) 1 + a p • frameVector i (f p) 2) :
    IsAdaptedWith J u i Z I f' fun p => a p • n p + b p • structureAt J (u p) (n p) := by
  have hJ := structureAt_structureAt hu.isAlmostComplexStructure
  refine ⟨hA.closed, fun p => ?_, contMDiff_field_add (isSmoothAlong_smul ha hA.isSmoothAlong)
    (isSmoothAlong_smul hb (isSmoothAlong_structureAt hu hA.isSmoothAlong)), fun p => ⟨fun h => ?_,
      ?_⟩, fun p => ?_⟩
  · simp only [h1, h2, map_add, map_smul, hA.turn_frame, map_neg, (hI.2 p _).2.1]
    module
  · refine (hA.turn_section p).1 ?_
    have h3 := congrArg (fun v => a p • v - b p • structureAt J (u p) v) h
    simp only [map_add, map_smul, hJ, map_zero, smul_zero, sub_zero] at h3
    rw [← one_smul ℝ (n p), ← hab, ← h3]
    module
  · simp only [map_add, map_smul, (hI.2 p _).2.2, (hA.turn_section p).2]
  · have h3 : frameVector i (f' p) 1 - structureAt J (u p) (frameVector i (f' p) 2) =
        a p • (frameVector i (f p) 1 - structureAt J (u p) (frameVector i (f p) 2)) +
          b p • structureAt J (u p)
            (frameVector i (f p) 1 - structureAt J (u p) (frameVector i (f p) 2)) := by
      simp only [h1, h2, map_add, map_smul, map_sub, hJ]
      module
    simp only [h3, hA.boundary, map_add, map_smul, (hI.2 p _).2.2, map_neg]
    module

variable [BorderedRiemannSurface S] [CompactSpace S] {t : (𝓡∂ 2).boundary S → ℤˣ}

/-- Adapted frames and their section may be turned so that the signs of the frames change near one
point, but not near another. -/
theorem IsAdaptedWith.exists_twist (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes)
    (hs : VanKampen.IsCocycleOn univ s)
    (hsc : ∀ c, closes c ↔ s _ _ (FundamentalGroup.circleLoop c) = 1)
    (hI : IsNormalRotation J u I) (hf : IsFrameFor (E := E) i closes u f)
    (hA : IsAdaptedWith J u i Z I f n) (ht : VanKampen.IsPotentialAlong s f t) {p q : S}
    (hpq : p ≠ q) : ∃ f' n' t', IsFrameFor (E := E) i closes u f' ∧ IsAdaptedWith J u i Z I f' n' ∧
      VanKampen.IsPotentialAlong s f' t' ∧
      (∀ᶠ x in 𝓝 p, n' x = n x ∧ ∀ h, f' ⟨x, h⟩ = f ⟨x, h⟩ ∧ t' ⟨x, h⟩ = t ⟨x, h⟩) ∧
      ∀ᶠ x in 𝓝 q, n' x = n x ∧ ∀ h, f' ⟨x, h⟩ = f ⟨x, h⟩ ∧ t' ⟨x, h⟩ = -t ⟨x, h⟩ := by
  have he : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 2 := by simp
  obtain ⟨χ, hp, hq, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2) (n := ⊤)
    (isClosed_singleton (x := p)) (isClosed_singleton (x := q)) (disjoint_singleton.2 hpq)
  rw [nhdsSet_singleton] at hp hq
  have hχ : Continuous χ := χ.contMDiff.continuous
  -- the turns of the frames, as a homotopy
  let F : C(unitInterval × (𝓡∂ 2).boundary S, OrientedFrameBundle o) :=
    (OrientedFrameBundle.rotationMap _ _ he).comp
      ⟨fun x => (Circle.exp (2 * Real.pi * (x.1 * χ x.2)), f x.2), by fun_prop⟩
  have hF (x) : F x = OrientedFrameBundle.rotationLoop (f x.2) _ _ he
    (Circle.exp (2 * Real.pi * (x.1 * χ x.2))) := rfl
  let f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o) := F.comp ⟨fun x => (1, x), by fun_prop⟩
  have hf' (x) : f' x = OrientedFrameBundle.rotationLoop (f x) _ _ he
      (Circle.exp (2 * Real.pi * χ x)) :=
    (hF (1, x)).trans (by simp)
  let G : f.Homotopy f' := ⟨F, fun x => (hF _).trans (by
    simp [OrientedFrameBundle.rotationLoop_one]), fun x => rfl⟩
  have ht' : VanKampen.IsPotentialAlong s f' fun x => t x * s _ _ (G.evalAt x) :=
    ht.of_homotopy hs G
  have h0 (r : ℝ) : ((Circle.exp r : Circle) : ℂ).re = Real.cos r := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h1 (r : ℝ) : ((Circle.exp r : Circle) : ℂ).im = Real.sin r := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine ⟨f', _, _, ⟨fun x => ?_, (exists_isPotentialAlong_iff hs hsc f').1 ⟨_, ht'⟩⟩,
    hA.turn hu hI (a := fun x => Real.cos (2 * Real.pi * χ x))
      (b := fun x => Real.sin (2 * Real.pi * χ x)) ?_ ?_ (fun x => ?_) (fun x => ?_) fun x => ?_,
    ht', ?_, ?_⟩
  · have h2 := hf.1 x
    rw [hf', frameVector_rotationLoop]
    exact h2
  · exact Real.contDiff_cos.contMDiff.comp (contMDiff_const.mul χ.contMDiff)
  · exact Real.contDiff_sin.contMDiff.comp (contMDiff_const.mul χ.contMDiff)
  · nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * χ x)]
  · rw [hf', frameVector_rotationLoop, h0, h1]
    rfl
  · rw [hf', frameVector_rotationLoop, h0, h1]
    rfl
  · filter_upwards [hp] with x hx
    refine ⟨by simp [hx], fun h => ⟨?_, ?_⟩⟩
    · rw [hf', hx]
      simp [OrientedFrameBundle.rotationLoop_one]
    · refine (congrArg (t ⟨x, h⟩ * ·) (hs.of_forall_eq_const (mem_univ (f ⟨x, h⟩)) _
        fun τ => (hF _).trans ?_)).trans (mul_one _)
      simp [hx, OrientedFrameBundle.rotationLoop_one]
  · filter_upwards [hq] with x hx
    refine ⟨by simp [hx], fun h => ⟨?_, ?_⟩⟩
    · rw [hf', hx]
      simp [OrientedFrameBundle.rotationLoop_one]
    · refine (congrArg (t ⟨x, h⟩ * ·) ((VanKampen.congr_of_forall_eq s _ _
        fun τ => (hF _).trans ?_).trans (hc.sign_rotationLoop hs hsc (f ⟨x, h⟩) he))).trans
          (mul_neg_one _)
      rw [hx, mul_one]
      rfl

end

end BareCurves

end
