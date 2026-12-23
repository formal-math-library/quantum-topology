/-
The arcs of a link of an oriented marked surface carry no half twist.
-/
import Canon.Skein.MarkedLink
import Canon.Lemmas.Manifold.BoundaryDirection
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Skein.TangleStack
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Arcs without half twists

The components with end points of a link of a marked surface `(F, B)` are framed arcs which can be
deformed, with fixed ends, into arcs with framing parallel to `F`.  On an oriented surface this
excludes half twists: the framings at the two end points of such an arc determine each other.  Two
arcs with the same framed first end point whose second end point is the same too cannot have
opposite framings there.

The reason is that a band which lies flat over an oriented surface keeps its orientation.  It
enters the surface at its first end and leaves it at its second, so it crosses the boundary in the
direction of the boundary orientation at one end and against it at the other.

## Main results

* `Checks.MarkedHalfTwist.frameSign_mul_pos`: a band which is immersed in an oriented surface has
  the same orientation everywhere.
* `Checks.MarkedHalfTwist.sign_mul_bandDeriv_ends_neg`: it runs through its two ends in opposite
  directions of the boundary.
* `Checks.MarkedHalfTwist.not_forall_apply_one_eq_neg`: **no half twists** in the arcs of the
  links of an oriented marked surface.
-/

open Set Filter Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Checks.MarkedHalfTwist

open Skein Manifold.BoundaryDirection

/-- The plane, as the model vector space of surfaces. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The determinant of a linear map from the plane `ℝ × ℝ` to the model plane. -/
def planeDet (L : ℝ × ℝ →L[ℝ] Plane) : ℝ :=
  L (1, 0) 0 * L (0, 1) 1 - L (0, 1) 0 * L (1, 0) 1

/-- The determinant is that of the images of the two coordinate vectors. -/
theorem planeDet_eq (L : ℝ × ℝ →L[ℝ] Plane) : planeDet L = stdPlane.det ![L (1, 0), L (0, 1)] := by
  rw [stdPlane_det]
  rfl

/-- The determinant is multiplicative. -/
theorem planeDet_comp (A : Plane →L[ℝ] Plane) (L : ℝ × ℝ →L[ℝ] Plane) :
    planeDet (A.comp L) = A.det * planeDet L := by
  rw [planeDet_eq, planeDet_eq, ContinuousLinearMap.det, ← Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The determinant is continuous. -/
theorem continuous_planeDet : Continuous planeDet := by
  unfold planeDet
  fun_prop

/-- An injective linear map of planes has a nonzero determinant. -/
theorem planeDet_ne_zero {L : ℝ × ℝ →L[ℝ] Plane} (h : Function.Injective L) : planeDet L ≠ 0 := by
  intro h0
  have key : ∀ x y : ℝ, L (x, y) = 0 → x = 0 ∧ y = 0 := fun x y hxy =>
    Prod.mk_eq_zero.1 (h (hxy.trans L.map_zero.symm))
  have e : ∀ x y : ℝ, L (x, y) = x • L (1, 0) + y • L (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hc : ∀ i, L (L (0, 1) i, -L (1, 0) i) = 0 := fun i => by
    rw [e]
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    unfold planeDet at h0
    fin_cases i <;> fin_cases k <;> simp <;> linarith
  have h1 : L (0, 1) = 0 := by
    ext i
    exact (key _ _ (hc i)).1
  exact one_ne_zero (key 0 1 h1).2

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The differential of a map of the rectangle `[0, 1] × [-1, 1]` to a surface. -/
def bandDeriv (f : ℝ × ℝ → F) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] Plane :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f bandRect p

/-- The signed area of the frame of the rectangle `[0, 1] × [-1, 1]` under a map to a surface with
an orientation `o`.  It is measured in the preferred charts, against an orientation `w` of the
model plane; only its sign matters, and only up to one global sign. -/
def frameSign (o : Manifold.Orientation (𝓡∂ 2) F)
    (w : _root_.Orientation ℝ Plane (Fin (finrank ℝ Plane))) (f : ℝ × ℝ → F) (p : ℝ × ℝ) : ℝ :=
  o.sign w (f p) * planeDet (bandDeriv f p)

/-- The orientation of an immersed band does not change near a point. -/
theorem eventually_frameSign_mul_pos (o : Manifold.Orientation (𝓡∂ 2) F)
    (w : _root_.Orientation ℝ Plane (Fin (finrank ℝ Plane))) {f : ℝ × ℝ → F}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f bandRect)
    (hinj : ∀ p ∈ bandRect, Function.Injective (bandDeriv f p)) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    ∀ᶠ q in 𝓝[bandRect] p, 0 < frameSign o w f p * frameSign o w f q := by
  set D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] Plane) := inTangentCoordinates 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) id f
    (fun q => mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f bandRect q) p
  have hfc := (hf p hp).continuousWithinAt
  have hD : ContinuousWithinAt D bandRect p :=
    ((hf p hp).mfderivWithin_const (m := 0) (by simp) hp
      TangleStack.uniqueMDiffOn_bandRect).continuousWithinAt
  -- the differential in the chart at `f p` is the differential followed by a change of charts
  have hDeq : ∀ q, f q ∈ (chartAt (EuclideanHalfSpace 2) (f p)).source →
      D q = (tangentCoordChange (𝓡∂ 2) (f q) (f p) (f q)).comp (bandDeriv f q) := fun q hq => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hq₀ : q ∈ (chartAt (ℝ × ℝ) p).source := by
      rw [chartAt_self_eq]
      exact mem_univ _
    rw [show D q = _ from inTangentCoordinates_eq id f _ hq₀ hq]
    simp
    rfl
  have hsrc : ∀ᶠ q in 𝓝[bandRect] p, f q ∈ (chartAt (EuclideanHalfSpace 2) (f p)).source :=
    hfc.eventually ((chartAt (EuclideanHalfSpace 2) (f p)).open_source.mem_nhds
      (mem_chart_source _ (f p)))
  have hDp : D p = bandDeriv f p := by
    rw [hDeq p (mem_chart_source _ (f p))]
    exact ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source (f p))
  have hpos : ∀ᶠ q in 𝓝[bandRect] p, 0 < planeDet (bandDeriv f p) * planeDet (D q) := by
    have hc : ContinuousWithinAt (fun q => planeDet (bandDeriv f p) * planeDet (D q)) bandRect p :=
      continuousWithinAt_const.mul (continuous_planeDet.continuousAt.comp_continuousWithinAt hD)
    refine hc.eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [hDp]
    exact mul_self_pos.2 (planeDet_ne_zero (hinj p hp))
  filter_upwards [hsrc, hpos, hfc.eventually (o.eventually_sign_mul_det_pos w (f p))]
    with q h1 h2 h3
  rw [hDeq q h1, planeDet_comp] at h2
  have h4 := mul_pos h2 h3
  refine pos_of_mul_pos_left (b := (tangentCoordChange (𝓡∂ 2) (f q) (f p) (f q)).det ^ 2) ?_
    (sq_nonneg _)
  unfold frameSign
  linarith

/-- **A band which lies flat over an oriented surface keeps its orientation.** -/
theorem frameSign_mul_pos (o : Manifold.Orientation (𝓡∂ 2) F)
    (w : _root_.Orientation ℝ Plane (Fin (finrank ℝ Plane))) {f : ℝ × ℝ → F}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f bandRect)
    (hinj : ∀ p ∈ bandRect, Function.Injective (bandDeriv f p)) {p q : ℝ × ℝ} (hp : p ∈ bandRect)
    (hq : q ∈ bandRect) : 0 < frameSign o w f p * frameSign o w f q := by
  have hconn : IsPreconnected bandRect := isPreconnected_Icc.prod isPreconnected_Icc
  refine hconn.induction₂ (fun p q => 0 < frameSign o w f p * frameSign o w f q)
    (fun p hp => eventually_frameSign_mul_pos o w hf hinj hp) (fun x y z _ _ _ h h' => ?_)
    (fun x y _ _ h => by rwa [mul_comm]) hp hq
  refine pos_of_mul_pos_left (b := frameSign o w f y ^ 2) ?_ (sq_nonneg _)
  linarith [mul_pos h h']

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a band is the derivative of the band read in the preferred chart. -/
theorem hasFDerivWithinAt_bandDeriv {f : ℝ × ℝ → F}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f bandRect) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    HasFDerivWithinAt (fun q => (chartAt (EuclideanHalfSpace 2) (f p) (f q)).1) (bandDeriv f p)
      bandRect p := by
  have h := ((hf _ hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
  have e : (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm ⁻¹' bandRect ∩ range 𝓘(ℝ, ℝ × ℝ) = bandRect := by
    simp [chartAt_self_eq]
  rw [e] at h
  exact h

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- At an end of a band which lies on the boundary, the differential read in the preferred chart
sends the direction along the end into the boundary line `x₀ = 0` and the direction into the band
to the side `x₀ ≥ 0`. -/
theorem bandDeriv_end {f : ℝ × ℝ → F} (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f bandRect) {t e : ℝ}
    (ht : (t = 0 ∧ e = 1) ∨ (t = 1 ∧ e = -1)) (hbd : f (t, 0) ∈ (𝓡∂ 2).boundary F) :
    bandDeriv f (t, 0) (0, 1) 0 = 0 ∧ 0 ≤ e * bandDeriv f (t, 0) (1, 0) 0 := by
  have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := by
    rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [bandRect]
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt _
    (hasFDerivWithinAt_bandDeriv hf hp)
  have h0 : (chartAt (EuclideanHalfSpace 2) (f (t, 0)) (f (t, 0))).1 0 = 0 := by
    have h := (𝓡∂ 2).isBoundaryPoint_iff.1 hbd
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hmin : IsLocalMinOn (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘ fun q =>
      (chartAt (EuclideanHalfSpace 2) (f (t, 0)) (f q)).1) bandRect (t, 0) :=
    Eventually.of_forall fun q => by
      show (chartAt (EuclideanHalfSpace 2) (f (t, 0)) (f (t, 0))).1 0 ≤ _
      rw [h0]
      exact (chartAt (EuclideanHalfSpace 2) (f (t, 0)) (f q)).2
  have hcone : ∀ v : ℝ × ℝ, (t, 0) + v ∈ bandRect → v ∈ posTangentConeAt bandRect (t, 0) :=
    fun v hv => mem_posTangentConeAt_of_segment_subset
      (((convex_Icc 0 1).prod (convex_Icc (-1) 1)).segment_subset hp hv)
  have ht' : t ∈ Icc (0 : ℝ) 1 := hp.1
  refine ⟨hmin.hasFDerivWithinAt_eq_zero hd (hcone _ ⟨by simpa using ht', by simp⟩)
    (hcone _ ⟨by simpa using ht', by simp⟩), ?_⟩
  have h := hmin.hasFDerivWithinAt_nonneg hd (hcone (e, 0) ⟨?_, by simp⟩)
  · have e1 : ((e, 0) : ℝ × ℝ) = e • (1, 0) := by simp
    rw [e1, map_smul] at h
    exact h
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two bands with the same end, run through in the same or in opposite directions, have the same
or opposite derivatives along that end. -/
theorem bandDeriv_apply_snd_eq {f g : ℝ × ℝ → F}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f bandRect)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g bandRect) {t e : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (he : e = 1 ∨ e = -1) (h : ∀ s ∈ Icc (-1 : ℝ) 1, g (t, s) = f (t, e * s)) :
    bandDeriv g (t, 0) (0, 1) = e • bandDeriv f (t, 0) (0, 1) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hm : ∀ c : ℝ, (c = 1 ∨ c = -1) →
      MapsTo (fun s : ℝ => (t, c * s)) (Icc (-1 : ℝ) 1) bandRect := by
    rintro c (rfl | rfl) s hs
    · exact ⟨ht, by simpa using hs⟩
    · exact ⟨ht, by simpa using (neg_mem_Icc_iff.2 (by simpa using hs) : -s ∈ Icc (-1 : ℝ) 1)⟩
  have hd : ∀ (k : ℝ × ℝ → F) (c : ℝ), (c = 1 ∨ c = -1) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ k bandRect →
      HasDerivWithinAt (fun s : ℝ => (chartAt (EuclideanHalfSpace 2) (k (t, 0)) (k (t, c * s))).1)
        (bandDeriv k (t, 0) (0, c)) (Icc (-1 : ℝ) 1) 0 := fun k c hc hk => by
    have h1 : HasDerivWithinAt (fun s : ℝ => (t, c * s)) ((0 : ℝ), c) (Icc (-1 : ℝ) 1) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => c * s) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      exact ((hasDerivAt_const (0 : ℝ) t).prodMk h3).hasDerivWithinAt
    have h2 := hasFDerivWithinAt_bandDeriv hk (p := (t, 0)) ⟨ht, h0⟩
    exact HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) h2 h1 (hm c hc) (by simp)
  have e1 := hd g 1 (Or.inl rfl) hg
  have e2 := hd f e he hf
  have hgf : g (t, 0) = f (t, 0) := by simpa using h 0 h0
  have e3 := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 0 h0).eq_deriv _ e1
    (e2.congr (fun s hs => by rw [one_mul, h s hs, hgf]) (by simp [hgf]))
  rw [e3, ← map_smul]
  simp

/-- **The two ends of a flat band.**  A band in an oriented surface which is immersed and meets
the boundary exactly in its two ends runs through them in opposite directions: if it crosses the
first end in the direction of the boundary orientation, it crosses the second one against it. -/
theorem sign_mul_bandDeriv_ends_neg (o : Manifold.Orientation (𝓡∂ 2) F)
    (w : _root_.Orientation ℝ Plane (Fin (finrank ℝ Plane))) {f : ℝ × ℝ → F}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f bandRect)
    (hinj : ∀ p ∈ bandRect, Function.Injective (bandDeriv f p))
    (h0 : f (0, 0) ∈ (𝓡∂ 2).boundary F) (h1 : f (1, 0) ∈ (𝓡∂ 2).boundary F) :
    o.sign w (f (0, 0)) * bandDeriv f (0, 0) (0, 1) 1 *
      (o.sign w (f (1, 0)) * bandDeriv f (1, 0) (0, 1) 1) < 0 := by
  have hpos := frameSign_mul_pos o w hf hinj (p := (0, 0)) (q := (1, 0)) (by simp [bandRect])
    (by simp [bandRect])
  obtain ⟨a0, b0⟩ := bandDeriv_end hf (Or.inl ⟨rfl, rfl⟩) h0
  obtain ⟨a1, b1⟩ := bandDeriv_end hf (Or.inr ⟨rfl, rfl⟩) h1
  rw [one_mul] at b0
  unfold frameSign planeDet at hpos
  rw [a0, a1] at hpos
  by_contra hcon
  nlinarith [mul_nonneg (mul_nonneg b0 b1) (not_lt.1 hcon)]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An arc of a link can be replaced by a band with the same two ends which is immersed in the
surface. -/
theorem exists_flat {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (j : Fin m) :
    ∃ f : ℝ × ℝ → F, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f bandRect ∧
      (∀ p ∈ bandRect, Function.Injective (bandDeriv f p)) ∧
      (∀ t ∈ ({0, 1} : Set ℝ), f (t, 0) ∈ (𝓡∂ 2).boundary F) ∧
      ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, f (t, s) = (a j (t, s)).1 := by
  obtain ⟨G, -, hG, hends, -, hflat⟩ := h.2.2.2 j
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hmem : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl) s hs <;> exact ⟨by simp, hs⟩
  refine ⟨fun q => (G 1 0 q).1, fun q hq => ((hG 1 h1).2.1 0 q hq).fst, hflat, fun t ht => ?_,
    fun t ht s hs => congrArg Prod.fst (hends 1 h1 _ (hmem t ht s hs) ht)⟩
  exact TangleStack.mem_boundary_prod_real_iff.1
    (((hG 1 h1).2.2.2.2.1 0 _ (hmem t ht 0 (by simp))).2 ht)

/-- **No half twists.**  Let `a j` and `a' j'` be arcs of two links of an oriented marked surface,
given by bands with the same first end.  Then the second ends are not the same segment run through
in opposite directions: a half twist, or any odd number of half twists, cannot be added to an arc
of a link. -/
theorem not_forall_apply_one_eq_neg (hF : Manifold.IsOrientableB (𝓡∂ 2) F) {B B' : Set F}
    {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (h' : IsMarkedLinkParam (𝓡∂ 2) B' c' a')
    (j : Fin m) (j' : Fin m') (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, a' j' (0, s) = a j (0, s)) :
    ¬ ∀ s ∈ Icc (-1 : ℝ) 1, a' j' (1, s) = a j (1, -s) := by
  intro h1
  obtain ⟨o⟩ := hF
  obtain ⟨f, hf, hfi, hfb, hfe⟩ := exists_flat h j
  obtain ⟨g, hg, hgi, hgb, hge⟩ := exists_flat h' j'
  have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have w : _root_.Orientation ℝ Plane (Fin (finrank ℝ Plane)) := o.toFun (f (0, 0))
  have e0 : ∀ s ∈ Icc (-1 : ℝ) 1, g (0, s) = f (0, 1 * s) := fun s hs => by
    rw [one_mul, hge 0 (by simp) s hs, hfe 0 (by simp) s hs, h0 s hs]
  have e1 : ∀ s ∈ Icc (-1 : ℝ) 1, g (1, s) = f (1, -1 * s) := fun s hs => by
    have hs' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [neg_one_mul, hge 1 (by simp) s hs, hfe 1 (by simp) _ hs', h1 s hs]
  have d0 := bandDeriv_apply_snd_eq hf hg (by simp) (Or.inl rfl) e0
  have d1 := bandDeriv_apply_snd_eq hf hg (by simp) (Or.inr rfl) e1
  have k0 : g (0, 0) = f (0, 0) := by simpa using e0 0 hs0
  have k1 : g (1, 0) = f (1, 0) := by simpa using e1 0 hs0
  have hfneg := sign_mul_bandDeriv_ends_neg o w hf hfi (hfb 0 (by simp)) (hfb 1 (by simp))
  have hgneg := sign_mul_bandDeriv_ends_neg o w hg hgi (hgb 0 (by simp)) (hgb 1 (by simp))
  rw [d0, d1, k0, k1] at hgneg
  simp only [PiLp.smul_apply, smul_eq_mul] at hgneg
  linarith

end Checks.MarkedHalfTwist
