/-
Tests of the trivialisations of normal bundles and of framed points.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Gradients
import Canon.Lemmas.Tangle.Higher.GaussExamples
import Canon.FurtherTheorems.NormalTangle
import Canon.FurtherTheorems.NormalTangle.Free
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Examples of trivialised normal bundles

* The gradients of its equations frame a regular level set.
* Homotopies of framings are Mathlib's homotopies through bases of the normal spaces.
* A point of `ℝ^k` has, for `k > 0`, exactly two framings up to homotopy, the orientations of
  `ℝ^k`, and one for `k = 0`.
* Two framings of a hypersurface are homotopic if and only if they point to the same side.
* The unit circle of the plane is framed by its radial vectors, and every framing of it consists of
  radial vectors that all point outwards or all point inwards.  These are its two framings up to
  homotopy.
* A framing orients the submanifold, and homotopic framings do so in the same way.
* A closed half-line, which is no submanifold of the line, has no framing.
* Only the homotopy class of the framing matters for the isotopy class of framed points.
* An isotopy keeps the orientations of the bases, and on the line the order of the points.
* The positive point is not isotopic to its mirror image, the negative point.
* A positive and a negative point side by side can change places in the plane, but not on the line.
* Of two framed tangles side by side the first lies in the lower half of the cube, and a mirror image
  exchanges the halves, so that it also exchanges the two tangles.
* On the line framed points are determined up to isotopy by the string of their signs, and in higher
  dimensions by the numbers of positive and of negative points.  All strings occur.
-/

namespace FurtherTheorems.NormalFraming

open Set
open scoped ContDiff

/-- The gradients of its equations frame a regular level set. -/
theorem exists_gradients {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {F : E → Fin k → ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ x, F x = 0 → Function.Surjective (fderiv ℝ F x)) :
    ∃ G : NormalFraming k (F ⁻¹' {0}), ∀ x v i, inner ℝ (G.frame x i) v = fderiv ℝ F x v i := by
  have := FiniteDimensional.complete ℝ E
  let g (x : E) (i : Fin k) : E :=
    (InnerProductSpace.toDual ℝ E).symm ((ContinuousLinearMap.proj i).comp (fderiv ℝ F x))
  have hg x v i : fderiv ℝ F x v i = inner ℝ (g x i) v := by simp [g]
  refine ⟨ofGradients F g hF ?_ hg fun x hx => ?_, fun x v i => (hg x v i).symm⟩
  · exact continuous_pi fun i => (LinearIsometryEquiv.continuous _).comp
      (continuous_const.clm_comp (hF.continuous_fderiv (by simp)))
  · refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
    obtain ⟨v, hv⟩ := h x hx (Pi.single i 1)
    have h1 := congrArg (inner ℝ · v) ha
    simpa [sum_inner, real_inner_smul_left, ← hg, hv, Pi.single_apply] using h1

/-- Trivialisations are homotopic if and only if one of Mathlib's homotopies through bases of the
normal spaces joins them. -/
theorem isHomotopic_iff_homotopicWith {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {M : Set E} (F G : NormalFraming k M) :
    F.IsHomotopic G ↔ ContinuousMap.HomotopicWith ⟨F.frame, F.continuous_frame⟩
      ⟨G.frame, G.continuous_frame⟩ fun f => ∀ x, LinearIndependent ℝ (f x) ∧
        Submodule.span ℝ (range (f x)) = (HigherBord.tangentSpace M (x : E))ᗮ := by
  constructor
  · rintro ⟨H, hH, rfl, rfl⟩
    exact ⟨⟨⟨⟨fun p => (H p.1).frame p.2, hH⟩, fun _ => rfl, fun _ => rfl⟩,
      fun t x => ⟨(H t).linearIndependent_frame x, (H t).span_frame x⟩⟩⟩
  · rintro ⟨H⟩
    refine ⟨fun t => ⟨F.isSubmanifold, fun x => H (t, x), by fun_prop, fun x => (H.prop t x).1,
      fun x => (H.prop t x).2⟩, H.continuous, ?_, ?_⟩ <;> ext <;> simp

/-- Two framings of a point are homotopic if and only if they have the same orientation. -/
theorem isHomotopic_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} (F G : NormalFraming k {x}) :
    F.IsHomotopic G ↔ 0 < frameDet (F.frame ⟨x, rfl⟩) * frameDet (G.frame ⟨x, rfl⟩) := by
  constructor
  · rintro ⟨H, hH, rfl, rfl⟩
    exact mul_pos_of_continuous (g := fun t => frameDet ((H t).frame ⟨x, rfl⟩))
      (continuous_frameDet.comp (hH.comp (.prodMk_left _)))
      fun t => linearIndependent_iff_frameDet.1 ((H t).linearIndependent_frame _)
  · intro h
    obtain ⟨γ, hγ⟩ := exists_framePath h
    refine ⟨fun t => .ofFinite (finite_singleton x) (fun _ => γ t) fun _ => hγ t,
      γ.continuous.comp continuous_fst, ?_, ?_⟩ <;>
    · ext1
      funext y
      simp [ofFinite, Subsingleton.elim y ⟨x, rfl⟩]

/-- A point of `ℝ^k` with `k > 0` has exactly two framings up to homotopy. -/
theorem exists_two {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) :
    ∃ F G : NormalFraming (k + 1) {x}, ¬ F.IsHomotopic G ∧
      ∀ H : NormalFraming (k + 1) {x}, H.IsHomotopic F ∨ H.IsHomotopic G := by
  have hb := (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).orthonormal.linearIndependent
  refine ⟨.ofFinite (finite_singleton x) (fun _ => EuclideanSpace.basisFun _ ℝ) fun _ => hb,
    .ofFinite (finite_singleton x)
      (fun _ j => coordReflection 0 (EuclideanSpace.basisFun _ ℝ j)) fun _ => hb.map' _
        (LinearMap.ker_eq_bot.2 (coordReflection 0).injective), ?_, fun H => ?_⟩
  · rw [isHomotopic_iff]
    simp only [ofFinite, frameDet_coordReflection, frameDet_basisFun]
    norm_num
  · simp only [isHomotopic_iff, ofFinite, frameDet_coordReflection, frameDet_basisFun, mul_one,
      mul_neg]
    exact (linearIndependent_iff_frameDet.1 (H.linearIndependent_frame ⟨x, rfl⟩)).lt_or_gt.symm.imp
      id neg_pos.2

/-- Two framings of a hypersurface are homotopic if and only if they point to the same side
everywhere. -/
theorem isHomotopic_iff_inner_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Set E} {F G : NormalFraming 1 M} :
    F.IsHomotopic G ↔ ∀ x, 0 < inner ℝ (F.frame x 0) (G.frame x 0) := by
  have h0 (G : NormalFraming 1 M) (x : M) : G.frame x 0 ≠ 0 :=
    (G.linearIndependent_frame x).ne_zero 0
  have hF (G : NormalFraming 1 M) (x : M) : ∃ c : ℝ, c • F.frame x 0 = G.frame x 0 := by
    have h := Submodule.subset_span (R := ℝ) (mem_range_self (f := G.frame x) 0)
    rwa [G.span_frame, ← F.span_frame, range_unique, SetLike.mem_coe,
      Submodule.mem_span_singleton] at h
  have hc (x : M) (c : ℝ) :
      inner ℝ (F.frame x 0) (c • F.frame x 0) = c * ‖F.frame x 0‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  constructor
  · rintro ⟨H, hH, rfl, rfl⟩ x
    refine pos_of_mul_pos_right (mul_pos_of_continuous
      (g := fun t => inner ℝ ((H 0).frame x 0) ((H t).frame x 0)) ?_ fun t => ?_)
      real_inner_self_nonneg
    · exact continuous_const.inner ((continuous_apply 0).comp (hH.comp (.prodMk_left x)))
    · obtain ⟨c, hc'⟩ := hF (H t) x
      rw [← hc', hc]
      refine mul_ne_zero ?_ (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 _ x)))
      rintro rfl
      exact h0 (H t) x (by rw [← hc', zero_smul])
  · intro h
    choose c hc' using hF G
    have hne (t : unitInterval) (x : M) : (1 - t + t * c x : ℝ) ≠ 0 := by
      have h1 : 0 < c x := by
        have h1 := h x
        rw [← hc', hc] at h1
        exact pos_of_mul_pos_left h1 (sq_nonneg _)
      rcases t.2.1.eq_or_lt with h2 | h2
      · simp [← h2]
      · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos h2 h1)).ne'
    have hb (t : unitInterval) (x : M) : (1 - t : ℝ) • F.frame x 0 + (t : ℝ) • G.frame x 0 =
        (1 - t + t * c x : ℝ) • F.frame x 0 := by
      rw [← hc', smul_smul, ← add_smul]
    have hcF := (continuous_apply 0).comp F.continuous_frame
    have hcG := (continuous_apply 0).comp G.continuous_frame
    refine ⟨fun t => ⟨F.isSubmanifold,
      fun x _ => (1 - t : ℝ) • F.frame x 0 + (t : ℝ) • G.frame x 0, ?_, fun x => ?_, fun x => ?_⟩,
      ?_, ?_, ?_⟩
    · exact continuous_pi fun _ => (hcF.const_smul _).add (hcG.const_smul _)
    · rw [hb]
      exact linearIndependent_unique_iff.2 (smul_ne_zero (hne t x) (h0 F x))
    · rw [hb, range_const, Submodule.span_singleton_smul_eq (hne t x).isUnit, ← F.span_frame,
        range_unique]
      rfl
    · have h1 : Continuous fun p : unitInterval × M => (p.1 : ℝ) := by fun_prop
      exact continuous_pi fun _ => ((continuous_const.sub h1).smul (hcF.comp continuous_snd)).add
        (h1.smul (hcG.comp continuous_snd))
    · ext x j
      simp [Subsingleton.elim j 0]
    · ext x j
      simp [Subsingleton.elim j 0]

/-- The unit circle of the plane is framed by its radial vectors.  In the sense of
`HigherTangle.Framing` it has no framing. -/
noncomputable def circle : NormalFraming 1 (Metric.sphere (0 : ℂ) 1) where
  isSubmanifold z hz := ⟨_, HigherTangle.isLocalEquation_circle (mem_sphere_zero_iff_norm.1 hz)⟩
  frame z _ := z
  continuous_frame := continuous_pi fun _ => continuous_subtype_val
  linearIndependent_frame z :=
    linearIndependent_unique_iff.2 (ne_of_mem_of_not_mem z.2 (by simp))
  span_frame z := by
    rw [HigherTangle.tangentSpace_circle (mem_sphere_zero_iff_norm.1 z.2),
      Submodule.orthogonal_orthogonal, range_const]

/-- The framings of the unit circle of the plane are its radial fields `g(z) z` for the continuous
functions `g` without zeros, of any length. -/
theorem exists_frame_eq_smul_iff (g : Metric.sphere (0 : ℂ) 1 → ℝ) :
    (∃ F : NormalFraming 1 (Metric.sphere (0 : ℂ) 1), ∀ z, F.frame z 0 = g z • (z : ℂ)) ↔
      Continuous g ∧ ∀ z, g z ≠ 0 := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨?_, fun z h => (F.linearIndependent_frame z).ne_zero 0 (by rw [hF, h, zero_smul])⟩
    have h (z : Metric.sphere (0 : ℂ) 1) : g z = inner ℝ (z : ℂ) (F.frame z 0) := by
      rw [hF, inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2,
        one_pow, mul_one]
    rw [funext h]
    exact continuous_subtype_val.inner ((continuous_apply 0).comp F.continuous_frame)
  · rintro ⟨hg, h0⟩
    refine ⟨⟨circle.isSubmanifold, fun z _ => g z • (z : ℂ),
      continuous_pi fun _ => hg.smul continuous_subtype_val, fun z => linearIndependent_unique_iff.2
        (smul_ne_zero (h0 z) ((circle.linearIndependent_frame z).ne_zero 0)), fun z => ?_⟩,
      fun _ => rfl⟩
    rw [← circle.span_frame z, range_const, Submodule.span_singleton_smul_eq (h0 z).isUnit,
      show circle.frame z = fun _ => (z : ℂ) from rfl, range_const]

/-- A framing of the unit circle of the plane consists of radial vectors, which point outwards
everywhere or inwards everywhere. -/
theorem forall_outward_or_forall_inward (F : NormalFraming 1 (Metric.sphere (0 : ℂ) 1)) :
    (∀ z, ∃ c > 0, F.frame z 0 = (c : ℝ) • (z : ℂ)) ∨
      ∀ z, ∃ c < 0, F.frame z 0 = (c : ℝ) • (z : ℂ) := by
  have hF (z : Metric.sphere (0 : ℂ) 1) : ∃ c : ℝ, c • (z : ℂ) = F.frame z 0 := by
    rw [← Submodule.mem_span_singleton, ← Submodule.orthogonal_orthogonal (ℝ ∙ (z : ℂ)),
      ← HigherTangle.tangentSpace_circle (mem_sphere_zero_iff_norm.1 z.2), ← F.span_frame]
    exact Submodule.subset_span (mem_range_self 0)
  choose c hc using hF
  obtain ⟨hcont, h0⟩ := (exists_frame_eq_smul_iff c).1 ⟨F, fun z => (hc z).symm⟩
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)
  by_contra! h
  obtain ⟨⟨z, hz⟩, w, hw⟩ := h
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hcont
    ⟨z, not_lt.1 fun h => hz (c z) h (hc z).symm⟩ ⟨w, not_lt.1 fun h => hw (c w) h (hc w).symm⟩
  exact h0 u hu

/-- The unit circle has exactly two framings up to homotopy. -/
theorem exists_two_circle : ∃ F G : NormalFraming 1 (Metric.sphere (0 : ℂ) 1), ¬ F.IsHomotopic G ∧
    ∀ H : NormalFraming 1 (Metric.sphere (0 : ℂ) 1), H.IsHomotopic F ∨ H.IsHomotopic G := by
  have h1 (z : Metric.sphere (0 : ℂ) 1) : inner ℝ (circle.frame z 0) (circle.frame z 0) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    exact (congrArg (· ^ 2) (mem_sphere_zero_iff_norm.1 z.2)).trans (one_pow 2)
  refine ⟨circle, circle.neg, fun h => ?_, fun H => H.forall_outward_or_forall_inward.imp
    (fun h => isHomotopic_iff_inner_pos.2 fun z => ?_)
    fun h => isHomotopic_iff_inner_pos.2 fun z => ?_⟩
  · have h2 : 0 < inner ℝ _ (-circle.frame ⟨1, by simp⟩ 0) := isHomotopic_iff_inner_pos.1 h _
    rw [inner_neg_right, h1] at h2
    linarith
  · obtain ⟨c, hc, h2⟩ := h z
    rw [h2, real_inner_smul_left]
    exact mul_pos hc ((h1 z).symm ▸ one_pos)
  · obtain ⟨c, hc, h2⟩ := h z
    rw [h2, real_inner_smul_left]
    exact mul_pos_of_neg_of_neg hc
      ((inner_neg_right _ _).trans_lt (neg_lt_zero.2 ((h1 z).symm ▸ one_pos)))

/-- Together with a framing, a basis of a tangent space is a basis of the whole space. -/
theorem frameDet_append_ne_zero {k n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (k + n)))}
    (F : NormalFraming k M) (x : M) {v : Fin n → EuclideanSpace ℝ (Fin (k + n))}
    (hv : LinearIndependent ℝ v)
    (ht : ∀ i, v i ∈ HigherBord.tangentSpace M (x : EuclideanSpace ℝ (Fin (k + n)))) :
    frameDet (Fin.append (F.frame x) v) ≠ 0 := by
  have h := (F.linearIndependent_frame x).sum_type hv
    ((F.span_frame x).symm ▸ (Submodule.orthogonal_disjoint _).symm.mono_right
      (Submodule.span_le.2 (range_subset_iff.2 ht)))
  rw [← Fin.append_comp_sumElim] at h
  exact linearIndependent_iff_frameDet.1 ((linearIndependent_equiv finSumFinEquiv).1 h)

/-- A framing orients the submanifold: together with the framing, a basis of a tangent space is a
positive or a negative basis of the whole space, and this does not change when the basis moves
continuously from one tangent space to another. -/
theorem isClopen_setOf_frameDet_pos {S : Type*} [TopologicalSpace S] {k n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (k + n)))} (F : NormalFraming k M) {x : S → M}
    {v : S → Fin n → EuclideanSpace ℝ (Fin (k + n))} (hx : Continuous x) (hv : Continuous v)
    (hb : ∀ s, LinearIndependent ℝ (v s))
    (ht : ∀ s i, v s i ∈ HigherBord.tangentSpace M (x s : EuclideanSpace ℝ (Fin (k + n)))) :
    IsClopen {s | 0 < frameDet (Fin.append (F.frame (x s)) (v s))} := by
  have hc : Continuous fun s => frameDet (Fin.append (F.frame (x s)) (v s)) := by
    refine continuous_frameDet.comp (continuous_pi fun i => ?_)
    have h1 := F.continuous_frame
    cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> fun_prop
  have h0 s : frameDet (Fin.append (F.frame (x s)) (v s)) ≠ 0 :=
    F.frameDet_append_ne_zero (x s) (hb s) (ht s)
  refine ⟨?_, isOpen_lt continuous_const hc⟩
  convert isClosed_le continuous_const hc using 1
  exact ext fun s => (h0 s).symm.le_iff_lt.symm

/-- Homotopic framings orient the submanifold in the same way. -/
theorem IsHomotopic.frameDet_mul_pos {k n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (k + n)))}
    {F G : NormalFraming k M} (h : F.IsHomotopic G) (x : M)
    {v : Fin n → EuclideanSpace ℝ (Fin (k + n))} (hv : LinearIndependent ℝ v)
    (ht : ∀ i, v i ∈ HigherBord.tangentSpace M (x : EuclideanSpace ℝ (Fin (k + n)))) :
    0 < frameDet (Fin.append (F.frame x) v) * frameDet (Fin.append (G.frame x) v) := by
  obtain ⟨H, hH, rfl, rfl⟩ := h
  refine mul_pos_of_continuous (g := fun t => frameDet (Fin.append ((H t).frame x) v))
    (continuous_frameDet.comp (continuous_pi fun i => ?_))
    fun t => (H t).frameDet_append_ne_zero x hv ht
  have h1 : Continuous fun t => (H t).frame x := hH.comp (.prodMk_left x)
  cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> fun_prop

/-- A closed half-line is no submanifold of the line and has no framing. -/
theorem isEmpty_Ici : IsEmpty (NormalFraming 0 (Ici (0 : ℝ))) :=
  ⟨fun F => HigherTangle.not_exists_isLocalEquation_Ici (F.isSubmanifold 0 self_mem_Ici)⟩

end FurtherTheorems.NormalFraming

namespace FurtherTheorems.FramedPoints

open Set

/-- Isotopy is an equivalence relation. -/
theorem equivalence_isIsotopic (k : ℕ) : Equivalence (IsIsotopic (k := k)) :=
  ⟨.refl, .symm, .trans⟩

/-- Only the homotopy class of the framing matters. -/
theorem isIsotopic_of_isHomotopic {k : ℕ} (S : FramedPoints k)
    {F : NormalFraming (k + 1) S.carrier} (h : S.framing.IsHomotopic F) :
    S.IsIsotopic { S with framing := F } := by
  obtain ⟨H, hH, h0, rfl⟩ := h
  exact ⟨{
    equiv := .refl _
    path x := .refl _
    framePath x := ⟨⟨fun t => (H t).frame x, hH.comp (.prodMk_left x)⟩, by simp [h0], rfl⟩
    injective_path _ := Subtype.val_injective
    path_mem_Ioo x _ := S.mem_Ioo x x.2
    linearIndependent_framePath x t := (H t).linearIndependent_frame x }⟩

/-- An isotopy keeps the orientation of the basis at every point. -/
theorem frameDet_mul_pos_of_isotopy {k : ℕ} {S T : FramedPoints k} (H : S.Isotopy T)
    (x : S.carrier) : 0 < frameDet (S.framing.frame x) * frameDet (T.framing.frame (H.equiv x)) :=
  frameDet_mul_pos (H.framePath x) (H.linearIndependent_framePath x)

/-- On the line an isotopy keeps the order of the points. -/
theorem lt_of_isotopy {S T : FramedPoints 0} (H : S.Isotopy T) {x y : S.carrier}
    (h : x.1 0 < y.1 0) : (H.equiv x).1 0 < (H.equiv y).1 0 := by
  have h1 := mul_pos_of_continuous (g := fun t => H.path y t 0 - H.path x t 0) (by fun_prop)
    fun t h0 => h.ne (congrArg (fun z : S.carrier => z.1 0)
      (H.injective_path t (PiLp.ext fun j => by
        rw [Fin.fin_one_eq_zero j]
        exact (sub_eq_zero.1 h0).symm)))
  simp only [Path.source, Path.target] at h1
  exact sub_pos.1 (pos_of_mul_pos_right h1 (sub_nonneg.2 h.le))

/-- The positive point is not isotopic to its mirror image. -/
theorem not_isIsotopic_mirror (k : ℕ) :
    ¬ (point k).IsIsotopic ((point k).mirror (Fin.last k)) := by
  intro h
  obtain ⟨S, hS, hS'⟩ := exists_hasSigns_signedPoint (k := k) true
  obtain ⟨T, hT, hT'⟩ := exists_hasSigns_signedPoint (k := k) false
  obtain ⟨σ, hσ, -⟩ := hS.exists_equiv hT
    (isotopyClass_eq_iff.1 ((hS'.trans (Quotient.sound h)).trans hT'.symm))
  exact Bool.false_ne_true (hσ 0)

/-- Up to isotopy there are only two framed points, the positive and the negative one. -/
theorem isIsotopic_point_or_isIsotopic_mirror {k : ℕ} (S : FramedPoints k)
    (h : S.carrier.ncard = 1) :
    S.IsIsotopic (point k) ∨ S.IsIsotopic ((point k).mirror (Fin.last k)) := by
  obtain ⟨n, c, T, hST, hT⟩ := S.exists_hasSigns
  obtain rfl : n = 1 := by
    obtain ⟨H⟩ := hST
    obtain ⟨-, -, ⟨e, -⟩, -⟩ := hT
    rw [← Nat.card_coe_set_eq] at h
    simpa [h] using Nat.card_congr (e.trans H.equiv.symm)
  obtain ⟨P, hP, hP'⟩ := exists_hasSigns_signedPoint (k := k) (c 0)
  have hSP : S.isotopyClass = signedPoint k (c 0) := by
    rw [← hP', isotopyClass_eq_iff]
    exact hST.trans (hT.isIsotopic ((funext fun a => by rw [Subsingleton.elim a 0] :
      c = fun _ => c 0) ▸ hP))
  cases hc : c 0 with
  | false => exact .inr (isotopyClass_eq_iff.1 (by rw [hSP, hc]; rfl))
  | true => exact .inl (isotopyClass_eq_iff.1 (by rw [hSP, hc]; rfl))

/-- The isotopy class of a framed `0`-tangle is a product of positive and negative points. -/
theorem exists_isotopyClass_eq_prod {k : ℕ} (S : FramedPoints k) :
    ∃ l : List Bool, S.isotopyClass = (l.map (signedPoint k)).prod := by
  obtain ⟨n, c, T, hST, hT⟩ := S.exists_hasSigns
  obtain ⟨U, hU, hU'⟩ := exists_hasSigns_prod c
  refine ⟨List.ofFn c, ?_⟩
  rw [List.map_ofFn]
  exact (isotopyClass_eq_iff.2 (hST.trans (hT.isIsotopic hU))).trans hU'

/-- Every framed `0`-tangle is isotopic to a row of finitely many points side by side, each of them
positive or negative. -/
theorem exists_isIsotopic_row {k : ℕ} (S : FramedPoints k) :
    ∃ l : List Bool, S.IsIsotopic (l.foldr (fun b T =>
      (bif b then point k else (point k).mirror (Fin.last k)).beside (Fin.last k) T)
        (empty k)) := by
  obtain ⟨l, hl⟩ := S.exists_isotopyClass_eq_prod
  refine ⟨l, isotopyClass_eq_iff.1 (hl.trans ?_)⟩
  clear hl
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, isotopyClass_beside, ← ih, List.map_cons, List.prod_cons]
    cases b <;> rfl

/-- In at least two dimensions every framed `0`-tangle is isotopic to a row of `n` positive and `m`
negative points, for exactly one pair of numbers `n` and `m`. -/
theorem existsUnique_isIsotopic_row {k : ℕ} (hk : 0 < k) (S : FramedPoints k) :
    ∃! p : ℕ × ℕ, S.IsIsotopic (((point k).beside (Fin.last k))^[p.1]
      ((((point k).mirror (Fin.last k)).beside (Fin.last k))^[p.2] (empty k))) := by
  have hpow (P T : FramedPoints k) (n : ℕ) : ((P.beside (Fin.last k))^[n] T).isotopyClass =
      P.isotopyClass ^ n * T.isotopyClass := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', isotopyClass_beside, ih, pow_succ', mul_assoc]
  have hrow (p : ℕ × ℕ) : S.IsIsotopic (((point k).beside (Fin.last k))^[p.1]
      ((((point k).mirror (Fin.last k)).beside (Fin.last k))^[p.2] (empty k))) ↔
        S.isotopyClass = (point k).isotopyClass ^ p.1 * star (point k).isotopyClass ^ p.2 := by
    rw [← isotopyClass_eq_iff, hpow, hpow]
    exact iff_of_eq (congrArg (S.isotopyClass = _ * ·) (mul_one _))
  simp only [hrow]
  have hcomm := IsotopyClass.mul_comm_of_pos hk
  obtain ⟨l, hl⟩ := S.exists_isotopyClass_eq_prod
  have hex : ∃ p : ℕ × ℕ, (l.map (signedPoint k)).prod =
      (point k).isotopyClass ^ p.1 * star (point k).isotopyClass ^ p.2 := by
    clear hl
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons b l ih =>
      obtain ⟨p, hp⟩ := ih
      rw [List.map_cons, List.prod_cons, hp]
      cases b
      · exact ⟨(p.1, p.2 + 1), by rw [hcomm, mul_assoc, pow_succ]; rfl⟩
      · exact ⟨(p.1 + 1, p.2), by rw [← mul_assoc, pow_succ']; rfl⟩
  let _ : StarMul (Multiplicative ℕ × Multiplicative ℕ) :=
    { star := Prod.swap
      star_involutive := Prod.swap_swap
      star_mul := fun a b => by rw [mul_comm a b]; rfl }
  obtain ⟨F, ⟨h, h'⟩, -⟩ := existsUnique_monoidHom (k := k) (.inr mul_comm)
    (Multiplicative.ofAdd 1, (1 : Multiplicative ℕ))
  have hF (p : ℕ × ℕ) : F ((point k).isotopyClass ^ p.1 * star (point k).isotopyClass ^ p.2) =
      (.ofAdd p.1, .ofAdd p.2) := by
    rw [map_mul, map_pow, map_pow, h', h]
    change (Multiplicative.ofAdd 1, (1 : Multiplicative ℕ)) ^ p.1 *
      ((1 : Multiplicative ℕ), Multiplicative.ofAdd 1) ^ p.2 = _
    simp [← ofAdd_nsmul]
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hl.trans hp, fun q hq => ?_⟩
  have e := (hF q).symm.trans ((congrArg F (hq.symm.trans (hl.trans hp))).trans (hF p))
  exact Prod.ext (congrArg (fun a => a.1.toAdd) e) (congrArg (fun a => a.2.toAdd) e)

/-- On the line different rows of positive and negative points are not isotopic. -/
theorem injective_isotopyClass_row : Function.Injective fun l : List Bool =>
    (l.foldr (fun b T => (bif b then point 0 else (point 0).mirror 0).beside 0 T)
      (empty 0)).isotopyClass := by
  have h (l : List Bool) : (l.foldr (fun b T =>
      (bif b then point 0 else (point 0).mirror 0).beside 0 T) (empty 0)).isotopyClass =
        (List.ofFn fun a => signedPoint 0 (l.get a)).prod := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.foldr_cons, isotopyClass_beside, ih, List.ofFn_succ, List.prod_cons]
      cases b <;> rfl
  intro v w (hvw : isotopyClass _ = isotopyClass _)
  obtain ⟨S, hS, hS'⟩ := exists_hasSigns_prod (k := 0) v.get
  obtain ⟨T, hT, hT'⟩ := exists_hasSigns_prod (k := 0) w.get
  rw [h, h, ← hS', ← hT', isotopyClass_eq_iff] at hvw
  have key : (v.map FreeMonoid.of).prod = (w.map FreeMonoid.of).prod := by
    simpa [← List.ofFn_getElem_eq_map] using hS.prod_eq (.inl rfl) hT hvw FreeMonoid.of
  simpa [FreeMonoid.toList_prod, Function.comp_def, ← List.flatMap_def, List.flatMap_singleton']
    using congrArg FreeMonoid.toList key

/-- On the line a positive and a negative point cannot change places. -/
theorem not_isIsotopic_beside :
    ¬ ((point 0).beside 0 ((point 0).mirror 0)).IsIsotopic
      (((point 0).mirror 0).beside 0 (point 0)) := by
  intro h
  obtain ⟨S, hS, hS'⟩ := exists_hasSigns_prod (k := 0) ![true, false]
  obtain ⟨T, hT, hT'⟩ := exists_hasSigns_prod (k := 0) ![false, true]
  rw [← isotopyClass_eq_iff, isotopyClass_beside, isotopyClass_beside,
    show ((point 0).mirror 0).isotopyClass = star (point 0).isotopyClass from rfl] at h
  have hST : S.isotopyClass = T.isotopyClass := by simpa [hS', hT', signedPoint] using h
  obtain ⟨σ, hσ, hσ'⟩ := hS.exists_equiv hT (isotopyClass_eq_iff.1 hST)
  have h0 : (σ : Fin 2 → Fin 2) = id :=
    ((hσ' rfl).range_inj strictMono_id).1 (by simp [σ.surjective.range_eq])
  simpa [h0] using hσ 0

/-- In the plane any two framed `0`-tangles side by side can change places. -/
theorem isIsotopic_beside_comm (S T : FramedPoints 1) (i : Fin 2) :
    (S.beside i T).IsIsotopic (T.beside i S) := by
  rw [← isotopyClass_eq_iff, isotopyClass_beside, isotopyClass_beside]
  exact IsotopyClass.mul_comm_of_pos one_pos _ _

/-- Of two framed `0`-tangles side by side the first lies where the coordinate is less than `1 / 2`
and the second where it is greater. -/
theorem ncard_beside {k : ℕ} (S : FramedPoints k) (i : Fin (k + 1)) (T : FramedPoints k) :
    ((S.beside i T).carrier ∩ {x | x i < 1 / 2}).ncard = S.carrier.ncard ∧
      ((S.beside i T).carrier ∩ {x | 1 / 2 < x i}).ncard = T.carrier.ncard := by
  have h (U : FramedPoints k) {φ : ℝ → ℝ} (hφ : Function.Injective φ) :
      (mapCoord i φ '' U.carrier).ncard = U.carrier.ncard :=
    ncard_image_of_injective _ (mapCoord_injective hφ)
  rw [← h S (φ := (· / 2)) fun a b hab => (div_left_inj' two_ne_zero).1 hab,
    ← h T (φ := fun t => (t + 1) / 2) fun a b hab =>
      add_right_cancel ((div_left_inj' two_ne_zero).1 hab)]
  have hS (x) (hx : x ∈ S.carrier) := S.mem_Ioo x hx i
  have hT (x) (hx : x ∈ T.carrier) := T.mem_Ioo x hx i
  constructor <;> congr 1 <;> ext x <;> constructor
  · rintro ⟨⟨a | a, rfl⟩, hx⟩
    · exact ⟨a, a.2, rfl⟩
    · have := (hT a a.2).1
      simp only [mem_ofPred_eq, Sum.elim_inr, mapCoord_self] at hx
      linarith
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨.inl ⟨a, ha⟩, rfl⟩, ?_⟩
    have := (hS a ha).2
    simp only [mem_ofPred_eq, mapCoord_self]
    linarith
  · rintro ⟨⟨a | a, rfl⟩, hx⟩
    · have := (hS a a.2).2
      simp only [mem_ofPred_eq, Sum.elim_inl, mapCoord_self] at hx
      linarith
    · exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨.inr ⟨a, ha⟩, rfl⟩, ?_⟩
    have := (hT a ha).1
    simp only [mem_ofPred_eq, mapCoord_self]
    linarith

/-- The mirror image has as many points in one half of the cube as the framed `0`-tangle has in the
other. -/
theorem ncard_mirror {k : ℕ} (S : FramedPoints k) (i : Fin (k + 1)) :
    ((S.mirror i).carrier ∩ {x | x i < 1 / 2}).ncard = (S.carrier ∩ {x | 1 / 2 < x i}).ncard := by
  rw [← ncard_image_of_injective (S.carrier ∩ {x | 1 / 2 < x i})
    (mapCoord_injective (i := i) (φ := (1 - ·)) sub_right_injective)]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨a, rfl⟩, hx⟩
    refine ⟨a, ⟨a.2, ?_⟩, rfl⟩
    simp only [mem_ofPred_eq, mapCoord_self] at hx ⊢
    linarith
  · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
    refine ⟨⟨⟨a, ha⟩, rfl⟩, ?_⟩
    simp only [mem_ofPred_eq, mapCoord_self] at ha' ⊢
    linarith

/-- Of the positive point beside its mirror image the point with the smaller coordinate is the
positive one. -/
theorem frameDet_beside_mirror {k : ℕ} (i : Fin (k + 1))
    (x : ((point k).beside i ((point k).mirror i)).carrier) :
    0 < frameDet (((point k).beside i ((point k).mirror i)).framing.frame x) ↔ x.1 i < 1 / 2 := by
  obtain ⟨e, he, hf⟩ := (isFamily_point k).beside i ((isFamily_point k).mirror i)
  obtain ⟨a, rfl⟩ := e.surjective x
  rw [he, hf]
  cases a
  · simp only [Sum.elim_inl, frameDet_basisFun, mapCoord_self]
    norm_num
  · simp only [Sum.elim_inr, frameDet_coordReflection, frameDet_basisFun, mapCoord_self]
    norm_num

/-- The mirror image of two framed `0`-tangles side by side is that of the second beside that of the
first. -/
theorem isIsotopic_beside_mirror {k : ℕ} (S T : FramedPoints k) (i : Fin (k + 1)) :
    ((S.beside i T).mirror i).IsIsotopic ((T.mirror i).beside i (S.mirror i)) :=
  isIsotopic_mirror_beside i S T

/-- Every string of signs belongs to a row of framed points. -/
theorem exists_signs {k n : ℕ} (c : Fin n → Bool) : ∃ (S : FramedPoints k) (e : Fin n ≃ S.carrier),
    StrictMono (fun a => (e a).1 (Fin.last k)) ∧
      ∀ a, c a ↔ 0 < frameDet (S.framing.frame (e a)) := by
  obtain ⟨S, ⟨p, f, ⟨e, he, hf'⟩, hp, hf⟩, -⟩ := exists_hasSigns_prod (k := k) c
  exact ⟨S, e, by simpa [he] using hp, fun a => by rw [hf', hf]⟩

/-- Framed points whose signs agree up to their order, on the line also in their order, are
isotopic. -/
theorem HasSigns.isIsotopic_of_equiv {k n m : ℕ} {S T : FramedPoints k} {c : Fin n → Bool}
    {d : Fin m → Bool} (hS : S.HasSigns c) (hT : T.HasSigns d) (σ : Fin n ≃ Fin m)
    (hσ : ∀ a, d (σ a) = c a) (hσ' : k = 0 → StrictMono σ) : S.IsIsotopic T := by
  obtain rfl : n = m := by simpa using Fintype.card_congr σ
  obtain ⟨U, hU, hU'⟩ := exists_hasSigns_prod (k := k) c
  obtain ⟨V, hV, hV'⟩ := exists_hasSigns_prod (k := k) d
  refine (hS.isIsotopic hU).trans (.trans (isotopyClass_eq_iff.1 ?_) (hV.isIsotopic hT))
  rw [hU', hV']
  rcases k.eq_zero_or_pos with hk | hk
  · have h : (σ : Fin n → Fin n) = id :=
      ((hσ' hk).range_inj strictMono_id).1 (by simp [σ.surjective.range_eq])
    simp [← hσ, h]
  · let _ : CommMonoid (IsotopyClass k) :=
      { (inferInstance : Monoid (IsotopyClass k)) with mul_comm := IsotopyClass.mul_comm_of_pos hk }
    simp only [List.prod_ofFn]
    exact Fintype.prod_equiv σ _ _ fun a => by rw [hσ]

/-- Framed points are isotopic if and only if they have the same number of positive and the same
number of negative points, on the line also in the same order. -/
theorem isIsotopic_iff {k : ℕ} {S T : FramedPoints k} :
    S.IsIsotopic T ↔ ∃ e : S.carrier ≃ T.carrier,
      (∀ x, 0 < frameDet (S.framing.frame x) * frameDet (T.framing.frame (e x))) ∧
        (k = 0 → ∀ x y : S.carrier, x.1 0 < y.1 0 → (e x).1 0 < (e y).1 0) := by
  refine ⟨fun ⟨H⟩ => ⟨H.equiv, frameDet_mul_pos_of_isotopy H, ?_⟩, fun ⟨e, he, he'⟩ => ?_⟩
  · rintro rfl x y h
    exact lt_of_isotopy H h
  · obtain ⟨n, c, S', hS, hc⟩ := S.exists_hasSigns
    obtain ⟨m, d, T', hT, hd⟩ := T.exists_hasSigns
    refine hS.trans (.trans ?_ hT.symm)
    obtain ⟨H⟩ := hS.symm
    obtain ⟨H'⟩ := hT
    have ⟨p, f, ⟨e₀, h₀, hf₀⟩, hp, hf⟩ := hc
    have ⟨q, g, ⟨e₁, h₁, hg₁⟩, hq, hg⟩ := hd
    refine hc.isIsotopic_of_equiv hd (e₀.trans (H.equiv.trans (e.trans (H'.equiv.trans e₁.symm))))
      (fun a => ?_) ?_
    · have h1 := frameDet_mul_pos_of_isotopy H (e₀ a)
      have h2 := he (H.equiv (e₀ a))
      have h3 := frameDet_mul_pos_of_isotopy H' (e (H.equiv (e₀ a)))
      rw [Bool.eq_iff_iff, hf, hg, ← hf₀, ← hg₁]
      simpa using ((pos_iff_pos_of_mul_pos h1).trans ((pos_iff_pos_of_mul_pos h2).trans
        (pos_iff_pos_of_mul_pos h3))).symm
    · rintro rfl a b hab
      rw [← hq.lt_iff_lt, ← h₁, ← h₁]
      simpa using lt_of_isotopy H' (he' rfl _ _ (lt_of_isotopy H (by simpa [h₀] using hp hab)))

end FurtherTheorems.FramedPoints
