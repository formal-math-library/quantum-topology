/-
Curves in three-space less a point that cross a line transversally.
-/
import Canon.Lemmas.BareCurves.Brane.Sheets
import Canon.Lemmas.BareCurves.CloseClass
import Canon.Lemmas.BareCurves.HitChains
import Canon.Lemmas.BareCurves.InsideCharts
import Canon.Lemmas.BareCurves.PhaseRoom
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Curves that cross a line transversally

A curve in three-space less the origin, with its boundary off a line through the origin, is near a
smooth one that crosses the line transversally.  It has the same class, and its covectors have the
same hits with the sheets over the zero section.

## Main results

* `BareCurves.hasClass_of_homotopy`: the class does not change along a homotopy.
* `BareCurves.IsInsideAtlas.jacobianSign_ne_zero_iff`: regular points in the oriented coordinates.
* `BareCurves.sheetHits_eq_of_homotopy`: the hits do not change along a homotopy.
* `BareCurves.exists_regular_curve`
-/

open AlgebraicTopology KnotContact Manifold MeasureTheory Metric Set SignedZeros SkeinCount Topology
open SkeinsOnBranes.Flat
open TopologicalSpace (Opens)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- **The class of a curve** does not change along a homotopy that keeps its boundary on the
Lagrangian. -/
theorem hasClass_of_homotopy {X : Type} [TopologicalSpace X] {L : Set X}
    (F : C(unitInterval × S, X)) (hF : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ t, F (t, p) ∈ L) {A}
    (h : HasClass L (fun p => F (0, p)) A) : HasClass L (fun p => F (1, p)) A := by
  obtain ⟨hu, hL, z, hz, rfl⟩ := hasClass_iff.1 h
  have hv : Continuous fun p => F (1, p) := by fun_prop
  exact hasClass_iff.2 ⟨hv, fun p hp => hF p hp 1, z, hz, relChainClass_eq_of_homologousRel
    (push_mem hu hL hz) (homologousRel_homotopySlice F hF hz.2.1)⟩

/-- **Regular points** of the interior have an injective differential. -/
theorem IsInsideAtlas.jacobianSign_ne_zero_iff {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]
    {o : Manifold.Orientation (𝓡∂ n) W} {κ} (hκ : IsInsideAtlas o κ)
    {ψ : W → EuclideanSpace ℝ (Fin n)} {x : (𝓡∂ n).interior W}
    (hψ : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ψ x) :
    jacobianSign κ (fun x => ψ x) x ≠ 0 ↔
      Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ x) := by
  have hx := (κ x).map_source (hκ.isOrientedAtlas.mem_source x)
  have h0 : (((κ x).symm (κ x x) : (𝓡∂ n).interior W) : W) = x := by
    rw [(κ x).left_inv (hκ.isOrientedAtlas.mem_source x)]
  have h1 := ((hκ.contMDiffOn x).contMDiffAt
    ((κ x).open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 := (hκ.preservesAt x _ hx).bijective_mfderiv
  have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ψ ∘ fun y => ((κ x).symm y : W)) (κ x x) = _ :=
    mfderiv_comp (κ x x) (by rw [h0]; exact hψ.mdifferentiableAt (by simp)) h1
  rw [SignedZeros.jacobianSign_ne_zero_iff, ← mfderiv_eq_fderiv]
  refine (not_congr LinearMap.det_eq_zero_iff_ker_ne_bot).trans (not_not.trans
    (LinearMap.ker_eq_bot.trans ?_))
  refine (iff_of_eq (congrArg (fun A => Function.Injective (DFunLike.coe A)) h3)).trans
    ((Function.Injective.of_comp_iff' _ h2).trans ?_)
  rw [h0]
  exact Iff.rfl

/-- **The hits with the sheets over the zero section** do not change along a homotopy of covectors
that are not zero, and no multiples of `c` over the boundary. -/
theorem sheetHits_eq_of_homotopy [CompactSpace S] {c : Space} (hc : c ≠ 0) {F : ℝ × S → Phase}
    (hF : Continuous F) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, (F (t, p)).2 ≠ 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ (𝓡∂ 2).boundary S, ∀ s : ℝ, (F (t, p)).2 ≠ s • c) :
    sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => c) (zeroSheet fun _ => -c)
        (fun p => F (0, p)) =
      sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => c) (zeroSheet fun _ => -c)
        fun p => F (1, p) := by
  obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
  let U : Opens (EuclideanSpace ℝ (Fin 3)) := thickening (ball 0 (1 / 2))
  let g : wall U ⊕ wall U → Phase := Sum.elim (zeroSheet fun _ => c) (zeroSheet fun _ => -c)
  have hU (p : EuclideanSpace ℝ (Fin 3)) : p ∈ U ↔ ‖Homfly.shadow p‖ < 1 / 2 := by
    change Homfly.shadow p ∈ interior (ball 0 (1 / 2)) ↔ _
    rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
  have hg : IsProperMap g := TopologicalFour.HalfSpaceModels.isProperMap_sumElim
    (isProperMap_zeroSheet (fun p => (hU p).1) (fun p => (hU p).2) contDiff_const fun _ => hc)
    (isProperMap_zeroSheet (fun p => (hU p).1) (fun p => (hU p).2) contDiff_const
      fun _ => neg_ne_zero.2 hc)
  have hgc (q : wall U ⊕ wall U) : ∃ s : ℝ, (g q).2 = s • c := by
    rcases q with q | q
    · exact ⟨_, rfl⟩
    · exact ⟨-q.1.1 0, by simp [g, zeroSheet]⟩
  have hgb (q : wall U ⊕ wall U) (hq : q ∈ (𝓡∂ 4).boundary (wall U ⊕ wall U)) : (g q).2 = 0 := by
    obtain ⟨m | m, rfl⟩ :=
      ((isBoundary_wallEdge U).sumMap (isBoundary_wallEdge U)).2.2.1.superset hq
    exacts [congrArg Prod.snd (zeroSheet_wallEdge (ξ := fun _ => c) m),
      congrArg Prod.snd (zeroSheet_wallEdge (ξ := fun _ => -c) m)]
  -- the hits are a compact set of pairs of interior points
  have hc0 : IsCompact {q : ℝ × S × (wall U ⊕ wall U) | q.1 ∈ Icc 0 1 ∧
      q.2 ∈ hitSet univ (fun p => phaseRoom (F (q.1, p))) (phaseRoom ∘ g)} := by
    convert (isCompact_Icc.prod (isCompact_univ.prod (hg.isCompact_preimage
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ |>.image hF)))).inter_right
      (t := {q : ℝ × S × (wall U ⊕ wall U) | F (q.1, q.2.1) = g q.2.2})
      (isClosed_eq (by fun_prop) (hg.continuous.comp (by fun_prop))) using 1
    ext q
    constructor
    · rintro ⟨h2, h3, -, h4⟩
      have h5 : F (q.1, q.2.1) = g q.2.2 := T.injective (by rw [hT]; exact h4)
      exact ⟨⟨h2, trivial, (q.1, q.2.1), ⟨h2, trivial⟩, h5⟩, h5⟩
    · rintro ⟨⟨h2, -, -⟩, h3 : F (q.1, q.2.1) = g q.2.2⟩
      refine ⟨h2, ⟨trivial, ?_⟩, ?_, congrArg phaseRoom h3⟩
      · rw [← (𝓡∂ 2).compl_boundary]
        intro h4
        obtain ⟨s, hs⟩ := hgc q.2.2
        exact hb _ h2 _ h4 s (by rw [h3, hs])
      · rw [← (𝓡∂ 4).compl_boundary]
        exact fun h4 => h0 _ h2 q.2.1 (by rw [h3, hgb _ h4])
  have hr : Continuous phaseRoom := hT ▸ T.continuous
  have hc1 : IsCompact (hitSet univ (fun p => phaseRoom (F (0, p))) (phaseRoom ∘ g)) := by
    convert (hc0.inter_right (t := {q : ℝ × S × (wall U ⊕ wall U) | q.1 = 0})
      (isClosed_eq (by fun_prop) (by fun_prop))).image continuous_snd using 1
    ext r
    constructor
    · exact fun h => ⟨(0, r), ⟨⟨left_mem_Icc.2 zero_le_one, h⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨_, r⟩, ⟨⟨-, h⟩, rfl⟩, rfl⟩
      exact h
  have hF' (t : ℝ) : Continuous fun p => phaseRoom (F (t, p)) := by fun_prop
  have hg' : Continuous (phaseRoom ∘ g) := hr.comp hg.continuous
  obtain ⟨n, hn⟩ := exists_hasHits isOpen_univ (hF' 0).continuousOn hg' hc1
    (o := (halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens (wall U)))
  have hn' := hn.of_homotopy isOpen_univ (f := fun t p => phaseRoom (F (t, p)))
    (g := fun _ => phaseRoom ∘ g) (hr.comp hF).continuousOn (hg'.comp continuous_snd) hc0
  exact (hn.hitNumber_eq isOpen_univ (hF' 0).continuousOn hg').trans
    (hn'.hitNumber_eq isOpen_univ (hF' 1).continuousOn hg').symm

/-- **Curves in three-space less a point** are near smooth ones that cross the line of `c`
transversally, with the same class and the same hits; the kernel of `ρ` is this line. -/
theorem exists_regular_curve {Q : Opens Space} (hQ : ∀ y, y ∈ Q ↔ y ≠ 0) {c : Space} (hc : c ≠ 0)
    {ρ : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hρ : ∀ y, ρ y = 0 ↔ ∃ s : ℝ, y = s • c)
    [CompactSpace S] {x : S → Space} {w : S → Q} {A} (hx : Continuous x)
    (hA : HasClass {y : Q | ∀ s : ℝ, y.1 ≠ s • c} w A) :
    ∃ v : S → Q, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (fun p => (v p).1) ∧
      HasClass {y : Q | ∀ s : ℝ, y.1 ≠ s • c} v A ∧
      (∀ κ, IsInsideAtlas (BorderedRiemannSurface.orientation S) κ → ∀ p : (𝓡∂ 2).interior S,
        ρ (v p).1 = 0 → jacobianSign κ (fun p : (𝓡∂ 2).interior S => ρ (v p).1) p ≠ 0) ∧
      sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => c) (zeroSheet fun _ => -c)
          (fun p => (x p, (w p).1)) =
        sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => c) (zeroSheet fun _ => -c)
          (fun p => (0, (v p).1)) := by
  obtain ⟨hw, hwL, -⟩ := id hA
  have hw1 : Continuous fun p => (w p).1 := continuous_subtype_val.comp hw
  -- the curve is not near the origin, nor its boundary near the line
  obtain ⟨m, hm, hm1⟩ := isCompact_univ.exists_forall_le' hw1.norm.continuousOn (a := 0)
    fun p _ => norm_pos_iff.2 ((hQ _).1 (w p).2)
  obtain ⟨m', hm', hm1'⟩ := (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞)
    (by simp)).isCompact.exists_forall_le' (ρ.continuous.comp hw1).norm.continuousOn (a := 0)
      fun p hp => norm_pos_iff.2 fun h => by
        obtain ⟨s, hs⟩ := (hρ _).1 h
        exact hwL hp s hs
  obtain ⟨ε, hε, hεm, hερ⟩ : ∃ ε > 0, 2 * ε ≤ m ∧ ‖ρ‖ * (2 * ε) ≤ m' / 4 := by
    refine ⟨min (m / 2) (m' / (8 * (‖ρ‖ + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (m / 2) (m' / (8 * (‖ρ‖ + 1)))]
    · calc ‖ρ‖ * (2 * min (m / 2) (m' / (8 * (‖ρ‖ + 1))))
          ≤ (‖ρ‖ + 1) * (2 * (m' / (8 * (‖ρ‖ + 1)))) := by
            gcongr
            exacts [le_add_of_nonneg_right zero_le_one, min_le_right _ _]
        _ = m' / 4 := by
            field_simp
            norm_num
  -- a smooth curve near it
  obtain ⟨u, hu, -⟩ := hw1.exists_contMDiff_approx (𝓡∂ 2) ⊤ continuous_const (fun _ => hε)
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun p => ρ (u p) :=
    ρ.contDiff.contMDiff.comp u.contMDiff
  -- a right inverse of `ρ`
  obtain ⟨σ, hσ⟩ : ∃ σ : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space, ∀ b, ρ (σ b) = b := by
    have h1 : LinearMap.ker ρ.toLinearMap = ℝ ∙ c := by
      ext y
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      exact (hρ y).trans (exists_congr fun s => eq_comm)
    have h2 := LinearMap.finrank_range_add_finrank_ker ρ.toLinearMap
    rw [h1, finrank_span_singleton hc, finrank_euclideanSpace_fin] at h2
    obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective ρ.toLinearMap
      (Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega))
    exact ⟨LinearMap.toContinuousLinearMap σ, DFunLike.congr_fun hσ⟩
  -- a regular value of the distance from the line
  obtain ⟨κ₀, hκ₀⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation S)
  have hK : IsCompact {p : (𝓡∂ 2).interior S | ‖ρ (u p)‖ ≤ m' / 4} := by
    refine IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (K := {p : S | ‖ρ (u p)‖ ≤ m' / 4})
      (isClosed_le hus.continuous.norm continuous_const).isCompact fun p hp => ⟨⟨p, ?_⟩, rfl⟩
    rw [← (𝓡∂ 2).compl_boundary]
    intro h
    have h1 : m' ≤ ‖ρ (w p).1‖ := hm1' p h
    have h2 := ρ.le_opNorm (u p - (w p).1)
    have h3 : ‖ρ‖ * ‖u p - (w p).1‖ ≤ ‖ρ‖ * (2 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith [(dist_eq_norm _ _).symm.trans_lt (hu p)])
        (norm_nonneg _)
    have h4 := norm_sub_norm_le (ρ (w p).1) (ρ (u p))
    rw [norm_sub_rev, ← map_sub] at h4
    linarith [show ‖ρ (u p)‖ ≤ m' / 4 from hp]
  obtain ⟨η, hη, hηm, hησ⟩ : ∃ η > 0, η ≤ m' / 4 ∧ ‖σ‖ * η ≤ ε := by
    refine ⟨min (m' / 4) (ε / (‖σ‖ + 1)), by positivity, min_le_left _ _, ?_⟩
    calc ‖σ‖ * min (m' / 4) (ε / (‖σ‖ + 1)) ≤ (‖σ‖ + 1) * (ε / (‖σ‖ + 1)) := by
          gcongr
          exacts [le_add_of_nonneg_right zero_le_one, min_le_right _ _]
      _ = ε := by field_simp
  obtain ⟨b, hb, hbn⟩ := (Measure.dense_of_ae (hκ₀.isOrientedAtlas.ae_regular volume hK fun p _ =>
    hκ₀.smoothAt (ψ := fun p => ρ (u p)) hus.contMDiffAt)).inter_nhds_nonempty (ball_mem_nhds 0 hη)
  have hv (p : S) : ‖u p - σ b - (w p).1‖ < 2 * ε := by
    have h1 := norm_sub_le (u p - (w p).1) (σ b)
    have h2 := (σ.le_opNorm b).trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hbn).le (norm_nonneg _))
    rw [sub_right_comm]
    linarith [(dist_eq_norm _ _).symm.trans_lt (hu p)]
  -- the homotopy from the curve to the smooth one
  have ht {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {y z : E} (h : y + t • z = 0) : ‖y‖ ≤ ‖z‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hne (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) (p : S) : (w p).1 + t • (u p - σ b - (w p).1) ≠ 0 :=
    fun h0 => by linarith [ht h h0, hv p, hm1 p trivial]
  have hnl (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) (p : S) (hp : p ∈ (𝓡∂ 2).boundary S) (s : ℝ) :
      (w p).1 + t • (u p - σ b - (w p).1) ≠ s • c := fun h0 => by
    have h1 := (hρ _).2 ⟨s, h0⟩
    rw [map_add, map_smul] at h1
    have h2 := (ρ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv p).le (norm_nonneg ρ))
    linarith [ht h h1, show m' ≤ ‖ρ (w p).1‖ from hm1' p hp]
  have hv1 (p : S) : (w p).1 + (1 : ℝ) • (u p - σ b - (w p).1) = u p - σ b := by
    rw [one_smul, add_sub_cancel]
  refine ⟨fun p => ⟨u p - σ b, (hQ _).2 (hv1 p ▸ hne 1 (right_mem_Icc.2 zero_le_one) p)⟩,
    u.contMDiff.sub contMDiff_const, ?_, fun κ hκ p hp => ?_, ?_⟩
  · let F : C(unitInterval × S, Q) := ⟨fun q => ⟨(w q.2).1 + (q.1 : ℝ) • (u q.2 - σ b - (w q.2).1),
      (hQ _).2 (hne q.1 q.1.2 q.2)⟩, by
        have := u.contMDiff.continuous
        fun_prop⟩
    have h0 : w = fun p => F (0, p) := funext fun p => Subtype.ext (by simp [F])
    rw [h0] at hA
    convert hasClass_of_homotopy (L := {y : Q | ∀ s : ℝ, y.1 ≠ s • c}) F
      (fun p hp t => hnl t t.2 p hp) hA using 1
    exact funext fun p => Subtype.ext (hv1 p).symm
  · have h1 : ρ (u p) = b := by
      rw [← sub_eq_zero, ← hσ b, ← map_sub]
      exact hp
    have h2 : ‖ρ (u p)‖ ≤ m' / 4 := by
      rw [h1]
      exact (mem_ball_zero_iff.1 hbn).le.trans hηm
    have h2 := hb p h2 h1
    have h3 := (hκ.jacobianSign_ne_zero_iff (ψ := fun p => ρ (u p)) hus.contMDiffAt).2
      ((hκ₀.jacobianSign_ne_zero_iff (ψ := fun p => ρ (u p)) hus.contMDiffAt).1 h2)
    rw [← jacobianSign_sub_const _ b] at h3
    simpa only [map_sub, hσ] using h3
  · have hu' := u.contMDiff.continuous
    have h1 := sheetHits_eq_of_homotopy hc (F := fun q : ℝ × S =>
      ((1 - q.1) • x q.2, (w q.2).1 + q.1 • (u q.2 - σ b - (w q.2).1))) (by fun_prop) hne hnl
    simpa only [sub_zero, one_smul, zero_smul, add_zero, sub_self,
      add_sub_cancel] using h1

end BareCurves
