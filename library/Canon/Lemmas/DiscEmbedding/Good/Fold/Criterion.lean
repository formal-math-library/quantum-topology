/-
A dual disc homotopic to a folded one has signed self count zero.
-/
import Canon.Lemmas.DiscEmbedding.Good.Fold.Count
import Canon.Lemmas.Manifold.TubeIntersection.Generic
import Canon.Lemmas.Manifold.TubeIntersection.Homotopy
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Folded maps and dual discs without signed self plumbings

A map of the plane is foldable when, for each compact subset of `W`, it is deformed, away from the
puncture and fixed near infinity, to a map which outside an open set `U` lies at real levels off
the compact set, and which on `U` is kept by the conjugation.  The pairs of such a map and a
pushoff off the real line cancel in twos, and the intersection number survives homotopies, so a
dual disc whose closed-up core is homotopic to a foldable map has signed self count zero.

## Main definitions and results

* `DiscEmbedding.IsFoldable`: foldable maps.
* `DiscEmbedding.DualDisc.selfCount_eq_zero_of_isFoldable`: the criterion.
-/

open Set Filter Metric Function Complex Topology Module MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Foldable maps of the plane, for the torus `R`, the level `L` and the radius `c`: off any
compact part of `W` they are deformed to maps which are folded by the conjugation on an open set
and lie at real levels of the torus outside it. -/
def IsFoldable (J : ModelWithCorners ℝ EM HM) (W : Set M) (R : ℂ × ℂ → M) (L c : ℝ)
    (f : ℂ → M) : Prop :=
  ∀ K : Set M, IsCompact K → K ⊆ W → ∃ (H : ℝ × ℂ → M) (R₀ : ℝ) (U : Set ℂ), 1 < R₀ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J ∞ H ∧
    (∀ t a, R₀ ≤ ‖a‖ → H (t, a) = R ((c : ℂ) / a, (L : ℂ))) ∧
    (∀ t a, H (t, a) ≠ R (0, (L : ℂ))) ∧ (∀ a, H (0, a) = f a) ∧
    IsOpen U ∧ (∀ a, conj a ∈ U ↔ a ∈ U) ∧ (∀ a ∈ U, H (1, conj a) = H (1, a)) ∧
    ∀ a ∉ U, ∃ (z : ℂ) (q : ℝ), H (1, a) = R (z, (L : ℂ) + (q : ℂ)) ∧ H (1, a) ∉ K

/-- The conjugation reverses the orientation of the plane. -/
theorem not_carriesOrientation_conj :
    ¬Manifold.CarriesOrientation (finBasis ℝ ℂ).orientation (finBasis ℝ ℂ).orientation
      (conjCLE : ℂ →L[ℝ] ℂ) := by
  rintro ⟨A, hA, ho⟩
  have hA' : (A : ℂ →ₗ[ℝ] ℂ) = (conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun v => hA v
  rw [show finCongr A.finrank_eq = Equiv.refl _ from rfl, _root_.Orientation.reindex_refl, Equiv.refl_apply] at ho
  have := (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).1 ho
  rw [hA', det_conjLIE] at this
  linarith

variable [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M] {W : Set M} {ι : Type*}
  {S : DualSystem J W ι} {i : ι}

omit [T2Space M] in
/-- A map folded by the conjugation where it meets the pushoff has intersection number zero. -/
theorem DualDisc.intersectionNumber_eq_zero_of_fold (δ : DualDisc S i)
    (o : Manifold.Orientation J M) {f : ℂ → M} (hf : ContMDiff 𝓘(ℝ, ℂ) J ∞ f) {U : Set ℂ}
    (hU : IsOpen U) (hUc : ∀ a, conj a ∈ U ↔ a ∈ U) (hfold : ∀ a ∈ U, f (conj a) = f a) {v : ℂ}
    (hmeet : ∀ a b, f a = δ.closedTube (b, v) → a ∈ U) :
    Manifold.intersectionNumber planeOrientation planeOrientation o f
      (fun b => δ.closedTube (b, v)) = 0 := by
  have hG := δ.isLocalDiffeomorph_closedTube
  set sgn : ℂ × ℂ → ℤ := fun x => Manifold.intersectionSign planeOrientation planeOrientation o f
    (fun b => δ.closedTube (b, v)) x.1 x.2 with hsgn
  have hψ : ∀ x : ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => conj z) x (conjCLE : ℂ →L[ℝ] ℂ) :=
    fun x => (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt
  have key : ∀ x b, sgn (conj x, b) = -sgn (x, b) := by
    intro x b
    by_cases hx : x ∈ U
    swap
    · have h1 : f x ≠ δ.closedTube (b, v) := fun h => hx (hmeet _ _ h)
      have h2 : f (conj x) ≠ δ.closedTube (b, v) := fun h => hx ((hUc x).1 (hmeet _ _ h))
      simp only [hsgn]
      rw [Manifold.intersectionSign_of_ne (g := fun b => δ.closedTube (b, v)) h1,
        Manifold.intersectionSign_of_ne (g := fun b => δ.closedTube (b, v)) h2, neg_zero]
    by_cases he : f x = δ.closedTube (b, v)
    swap
    · simp only [hsgn]
      rw [Manifold.intersectionSign_of_ne (g := fun b => δ.closedTube (b, v)) he,
        Manifold.intersectionSign_of_ne (g := fun b => δ.closedTube (b, v))
          (by rwa [hfold x hx]), neg_zero]
    set s := (hG (b, v)).localInverse with hs
    have hsb : s (δ.closedTube (b, v)) = (b, v) :=
      (hG (b, v)).localInverse_left_inv (hG (b, v)).localInverse_mem_target
    have hGs : (fun y => δ.closedTube (s y)) =ᶠ[𝓝 (δ.closedTube (b, v))] id :=
      (hG (b, v)).localInverse_eventuallyEq_right
    have hsd : ∀ y, y = δ.closedTube (b, v) →
        MDifferentiableAt J (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) s y := fun y hy =>
      hy ▸ (hG (b, v)).localInverse_contMDiffAt.mdifferentiableAt (by simp)
    have h1 := Manifold.intersectionSign_pushoff_eq (oA := planeOrientation)
      (oB := planeOrientation) (oN := o) (f := f) (G := δ.closedTube) (s := s)
      (ψ := (id : ℂ → ℂ)) (x := x) (b := b) (v := v) (by rw [id, he, hsb])
      (by rw [id, he]; exact hGs) (hG.mdifferentiable (by simp) _)
      (hG.mfderivToContinuousLinearEquiv (by simp) _).bijective (hsd _ he)
      (hf.mdifferentiableAt (by simp)) mdifferentiableAt_id
      (by rw [mfderiv_id]; exact bijective_id)
    have he' : f (conj x) = δ.closedTube (b, v) := (hfold x hx).trans he
    have h2 := Manifold.intersectionSign_pushoff_eq (oA := planeOrientation)
      (oB := planeOrientation) (oN := o) (f := f) (G := δ.closedTube) (s := s)
      (ψ := fun z : ℂ => conj z) (x := x) (b := b) (v := v) (by rw [he', hsb])
      (by rw [he']; exact hGs) (hG.mdifferentiable (by simp) _)
      (hG.mfderivToContinuousLinearEquiv (by simp) _).bijective (hsd _ he')
      (hf.mdifferentiableAt (by simp)) (hψ x).mdifferentiableAt
      (by rw [(hψ x).mfderiv]; exact conjCLE.bijective)
    have hev : (fun z => (s (f (conj z))).2) =ᶠ[𝓝 x] fun z => (s (f (id z))).2 := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [hfold z hz, id]
    rw [hev.fderiv_eq] at h2
    have hP : Manifold.pushoffSign planeOrientation planeOrientation o δ.closedTube
        (fun z : ℂ => conj z) (b, v) x = -Manifold.pushoffSign planeOrientation planeOrientation o
          δ.closedTube (id : ℂ → ℂ) (b, v) x := by
      have hid : Manifold.CarriesOrientation (E := ℂ) (E' := ℂ) (finBasis ℝ ℂ).orientation
          (planeOrientation.toFun (id x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) x) := by
        rw [mfderiv_id]
        exact Manifold.CarriesOrientation.id _
      have hconj : ¬Manifold.CarriesOrientation (E := ℂ) (E' := ℂ) (finBasis ℝ ℂ).orientation
          (planeOrientation.toFun (conj x))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => conj z) x) := by
        rw [(hψ x).mfderiv]
        exact not_carriesOrientation_conj
      unfold Manifold.pushoffSign
      split_ifs with g1 g2 g2
      · exact (hconj (g1.1 (g2.2 hid))).elim
      · ring
      · ring
      · exact (g1 (iff_of_false (fun h => g2 (iff_of_true h hid)) hconj)).elim
    simp only [hsgn]
    rw [h2, hP]
    rw [show Manifold.intersectionSign planeOrientation planeOrientation o f
      (fun b => δ.closedTube (b, v)) x b = _ from h1]
    ring
  have h := finsum_comp_equiv ((conjLIE.toLinearEquiv.toEquiv).prodCongr (Equiv.refl ℂ)) (f := sgn)
  have h' : ∑ᶠ p, sgn ((conjLIE.toLinearEquiv.toEquiv).prodCongr (Equiv.refl ℂ) p) =
      -∑ᶠ p, sgn p := by
    rw [← finsum_neg_distrib]
    exact finsum_congr fun p => key p.1 p.2
  change ∑ᶠ p, sgn p = 0
  linarith [h.symm.trans h']

omit [IsManifold J ∞ M] [IsManifold J 1 M] [FiniteDimensional ℝ EM] in
/-- A homotopy fixed near infinity and missing the puncture meets small pushoffs off the real
line in a bounded region. -/
theorem DualDisc.eventually_homotopy_mem (δ : DualDisc S i) {H : ℝ × ℂ → M} (hH : Continuous H)
    {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hfar : ∀ t a, R₀ ≤ ‖a‖ → H (t, a) = S.torus i ((δ.holeRadius : ℂ) / a, (δ.level : ℂ)))
    (hne : ∀ t a, H (t, a) ≠ S.torus i (0, (δ.level : ℂ))) :
    ∃ R₁ : ℝ, ∀ᶠ v in 𝓝 (0 : ℂ), v.im ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      H (t, a) = δ.closedTube (b, v) → ‖a‖ ≤ R₀ ∧ ‖b‖ ≤ R₁ := by
  have hc := δ.holeRadius_mem.1
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa [φ] using (OpenPartialHomeomorph.continuous_univBall (0 : ℂ) δ.disc.radius).tendsto 0
  -- the deep part of the small disc
  have h1 := (hφ.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))).eventually
    (δ.eventually_disc_ne (isCompact_closedBall (0 : ℂ) (δ.holeRadius / R₀)) fun z hz =>
      (mem_closedBall_zero_iff.1 hz).trans_lt (div_lt_self hc hR₀))
  -- the puncture
  set K := H '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R₀) with hK
  have hKc : IsClosed K :=
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image hH).isClosed
  have h0 : ∀ᶠ w : ℂ × ℂ in 𝓝 0, S.torus i (w.1, (δ.level : ℂ) + w.2) ∉ K := by
    have hcont : ContinuousAt (fun w : ℂ × ℂ => S.torus i (w.1, (δ.level : ℂ) + w.2)) 0 :=
      ((S.isTube i).contMDiff.continuous.comp (by fun_prop)).continuousAt
    refine hcont.eventually (hKc.isOpen_compl.mem_nhds ?_)
    rintro ⟨⟨t, a⟩, -, he⟩
    exact hne t a (by simpa using he)
  obtain ⟨ε, hε, hεK⟩ := Metric.eventually_nhds_iff.1 h0
  refine ⟨max 1 (2 * δ.holeRadius / ε), ?_⟩
  filter_upwards [h1, hφ.eventually (ball_mem_nhds (0 : ℂ) hε)] with v hv hvε him t ht a b he
  have hlev : (δ.level : ℂ) + φ v ≠ δ.level := by
    simpa [φ] using fun h => im_univBall_ne_zero δ.disc.radius_pos him (by rw [h, zero_im])
  have ha : ‖a‖ ≤ R₀ := not_lt.1 fun ha => by
    rw [hfar t a ha.le] at he
    rcases lt_or_ge ‖b‖ 1 with hb | hb
    · rw [δ.closedTube_of_le_one hb.le] at he
      refine hv b (mem_closedBall_zero_iff.2 hb.le) _ ?_ (by simpa using he.symm)
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hc.le]
      exact div_le_div_of_nonneg_left hc.le (by linarith) ha.le
    · rw [δ.closedTube_of_one_le hb] at he
      exact hlev (((S.isTube i).eq_iff _ _).1 he).1.symm
  refine ⟨ha, not_lt.1 fun hb => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_lt_iff.1 hb
  have hb0 : 0 < ‖b‖ := by linarith
  rw [δ.closedTube_of_one_le hb1.le] at he
  refine hεK (y := ((δ.holeRadius : ℂ) / b, φ v)) ?_
    ⟨(t, a), ⟨ht, mem_closedBall_zero_iff.2 ha⟩, he⟩
  rw [dist_zero_right, Prod.norm_def, max_lt_iff]
  refine ⟨?_, mem_ball_zero_iff.1 hvε⟩
  rw [norm_div, Complex.norm_of_nonneg hc.le, div_lt_iff₀ hb0]
  have := (div_lt_iff₀ hε).1 hb2
  nlinarith

/-- **The criterion.** A dual disc whose closed-up core is homotopic, missing the puncture and
fixed near infinity, to a foldable map has signed self count zero. -/
theorem DualDisc.selfCount_eq_zero_of_isFoldable (δ : DualDisc S i) (hW : IsOpen W)
    (o : Manifold.Orientation J M) {f : ℂ → M}
    (hfold : IsFoldable J W (S.torus i) δ.level δ.holeRadius f) {H : ℝ × ℂ → M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J ∞ H) {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hfar : ∀ t a, R₀ ≤ ‖a‖ → H (t, a) = S.torus i ((δ.holeRadius : ℂ) / a, (δ.level : ℂ)))
    (hne : ∀ t a, H (t, a) ≠ S.torus i (0, (δ.level : ℂ)))
    (h0 : ∀ a, H (0, a) = δ.closedTube (a, 0)) (h1 : ∀ a, H (1, a) = f a) :
    δ.disc.selfCount () = 0 := by
  have hG := δ.isLocalDiffeomorph_closedTube
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) J
  obtain ⟨k, hk, hcount⟩ := δ.exists_intersectionNumber_eq o
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius
  -- a compact neighbourhood of the disc
  have hDc : IsCompact δ.disc.support := isCompact_iUnion fun j =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((δ.disc.contMDiffOn j).continuousOn.comp (by fun_prop) fun x hx =>
        ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self δ.disc.radius_pos⟩)
  obtain ⟨K, hKc, hKD, hKW⟩ := exists_compact_between hDc hW δ.support_subset
  obtain ⟨F, R₂, U, hR₂, hF, hFfar, hFne, hF0, hU, hUc, hUfold, hout⟩ := hfold K hKc hKW
  have hKv : ∀ᶠ v in 𝓝 (0 : ℂ), ∀ b ∈ closedBall (0 : ℂ) 1, δ.closedTube (b, v) ∈ K := by
    refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun v b => δ.closedTube (b, v) ∈ K) fun b hb => ?_
    have hc : ContinuousAt (fun q : ℂ × ℂ => δ.closedTube (q.2, q.1)) (0, b) :=
      (hG.contMDiff.continuous.comp (by fun_prop)).continuousAt
    refine (hc.eventually (isOpen_interior.mem_nhds ?_)).mono fun q hq => interior_subset hq
    show δ.closedTube (b, 0) ∈ interior K
    rw [δ.closedTube_zero_of_le_one (mem_closedBall_zero_iff.1 hb)]
    exact hKD (mem_iUnion.2 ⟨(), b, hb, rfl⟩)
  obtain ⟨R₁, hb₁⟩ := δ.eventually_homotopy_mem hH.continuous hR₀ hfar hne
  obtain ⟨R₃, hb₃⟩ := δ.eventually_homotopy_mem hF.continuous hR₂ hFfar hFne
  -- generic parameters
  have hsl : ∀ {G : ℝ × ℂ → M}, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J ∞ G → ∀ t : ℝ,
      ContMDiff 𝓘(ℝ, ℂ) J ∞ fun a => G (t, a) := fun hG t =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  set μ : Measure ℂ := Measure.addHaar
  obtain ⟨Z₀, hZ₀, hT₀⟩ := Manifold.exists_null_forall_transverse μ planeOrientation o hG
    (hsl hH 0) (isCompact_closedBall (0 : ℂ) R₀) (isCompact_closedBall (0 : ℂ) R₁) 1
  obtain ⟨Z₁, hZ₁, hT₁⟩ := Manifold.exists_null_forall_transverse μ planeOrientation o hG
    (hsl hH 1) (isCompact_closedBall (0 : ℂ) R₀) (isCompact_closedBall (0 : ℂ) R₁) 1
  obtain ⟨Z₂, hZ₂, hT₂⟩ := Manifold.exists_null_forall_transverse μ planeOrientation o hG
    (hsl hF 1) (isCompact_closedBall (0 : ℂ) R₂) (isCompact_closedBall (0 : ℂ) R₃) 1
  obtain ⟨ε, hε, hgood⟩ := Metric.eventually_nhds_iff.1
    ((((eventually_nhdsWithin_iff.1 hcount).and hKv).and
      (hb₁.eventually_nhds.and hb₃.eventually_nhds)).and (ball_mem_nhds (0 : ℂ) one_pos))
  set O : Set ℂ := ball 0 ε ∩ {v | v.im ≠ 0} with hO
  have hOpos : μ O ≠ 0 := ((isOpen_ball.inter (isOpen_ne_fun continuous_im continuous_const)).measure_pos
    μ ⟨((ε / 2 : ℝ) : ℂ) * I, by simp [abs_of_pos hε, hε], by simp [hε.ne']⟩).ne'
  obtain ⟨v, ⟨hvε, him⟩, hvZ⟩ : ∃ v ∈ O, v ∉ Z₀ ∪ Z₁ ∪ Z₂ := by
    by_contra! h
    exact hOpos (measure_mono_null h (measure_union_null (measure_union_null hZ₀ hZ₁) hZ₂))
  simp only [mem_union, not_or] at hvZ
  obtain ⟨⟨⟨hcv, hKv'⟩, hb₁', hb₃'⟩, hv1⟩ :=
    hgood (show dist v 0 < ε from hvε)
  have hv1' : ‖v‖ ≤ 1 := (mem_ball_zero_iff.1 hv1).le
  have hv0 : v ≠ 0 := fun h => him (by rw [h, zero_im])
  have hnear : ∀ᶠ u in 𝓝 v, u.im ≠ 0 :=
    (isOpen_ne_fun continuous_im continuous_const).eventually_mem him
  have hmem : ∀ {G : ℝ × ℂ → M} {A B : ℝ}, (v.im ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      G (t, a) = δ.closedTube (b, v) → ‖a‖ ≤ A ∧ ‖b‖ ≤ B) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      G (t, a) = δ.closedTube (b, v) → a ∈ closedBall (0 : ℂ) A ∧ b ∈ closedBall (0 : ℂ) B :=
    fun h t ht a b he => (h him t ht a b he).imp mem_closedBall_zero_iff.2 mem_closedBall_zero_iff.2
  have ht0 := hT₀ v hv1' hvZ.1.1 (hmem hb₁'.self_of_nhds 0 (left_mem_Icc.2 zero_le_one))
  have ht1 := hT₁ v hv1' hvZ.1.2 (hmem hb₁'.self_of_nhds 1 (right_mem_Icc.2 zero_le_one))
  have ht2 := hT₂ v hv1' hvZ.2 (hmem hb₃'.self_of_nhds 1 (right_mem_Icc.2 zero_le_one))
  have hball : ∀ {r : ℝ} {a : ℂ}, ‖a‖ ≤ r → a ∈ interior (closedBall (0 : ℂ) (|r| + 1)) :=
    fun {r a} h => interior_mono (Subset.refl _) (by
      rw [interior_closedBall _ (by positivity), mem_ball_zero_iff]
      linarith [le_abs_self r])
  have hinv : ∀ {G : ℝ × ℂ → M}, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J ∞ G → ∀ {A B : ℝ},
      (∀ t a, A ≤ ‖a‖ → G (t, a) = S.torus i ((δ.holeRadius : ℂ) / a, (δ.level : ℂ))) →
      (∀ᶠ u in 𝓝 v, u.im ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
        G (t, a) = δ.closedTube (b, u) → ‖a‖ ≤ A ∧ ‖b‖ ≤ B) →
      Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J (fun a => G (0, a)) (fun b => δ.closedTube (b, v)) →
      Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J (fun a => G (1, a)) (fun b => δ.closedTube (b, v)) →
      Manifold.intersectionNumber planeOrientation planeOrientation o (fun a => G (0, a))
          (fun b => δ.closedTube (b, v)) =
        Manifold.intersectionNumber planeOrientation planeOrientation o (fun a => G (1, a))
          (fun b => δ.closedTube (b, v)) := fun {G} hGs A B hGfar hGb hg0 hg1 =>
    Manifold.intersectionNumber_pushoff_eq_of_homotopy hG hGs
      (isCompact_closedBall (0 : ℂ) A) (fun t a ha => by
        rw [mem_closedBall_zero_iff, not_le] at ha
        rw [hGfar t a ha.le, hGfar 0 a ha.le])
      (isCompact_closedBall (0 : ℂ) (|A| + 1)) (isCompact_closedBall (0 : ℂ) (|B| + 1))
      ((hnear.and hGb).mono fun u hu t ht a b he => (hu.2 hu.1 t ht a b he).imp hball hball)
      hg0 hg1
  have hFt : (fun a => F (0, a)) = fun a => H (1, a) := funext fun a => (hF0 a).trans (h1 a).symm
  have e1 := hinv hH hfar hb₁' ht0 ht1
  have e2 := hinv hF hFfar hb₃' (by rw [hFt]; exact ht1) ht2
  have e3 : Manifold.intersectionNumber planeOrientation planeOrientation o (fun a => F (1, a))
      (fun b => δ.closedTube (b, v)) = 0 := by
    refine δ.intersectionNumber_eq_zero_of_fold o (hsl hF 1) hU hUc hUfold fun a b he => ?_
    by_contra ha
    obtain ⟨z, q, hzq, hK'⟩ := hout a ha
    rcases le_or_gt ‖b‖ 1 with hb | hb
    · exact hK' (he ▸ hKv' b (mem_closedBall_zero_iff.2 hb))
    · rw [δ.closedTube_of_one_le hb.le] at he
      have h2 := congrArg Complex.im (((S.isTube i).eq_iff _ _).1 (hzq.symm.trans he)).1
      exact im_univBall_ne_zero δ.disc.radius_pos him (by simpa using h2.symm)
  have hN := hcv hv0
  rw [show (fun a => δ.closedTube (a, 0)) = fun a => H (0, a) from funext fun a => (h0 a).symm,
    e1, ← hFt, e2, e3] at hN
  exact (mul_eq_zero.1 hN.symm).resolve_left hk

end DiscEmbedding
