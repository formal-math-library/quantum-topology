/-
Maps near a diffeomorphism of surfaces with boundary.
-/
import Canon.Lemmas.BareCurves.Position.Near
import Canon.Lemmas.BareCurves.Slice.Double
import Canon.Lemmas.BareCurves.SmoothLimits
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen

/-!
# Maps near a diffeomorphism

Diffeomorphisms of compact surfaces with boundary are maps to the double with the boundary on the
seam.  Conversely, maps to the double that are near a diffeomorphism, with their first derivatives,
are diffeomorphisms if they take the boundary to the seam.

## Main result

* `BareCurves.Double.eventually_exists_diffeomorph`.
-/

open Filter Function Manifold Metric Set Topology
open StatementNotions.OpenModuli (toComplex toComplex_apply toComplex_symm_toComplex)
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- Near each of its points the first copy is given by a function. -/
private theorem exists_function (p : S) : ∃ G : Double S → ℂ,
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (upper p) = ContinuousLinearMap.id ℝ ℂ ∧
      ∀ᶠ y in 𝓝 (upper p), (0 ≤ (G y).im → y ∈ range upper) ∧ (y ∈ seam S → (G y).im = 0) := by
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, ℂ) (upper p)) := inferInstance
  have h : (fun y => χ y • extChartAt 𝓘(ℝ, ℂ) (upper p) y) =ᶠ[𝓝 (upper p)]
      extChartAt 𝓘(ℝ, ℂ) (upper p) := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]
  refine ⟨_, χ.contMDiff_smul contMDiffOn_extChartAt, ?_, ?_⟩
  · rw [h.mfderiv_eq, mfderiv_extChartAt_self]
    rfl
  have hc := chart_mem_atlas (EuclideanHalfSpace 2) p
  filter_upwards [h, (chartAt ℂ (upper p)).open_source.mem_nhds (mem_chart_source ℂ (upper p))]
    with y hy hys
  rw [hy]
  have hy' : extChartAt 𝓘(ℝ, ℂ) (upper p) y = coord (chartAt _ p) y := rfl
  rw [hy']
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := (chart _ hc).left_inv hys
    rw [← h1]
    exact ⟨_, (point_of_nonneg _ h0).symm⟩
  · rintro ⟨s, hs, rfl⟩
    rw [coord_upper]
    exact (im_toComplex_eq_zero hc hys).2 hs

section Near

variable {κ : Type*} {l : Filter κ} {v : κ → S → Double S}
  (hv : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (v k))
  (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, ℂ) l v upper univ)
  (hb : ∀ k, MapsTo (v k) ((𝓡∂ 2).boundary S) (seam S))

include hv h

include hb in
/-- The images of the maps near the first copy are in it. -/
private theorem eventually_mem_range (p : S) : ∀ᶠ q in l ×ˢ 𝓝 p, v q.1 q.2 ∈ range upper := by
  have h0 := h.tendsto (mem_univ p)
  by_cases hp : p ∈ (𝓡∂ 2).boundary S
  · obtain ⟨G, hG, hG', hGp⟩ := exists_function p
    have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (G ∘ upper) p (EuclideanSpace.single 0 (1 : ℝ)) =
        Complex.I := by
      rw [mfderiv_comp p (hG.mdifferentiable (by simp) _) (hasMFDerivAt_upper p).mdifferentiableAt,
        hG', (hasMFDerivAt_upper p).mfderiv]
      refine (toComplex_apply _).trans ?_
      apply Complex.ext <;> simp
    have h2 := (h.comp (hG.of_le (by simp)) (fun k => (hv k).mdifferentiable (by simp))
      (isHalf_upper.contMDiff.mdifferentiable (by simp))).eventually_exists_foot isOpen_univ
        (fun k => (hG.comp (hv k)).contMDiffOn) (mem_univ p) hp (h0.eventually hGp) one_half_pos
    filter_upwards [h2, h0.eventually hGp] with q ⟨b, hbS, y, hy, _, hbG, hq⟩ hqG
    refine hqG.1 ?_
    have h3 := (Complex.abs_im_le_norm _).trans hq
    rw [h1] at h3
    have h4 := (abs_le.1 h3).1
    simp [hbG.2 (hb _ hbS)] at h4
    linarith
  · have h1 : upper p ∉ range lower := by
      rintro ⟨s, hs⟩
      exact hp (upper_eq_lower_iff.1 hs.symm).2
    filter_upwards [h0.eventually (isClosedEmbedding_lower.isClosed_range.isOpen_compl.mem_nhds h1)]
      with q hq
    obtain ⟨s, hs⟩ | ⟨s, hs⟩ := upper_or_lower (v q.1 q.2)
    exacts [⟨s, hs.symm⟩, (hq ⟨s, hs.symm⟩).elim]

/-- The maps near the first copy are injective immersions. -/
private theorem eventually_injective [CompactSpace S] : ∀ᶠ k in l, Injective (v k) ∧
    ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (v k) p) := by
  have hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℂ) (upper : S → Double S) :=
    isHalf_upper.contMDiff.mdifferentiable (by simp)
  have hd (p : S) : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (upper : S → Double S) p) := by
    rw [(hasMFDerivAt_upper p).mfderiv]
    exact toComplex.injective
  have hv' (k) := (hv k).mdifferentiable (n := ∞) (by simp)
  have h1 : ∀ᶠ k in l, ∀ P : S × S, v k P.1 = v k P.2 → P.1 = P.2 :=
    eventually_forall_of_nhds fun ⟨p, q⟩ => by
      rcases eq_or_ne p q with rfl | hpq
      · exact h.eventually_eq_of_eq hv' hu (mem_univ p) (hd p)
      · have h2 := ((h.tendsto (mem_univ p)).comp
          (tendsto_fst.prodMk ((continuous_fst.tendsto (p, q)).comp tendsto_snd))).prodMk_nhds
            ((h.tendsto (mem_univ q)).comp (tendsto_fst.prodMk ((continuous_snd.tendsto
              (p, q)).comp tendsto_snd)))
        exact (h2.eventually (isClosed_diagonal.isOpen_compl.mem_nhds
          (isClosedEmbedding_upper.injective.ne hpq))).mono fun r hr h => (hr h).elim
  have h2 : ∀ᶠ k in l, ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (v k) p) :=
    eventually_forall_of_nhds fun p => h.eventually_injective hv' hu (mem_univ p) (hd p)
  filter_upwards [h1, h2] with k hk hk' using ⟨fun p q => hk (p, q), hk'⟩

end Near

section Diffeomorph

variable {v : S → Double S} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v) (hr : ∀ p, v p ∈ range upper)

include hv hr

/-- Smooth maps to the first copy are smooth maps to the surface. -/
theorem contMDiff_fold_comp : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (fold ∘ v) := fun p => by
  refine contMDiffAt_iff_target.2
    ⟨(continuous_fold.comp hv.continuous).continuousAt, ?_⟩
  refine ((toComplex.symm.contDiff.contMDiff.contMDiffAt (n := ∞)).comp p
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := v p)).comp p (hv p))).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
  obtain ⟨s, hs⟩ := hr q
  change extChartAt (𝓡∂ 2) (fold (v p)) (fold (v q)) =
    toComplex.symm (coord (chartAt _ (fold (v p))) (v q))
  rw [← hs, coord_upper, toComplex_symm_toComplex]
  rfl

variable (hd : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) v p))
include hd

private theorem bijective_mfderiv (p : S) : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fold ∘ v) p) := by
  have h1 : upper ∘ fold ∘ v = v := funext fun q => by
    obtain ⟨s, hs⟩ := hr q
    rw [comp_apply, comp_apply, ← hs]
    rfl
  have h2 := hd p
  rw [← h1, mfderiv_comp p (hasMFDerivAt_upper _).mdifferentiableAt
    ((contMDiff_fold_comp hv hr).mdifferentiable (by simp) p)] at h2
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (fold ∘ v) p
  have h3 : Injective A := Injective.of_comp h2
  exact ⟨h3, LinearMap.surjective_of_injective (f := A.toLinearMap) h3⟩

/-- Interior points are mapped to interior points. -/
private theorem fold_mem_interior {p : S} (hp : p ∈ (𝓡∂ 2).interior S) :
    fold (v p) ∈ (𝓡∂ 2).interior S :=
  ((contMDiff_fold_comp hv hr).mdifferentiable (by simp) p).isInteriorPoint_of_surjective_mfderiv
    (bijective_mfderiv hv hr hd p).2 hp

/-- An injective immersion to the first copy with the boundary on the seam is a diffeomorphism if
each interior point is joined to its image in the interior. -/
private theorem exists_diffeomorph [CompactSpace S] (hi : Injective v)
    (hb : MapsTo v ((𝓡∂ 2).boundary S) (seam S)) (hT : ∀ s ∈ (𝓡∂ 2).interior S,
      ∃ T ⊆ (𝓡∂ 2).interior S, IsPreconnected T ∧ s ∈ T ∧ fold (v s) ∈ T) :
    ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, ∀ p, v (e p) = upper p := by
  have hg := contMDiff_fold_comp hv hr
  have hg' := bijective_mfderiv hv hr hd
  have hup (p : S) : upper (fold (v p)) = v p := by
    obtain ⟨s, hs⟩ := hr p
    rw [← hs]
    rfl
  have hcl : IsClosedMap (fold ∘ v) := hg.continuous.isClosedMap
  let A := (fold ∘ v) '' (𝓡∂ 2).interior S
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun _ ⟨p, hp, hpA⟩ => hpA ▸
    map_nhds_eq_of_surjective_mfderiv ((hg p).of_le (by simp)) (hg' p).2 hp ▸
      image_mem_map (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds hp)
  have hA' : closure A ∩ (𝓡∂ 2).interior S ⊆ A := by
    rintro y ⟨hy, hyi⟩
    obtain ⟨q, -, rfl⟩ :=
      (hcl _ isClosed_univ).closure_subset_iff.2 (image_mono (subset_univ _)) hy
    by_contra hq
    have hq' : q ∈ (𝓡∂ 2).boundary S := by
      rw [← (𝓡∂ 2).compl_interior]
      exact fun h => hq ⟨q, h, rfl⟩
    obtain ⟨s, hs, hsq⟩ := hb hq'
    rw [comp_apply, ← hsq, ← (𝓡∂ 2).compl_boundary] at hyi
    exact hyi hs
  have h1 : (𝓡∂ 2).interior S ⊆ range (fold ∘ v) := fun s hs => by
    obtain ⟨T, hTi, hTp, hsT, hgT⟩ := hT s hs
    exact image_subset_range _ _ (hTp.subset_of_closure_inter_subset hA ⟨_, hgT, s, hs, rfl⟩
      (fun y hy => hA' ⟨hy.1, hTi hy.2⟩) hsT)
  have h2 : range (fold ∘ v) = univ := univ_subset_iff.1
    (((𝓡∂ 2).dense_interior (M := S)).closure_eq ▸ closure_minimal h1 hcl.isClosed_range)
  obtain ⟨e, he⟩ := exists_diffeomorph_eq_of_isClosedMap hg ⟨fun p q h => hi ((hup p).symm.trans
    ((congrArg upper h).trans (hup q))), range_eq_univ.1 h2⟩ hcl hg'
  exact ⟨e.symm, fun p => (hup _).symm.trans
    (congrArg upper ((congrFun he _).symm.trans (e.apply_symm_apply p)))⟩

end Diffeomorph

/-- **Maps near a diffeomorphism** that take the boundary to the seam are diffeomorphisms. -/
theorem eventually_exists_diffeomorph {R : Type} [TopologicalSpace R]
    [ChartedSpace (EuclideanHalfSpace 2) R] [CompactSpace S]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℝ} (hr : 0 < r) {w : W → R → Double S}
    (hw : ContMDiffOn (𝓘(ℝ, W).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ) ∞ (fun x : W × R => w x.1 x.2)
      (ball 0 r ×ˢ univ))
    (hb : ∀ x ∈ ball (0 : W) r, MapsTo (w x) ((𝓡∂ 2).boundary R) (seam S))
    (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ R) (h0 : ∀ p, w 0 (θ p) = upper p) {D : Set (S × S)}
    (hD : D ∈ 𝓝ˢ (diagonal S)) :
    ∀ᶠ x in 𝓝 (0 : W), ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ R, (∀ p, w x (e p) = upper p) ∧
      ∀ p, (p, θ.symm (e p)) ∈ D := by
  have hw' (x : W) (hx : x ∈ ball 0 r) (p : S) : ContMDiffAt (𝓘(ℝ, W).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : W × S => w q.1 (θ q.2)) (x, p) :=
    (hw.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)).comp (x, p)
      (contMDiffAt_fst.prodMk ((θ.contMDiff p).comp _ contMDiffAt_snd))
  let v (x : ball (0 : W) r) (p : S) := w x (θ p)
  have hv (x) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (v x) := fun p =>
    (hw' x x.2 p).comp p (contMDiffAt_const.prodMk contMDiffAt_id)
  have h1 : TendsC1 (𝓡∂ 2) 𝓘(ℝ, ℂ) (comap Subtype.val (𝓝 0)) v upper univ :=
    (funext h0 : (fun p => w 0 (θ p)) = upper) ▸ tendsC1_of_contMDiffAt
      (f := fun x p => w x (θ p)) (fun p _ => (hw' 0 (mem_ball_self hr) p).of_le (by simp))
        tendsto_comap
  have h2 (x) : MapsTo (v x) ((𝓡∂ 2).boundary S) (seam S) := fun p hp =>
    hb x x.2 (((θ.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).1 hp)
  have h3 : ∀ᶠ x in comap Subtype.val (𝓝 0), ∀ p, (fold (v x p), p) ∈ D :=
    eventually_forall_of_nhds fun p => (((continuous_fold.tendsto _).comp
      (h1.tendsto (mem_univ p))).prodMk_nhds tendsto_snd).eventually
        (mem_nhdsSet_iff_forall.1 hD (p, p) rfl)
  have h4 : ∀ᶠ x in comap Subtype.val (𝓝 0), ∀ p, v x p ∈ range upper :=
    eventually_forall_of_nhds (eventually_mem_range hv h1 h2)
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_comap.1 ((h4.and (eventually_injective hv h1)).and h3))
  filter_upwards [ball_mem_nhds 0 hδ, ball_mem_nhds 0 hr] with x hx hxr
  have h6 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) (hx : x ∈ ball 0 δ) :
      t • x ∈ ball 0 δ := (convex_ball 0 δ).smul_mem_of_zero_mem (mem_ball_self hδ) hx ht
  obtain ⟨⟨h7, h8, h9⟩, h10⟩ := h5 x hx ⟨x, hxr⟩ rfl
  obtain ⟨e, he⟩ := exists_diffeomorph (hv ⟨x, hxr⟩) h7 h9 h8 (h2 _) fun s hs => by
    refine ⟨(fun t : ℝ => fold (w (t • x) (θ s))) '' Icc 0 1, ?_,
      isPreconnected_Icc.image _ fun t ht => ?_, ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩,
      ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨⟨h11, -, h12⟩, -⟩ := h5 _ (h6 ht hδ hx) ⟨t • x, h6 ht hr hxr⟩ rfl
      exact fold_mem_interior (hv _) h11 h12 hs
    · exact (continuous_fold.continuousAt.comp ((hw' _ (h6 ht hr hxr) s).continuousAt.comp
        (f := fun t : ℝ => (t • x, s)) (by fun_prop))).continuousWithinAt
    · dsimp only
      rw [zero_smul, h0]
      rfl
    · dsimp only
      rw [one_smul]
  refine ⟨e.trans θ, he, fun p => ?_⟩
  have h11 := h10 (e p)
  rw [he] at h11
  exact (θ.symm_apply_apply (e p)).symm ▸ h11

end BareCurves.Double
