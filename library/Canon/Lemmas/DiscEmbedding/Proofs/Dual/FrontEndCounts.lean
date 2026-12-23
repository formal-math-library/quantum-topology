/-
The counts of discs and spheres do not change under regular homotopies.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndTubes
import Canon.Lemmas.Manifold.TubeIntersection.Self
import Canon.Manifold.Orientation.Euclidean

/-!
# The counts under regular homotopies

A thickened disc moves by a homotopy which is constant near the rim and keeps to the interior over
the open disc.  Then its intersection numbers with a moving sphere and with another moving disc of
disjoint rim do not change, and neither does its self-intersection number when the thickenings at
the two ends agree near the rim up to a rescaling of the fibres.

## Main results

* `DiscEmbedding.IsDiscMotion f f' H K`: `H` moves `f` to `f'` fixing the points off `K`.
* `DiscEmbedding.IsDiscMotion.intersectionNumber_sphere_eq`: a disc and a sphere.
* `DiscEmbedding.IsDiscMotion.intersectionNumber_disc_eq`: two discs.
* `DiscEmbedding.IsDiscMotion.selfIntersectionNumber_eq`: one disc.
-/

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The homotopy `H` of the disc fixes the points off the compact part `K` of the open disc and
takes only the points of the rim to the boundary. -/
structure IsDiscMotion (f f' : Plane → M) (H : ℝ × Plane → M) (K : Set Plane) : Prop where
  /-- The moving part is compact. -/
  isCompact : IsCompact K
  /-- It is inside the open disc. -/
  subset_ball : K ⊆ ball 0 1
  /-- The homotopy is smooth. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ H (univ ×ˢ closedBall 0 1)
  /-- It starts at `f`. -/
  zero : ∀ x, H (0, x) = f x
  /-- It ends at `f'`. -/
  one : ∀ x, H (1, x) = f' x
  /-- It fixes the points off `K`. -/
  fixed : ∀ t, ∀ x ∉ K, H (t, x) = f x
  /-- The open disc stays in the interior. -/
  mem_sphere : ∀ t, ∀ x ∈ closedBall (0 : Plane) 1,
    H (t, x) ∈ (𝓡∂ 4).boundary M → x ∈ Metric.sphere 0 1

/-- The homotopy read on the plane. -/
def planeMotion (H : ℝ × Plane → M) (p : ℝ × Plane) : M :=
  H (p.1, OpenPartialHomeomorph.univUnitBall p.2)

variable {f f' : Plane → M} {H : ℝ × Plane → M} {K : Set Plane}

/-- On the rim nothing moves. -/
theorem IsDiscMotion.eq_on_sphere (h : IsDiscMotion f f' H K) (t : ℝ) {x : Plane}
    (hx : x ∈ Metric.sphere (0 : Plane) 1) : H (t, x) = f x :=
  h.fixed t x fun hK => (mem_ball.1 (h.subset_ball hK)).ne (Metric.mem_sphere.1 hx)

/-- The ends agree on the rim. -/
theorem IsDiscMotion.end_eq_on_sphere (h : IsDiscMotion f f' H K) {x : Plane}
    (hx : x ∈ Metric.sphere (0 : Plane) 1) : f' x = f x :=
  (h.one x).symm.trans (h.eq_on_sphere 1 hx)

/-- The homotopy read on the plane is smooth. -/
theorem IsDiscMotion.contMDiff_planeMotion (h : IsDiscMotion f f' H K) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ (planeMotion H) :=
  h.contMDiffOn.comp_contMDiff (contMDiff_fst.prodMk
    (OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.comp contMDiff_snd))
    fun p => ⟨mem_univ _, ball_subset_closedBall (univUnitBall_mem_ball p.2)⟩

/-- Read on the plane the homotopy fixes the points off a compact set. -/
theorem IsDiscMotion.planeMotion_eq (h : IsDiscMotion f f' H K) :
    ∀ t, ∀ a ∉ (OpenPartialHomeomorph.univUnitBall : Plane → Plane) ⁻¹' K,
      planeMotion H (t, a) = planeMotion H (0, a) :=
  fun t _ ha => (h.fixed t _ ha).trans (h.zero _).symm

/-- The homotopy is continuous on the closed disc. -/
theorem IsDiscMotion.continuousOn (h : IsDiscMotion f f' H K) :
    ContinuousOn H (univ ×ˢ closedBall 0 1) :=
  h.contMDiffOn.continuousOn

variable [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]

/-- **A disc and a sphere keep their intersection number.** -/
theorem IsDiscMotion.intersectionNumber_sphere_eq (h : IsDiscMotion f f' H K)
    {F' : Plane × Plane → M} (hF' : Manifold.IsNormalThickening f' F')
    {G : TwoSphere × Plane → M} (hG : IsSphereTube G)
    {Hg : ℝ × TwoSphere → M} (hHg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ Hg)
    (hg₀ : ∀ b, Hg (0, b) = G (b, 0)) (hint : ∀ p, Hg p ∈ (𝓡∂ 4).interior M)
    (o : Manifold.Orientation (𝓡∂ 4) M)
    (htr₀ : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f ∘ OpenPartialHomeomorph.univUnitBall)
      fun b => Hg (0, b))
    (htr₁ : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f' ∘ OpenPartialHomeomorph.univUnitBall)
      fun b => Hg (1, b)) :
    Manifold.intersectionNumber (Manifold.Orientation.euclidean 2) (Manifold.sphereOrientation 2) o
        (f ∘ OpenPartialHomeomorph.univUnitBall) (fun b => Hg (0, b)) =
      Manifold.intersectionNumber (Manifold.Orientation.euclidean 2) (Manifold.sphereOrientation 2)
        o (f' ∘ OpenPartialHomeomorph.univUnitBall) fun b => Hg (1, b) := by
  classical
  set U := (OpenPartialHomeomorph.univUnitBall : Plane → Plane)
  have hdisj : ∀ p : M, p ∈ (𝓡∂ 4).boundary M → p ∉ (𝓡∂ 4).interior M := fun p hp hp' =>
    disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4)) hp' hp
  have hFc : ContinuousOn F' (closedBall 0 1 ×ˢ univ) := hF'.contMDiffOn.continuousOn
  -- where the coincidences are
  obtain ⟨r₁, hr₁, he₁⟩ := exists_lt_forall_coincidence (W := Plane) (V := univ)
    (K := (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Plane) 1) ×ˢ (univ : Set TwoSphere))
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).prod isCompact_univ)
    (ρ := fun z => ‖z.1.2‖) (continuous_norm.comp (continuous_snd.comp continuous_fst))
    (fun z hz => mem_closedBall_zero_iff.1 hz.1.2) (E := fun w z => H z.1 = G (z.2, w))
    fun z hz h1 => by
      refine (eventually_ne_of_continuousWithinAt (φ := fun p => H p.2.1)
        (ψ := fun p => G (p.2.2, p.1)) ?_ ?_ fun he => hdisj _ ?_ (hG.mem_interior (z.2, 0))).mono
          fun p hp hpK _ => hp hpK
      · exact continuousWithinAt_comp_mapsTo h.continuousOn
          (continuous_fst.comp continuous_snd) (fun p hp => ⟨mem_univ _, hp.2.1.2⟩)
          ⟨mem_univ _, hz.1.2⟩
      · exact (hG.contMDiff.continuous.comp
          ((continuous_snd.comp continuous_snd).prodMk continuous_fst)).continuousWithinAt
      · have hx : z.1.2 ∈ Metric.sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.2 h1
        have he' : H (z.1.1, z.1.2) = G (z.2, 0) := he
        rw [h.eq_on_sphere _ hx, ← h.end_eq_on_sphere hx, ← hF'.apply_zero _ hz.1.2] at he'
        exact he' ▸ (hF'.mem_boundary_iff _ hz.1.2 0).2 hx
  obtain ⟨r₂, hr₂, he₂⟩ := exists_lt_forall_coincidence (W := Plane) (V := univ)
    (K := (Icc (0 : ℝ) 1 ×ˢ (univ : Set TwoSphere)) ×ˢ closedBall (0 : Plane) 1)
    ((isCompact_Icc.prod isCompact_univ).prod (isCompact_closedBall 0 1))
    (ρ := fun z => ‖z.2‖) (continuous_norm.comp continuous_snd)
    (fun z hz => mem_closedBall_zero_iff.1 hz.2) (E := fun v z => Hg z.1 = F' (z.2, v))
    fun z hz h1 => by
      refine (eventually_ne_of_continuousWithinAt (φ := fun p => Hg p.2.1)
        (ψ := fun p => F' (p.2.2, p.1)) ?_ ?_ fun he => hdisj (Hg z.1) ?_ (hint z.1)).mono
          fun p hp hpK _ => hp hpK
      · exact (hHg.continuous.comp (continuous_fst.comp continuous_snd)).continuousWithinAt
      · exact continuousWithinAt_comp_mapsTo hFc
          ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
          (fun p hp => ⟨hp.2.2, mem_univ _⟩) ⟨hz.2, mem_univ _⟩
      · exact (show Hg z.1 = F' (z.2, 0) from he) ▸
          (hF'.mem_boundary_iff _ hz.2 0).2 (mem_sphere_zero_iff_norm.2 h1)
  obtain ⟨r₃, hr₃, he₃⟩ := exists_lt_forall_coincidence (W := Plane × Plane) (V := univ)
    (K := (univ : Set TwoSphere) ×ˢ closedBall (0 : Plane) 1)
    (isCompact_univ.prod (isCompact_closedBall 0 1))
    (ρ := fun z => ‖z.2‖) (continuous_norm.comp continuous_snd)
    (fun z hz => mem_closedBall_zero_iff.1 hz.2) (E := fun w z => G (z.1, w.1) = F' (z.2, w.2))
    fun z hz h1 => by
      refine (eventually_ne_of_continuousWithinAt (φ := fun p => G (p.2.1, p.1.1))
        (ψ := fun p => F' (p.2.2, p.1.2)) ?_ ?_
          fun he => hdisj _ ?_ (hG.mem_interior (z.1, 0))).mono fun p hp hpK _ => hp hpK
      · exact (hG.contMDiff.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_fst))).continuousWithinAt
      · exact continuousWithinAt_comp_mapsTo hFc
          ((continuous_snd.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))
          (fun p hp => ⟨hp.2.2, mem_univ _⟩) ⟨hz.2, mem_univ _⟩
      · exact (show G (z.1, 0) = F' (z.2, 0) from he) ▸
          (hF'.mem_boundary_iff _ hz.2 0).2 (mem_sphere_zero_iff_norm.2 h1)
  set r := max (max r₁ r₂) r₃
  have hr : r < 1 := max_lt (max_lt hr₁ hr₂) hr₃
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 he₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.1 he₂
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.eventually_nhds_iff_ball.1 he₃
  set δ := min (min δ₁ δ₂) δ₃ / 2 with hδdef
  have hmin : 0 < min (min δ₁ δ₂) δ₃ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  have hd1 : δ < δ₁ := by linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_left δ₁ δ₂]
  have hd2 : δ < δ₂ := by linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_right δ₁ δ₂]
  have hd3 : δ < δ₃ := by linarith [min_le_right (min δ₁ δ₂) δ₃]
  have hU : ∀ a, U a ∈ closedBall (0 : Plane) 1 := fun a =>
    ball_subset_closedBall (univUnitBall_mem_ball a)
  have hin : ∀ {a}, ‖U a‖ < r → a ∈ interior (U ⁻¹' closedBall 0 r) := fun ha =>
    preimage_ball_subset_interior (mem_ball_zero_iff.2 ha)
  have hS : ∀ b : TwoSphere, b ∈ interior (univ : Set TwoSphere) := fun b => by simp
  have e0 : (fun a => planeMotion H (0, a)) = f ∘ U := funext fun a => h.zero _
  have e1 : (fun a => planeMotion H (1, a)) = f' ∘ U := funext fun a => h.one _
  have := Manifold.intersectionNumber_eq_of_homotopic_cores
    (oA := Manifold.Orientation.euclidean 2) (oB := Manifold.sphereOrientation 2) (oN := o)
    (F := fun p : Plane × Plane => F' (U p.1, id p.2))
    (isLocalDiffeomorph_discTube hF' contDiff_id
      fun v => by rw [fderiv_id]; exact fun _ _ h => h)
    (isLocalDiffeomorph_sphereTube hG) h.contMDiff_planeMotion
    (isCompact_preimage_univUnitBall h.isCompact h.subset_ball) h.planeMotion_eq hHg
    isCompact_univ (fun _ b hb => absurd (mem_univ b) hb)
    (fun a => by simp [planeMotion, h.one, hF'.apply_zero _ (hU a), U]) hg₀
    (isCompact_preimage_univUnitBall (isCompact_closedBall 0 r) (closedBall_subset_ball hr))
    isCompact_univ (δ := δ) (half_pos hmin)
    (fun t ht a b w hw he => ⟨hin ((hb₁ w (mem_ball_zero_iff.2 (hw.trans_lt hd1)) (mem_univ _)
      ((t, U a), b) ⟨⟨ht, hU a⟩, mem_univ _⟩ he).trans_le
        ((le_max_left _ _).trans (le_max_left _ _))), hS b⟩)
    (fun t ht b a v hv he => ⟨hS b, hin ((hb₂ v (mem_ball_zero_iff.2 (hv.trans_lt hd2))
      (mem_univ _) ((t, b), U a) ⟨⟨ht, mem_univ _⟩, hU a⟩ he).trans_le
        ((le_max_right _ _).trans (le_max_left _ _)))⟩)
    (fun b a w v hw hv he => ⟨hS b, hin ((hb₃ (w, v)
      (by rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
          exact ⟨hw.trans_lt hd3, hv.trans_lt hd3⟩)
      (mem_univ _) (b, U a) ⟨mem_univ _, hU a⟩ he).trans_le (le_max_right _ _))⟩)
    (by rw [e0]; exact htr₀) (by rw [e1]; exact htr₁)
  rwa [e0, e1] at this

/-- **Two discs of disjoint rims keep their intersection number.** -/
theorem IsDiscMotion.intersectionNumber_disc_eq (h : IsDiscMotion f f' H K)
    {F' : Plane × Plane → M} (hF' : Manifold.IsNormalThickening f' F') {e e' : Plane → M}
    {He : ℝ × Plane → M} {Ke : Set Plane} (he : IsDiscMotion e e' He Ke)
    {E : Plane × Plane → M} (hE : Manifold.IsNormalThickening e E)
    (hrim : ∀ x ∈ Metric.sphere (0 : Plane) 1, ∀ y ∈ Metric.sphere (0 : Plane) 1, f x ≠ e y)
    (o : Manifold.Orientation (𝓡∂ 4) M)
    (htr₀ : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f ∘ OpenPartialHomeomorph.univUnitBall)
      (e ∘ OpenPartialHomeomorph.univUnitBall))
    (htr₁ : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f' ∘ OpenPartialHomeomorph.univUnitBall)
      (e' ∘ OpenPartialHomeomorph.univUnitBall)) :
    Manifold.intersectionNumber (Manifold.Orientation.euclidean 2)
        (Manifold.Orientation.euclidean 2) o (f ∘ OpenPartialHomeomorph.univUnitBall)
        (e ∘ OpenPartialHomeomorph.univUnitBall) =
      Manifold.intersectionNumber (Manifold.Orientation.euclidean 2)
        (Manifold.Orientation.euclidean 2) o (f' ∘ OpenPartialHomeomorph.univUnitBall)
        (e' ∘ OpenPartialHomeomorph.univUnitBall) := by
  classical
  set U := (OpenPartialHomeomorph.univUnitBall : Plane → Plane)
  have hFc : ContinuousOn F' (closedBall 0 1 ×ˢ univ) := hF'.contMDiffOn.continuousOn
  have hEc : ContinuousOn E (closedBall 0 1 ×ˢ univ) := hE.contMDiffOn.continuousOn
  -- a coincidence on the rim of one disc is on the rim of the other
  have hne₁ : ∀ (t : ℝ), ∀ x ∈ closedBall (0 : Plane) 1, ∀ y ∈ closedBall (0 : Plane) 1,
      max ‖x‖ ‖y‖ = 1 → H (t, x) ≠ E (y, 0) := by
    intro t x hx y hy hm heq
    rw [hE.apply_zero y hy] at heq
    by_cases hy1 : y ∈ Metric.sphere (0 : Plane) 1
    · have hb : e y ∈ (𝓡∂ 4).boundary M := by
        rw [← hE.apply_zero y hy]
        exact (hE.mem_boundary_iff y hy 0).2 hy1
      have hx1 := h.mem_sphere t x hx (heq ▸ hb)
      rw [h.eq_on_sphere t hx1] at heq
      exact hrim x hx1 y hy1 heq
    · have hx1 : x ∈ Metric.sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.2 <| by
        rcases max_choice ‖x‖ ‖y‖ with h' | h' <;> rw [h'] at hm
        · exact hm
        · exact absurd (mem_sphere_zero_iff_norm.2 hm) hy1
      rw [h.eq_on_sphere t hx1, ← h.end_eq_on_sphere hx1, ← hF'.apply_zero x hx] at heq
      refine hy1 ((hE.mem_boundary_iff y hy 0).1 ?_)
      rw [hE.apply_zero y hy, ← heq]
      exact (hF'.mem_boundary_iff x hx 0).2 hx1
  have hne₂ : ∀ (t : ℝ), ∀ y ∈ closedBall (0 : Plane) 1, ∀ x ∈ closedBall (0 : Plane) 1,
      max ‖y‖ ‖x‖ = 1 → He (t, y) ≠ F' (x, 0) := by
    intro t y hy x hx hm heq
    rw [hF'.apply_zero x hx] at heq
    by_cases hx1 : x ∈ Metric.sphere (0 : Plane) 1
    · have hb : f' x ∈ (𝓡∂ 4).boundary M := by
        rw [← hF'.apply_zero x hx]
        exact (hF'.mem_boundary_iff x hx 0).2 hx1
      have hy1 := he.mem_sphere t y hy (heq ▸ hb)
      rw [he.eq_on_sphere t hy1, h.end_eq_on_sphere hx1] at heq
      exact hrim x hx1 y hy1 heq.symm
    · have hy1 : y ∈ Metric.sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.2 <| by
        rcases max_choice ‖y‖ ‖x‖ with h' | h' <;> rw [h'] at hm
        · exact hm
        · exact absurd (mem_sphere_zero_iff_norm.2 hm) hx1
      rw [he.eq_on_sphere t hy1, ← hE.apply_zero y hy] at heq
      refine hx1 ((hF'.mem_boundary_iff x hx 0).1 ?_)
      rw [hF'.apply_zero x hx, ← heq]
      exact (hE.mem_boundary_iff y hy 0).2 hy1
  have hne₃ : ∀ y ∈ closedBall (0 : Plane) 1, ∀ x ∈ closedBall (0 : Plane) 1,
      max ‖y‖ ‖x‖ = 1 → E (y, 0) ≠ F' (x, 0) := fun y hy x hx hm heq => by
    have h' := hne₁ 1 x hx y hy (max_comm ‖y‖ ‖x‖ ▸ hm)
    rw [h.one, ← hF'.apply_zero x hx] at h'
    exact h' heq.symm
  obtain ⟨r₁, hr₁, he₁⟩ := exists_lt_forall_coincidence (W := Plane) (V := univ)
    (K := (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Plane) 1) ×ˢ closedBall (0 : Plane) 1)
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).prod (isCompact_closedBall 0 1))
    (ρ := fun z => max ‖z.1.2‖ ‖z.2‖)
    ((continuous_norm.comp (continuous_snd.comp continuous_fst)).max
      (continuous_norm.comp continuous_snd))
    (fun z hz => max_le (mem_closedBall_zero_iff.1 hz.1.2) (mem_closedBall_zero_iff.1 hz.2))
    (E := fun w z => H z.1 = E (z.2, w))
    fun z hz h1 => by
      refine (eventually_ne_of_continuousWithinAt (φ := fun p => H p.2.1)
        (ψ := fun p => E (p.2.2, p.1)) ?_ ?_ (hne₁ z.1.1 z.1.2 hz.1.2 z.2 hz.2 h1)).mono
          fun p hp hpK _ => hp hpK
      · exact continuousWithinAt_comp_mapsTo h.continuousOn
          (continuous_fst.comp continuous_snd) (fun p hp => ⟨mem_univ _, hp.2.1.2⟩)
          ⟨mem_univ _, hz.1.2⟩
      · exact continuousWithinAt_comp_mapsTo hEc
          ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
          (fun p hp => ⟨hp.2.2, mem_univ _⟩) ⟨hz.2, mem_univ _⟩
  obtain ⟨r₂, hr₂, he₂⟩ := exists_lt_forall_coincidence (W := Plane) (V := univ)
    (K := (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Plane) 1) ×ˢ closedBall (0 : Plane) 1)
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).prod (isCompact_closedBall 0 1))
    (ρ := fun z => max ‖z.1.2‖ ‖z.2‖)
    ((continuous_norm.comp (continuous_snd.comp continuous_fst)).max
      (continuous_norm.comp continuous_snd))
    (fun z hz => max_le (mem_closedBall_zero_iff.1 hz.1.2) (mem_closedBall_zero_iff.1 hz.2))
    (E := fun v z => He z.1 = F' (z.2, v))
    fun z hz h1 => by
      refine (eventually_ne_of_continuousWithinAt (φ := fun p => He p.2.1)
        (ψ := fun p => F' (p.2.2, p.1)) ?_ ?_ (hne₂ z.1.1 z.1.2 hz.1.2 z.2 hz.2 h1)).mono
          fun p hp hpK _ => hp hpK
      · exact continuousWithinAt_comp_mapsTo he.continuousOn
          (continuous_fst.comp continuous_snd) (fun p hp => ⟨mem_univ _, hp.2.1.2⟩)
          ⟨mem_univ _, hz.1.2⟩
      · exact continuousWithinAt_comp_mapsTo hFc
          ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
          (fun p hp => ⟨hp.2.2, mem_univ _⟩) ⟨hz.2, mem_univ _⟩
  obtain ⟨r₃, hr₃, he₃⟩ := exists_lt_forall_coincidence (W := Plane × Plane) (V := univ)
    (K := closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1)
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))
    (ρ := fun z => max ‖z.1‖ ‖z.2‖)
    ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
    (fun z hz => max_le (mem_closedBall_zero_iff.1 hz.1) (mem_closedBall_zero_iff.1 hz.2))
    (E := fun w z => E (z.1, w.1) = F' (z.2, w.2))
    fun z hz h1 => by
      refine (eventually_ne_of_continuousWithinAt (φ := fun p => E (p.2.1, p.1.1))
        (ψ := fun p => F' (p.2.2, p.1.2)) ?_ ?_ (hne₃ z.1 hz.1 z.2 hz.2 h1)).mono
          fun p hp hpK _ => hp hpK
      · exact continuousWithinAt_comp_mapsTo hEc
          ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_fst))
          (fun p hp => ⟨hp.2.1, mem_univ _⟩) ⟨hz.1, mem_univ _⟩
      · exact continuousWithinAt_comp_mapsTo hFc
          ((continuous_snd.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))
          (fun p hp => ⟨hp.2.2, mem_univ _⟩) ⟨hz.2, mem_univ _⟩
  set r := max (max r₁ r₂) r₃
  have hr : r < 1 := max_lt (max_lt hr₁ hr₂) hr₃
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 he₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.1 he₂
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.eventually_nhds_iff_ball.1 he₃
  set δ := min (min δ₁ δ₂) δ₃ / 2 with hδdef
  have hmin : 0 < min (min δ₁ δ₂) δ₃ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  have hd1 : δ < δ₁ := by linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_left δ₁ δ₂]
  have hd2 : δ < δ₂ := by linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_right δ₁ δ₂]
  have hd3 : δ < δ₃ := by linarith [min_le_right (min δ₁ δ₂) δ₃]
  have hU : ∀ a, U a ∈ closedBall (0 : Plane) 1 := fun a =>
    ball_subset_closedBall (univUnitBall_mem_ball a)
  have hin : ∀ {a b}, max ‖U a‖ ‖U b‖ < r → a ∈ interior (U ⁻¹' closedBall 0 r) ∧
      b ∈ interior (U ⁻¹' closedBall 0 r) := fun ha =>
    ⟨preimage_ball_subset_interior (mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt ha)),
      preimage_ball_subset_interior (mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt ha))⟩
  have e0 : (fun a => planeMotion H (0, a)) = f ∘ U := funext fun a => h.zero _
  have e1 : (fun a => planeMotion H (1, a)) = f' ∘ U := funext fun a => h.one _
  have d0 : (fun a => planeMotion He (0, a)) = e ∘ U := funext fun a => he.zero _
  have d1 : (fun a => planeMotion He (1, a)) = e' ∘ U := funext fun a => he.one _
  have hid : ∀ v : Plane, Injective (fderiv ℝ (id : Plane → Plane) v) := fun v => by
    rw [fderiv_id]; exact fun _ _ h => h
  have hLA := isCompact_preimage_univUnitBall (isCompact_closedBall 0 r)
    (closedBall_subset_ball hr)
  have := Manifold.intersectionNumber_eq_of_homotopic_cores
    (oA := Manifold.Orientation.euclidean 2) (oB := Manifold.Orientation.euclidean 2) (oN := o)
    (F := fun p : Plane × Plane => F' (U p.1, id p.2))
    (G := fun p : Plane × Plane => E (U p.1, id p.2))
    (isLocalDiffeomorph_discTube hF' contDiff_id hid)
    (isLocalDiffeomorph_discTube hE contDiff_id hid) h.contMDiff_planeMotion
    (isCompact_preimage_univUnitBall h.isCompact h.subset_ball) h.planeMotion_eq
    he.contMDiff_planeMotion
    (isCompact_preimage_univUnitBall he.isCompact he.subset_ball) he.planeMotion_eq
    (fun a => by simp [planeMotion, h.one, hF'.apply_zero _ (hU a), U])
    (fun b => by simp [planeMotion, he.zero, hE.apply_zero _ (hU b), U])
    hLA hLA (δ := δ) (half_pos hmin)
    (fun t ht a b w hw he => hin ((hb₁ w (mem_ball_zero_iff.2 (hw.trans_lt hd1)) (mem_univ _)
      ((t, U a), U b) ⟨⟨ht, hU a⟩, hU b⟩ he).trans_le
        ((le_max_left _ _).trans (le_max_left _ _))))
    (fun t ht b a v hv he => hin ((hb₂ v (mem_ball_zero_iff.2 (hv.trans_lt hd2)) (mem_univ _)
      ((t, U b), U a) ⟨⟨ht, hU b⟩, hU a⟩ he).trans_le
        ((le_max_right _ _).trans (le_max_left _ _))))
    (fun b a w v hw hv he => hin ((hb₃ (w, v)
      (by rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
          exact ⟨hw.trans_lt hd3, hv.trans_lt hd3⟩)
      (mem_univ _) (U b, U a) ⟨hU b, hU a⟩ he).trans_le (le_max_right _ _)))
    (by rw [e0, d0]; exact htr₀) (by rw [e1, d1]; exact htr₁)
  rwa [e0, d0, e1, d1] at this

omit [T2Space M] in
/-- A coincidence of a moving disc with one of its ends at a rim point is that point with
itself. -/
theorem IsDiscMotion.eq_of_coincidence (h : IsDiscMotion f f' H K)
    {F F' : Plane × Plane → M} (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f' F') (hinj : InjOn f (Metric.sphere 0 1))
    (t : ℝ) {x : Plane} (hx : x ∈ closedBall (0 : Plane) 1) {y : Plane}
    (hy : y ∈ closedBall (0 : Plane) 1) (hm : max ‖x‖ ‖y‖ = 1)
    (heq : H (t, x) = f y ∨ H (t, x) = f' y) : x ∈ Metric.sphere (0 : Plane) 1 ∧ x = y := by
  have key : x ∈ Metric.sphere (0 : Plane) 1 ∧ y ∈ Metric.sphere (0 : Plane) 1 := by
    by_cases hy1 : y ∈ Metric.sphere (0 : Plane) 1
    · refine ⟨h.mem_sphere t x hx ?_, hy1⟩
      rcases heq with he | he <;> rw [he]
      · exact hF.apply_zero y hy ▸ (hF.mem_boundary_iff y hy 0).2 hy1
      · exact hF'.apply_zero y hy ▸ (hF'.mem_boundary_iff y hy 0).2 hy1
    · have hx1 : x ∈ Metric.sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.2 <| by
        rcases max_choice ‖x‖ ‖y‖ with h' | h' <;> rw [h'] at hm
        · exact hm
        · exact absurd (mem_sphere_zero_iff_norm.2 hm) hy1
      have hb : H (t, x) ∈ (𝓡∂ 4).boundary M := by
        rw [h.eq_on_sphere t hx1, ← hF.apply_zero x hx]
        exact (hF.mem_boundary_iff x hx 0).2 hx1
      rcases heq with he | he <;> rw [he] at hb
      · rw [← hF.apply_zero y hy] at hb
        exact absurd ((hF.mem_boundary_iff y hy 0).1 hb) hy1
      · rw [← hF'.apply_zero y hy] at hb
        exact absurd ((hF'.mem_boundary_iff y hy 0).1 hb) hy1
  refine ⟨key.1, hinj key.1 key.2 ?_⟩
  rw [h.eq_on_sphere t key.1, h.end_eq_on_sphere key.2, or_self] at heq
  exact heq
omit [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] in
/-- Near the rim the moving disc rests. -/
theorem IsDiscMotion.eventually_notMem (h : IsDiscMotion f f' H K) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {x : Plane} (hx : x ∈ Metric.sphere (0 : Plane) 1) :
    ∀ᶠ y in 𝓝 x, y ∉ K ∧ 1 - δ₀ ≤ ‖y‖ :=
  Eventually.and
    (h.isCompact.isClosed.isOpen_compl.mem_nhds
      fun hK => (mem_ball.1 (h.subset_ball hK)).ne (Metric.mem_sphere.1 hx))
    ((continuous_norm.continuousAt (x := x)).eventually
      (le_mem_nhds (show 1 - δ₀ < ‖x‖ by rw [mem_sphere_zero_iff_norm.1 hx]; linarith)))

/-- The coincidences of a moving disc with the pushoffs of an end stay off the rim. -/
theorem IsDiscMotion.exists_lt_self_coincidence (h : IsDiscMotion f f' H K)
    {F F' : Plane × Plane → M} (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f' F') (hinj : InjOn f (Metric.sphere 0 1))
    {σ : Plane → Plane} (hσ : ContDiff ℝ ∞ σ) (hσi : ∀ v, Injective (fderiv ℝ σ v))
    (hσ0 : σ 0 = 0) {Φ : Plane × Plane → M} (hΦ : ContinuousOn Φ (closedBall 0 1 ×ˢ univ))
    (hΦ0 : ∀ y ∈ closedBall (0 : Plane) 1, Φ (y, 0) = f y ∨ Φ (y, 0) = f' y)
    (hΦn : ∀ x ∈ Metric.sphere (0 : Plane) 1, ∀ᶠ q in 𝓝 (x, (0 : Plane)),
      q.1 ∈ closedBall (0 : Plane) 1 → Φ q = F (q.1, σ q.2)) :
    ∃ r < 1, ∀ᶠ v in 𝓝 (0 : Plane), v ∈ (univ : Set Plane) →
      ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Plane) 1) ×ˢ closedBall (0 : Plane) 1,
        H z.1 = Φ (z.2, v) ∧ (v = 0 → z.1.2 ≠ z.2) → max ‖z.1.2‖ ‖z.2‖ < r := by
  refine exists_lt_forall_coincidence
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).prod (isCompact_closedBall 0 1))
    ((continuous_norm.comp (continuous_snd.comp continuous_fst)).max
      (continuous_norm.comp continuous_snd))
    (fun z hz => max_le (mem_closedBall_zero_iff.1 hz.1.2) (mem_closedBall_zero_iff.1 hz.2))
    (E := fun v z => H z.1 = Φ (z.2, v) ∧ (v = 0 → z.1.2 ≠ z.2)) ?_
  rintro ⟨⟨t, x⟩, y⟩ ⟨⟨ht, hx⟩, hy⟩ hm
  by_cases heq : H (t, x) = Φ (y, 0)
  · obtain ⟨hx1, rfl⟩ : x ∈ Metric.sphere (0 : Plane) 1 ∧ x = y :=
      h.eq_of_coincidence hF hF' hinj t hx hy hm <| by
      rcases hΦ0 y hy with h' | h' <;> rw [h'] at heq
      · exact Or.inl heq
      · exact Or.inr heq
    obtain ⟨ρ, hρ, hinjr⟩ := exists_injOn_rim hF hσ hσi hσ0 hx
    have hy' : Continuous fun p : Plane × ((ℝ × Plane) × Plane) => (p.2.2, p.1) :=
      (continuous_snd.comp continuous_snd).prodMk continuous_fst
    have hx' : Continuous fun p : Plane × ((ℝ × Plane) × Plane) => (p.2.1.2, (0 : Plane)) :=
      (continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk continuous_const
    have hxn : Tendsto (fun p : Plane × ((ℝ × Plane) × Plane) => p.2.1.2)
        (𝓝 (0, (t, x), x)) (𝓝 x) :=
      (continuous_snd.comp (continuous_fst.comp continuous_snd)).tendsto' _ _ rfl
    filter_upwards [hy'.continuousAt.eventually (hΦn x hx1),
      hxn.eventually (h.eventually_notMem one_pos hx1),
      hy'.continuousAt.eventually (ball_mem_nhds ((x, (0 : Plane))) hρ),
      hx'.continuousAt.eventually (ball_mem_nhds ((x, (0 : Plane))) hρ)]
      with p h1 h2 h3 h4 hpK _ hE
    have he := hE.1
    rw [show p.2.1 = (p.2.1.1, p.2.1.2) from rfl, h.fixed _ _ h2.1, h1 hpK.2,
      ← hF.apply_zero _ hpK.1.2] at he
    have := hinjr (show (p.2.1.2, (0 : Plane)) ∈ _ from ⟨⟨hpK.1.2, mem_univ _⟩, h4⟩)
      (show (p.2.2, p.1) ∈ _ from ⟨⟨hpK.2, mem_univ _⟩, h3⟩) (by simp only [hσ0]; exact he)
    exact hE.2 (congrArg Prod.snd this).symm (congrArg Prod.fst this)
  · refine (eventually_ne_of_continuousWithinAt (φ := fun p => H p.2.1)
      (ψ := fun p => Φ (p.2.2, p.1)) ?_ ?_ heq).mono fun p hp hpK _ hE => hp hpK hE.1
    · exact continuousWithinAt_comp_mapsTo h.continuousOn
        (continuous_fst.comp continuous_snd) (fun p hp => ⟨mem_univ _, hp.2.1.2⟩)
        ⟨mem_univ _, hx⟩
    · exact continuousWithinAt_comp_mapsTo hΦ
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
        (fun p hp => ⟨hp.2.2, mem_univ _⟩) ⟨hy, mem_univ _⟩

/-- The coincidences of pushoffs of the two ends stay off the rim. -/
theorem IsDiscMotion.exists_lt_end_coincidence (h : IsDiscMotion f f' H K)
    {F F' : Plane × Plane → M} (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f' F') (hinj : InjOn f (Metric.sphere 0 1))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {σ : Plane → Plane} (hσ : ContDiff ℝ ∞ σ)
    (hσi : ∀ v, Injective (fderiv ℝ σ v)) (hσ0 : σ 0 = 0)
    (hnear : ∀ x : Plane, 1 - δ₀ ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ v, F' (x, v) = F (x, σ v)) :
    ∃ r < 1, ∀ᶠ w in 𝓝 (0 : Plane × Plane), w ∈ {w : Plane × Plane | w.1 ≠ w.2} →
      ∀ z ∈ closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1,
        F (z.1, σ w.1) = F' (z.2, w.2) → max ‖z.1‖ ‖z.2‖ < r := by
  have hFc : ContinuousOn F (closedBall 0 1 ×ˢ univ) := hF.contMDiffOn.continuousOn
  have hFc' : ContinuousOn F' (closedBall 0 1 ×ˢ univ) := hF'.contMDiffOn.continuousOn
  refine exists_lt_forall_coincidence (W := Plane × Plane)
    (V := {w | w.1 ≠ w.2}) (K := closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1)
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))
    (ρ := fun z => max ‖z.1‖ ‖z.2‖)
    ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
    (fun z hz => max_le (mem_closedBall_zero_iff.1 hz.1) (mem_closedBall_zero_iff.1 hz.2))
    (E := fun w z => F (z.1, σ w.1) = F' (z.2, w.2)) <| by
    rintro ⟨y, x⟩ ⟨hy, hx⟩ hm
    by_cases heq : F (y, σ 0) = F' (x, 0)
    · rw [hσ0, hF.apply_zero y hy, hF'.apply_zero x hx, ← h.one x] at heq
      obtain ⟨hx1, hxy⟩ := h.eq_of_coincidence hF hF' hinj 1 hx hy (max_comm ‖y‖ ‖x‖ ▸ hm)
        (Or.inl heq.symm)
      obtain rfl : x = y := hxy
      obtain ⟨ρ, hρ, hinjr⟩ := exists_injOn_rim hF hσ hσi hσ0 hx
      have hy' : Continuous fun p : (Plane × Plane) × (Plane × Plane) => (p.2.1, p.1.1) :=
        (continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst)
      have hx' : Continuous fun p : (Plane × Plane) × (Plane × Plane) => (p.2.2, p.1.2) :=
        (continuous_snd.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)
      have hxn : Tendsto (fun p : (Plane × Plane) × (Plane × Plane) => p.2.2)
          (𝓝 (0, x, x)) (𝓝 x) := (continuous_snd.comp continuous_snd).tendsto' _ _ rfl
      filter_upwards [hxn.eventually (h.eventually_notMem hδ₀ hx1),
        hy'.continuousAt.eventually (ball_mem_nhds ((x, (0 : Plane))) hρ),
        hx'.continuousAt.eventually (ball_mem_nhds ((x, (0 : Plane))) hρ)]
        with p h2 h3 h4 hpK hpV hE
      rw [hnear p.2.2 h2.2 (mem_closedBall_zero_iff.1 hpK.2) p.1.2] at hE
      have := hinjr (show (p.2.1, p.1.1) ∈ _ from ⟨⟨hpK.1, mem_univ _⟩, h3⟩)
        (show (p.2.2, p.1.2) ∈ _ from ⟨⟨hpK.2, mem_univ _⟩, h4⟩) hE
      exact hpV (congrArg Prod.snd this)
    · refine (eventually_ne_of_continuousWithinAt (φ := fun p => F (p.2.1, σ p.1.1))
        (ψ := fun p => F' (p.2.2, p.1.2)) ?_ ?_ heq).mono fun p hp hpK _ => hp hpK
      · exact continuousWithinAt_comp_mapsTo hFc
          ((continuous_fst.comp continuous_snd).prodMk
          (hσ.continuous.comp (continuous_fst.comp continuous_fst)))
          (fun p hp => ⟨hp.2.1, mem_univ _⟩) ⟨hy, mem_univ _⟩
      · exact continuousWithinAt_comp_mapsTo hFc'
          ((continuous_snd.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))
          (fun p hp => ⟨hp.2.2, mem_univ _⟩) ⟨hx, mem_univ _⟩

omit [T2Space M] in
/-- At a transverse double point of a thickened disc read on the plane the sign is not zero. -/
theorem intersectionSign_discMap_ne_zero {φ : Plane → M} {Φ : Plane × Plane → M}
    (hΦ : Manifold.IsNormalThickening φ Φ) (o : Manifold.Orientation (𝓡∂ 4) M)
    (hφ : ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, x ≠ y → φ x = φ y →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) φ φ x y))
    {a b : Plane} (hab : a ≠ b)
    (he : (φ ∘ OpenPartialHomeomorph.univUnitBall) a =
      (φ ∘ OpenPartialHomeomorph.univUnitBall) b) :
    Manifold.intersectionSign (Manifold.Orientation.euclidean 2)
      (Manifold.Orientation.euclidean 2) o (φ ∘ OpenPartialHomeomorph.univUnitBall)
      (φ ∘ OpenPartialHomeomorph.univUnitBall) a b ≠ 0 := by
  have hdim : finrank ℝ Plane + finrank ℝ Plane = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  refine (Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero
    (Manifold.Orientation.euclidean 2) (Manifold.Orientation.euclidean 2) o
    (f := φ ∘ OpenPartialHomeomorph.univUnitBall)
    (g := φ ∘ OpenPartialHomeomorph.univUnitBall) hdim he).1 ?_
  exact surjective_sumDeriv_discMap hΦ hΦ
    (hφ _ (univUnitBall_mem_ball a) _ (univUnitBall_mem_ball b)
      (fun h => hab (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) h)) he)

/-- **A disc keeps its self-intersection number.** -/
theorem IsDiscMotion.selfIntersectionNumber_eq (h : IsDiscMotion f f' H K)
    {F F' : Plane × Plane → M} (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f' F') (hres : IsRescaledNearRim F F')
    (hinj : InjOn f (Metric.sphere 0 1)) (o : Manifold.Orientation (𝓡∂ 4) M)
    (htr : ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, x ≠ y → f x = f y →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) f f x y))
    (htr' : ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, x ≠ y → f' x = f' y →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) f' f' x y)) :
    Manifold.selfIntersectionNumber (Manifold.Orientation.euclidean 2) o
        (f ∘ OpenPartialHomeomorph.univUnitBall) =
      Manifold.selfIntersectionNumber (Manifold.Orientation.euclidean 2) o
        (f' ∘ OpenPartialHomeomorph.univUnitBall) := by
  classical
  obtain ⟨δ₀, σ, hδ₀, hσ, hσi, hσr, hnear⟩ := hres
  have hσ0 : σ 0 = 0 := by
    obtain ⟨a, -, ha⟩ := hσr 0
    rw [ha, smul_zero]
  set U := (OpenPartialHomeomorph.univUnitBall : Plane → Plane) with hUdef
  have hFc : ContinuousOn F (closedBall 0 1 ×ˢ univ) := hF.contMDiffOn.continuousOn
  have hFc' : ContinuousOn F' (closedBall 0 1 ×ˢ univ) := hF'.contMDiffOn.continuousOn
  have hU : ∀ a, U a ∈ closedBall (0 : Plane) 1 := fun a =>
    ball_subset_closedBall (univUnitBall_mem_ball a)
  have hFσ : ContinuousOn (fun q : Plane × Plane => F (q.1, σ q.2)) (closedBall 0 1 ×ˢ univ) :=
    hFc.comp (continuous_fst.prodMk (hσ.continuous.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨r₀, hr₀, he₀⟩ := h.exists_lt_self_coincidence hF hF' hinj hσ hσi hσ0
    (Φ := fun q => F (q.1, σ q.2)) hFσ
    (fun y hy => Or.inl (by simp only [hσ0, hF.apply_zero y hy]))
    (fun x _ => Eventually.of_forall fun q _ => rfl)
  obtain ⟨r₁, hr₁, he₁⟩ := h.exists_lt_self_coincidence hF hF' hinj hσ hσi hσ0
    hFc' (fun y hy => Or.inr (hF'.apply_zero y hy))
    (fun x hx => ((continuous_fst.tendsto' (x, (0 : Plane)) x rfl).eventually
      (h.eventually_notMem hδ₀ hx)).mono fun q hq hq1 =>
      hnear q.1 hq.2 (mem_closedBall_zero_iff.1 hq1) q.2)
  -- the pushoffs of the two ends
  obtain ⟨r₂, hr₂, he₂⟩ := h.exists_lt_end_coincidence hF hF' hinj hδ₀ hσ hσi hσ0 hnear
  set r := max (max r₀ r₁) r₂
  have hr : r < 1 := max_lt (max_lt hr₀ hr₁) hr₂
  have hin : ∀ {a b}, max ‖U a‖ ‖U b‖ < r → a ∈ interior (U ⁻¹' closedBall 0 r) ∧
      b ∈ interior (U ⁻¹' closedBall 0 r) := fun ha =>
    ⟨preimage_ball_subset_interior (mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt ha)),
      preimage_ball_subset_interior (mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt ha))⟩
  have hUi : ∀ {a b : Plane}, a ≠ b → U a ≠ U b := fun hab he => hab
    (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) he)
  set T₀ : Plane × Plane → M := fun p => F (U p.1, σ p.2) with hT₀
  set T₁ : Plane × Plane → M := fun p => F' (U p.1, id p.2) with hT₁
  have c0 : ∀ a, T₀ (a, 0) = f (U a) := fun a => by
    simp only [T₀, hσ0, hF.apply_zero _ (hU a)]
  have c1 : ∀ a, T₁ (a, 0) = f' (U a) := fun a => by simp [T₁, hF'.apply_zero _ (hU a)]
  have e0 : (fun a => T₀ (a, 0)) = f ∘ U := funext c0
  have e1 : (fun a => T₁ (a, 0)) = f' ∘ U := funext c1
  rw [← e0, ← e1]
  refine Manifold.selfIntersectionNumber_eq_of_homotopic_cores (G₀ := T₀) (G₁ := T₁)
    (by simp) (by simp) (isLocalDiffeomorph_discTube hF hσ hσi)
    (isLocalDiffeomorph_discTube hF' contDiff_id fun v => by
      rw [fderiv_id]; exact fun _ _ h => h)
    h.contMDiff_planeMotion (isCompact_preimage_univUnitBall h.isCompact h.subset_ball)
    h.planeMotion_eq (fun a => (h.zero _).trans (c0 a).symm) (fun a => (h.one _).trans (c1 a).symm)
    (isCompact_preimage_univUnitBall (isCompact_closedBall 0 r) (closedBall_subset_ball hr))
    (fun a b hab he => hin ((he₀.self_of_nhds (mem_univ _) ((0, U a), U b)
      ⟨⟨left_mem_Icc.2 zero_le_one, hU a⟩, hU b⟩
      ⟨(h.zero _).trans ((c0 a).symm.trans he), fun _ => hUi hab⟩).trans_le
        ((le_max_left _ _).trans (le_max_left _ _))))
    (fun a b hab he => hin ((he₁.self_of_nhds (mem_univ _) ((1, U a), U b)
      ⟨⟨right_mem_Icc.2 zero_le_one, hU a⟩, hU b⟩
      ⟨(h.one _).trans ((c1 a).symm.trans he), fun _ => hUi hab⟩).trans_le
        ((le_max_right _ _).trans (le_max_left _ _))))
    (fun a b hab he => by
      rw [e0]
      exact intersectionSign_discMap_ne_zero hF o htr hab ((c0 a).symm.trans (he.trans (c0 b))))
    (fun a b hab he => by
      rw [e1]
      exact intersectionSign_discMap_ne_zero hF' o htr' hab ((c1 a).symm.trans (he.trans (c1 b))))
    ?_ ?_ (σ := id) continuousAt_id rfl (fun u => ⟨1, one_pos, (one_smul ℝ u).symm⟩) ?_
  · filter_upwards [nhdsWithin_le_nhds he₀, self_mem_nhdsWithin] with v hv hv0 t ht a b he
    exact hin ((hv (mem_univ _) ((t, U a), U b) ⟨⟨ht, hU a⟩, hU b⟩
      ⟨he, fun h0 => absurd h0 hv0⟩).trans_le ((le_max_left _ _).trans (le_max_left _ _)))
  · filter_upwards [nhdsWithin_le_nhds he₁, self_mem_nhdsWithin] with v hv hv0 t ht a b he
    exact hin ((hv (mem_univ _) ((t, U a), U b) ⟨⟨ht, hU a⟩, hU b⟩
      ⟨he, fun h0 => absurd h0 hv0⟩).trans_le ((le_max_right _ _).trans (le_max_left _ _)))
  · filter_upwards [he₂] with w hw hne a b he
    exact hin ((hw hne (U b, U a) ⟨hU b, hU a⟩ he).trans_le (le_max_right _ _))

end DiscEmbedding
