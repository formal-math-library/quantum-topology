/-
Geometrically dual spheres from sheet numbers in a covering.
-/
import Canon.Lemmas.DiscEmbedding.Dual.HomotopyLift
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.CassonStep
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndInvariance
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndSheets.Counts
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.SheetPairs

/-!
# Geometrically dual spheres from sheet numbers

Thickened discs and sphere tubes in `M` have lifts to a simply connected quotient covering `E`
whose sheet numbers are those of dual families.  The lifts follow regular homotopies, and the
sheet numbers, being intersection numbers in `E`, stay.  So as long as more crossings are left
than one for each disc, two of one cell on one sheet have opposite signs; their corners are
null-homotopic in `M` and a Casson step removes them.

## Main results

* `DiscEmbedding.IsTubeFamily.exists_lift_homotopies`: the lifts follow.
* `DiscEmbedding.IsTubeFamily.sheetNumber_eq_of_homotopic`: the sheet numbers stay.
* `DiscEmbedding.exists_geometricDuals_of_sheets`: the dual families.
-/

open Set Function Filter Metric Manifold Topology OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {ι κ : Type*}
  {f f' : ι → Plane → M} {F F' : ι → Plane × Plane → M} {g g' : κ → TwoSphere → M}
  {H H' : κ → TwoSphere × Plane → M}

/-- The maps of a tube family are differentiable. -/
theorem IsTubeFamily.mdifferentiableAt_maps (h : IsTubeFamily f F g H) :
    (∀ a, ∀ x ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (f a) x) ∧
      ∀ b y, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (g b) y :=
  ⟨fun a x hx => ((h.contMDiffOn_disc a).1.contMDiffAt (mem_of_superset
      (isOpen_ball.mem_nhds hx) ball_subset_closedBall)).mdifferentiableAt (by simp),
    fun b y => ((h.contMDiffOn_sphere b).1 y).mdifferentiableAt (by simp)⟩

variable {E : Type*} [TopologicalSpace E]
  [ChartedSpace (EuclideanHalfSpace 4) E] {p : E → M} {G : Type*} [Group G]
  [MulAction G E] {fl fl' : ι → Plane → E} {gl gl' : κ → TwoSphere → E}

omit [Group G] [MulAction G E] in
/-- **The lifts follow regular homotopies.** -/
theorem IsTubeFamily.exists_lift_homotopies (hp : IsCoveringMap p)
    (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) (h : IsTubeFamily f F g H)
    (hff : ∀ a, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f a) (f' a))
    (hgg : ∀ b, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (g b) (g' b))
    (hflc : ∀ a, ContinuousOn (fl a) (closedBall 0 1))
    (hf : ∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl a x) = f a x)
    (hglc : ∀ b, Continuous (gl b)) (hg : ∀ b y, p (gl b y) = g b y) :
    ∃ (fl' : ι → Plane → E) (gl' : κ → TwoSphere → E),
      (∀ a, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (fl a) (fl' a)) ∧
      (∀ b, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (gl b) (gl' b)) ∧
      (∀ a, ContinuousOn (fl' a) (closedBall 0 1)) ∧
      (∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl' a x) = f' a x) ∧
      (∀ b, Continuous (gl' b)) ∧ ∀ b y, p (gl' b y) = g' b y := by
  obtain ⟨ρ, hρ, hρs, hρe⟩ := exists_retraction_closedBall
  choose fl' hflh hf' using fun a => (hff a).exists_lift hp hd uniqueMDiffOn_closedDisc
    (fun x hx => by
      rw [← (h.disc a).apply_zero x (ball_subset_closedBall hx)]
      exact mem_interior_of_isNormalThickening (h.disc a) hx 0)
    hρ hρs hρe (hflc a) (hf a)
  choose gl' hglh hg' using fun b => (hgg b).exists_lift hp hd uniqueMDiffOn_univ
    (fun y _ => h.core b y ▸ (h.sphere b).mem_interior (y, 0))
    continuous_id (fun _ => mem_univ _) (fun _ _ => rfl) (hglc b).continuousOn fun y _ => hg b y
  exact ⟨fl', gl', hflh, hglh, fun a => (hflh a).contMDiffOn.continuousOn, hf',
    fun b => continuousOn_univ.1 (hglh b).contMDiffOn.continuousOn,
    fun b y => hg' b y (mem_univ y)⟩

variable [T2Space M]

/-- **The sheet numbers of discs with spheres follow lifted regular homotopies.** -/
theorem IsTubeFamily.sheetNumber_eq_of_homotopic (hp : IsQuotientCoveringMap p G)
    (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) (o : Manifold.Orientation (𝓡∂ 4) M)
    (h : IsTubeFamily f F g H) (h' : IsTubeFamily f' F' g' H') (hc : HasSimpleCrossings f g)
    (hc' : HasSimpleCrossings f' g')
    (hff : ∀ a, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f a) (f' a))
    (hflh : ∀ a, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (fl a) (fl' a))
    (hglh : ∀ b, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (gl b) (gl' b))
    (hflc : ∀ a, ContinuousOn (fl a) (closedBall 0 1))
    (hf : ∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl a x) = f a x)
    (hg : ∀ b y, p (gl b y) = g b y)
    (hf' : ∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl' a x) = f' a x)
    (hg' : ∀ b y, p (gl' b y) = g' b y) (a : ι) (b : κ) (k : G) :
    sheetNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
        (f a ∘ univUnitBall) (g b) (fl a ∘ univUnitBall) (gl b) k =
      sheetNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
        (f' a ∘ univUnitBall) (g' b) (fl' a ∘ univUnitBall) (gl' b) k := by
  obtain ⟨Hm, K, hm⟩ := (hff a).exists_discMotion (h.disc a)
  obtain ⟨K', -, hK', hEq⟩ := (hflh a).exists_eqOn_compl
  obtain ⟨Hl, hHl, hl0, hl1, hint⟩ := (hglh b).exists_sphereMotion fun y =>
    ((hd (gl b y)).isInteriorPoint_iff (by simp)).2
      (by rw [hg b y, ← h.core b y]; exact (h.sphere b).mem_interior _)
  have htr₀ := hc.transverse_discMap (h.disc a) b
  have htr₁ := hc'.transverse_discMap (h'.disc a) b
  have hcore := fun y => (h.core b y).symm
  have hg₀ : g b = fun y => (p ∘ Hl) (0, y) := funext fun y => by rw [comp_apply, hl0, hg]
  have hg₁ : g' b = fun y => (p ∘ Hl) (1, y) := funext fun y => by rw [comp_apply, hl1, hg']
  rw [hg₀] at htr₀ hcore ⊢
  rw [hg₁] at htr₁ ⊢
  rw [show gl b = fun y => Hl (0, y) from funext fun y => (hl0 y).symm,
    show gl' b = fun y => Hl (1, y) from funext fun y => (hl1 y).symm]
  refine hm.sheetNumber_sphere_eq hp (h.disc a) (h'.disc a) (hflc a) (hf a)
    (hflh a).contMDiffOn.continuousOn (hf' a)
    (fun x hx => hEq fun hxK => (mem_ball.1 (hK' hxK)).ne (mem_sphere.1 hx)) (h.sphere b)
    (hd.contMDiff.comp hHl) hcore
    (fun q => ((hd (Hl q)).isInteriorPoint_iff (by simp)).1 (hint q)) hHl.continuous (fun _ => rfl)
    o k (fun x y he => htr₀ x y ?_) fun x y he => htr₁ x y ?_
  · exact (hf a _ (ball_subset_closedBall (univUnitBall_mem_ball x))).symm.trans
      ((congrArg p he).trans (hp.map_smul k))
  · exact (hf' a _ (ball_subset_closedBall (univUnitBall_mem_ball x))).symm.trans
      ((congrArg p he).trans (hp.map_smul k))

variable [SimplyConnectedSpace E]

/-- **The geometric Casson lemma by sheets.**  Discs and spheres whose sheet numbers are those of
dual families become geometrically dual by regular homotopies; the lifts follow and meet only at
the points of intersection left, on the sheet `1`. -/
theorem exists_geometricDuals_of_sheets {ι : Type*} [Finite ι] [DecidableEq ι] [DecidableEq G]
    (hp : IsQuotientCoveringMap p G) (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p)
    (o : Manifold.Orientation (𝓡∂ 4) M) {f : ι → Plane → M} {F : ι → Plane × Plane → M}
    {g : ι → TwoSphere → M} {H : ι → TwoSphere × Plane → M} {fl : ι → Plane → E}
    {gl : ι → TwoSphere → E} (h : IsTubeFamily f F g H) (hc : HasSimpleCrossings f g)
    (hflc : ∀ a, ContinuousOn (fl a) (closedBall 0 1))
    (hf : ∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl a x) = f a x)
    (hglc : ∀ b, Continuous (gl b)) (hg : ∀ b y, p (gl b y) = g b y)
    (hlam : ∀ a b (k : G), sheetNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
      (f a ∘ univUnitBall) (g b) (fl a ∘ univUnitBall) (gl b) k =
        if a = b ∧ k = 1 then 1 else 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (g' : ι → TwoSphere → M)
      (H' : ι → TwoSphere × Plane → M) (fl' : ι → Plane → E) (gl' : ι → TwoSphere → E),
      IsTubeFamily f' F' g' H' ∧ (∀ a, IsRescaledNearRim (F a) (F' a)) ∧
      (∀ a, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f a) (f' a)) ∧
      (∀ b, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (g b) (g' b)) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ IsGenericFamilyOn (𝓡 2) g' univ ∧
      HasSimpleCrossings f' g' ∧ (∀ c ∈ crossings f' g', c.1.1 = c.2.1) ∧
      (∀ a, ∃! c, c ∈ crossings f' g' ∧ c.1.1 = a) ∧
      (∀ a, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (fl a) (fl' a)) ∧
      (∀ b, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (gl b) (gl' b)) ∧
      (∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl' a x) = f' a x) ∧
      (∀ b y, p (gl' b y) = g' b y) ∧
      ∀ c ∈ crossings f' g', fl' c.1.1 c.1.2 = gl' c.2.1 c.2.2 := by
  classical
  have hcov := hp.isCoveringMap
  induction hn : (crossings f g).ncard using Nat.strong_induction_on
    generalizing f F g H fl gl with
  | _ n ih =>
  obtain ⟨f₁, F₁, g₁, H₁, hF₁, hFr₁, hf₁, hH₁, hg₁, hgh₁, hgf₁, hgg₁, hc₁, hkeep⟩ :=
    exists_generic_position h.disc
      (fun z hz z' hz' he => Prod.ext_iff.2 (h.rim z.1 z.2 hz z'.1 z'.2 hz' he)) h.sphere h.core
  have h₁ : IsTubeFamily f₁ F₁ g₁ H₁ := ⟨hF₁, hH₁, hg₁, fun i x hx i' x' hx' he => by
    obtain ⟨K, -, hK, hEq⟩ := (hf₁ i).exists_eqOn_compl
    obtain ⟨K', -, hK', hEq'⟩ := (hf₁ i').exists_eqOn_compl
    refine h.rim i x hx i' x' hx' ?_
    rwa [hEq fun hxK => absurd (mem_ball.1 (hK hxK)) (mem_sphere.1 hx).not_lt,
      hEq' fun hxK => absurd (mem_ball.1 (hK' hxK)) (mem_sphere.1 hx').not_lt] at he⟩
  obtain ⟨fl₁, gl₁, hfl₁, hgl₁, hflc₁, hpf₁, hglc₁, hpg₁⟩ :=
    h.exists_lift_homotopies hcov hd hf₁ hgh₁ hflc hf hglc hg
  have hlam₁ := fun a b k => ((h.sheetNumber_eq_of_homotopic hp hd o h₁ hc hc₁ hf₁ hfl₁ hgl₁
    hflc hf hg hpf₁ hpg₁ a b k).symm.trans (hlam a b k))
  rcases exists_opposite_or_dual_sheets o hc₁ h₁.mdifferentiableAt_maps.1
      h₁.mdifferentiableAt_maps.2 hp hpf₁ hpg₁ hlam₁ with
    ⟨a, b, x₀, x₁, y₀, y₁, hx₀, hx₁, hs₁, hs₀, k, hk₀, hk₁⟩ | ⟨hdiag, huniq, hone⟩
  · obtain ⟨f₂, F₂, g₂, H₂, h₂, hFr₂, hf₂, hg₂, hc₂, hcr₂, -⟩ := exists_cassonStep o h₁ hgf₁
      hgg₁ hc₁ hx₀ hx₁ (by rw [hs₁]; exact one_ne_zero) (by rw [hs₁, hs₀])
      (hasNullCorners_of_sheet hp ((hflc₁ a).mono ball_subset_closedBall) (hglc₁ b)
        (fun x hx => hpf₁ a x (ball_subset_closedBall hx)) (hpg₁ b) (k := k)
        (by rintro c (rfl | rfl) <;> assumption))
    obtain ⟨fl₂, gl₂, hfl₂, hgl₂, hflc₂, hpf₂, hglc₂, hpg₂⟩ :=
      h₁.exists_lift_homotopies hcov hd hf₂ hg₂ hflc₁ hpf₁ hglc₁ hpg₁
    have hlt : (crossings f₂ g₂).ncard < n := by
      rw [← hn, ← (hkeep hc).1, hcr₂]
      exact ncard_lt_ncard ⟨sdiff_subset, fun hsub => (hsub hx₀).2 (Or.inl rfl)⟩ hc₁.finite
    obtain ⟨f', F', g', H', fl', gl', hfam', hFr', hf', hg', hgf', hgg', hc', hd', hu', hfl', hgl',
        hrest⟩ := ih _ hlt h₂ hc₂ hflc₂ hpf₂ hglc₂ hpg₂ (fun a b k =>
      (h₁.sheetNumber_eq_of_homotopic hp hd o h₂ hc₁ hc₂ hf₂ hfl₂ hgl₂ hflc₁ hpf₁ hpg₁ hpf₂ hpg₂
        a b k).symm.trans (hlam₁ a b k)) rfl
    exact ⟨f', F', g', H', fl', gl', hfam', fun i => ((hFr₁ i).trans (hFr₂ i)).trans (hFr' i),
      fun i => ((hf₁ i).trans (hf₂ i)).trans (hf' i),
      fun j => ((hgh₁ j).trans (hg₂ j)).trans (hg' j), hgf', hgg', hc', hd', hu',
      fun i => ((hfl₁ i).trans (hfl₂ i)).trans (hfl' i),
      fun j => ((hgl₁ j).trans (hgl₂ j)).trans (hgl' j), hrest⟩
  · exact ⟨f₁, F₁, g₁, H₁, fl₁, gl₁, h₁, hFr₁, hf₁, hgh₁, hgf₁, hgg₁, hc₁, hdiag, huniq, hfl₁,
      hgl₁, hpf₁, hpg₁, hone⟩

end DiscEmbedding
