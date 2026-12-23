import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.BallMaps
import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.NearMaps
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Hyperbolic.GeometricConvergence

/-!
# Metric convergence gives a limit group

Let complete hyperbolic manifolds converge geometrically to one. After the identifications of
`H³` are changed by isometries, their groups have along every free ultrafilter a limit group; it
acts freely and properly discontinuously, and the manifold of its orbits has the volume of the
metric limit, as each contains distance-preserving copies of all balls of the other.

## Main results

* `Hyperbolic.exists_completeStructure_of_forall_le_dist`: the limit group and its manifold.
* `Hyperbolic.CompleteStructure.exists_limit_structure`
-/

noncomputable section

open Filter Topology Metric Set

universe u v

namespace Hyperbolic

open UpperHalfSpace

variable {𝒰 : Ultrafilter ℕ}

/-- Points in a closed ball have a limit along an ultrafilter. -/
theorem exists_tendsto_of_dist_le {u : ℕ → UpperHalfSpace} {o : UpperHalfSpace} {C : ℝ}
    (h : ∀ᶠ n in 𝒰, dist o (u n) ≤ C) :
    ∃ w, dist o w ≤ C ∧ Tendsto u 𝒰 (𝓝 w) := by
  obtain ⟨w, hw, hlim⟩ := (isCompact_closedBall o C).ultrafilter_le_nhds (𝒰.map u)
    (le_principal_iff.2 (h.mono fun n hn => mem_closedBall.2 ((dist_comm _ _).trans_le hn)))
  exact ⟨w, (dist_comm _ _).trans_le (mem_closedBall.1 hw), hlim⟩

/-- Groups without small elements at any point have a limit group, and it is the group of a
complete structure on the space of its orbits. -/
theorem exists_completeStructure_of_forall_le_dist
    (Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hsmall : ∀ p, ∃ c > 0, ∀ᶠ n in 𝒰, ∀ δ ∈ Γ n, δ ≠ 1 → c ≤ dist (δ p) p) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (T' : CompleteStructure Z),
      IsLimitGroup 𝒰 Γ T'.Γ := by
  classical
  let G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    { carrier := {g | ∃ δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ᶠ n in 𝒰, δ n ∈ Γ n) ∧
        ∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p))}
      one_mem' := ⟨fun _ => 1, Eventually.of_forall fun n => (Γ n).one_mem,
        fun p => tendsto_const_nhds⟩
      mul_mem' := fun ⟨δ, hδ, hδg⟩ ⟨ε, hε, hεh⟩ => ⟨fun n => δ n * ε n,
        (hδ.and hε).mono fun n hn => (Γ n).mul_mem hn.1 hn.2,
        fun p => tendsto_mul_apply hδg hεh p⟩
      inv_mem' := fun ⟨δ, hδ, hδg⟩ => ⟨fun n => (δ n)⁻¹,
        hδ.mono fun n hn => (Γ n).inv_mem hn, fun p => tendsto_inv_apply hδg p⟩ }
  -- an element of the limit that moves a point very little is trivial
  have htriv : ∀ p, ∃ c > 0, ∀ g ∈ G, dist (g p) p < c → g = 1 := fun p => by
    obtain ⟨c, hc, hcn⟩ := hsmall p
    refine ⟨c, hc, fun g ⟨δ, hδ, hδg⟩ hlt => ?_⟩
    have h₁ : ∀ᶠ n in 𝒰, δ n = 1 := by
      filter_upwards [hδ, hcn, ((hδg p).dist tendsto_const_nhds).eventually_lt_const hlt]
        with n hmem hn hn'
      by_contra h1
      exact (hn _ hmem h1).not_gt hn'
    refine IsometryEquiv.ext fun q => tendsto_nhds_unique (hδg q) ?_
    exact tendsto_const_nhds.congr' (h₁.mono fun n hn => by simp only [hn])
  have hfree : ∀ g ∈ G, ∀ p : UpperHalfSpace, g p = p → g = 1 := fun g hg p hp => by
    obtain ⟨c, hc, h⟩ := htriv p
    exact h g hg (by rw [hp, dist_self]; exact hc)
  have hpd : ∀ (p : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ G ∧ (g '' closedBall p r ∩ closedBall p r).Nonempty}.Finite := fun p r => by
    obtain ⟨c, hc, h⟩ := htriv p
    obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall p (2 * r)).finite_cover_balls (half_pos hc)
    have hmem : ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        g ∈ G ∧ (g '' closedBall p r ∩ closedBall p r).Nonempty →
        ∃ z ∈ t, dist (g p) z < c / 2 := by
      rintro g ⟨-, _, ⟨q, hq, rfl⟩, hq'⟩
      have h₁ : g p ∈ closedBall p (2 * r) := by
        rw [mem_closedBall] at hq hq' ⊢
        linarith [dist_triangle (g p) (g q) p, g.dist_eq p q, dist_comm p q]
      obtain ⟨z, hz, hzd⟩ := mem_iUnion₂.1 (hcov h₁)
      exact ⟨z, hz, hzd⟩
    let F : (UpperHalfSpace ≃ᵢ UpperHalfSpace) → UpperHalfSpace := fun g =>
      if hg : g ∈ G ∧ (g '' closedBall p r ∩ closedBall p r).Nonempty then (hmem g hg).choose
      else p
    refine Set.Finite.of_finite_image (f := F) (ht.subset ?_) ?_
    · rintro _ ⟨g, hg, rfl⟩
      show F g ∈ t
      simp only [F]
      rw [dif_pos (show g ∈ G ∧ _ from hg)]
      exact (hmem g hg).choose_spec.1
    · intro g hg g' hg' he
      simp only [F] at he
      rw [dif_pos (show g ∈ G ∧ _ from hg), dif_pos (show g' ∈ G ∧ _ from hg')] at he
      have h₁ := (hmem g hg).choose_spec.2
      have h₂ := (hmem g' hg').choose_spec.2
      rw [he] at h₁
      refine (inv_mul_eq_one.1 (h _ (G.mul_mem (G.inv_mem hg.1) hg'.1) ?_))
      rw [← g.dist_eq, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
      linarith [dist_triangle_right (g' p) (g p) (hmem g' hg').choose]
  exact ⟨MulAction.orbitRel.Quotient G UpperHalfSpace, inferInstance,
    ⟨G, hfree, hpd, Homeomorph.refl _⟩, fun g hg => hg, fun δ g hδ hg => ⟨δ, hδ, hg⟩, hsmall⟩

namespace CompleteStructure

/-- Distances in manifolds converge to the distance in the manifold of the limit group. -/
theorem tendsto_manifoldDist_of_isLimitGroup {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    (S : ∀ n, CompleteStructure (X n)) {Z : Type v} [TopologicalSpace Z] (T' : CompleteStructure Z)
    (hL : IsLimitGroup 𝒰 (fun n => (S n).Γ) T'.Γ) {p q : ℕ → UpperHalfSpace}
    {p₀ q₀ : UpperHalfSpace} (hp : Tendsto p 𝒰 (𝓝 p₀)) (hq : Tendsto q 𝒰 (𝓝 q₀)) :
    Tendsto (fun n => (S n).manifoldDist ((S n).proj (p n)) ((S n).proj (q n))) 𝒰
      (𝓝 (T'.manifoldDist (T'.proj p₀) (T'.proj q₀))) := by
  choose δ hδ hδd using fun n => (S n).exists_mem_manifoldDist_eq (p n) (q n)
  have hle : ∀ n, dist (p n) (δ n (q n)) ≤ dist (p n) (q n) := fun n => by
    rw [← hδd n]
    exact (S n).manifoldDist_proj_le _ _
  -- the minimising elements move a point boundedly
  have hC : ∀ᶠ n in 𝒰, dist (δ n q₀) q₀ ≤ 2 * dist p₀ q₀ + 4 := by
    filter_upwards [hp (ball_mem_nhds _ one_pos), hq (ball_mem_nhds _ one_pos)] with n hn hn'
    have h₁ : dist (p n) p₀ < 1 := hn
    have h₂ : dist (q n) q₀ < 1 := hn'
    linarith [hle n, dist_triangle4 (δ n q₀) (δ n (q n)) (p n) q₀, (δ n).dist_eq q₀ (q n),
      dist_comm q₀ (q n), dist_comm (δ n (q n)) (p n), dist_triangle (p n) p₀ q₀,
      dist_triangle4 (p n) p₀ q₀ (q n)]
  obtain ⟨g, hgG, hg⟩ := hL.exists_mem_tendsto (Eventually.of_forall hδ) hC
  have hlim : Tendsto (fun n => dist (p n) (δ n (q n))) 𝒰 (𝓝 (dist p₀ (g q₀))) :=
    hp.dist ((tendsto_apply_of_tendsto hg q₀).comp (tendsto_id.prodMk hq))
  have hge : T'.manifoldDist (T'.proj p₀) (T'.proj q₀) ≤ dist p₀ (g q₀) :=
    T'.manifoldDist_proj_proj_le_of_mem hgG p₀ q₀
  obtain ⟨γ, hγ, hγd⟩ := T'.exists_mem_manifoldDist_eq p₀ q₀
  obtain ⟨ε, hε, hεγ⟩ := hL.1 γ hγ
  have hlim' : Tendsto (fun n => dist (p n) (ε n (q n))) 𝒰 (𝓝 (dist p₀ (γ q₀))) :=
    hp.dist ((tendsto_apply_of_tendsto hεγ q₀).comp (tendsto_id.prodMk hq))
  have hle' : dist p₀ (g q₀) ≤ dist p₀ (γ q₀) :=
    le_of_tendsto_of_tendsto hlim hlim' (hε.mono fun n hn =>
      (hδd n).symm.trans_le ((S n).manifoldDist_proj_proj_le_of_mem hn (p n) (q n)))
  rw [show T'.manifoldDist (T'.proj p₀) (T'.proj q₀) = dist p₀ (g q₀) from
    le_antisymm hge (hle'.trans_eq hγd.symm)]
  exact hlim.congr fun n => (hδd n).symm

/-- The distance in the orbit space of a conjugate group. -/
theorem manifoldDist_conjugate {X : Type u} [TopologicalSpace X] (S : CompleteStructure X)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p q : UpperHalfSpace) :
    (S.conjugate g).manifoldDist ((S.conjugate g).proj p) ((S.conjugate g).proj q) =
      S.manifoldDist (S.proj (g⁻¹ p)) (S.proj (g⁻¹ q)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨δ, hδ, hd⟩ := S.exists_mem_map_manifoldDist_eq g p q
    rw [hd]
    exact (S.conjugate g).manifoldDist_proj_proj_le_of_mem hδ p q
  · obtain ⟨δ, hδ, hd⟩ := (S.conjugate g).exists_mem_manifoldDist_eq p q
    rw [hd]
    exact S.manifoldDist_proj_inv_le_of_mem_map g hδ p q

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {Y : Type v} [TopologicalSpace Y]

/-- **Metric convergence gives a limit group.** If complete hyperbolic manifolds converge
geometrically to one, then along every free ultrafilter suitable conjugates of their groups have a
limit group, of a manifold of the same volume. -/
theorem exists_limit_structure (S : ∀ n, CompleteStructure (X n)) (x : ∀ n, X n)
    (T : CompleteStructure Y) (y : Y) (h : ConvergesGeometrically S x T y)
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ (g : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace) (Z : Type) (_ : TopologicalSpace Z)
      (T' : CompleteStructure Z),
      IsLimitGroup 𝒰 (fun n => ((S n).conjugate (g n)).Γ) T'.Γ ∧ T'.volume = T.volume := by
  classical
  have hsymm : ∀ a b : Y, T.manifoldDist a b = T.manifoldDist b a :=
    T.pseudoMetricSpace.dist_comm
  have hsymmS : ∀ n, ∀ a b : X n, (S n).manifoldDist a b = (S n).manifoldDist b a := fun n =>
    (S n).pseudoMetricSpace.dist_comm
  have htriS : ∀ n, ∀ a b c : X n,
      (S n).manifoldDist a c ≤ (S n).manifoldDist a b + (S n).manifoldDist b c := fun n =>
    (S n).pseudoMetricSpace.dist_triangle
  obtain ⟨p₀, hp₀⟩ := T.proj_surj y
  subst hp₀
  -- the midpoint of the limit of the images of the base points and the base point
  obtain ⟨η, f, hη, hf⟩ := exists_near_maps h one_pos
  replace hf := hf.filter_mono h𝒰
  replace hη := hη.mono_left h𝒰
  choose q hq hqd using fun n => T.exists_proj_eq_dist_eq p₀ (f n (x n))
  obtain ⟨q₀, hq₀, hqlim⟩ := exists_tendsto_of_dist_le (u := q) (o := p₀) (C := 1) (𝒰 := 𝒰)
    (hf.mono fun n hn => by
      rw [hqd, hsymm]
      exact hn.1 _ (by rw [(S n).manifoldDist_eq_zero.2 rfl]; exact zero_le_one))
  obtain ⟨γ₀, hγ₀, hγ₀0, hγ₀1⟩ := exists_isometry_geodesic p₀ q₀
  set m := γ₀ (dist p₀ q₀ / 2) with hm
  have hmp : dist p₀ m ≤ 1 / 2 := by
    rw [← hγ₀0, hγ₀.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg dist_nonneg zero_le_two)]
    linarith
  have hmq : dist q₀ m ≤ 1 / 2 := by
    rw [← hγ₀1, hγ₀.dist_eq, Real.dist_eq,
      abs_of_nonneg (by linarith [dist_nonneg (x := p₀) (y := q₀)])]
    linarith
  -- a small radius at the midpoint and the six points
  obtain ⟨ρ, hρ, hρfree⟩ := T.exists_pos_forall_mem_dist_lt m
  obtain ⟨s, hs, hs4, hsρ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 4 ∧ 4 * s < ρ :=
    ⟨min (1 / 4) (ρ / 5), lt_min (by norm_num) (by positivity), min_le_left _ _, by
      linarith [min_le_right (1 / 4 : ℝ) (ρ / 5)]⟩
  have hiso : ∀ u v, dist m u ≤ s → dist m v ≤ s →
      T.manifoldDist (T.proj u) (T.proj v) = dist u v := fun u v =>
    T.manifoldDist_proj_proj_of_forall_lt fun γ hγ h1 =>
      hsρ.trans_le (not_lt.1 fun hlt => h1 (hρfree γ hγ hlt))
  obtain ⟨Q, hQm, hQop, hQcr⟩ := exists_six_points m hs
  have hball : ∀ u, dist p₀ u ≤ 1 → T.manifoldDist (T.proj u) (T.proj p₀) ≤ 1 := fun u hu => by
    rw [hsymm]
    exact (T.manifoldDist_proj_le _ _).trans hu
  have hQ1 : ∀ i a, dist p₀ (Q i a) ≤ 1 := fun i a =>
    (dist_triangle _ m _).trans (by rw [hQm]; linarith)
  -- preimages of the midpoint and of the six points
  have hex : ∀ u, dist p₀ u ≤ 1 → ∀ n, ∃ a : X n,
      ((∀ b, T.manifoldDist b (T.proj p₀) ≤ 1 → ∃ a, (S n).manifoldDist a (x n) ≤ 1 ∧ f n a = b) →
        (S n).manifoldDist a (x n) ≤ 1 ∧ f n a = T.proj u) := fun u hu n => by
    by_cases hh : ∀ b, T.manifoldDist b (T.proj p₀) ≤ 1 →
        ∃ a, (S n).manifoldDist a (x n) ≤ 1 ∧ f n a = b
    · obtain ⟨a, ha⟩ := hh _ (hball u hu)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨x n, fun h' => absurd h' hh⟩
  choose A hA using hex
  have hm1 : dist p₀ m ≤ 1 := hmp.trans (by norm_num)
  have hAd : ∀ u v (hu : dist p₀ u ≤ 1) (hv : dist p₀ v ≤ 1),
      Tendsto (fun n => (S n).manifoldDist (A u hu n) (A v hv n)) 𝒰
        (𝓝 (T.manifoldDist (T.proj u) (T.proj v))) := fun u v hu hv => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hf.mono fun n hn => ?_) hη
    have hau := hA u hu n hn.2.1
    have hav := hA v hv n hn.2.1
    rw [Real.dist_eq, abs_sub_comm, ← hau.2, ← hav.2]
    exact hn.2.2 _ _ hau.1 hav.1
  -- the preimage of the midpoint is near the base point
  have hAx : ∀ᶠ n in 𝒰, (S n).manifoldDist (A m hm1 n) (x n) ≤ 1 ∧
      (S n).manifoldDist (A m hm1 n) (x n) < 3 / 4 := by
    filter_upwards [hf, hqlim (ball_mem_nhds _ (show (0 : ℝ) < 1 / 8 by norm_num)),
      hη (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with n hn hn' hn''
    have hau := hA m hm1 n hn.2.1
    refine ⟨hau.1, ?_⟩
    have h₁ := abs_le.1 (hn.2.2 _ _ hau.1
      (((S n).manifoldDist_eq_zero.2 rfl).trans_le zero_le_one :
        (S n).manifoldDist (x n) (x n) ≤ 1))
    rw [hau.2] at h₁
    have h₂ : T.manifoldDist (T.proj m) (f n (x n)) ≤ dist m q₀ + dist q₀ (q n) := by
      rw [← hq n]
      exact (T.manifoldDist_proj_le _ _).trans (dist_triangle _ _ _)
    have h₃ : dist (q n) q₀ < 1 / 8 := hn'
    have h₄ : η n < 1 / 8 := hn''
    linarith [dist_comm m q₀, dist_comm (q n) q₀]
  -- conjugate so that the base point lies over it
  choose w hw using fun n => (S n).proj_surj (A m hm1 n)
  choose t ht z hτ using fun n => exists_similarity_apply_eq (w n) basePoint
  set g : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace :=
    fun n => similarity (LinearIsometryEquiv.refl ℝ ℂ) (t n) (ht n) (z n) with hgdef
  set S' := fun n => (S n).conjugate (g n) with hS'
  have hbase : ∀ n, (S n).proj ((g n)⁻¹ basePoint) = A m hm1 n := fun n => by
    rw [← hτ n, hgdef]
    simp only [IsometryEquiv.inv_apply_self]
    exact hw n
  have hlift : ∀ n (a : X n), ∃ u, (S n).proj ((g n)⁻¹ u) = a ∧
      dist basePoint u = (S n).manifoldDist (A m hm1 n) a := fun n a => by
    obtain ⟨u, hu, hd⟩ := (S n).exists_proj_inv_eq_dist_eq (g n) basePoint a
    exact ⟨u, hu, hd.trans (by rw [hbase])⟩
  have hdist : ∀ n u v, (S' n).manifoldDist ((S' n).proj u) ((S' n).proj v) =
      (S n).manifoldDist ((S n).proj ((g n)⁻¹ u)) ((S n).proj ((g n)⁻¹ v)) := fun n =>
    (S n).manifoldDist_conjugate (g n)
  -- no small elements at the base point
  choose U hU hUd using fun i a n => hlift n (A (Q i a) (hQ1 i a) n)
  have hUs : ∀ i a, Tendsto (fun n => dist basePoint (U i a n)) 𝒰 (𝓝 s) := fun i a => by
    have := hAd m (Q i a) hm1 (hQ1 i a)
    rw [hiso m (Q i a) (by rw [dist_self]; exact hs.le) (hQm i a).le, hQm] at this
    exact this.congr fun n => (hUd i a n).symm
  choose V hV hVlim using fun i a => exists_tendsto_of_dist_le (u := U i a) (o := basePoint)
    (C := s + 1) (((hUs i a).eventually_lt_const (lt_add_one s)).mono fun n hn => hn.le)
  have hVs : ∀ i a, dist basePoint (V i a) = s := fun i a =>
    tendsto_nhds_unique (tendsto_const_nhds.dist (hVlim i a)) (hUs i a)
  have hVd : ∀ i a j b, dist (Q i a) (Q j b) ≤ dist (V i a) (V j b) := fun i a j b => by
    have h₁ := hAd (Q i a) (Q j b) (hQ1 i a) (hQ1 j b)
    rw [hiso _ _ (hQm i a).le (hQm j b).le] at h₁
    refine le_of_tendsto_of_tendsto h₁ ((hVlim i a).dist (hVlim j b))
      (Eventually.of_forall fun n => ?_)
    show (S n).manifoldDist _ _ ≤ _
    rw [← hU i a n, ← hU j b n, ← hdist]
    exact (S' n).manifoldDist_proj_le _ _
  have hc1 : 1 < 1 + 2 * Real.sinh s ^ 2 / (3 * Real.cosh s ^ 2) := by
    have := Real.sinh_pos_iff.2 hs
    have := Real.cosh_pos s
    rw [lt_add_iff_pos_right]
    positivity
  have hsix := exists_forall_le_dist_of_forall_limit (𝒰 := 𝒰) (Γ := fun n => (S' n).Γ)
    (fun n => (S' n).free) (fun n => (S' n).properlyDiscontinuous) (o := basePoint)
    (c := Real.arcosh (1 + 2 * Real.sinh s ^ 2 / (3 * Real.cosh s ^ 2)))
    (Real.arcosh_pos hc1)
    fun δ R hδ hR => by
      have hfar : ∀ i a, s ≤ dist (V i a) R := fun i a => by
        refine le_of_tendsto_of_tendsto (hUs i a) ((hVlim i a).dist hR) (hδ.mono fun n hn => ?_)
        show dist basePoint (U i a n) ≤ dist (U i a n) (δ n basePoint)
        rw [hUd, hsymmS, ← hbase, ← hU i a n, ← hdist]
        exact (S' n).manifoldDist_proj_proj_le_of_mem hn _ _
      rcases eq_basePoint_or_le_cosh_dist hs V hVs
        (fun i => (hQop i).ge.trans (hVd i true i false))
        (fun i j a b hij => by
          rw [← hQcr i j a b hij, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
            abs_of_nonneg dist_nonneg]
          exact hVd i a j b)
        (R := R) hfar with hRo | hle
      · exact Or.inl hRo
      · refine Or.inr ?_
        rw [dist_comm]
        exact le_of_le_of_eq ((Real.arcosh_le_arcosh (zero_lt_one.trans hc1)
          (Real.cosh_pos _)).2 hle) (Real.arcosh_cosh dist_nonneg)
  have hall : ∀ p, ∃ c > 0, ∀ᶠ n in 𝒰, ∀ δ ∈ (S' n).Γ, δ ≠ 1 → c ≤ dist (δ p) p :=
    exists_forall_le_dist_of_one h𝒰 (fun n => (S' n).free)
      (div_pos (Real.arcosh_pos hc1) three_pos) hsix
  obtain ⟨Z, _, T', hL⟩ := exists_completeStructure_of_forall_le_dist (fun n => (S' n).Γ) hall
  refine ⟨g, Z, inferInstance, T', hL, le_antisymm
    (volume_le_of_forall_exists_isometricOn T' T (T'.proj basePoint) fun R => ?_)
    (volume_le_of_forall_exists_isometricOn T T' (T.proj p₀) fun R => ?_)⟩
  · -- balls of the limit of the groups map into the metric limit
    set R' := max R 0 + 1 with hR'
    have hR'0 : 0 < R' := by positivity
    obtain ⟨η', f', hη', hf'⟩ := exists_near_maps h hR'0
    replace hf' := hf'.filter_mono h𝒰
    replace hη' := hη'.mono_left h𝒰
    choose W hW hWd using fun (z : Z) => T'.exists_proj_eq_dist_eq basePoint z
    have himage : ∀ u, dist basePoint u ≤ max R 0 →
        ∀ᶠ n in 𝒰, (S n).manifoldDist ((S n).proj ((g n)⁻¹ u)) (x n) ≤ R' := fun u hu => by
      filter_upwards [hAx] with n hn
      have h₁ := htriS n ((S n).proj ((g n)⁻¹ u)) (A m hm1 n) (x n)
      have h₂ : (S n).manifoldDist ((S n).proj ((g n)⁻¹ u)) (A m hm1 n) ≤ max R 0 := by
        rw [hsymmS, ← hbase, ← hdist]
        exact ((S' n).manifoldDist_proj_le _ _).trans hu
      linarith [hn.2]
    choose P hP hPd using fun (u : UpperHalfSpace) (n : ℕ) =>
      T.exists_proj_eq_dist_eq p₀ (f' n ((S n).proj ((g n)⁻¹ u)))
    have hlim : ∀ u, ∃ v, dist basePoint u ≤ max R 0 → Tendsto (P u) 𝒰 (𝓝 v) := fun u => by
      by_cases hu : dist basePoint u ≤ max R 0
      · obtain ⟨v, -, hv⟩ := exists_tendsto_of_dist_le (u := P u) (o := p₀) (C := R') (𝒰 := 𝒰)
          (((himage u hu).and hf').mono fun n hn => by
            rw [hPd, hsymm]
            exact hn.2.1 _ hn.1)
        exact ⟨v, fun _ => hv⟩
      · exact ⟨p₀, fun h' => absurd h' hu⟩
    choose v hv using hlim
    refine ⟨fun a => T.proj (v (W a)), fun a b ha hb => ?_⟩
    have ha' : dist basePoint (W a) ≤ max R 0 := by rw [hWd]; exact ha.trans (le_max_left _ _)
    have hb' : dist basePoint (W b) ≤ max R 0 := by rw [hWd]; exact hb.trans (le_max_left _ _)
    have h₁ := ((T.continuous_manifoldDist_proj_proj).tendsto (v (W a), v (W b))).comp
      ((hv _ ha').prodMk_nhds (hv _ hb'))
    have h₂ := tendsto_manifoldDist_of_isLimitGroup S' T' hL
      (tendsto_const_nhds (x := W a)) (tendsto_const_nhds (x := W b))
    rw [hW, hW] at h₂
    refine tendsto_nhds_unique h₁ (h₂.congr_dist ?_)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hη'
    filter_upwards [hf', himage _ ha', himage _ hb'] with n hn hna hnb
    rw [Function.comp_apply, hdist, Real.dist_eq, abs_sub_comm]
    simp only [hP]
    exact hn.2.2 _ _ hna hnb
  · -- balls of the metric limit map into the limit of the groups
    set R' := max R 0 + 1 with hR'
    have hR'0 : 0 < R' := by positivity
    obtain ⟨η', f', hη', hf'⟩ := exists_near_maps h hR'0
    replace hf' := hf'.filter_mono h𝒰
    replace hη' := hη'.mono_left h𝒰
    have hpre : ∀ (b : Y) (n : ℕ), ∃ u : UpperHalfSpace, ∀ a, (S n).manifoldDist a (x n) ≤ R' →
        f' n a = b → ∃ a', (S n).manifoldDist a' (x n) ≤ R' ∧ f' n a' = b ∧
          (S n).proj ((g n)⁻¹ u) = a' ∧ dist basePoint u = (S n).manifoldDist (A m hm1 n) a' :=
      fun b n => by
        by_cases hh : ∃ a, (S n).manifoldDist a (x n) ≤ R' ∧ f' n a = b
        · obtain ⟨a, ha, hab⟩ := hh
          obtain ⟨u, hu, hd⟩ := hlift n a
          exact ⟨u, fun _ _ _ => ⟨a, ha, hab, hu, hd⟩⟩
        · exact ⟨basePoint, fun a ha hab => absurd ⟨a, ha, hab⟩ hh⟩
    choose P hP using hpre
    have hgood : ∀ b, T.manifoldDist (T.proj p₀) b ≤ R → ∀ᶠ n in 𝒰,
        (S n).manifoldDist ((S n).proj ((g n)⁻¹ (P b n))) (x n) ≤ R' ∧
          f' n ((S n).proj ((g n)⁻¹ (P b n))) = b ∧ dist basePoint (P b n) ≤ R' + 1 :=
        fun b hb => by
      filter_upwards [hf', hAx] with n hn hn'
      obtain ⟨a, ha, hab⟩ := hn.2.1 b (by rw [hsymm]; linarith [le_max_left R 0])
      obtain ⟨a', ha', hab', hu, hd⟩ := hP b n a ha hab
      refine ⟨hu ▸ ha', hu ▸ hab', ?_⟩
      rw [hd]
      linarith [htriS n (A m hm1 n) (x n) a', hsymmS n (x n) a', hn'.1]
    have hlim : ∀ b, ∃ v, T.manifoldDist (T.proj p₀) b ≤ R → Tendsto (P b) 𝒰 (𝓝 v) := fun b => by
      by_cases hb : T.manifoldDist (T.proj p₀) b ≤ R
      · obtain ⟨v, -, hv⟩ := exists_tendsto_of_dist_le (u := P b) (o := basePoint) (C := R' + 1)
          (𝒰 := 𝒰) ((hgood b hb).mono fun n hn => hn.2.2)
        exact ⟨v, fun _ => hv⟩
      · exact ⟨basePoint, fun h' => absurd h' hb⟩
    choose v hv using hlim
    refine ⟨fun b => T'.proj (v b), fun a b ha hb => ?_⟩
    refine tendsto_nhds_unique
      (tendsto_manifoldDist_of_isLimitGroup S' T' hL (hv a ha) (hv b hb)) ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hη'
    filter_upwards [hf', hgood a ha, hgood b hb] with n hn hna hnb
    rw [hdist, Real.dist_eq, abs_sub_comm]
    have h₁ := hn.2.2 _ _ hna.1 hnb.1
    rwa [hna.2.1, hnb.2.1] at h₁

end CompleteStructure

end Hyperbolic

end
