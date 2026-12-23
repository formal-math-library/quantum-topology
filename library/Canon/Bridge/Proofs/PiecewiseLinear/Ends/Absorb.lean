/-
A ball along a disc in the boundary of a polyhedron is absorbed by the polyhedron.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Collar
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Tent

/-!
# Absorbing a ball along a disc

A ball which meets a polyhedron in a disc lying in both boundaries is carried, with the polyhedron,
onto the polyhedron by a piecewise-affine bijection which moves the free side of the ball onto the
disc and fixes the rest of the boundary and the part outside a given neighbourhood of the disc.

## Main results

* `Canon.Ends.exists_absorb`: absorption.
* `Canon.Ends.IsPLCell.union_of_absorb`, `Canon.Ends.IsPLCell.of_union_absorb`: the polyhedron is
  a cell if and only if its union with the ball is one.
-/

noncomputable section

open Set Topology Function Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {m : ℕ} {W A A' R : Set E}

/-- A disc in the boundary is a neighbourhood, in the boundary, of each point off its rim. -/
theorem notMem_closure_boundary_sdiff (hA : IsPLCell m A R)
    (hAX : A ⊆ plBoundary (m + 2) K.space) {x : E} (hxA : x ∈ A) (hxR : x ∉ R) :
    x ∉ closure (plBoundary (m + 2) K.space \ A) := by
  obtain ⟨j, p, hj, hp, hpj, hjs, -⟩ := hA.exists_chart
  obtain ⟨-, U, f, hf, hxU, -⟩ := hAX hxA
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1
    (hj.isPiecewiseAffineOn.1.mono (Metric.ball_subset_closedBall.trans
      (plBall_eq_closedBall (m + 1)).ge)) U hf.isOpen
  let Ω := V ∩ Metric.ball (0 : Fin (m + 1) → ℝ) 1
  have hball : Metric.ball (0 : Fin (m + 1) → ℝ) 1 ⊆ plBall (m + 1) :=
    Metric.ball_subset_closedBall.trans (plBall_eq_closedBall (m + 1)).ge
  have hΩ : IsOpen Ω := hV.inter Metric.isOpen_ball
  have hmem : ∀ u ∈ Ω, j u ∈ A ∩ U := fun u hu ↦
    ⟨hj.bijOn.mapsTo (hball hu.2), (hVeq.superset hu).1⟩
  let t : E → Fin (m + 1) → ℝ := fun y ↦ Fin.tail (f y)
  have htc : ContinuousOn t (K.space ∩ U) :=
    continuousOn_pi.2 fun i ↦ (continuous_apply (Fin.succ i)).comp_continuousOn hf.continuousOn
  have ht : ∀ y ∈ plBoundary (m + 2) K.space ∩ U, ∀ y' ∈ plBoundary (m + 2) K.space ∩ U,
      t y = t y' → y = y' := fun y hy y' hy' h ↦ by
    refine hf.injOn ⟨hy.1.1, hy.2⟩ ⟨hy'.1.1, hy'.2⟩ ?_
    rw [← Fin.cons_self_tail (f y), ← Fin.cons_self_tail (f y'),
      (hf.mem_plBoundary_iff ⟨hy.1.1, hy.2⟩).1 hy.1,
      (hf.mem_plBoundary_iff ⟨hy'.1.1, hy'.2⟩).1 hy'.1]
    exact congrArg _ h
  have hopen : IsOpen ((t ∘ j) '' Ω) :=
    isOpen_image_of_continuousOn_injOn hΩ
      (htc.comp (hj.isPiecewiseAffineOn.1.mono (inter_subset_right.trans hball))
        fun u hu ↦ ⟨(hAX (hmem u hu).1).1, (hmem u hu).2⟩)
      fun u hu v hv h ↦ hj.bijOn.injOn (hball hu.2) (hball hv.2)
        (ht _ ⟨hAX (hmem u hu).1, (hmem u hu).2⟩ _ ⟨hAX (hmem v hv).1, (hmem v hv).2⟩ h)
  have hpx : p x ∈ Metric.ball (0 : Fin (m + 1) → ℝ) 1 := by
    have h1 := hp.bijOn.mapsTo hxA
    rw [plBall_eq_closedBall, Metric.mem_closedBall] at h1
    refine Metric.mem_ball.2 (h1.lt_of_ne fun h ↦ hxR ?_)
    rw [← hpj.2 hxA]
    exact hjs.bijOn.mapsTo (by rwa [plSphere_eq_sphere, Metric.mem_sphere])
  have hjpx : j (p x) = x := hpj.2 hxA
  have hxΩ : t x ∈ (t ∘ j) '' Ω := ⟨p x,
    ⟨(hVeq.subset ⟨by rw [mem_preimage, hjpx]; exact hxU, hpx⟩).1, hpx⟩, congrArg t hjpx⟩
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 htc _ hopen
  intro hcl
  obtain ⟨y, ⟨hyO, hyU⟩, hy, hyA⟩ := mem_closure_iff.1 hcl _ (hO.inter hf.isOpen)
    ⟨(hOeq.subset ⟨hxΩ, (hAX hxA).1, hxU⟩).1, hxU⟩
  obtain ⟨u, hu, hty⟩ := (hOeq.superset ⟨hyO, hy.1, hyU⟩).1
  exact hyA (ht y ⟨hy, hyU⟩ _ ⟨hAX (hmem u hu).1, (hmem u hu).2⟩ hty.symm ▸ (hmem u hu).1)

/-- A piecewise-affine function on a disc in the boundary, zero on the rim, extended by zero is a
height. -/
theorem isHeight_indicator (hA : IsPLCell m A R) (hAX : A ⊆ plBoundary (m + 2) K.space)
    {ρ : E → ℝ} (hρ : IsPiecewiseAffineOn ρ A) (hnonneg : ∀ x ∈ A, 0 ≤ ρ x)
    (hzero : ∀ x ∈ R, ρ x = 0) : IsHeight (m + 1) K.space A (A.indicator ρ) := by
  have hout : ∀ x ∈ closure (plBoundary (m + 2) K.space \ A), A.indicator ρ x = 0 := fun x hx ↦ by
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      exact hzero x (by_contra fun hxR ↦ notMem_closure_boundary_sdiff hA hAX hxA hxR hx)
    · exact indicator_of_notMem hxA _
  refine ⟨fun x ↦ indicator_nonneg hnonneg x, fun x hx ↦ indicator_of_notMem hx _, ?_⟩
  obtain ⟨S, hS, hSρ⟩ := hρ.exists_finite_selection hA.isCompact
  refine isPiecewiseAffineOn_of_selection (fun x hx ↦ ?_)
    (insert (ContinuousAffineMap.const ℝ E (0 : ℝ)) S) (hS.insert _) fun y _ ↦ ?_
  · have h : ContinuousWithinAt (A.indicator ρ)
        (A ∪ (plBoundary (m + 2) K.space \ A)) x := by
      refine ContinuousWithinAt.union ?_ ?_
      · by_cases hxA : x ∈ A
        · exact (hρ.1 x hxA).congr (fun y hy ↦ indicator_of_mem hy _) (indicator_of_mem hxA _)
        · exact continuousWithinAt_of_notMem_closure (hA.isCompact.isClosed.closure_eq.symm ▸ hxA)
      · by_cases hxO : x ∈ closure (plBoundary (m + 2) K.space \ A)
        · exact continuousWithinAt_const.congr
            (fun y hy ↦ indicator_of_notMem hy.2 _) (hout x hxO)
        · exact continuousWithinAt_of_notMem_closure hxO
    exact h.mono (by rw [union_sdiff_self]; exact subset_union_right)
  · by_cases hy : y ∈ A
    · obtain ⟨a, ha, hya⟩ := hSρ y hy
      exact ⟨a, mem_insert_of_mem _ ha, (indicator_of_mem hy _).trans hya⟩
    · exact ⟨_, mem_insert _ _, by simp [hy]⟩

/-- A piecewise-affine bijection from the union of a finite complex and a cell has a
piecewise-affine inverse. -/
theorem exists_symm_union {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hK : K.faces.Finite) (hW : IsPLCell m W R) {g : E → F} {T : Set F}
    (hg : IsPiecewiseAffineBijOn g (K.space ∪ W) T) :
    ∃ G, IsPiecewiseAffineBijOn G T (K.space ∪ W) ∧ InvOn G g (K.space ∪ W) T := by
  have hinv := hg.bijOn.invOn_invFunOn
  refine ⟨invFunOn g (K.space ∪ W), ⟨?_, hg.bijOn.symm hinv.symm⟩, hinv⟩
  set G := invFunOn g (K.space ∪ W)
  have hsp : K.space = ⋃ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) :=
    biUnion_eq_iUnion _ _
  have hX : IsCompact K.space :=
    hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ
  have := hK.to_subtype
  obtain ⟨j, p, hj, -, -, -, -⟩ := hW.exists_chart
  have hgX : IsPiecewiseAffineBijOn g K.space (g '' K.space) :=
    ⟨hg.isPiecewiseAffineOn.mono subset_union_left,
      (hg.bijOn.injOn.mono subset_union_left).bijOn_image⟩
  have hgW : IsPiecewiseAffineBijOn g W (g '' W) :=
    ⟨hg.isPiecewiseAffineOn.mono subset_union_right,
      (hg.bijOn.injOn.mono subset_union_right).bijOn_image⟩
  obtain ⟨G₁, hG₁, hi₁⟩ := exists_symm (fun s ↦ convex_convexHull ℝ _)
    (fun s : K.faces ↦ (s : Finset E).finite_toSet.isCompact_convexHull ℝ) hsp hgX
  obtain ⟨G₂, hG₂, hi₂⟩ := exists_symm (ι := Unit) (C := fun _ ↦ plBall (m + 1))
    (fun _ ↦ convex_plBall _) (fun _ ↦ isCompact_plBall _) (iUnion_const _).symm (hgW.comp hj)
  rw [← hg.bijOn.image_eq, image_union]
  refine IsPiecewiseAffineOn.union (hX.image_of_continuousOn hgX.isPiecewiseAffineOn.1).isClosed
    (hW.isCompact.image_of_continuousOn hgW.isPiecewiseAffineOn.1).isClosed
    (hG₁.isPiecewiseAffineOn.congr ?_)
    ((hj.isPiecewiseAffineOn.comp hG₂.isPiecewiseAffineOn hG₂.bijOn.mapsTo).congr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hi₁.1 hx, hinv.1 (.inl hx)]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hj.bijOn.surjOn hx
    rw [Function.comp_apply, show G₂ (g (j u)) = u from hi₂.1 hu, hinv.1 (.inr hx)]

/-- A ball whose boundary is two discs with common rim, the first of which is where it meets a
polyhedron and lies in the boundary of that, is absorbed: the second disc goes onto the first, and
the rest of the boundary, the rim and the part outside a given neighbourhood of the first disc
are fixed. -/
theorem exists_absorb (hK : K.faces.Finite) (hW : IsPLCell (m + 1) W (A ∪ A'))
    (hA : IsPLCell m A R) (hA' : IsPLCell m A' R) (hAA' : A ∩ A' = R)
    (hXW : K.space ∩ W = A) (hAX : A ⊆ plBoundary (m + 2) K.space)
    {N : Set E} (hN : IsOpen N) (hAN : A ⊆ N) :
    ∃ g G : E → E, IsPiecewiseAffineBijOn g (K.space ∪ W) K.space ∧
      IsPiecewiseAffineBijOn G K.space (K.space ∪ W) ∧ InvOn G g (K.space ∪ W) K.space ∧
      g '' A' = A ∧ (∀ x ∈ R, g x = x) ∧
      (∀ x ∈ plBoundary (m + 2) K.space \ A, g x = x) ∧ ∀ x ∈ K.space \ N, g x = x := by
  set X := K.space
  have hX : IsCompact X := hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨ε, hε, hpush⟩ := exists_collar_push hK hA.isCompact hAX hN hAN
  obtain ⟨j, p, hj, hp, hpj, hjs, hps⟩ := hA.exists_chart
  obtain ⟨hb, hbody, hbd⟩ := isBody_tent (d := m + 1) hε
  have hnorm : ∀ x ∈ A, ‖p x‖ ≤ 1 := fun x hx ↦ by
    simpa [plBall_eq_closedBall] using hp.bijOn.mapsTo hx
  have hrim : ∀ x ∈ A, (x ∈ R ↔ ‖p x‖ = 1) := fun x hx ↦ by
    refine ⟨fun h ↦ by simpa [plSphere_eq_sphere] using hps.bijOn.mapsTo h, fun h ↦ ?_⟩
    rw [← hpj.2 hx]
    exact hjs.bijOn.mapsTo (by simpa [plSphere_eq_sphere] using h)
  -- the height
  let ρ : E → ℝ := fun x ↦ ε * (1 - ‖p x‖)
  have hlift : ∀ s : Set (Fin (m + 1) → ℝ),
      IsPiecewiseAffineOn (fun u ↦ ε * (1 - ‖u‖)) s := fun s ↦ by
    obtain ⟨S, hS, hSu⟩ := exists_finite_selection_norm (m + 1)
    exact isPiecewiseAffineOn_const_mul ε <| isPiecewiseAffineOn_sub
      ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ (1 : ℝ)) s).congr
        fun _ _ ↦ rfl)
      (isPiecewiseAffineOn_of_selection continuous_norm.continuousOn S hS fun u _ ↦ hSu u)
  have hρ : IsPiecewiseAffineOn ρ A :=
    (hlift univ).comp hp.isPiecewiseAffineOn (mapsTo_univ _ _)
  have hρ0 : ∀ x ∈ A, 0 ≤ ρ x := fun x hx ↦ mul_nonneg hε.le (sub_nonneg.2 (hnorm x hx))
  have hρR : ∀ x ∈ R, ρ x = 0 := fun x hx ↦ by simp [ρ, (hrim x (hA.subset hx)).1 hx]
  let δ := A.indicator ρ
  have hδ : IsHeight (m + 1) X A δ := isHeight_indicator hA hAX hρ hρ0 hρR
  have hδε : ∀ x, δ x ≤ ε := fun x ↦ by
    refine indicator_apply_le' (fun _ ↦ ?_) (fun _ ↦ hε.le)
    exact mul_le_of_le_one_right hε.le (sub_le_self _ (norm_nonneg _))
  obtain ⟨P, hP, hPtop, hPfix⟩ := hpush δ hδ hδε
  -- the free disc projected to the first one
  obtain ⟨j', p', hj', hp', hpj', hjs', hps'⟩ := hA'.exists_chart
  obtain ⟨h0, h0'⟩ := zero_mem_plBall_sdiff m
  obtain ⟨q, hq, hqR, -⟩ := hA'.exists_extend hA (φ := id)
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, bijOn_id R⟩
    (hj'.bijOn.mapsTo h0) (fun h ↦ h0' (hpj'.1 h0 ▸ hps'.bijOn.mapsTo h))
    (hj.bijOn.mapsTo h0) (fun h ↦ h0' (hpj.1 h0 ▸ hps.bijOn.mapsTo h))
  -- the boundary of the ball carried to that of the pyramid
  let bot : E → (Fin (m + 1) → ℝ) × ℝ := fun x ↦ (p x, 0)
  let top : E → (Fin (m + 1) → ℝ) × ℝ := fun x ↦ (p (q x), ε * (1 - ‖p (q x)‖))
  let base : Set ((Fin (m + 1) → ℝ) × ℝ) := plBall (m + 1) ×ˢ {0}
  let roof : Set ((Fin (m + 1) → ℝ) × ℝ) :=
    (fun u ↦ (u, ε * (1 - ‖u‖))) '' plBall (m + 1)
  have hbot : IsPiecewiseAffineBijOn bot A base := by
    refine ⟨hp.isPiecewiseAffineOn.prodMk ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ E (0 : ℝ)) _).congr fun _ _ ↦ rfl),
      fun x hx ↦ ⟨hp.bijOn.mapsTo hx, rfl⟩,
      fun x hx y hy h ↦ hp.bijOn.injOn hx hy (congrArg Prod.fst h), ?_⟩
    rintro ⟨u, t⟩ ⟨hu, rfl : t = 0⟩
    exact ⟨j u, hj.bijOn.mapsTo hu, Prod.ext (hpj.1 hu) rfl⟩
  have htop : IsPiecewiseAffineBijOn top A' roof := by
    have hroof : IsPiecewiseAffineBijOn (fun u : Fin (m + 1) → ℝ ↦ (u, ε * (1 - ‖u‖)))
        (plBall (m + 1)) roof :=
      ⟨(isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _).prodMk (hlift _),
        InjOn.bijOn_image fun u _ v _ h ↦ congrArg Prod.fst h⟩
    exact hroof.comp (hp.comp hq)
  obtain ⟨φ, hφ, hφA, hφA'⟩ := hbot.exists_union hA.isCompact.isClosed hA'.isCompact.isClosed
    htop (fun x hx ↦ by
      have hxR : x ∈ R := hAA' ▸ hx
      simp [bot, top, hqR hxR, (hrim x hx.1).1 hxR]) (by
      rintro ⟨u, t⟩ ⟨⟨hu, rfl : t = 0⟩, v, hv, he⟩
      obtain ⟨rfl, hv0⟩ := Prod.mk.injEq _ _ _ _ ▸ he
      have h1 : ‖v‖ = 1 := by
        rcases mul_eq_zero.1 hv0 with h | h
        · exact absurd h hε.ne'
        · linarith
      have hvR : j v ∈ R := hjs.bijOn.mapsTo (by simpa [plSphere_eq_sphere] using h1)
      exact ⟨j v, hAA'.symm ▸ hvR, Prod.ext (hpj.1 hu) rfl⟩)
  have hbdry : base ∪ roof = bodyBoundary (tentFunctionals (m + 1) ε) := by
    rw [hbd]
    ext ⟨u, t⟩
    simp only [base, roof, plBall_eq_closedBall, mem_union, mem_prod, mem_singleton_iff,
      mem_image, Prod.mk.injEq, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro (⟨hu, rfl⟩ | ⟨v, hv, rfl, rfl⟩)
      · exact ⟨le_rfl, mul_nonneg hε.le (sub_nonneg.2 hu), .inl rfl⟩
      · exact ⟨mul_nonneg hε.le (sub_nonneg.2 hv), le_rfl, .inr rfl⟩
    · rintro ⟨h0, hle, h⟩
      have hu : ‖u‖ ≤ 1 := by nlinarith
      exact h.imp (fun h ↦ ⟨hu, h⟩) fun h ↦ ⟨u, hu, rfl, h.symm⟩
  rw [hbdry] at hφ
  obtain ⟨jW, pW, hjW, hpW, hpjW, hjsW, hpsW⟩ := hW.exists_chart
  obtain ⟨h0W, h0W'⟩ := zero_mem_plBall_sdiff (m + 1)
  obtain ⟨Φ, hΦ, hΦφ, -⟩ := hW.exists_extend_cone hφ (hjW.bijOn.mapsTo h0W)
    (fun h ↦ h0W' (hpjW.1 h0W ▸ hpsW.bijOn.mapsTo h)) _
    fun y hy z hz s hs t ht ↦ hb.ray_eq hy hz hs ht
  rw [hb.coneOver_boundary, hbody] at hΦ
  -- the pyramid over the disc
  let Q : Set (E × ℝ) := {z | z.1 ∈ A ∧ 0 ≤ z.2 ∧ z.2 ≤ ρ z.1}
  have hQ : IsPiecewiseAffineBijOn (fun z : (Fin (m + 1) → ℝ) × ℝ ↦ (j z.1, z.2))
      {z | 0 ≤ z.2 ∧ z.2 ≤ ε * (1 - ‖z.1‖)} Q := by
    have hmem : ∀ z : (Fin (m + 1) → ℝ) × ℝ, 0 ≤ z.2 → z.2 ≤ ε * (1 - ‖z.1‖) →
        z.1 ∈ plBall (m + 1) := fun z h0 h ↦ by
      rw [plBall_eq_closedBall, mem_closedBall_zero_iff]
      nlinarith
    refine ⟨(hj.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap _)
      fun z hz ↦ hmem z hz.1 hz.2).prodMk (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap _),
      fun z hz ↦ ⟨hj.bijOn.mapsTo (hmem z hz.1 hz.2), hz.1, ?_⟩, fun z hz w hw h ↦ ?_,
      fun z hz ↦ ⟨(p z.1, z.2), hz.2, Prod.ext (hpj.2 hz.1) rfl⟩⟩
    · simpa [ρ, hpj.1 (hmem z hz.1 hz.2)] using hz.2
    · obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      exact Prod.ext (hj.bijOn.injOn (hmem z hz.1 hz.2) (hmem w hw.1 hw.2) h₁) h₂
  let Ψ : E → E × ℝ := fun y ↦ (j (Φ y).1, (Φ y).2)
  have hΨ : IsPiecewiseAffineBijOn Ψ W Q := hQ.comp hΦ
  have hΨA : ∀ x ∈ A, Ψ x = (x, 0) := fun x hx ↦ by
    simp [Ψ, hΦφ (mem_union_left _ hx), hφA hx, bot, hpj.2 hx]
  have hΨA' : ∀ x ∈ A', Ψ x = (q x, δ (q x)) := fun x hx ↦ by
    have hqx := hq.bijOn.mapsTo hx
    simp [Ψ, hΦφ (mem_union_right _ hx), hφA' hx, top, hpj.2 hqx, δ, indicator_of_mem hqx, ρ]
  have hlow : IsPiecewiseAffineBijOn (fun x ↦ (x, (0 : ℝ))) X (X ×ˢ {0}) :=
    ⟨(isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).prodMk
      ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ)) _).congr
        fun _ _ ↦ rfl), fun x hx ↦ ⟨hx, rfl⟩, fun x _ y _ h ↦ congrArg Prod.fst h,
      fun z hz ↦ ⟨z.1, hz.1, Prod.ext rfl hz.2.symm⟩⟩
  obtain ⟨k, hk, hkX, hkW⟩ := hlow.exists_union hX.isClosed hW.isCompact.isClosed hΨ
    (fun x hx ↦ (hΨA x (hXW ▸ hx)).symm) (by
      rintro ⟨x, t⟩ ⟨⟨hx, rfl : t = 0⟩, hxA, -⟩
      exact ⟨x, hXW.symm ▸ hxA, rfl⟩)
  have hraised : X ×ˢ {0} ∪ Q = raised X δ := by
    ext ⟨x, t⟩
    simp only [raised, Q, mem_union, mem_prod, mem_singleton_iff, mem_ofPred_eq, δ]
    constructor
    · rintro (⟨hx, rfl⟩ | ⟨hx, ht⟩)
      · exact ⟨hx, le_rfl, hδ.nonneg x⟩
      · exact ⟨(hAX hx).1, ht.1, by rw [indicator_of_mem hx]; exact ht.2⟩
    · rintro ⟨hx, h0, ht⟩
      by_cases hxA : x ∈ A
      · exact .inr ⟨hxA, h0, indicator_of_mem hxA ρ ▸ ht⟩
      · exact .inl ⟨hx, le_antisymm (indicator_of_notMem hxA ρ ▸ ht) h0⟩
  rw [hraised] at hk
  obtain ⟨G, hG, hinv⟩ := exists_symm_union hK hW (hP.comp hk)
  have hgX : ∀ x ∈ X, (P ∘ k) x = P (x, 0) := fun x hx ↦ congrArg P (hkX hx)
  refine ⟨P ∘ k, G, hP.comp hk, hG, hinv, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h : ∀ x ∈ A', (P ∘ k) x = q x := fun x hx ↦ by
      rw [Function.comp_apply, hkW (hW.subset (mem_union_right _ hx)), hΨA' x hx,
        hPtop _ (hAX (hq.bijOn.mapsTo hx))]
    rw [EqOn.image_eq h, hq.bijOn.image_eq]
  · have hxA := hA.subset hx
    rw [hgX x (hAX hxA).1, ← show δ x = 0 from (indicator_of_mem hxA ρ).trans (hρR x hx),
      hPtop x (hAX hxA)]
  · rw [hgX x hx.1.1, ← hδ.eq_zero x hx.2, hPtop x hx.1]
  · rw [hgX x hx.1, hPfix x hx]

/-- A polyhedron which is a cell stays one after a ball is put on it along a disc of its
boundary. -/
theorem IsPLCell.union_of_absorb (hK : K.faces.Finite) (hW : IsPLCell (m + 1) W (A ∪ A'))
    (hA : IsPLCell m A R) (hA' : IsPLCell m A' R) (hAA' : A ∩ A' = R)
    (hXW : K.space ∩ W = A) {B : Set E} (hB : IsPLCell (m + 1) K.space B)
    (hBX : B ⊆ plBoundary (m + 2) K.space) (hAB : A ⊆ B) :
    IsPLCell (m + 1) (K.space ∪ W) (B \ A ∪ A') := by
  obtain ⟨g, G, hg, hG, hinv, hgA', -, hfix, -⟩ :=
    exists_absorb hK hW hA hA' hAA' hXW (hAB.trans hBX) isOpen_univ (subset_univ A)
  have h := hB.image hG
  have hsub : B \ A ∪ A' ⊆ K.space ∪ W := union_subset_union
    (sdiff_subset.trans hB.subset) (subset_union_right.trans hW.subset)
  have himg : g '' (B \ A ∪ A') = B := by
    rw [image_union, hgA', EqOn.image_eq (fun x hx ↦ hfix x ⟨hBX hx.1, hx.2⟩), image_id',
      sdiff_union_of_subset hAB]
  rwa [← himg, hinv.1.image_image' hsub] at h

/-- A polyhedron is a cell when its union with a ball along a disc of its boundary is one. -/
theorem IsPLCell.of_union_absorb (hK : K.faces.Finite) (hW : IsPLCell (m + 1) W (A ∪ A'))
    (hA : IsPLCell m A R) (hA' : IsPLCell m A' R) (hAA' : A ∩ A' = R)
    (hXW : K.space ∩ W = A) {B : Set E} (hBX : B ⊆ plBoundary (m + 2) K.space) (hAB : A ⊆ B)
    (h : IsPLCell (m + 1) (K.space ∪ W) (B \ A ∪ A')) : IsPLCell (m + 1) K.space B := by
  obtain ⟨g, G, hg, -, -, hgA', -, hfix, -⟩ :=
    exists_absorb hK hW hA hA' hAA' hXW (hAB.trans hBX) isOpen_univ (subset_univ A)
  have h := h.image hg
  rwa [image_union, hgA', EqOn.image_eq (fun x hx ↦ hfix x ⟨hBX hx.1, hx.2⟩), image_id',
    sdiff_union_of_subset hAB] at h

end Canon.Ends
