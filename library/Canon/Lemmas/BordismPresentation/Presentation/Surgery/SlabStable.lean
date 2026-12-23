/-
Stability of the pieces of slabs and of bump systems in families.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Family
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabBelt
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabExists
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperUnique
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Value
import Canon.Lemmas.Manifold.CriticalValueBumps

/-!
# Slabs and bumps in families

The upper circle of a critical point of index one is an upper circle of the moving point for
every nearby member of a family, so the piece of a slab is also the piece of the nearby slabs.
A system of bumps serves all nearby members and moves their critical values by its coefficients.

## Main results

* `BordismPresentation.Surgery.IsUpperCircle.eventually`: upper circles in a family.
* `BordismPresentation.Surgery.IsSlabPiece.eventually`: pieces in a family.
* `BordismPresentation.IsMorseFunctionOn.eventually_criticalPoints_eq_empty`: slabs without
  critical points in a family.
* `BordismPresentation.IsMorseFunctionOn.exists_isBumpSystem`: bump systems exist.
* `BordismPresentation.Surgery.IsBumpSystem.exists_family`: bump systems in a family.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric BordismB

noncomputable section

namespace BordismPresentation.Surgery

section Circles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : P → M → ℝ} {a : P} {p : M}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [ChartedSpace H M] [IsManifold I ∞ M] [NormedSpace ℝ P] in
/-- Circles above a moving level near `a` stay above it. -/
theorem eventually_forall_lt_apply {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (hKc : Continuous fun q : P × M => K q.1 q.2) {c : P → M} (hc : ContinuousAt c a)
    {F : P × Y → M} (hF : ∀ y, ContinuousAt F (a, y))
    (hlt : ∀ y, K a (c a) < K a (F (a, y))) :
    ∀ᶠ q : P × P in 𝓝 (a, a), ∀ y, K q.1 (c q.1) < K q.1 (F (q.2, y)) := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (q : P × P) (y : Y) => K q.1 (c q.1) < K q.1 (F (q.2, y)))
    (x₀ := (a, a)) fun y (_ : y ∈ univ) => ?_
  · exact h.mono fun q hq y => hq y (mem_univ y)
  have ha : ContinuousAt (fun z : (P × P) × Y => z.1.1) ((a, a), y) := continuousAt_fst.fst
  have he : ContinuousAt (fun z : (P × P) × Y => (z.1.2, z.2)) ((a, a), y) :=
    continuousAt_fst.snd.prodMk continuousAt_snd
  have hFc : ContinuousAt (fun z : (P × P) × Y => F (z.1.2, z.2)) ((a, a), y) :=
    ContinuousAt.comp (g := F) (hF y) he
  have hcc : ContinuousAt (fun z : (P × P) × Y => c z.1.1) ((a, a), y) :=
    ContinuousAt.comp (g := c) hc ha
  have h1 : ContinuousAt (fun z : (P × P) × Y => K z.1.1 (c z.1.1)) ((a, a), y) :=
    ContinuousAt.comp (g := fun q : P × M => K q.1 q.2) hKc.continuousAt (ha.prodMk hcc)
  have h2 : ContinuousAt (fun z : (P × P) × Y => K z.1.1 (F (z.1.2, z.2))) ((a, a), y) :=
    ContinuousAt.comp (g := fun q : P × M => K q.1 q.2) hKc.continuousAt (ha.prodMk hFc)
  exact h1.eventually_lt h2 (hlt y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Circles which are the same above the moving level of one member stay so, and the circle moved
continuously with the parameter stays the same as them. -/
theorem eventually_sameCircleOn (hKc : Continuous fun q : P × M => K q.1 q.2) {c : P → M}
    (hc : ContinuousAt c a) {T : Set P} (hT : T ∈ 𝓝 a) {F : P × Circle → M}
    (hF : ContinuousOn F (T ×ˢ univ)) {σ τ : C(Circle, M)} (hτ : ∀ u, τ u = F (a, u))
    (h : SameCircleOn {x | K a (c a) < K a x} σ τ) :
    ∀ᶠ b in 𝓝 a, ∃ m : C(Circle, M), (∀ u, m u = F (b, u)) ∧
      SameCircleOn {x | K b (c b) < K b x} σ m := by
  obtain ⟨S, hS, hSlt, hSs⟩ := h.exists_compact
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hTa : a ∈ T := mem_of_mem_nhds hT
  have hpair := eventually_forall_lt_apply hKc hc (F := F)
    (fun u => hF.continuousAt (prod_mem_nhds hT univ_mem))
    fun u => hτ u ▸ hSlt (hSs.mem_right u)
  have hfix := (eventually_forall_lt_apply hKc hc (F := fun q : P × S => (q.2 : M))
    (fun x => (continuous_subtype_val.comp continuous_snd).continuousAt)
    fun x => hSlt x.2).filter_mono (le_of_eq nhds_prod_eq.symm)
  rw [nhds_prod_eq] at hpair
  obtain ⟨B, hB, B', hB', hBB⟩ := Filter.mem_prod_iff.1 hpair
  obtain ⟨C, hC, C', hC', hCC⟩ := Filter.mem_prod_iff.1 hfix
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hB' hT)
  filter_upwards [hB, hC, ball_mem_nhds a hρ] with b hbB hbC hbρ
  have hseg : ∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ B' ∩ T := fun t =>
    hball (convex_ball a ρ (mem_ball_self hρ) hbρ (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))
  let G : C(unitInterval × Circle, M) :=
    ⟨fun q => F ((1 - (q.1 : ℝ)) • a + (q.1 : ℝ) • b, q.2),
      hF.comp_continuous (by fun_prop) fun q => ⟨(hseg q.1).2, mem_univ _⟩⟩
  refine ⟨G.comp ⟨fun u => (1, u), continuous_const.prodMk continuous_id⟩,
    fun u => by simp [G], ?_⟩
  refine (hSs.mono fun x hx => ?_).trans (SameCircleOn.of_homotopy G
    (fun q => hBB (mk_mem_prod hbB (hseg q.1).1) q.2) (fun u => by simp [G, hτ u]) fun u => rfl)
  exact hCC (mk_mem_prod hbC (mem_of_mem_nhds hC')) ⟨x, hx⟩

/-- **Upper circles in a family**: an upper circle at a critical point of index one is an upper
circle at the moving critical point of every nearby member. -/
theorem IsUpperCircle.eventually (hdim : Module.finrank ℝ E = 3)
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2)
    {c : P → M} (hca : c a = p) (hc : ∀ᶠ b in 𝓝 a, ContinuousAt c b) (hpi : I.IsInteriorPoint p)
    (hcrit : ∀ᶠ b in 𝓝 a, Manifold.IsCriticalPoint I (K b) (c b))
    (hi : HasIndexAt I (K a) p 1 2) {σ : C(Circle, M)} (hσ : IsUpperCircle I (K a) p σ) :
    ∀ᶠ b in 𝓝 a, IsUpperCircle I (K b) (c b) σ := by
  subst hca
  obtain ⟨δ, hδ, hev⟩ := hσ
  obtain ⟨Δ, -, -, T, hT, r, hr, κ, hκ, hcont, hup, hgrow⟩ :=
    exists_upDisc_family hK rfl hc hpi hcrit hδ
  obtain ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, ha₁, ha₂, haa⟩, ⟨b₁, hb₁, hbσ⟩, hr₂⟩ :=
    ((eventually_sameCircleOn_upDiscs hdim (contMDiff_member hK a) hpi hcrit.self_of_nhds
      hi hδ (hup a (mem_of_mem_nhds hT)).1).and (hev.prod_mk (Ioo_mem_nhdsGT hr))).exists
  obtain rfl : b₁ = a₁ := ContinuousMap.ext fun u => (hb₁ u).trans (ha₁ u).symm
  have hnorm : ∀ {s : ℝ}, 0 ≤ s → ∀ u,
      ‖s • (discBoundary u : EuclideanSpace ℝ (Fin 2))‖ = s := fun hs u => by
    rw [norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hs]
  let F : P × Circle → M := fun q =>
    Δ q.1 (r₂ • (discBoundary q.2 : EuclideanSpace ℝ (Fin 2)))
  have hF : ContinuousOn F (T ×ˢ univ) := by
    refine hcont.comp (f := fun q : P × Circle =>
      (q.1, r₂ • (discBoundary q.2 : EuclideanSpace ℝ (Fin 2))))
      (continuous_fst.prodMk ((continuous_subtype_val.comp
        (continuous_discBoundary.comp continuous_snd)).const_smul r₂)).continuousOn
      fun q hq => ⟨hq.1, mem_closedBall_zero_iff.2 ((hnorm hr₂.1.le q.2).trans_le hr₂.2.le)⟩
  filter_upwards [eventually_sameCircleOn hK.continuous hc.self_of_nhds hT hF ha₂
    (hbσ.symm.trans haa), hT] with b ⟨m, hm, hσm⟩ hbT
  refine ⟨Δ b, (hup b hbT).1, ?_⟩
  have hcb : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, v ≠ 0 →
      Δ b v ∈ {x | K b (c b) < K b x} := fun v hv hne => by
    have h := hgrow b hbT v hv
    have : 0 < κ * ‖v‖ ^ 2 := mul_pos hκ (pow_pos (norm_pos_iff.2 hne) 2)
    show K b (c b) < K b (Δ b v)
    linarith
  have hcont' : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂, ContinuousAt (Δ b) v :=
    fun v hv => (hcont.comp (f := fun w : EuclideanSpace ℝ (Fin 2) => (b, w))
      (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hbT, hw⟩).continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds (closedBall_subset_ball hr₂.2 hv))
          ball_subset_closedBall)
  filter_upwards [Ioo_mem_nhdsGT hr₂.1] with s hs
  refine ⟨⟨fun u => Δ b (s • (discBoundary u : EuclideanSpace ℝ (Fin 2))),
    hcont.comp_continuous (continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_discBoundary).const_smul s)) fun u =>
      ⟨hbT, mem_closedBall_zero_iff.2
        ((hnorm hs.1.le u).trans_le (hs.2.le.trans hr₂.2.le))⟩⟩, fun u => rfl,
    SameCircleOn.trans ?_ hσm.symm⟩
  exact sameCircleOn_of_radial (R := r₂) hcont'
    (fun v hv => hcb v (closedBall_subset_closedBall hr₂.2.le hv))
    ⟨hs.1, hs.2.le⟩ ⟨hr₂.1, le_rfl⟩ (fun u => rfl) fun u => hm u

end Circles

section Slabs

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {K : P → W.carrier → ℝ} {e₀ : P} {a b : ℝ}

/-- **The piece of a slab stays**: nearby members of a family adapted to common collars have one
critical point and the same piece. -/
theorem IsSlabPiece.eventually {x : L ⟶ M} {P₀ : Piece x} {p : W.carrier}
    (hP : IsSlabPiece W (K e₀) p P₀)
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : P × W.carrier => K q.1 q.2)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ e in 𝓝 e₀,
      (∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < ε →
        K e (W.inCollar q) = a + q.1.1 0) ∧
      ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
        K e (W.outCollar q) = b - q.1.1 0)
    (h : IsMorseFunctionOn W (K e₀) a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K e₀) x} = {p}) :
    ∀ᶠ e in 𝓝 e₀, IsMorseFunctionOn W (K e) a b ∧ ∃ q,
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K e) x} = {q} ∧ IsSlabPiece W (K e) q P₀ := by
  obtain ⟨S, c, hS, hc, hev⟩ := h.exists_criticalPoints_family hK hcol
  have hp : p ∈ S := (hS p).2 (hC.ge (mem_singleton p))
  have hS1 : ∀ s ∈ S, s = p := fun s hs => hC.le ((hS s).1 hs)
  have hpi : (𝓡∂ (2 + 1)).IsInteriorPoint p := h.isInteriorPoint (hC.ge (mem_singleton p))
  have hcr : ∀ᶠ e in 𝓝 e₀, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K e) (c p e) :=
    hev.mono fun e he => (he.2.1 _).2 ⟨p, hp, rfl⟩
  obtain ⟨hcp, hcc⟩ := hc p hp
  have hnegK : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
      fun q : P × W.carrier => (fun e x => -K e x) q.1 q.2 := hK.neg
  have hnegcr : ∀ᶠ e in 𝓝 e₀,
      Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => -K e x) (c p e) :=
    hcr.mono fun e he => by simpa using (Manifold.isCriticalPoint_const_sub_iff 0).2 he
  have hout : ∀ᶠ e in 𝓝 e₀, ∀ γ ∈ P₀.outCircle,
      IsUpperCircle (𝓡∂ (2 + 1)) (K e) (c p e) (W.outEnd.comp γ) := by
    rcases P₀ with _ | ⟨γ, hb⟩ | _ | _
    case one =>
      filter_upwards [(hP.outCircle γ rfl).eventually finrank_euclideanSpace_fin hK hcp hcc hpi
        hcr hP.hasIndexAt] with e he γ' hγ'
      obtain rfl : γ = γ' := by simpa [Piece.outCircle] using hγ'
      exact he
    all_goals exact Eventually.of_forall fun e γ' hγ' => by simp [Piece.outCircle] at hγ'
  have hin : ∀ᶠ e in 𝓝 e₀, ∀ γ ∈ P₀.inCircle,
      IsUpperCircle (𝓡∂ (2 + 1)) (fun x => -K e x) (c p e) (W.inEnd.comp γ) := by
    rcases P₀ with _ | _ | ⟨γ, hb⟩ | _
    case two =>
      have hi : HasIndexAt (𝓡∂ (2 + 1)) (fun x => -K e₀ x) p 1 2 := by
        simpa [Piece.index] using hP.hasIndexAt.const_sub 0
      filter_upwards [(hP.inCircle γ rfl).eventually (K := fun e x => -K e x)
        finrank_euclideanSpace_fin hnegK hcp hcc hpi hnegcr hi] with e he γ' hγ'
      obtain rfl : γ = γ' := by simpa [Piece.inCircle] using hγ'
      exact he
    all_goals exact Eventually.of_forall fun e γ' hγ' => by simp [Piece.inCircle] at hγ'
  filter_upwards [hev, eventually_hasIndexAt hK hcp hcc hpi hcr hP.hasIndexAt, hout, hin]
    with e he hei heo hen
  refine ⟨he.1, c p e, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩, hP.eq_mk, hei, hen, heo⟩
  · obtain ⟨s, hs, rfl⟩ := (he.2.1 y).1 hy
    rw [hS1 s hs, mem_singleton_iff]
  · rw [mem_singleton_iff] at hy
    exact (he.2.1 y).2 ⟨p, hp, hy.symm⟩

end Slabs

end BordismPresentation.Surgery

namespace BordismPresentation

open Surgery

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {K : P → W.carrier → ℝ} {e₀ : P} {f : W.carrier → ℝ} {a b : ℝ}

/-- Members of a family near one without critical points have none. -/
theorem IsMorseFunctionOn.eventually_criticalPoints_eq_empty
    (h : IsMorseFunctionOn W (K e₀) a b)
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : P × W.carrier => K q.1 q.2)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ e in 𝓝 e₀,
      (∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < ε →
        K e (W.inCollar q) = a + q.1.1 0) ∧
      ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
        K e (W.outCollar q) = b - q.1.1 0)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K e₀) x} = ∅) :
    ∀ᶠ e in 𝓝 e₀, IsMorseFunctionOn W (K e) a b ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K e) x} = ∅ := by
  obtain ⟨S, c, hS, -, hev⟩ := h.exists_criticalPoints_family hK hcol
  filter_upwards [hev] with e he
  refine ⟨he.1, eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
  obtain ⟨p, hp, -⟩ := (he.2.1 x).1 hx
  exact eq_empty_iff_forall_notMem.1 hC p ((hS p).1 hp)

/-- **Bump systems exist**, with disjoint supports in given neighbourhoods of the points. -/
theorem IsMorseFunctionOn.exists_isBumpSystem (h : IsMorseFunctionOn W f a b)
    {V : W.carrier → Set W.carrier}
    (hV : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x → V x ∈ 𝓝 x) :
    ∃ (n : ℕ) (c : Fin n → W.carrier) (φ : Fin n → W.carrier → ℝ),
      IsBumpSystem W f c φ ∧ (∀ i, tsupport (φ i) ⊆ V (c i)) ∧
      (∀ i x, φ i x ∈ Icc (0 : ℝ) 1) ∧
      Pairwise fun i j => Disjoint (tsupport (φ i)) (tsupport (φ j)) := by
  classical
  set S := h.finite_criticalPoints.toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x := fun x =>
    h.finite_criticalPoints.mem_toFinset
  obtain ⟨φ, ε, hε, hφ, hdis⟩ := exists_bumps S (fun p hp => h.isInteriorPoint ((hS p).1 hp))
    fun p hp => hV p ((hS p).1 hp)
  let c : Fin S.card → W.carrier := fun i => (S.equivFin.symm i : W.carrier)
  have hc : Function.Injective c := Subtype.val_injective.comp S.equivFin.symm.injective
  have hd : Pairwise fun i j => Disjoint (tsupport (φ (c i))) (tsupport (φ (c j))) :=
    fun i j hij => hdis (S.equivFin.symm i).2 (S.equivFin.symm j).2 (hc.ne hij)
  have hφ' : ∀ i, _ := fun i => hφ (c i) (S.equivFin.symm i).2
  refine ⟨S.card, c, fun i => φ (c i),
    ⟨hc, ?_, fun i => (hφ' i).1, fun i => (hφ' i).2.1, fun i j hij => ?_, ε, hε, fun i => ?_⟩,
    fun i => (hφ' i).2.2.1, fun i x => (hφ' i).2.2.2.1 x, hd⟩
  · ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (hS _).1 (S.equivFin.symm i).2,
      fun hx => ⟨S.equivFin ⟨x, (hS x).2 hx⟩, by simp [c]⟩⟩
  · have hj : c j ∈ tsupport (φ (c j)) :=
      subset_closure (by simp [Function.mem_support, (hφ' j).2.1.self_of_nhds])
    exact notMem_tsupport_iff_eventuallyEq.1 fun hi => Set.disjoint_left.1 (hd hij) hi hj
  · exact ⟨fun q hq => (hφ' i).2.2.2.2 _ (Or.inl ⟨q, hq, rfl⟩),
      fun q hq => (hφ' i).2.2.2.2 _ (Or.inr ⟨q, hq, rfl⟩)⟩

/-- **Bump systems in a family**: one system of bumps serves the nearby members, and adding small
multiples of the bumps moves the critical values and nothing else. -/
theorem Surgery.IsBumpSystem.exists_family {n : ℕ} {c₀ : Fin n → W.carrier}
    {φ : Fin n → W.carrier → ℝ} (hB : IsBumpSystem W (K e₀) c₀ φ)
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : P × W.carrier => K q.1 q.2)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ e in 𝓝 e₀,
      (∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < ε →
        K e (W.inCollar q) = a + q.1.1 0) ∧
      ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
        K e (W.outCollar q) = b - q.1.1 0)
    (h : IsMorseFunctionOn W (K e₀) a b) :
    ∃ c : P → Fin n → W.carrier, c e₀ = c₀ ∧ (∀ᶠ e in 𝓝 e₀, ContinuousAt c e) ∧
      ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (e₀, 0),
        IsMorseFunctionOn W (K q.1) a b ∧ IsBumpSystem W (K q.1) (c q.1) φ ∧
        IsMorseFunctionOn W (fun x => K q.1 x + ∑ i, q.2 i * φ i x) a b ∧
        IsBumpSystem W (fun x => K q.1 x + ∑ i, q.2 i * φ i x) (c q.1) φ ∧
        ∀ i, K q.1 (c q.1 i) + ∑ j, q.2 j * φ j (c q.1 i) = K q.1 (c q.1 i) + q.2 i := by
  classical
  obtain ⟨ε, hε, hεev⟩ := hcol
  obtain ⟨ε', hε', hφc⟩ := hB.collar
  set K' : P × (Fin n → ℝ) → W.carrier → ℝ := fun q x => K q.1 x + ∑ i, q.2 i * φ i x
  have hK's : ContMDiff (𝓘(ℝ, P × (Fin n → ℝ)).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
      fun z : (P × (Fin n → ℝ)) × W.carrier => K' z.1 z.2 := by
    refine ContMDiff.add (hK.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)) (ContMDiff.sum fun i _ => ?_)
    exact ((((contDiff_apply ℝ ℝ i).comp contDiff_snd).contMDiff).comp contMDiff_fst).mul
      ((hB.contMDiff i).comp contMDiff_snd)
  have hK'0 : K' (e₀, 0) = K e₀ := funext fun x => by simp [K']
  have hK'col : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in 𝓝 ((e₀, 0) : P × (Fin n → ℝ)),
      (∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        K' q (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        K' q (W.outCollar p) = b - p.1.1 0 := by
    refine ⟨min ε ε', lt_min hε hε', (continuousAt_fst.eventually hεev).mono fun q hq => ?_⟩
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [K', (hφc _).1 p (hp.trans_le (min_le_right _ _)), mul_zero,
        Finset.sum_const_zero, add_zero]
      exact hq.1 p (hp.trans_le (min_le_left _ _))
    · simp only [K', (hφc _).2 p (hp.trans_le (min_le_right _ _)), mul_zero,
        Finset.sum_const_zero, add_zero]
      exact hq.2 p (hp.trans_le (min_le_left _ _))
  obtain ⟨S, c', hS, hc', hev⟩ :=
    (hK'0.symm ▸ h : IsMorseFunctionOn W (K' (e₀, 0)) a b).exists_criticalPoints_family hK's
      hK'col
  have hSc : ∀ i, c₀ i ∈ S := fun i => (hS _).2 (by
    rw [hK'0]
    exact hB.range_eq.le (mem_range_self i))
  have hScard : S.card ≤ n := by
    have hsub : (S : Set W.carrier) ⊆ range c₀ := fun x hx => by
      rw [hB.range_eq, ← hK'0]
      exact (hS x).1 hx
    calc S.card = (S : Set W.carrier).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ (range c₀).ncard := Set.ncard_le_ncard hsub (finite_range c₀)
      _ ≤ n := by
        rw [← image_univ]
        exact (Set.ncard_image_le (toFinite _)).trans (by simp)
  let c : P → Fin n → W.carrier := fun e i => c' (c₀ i) (e, 0)
  have hi0 : Tendsto (fun e : P => (e, (0 : Fin n → ℝ))) (𝓝 e₀) (𝓝 (e₀, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  have hcc : ∀ᶠ e in 𝓝 e₀, ContinuousAt c e := by
    filter_upwards [eventually_all.2 fun i => hi0.eventually (hc' _ (hSc i)).2] with e he
    exact continuousAt_pi.2 fun i =>
      (he i).comp (f := fun e : P => (e, (0 : Fin n → ℝ)))
        (continuousAt_id.prodMk continuousAt_const)
  have hc0 : c e₀ = c₀ := funext fun i => (hc' _ (hSc i)).1
  refine ⟨c, hc0, hcc, ?_⟩
  -- the bumps are constant near the moving points
  have hloc : ∀ i, ∀ᶠ e in 𝓝 e₀, φ i =ᶠ[𝓝 (c e i)] (fun _ => 1) ∧
      ∀ j, j ≠ i → φ j =ᶠ[𝓝 (c e i)] fun _ => 0 := fun i => by
    have hci : Tendsto (fun e => c e i) (𝓝 e₀) (𝓝 (c₀ i)) :=
      hc0 ▸ ((continuousAt_apply i (c e₀)).comp hcc.self_of_nhds).tendsto
    have h1 : ∀ᶠ y in 𝓝 (c₀ i), φ i =ᶠ[𝓝 y] fun _ => 1 :=
      (hB.eventuallyEq_one i).eventually_nhds
    have h2 : ∀ᶠ y in 𝓝 (c₀ i), ∀ j, j ≠ i → φ j =ᶠ[𝓝 y] fun _ => 0 :=
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hji =>
        (hB.eventuallyEq_zero j i hji).eventually_nhds
    exact hci.eventually (h1.and h2)
  have hfst : Tendsto (fun q : P × (Fin n → ℝ) => (q.1, (0 : Fin n → ℝ))) (𝓝 (e₀, 0))
      (𝓝 (e₀, 0)) := hi0.comp continuousAt_fst
  filter_upwards [hev, hfst.eventually hev, continuousAt_fst.eventually (eventually_all.2 hloc)]
    with q hq hq0 hql
  have hK'q : K' (q.1, 0) = K q.1 := funext fun x => by simp [K']
  rw [hK'q] at hq0
  have hinj : Function.Injective (c q.1) := fun i j hij =>
    hB.injective (hq0.2.2 (hSc i) (hSc j) hij)
  have hmem : ∀ i, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K q.1) (c q.1 i) := fun i =>
    (hq0.2.1 _).2 ⟨_, hSc i, rfl⟩
  have hrange : range (c q.1) = {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K q.1) x} := by
    refine Subset.antisymm (range_subset_iff.2 hmem) fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := (hq0.2.1 x).1 hx
    obtain ⟨i, rfl⟩ := hB.range_eq.ge
      (show Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K e₀) p from hK'0 ▸ (hS p).1 hp)
    exact mem_range_self i
  have hsum : ∀ i, (fun x => K q.1 x + ∑ j, q.2 j * φ j x) =ᶠ[𝓝 (c q.1 i)]
      fun x => K q.1 x + q.2 i := fun i => by
    filter_upwards [(hql i).1, eventually_all.2 fun j => eventually_imp_distrib_left.2
      ((hql i).2 j)] with x hx hx'
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hx' j hj]) (by simp), hx, mul_one]
  have hrange' : range (c q.1) =
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => K q.1 x + ∑ j, q.2 j * φ j x) x} := by
    have hsub : range (c q.1) ⊆
        {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K' q) x} := range_subset_iff.2 fun i =>
      (Manifold.isCriticalPoint_congr_add_const (hsum i)).2 (hmem i)
    have hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K' q) x} =
        (fun p => c' p q) '' (S : Set W.carrier) := Set.ext fun x => by
      simp [hq.2.1 x]
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (hC ▸ S.finite_toSet.image _)
    rw [hC, Set.ncard_range_of_injective hinj, Nat.card_fin]
    exact ((Set.ncard_image_le S.finite_toSet).trans_eq (Set.ncard_coe_finset S)).trans hScard
  refine ⟨hq0.1, ⟨hinj, hrange, hB.contMDiff, fun i => (hql i).1,
    fun i j hij => (hql j).2 i hij, ε', hε', hφc⟩, hq.1,
    ⟨hinj, hrange', hB.contMDiff, fun i => (hql i).1, fun i j hij => (hql j).2 i hij,
      ε', hε', hφc⟩, fun i => ?_⟩
  exact (hsum i).self_of_nhds

end BordismPresentation
