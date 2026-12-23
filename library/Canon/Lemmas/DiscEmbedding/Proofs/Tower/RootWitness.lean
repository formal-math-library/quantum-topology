/-
Witnesses of the storeys on the sockets of the first stages.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.SheetCaps
import Canon.Lemmas.DiscEmbedding.Tower.Hung
import Canon.Lemmas.DiscEmbedding.Tower.RootComponents

/-!
# Witnessed storeys on the sockets

Let two storeys stand on the circles over a closed set, the second off the first, negligible
together, with the double point loops of their caps dying off both bodies, and let every such
storey have rounds with the same body that are negligible.  Then a round of the first, built off
the second, and one of the second, built off the first round, fall into storeys on the single
circles, each with a compact witness: shrunk caps, filled corners and the storeys on the circles of
the corners.  The double point loops die in open sets holding the witness, storeys and witnesses of
different circles meet only in the closed set, and all of them together are negligible.

## Main results

* `DiscEmbedding.Round.exists_witnesses`: the witnesses in a round.
* `DiscEmbedding.exists_witnessedStoreys`: the storeys on the circles with their witnesses.
-/

open Set Function Metric Module
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **A shrunk disc is enough**: when the rim misses the open disc and the filled corner, the
double point loop dies where that of the corner does, in sets holding a smaller closed disc and the
filled corner. -/
theorem PlumbedDiscs.CornerPlan.exists_radius_homotopic_refl [T2Space M] {ι : Type*}
    {D : PlumbedDiscs J M ι} (P : D.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ D.pairs)
    (hoff : ∀ x : ℂ, ‖x‖ = 1 → D.toFun pq.1.1 (x, 0) ∉
      (fun x : ℂ => D.toFun pq.1.1 (x, 0)) '' ball 0 1 ∪ P.fin pq) :
    ∃ r < (1 : ℝ), ∀ W : Set M,
      (fun x : ℂ => D.toFun pq.1.1 (x, 0)) '' closedBall 0 r ⊆ W → P.fin pq ⊆ W →
      (∀ (x : ↥W) (γ : Path x x),
        (∀ t : I, (γ t : M) = P.loop pq (((t : ℝ) : ℂ), 0)) → γ.Homotopic (Path.refl x)) →
      ∀ (x : ↥W) (γ : Path x x),
        (∀ t : I, (γ t : M) = D.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) →
        γ.Homotopic (Path.refl x) := by
  set f : ℂ → M := fun x => D.toFun pq.1.1 (x, 0) with hf
  obtain ⟨α, β, hα, hβ, ⟨H⟩⟩ := P.exists_homotopic_doubleLoop h (S := f '' ball 0 1 ∪ P.fin pq)
    (fun x hx => Or.inl (mem_image_of_mem _ (mem_ball_zero_iff.2 hx))) subset_union_right
  have hfc : ContinuousOn f (closedBall 0 1) := (D.contMDiffOn pq.1.1).continuousOn.comp
    (by fun_prop) fun x hx =>
      ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D.radius_pos⟩
  have hK : IsCompact (range fun q => (H q : M)) :=
    isCompact_range (continuous_subtype_val.comp H.continuous)
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball
    (hfc.preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed)
    (r := 1) (fun x hx => mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx.1).lt_of_ne
      fun e => hoff x e (by
        obtain ⟨q, hq⟩ := hx.2
        have h2 := (H q).2
        rwa [show (H q : M) = f x from hq] at h2)))
  refine ⟨r, hr, fun W hdisc hfin hcorner x γ hγ => ?_⟩
  have hW : ∀ q, (H q : M) ∈ W := fun q => by
    rcases (H q).2 with ⟨x, hx, he⟩ | hq
    · exact he ▸ hdisc (mem_image_of_mem f (ball_subset_closedBall
        (hsub ⟨ball_subset_closedBall hx, q, he.symm⟩)))
    · exact hfin hq
  let H' : C(I × Circle, ↥W) :=
    ⟨fun q => ⟨H q, hW q⟩, (continuous_subtype_val.comp H.continuous).subtype_mk _⟩
  refine P.homotopic_refl_of_homotopic (α := H'.comp ((ContinuousMap.const _ 0).prodMk (.id _)))
    (β := H'.comp ((ContinuousMap.const _ 1).prodMk (.id _))) (fun s => ?_) (fun t => ?_)
    ⟨⟨H', fun _ => rfl, fun _ => rfl⟩⟩ hcorner γ hγ
  · exact (congrArg Subtype.val (H.apply_zero _)).trans (hα s)
  · exact (congrArg Subtype.val (H.apply_one _)).trans (hβ t)

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **The witnesses in a round**, sorted by closed sets which cover the lower storey and meet one
another only under it. -/
theorem Round.exists_witnesses [LocallyPathConnectedSpace M] {X : Set M} {κ : Type}
    {C : κ → ℂ × ℂ → M} {n m : ℕ} (R : Round J X C n m)
    (hC : ∀ k, IsTube J circlePeriods (C k)) {τ : Type*} [Finite τ] {S : τ → Set M}
    (hS : ∀ c, IsClosed (S c)) (hcov : R.body ⊆ ⋃ c, S c)
    (hsep : ∀ c d, c ≠ d → S c ∩ S d ⊆ X) :
    ∃ E : τ → Set M,
      (∀ c, IsCompact (E c) ∧ E c ⊆ J.interior M ∧
        Disjoint (E c) (X ∪ storeyBody R.caps R.body) ∧ E c ∩ R.body ⊆ S c ∧
        E c ⊆ R.body ∪ (⋃ d, (R.plan d).fins) ∪ R.upperBody) ∧
      Pairwise (Disjoint on E) ∧ ((⋃ d, (R.plan d).fins) ∪ R.upperBody ⊆ ⋃ c, E c) ∧
      ∀ c W, IsOpen W → E c ⊆ W → W ⊆ J.interior M → ∀ d : {d // d ∈ R.caps},
        ∀ pq ∈ d.1.2.pairs, d.1.2.disc pq.1.1 ⊆ S c → ∀ (x : ↥W) (γ : Path x x),
          (∀ t : I, (γ t : M) =
            d.1.2.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) →
          γ.Homotopic (Path.refl x) := by
  classical
  have := R.finite_index
  obtain ⟨-, -, hspec, -⟩ := R.storey.storeyBody_spec hC
  obtain ⟨L, hU', hLd, hLc, hLX, -⟩ := R.upper.exists_components
  replace hLX : ∀ k, L k ∩ R.top = range fun s : ℝ => R.circle k ((s : ℂ), 0) := hLX
  let f : R.index → ℂ → M := fun k x => (R.slot k).1.1.2.toFun (R.slot k).2.1.1.1 (x, 0)
  have hUX : ∀ k, ∀ x ∈ ball (0 : ℂ) 1, f k x ∉ X := fun k x hx =>
    R.storey.toFun_cap_notMem _ (R.slot k).1.2 _ x hx
  have hatt : ∀ k, ∀ x ∈ closedBall (0 : ℂ) 1,
      (f k x ∈ X ∪ storeyBody R.caps R.body ↔ ‖x‖ = 1) := fun k =>
    (hspec _ (R.slot k).1.2).2.1 _
  have hfc : ∀ k, ContinuousOn (f k) (closedBall 0 1) := fun k =>
    ((R.slot k).1.1.2.contMDiffOn _).continuousOn.comp (by fun_prop) fun x hx =>
      ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self (R.slot k).1.1.2.radius_pos⟩
  have hfbody : ∀ k, ∀ x ∈ closedBall (0 : ℂ) 1, f k x ∈ R.body := fun k x hx =>
    (hspec _ (R.slot k).1.2).2.2 (mem_iUnion.2 ⟨_, x, hx, rfl⟩)
  have hfinG : ∀ k, Disjoint (R.cornerFin k) (X ∪ storeyBody R.caps R.body) := fun k =>
    (R.disjoint_fins _).mono_left fun y hy => mem_iUnion₂.2 ⟨_, (R.slot k).2.2, hy⟩
  have hrow : ∀ k, (R.plan (R.slot k).1).rowLoop (R.slot k).2.1 ⊆ f k '' ball 0 1 := fun k => by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_image_of_mem (f k)
      (mem_ball_zero_iff.2 ((R.plan _).norm_lt _ (R.slot k).2.2 r hr))
  -- the radius of the shrunk disc of a circle
  have hrad : ∀ k, ∃ r < (1 : ℝ), ∀ W : Set M, f k '' closedBall 0 r ⊆ W → R.cornerFin k ⊆ W →
      (∀ (x : ↥W) (γ : Path x x),
        (∀ t : I, (γ t : M) = R.circle k (((t : ℝ) : ℂ), 0)) → γ.Homotopic (Path.refl x)) →
      ∀ (x : ↥W) (γ : Path x x), (∀ t : I, (γ t : M) =
        f k ((1 - (t : ℝ)) • (R.slot k).2.1.1.2 + (t : ℝ) • (R.slot k).2.1.2.2)) →
        γ.Homotopic (Path.refl x) := fun k => by
    have hoff : ∀ x : ℂ, ‖x‖ = 1 → f k x ∉ f k '' ball 0 1 ∪ R.cornerFin k := fun x hx => by
      have hx' := (hatt k x (mem_closedBall_zero_iff.2 hx.le)).2 hx
      rintro (⟨y, hy, he⟩ | hfin)
      · exact (mem_ball_zero_iff.1 hy).ne
          ((hatt k y (ball_subset_closedBall hy)).1 (by exact he.symm ▸ hx'))
      · exact disjoint_left.1 (hfinG k) hfin hx'
    obtain ⟨r, hr, h⟩ :=
      (R.plan (R.slot k).1).exists_radius_homotopic_refl (R.slot k).2.2 hoff
    exact ⟨r, hr, fun W h1 h2 h3 => h W h1 h2 fun y δ hδ => h3 y δ fun t =>
      (hδ t).trans ((R.plan _).circle_line _ _).symm⟩
  choose r hr hdie using hrad
  -- the part of a circle
  let E₁ : R.index → Set M := fun k => f k '' closedBall 0 (r k) ∪ (R.cornerFin k ∪ L k)
  have hball : ∀ k, closedBall (0 : ℂ) (r k) ⊆ ball 0 1 := fun k => closedBall_subset_ball (hr k)
  have hE₁body : ∀ k, E₁ k ∩ R.body ⊆ f k '' ball 0 1 := fun k y ⟨hy, hy'⟩ =>
    hy.elim (fun h => image_mono (hball k) h)
      fun h => hrow k (R.piece_inter (hLX k) ⟨h, Or.inl hy'⟩)
  have hE₁off : ∀ k, Disjoint (E₁ k) (X ∪ storeyBody R.caps R.body) := fun k => by
    have hU : Disjoint (f k '' ball 0 1) (X ∪ storeyBody R.caps R.body) :=
      disjoint_left.2 fun y ⟨x, hx, he⟩ hy => (mem_ball_zero_iff.1 hx).ne
        ((hatt k x (ball_subset_closedBall hx)).1 (he ▸ hy))
    refine disjoint_left.2 fun y hy hy' => ?_
    rcases hy with h | h
    · exact disjoint_left.1 hU (image_mono (hball k) h) hy'
    · exact disjoint_left.1 hU (hrow k (R.piece_inter (hLX k)
        ⟨h, hy'.elim Or.inr fun h' => Or.inl h'.1⟩)) hy'
  -- each open disc lies in one of the sets
  have hsock : ∀ k, ∃ c, f k '' ball 0 1 ⊆ S c := fun k => by
    have hne : f k 0 ∈ f k '' ball 0 1 := mem_image_of_mem _ (mem_ball_self one_pos)
    have hU : f k '' ball 0 1 ⊆ R.body := by
      rintro _ ⟨x, hx, rfl⟩
      exact hfbody k x (ball_subset_closedBall hx)
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hcov (hU hne))
    have hpre : IsPreconnected (f k '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _
      ((hfc k).mono ball_subset_closedBall)
    refine ⟨c, ((isPreconnected_iff_subset_of_disjoint_closed.1 hpre) (S c)
      (⋃ d : {d // d ≠ c}, S d) (hS c) (isClosed_iUnion_of_finite fun d => hS d)
      (fun y hy => ?_) ?_).resolve_right
        fun h => ?_⟩
    · obtain ⟨d, hd⟩ := mem_iUnion.1 (hcov (hU hy))
      by_cases he : d = c
      exacts [Or.inl (he ▸ hd), Or.inr (mem_iUnion.2 ⟨⟨d, he⟩, hd⟩)]
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨x, hx, rfl⟩, h, h'⟩
      obtain ⟨d, hd⟩ := mem_iUnion.1 h'
      exact hUX k x hx (hsep c d d.2.symm ⟨h, hd⟩)
    · obtain ⟨d, hd⟩ := mem_iUnion.1 (h hne)
      exact hUX k 0 (mem_ball_self one_pos) (hsep c d d.2.symm ⟨hc, hd⟩)
  choose sock hsock using hsock
  refine ⟨fun c => ⋃ k : {k // sock k = c}, E₁ k, fun c => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact isCompact_iUnion fun k => ((isCompact_closedBall _ _).image_of_continuousOn
      ((hfc k).mono ((hball k).trans ball_subset_closedBall))).union
        (((R.plan _).isCompact_fin (R.slot k).2.2).union (hLc k))
  · refine iUnion_subset fun k => union_subset ?_ (union_subset ?_ ?_)
    · exact fun y hy => R.storey.subset_interior (by
        obtain ⟨x, hx, rfl⟩ := hy
        exact hfbody k x (ball_subset_closedBall (hball k hx)))
    · exact fun y hy => R.fins_subset_interior _ (mem_iUnion₂.2 ⟨_, (R.slot k).2.2, hy⟩)
    · exact ((subset_iUnion L k).trans hU'.superset).trans R.upper.subset_interior
  · exact disjoint_iUnion_left.2 fun k => hE₁off k
  · rintro y ⟨hy, hyb⟩
    obtain ⟨⟨k, rfl⟩, hk⟩ := mem_iUnion.1 hy
    exact hsock k (hE₁body k ⟨hk, hyb⟩)
  · refine iUnion_subset fun k => union_subset ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact Or.inl (Or.inl (hfbody k x (ball_subset_closedBall (hball k hx))))
    · exact fun y hy => Or.inl (Or.inr
        (mem_iUnion.2 ⟨_, mem_iUnion₂.2 ⟨_, (R.slot k).2.2, hy⟩⟩))
    · exact fun y hy => Or.inr (hU'.superset (mem_iUnion.2 ⟨k, hy⟩))
  · intro c d hcd
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨⟨k, rfl⟩, hk⟩ := mem_iUnion.1 hy
    obtain ⟨⟨k', rfl⟩, hk'⟩ := mem_iUnion.1 hy'
    have hne : k ≠ k' := fun e => hcd (e ▸ rfl)
    by_cases hb : y ∈ R.body
    · exact disjoint_left.1 (hE₁off k) hk
        (Or.inl (hsep _ _ hcd ⟨hsock k (hE₁body k ⟨hk, hb⟩), hsock k' (hE₁body k' ⟨hk', hb⟩)⟩))
    · have hQ : ∀ {j}, y ∈ E₁ j → y ∈ R.cornerFin j ∪ L j := fun {j} h => h.resolve_left fun h' =>
        hb (by obtain ⟨x, hx, rfl⟩ := h'; exact hfbody j x (ball_subset_closedBall (hball j hx)))
      exact disjoint_left.1 (R.disjoint_piece hne (hLX k) (hLX k') (hLd hne)) (hQ hk) (hQ hk')
  · rw [R.iUnion_cornerFin, hU', ← iUnion_union_distrib]
    exact iUnion_subset fun k y hy =>
      mem_iUnion.2 ⟨sock k, mem_iUnion.2 ⟨⟨k, rfl⟩, Or.inr hy⟩⟩
  · intro c W hW hEW hWi d pq hpq hdisc
    obtain ⟨k, hk⟩ : ∃ k, R.slot k = ⟨d, ⟨pq, hpq⟩⟩ := ⟨_, R.slot.apply_symm_apply _⟩
    have hdie' := hdie k
    have hsk := hsock k
    have hUd : f k '' ball 0 1 ⊆ d.1.2.disc pq.1.1 := by
      simp only [f]
      rw [hk]
      exact image_mono ball_subset_closedBall
    have hkc : sock k = c := by
      by_contra hne
      have h0 : f k 0 ∈ f k '' ball 0 1 := mem_image_of_mem _ (mem_ball_self one_pos)
      exact hUX k 0 (mem_ball_self one_pos) (hsep _ _ hne ⟨hsk h0, hdisc (hUd h0)⟩)
    have hsub : E₁ k ⊆ W :=
      (subset_iUnion (fun k : {k // sock k = c} => E₁ k) ⟨k, hkc⟩).trans hEW
    have hLW : L k ⊆ W := (subset_union_right.trans subset_union_right).trans hsub
    obtain ⟨P'', hP'', -⟩ := R.upper.restrict hU' hLd hLc hLX (fun _ : Unit => k)
      (injective_of_subsingleton _)
    have hcorner : ∀ (y : ↥W) (δ : Path y y),
        (∀ t : I, (δ t : M) = R.circle k (((t : ℝ) : ℂ), 0)) → δ.Homotopic (Path.refl y) :=
      fun y δ hδ => hP''.homotopic_refl_core (exists_nhds_loops_null J hW)
        (iUnion_subset fun _ => hLW) () δ hδ
    have := hdie' W (subset_union_left.trans hsub)
      ((subset_union_left.trans subset_union_right).trans hsub) hcorner
    simp only [f] at this
    rw [hk] at this
    exact this

variable [FiniteDimensional ℝ EM]

omit [T2Space M] [CompleteSpace EM] in
/-- An open set of interior points is path connected when it is off surfaces. -/
theorem isPathConnected_of_diff_surfaces (hdim : 3 < finrank ℝ EM) {U T : Set M} (hU : IsOpen U)
    (hUi : U ⊆ J.interior M) (hT : IsSurfaceCovered J T) (h : IsPathConnected (U \ T)) :
    IsPathConnected U := by
  obtain ⟨s, _, hO, hu, hsub⟩ := hT.exists_family
  obtain ⟨z, hz⟩ := h.nonempty
  refine ⟨z, hz.1, fun {x} hx => ?_⟩
  obtain ⟨B, hBU, -, hxB, hsc, hpc⟩ := exists_simplyConnected_nhd_diff_surfaces hdim hO hu hsub
    (hUi hx) (hU.mem_nhds hx)
  obtain ⟨w, hw⟩ := hpc.nonempty
  exact ((h.joinedIn z hz w ⟨hBU hw.1, hw.2⟩).mono sdiff_subset).trans
    ((hsc.isPathConnected.joinedIn w hw.1 x hxB).mono hBU)

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [FiniteDimensional ℝ EM] in
/-- Null double point loops stay null off a negligible set. -/
theorem PlumbedDiscs.HasNullDoubleLoops.sdiff {ι : Type*} {D : PlumbedDiscs J M ι} {Y T : Set M}
    (h : D.HasNullDoubleLoops Y) (hT : IsNegligible Y T) : D.HasNullDoubleLoops (Y \ T) :=
  fun pq hpq he x γ hγ => Quotient.exact (s := Path.Homotopic.setoid _ _) (hT.injective_map x
    (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)))
    (Quotient.sound (s := Path.Homotopic.setoid _ _) (h pq hpq he _ (γ.map
      (ContinuousMap.inclusion (sdiff_subset : Y \ T ⊆ Y)).continuous) hγ)))

variable [LocallyPathConnectedSpace M]

/-- **Witnessed storeys on the circles.**  Two stacked storeys with null caps, negligible
together, give on each circle a storey with a witness, if storeys with null caps have negligible
rounds on their bodies. -/
theorem exists_witnessedStoreys (hdim : 3 < finrank ℝ EM) {X A B : Set M} (hX : IsClosed X)
    {κA κB : Type} [Finite κA] [Finite κB] {CA : κA → ℂ × ℂ → M} {CB : κB → ℂ × ℂ → M}
    (hCA : ∀ k, IsTube J circlePeriods (CA k)) (hCB : ∀ k, IsTube J circlePeriods (CB k))
    (hcore : ∀ k (s : ℝ), CB k ((s : ℂ), 0) ∈ X) {n m : ℕ}
    {PA PB : Set (Σ ι : Type, PlumbedDiscs J M ι)} (hA : IsStorey J X CA n PA A)
    (hB : IsStorey J (X ∪ A) CB n PB B) (hneg : IsNegligible (J.interior M \ X) (A ∪ B))
    (hc : IsPathConnected (J.interior M \ (X ∪ A ∪ B)))
    (hnull : ∀ d ∈ PA ∪ PB, d.2.HasNullDoubleLoops
      ((J.interior M \ X) \ (storeyBody PA A ∪ storeyBody PB B)))
    (round : ∀ {X' : Set M} {κ : Type} [Finite κ] {C : κ → ℂ × ℂ → M}
      {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M}, range C ⊆ range CA ∪ range CB →
      IsClosed X' → IsPathConnected (J.interior M \ X') → (∀ k, IsTube J circlePeriods (C k)) →
      IsStorey J X' C n P S →
      (∀ d ∈ P, d.2.HasNullDoubleLoops ((J.interior M \ X') \ storeyBody P S)) →
      ∃ R : Round J X' C n m, storeyBody R.caps R.body = storeyBody P S ∧
        IsNegligible ((J.interior M \ X') \ storeyBody P S)
          (R.body ∪ (⋃ d, (R.plan d).fins) ∪ R.upperBody)) :
    ∃ (S E : κA ⊕ κB → Set M) (P : κA ⊕ κB → Set (Σ ι : Type, PlumbedDiscs J M ι)),
      (∀ c, IsStorey J (⋃ _ : Unit, range fun s : ℝ => Sum.elim CA CB c ((s : ℂ), 0))
        (fun _ : Unit => Sum.elim CA CB c) n (P c) (S c)) ∧
      (∀ c, S c ∩ X = range fun s : ℝ => Sum.elim CA CB c ((s : ℂ), 0)) ∧
      (∀ c, IsCompact (E c) ∧ E c ⊆ J.interior M ∧
        Disjoint (E c) (X ∪ storeyBody (P c) (S c))) ∧
      (∀ c W, IsOpen W → E c ⊆ W → W ⊆ J.interior M → ∀ d ∈ P c, d.2.HasNullDoubleLoops W) ∧
      (∀ c d, c ≠ d → S c ∩ S d ⊆ X ∧ Disjoint (E c) (S d ∪ E d)) ∧
      IsNegligible (J.interior M \ X) (⋃ c, (S c ∪ E c)) := by
  set GA := storeyBody PA A
  set GB := storeyBody PB B
  set W := J.interior M \ X with hWdef
  have hint : IsOpen (J.interior M) := J.isOpen_interior (n := ∞) (by simp)
  have hWo : IsOpen W := hint.sdiff hX
  have hAc := hA.isCompact.isClosed
  have hBc := hB.isCompact.isClosed
  have hGAc : IsClosed GA := (hA.storeyBody_spec hCA).1
  have hGBc : IsClosed GB := (hB.storeyBody_spec hCB).1
  have hcoreA : ∀ k (s : ℝ), CA k ((s : ℂ), 0) ∈ X := fun k s =>
    (hA.inter_eq_cores.superset (mem_iUnion.2 ⟨k, s, rfl⟩)).2
  have hAB : A ∩ B ⊆ X := fun y hy => by
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hy.2, Or.inr hy.1⟩)
    exact hcore k s
  have hBX : IsStorey J X CB n PB B := hB.of_base subset_union_left hcore
  have hA₁ : IsStorey J (X ∪ B) CA n PA A := hA.union_of_inter_subset hAB
  -- the bodies and the caps off them
  have hnB : IsNegligible W B := hneg.of_union hdim hWo sdiff_subset hAc hA.isSurfaceCovered hBc
  have hG : IsNegligible W (GB ∪ GA) := by
    refine (hBX.isNegligible_storeyBody hCB hX hnB).union ?_
    have h2 : IsNegligible (J.interior M \ (X ∪ B)) GA := hA₁.isNegligible_storeyBody hCA
      (hX.union hBc) (by rw [← Set.sdiff_sdiff]; exact hneg.diff_of_union)
    have h3 := hA₁.isNegligible_storeyBody_of_base hCA (hX.union hBc) (hX.union hGBc)
      (union_subset_union_right X sdiff_subset) (fun k s => Or.inl (hcoreA k s)) h2
    rwa [← Set.sdiff_sdiff] at h3
  set Y := W \ (GA ∪ GB) with hYdef
  have hYo : IsOpen Y := hWo.sdiff (hGAc.union hGBc)
  have hYi : Y ⊆ J.interior M := sdiff_subset.trans sdiff_subset
  have hYAB : IsNegligible Y (A ∪ B) := IsNegligible.diff_of_union (by
    rwa [union_eq_left.2 (union_subset_union sdiff_subset sdiff_subset : GA ∪ GB ⊆ A ∪ B)])
  have hYB : IsNegligible Y B := hYAB.of_union hdim hYo hYi hAc hA.isSurfaceCovered hBc
  -- the round of the first storey, off the second
  have hc₁ : IsPathConnected (J.interior M \ (X ∪ B)) :=
    isPathConnected_of_diff_surfaces hdim (hint.sdiff (hX.union hBc)) sdiff_subset
      hA.isSurfaceCovered (by rwa [Set.sdiff_sdiff, union_right_comm])
  have hY₁ : (J.interior M \ (X ∪ B)) \ GA = Y \ B := by
    have hGB : GB ⊆ B := sdiff_subset
    ext y
    simp only [hYdef, hWdef, mem_sdiff, mem_union]
    exact ⟨fun h => ⟨⟨⟨h.1.1, fun hx => h.1.2 (Or.inl hx)⟩,
      fun hg => hg.elim h.2 fun hg => h.1.2 (Or.inr (hGB hg))⟩, fun hb => h.1.2 (Or.inr hb)⟩,
      fun h => ⟨⟨h.1.1.1, fun hx => hx.elim h.1.1.2 h.2⟩, fun hg => h.1.2 (Or.inl hg)⟩⟩
  obtain ⟨RA, hRAG, hRAn⟩ := round subset_union_left (hX.union hBc) hc₁ hCA hA₁ fun d hd =>
    hY₁ ▸ (hnull d (Or.inl hd)).sdiff hYB
  set FA := RA.body ∪ (⋃ d, (RA.plan d).fins) ∪ RA.upperBody
  have := RA.finite_caps
  have hFAc : IsClosed FA := ((RA.storey.isCompact.union (isCompact_iUnion RA.isCompact_fins)).union
    RA.upper.isCompact).isClosed
  rw [hY₁] at hRAn
  have hYFA : IsNegligible Y FA :=
    (hYB.union hRAn).of_union hdim hYo hYi hBc hB.isSurfaceCovered hFAc
  have hGA : GA ⊆ RA.body := hRAG.symm.subset.trans sdiff_subset
  have hAB' : RA.body ∩ B ⊆ X := fun y hy => by
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 (RA.storey.inter_eq_cores.subset ⟨hy.1, Or.inr hy.2⟩)
    exact hcoreA k s
  have hFB : B ∩ FA ⊆ X := by
    rintro y ⟨hyB, (hy | hy) | hy⟩
    · exact hAB' ⟨hy, hyB⟩
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
      exact absurd (Or.inl (Or.inr hyB)) (disjoint_left.1 (RA.disjoint_fins d) hd)
    · obtain ⟨k, hk⟩ := mem_iUnion.1
        (RA.upper.inter_eq_cores.subset ⟨hy, Or.inl (Or.inl (Or.inr hyB))⟩)
      rw [show (range fun s : ℝ => ((RA.plan (RA.slot k).1).circle RA.width (RA.slot k).2.1)
          ((s : ℂ), 0)) = _ from RA.circle_axis k] at hk
      rcases (RA.plan _).range_loop_subset (RA.slot k).2.2 hk with h | h
      · exact absurd (Or.inl (Or.inr hyB)) (disjoint_left.1 (RA.disjoint_fins _)
          (mem_iUnion₂.2 ⟨_, (RA.slot k).2.2, h⟩))
      · obtain ⟨-, -, hspec, -⟩ := RA.storey.storeyBody_spec hCA
        exact hAB' ⟨(hspec _ (RA.slot k).1.2).2.2 ((subset_iUnion _ _)
          ((RA.plan _).rowLoop_subset_disc (RA.slot k).2.2 h)), hyB⟩
  -- the round of the second storey, off the first round
  have hc₂ : IsPathConnected (J.interior M \ (X ∪ FA)) := by
    refine isPathConnected_of_diff_surfaces hdim (hint.sdiff (hX.union hFAc)) sdiff_subset
      hB.isSurfaceCovered ?_
    obtain ⟨s, _, hO, hu, hsub⟩ := RA.upper.isSurfaceCovered.exists_family
    have h := isPathConnected_diff_surfaces hdim hO hu RA.upper.isCompact.isClosed hsub
      (hint.sdiff (RA.isClosed_top (hX.union hBc))) (fun x hx => hx.1) RA.isPathConnected
    convert h using 1
    ext y
    simp only [FA, Round.top, mem_sdiff, mem_union]
    tauto
  have hY₂ : (J.interior M \ (X ∪ FA)) \ GB = Y \ FA := by
    have hGA' : GA ⊆ FA := hGA.trans (subset_union_left.trans subset_union_left)
    ext y
    simp only [hYdef, hWdef, mem_sdiff, mem_union]
    exact ⟨fun h => ⟨⟨⟨h.1.1, fun hx => h.1.2 (Or.inl hx)⟩,
      fun hg => hg.elim (fun hg => h.1.2 (Or.inr (hGA' hg))) h.2⟩, fun hb => h.1.2 (Or.inr hb)⟩,
      fun h => ⟨⟨h.1.1.1, fun hx => hx.elim h.1.1.2 h.2⟩, fun hg => h.1.2 (Or.inr hg)⟩⟩
  obtain ⟨RB, hRBG, hRBn⟩ := round subset_union_right (hX.union hFAc) hc₂ hCB
    (hBX.union_of_inter_subset hFB)
    fun d hd => hY₂ ▸ (hnull d (Or.inr hd)).sdiff hYFA
  set FB := RB.body ∪ (⋃ d, (RB.plan d).fins) ∪ RB.upperBody
  rw [hY₂] at hRBn
  have hGB : GB ⊆ RB.body := hRBG.symm.subset.trans sdiff_subset
  -- the parts on the circles
  have hA' : IsStorey J X CA n RA.caps RA.body := RA.storey.of_base subset_union_left hcoreA
  have hB' : IsStorey J (X ∪ RA.body) CB n RB.caps RB.body := RB.storey.of_base
    (union_subset_union_right X (subset_union_left.trans subset_union_left))
    fun k s => Or.inl (hcore k s)
  obtain ⟨S, P, hSU, hS, hSX, hSd, hSb, hSP⟩ := hA'.exists_onCircles_sum hB' hcore
  simp only [Sum.elim_lam_const_lam_const] at hS
  have hSc : ∀ c, IsClosed (S c) := fun c => (hS c).isCompact.isClosed
  obtain ⟨EA, hEA, hEAd, hEAu, hEAl⟩ := RA.exists_witnesses hCA hSc
    (hSU ▸ subset_union_left) fun c d h => (hSd c d h).trans subset_union_left
  obtain ⟨EB, hEB, hEBd, hEBu, hEBl⟩ := RB.exists_witnesses hCB hSc
    (hSU ▸ subset_union_right) fun c d h => (hSd c d h).trans subset_union_left
  have hSA : ∀ {c}, S c ⊆ RA.body ∪ RB.body := fun {c} => hSU ▸ subset_iUnion S c
  have hB'FA : ∀ y ∈ RB.body, y ∈ FA → y ∈ X := fun y hy hy' => by
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 (RB.storey.inter_eq_cores.subset ⟨hy, Or.inr hy'⟩)
    exact hcore k s
  refine ⟨S, fun c => EA c ∪ EB c, P, hS, hSX, fun c => ⟨(hEA c).1.union (hEB c).1,
    union_subset (hEA c).2.1 (hEB c).2.1, disjoint_left.2 fun y hy hy' => ?_⟩,
    fun c W hW hEW hWi d hd => ?_, fun c d hcd => ⟨hSd c d hcd, disjoint_left.2 ?_⟩, ?_⟩
  · have hy'' : y ∈ X ∨ y ∈ GA ∨ y ∈ GB := hy'.imp_right fun h => by
      rw [hSb c, hRAG, hRBG] at h
      exact h.1
    rcases hy with hy | hy <;> have hoff := disjoint_left.1
      (by first | exact (hEA c).2.2.1 | exact (hEB c).2.2.1) hy
    · rw [hRAG] at hoff
      exact hy''.elim (fun h => hoff (Or.inl (Or.inl h)))
        (Or.rec (fun h => hoff (Or.inr h)) fun h => hoff (Or.inl (Or.inr h.1)))
    · rw [hRBG] at hoff
      exact hy''.elim (fun h => hoff (Or.inl (Or.inl h)))
        (Or.rec (fun h => hoff (Or.inl (Or.inr (Or.inl (Or.inl (hGA h))))))
          fun h => hoff (Or.inr h))
  · obtain ⟨d', hd', g, hg, he, hdisc⟩ := hSP c d hd
    rw [he]
    refine PlumbedDiscs.HasNullDoubleLoops.comap fun pq hpq _ hi x γ hγ => ?_
    obtain ⟨i, hi⟩ := hi
    rcases hd' with hd' | hd'
    · exact hEAl c W hW (subset_union_left.trans hEW) hWi ⟨d', hd'⟩ pq hpq (hi ▸ hdisc i) x γ hγ
    · exact hEBl c W hW (subset_union_right.trans hEW) hWi ⟨d', hd'⟩ pq hpq (hi ▸ hdisc i) x γ hγ
  · intro y hy hy'
    have hEAX : ∀ {c}, ∀ z ∈ EA c, z ∉ X := fun {c} z hz h =>
      disjoint_left.1 (hEA c).2.2.1 hz (Or.inl (Or.inl h))
    have hEBX : ∀ {c}, ∀ z ∈ EB c, z ∉ X ∪ FA := fun {c} z hz h =>
      disjoint_left.1 (hEB c).2.2.1 hz (Or.inl h)
    rcases hy with hy | hy <;> rcases hy' with hy' | hy' | hy'
    · rcases hSA hy' with h | h
      · exact hEAX y hy (hSd c d hcd ⟨(hEA c).2.2.2.1 ⟨hy, h⟩, hy'⟩)
      · exact hEAX y hy (hB'FA y h ((hEA c).2.2.2.2 hy))
    · exact disjoint_left.1 (hEAd hcd) hy hy'
    · exact hEBX y hy' (Or.inr ((hEA c).2.2.2.2 hy))
    · rcases hSA hy' with h | h
      · exact hEBX y hy (Or.inr (Or.inl (Or.inl h)))
      · exact hEBX y hy (Or.inl (hSd c d hcd ⟨(hEB c).2.2.2.1 ⟨hy, h⟩, hy'⟩))
    · exact hEBX y hy (Or.inr ((hEA d).2.2.2.2 hy'))
    · exact disjoint_left.1 (hEBd hcd) hy hy'
  · have hall : (⋃ c, (S c ∪ (EA c ∪ EB c))) = (GB ∪ GA) ∪ (FA ∪ FB) := by
      have hG' : GB ∪ GA ⊆ FA ∪ FB := union_subset
        ((hGB.trans (subset_union_left.trans subset_union_left)).trans subset_union_right)
        ((hGA.trans (subset_union_left.trans subset_union_left)).trans subset_union_left)
      rw [union_eq_right.2 hG', iUnion_union_distrib, iUnion_union_distrib, hSU]
      refine Subset.antisymm (union_subset (union_subset
        ((subset_union_left.trans subset_union_left).trans subset_union_left)
        ((subset_union_left.trans subset_union_left).trans subset_union_right))
        (union_subset_union (iUnion_subset fun c => (hEA c).2.2.2.2)
          (iUnion_subset fun c => (hEB c).2.2.2.2))) ?_
      rintro y ((((h | h) | h)) | ((h | h) | h))
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl (hEAu (Or.inl h))),
        Or.inr (Or.inl (hEAu (Or.inr h))), Or.inl (Or.inr h), Or.inr (Or.inr (hEBu (Or.inl h))),
        Or.inr (Or.inr (hEBu (Or.inr h)))]
    rw [hall]
    exact hG.union (union_comm GA GB ▸ hYFA.union hRBn)

end DiscEmbedding
