/-
A disc with dual tori made balanced by tubing into dual discs at all its double points.
-/
import Canon.Lemmas.DiscEmbedding.Grope.BalancedSelf
import Canon.Lemmas.DiscEmbedding.Grope.StageStep
import Canon.Lemmas.DiscEmbedding.Proofs.Good.SeparatedDiscs

/-!
# Balanced discs from dual tori

A disc with dual tori is moved until it is negligible.  Then each of its double points gets a dual
disc of its own, of signed self count zero, and tubing the first sheets into these leaves only
the double points of the dual discs.  So the signed self count of the new disc vanishes, with the
collar and the dual tori kept.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_isMovedIn_of_eq_off_boxes`: changes in the boxes are moves in
  a compact set.
* `DiscEmbedding.DualTori.exists_balancedDisc`: the balanced disc.
-/

open Set Metric Filter Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Discs changed only over the first boxes of the pairs, inside `U`, are moved in a compact
subset of `U`. -/
theorem PlumbedDiscs.exists_isMovedIn_of_eq_off_boxes {ι : Type*} (D D' : PlumbedDiscs J M ι)
    (hr : D'.radius ≤ D.radius)
    (hold : ∀ i x v, (∀ pq ∈ D.pairs, pq.1.1 = i → D.radius ≤ ‖x - pq.1.2‖) →
      D'.toFun i (x, v) = D.toFun i (x, v))
    {U : Set M} (hU : ∀ i (x : ℂ), ‖x‖ < 1 → D.toFun i (x, 0) ∈ U ∧ D'.toFun i (x, 0) ∈ U) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ D.IsMovedIn D' K := by
  classical
  set K : Set M := ⋃ pq ∈ D.pairs,
    (fun x => D.toFun pq.1.1 (x, 0)) '' closedBall pq.1.2 D.radius ∪
      (fun x => D'.toFun pq.1.1 (x, 0)) '' closedBall pq.1.2 D.radius
  have hin : ∀ pq ∈ D.pairs, ∀ x ∈ closedBall pq.1.2 D.radius, ‖x‖ < 1 := fun pq hpq x hx => by
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith [(D.norm_pairs pq hpq).1, norm_le_norm_add_norm_sub' x pq.1.2]
  have hcomp : ∀ E : PlumbedDiscs J M ι, ∀ pq ∈ D.pairs,
      IsCompact ((fun x => E.toFun pq.1.1 (x, 0)) '' closedBall pq.1.2 D.radius) :=
    fun E pq hpq => (isCompact_closedBall _ _).image_of_continuousOn
      ((E.contMDiffOn _).continuousOn.comp (by fun_prop) fun x hx =>
        ⟨mem_ball_zero_iff.2 ((hin pq hpq x hx).trans one_lt_two), mem_ball_self E.radius_pos⟩)
  refine ⟨K, D.pairs.isCompact_biUnion fun pq hpq => (hcomp D pq hpq).union (hcomp D' pq hpq),
    iUnion₂_subset fun pq hpq => union_subset ?_ ?_,
    ⟨hr, fun i x _ hxK => ?_, fun i x _ => ?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hU _ x (hin pq hpq x hx)).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hU _ x (hin pq hpq x hx)).2
  · have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, 0),
        ∀ pq ∈ D.pairs, pq.1.1 = i → D.radius ≤ ‖q.1 - pq.1.2‖ := by
      refine (eventually_all_finset D.pairs).2 fun pq hpq => ?_
      by_cases hi : pq.1.1 = i
      · subst hi
        have hlt : D.radius < ‖x - pq.1.2‖ := not_le.1 fun hle => hxK
          (mem_iUnion₂.2 ⟨pq, hpq, Or.inl ⟨x, by rwa [mem_closedBall, dist_eq_norm], rfl⟩⟩)
        filter_upwards [((continuous_fst.sub continuous_const).norm.continuousAt
          (x := (x, (0 : ℂ)))).eventually_const_lt hlt] with q hq _
        exact hq.le
      · exact Eventually.of_forall fun q h => absurd h hi
    filter_upwards [hev] with q hq
    exact hold i q.1 q.2 hq
  · by_cases h : ∀ pq ∈ D.pairs, pq.1.1 = i → D.radius ≤ ‖x - pq.1.2‖
    · exact Or.inl (hold i x 0 h)
    · push Not at h
      obtain ⟨pq, hpq, rfl, hlt⟩ := h
      have hx : x ∈ closedBall pq.1.2 D.radius := by
        rw [mem_closedBall, dist_eq_norm]
        exact hlt.le
      exact Or.inr ⟨mem_iUnion₂.2 ⟨pq, hpq, Or.inl ⟨x, hx, rfl⟩⟩,
        mem_iUnion₂.2 ⟨pq, hpq, Or.inr ⟨x, hx, rfl⟩⟩⟩
  · have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ pq ∈ D.pairs, δ < 1 - ‖pq.1.2‖ - D.radius :=
      (eventually_all_finset D.pairs).2 fun pq hpq => eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (by linarith [(D.norm_pairs pq hpq).1]))
    obtain ⟨δ, hδ, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, hpos, fun i x v hx => hold i x v fun pq hpq _ => by
      linarith [hδ pq hpq, norm_le_norm_add_norm_sub' x pq.1.2]⟩

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [SecondCountableTopology M] {X : Set M} {D : PlumbedDiscs J M Unit}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

/-- **A balanced disc.**  An oriented disc with dual tori, attached to a closed set with
path-connected complement, can be replaced by one with the same collars and orientation which is
balanced and again has dual tori. -/
theorem DualTori.exists_balancedDisc (DT : DualTori J X D) (hdim : finrank ℝ EM = 4)
    (hD : D.PreservesOrientation ν o) (hXc : IsClosed X) (hX : D.AttachedTo X)
    (hc : IsPathConnected (J.interior M \ X)) :
    ∃ D' : PlumbedDiscs J M Unit, D'.AttachedTo X ∧
      (∀ C, D.HasCollar () C → D'.HasCollar () C) ∧ D'.PreservesOrientation ν o ∧
      D'.IsBalancedSelf ∧ Nonempty (DualTori J X D') := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J M
  have hUo : IsOpen (J.interior M \ X) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  obtain ⟨D₁, K₁, -, hK₁U, hmove₁, hX₁, hD₁, ⟨DT₁⟩, -, hneg⟩ :=
    DT.exists_isNegligible_moved hdim hD hXc hX hc
  obtain ⟨DT₂, hpos⟩ := DT₁.exists_positive (ν := ν) (o := o)
  have hball : ∀ (i : Unit) (x : ℂ), ‖x‖ < 1 → D₁.toFun i (x, 0) ∈ J.interior M \ X :=
    fun i x hx => ⟨D₁.mem_interior i _
      ⟨mem_ball_zero_iff.2 (hx.trans one_lt_two), mem_ball_self D₁.radius_pos⟩,
      fun h => hx.ne ((hX₁ i x (mem_closedBall_zero_iff.2 hx.le)).1 h)⟩
  obtain ⟨S₁, N₁, δ, hN₁, hS₁, hlev, hcount, hdisj⟩ := DT₂.exists_dualDiscs_of_isNegligible hdim
    hXc hpos hneg (fun pq : {pq // pq ∈ D₁.pairs} => pq.1.2.1)
  -- tubing at all double points
  obtain ⟨D', Φ, f, b, hrad, -, hold, holdU, hpairs, -, hsign, hf⟩ :=
    D₁.exists_tubeAll (S := S₁) D₁.pairs subset_rfl id δ disjoint_sdiff_left hUo sdiff_subset
      finite_empty (fun i y hy => Or.inl (hball i y (mem_ball_zero_iff.1 hy)))
      hlev
      (fun k w hw => by
        obtain ⟨x, hx, hxe⟩ := DT₂.mem_disc k.1.2.1 (w + (N₁ : ℂ)) (by simp; linarith)
        rw [id, hS₁]
        refine ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun h =>
          DT₂.notMem k.1.2.1 (0, w + (N₁ : ℂ)) ?_), hxe⟩
        rw [← hxe]
        exact (hX₁ _ x hx).2 h)
      (fun _ _ _ => notMem_empty _) (fun _ _ => notMem_empty _)
      (fun k k' hne => hdisj hne)
  obtain ⟨K, hK, hKU, hmove⟩ := D₁.exists_isMovedIn_of_eq_off_boxes D' hrad hold
    (U := J.interior M \ X) fun i x hx => ⟨hball i x hx,
      (holdU i x (mem_closedBall_zero_iff.2 hx.le)).elim (fun h => h ▸ hball i x hx) id⟩
  have hKX : Disjoint K X := disjoint_left.2 fun z hz => (hKU hz).2
  refine ⟨D', hmove.attachedTo hKX hX₁, fun C hC => hmove.hasCollar (hmove₁.hasCollar hC),
    hD₁.of_isMovedIn hmove, D'.isBalancedSelf_iff_selfCount.2
      ⟨fun _ _ => Subsingleton.elim _ _, fun _ => ?_⟩, DT₁.nonempty_of_isMovedIn hmove hK hKU⟩
  -- only the double points of the dual discs remain
  let φ : (Σ _ : {pq // pq ∈ D₁.pairs}, (Unit × ℂ) × (Unit × ℂ)) → (Unit × ℂ) × (Unit × ℂ) :=
    fun p => ((p.1.1.1.1, f p.1 p.2.1.2), (p.1.1.1.1, f p.1 p.2.2.2))
  set T := Finset.univ.sigma fun k : {pq // pq ∈ D₁.pairs} => (δ k).disc.pairs
  have himage : D'.pairs = T.image φ := by
    ext z
    simp only [hpairs, Finset.mem_image, T, Finset.mem_sigma, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro (⟨h, h'⟩ | ⟨k, w, hw, rfl⟩)
      · exact absurd h h'
      · exact ⟨⟨k, w⟩, hw, rfl⟩
    · rintro ⟨⟨k, w⟩, hw, rfl⟩
      exact Or.inr ⟨k, w, hw, rfl⟩
  have hinj : InjOn φ T := by
    rintro ⟨k, w⟩ hw ⟨k', w'⟩ hw' he
    simp only [T, Finset.coe_sigma, mem_sigma_iff, Finset.mem_coe] at hw hw'
    have hwn : ∀ k, ∀ w ∈ (δ k).disc.pairs, ‖w.1.2‖ ≤ 1 := fun k w hw => by
      linarith [((δ k).disc.norm_pairs w hw).1, (δ k).disc.radius_pos]
    have hfe : f k w.1.2 = f k' w'.1.2 := congrArg (fun z => z.1.2) he
    have hk : k = k' := by
      by_contra hne
      have h := (D₁.separated _ k.2 _ k'.2).1 (Subsingleton.elim _ _)
        fun h => hne (Subtype.ext h)
      have h1 := ((hf k).2 _ (hwn k w hw.2)).1
      have h2 := ((hf k').2 _ (hwn k' w' hw'.2)).1
      rw [← hfe] at h2
      linarith [norm_sub_le_norm_sub_add_norm_sub k.1.1.2 (f k w.1.2) k'.1.1.2,
        norm_sub_rev (f k w.1.2) k.1.1.2]
    subst hk
    have hval : (δ k).disc.toFun () (w.1.2, 0) = (δ k).disc.toFun () (w'.1.2, 0) := by
      refine Φ.injective (?_ : Φ _ = Φ _)
      rw [← ((hf k).2 _ (hwn k w hw.2)).2, ← ((hf k).2 _ (hwn k w' hw'.2)).2, hfe]
    have h0 : ‖(0 : ℂ)‖ < (δ k).disc.radius := by simpa using (δ k).disc.radius_pos
    have hr := (δ k).disc.radius_pos
    rcases (δ k).disc.eq_cases (mem_closedBall_zero_iff.2 (hwn k w hw.2))
        (mem_closedBall_zero_iff.2 (hwn k w' hw'.2)) h0 h0 hval with
      ⟨-, h, -⟩ | ⟨p, hp, ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩⟩
    · by_contra hne
      have := ((δ k).disc.separated w hw.2 w' hw'.2).1 (Subsingleton.elim _ _)
        fun h => hne (by rw [h])
      rw [h, sub_self, norm_zero] at this
      linarith
    · have := ((δ k).disc.separated w' hw'.2 p hp).2.2 (Subsingleton.elim _ _)
      rw [h, sheetFlip_zero, add_zero, sub_self, norm_zero] at this
      linarith
    · have := ((δ k).disc.separated w hw.2 p hp).2.2 (Subsingleton.elim _ _)
      rw [h, sheetFlip_zero, add_zero, sub_self, norm_zero] at this
      linarith
  rw [PlumbedDiscs.selfCount, himage, Finset.sum_image hinj, Finset.sum_sigma]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : (δ k).disc.selfCount () = 0 := hcount k
  simp only [PlumbedDiscs.selfCount, and_self, if_true] at h0
  simp only [φ, and_self, if_true]
  rw [Finset.sum_congr rfl fun w hw => by rw [hsign k w hw]]
  cases b k
  · rw [← neg_zero, ← h0, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by cases (δ k).disc.sign w <;> simp
  · rw [← h0]
    exact Finset.sum_congr rfl fun w _ => by simp

end DiscEmbedding
