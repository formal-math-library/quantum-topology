/-
A node state lives in one component.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.RoomStep

/-!
# A node state lives in one component

A storey is joined, off what it is built on, to the collars of its circles: the inner kept points
leave them along the collars, each tube starts on a disc, each punctured torus on its tube, and the
sockets of the children lie on the tori. So an open set `V` swallowing every connected set off
the base which meets it, and coming near every circle along its collar, holds the storey off the
base, and what is outside `V` may join the base. A null homotopy of a loop in `V` off the base
stays in `V`. Hence a node state in an open set is one in its component of the collar.

## Main results

* `DiscEmbedding.IsStorey.union_compl_of_collar`: the rest may join the base of a storey.
* `DiscEmbedding.HasNullCaps.union_compl_of_collar`: the same for storeys with null caps.
* `DiscEmbedding.IsNodeState.exists_component`: a node state in a path connected open subset.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} {X V : Set M}

/-- `V` swallows the connected sets off `X` which meet it. -/
private def Swallows (X V : Set M) : Prop :=
  ∀ A : Set M, IsPreconnected A → Disjoint A X → (A ∩ V).Nonempty → A ⊆ V

/-- The inner points of a connected part `K` of a disc, attached to `X` and holding the points
near the circle, lie in `V` when the collar of the disc comes into `V`. -/
private theorem PlumbedDiscs.mem_of_collar {D : PlumbedDiscs J M ι} (hV : Swallows X V) {i : ι}
    {K : Set ℂ} (hK : IsPreconnected {y | y ∈ K ∧ ‖y‖ < 1}) (hK1 : K ⊆ closedBall 0 1) {c : ℝ}
    (hc : c < 1) (hKc : ∀ y : ℂ, c ≤ ‖y‖ → ‖y‖ ≤ 1 → y ∈ K)
    (hX : ∀ y ∈ K, D.toFun i (y, 0) ∈ X → ‖y‖ = 1) {C : ℂ × ℂ → M} (hC : D.HasCollar i C)
    (hrim : ∀ δ > (0 : ℝ), ∃ s ρ, ρ ∈ Ioo 0 δ ∧ C (⟨s, 0⟩, ⟨ρ, 0⟩) ∈ V) {x : ℂ}
    (hxK : x ∈ K) (hx : ‖x‖ < 1) : D.toFun i (x, 0) ∈ V := by
  obtain ⟨δ, hδ, hcol⟩ := hC
  obtain ⟨s, ρ, hρ, hρV⟩ := hrim (min δ (min (1 - c) 1))
    (lt_min hδ (lt_min (sub_pos.2 hc) one_pos))
  simp only [mem_Ioo, lt_min_iff] at hρ
  refine hV ((fun y : ℂ => D.toFun i (y, 0)) '' {y | y ∈ K ∧ ‖y‖ < 1}) ?_ ?_ ?_
    ⟨x, ⟨hxK, hx⟩, rfl⟩
  · exact hK.image _ ((D.contMDiffOn i).continuousOn.comp (by fun_prop) fun y hy =>
      ⟨closedBall_subset_ball one_lt_two (hK1 hy.1), mem_ball_self D.radius_pos⟩)
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyX
    exact hy.2.ne (hX y hy.1 hyX)
  · have hn : ‖((1 - ρ : ℝ) : ℂ) * exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = 1 - ρ := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith [hρ.2.2.2])]
    refine ⟨_, ⟨(1 - ρ : ℝ) * exp ((2 * Real.pi * s : ℝ) * Complex.I),
      ⟨hKc _ ?_ ?_, ?_⟩, rfl⟩, ?_⟩
    · linarith [hρ.2.2.1]
    · linarith [hρ.1]
    · linarith [hρ.1]
    · show D.toFun i (_, 0) ∈ V
      rwa [hcol s ρ 0 (abs_lt.2 ⟨by linarith [hρ.1], hρ.2.1⟩) (by simpa using hδ)]

namespace TubedDiscs

variable {T : TubedDiscs J M ι}

/-- A tube lies in `V` when the inner kept points do. -/
private theorem tube_subset_of_kept (hV : Swallows X V)
    (hdisc : ∀ i x, x ∈ T.kept i → ‖x‖ < 1 → T.toFun i (x, 0) ∈ V)
    {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs)
    (hoff : Disjoint (T.tube pq) X) : T.tube pq ⊆ V := by
  have hr := T.tubeRadius_pos.1
  refine hV _ ?_ hoff ⟨_, ⟨((T.tubeRadius : ℂ), (0 : ℝ)), ⟨?_, le_rfl, T.height_pos.1.le⟩, rfl⟩,
    ?_⟩
  · exact ((isPreconnected_sphere (by simp) 0 _).prod isPreconnected_Icc).image _
      ((T.continuousOn_toFun _).comp (by fun_prop) fun p hp =>
        T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h
          ((mem_sphere_zero_iff_norm.1 hp.1).trans_lt T.tubeRadius_lt_radius))
          (T.norm_ofReal_lt_radius hp.2))
  · simp [abs_of_pos hr]
  · show T.toFun pq.1.1 (pq.1.2 + (T.tubeRadius : ℂ), ((0 : ℝ) : ℂ)) ∈ V
    rw [ofReal_zero]
    refine hdisc _ _ (T.foot_mem_kept h (by simp [abs_of_pos hr]))
      ((norm_add_le _ _).trans_lt ?_)
    rw [norm_real, Real.norm_of_nonneg hr.le]
    linarith [(T.norm_pairs pq h).1, T.tubeRadius_lt_radius]

/-- A punctured torus lies in `V` when its tube does. -/
private theorem punctured_subset_of_tube (hV : Swallows X V) {pq : (ι × ℂ) × (ι × ℂ)}
    (h : pq ∈ T.pairs) (hoff : Disjoint (T.punctured pq) X) (htube : T.tube pq ⊆ V) :
    T.punctured pq ⊆ V := by
  rintro _ ⟨z, hz, rfl⟩
  set l : ℂ := (⌊z.re + 1 / 2⌋ : ℂ) + (⌊z.im + 1 / 2⌋ : ℂ) * Complex.I
  have hl : l ∈ gaussLattice :=
    mem_gaussLattice.2 ⟨⟨⌊z.re + 1 / 2⌋, by simp [l]⟩, ⌊z.im + 1 / 2⌋, by simp [l]⟩
  have hfl : ∀ a : ℝ, |a - ⌊a + 1 / 2⌋| ≤ 1 / 2 := fun a => abs_le.2
    ⟨by linarith [Int.floor_le (a + 1 / 2)], by linarith [Int.lt_floor_add_one (a + 1 / 2)]⟩
  set w : ℂ := z - l with hw
  have hwl : T.torus pq (z, 0) = T.torus pq (w, 0) := by
    have := (T.isTube_torus pq h).apply_add hl w 0
    rwa [hw, sub_add_cancel] at this
  have hwr : T.tubeRadius ≤ ‖w‖ := hz l hl
  have hw0 : 0 < ‖w‖ := T.tubeRadius_pos.1.trans_le hwr
  have hw34 : ‖w‖ ≤ 3 / 4 := by
    have h1 : |w.re| ≤ 1 / 2 := by simpa [hw, l] using hfl z.re
    have h2 : |w.im| ≤ 1 / 2 := by simpa [hw, l] using hfl z.im
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, normSq_apply]
    nlinarith [sq_abs w.re, sq_abs w.im, abs_nonneg w.re, abs_nonneg w.im]
  let g : ℝ → M := fun t => T.torus pq (t • w, 0)
  refine hV (g '' Icc (T.tubeRadius / ‖w‖) 1) ?_ ?_ ?_
    ⟨1, ⟨(div_le_one hw0).2 hwr, le_rfl⟩, by simp [g, hwl]⟩
  · exact isPreconnected_Icc.image _
      ((T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)).continuousOn
  · refine hoff.mono_left ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := (div_nonneg T.tubeRadius_pos.1.le hw0.le).trans ht.1
    refine ⟨t • w, mem_puncturedPlane T.tubeRadius_pos.2.2.le ?_ ?_, rfl⟩ <;>
      rw [norm_smul, Real.norm_of_nonneg ht0]
    · exact (div_le_iff₀ hw0).1 ht.1
    · exact (mul_le_of_le_one_left hw0.le ht.2).trans hw34
  · refine ⟨_, ⟨T.tubeRadius / ‖w‖, ⟨le_rfl, (div_le_one hw0).2 hwr⟩, rfl⟩, htube ?_⟩
    have hn : ‖(T.tubeRadius / ‖w‖) • w‖ = T.tubeRadius := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg T.tubeRadius_pos.1.le hw0.le),
        div_mul_cancel₀ _ hw0.ne']
    refine ⟨((T.tubeRadius / ‖w‖) • w, T.height),
      ⟨mem_sphere_zero_iff_norm.2 hn, T.height_pos.1.le, le_rfl⟩, ?_⟩
    show _ = T.torus pq _
    rw [T.torus_eq pq h _ 0 hn.le (by simpa using T.tubeRadius_pos.1.le), add_zero]

/-- A socket comes into an open `V` holding the punctured torus. -/
private theorem exists_socket_mem (hV : IsOpen V) (s : Bool)
    (pq : {pq // pq ∈ T.pairs}) (hpun : T.punctured pq.1 ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ρ, ρ ∈ Ioo 0 δ ∧ T.socket s pq (⟨t, 0⟩, ⟨ρ, 0⟩) ∈ V := by
  have h0 : T.socket s pq (⟨0, 0⟩, ⟨0, 0⟩) ∈ V := by
    refine hpun ⟨(1 + Complex.I) / 2, fun l hl => T.tubeRadius_pos.2.2.le.trans ?_, ?_⟩
    · obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 hl
      refine le_trans ?_ (abs_re_le_norm _)
      rw [show ((1 + Complex.I) / 2 - l).re = 1 / 2 - m by simp [hm]]
      rcases le_or_gt m 0 with h | h
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
    · simp [socket, gridCircle, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  have hc : Continuous fun ρ : ℝ => T.socket s pq (⟨0, 0⟩, ⟨ρ, 0⟩) :=
    (T.isTube_socket s pq).contMDiff.continuous.comp
      (continuous_const.prodMk continuous_ofReal)
  obtain ⟨ρ, hρ, hρV⟩ :=
    ((hc.continuousAt.eventually_mem (hV.mem_nhds h0)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hδ) |>.exists
  exact ⟨0, ρ, hρV, hρ⟩

end TubedDiscs

/-- **The rest may join the base.** An open set which swallows the connected sets off the base
meeting it and comes near every circle along its collar holds the storey off the base. -/
theorem IsStorey.union_compl_of_collar (hV : IsOpen V) {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (hsw : ∀ A : Set M, IsPreconnected A → Disjoint A X → (A ∩ V).Nonempty → A ⊆ V)
    (hrim : ∀ k, ∀ δ > (0 : ℝ), ∃ s ρ, ρ ∈ Ioo 0 δ ∧ C k (⟨s, 0⟩, ⟨ρ, 0⟩) ∈ V) :
    IsStorey J (X ∪ Vᶜ) C n P S := by
  induction h with
  | @caps X κ _ C D hX hC hD =>
    refine IsStorey.caps D (fun i x hx => ?_) hC hD
    refine ⟨fun hxX => ?_, fun h1 => Or.inl ((hX i x hx).2 h1)⟩
    rcases hxX with hxX | hxV
    · exact (hX i x hx).1 hxX
    · by_contra h1
      exact hxV (PlumbedDiscs.mem_of_collar hsw (K := closedBall 0 1)
        (by
          convert (convex_ball (0 : ℂ) 1).isPreconnected using 1
          ext y
          simpa using le_of_lt)
        subset_rfl one_pos (fun y _ hy => mem_closedBall_zero_iff.2 hy) (fun y hy => (hX i y hy).1)
        (hC i) (hrim i) hx (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx) h1))
  | @stage X κ _ C n A B PA PB T hX hC hoff hself hA hB ihA ihB =>
    have hdisc : ∀ i x, x ∈ T.kept i → ‖x‖ < 1 → T.toFun i (x, 0) ∈ V := fun i x hx h1 =>
      PlumbedDiscs.mem_of_collar hsw (T.isPreconnected_kept_inner i) (T.kept_subset_closedBall i)
        (sub_lt_self 1 (sub_pos.2 T.tubeRadius_lt_radius))
        (fun y => T.mem_kept_of_le_norm)
        (fun y hy => (hX i y hy).1) (hC i) (hrim i) hx h1
    have htube : ∀ pq ∈ T.pairs, T.tube pq ⊆ V := fun pq h =>
      TubedDiscs.tube_subset_of_kept hsw hdisc h (disjoint_union_left.1 (hoff pq h)).1
    have hpun : ∀ pq ∈ T.pairs, T.punctured pq ⊆ V := fun pq h =>
      TubedDiscs.punctured_subset_of_tube hsw h (disjoint_union_left.1 (hoff pq h)).2 (htube pq h)
    refine IsStorey.stage T (fun i x hx => ?_) hC (fun pq h => ?_) hself ?_ ?_
    · refine ⟨fun hxX => ?_, fun h1 => Or.inl ((hX i x hx).2 h1)⟩
      rcases hxX with hxX | hxV
      · exact (hX i x hx).1 hxX
      · by_contra h1
        exact hxV (hdisc i x hx (lt_of_le_of_ne hx.1 h1))
    · exact disjoint_union_right.2 ⟨hoff pq h,
        disjoint_compl_right_iff_subset.2 (union_subset (htube pq h) (hpun pq h))⟩
    · rw [union_right_comm]
      exact ihA (fun A hA hd => hsw A hA (disjoint_union_right.1 hd).1) fun pq δ hδ =>
        TubedDiscs.exists_socket_mem hV true pq (hpun _ pq.2) hδ
    · rw [union_right_comm X, union_right_comm _ Vᶜ]
      exact ihB (fun A hA hd => hsw A hA (disjoint_union_right.1 (disjoint_union_right.1 hd).1).1)
        fun pq δ hδ => TubedDiscs.exists_socket_mem hV false pq (hpun _ pq.2) hδ

/-- **Null caps with the rest in the base.** Null homotopies off the base stay in `V`. -/
theorem HasNullCaps.union_compl_of_collar (hV : IsOpen V) {κ : Type u} {C : κ → ℂ × ℂ → M}
    (h : HasNullCaps J X C)
    (hsw : ∀ A : Set M, IsPreconnected A → Disjoint A X → (A ∩ V).Nonempty → A ⊆ V)
    (hrim : ∀ k, ∀ δ > (0 : ℝ), ∃ s ρ, ρ ∈ Ioo 0 δ ∧ C k (⟨s, 0⟩, ⟨ρ, 0⟩) ∈ V) :
    HasNullCaps J (X ∪ Vᶜ) C := by
  obtain ⟨n, P, S, hn, hS, hP⟩ := h
  set W' := (J.interior M \ (X ∪ Vᶜ)) \ storeyBody P S with hW'
  set W := (J.interior M \ X) \ storeyBody P S
  refine ⟨n, P, S, hn, hS.union_compl_of_collar hV hsw hrim, ?_⟩
  rw [← hW']
  intro d hd pq hpq hself x γ hγ
  have hsub : W' ⊆ W := fun y hy => ⟨⟨hy.1.1, fun h => hy.1.2 (Or.inl h)⟩, hy.2⟩
  obtain ⟨H⟩ := hP d hd pq hpq hself (inclusion hsub x)
    (γ.map (continuous_inclusion hsub)) fun t => hγ t
  have hHc : Continuous fun p : I × I => (H p : M) := continuous_subtype_val.comp H.continuous
  have hmem : ∀ p, (H p : M) ∈ W' := fun p => by
    refine ⟨⟨(H p).2.1.1, fun h => h.elim (H p).2.1.2 fun h => h ?_⟩, (H p).2.2⟩
    refine hsw (range fun p : I × I => (H p : M)) (isPreconnected_range hHc) ?_ ?_ ⟨p, rfl⟩
    · rw [disjoint_left]
      rintro _ ⟨q, rfl⟩
      exact (H q).2.1.2
    · refine ⟨_, ⟨(0, 0), rfl⟩, ?_⟩
      show (H (0, 0) : M) ∈ V
      rw [show (H (0, 0) : M) = (γ 0 : M) from congrArg Subtype.val (H.apply_zero 0), γ.source]
      exact not_not.1 fun hx => x.2.1.2 (Or.inr hx)
  exact ⟨{
    toFun := fun p => ⟨(H p : M), hmem p⟩
    continuous_toFun := hHc.subtype_mk _
    map_zero_left := fun t => Subtype.ext
      (show (H (0, t) : M) = (γ t : M) from congrArg Subtype.val (H.apply_zero t))
    map_one_left := fun t => Subtype.ext
      (show (H (1, t) : M) = (x : M) from congrArg Subtype.val (H.apply_one t))
    prop' := fun t s hs => Subtype.ext
      (show (H (t, s) : M) = (γ s : M) from congrArg Subtype.val (H.eq_fst t hs)) }⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- **A node state lives in one component.** A state in an open set is a state in a path
connected open subset. -/
theorem IsNodeState.exists_component {t : ℝ} (ht : 0 ≤ t) {β : ℂ × ℂ → M} {Y : Set M}
    (h : IsNodeState t β Y) (hY : IsOpen Y) :
    ∃ Y₀ ⊆ Y, IsOpen Y₀ ∧ IsPathConnected Y₀ ∧ IsNodeState t β Y₀ := by
  obtain ⟨C, η, ν, hη, hν, hC, hedge, ⟨ρ₀, hρ₀, hin⟩, hcaps⟩ := h
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 4) :=
    EuclideanHalfSpace.convex.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  let f : ℝ × ℝ × ℂ → M := fun p => stateCollar (C ()) η p.1 p.2.1 (StageEmbedding.stageFibre ν p.2.2)
  let K : Set (ℝ × ℝ × ℂ) := univ ×ˢ (Ioc 0 ρ₀ ×ˢ closedBall (0 : ℂ) t)
  have hf : Continuous f := by
    have hmk : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous
    have hw : Continuous fun p : ℝ × ℝ × ℂ => StageEmbedding.stageFibre ν p.2.2 :=
      hmk.comp ((Complex.continuous_im.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_const.mul (Complex.continuous_re.comp (continuous_snd.comp continuous_snd))))
    exact hC.contMDiff.continuous.comp
      ((hmk.comp (continuous_fst.prodMk
          (continuous_const.mul (Complex.continuous_re.comp hw)))).prodMk
        (hmk.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.mul (Complex.continuous_im.comp hw)))))
  have hKY : f '' K ⊆ Y := by
    rintro _ ⟨p, ⟨-, hρ, hw⟩, rfl⟩
    exact hin _ _ _ hρ (mem_closedBall_zero_iff.1 hw)
  set p₀ : ℝ × ℝ × ℂ := (0, ρ₀, 0) with hp₀
  have hp₀K : p₀ ∈ K :=
    ⟨mem_univ _, ⟨hρ₀, le_rfl⟩, mem_closedBall_zero_iff.2 (by simpa [hp₀] using ht)⟩
  have hpY : f p₀ ∈ Y := hKY ⟨p₀, hp₀K, rfl⟩
  set Y₀ := connectedComponentIn Y (f p₀)
  have hsub : Y₀ ⊆ Y := connectedComponentIn_subset _ _
  have hopen : IsOpen Y₀ := hY.connectedComponentIn
  have hKY₀ : f '' K ⊆ Y₀ :=
    (((convex_univ.prod ((convex_Ioc 0 ρ₀).prod (convex_closedBall 0 t))).isPreconnected).image _
      hf.continuousOn).subset_connectedComponentIn ⟨p₀, hp₀K, rfl⟩ hKY
  have hcaps' := hcaps.union_compl_of_collar hopen (fun A hA hd ⟨y, hyA, hy⟩ => by
      rw [show Y₀ = connectedComponentIn Y y from connectedComponentIn_eq hy]
      exact hA.subset_connectedComponentIn hyA (disjoint_compl_right_iff_subset.1 hd))
    fun k δ hδ => ⟨0, min ρ₀ (δ / 2),
      ⟨lt_min hρ₀ (half_pos hδ), (min_le_right _ _).trans_lt (half_lt_self hδ)⟩,
      hKY₀ ⟨(0, min ρ₀ (δ / 2), 0), ⟨mem_univ _, ⟨lt_min hρ₀ (half_pos hδ), min_le_left _ _⟩,
        mem_closedBall_zero_iff.2 (by simpa using ht)⟩, by simp [f, stateCollar, StageEmbedding.stageFibre]⟩⟩
  rw [union_eq_self_of_subset_left (compl_subset_compl.2 hsub)] at hcaps'
  exact ⟨Y₀, hsub, hopen,
    hopen.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hpY),
    C, η, ν, hη, hν, hC, fun s w hw => ⟨(hedge s w hw).1, fun h => (hedge s w hw).2 (hsub h)⟩,
    ⟨ρ₀, hρ₀, fun s ρ w h1 h2 =>
      hKY₀ ⟨(s, ρ, w), ⟨mem_univ _, h1, mem_closedBall_zero_iff.2 h2⟩, rfl⟩⟩, hcaps'⟩

end DiscEmbedding
