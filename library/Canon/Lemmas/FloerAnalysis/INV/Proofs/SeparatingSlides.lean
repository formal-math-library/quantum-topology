/-
The separating circles of a pointed family carried to small circles about basepoints.
-/
import Canon.Lemmas.FloerAnalysis.INV.PieceSides
import Canon.Lemmas.FloerAnalysis.INV.PieceSlides
import Canon.Lemmas.FloerAnalysis.INV.Proofs.CircleSeparates
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PieceModelExists

/-!
# The separating circles become small circles

Of the `g + m` circles of a pointed family with `m + 1` basepoints on a surface of genus `g`, some
`g` do not separate.  The others are carried one after the other to the boundaries of small discs
about the basepoints other than the first: the piece of a basepoint not yet treated has in its
boundary a circle not yet treated, which has the piece on one side only, since else one circle
more than the genus would not separate.

## Main results

* `FloerAnalysis.INV.exists_slides_to_small_circles`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g m d : ℕ} {w : Fin (m + 1) → S} {a : Fin d → Circle → S}
  {T : Finset (Fin d)}

omit [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] in
/-- The end of a chain of steps from a pointed family is pointed. -/
theorem isPointedFamily_of_reflTransGen {γ γ' : Fin d → Circle → S} (hγ : IsPointedFamily w γ)
    (h : Relation.ReflTransGen (IsFamilyStep w) γ γ') : IsPointedFamily w γ' := by
  induction h with
  | refl => exact hγ
  | tail _ h _ => exact h.2.1

omit [ConnectedSpace S] in
/-- A circle of a family outside a non-separating subfamily of `g` circles is at one puncture only
of a model of a piece which it bounds. -/
theorem idx_ne_idx_zero (hS : Surface.IsOfType S g 0 0) {γ : Fin d → Circle → S}
    (hγ : IsPointedFamily w γ) (hT : T.card = g)
    (hTc : IsPreconnected (⋃ l ∈ T, range (γ l))ᶜ) {j : Fin (m + 1)} {N : ℕ} {f : ℂ → S}
    {idx : ℕ → Fin d} (h : IsPieceModel w γ j N f idx) (hi : idx 0 ∉ T) {l : ℕ} (hl : 1 ≤ l)
    (hlN : l ≤ N) : idx l ≠ idx 0 := by
  intro he
  set i := idx 0
  set P := connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)
  have hop : IsOpen (P ∪ range (γ i)) := h.isOpen_union_range hγ (Nat.zero_le N) hlN
    (by omega) he.symm
  have hdis : ∀ l ∈ T, Disjoint (range (γ l)) (range (γ i)) := fun l hl =>
    hγ.disjoint fun e => hi (e ▸ hl)
  let σ : Fin g → Fin d := T.orderEmbOfFin hT
  have hσ : range σ = ↑T := T.range_orderEmbOfFin hT
  have hU : (⋃ l ∈ T, range (γ l)) = ⋃ q, range (γ (σ q)) := by
    rw [← biUnion_range (f := σ) (g := fun l => range (γ l)), hσ]
    rfl
  refine not_isPreconnected_compl_union hS (γ := fun q => γ (σ q))
    (fun q => hγ.isSmoothEmbedding _) (hγ.disjoint.comp_of_injective
      (T.orderEmbOfFin hT).injective) (hγ.isSmoothEmbedding i) (fun q =>
        hdis _ (T.orderEmbOfFin_mem hT q)) ?_
  rw [compl_union, ← sdiff_eq, ← hU]
  have hPsub : P ⊆ (⋃ l, range (γ l))ᶜ := connectedComponentIn_subset _ _
  refine BP.isPreconnected_diff_of_neighbourhood hTc
    (isCompact_range (hγ.isSmoothEmbedding i).isEmbedding.continuous).isClosed hop
    subset_union_right (fun y hy hyT => ?_) ?_
  · obtain ⟨l', hl', hyl⟩ := mem_iUnion₂.1 hyT
    rcases hy with hy | hy
    · exact hPsub hy (mem_iUnion.2 ⟨l', hyl⟩)
    · exact disjoint_left.1 (hdis l' hl') hyl hy
  · rw [union_sdiff_right, sdiff_eq_left.2 (disjoint_left.2 fun y hy hyi =>
      hPsub hy (mem_iUnion.2 ⟨i, hyi⟩))]
    exact isPreconnected_connectedComponentIn

variable {V : Fin m → Set S}

/-- What holds when the circles at the indices `c j`, `j ∈ J`, have become small: `γ` is pointed,
keeps the circles of `T`, and the circles at these indices bound discs in the neighbourhoods `V j`
which no circle meets. -/
structure IsPartlySmall (w : Fin (m + 1) → S) (a : Fin d → Circle → S) (T : Finset (Fin d))
    (V : Fin m → Set S) (J : Finset (Fin m)) (γ : Fin d → Circle → S) (c : Fin m → Fin d) :
    Prop where
  reflTransGen : Relation.ReflTransGen (IsFamilyStep w) a γ
  isPointedFamily : IsPointedFamily w γ
  range_eq : ∀ l ∈ T, range (γ l) = range (a l)
  notMem : ∀ j ∈ J, c j ∉ T
  injOn : InjOn c J
  exists_disc : ∀ j ∈ J, ∃ ψ O, BP.IsDisc ψ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ ψ 0 = w j.succ ∧
    ψ '' closedBall 0 2 ⊆ V j ∧ range (γ (c j)) = ψ '' sphere 0 1 ∧
    ∀ l, Disjoint (ψ '' ball 0 1) (range (γ l))

/-- One more basepoint gets its small circle. -/
theorem IsPartlySmall.exists_insert (hS : Surface.IsOfType S g 0 0) (hT : T.card = g)
    (hTc : IsPreconnected (⋃ l ∈ T, range (a l))ᶜ)
    (hV : ∀ j, V j ∈ 𝓝 (w j.succ)) (hVd : Pairwise fun j j' => Disjoint (V j) (V j'))
    (hVT : ∀ j, Disjoint (V j) (⋃ l ∈ T, range (a l))) (hV0 : ∀ j, w 0 ∉ V j)
    (hmodel : ∀ γ : Fin d → Circle → S, IsPointedFamily w γ → ∀ (j : Fin (m + 1)) (i : Fin d),
      (closure (connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)) ∩ range (γ i)).Nonempty →
        ∃ N f idx, IsPieceModel w γ j N f idx ∧ idx 0 = i)
    {J : Finset (Fin m)} {γ : Fin d → Circle → S} {c : Fin m → Fin d}
    (h : IsPartlySmall w a T V J γ c) {j : Fin m} (hj : j ∉ J) :
    ∃ γ' c', IsPartlySmall w a T V (insert j J) γ' c' := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hγ := h.isPointedFamily
  set Γ : Set S := ⋃ l, range (γ l)
  set ΓT : Set S := ⋃ l ∈ T, range (a l)
  have hΓT : ΓT = ⋃ l ∈ T, range (γ l) := iUnion₂_congr fun l hl => (h.range_eq l hl).symm
  choose! ψ O hψ hO hψ0 hψV hψr hψd using h.exists_disc
  have hcont : ∀ q ∈ J, ∀ s ≤ (2 : ℝ), ContinuousOn (ψ q) (closedBall 0 s) := fun q hq s hs =>
    (hψ q hq).contMDiffOn.continuousOn.mono ((closedBall_subset_closedBall hs).trans (hO q hq))
  -- the surface off the kept circles and the small discs is connected
  have hΩ : ∀ K ⊆ J, IsPreconnected (ΓTᶜ \ ⋃ q ∈ K, ψ q '' closedBall 0 1) := by
    intro K
    induction K using Finset.induction with
    | empty => intro; simpa using hTc
    | insert q K hqK ih =>
      intro hK
      rw [Finset.insert_subset_iff] at hK
      rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
      refine (hψ q hK.1).isPreconnected_diff_image_closedBall zero_le_one one_lt_two
        (ball_subset_closedBall.trans (hO q hK.1)) (ih hK.2) ?_
      intro y hy
      have hyV : y ∈ V q := hψV q hK.1 (image_mono ball_subset_closedBall hy)
      refine ⟨disjoint_left.1 (hVT q) hyV, fun hy' => ?_⟩
      obtain ⟨q', hq', hyq'⟩ := mem_iUnion₂.1 hy'
      exact disjoint_left.1 (hVd (fun e => hqK (e ▸ hq') : q ≠ q')) hyV
        (hψV q' (hK.2 hq') (image_mono (closedBall_subset_closedBall one_le_two) hyq'))
  set Ω : Set S := ΓTᶜ \ ⋃ q ∈ J, ψ q '' closedBall 0 1
  set P : Set S := connectedComponentIn Γᶜ (w j.succ)
  have hPΓ : P ⊆ Γᶜ := connectedComponentIn_subset _ _
  have huniq : ∀ n, w n ∈ P → n = j.succ := fun n hn =>
    (hγ.component (w j.succ) (hγ.notMem _)).unique hn (mem_connectedComponentIn (hγ.notMem _))
  have hPΩ : P ⊆ Ω := by
    intro y hy
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [hΓT] at h'
      obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h'
      exact hPΓ hy (mem_iUnion.2 ⟨l, hl⟩)
    obtain ⟨q, hq, z, hz, rfl⟩ := mem_iUnion₂.1 h'
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with e | hlt
    · exact hPΓ hy (mem_iUnion.2 ⟨c q,
        (hψr q hq).symm.subset ⟨z, mem_sphere_zero_iff_norm.2 e, rfl⟩⟩)
    · have hball : ψ q '' ball 0 1 ⊆ Γᶜ := fun x hx hxΓ => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hxΓ
        exact disjoint_left.1 (hψd q hq l) hx hl
      have hz' : ψ q z ∈ ψ q '' ball 0 1 := ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
      have hmem := ((convex_ball (0 : ℂ) 1).isPreconnected.image _
        ((hcont q hq 1 one_le_two).mono ball_subset_closedBall)).subset_connectedComponentIn
          hz' hball ⟨0, mem_ball_self one_pos, hψ0 q hq⟩
      rw [← connectedComponentIn_eq hy] at hmem
      exact hj (Fin.succ_injective _ (huniq _ hmem) ▸ hq)
  have hw0 : w 0 ∈ Ω := by
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [hΓT] at h'
      obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h'
      exact hγ.notMem 0 (mem_iUnion.2 ⟨l, hl⟩)
    · obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 h'
      exact hV0 q (hψV q hq (image_mono (closedBall_subset_closedBall one_le_two) hy))
  have hΓc : IsClosed Γ := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (hγ.isSmoothEmbedding l).isEmbedding.continuous).isClosed
  -- a circle in the boundary of the piece
  obtain ⟨y, hyΩ, hyP, hyP'⟩ : ∃ y ∈ Ω, y ∈ closure P ∧ y ∉ P := by
    by_contra hall
    push Not at hall
    have hsub : Ω ⊆ P := (hΩ J subset_rfl).subset_left_of_subset_union
      hΓc.isOpen_compl.connectedComponentIn isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure)
      (fun z hz => (em (z ∈ closure P)).imp (hall z hz) fun h' => h')
      ⟨w j.succ, hPΩ (mem_connectedComponentIn (hγ.notMem _)),
        mem_connectedComponentIn (hγ.notMem _)⟩
    exact Fin.succ_ne_zero j (huniq 0 (hsub hw0)).symm
  have hyΓ : y ∈ Γ := by
    by_contra hyΓ
    exact hyP' (closure_connectedComponentIn_inter_subset (hγ.notMem _) ⟨hyP, hyΓ⟩)
  obtain ⟨i, hyi⟩ := mem_iUnion.1 hyΓ
  have hiT : i ∉ T := fun hi => hyΩ.1 (hΓT.symm.subset (mem_iUnion₂.2 ⟨i, hi, hyi⟩))
  have hiJ : ∀ q ∈ J, c q ≠ i := by
    rintro q hq rfl
    exact hyΩ.2 (mem_iUnion₂.2 ⟨q, hq,
      image_mono sphere_subset_closedBall ((hψr q hq).subset hyi)⟩)
  obtain ⟨N, f, idx, hmod, rfl⟩ := hmodel γ hγ j.succ i ⟨y, hyP, hyi⟩
  obtain ⟨γ', φ, O', hφ, hO', hφ0, hφsub, hsteps, hrest, hφr⟩ := hmod.exists_slides hγ
    (fun l h1 h2 => idx_ne_idx_zero hS hγ hT (hΓT ▸ hTc) hmod hiT h1 h2) (hV j)
  have hsteps' : Relation.ReflTransGen (IsFamilyStep w) γ γ' :=
    Relation.ReflTransGen.mono
      (p := IsFamilyStep w) (fun _ _ h' => IsFamilyStepOff.isFamilyStep h') _ _ hsteps
  have hφV : φ '' closedBall 0 2 ⊆ V j := hφsub.trans inter_subset_left
  refine ⟨γ', update c j (idx 0), h.reflTransGen.trans hsteps',
    isPointedFamily_of_reflTransGen hγ hsteps', fun l hl => ?_, fun q hq => ?_, ?_, fun q hq => ?_⟩
  · rw [hrest l (fun e => hiT (e ▸ hl)), h.range_eq l hl]
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · rwa [update_self]
    · have hqj : q ≠ j := fun e => hj (e ▸ hq)
      rw [update_of_ne hqj]
      exact h.notMem q hq
  · intro q hq q' hq' e
    rw [Finset.coe_insert] at hq hq'
    rcases eq_or_ne q j with h1 | h1 <;> rcases eq_or_ne q' j with h2 | h2
    · exact h1.trans h2.symm
    · rw [h1, update_self, update_of_ne h2] at e
      exact absurd e.symm (hiJ q' (hq'.resolve_left h2))
    · rw [h2, update_self, update_of_ne h1] at e
      exact absurd e (hiJ q (hq.resolve_left h1))
    · rw [update_of_ne h1, update_of_ne h2] at e
      exact h.injOn (hq.resolve_left h1) (hq'.resolve_left h2) e
  rcases Finset.mem_insert.1 hq with rfl | hq
  · refine ⟨φ, O', hφ, hO', hφ0, hφV, by rw [update_self]; exact hφr, fun l => ?_⟩
    rcases eq_or_ne l (idx 0) with rfl | hl
    · rw [hφr, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
      have := hφ.injOn (hO' (closedBall_subset_closedBall one_le_two (sphere_subset_closedBall hz')))
        (hO' (closedBall_subset_closedBall one_le_two (ball_subset_closedBall hz))) e
      rw [this, mem_sphere_zero_iff_norm] at hz'
      rw [mem_ball_zero_iff] at hz
      linarith
    · rw [hrest l hl, disjoint_left]
      intro x hx hxl
      exact hPΓ (hφsub (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall one_le_two)) hx)).2 (mem_iUnion.2 ⟨l, hxl⟩)
  · have hqj : q ≠ j := fun e => hj (e ▸ hq)
    refine ⟨ψ q, O q, hψ q hq, hO q hq, hψ0 q hq, hψV q hq, ?_, fun l => ?_⟩
    · rw [update_of_ne hqj, hrest _ (hiJ q hq), hψr q hq]
    rcases eq_or_ne l (idx 0) with rfl | hl
    · rw [hφr]
      exact (hVd hqj).mono ((image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall one_le_two))).trans (hψV q hq))
        ((image_mono (sphere_subset_closedBall.trans
          (closedBall_subset_closedBall one_le_two))).trans hφV)
    · rw [hrest l hl]
      exact hψd q hq l

/-- Given models of the pieces, isotopies and handleslides off the basepoints turn all but `g`
circles of a pointed family into small circles about the basepoints but the first. -/
theorem exists_slides_to_small_circles_of_pieceModel (hS : Surface.IsOfType S g 0 0)
    (hd : d = g + m) (hw : Injective w) (ha : IsPointedFamily w a) {U : Fin (m + 1) → Set S}
    (hU : ∀ i, U i ∈ 𝓝 (w i))
    (hmodel : ∀ γ : Fin d → Circle → S, IsPointedFamily w γ → ∀ (j : Fin (m + 1)) (i : Fin d),
      (closure (connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)) ∩ range (γ i)).Nonempty →
        ∃ N f idx, IsPieceModel w γ j N f idx ∧ idx 0 = i) :
    ∃ (a' : Fin d → Circle → S) (e : Fin g ⊕ Fin m ≃ Fin d),
      Relation.ReflTransGen (IsFamilyStep w) a a' ∧
      (∀ i, range (a' (e (.inl i))) = range (a (e (.inl i)))) ∧
      IsPreconnected (⋃ i, range (a (e (.inl i))))ᶜ ∧
      ∀ j : Fin m, ∃ ψ O, BP.IsDisc ψ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ ψ 0 = w j.succ ∧
        ψ '' closedBall 0 2 ⊆ U j.succ ∧ range (a' (e (.inr j))) = ψ '' sphere 0 1 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨T, hT, hTc⟩ := exists_subfamily_isPreconnected_compl
    (fun l => (isCompact_range (ha.isSmoothEmbedding l).isEmbedding.continuous).isClosed)
    (fun l => by
      have h1 := dense_compl_iUnion_range (c := fun _ : Fin 1 => a l)
        (Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => ha.isSmoothEmbedding l)
          fun i i' hii => absurd (Subsingleton.elim i i') hii)
      rwa [iUnion_const] at h1)
    ha.disjoint (W := Finset.univ.image w)
    (fun x hx => by
      obtain ⟨n, hn, -⟩ := ha.component x hx
      exact ⟨w n, Finset.mem_image_of_mem w (Finset.mem_univ n), hn⟩)
    (m := g) (by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (m + 1)))) (f := w)
      simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
      omega)
  -- separated neighbourhoods off the kept circles
  obtain ⟨O, hO, hOd⟩ := Set.Finite.t2_separation (finite_range w)
  set ΓT : Set S := ⋃ l ∈ T, range (a l)
  have hΓTc : IsClosed ΓT := T.finite_toSet.isClosed_biUnion fun l _ =>
    (isCompact_range (ha.isSmoothEmbedding l).isEmbedding.continuous).isClosed
  set V : Fin m → Set S := fun j => U j.succ ∩ O (w j.succ) ∩ ΓTᶜ
  have hV : ∀ j, V j ∈ 𝓝 (w j.succ) := fun j =>
    Filter.inter_mem (Filter.inter_mem (hU _) ((hO _).2.mem_nhds (hO _).1))
      (hΓTc.isOpen_compl.mem_nhds fun h => by
        obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h
        exact ha.notMem _ (mem_iUnion.2 ⟨l, hl⟩))
  have hOw : ∀ n n', n ≠ n' → Disjoint (O (w n)) (O (w n')) := fun n n' hne =>
    hOd (mem_range_self n) (mem_range_self n') (hw.ne hne)
  have hVd : Pairwise fun j j' => Disjoint (V j) (V j') := fun j j' hne =>
    (hOw _ _ (fun e => hne (Fin.succ_injective _ e))).mono (fun x hx => hx.1.2) fun x hx => hx.1.2
  have hV0 : ∀ j, w 0 ∉ V j := fun j hx =>
    disjoint_left.1 (hOw _ _ (Fin.succ_ne_zero j)) hx.1.2 (hO (w 0)).1
  have hVT : ∀ j, Disjoint (V j) ΓT := fun j => disjoint_left.2 fun x hx => hx.2
  have key : ∀ J : Finset (Fin m), ∃ γ c, IsPartlySmall w a T V J γ c := by
    intro J
    induction J using Finset.induction with
    | empty =>
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        exact ⟨a, finZeroElim, .refl, ha, fun _ _ => rfl, fun j => j.elim0, fun j => j.elim0,
          fun j => j.elim0⟩
      · exact ⟨a, fun _ => ⟨0, by omega⟩, .refl, ha, fun _ _ => rfl, by simp, by simp, by simp⟩
    | insert j J hj ih =>
      obtain ⟨γ, c, h⟩ := ih
      exact h.exists_insert hS hT hTc hV hVd hVT hV0 hmodel hj
  obtain ⟨γ, c, h⟩ := key Finset.univ
  let e₀ : Fin g ⊕ Fin m → Fin d := Sum.elim (T.orderEmbOfFin hT) c
  have he₀ : Bijective e₀ := by
    refine (Fintype.bijective_iff_injective_and_card e₀).2 ⟨?_, by simp [hd]⟩
    refine (T.orderEmbOfFin hT).injective.sumElim (fun x y hxy => h.injOn (by simp) (by simp) hxy)
      fun x y hxy => h.notMem y (Finset.mem_univ y) (hxy ▸ T.orderEmbOfFin_mem hT x)
  refine ⟨γ, Equiv.ofBijective e₀ he₀, h.reflTransGen, fun i => ?_, ?_, fun j => ?_⟩
  · exact h.range_eq _ (T.orderEmbOfFin_mem hT i)
  · have hU' : (⋃ i, range (a (Equiv.ofBijective e₀ he₀ (.inl i)))) = ΓT := by
      simp only [Equiv.ofBijective_apply, e₀, Sum.elim_inl, ΓT]
      rw [← biUnion_range (f := T.orderEmbOfFin hT) (g := fun l => range (a l)),
        T.range_orderEmbOfFin hT]
      rfl
    rw [hU']
    exact hTc
  · obtain ⟨ψ, O', hψ, hO', hψ0, hψV, hψr, -⟩ := h.exists_disc j (Finset.mem_univ j)
    exact ⟨ψ, O', hψ, hO', hψ0, hψV.trans fun x hx => hx.1.1, hψr⟩

/-- Isotopies and handleslides off the basepoints turn all but `g` circles of a pointed family,
which together do not separate, into small circles about the basepoints but the first. -/
theorem exists_slides_to_small_circles (hS : Surface.IsOfType S g 0 0) (hd : d = g + m)
    (hw : Injective w) (ha : IsPointedFamily w a) {U : Fin (m + 1) → Set S}
    (hU : ∀ i, U i ∈ 𝓝 (w i)) :
    ∃ (a' : Fin d → Circle → S) (e : Fin g ⊕ Fin m ≃ Fin d),
      Relation.ReflTransGen (IsFamilyStep w) a a' ∧
      (∀ i, range (a' (e (.inl i))) = range (a (e (.inl i)))) ∧
      IsPreconnected (⋃ i, range (a (e (.inl i))))ᶜ ∧
      ∀ j : Fin m, ∃ ψ O, BP.IsDisc ψ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ ψ 0 = w j.succ ∧
        ψ '' closedBall 0 2 ⊆ U j.succ ∧ range (a' (e (.inr j))) = ψ '' sphere 0 1 :=
  exists_slides_to_small_circles_of_pieceModel hS hd hw ha hU fun _ hγ j _ hi =>
    exists_pieceModel hS hd hγ j hi

end FloerAnalysis.INV
