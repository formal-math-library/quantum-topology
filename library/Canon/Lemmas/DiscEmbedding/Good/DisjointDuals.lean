import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources

/-!
# Disjoint dual discs

If from every dual system a dual disc can be taken away so that the curves of low tori stay
null-homotopic, then the tori of a dual system have dual discs with disjoint blocks, the curves
of low tori null-homotopic off all of them: each disc is made in the complement of those before,
at levels below theirs.

## Main results

* `DiscEmbedding.DualSystem.restrict`: the low tori in a smaller open set.
* `DiscEmbedding.exists_disjoint_dualDiscs_of_step`: the iteration.
-/

open Set Metric Function Complex Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {W W' : Set M} {ι : Type*}

/-- Shifting the levels of a tube gives a tube. -/
theorem IsTube.comp_add {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M} (h : IsTube J Λ R) (a : ℂ) :
    IsTube J Λ fun p => R (p.1, p.2 + a) := by
  have hd : ∀ p : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ => q + ((0 : ℂ), a))
      (ContinuousLinearMap.id ℝ (ℂ × ℂ)) p := fun p => (hasFDerivAt_id p).add_const _
  have he : (fun p : ℂ × ℂ => R (p.1, p.2 + a)) = R ∘ fun q => q + ((0 : ℂ), a) :=
    funext fun p => congrArg R (Prod.ext (by simp) rfl)
  rw [he]
  refine ⟨h.contMDiff.comp (contMDiff_iff_contDiff.2 (by fun_prop)), fun p => ?_,
    fun p => h.mem_interior _, fun p q => (h.eq_iff _ _).trans (by simp)⟩
  rw [mfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp))
    (hd p).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hd p).fderiv]
  exact (h.bijective_mfderiv _).comp bijective_id

namespace DualSystem

/-- The low tori of a dual system in a smaller open set, where their curves are null-homotopic. -/
def restrict (S : DualSystem J W ι) (hsub : W' ⊆ W) (N : ℝ) (hN : N ≤ 0)
    (hmem : ∀ k z w, w.re ≤ N → z ∉ gaussLattice → S.torus k (z, w) ∈ W')
    (hfst : ∀ k w, w.re ≤ N → IsNullIn W' (S.torus k) (Complex.I / 2) 1 w)
    (hsnd : ∀ k w, w.re ≤ N → IsNullIn W' (S.torus k) (1 / 2) Complex.I w) :
    DualSystem J W' ι where
  torus k p := S.torus k (p.1, p.2 + (N : ℂ))
  isTube k := (S.isTube k).comp_add _
  mem_iff k z w hw :=
    ⟨fun h => (S.mem_iff k z _ (by simp; linarith)).1 (hsub h),
      hmem k z _ (by simp; linarith)⟩
  thin K hK hKc := by
    obtain ⟨L, hL⟩ := S.thin K (hK.trans hsub) hKc
    exact ⟨L - N, fun i z w hw => hL i z _ (by simp; linarith)⟩
  eq_or_ne i k := (S.eq_or_ne i k).imp (fun h => funext fun p => congrFun h _)
    fun h p q hp => h (p.1, p.2 + (N : ℂ)) (q.1, q.2 + (N : ℂ)) (by simp; linarith)
  null_fst k w hw := hfst k (w + (N : ℂ)) (by simp; linarith)
  null_snd k w hw := hsnd k (w + (N : ℂ)) (by simp; linarith)

variable {S : DualSystem J W ι} {hsub : W' ⊆ W} {N : ℝ} {hN : N ≤ 0}
  {hmem : ∀ k z w, w.re ≤ N → z ∉ gaussLattice → S.torus k (z, w) ∈ W'}
  {hfst : ∀ k w, w.re ≤ N → IsNullIn W' (S.torus k) (Complex.I / 2) 1 w}
  {hsnd : ∀ k w, w.re ≤ N → IsNullIn W' (S.torus k) (1 / 2) Complex.I w}

/-- A dual disc of the low tori is one of the whole system. -/
def _root_.DiscEmbedding.DualDisc.ofRestrict {i : ι}
    (δ : DualDisc (S.restrict hsub N hN hmem hfst hsnd) i) : DualDisc S i where
  level := δ.level + N
  holeRadius := δ.holeRadius
  disc := δ.disc
  level_nonpos := by linarith [δ.level_nonpos]
  holeRadius_mem := δ.holeRadius_mem
  germ := by
    obtain ⟨r', hr', h⟩ := δ.germ
    refine ⟨r', hr', fun x v h1 h2 h3 => (h x v h1 h2 h3).trans ?_⟩
    show S.torus i (_, _) = _
    congr 2
    push_cast
    ring
  support_subset := δ.support_subset.trans hsub
  torus_mem z hz := by
    have h := δ.torus_mem z hz
    simpa [restrict] using h

/-- The block is the same. -/
theorem _root_.DiscEmbedding.DualDisc.block_ofRestrict {i : ι}
    (δ : DualDisc (S.restrict hsub N hN hmem hfst hsnd) i) : δ.ofRestrict.block = δ.block := by
  simp [DualDisc.block, DualDisc.hole, DualDisc.ofRestrict, restrict]

end DualSystem

variable [T2Space M] [IsManifold J 1 M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

omit [T2Space M] in
/-- A shift of the levels keeps the orientation. -/
theorem preservesAt_comp_add {R : ℂ × ℂ → M} (a : ℂ) {p : ℂ × ℂ}
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J R (p + ((0 : ℂ), a)))
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o R (p + ((0 : ℂ), a))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (fun q : ℂ × ℂ => R (q.1, q.2 + a)) p := by
  have hT : HasFDerivAt (fun q : ℂ × ℂ => q + ((0 : ℂ), a))
      (ContinuousLinearMap.id ℝ (ℂ × ℂ)) p := (hasFDerivAt_id p).add_const _
  have he : (fun q : ℂ × ℂ => R (q.1, q.2 + a)) = R ∘ fun q => q + ((0 : ℂ), a) :=
    funext fun q => congrArg R (Prod.ext (by simp) rfl)
  rw [he]
  obtain ⟨A, hA, hAo⟩ :=
    (Manifold.Orientation.ofModel (H := ℂ × ℂ) (I := 𝓘(ℝ, ℂ × ℂ)) ν).preservesAt_id p
  refine Manifold.Orientation.PreservesAt.comp h ⟨A, fun v => (hA v).trans ?_, hAo⟩ hd
    hT.differentiableAt.mdifferentiableAt
  rw [mfderiv_id, mfderiv_eq_fderiv, hT.fderiv]
  rfl

/-- **Disjoint dual discs**, given one step: a dual disc with the property `Q` whose removal
leaves the curves of low tori null-homotopic. -/
theorem exists_disjoint_dualDiscs_of_step [Fintype ι] [DecidableEq ι]
    {Q : PlumbedDiscs J M Unit → Prop} (step : ∀ (W' : Set M), IsOpen W' → W' ⊆ J.interior M → ∀ S' : DualSystem J W' ι,
      (∀ k p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (S'.torus k) p) →
      ∀ i, ∃ δ : DualDisc S' i, Q δ.disc ∧ ∃ N : ℝ, N ≤ 0 ∧
        ∀ k w, w.re ≤ N → IsNullIn (W' \ δ.block) (S'.torus k) (Complex.I / 2) 1 w ∧
          IsNullIn (W' \ δ.block) (S'.torus k) (1 / 2) Complex.I w)
    (hW : IsOpen W) (hWJ : W ⊆ J.interior M) (S : DualSystem J W ι)
    (hpos : ∀ k p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (S.torus k) p) :
    ∃ δ : ∀ i, DualDisc S i, (∀ i, Q (δ i).disc) ∧
      Pairwise (Disjoint on fun i => (δ i).block) ∧ ∃ N : ℝ, N ≤ 0 ∧
        (∀ k z w, w.re ≤ N → z ∉ gaussLattice → S.torus k (z, w) ∉ ⋃ i, (δ i).block) ∧
        ∀ k w, w.re ≤ N → IsNullIn (W \ ⋃ i, (δ i).block) (S.torus k) (Complex.I / 2) 1 w ∧
          IsNullIn (W \ ⋃ i, (δ i).block) (S.torus k) (1 / 2) Complex.I w := by
  suffices h : ∀ s : Finset ι, ∃ δ : ∀ i ∈ s, DualDisc S i,
      (∀ i hi, Q (δ i hi).disc) ∧
      (∀ i hi k hk, i ≠ k → Disjoint (δ i hi).block (δ k hk).block) ∧ ∃ N : ℝ, N ≤ 0 ∧
        (∀ k z w, w.re ≤ N → z ∉ gaussLattice → S.torus k (z, w) ∉ ⋃ i, ⋃ hi, (δ i hi).block) ∧
        (∀ i hi, N < (δ i hi).level) ∧
        ∀ k w, w.re ≤ N →
          IsNullIn (W \ ⋃ i, ⋃ hi, (δ i hi).block) (S.torus k) (Complex.I / 2) 1 w ∧
          IsNullIn (W \ ⋃ i, ⋃ hi, (δ i hi).block) (S.torus k) (1 / 2) Complex.I w by
    obtain ⟨δ, ho, hd, N, hN, hdeep, -, hnull⟩ := h Finset.univ
    have hU : (⋃ i, (δ i (Finset.mem_univ i)).block) = ⋃ i, ⋃ hi, (δ i hi).block := by
      simp only [Finset.mem_univ, iUnion_true]
    exact ⟨fun i => δ i (Finset.mem_univ i), fun i => ho i _, fun i k hik => hd i _ k _ hik,
      N, hN, hU ▸ hdeep, hU ▸ hnull⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd hi
      (Finset.notMem_empty i), fun i hi => absurd hi (Finset.notMem_empty i), 0, le_rfl,
      fun k z w _ _ => by simp, fun i hi => absurd hi (Finset.notMem_empty i),
      fun k w hw => ?_⟩
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, sdiff_empty]
    exact ⟨S.null_fst k w hw, S.null_snd k w hw⟩
  | insert i s his ih =>
    obtain ⟨δ, ho, hd, N, hN, hdeep, hlev, hnull⟩ := ih
    set B : Set M := ⋃ i, ⋃ hi, (δ i hi).block with hB
    have hBc : IsCompact B := by
      rw [hB, show (⋃ i, ⋃ hi, (δ i hi).block) = ⋃ p : {i // i ∈ s}, (δ p.1 p.2).block from
        (iUnion_subtype _ fun p => (δ p.1 p.2).block).symm]
      exact isCompact_iUnion fun p => (δ p.1 p.2).isCompact_block
    have hmem : ∀ k z w, w.re ≤ N → z ∉ gaussLattice → S.torus k (z, w) ∈ W \ B :=
      fun k z w hw hz => ⟨(S.mem_iff k z w (hw.trans hN)).2 hz, hdeep k z w hw hz⟩
    let S' := S.restrict (sdiff_subset : W \ B ⊆ W) N hN hmem (fun k w h => (hnull k w h).1)
      (fun k w h => (hnull k w h).2)
    have hW' : IsOpen (W \ B) := hW.sdiff hBc.isClosed
    obtain ⟨δ', ho', N', hN', hnull'⟩ := step _ hW' (sdiff_subset.trans hWJ) S'
      (fun k p => preservesAt_comp_add _ ((S.isTube k).contMDiff.mdifferentiableAt (by simp))
        (hpos k _)) i
    obtain ⟨N'', hN''⟩ := S'.exists_notMem_block δ'
    set L := min (min N' (N'' - 1)) (δ'.level - 1)
    have hblock : δ'.ofRestrict.block = δ'.block := DualDisc.block_ofRestrict δ'
    -- the new block misses the old ones: its hole is punctured outside `W`, at a deeper level
    have hdisj : ∀ j hj, Disjoint δ'.block (δ j hj).block := by
      intro j hj
      rw [disjoint_left]
      intro y hy hy'
      have hyB : y ∈ B := mem_iUnion₂.2 ⟨j, hj, hy'⟩
      rcases hy with hy | ⟨z, hz, rfl⟩
      · exact (δ'.support_subset hy).2 hyB
      · by_cases hzl : z = 0
        · subst hzl
          have hnW : S.torus i (0, (δ'.level : ℂ) + (N : ℂ)) ∉ W := fun h =>
            (S.mem_iff i 0 _ (by simp; linarith [δ'.level_nonpos])).1 h (zero_mem _)
          rcases hy' with h | ⟨z', hz', he⟩
          · exact hnW ((δ j hj).support_subset h)
          · have h2 := S.level_eq j i (z', ((δ j hj).level : ℂ)) (0, (δ'.level : ℂ) + (N : ℂ))
              (by simpa using (δ j hj).level_nonpos) he
            simp at h2
            linarith [hlev j hj, δ'.level_nonpos]
        · exact (δ'.mem_of_ne_zero (mem_closedBall_zero_iff.1 hz) hzl).2 hyB
    let δn : ∀ k ∈ insert i s, DualDisc S k := fun k hk =>
      if h : k = i then h ▸ δ'.ofRestrict else δ k ((Finset.mem_insert.1 hk).resolve_left h)
    have hni : δn i (Finset.mem_insert_self i s) = δ'.ofRestrict := by simp [δn]
    have hnold : ∀ k (hk : k ∈ s), δn k (Finset.mem_insert_of_mem hk) = δ k hk := fun k hk => by
      simp [δn, show k ≠ i from fun h => his (h ▸ hk)]
    have hU : (⋃ k, ⋃ hk, (δn k hk).block) = B ∪ δ'.block := by
      refine Subset.antisymm (iUnion₂_subset fun k hk => ?_) (union_subset ?_ ?_)
      · rcases Finset.mem_insert.1 hk with rfl | hk'
        · rw [hni, hblock]
          exact subset_union_right
        · rw [hnold k hk']
          exact subset_union_of_subset_left (subset_iUnion₂ (s := fun i hi => (δ i hi).block) k hk') _
      · refine iUnion₂_subset fun k hk => ?_
        rw [← hnold k hk]
        exact subset_iUnion₂ (s := fun k hk => (δn k hk).block) k (Finset.mem_insert_of_mem hk)
      · rw [← hblock, ← hni]
        exact subset_iUnion₂ (s := fun k hk => (δn k hk).block) i (Finset.mem_insert_self i s)
    refine ⟨δn, fun k hk => ?_, fun k hk l hl hkl => ?_, N + L, ?_, fun k z w hw hz => ?_,
      fun k hk => ?_, fun k w hw => ?_⟩
    · rcases Finset.mem_insert.1 hk with rfl | hk'
      · rw [hni]; exact ho'
      · rw [hnold k hk']; exact ho k hk'
    · rcases Finset.mem_insert.1 hk with rfl | hk' <;> rcases Finset.mem_insert.1 hl with rfl | hl'
      · exact absurd rfl hkl
      · rw [hni, hblock, hnold l hl']; exact hdisj l hl'
      · rw [hni, hblock, hnold k hk']; exact (hdisj k hk').symm
      · rw [hnold k hk', hnold l hl']; exact hd k hk' l hl' hkl
    · linarith [min_le_right (min N' (N'' - 1)) (δ'.level - 1), δ'.level_nonpos]
    · rw [hU]
      have hwN : (w - (N : ℂ)).re ≤ L := by simp; linarith
      rintro (h | h)
      · exact hdeep k z w (by linarith [min_le_right (min N' (N'' - 1)) (δ'.level - 1),
          δ'.level_nonpos]) hz h
      · refine hN'' k z (w - (N : ℂ)) ?_ hz (by simpa [S', DualSystem.restrict] using h)
        linarith [(min_le_left (min N' (N'' - 1)) (δ'.level - 1)).trans (min_le_right _ _)]
    · rcases Finset.mem_insert.1 hk with rfl | hk'
      · rw [hni]
        simp only [DualDisc.ofRestrict]
        linarith [min_le_right (min N' (N'' - 1)) (δ'.level - 1)]
      · rw [hnold k hk']
        linarith [hlev k hk', min_le_right (min N' (N'' - 1)) (δ'.level - 1), δ'.level_nonpos]
    · rw [hU, ← Set.sdiff_sdiff]
      have h := hnull' k (w - (N : ℂ)) (by
        simp
        linarith [(min_le_left (min N' (N'' - 1)) (δ'.level - 1)).trans (min_le_left _ _)])
      have he : ∀ c d : ℂ, IsNullIn ((W \ B) \ δ'.block) (S'.torus k) c d (w - (N : ℂ)) →
          IsNullIn ((W \ B) \ δ'.block) (S.torus k) c d w := fun c d ⟨γ, hγ, hn⟩ =>
        ⟨γ, fun s => (hγ s).trans (by simp [S', DualSystem.restrict]), hn⟩
      exact ⟨he _ _ h.1, he _ _ h.2⟩

end DiscEmbedding
