/-
Open sets with null loops are joined into a connected one.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.ThinSurfaces
import Canon.Lemmas.DiscEmbedding.Good.SeparatedPiece
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Canon.Lemmas.Manifold.MovePoints

/-!
# Joining pieces with null loops

In a four-manifold let `W` be open and connected, `O i` disjoint connected open subsets of it
whose loops die in `W`, and `Q i` compact sets covered by surfaces whose parts in `W` lie in
`O i` and have finitely many connected pieces.  A point of each `O i` off all the `Q i` is moved
into one chart off them, so the image of the chart is a simply connected open set which meets
every `O i`.  Inside each `O i` the pieces are tied to that point by paths off a segment of the
chart, and `exists_isOpen_union_loops_null` gives an open set whose loops die, which holds the
parts of the `O i` near the `Q i` and has all pieces in one path component.

## Main results

* `DiscEmbedding.exists_segments_off_surfaces`: directions whose rays miss surfaces.
* `DiscEmbedding.exists_isOpen_join_loops_null`: the open set.
-/

open Set Function Metric Module Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- **Rays off surfaces.** From every point leave any number of rays which miss given surfaces
apart from that point and meet one another nowhere else. -/
theorem exists_segments_off_surfaces {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {ι : Type*} [Countable ι] (hdim : 3 < finrank ℝ F) {g : ι → ℂ → F}
    {D : ι → Set ℂ} (hg : ∀ i, ∀ r ∈ D i, ContDiffAt ℝ 1 (g i) r) {s : Set F}
    (hs : s ⊆ ⋃ i, g i '' D i) (x : F) (n : ℕ) :
    ∃ v : Fin n → F, (∀ j, ∀ t : ℝ, 0 < t → x + t • v j ∉ s) ∧
      ∀ j k, ∀ t t' : ℝ, 0 < t → 0 < t' → t • v j = t' • v k → j = k ∧ t = t' := by
  have : Nontrivial F := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  let bad : (Fin n × ι) ⊕ Unit → Set F := Sum.elim
    (fun p => (fun q : ℝ × ℂ => q.1 • (g p.2 q.2 - x) - (p.1 : ℝ) • u) '' (univ ×ˢ D p.2))
    fun _ => (fun z : ℂ => z.re • u) '' univ
  have hdimH : ∀ a, dimH (bad a) < (finrank ℝ F : ℕ) := by
    rintro (⟨j, i⟩ | _)
    · refine (Port.dimH_image_le_of_contDiffAt fun q hq => ?_).trans_lt ?_
      · exact (contDiffAt_fst.smul (((hg i q.2 hq.2).comp q contDiffAt_snd).sub
          contDiffAt_const)).sub contDiffAt_const
      · rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
        exact_mod_cast hdim
    · refine (Port.dimH_image_le_of_contDiffAt fun z _ => ?_).trans_lt ?_
      · exact Complex.reCLM.contDiff.contDiffAt.smul contDiffAt_const
      · rw [Complex.finrank_real_complex]
        exact_mod_cast lt_of_le_of_lt (by norm_num : 2 ≤ 3) hdim
  obtain ⟨w, hw⟩ := (Port.dense_compl_iUnion_of_dimH_lt hdimH).nonempty
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hw
  refine ⟨fun j => w + (j : ℝ) • u, fun j t ht hmem => ?_, fun j k t t' ht ht' he => ?_⟩
  · obtain ⟨i, r, hr, he⟩ := mem_iUnion.1 (hs hmem)
    refine hw (Sum.inl (j, i)) ⟨(t⁻¹, r), ⟨mem_univ _, hr⟩, ?_⟩
    simp only [he, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      add_sub_cancel_right]
  · have h : (t - t') • w = (t' * (k : ℝ) - t * (j : ℝ)) • u := by
      simp only [smul_add, smul_smul] at he
      rw [sub_smul, sub_smul]
      linear_combination (norm := abel) he
    obtain rfl | htt := eq_or_ne t t'
    · rw [sub_self, zero_smul, eq_comm, smul_eq_zero] at h
      have h' : (j : ℝ) = k := by
        have := h.resolve_right hu
        nlinarith
      exact ⟨Fin.ext (by exact_mod_cast h'), rfl⟩
    · refine absurd ?_ (hw (Sum.inr ()))
      refine ⟨(((t - t')⁻¹ * (t' * (k : ℝ) - t * (j : ℝ)) : ℝ) : ℂ), mem_univ _, ?_⟩
      simp only [Complex.ofReal_re]
      rw [← smul_smul, ← h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 htt), one_smul]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]

/-- **Joining open sets with null loops.**  Disjoint connected open subsets `O i` of `W` with
loops dying there, holding the finitely many pieces in `W` of compact surfaces `Q i`, give an
open subset with loops dying in `W` which holds what the `O i` have near the `Q i` and in which
all the pieces lie in one path component. -/
theorem exists_isOpen_join_loops_null (hdim : finrank ℝ EM = 4) {ι : Type*} [Finite ι]
    {W : Set M} (hW : IsOpen W) (hWc : IsPathConnected W) (hWi : W ⊆ J.interior M)
    {O Q : ι → Set M} (hO : ∀ i, IsOpen (O i)) (hOc : ∀ i, IsPathConnected (O i))
    (hOW : ∀ i, O i ⊆ W)
    (hOn : ∀ i (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ O i) → c.Homotopic (Path.refl x))
    (hOd : Pairwise (Disjoint on O)) (hQ : ∀ i, IsCompact (Q i))
    (hQs : ∀ i, IsSurfaceCovered J (Q i)) (hQO : ∀ i, Q i ∩ W ⊆ O i)
    (hC : ∀ i, ∃ (m : ℕ) (C : Fin m → Set M),
      (∀ k, IsPreconnected (C k)) ∧ Q i ∩ W = ⋃ k, C k) :
    ∃ N V k₀, IsOpen N ∧ IsOpen V ∧ V ⊆ W ∧ ⋃ i, Q i ⊆ N ∧ (∀ i, N ∩ O i ⊆ V) ∧ k₀ ∈ V ∧
      (⋃ i, Q i) ∩ W ⊆ pathComponentIn V k₀ ∧
        ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ V) → c.Homotopic (Path.refl x) := by
  classical
  have h3 : 3 < finrank ℝ EM := by omega
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  have : LocallyPathConnectedSpace M :=
    ⟨fun x => (Filter.hasBasis_self).2 fun A hA => by
      obtain ⟨B, hBA, hB, hxB, hBs⟩ := Port.exists_isOpen_isSimplyConnected_subset J x A hA
      exact ⟨B, hB.mem_nhds hxB, hBs.isPathConnected, hBA⟩⟩
  have : Countable ι := Finite.to_countable
  choose m C hCpre hCeq using hC
  -- points of the `O i` off all surfaces, moved into one chart
  set T := ⋃ i, Q i
  have hTc : IsClosed T := isClosed_iUnion_of_finite fun i => (hQ i).isClosed
  obtain ⟨S, hS, hSo, hSm, hST⟩ := (IsSurfaceCovered.iUnion hQs).exists_family
  have hdiff : ∀ {A : Set M}, IsOpen A → A ⊆ W → IsPathConnected A → IsPathConnected (A \ T) :=
    fun {A} hA hAW hAc =>
      isPathConnected_diff_surfaces h3 hSo hSm hTc hST hA (fun x hx => hWi (hAW hx)) hAc
  choose a haO haT using fun i => (hdiff (hO i) (hOW i) (hOc i)).nonempty
  have hainj : Injective a := fun i j h => hOd.eq (not_disjoint_iff.2 ⟨a i, haO i, h ▸ haO j⟩)
  set W₀ := W \ T
  have hW₀ : IsOpen W₀ := hW.sdiff hTc
  have hW₀c : IsPathConnected W₀ := hdiff hW subset_rfl hWc
  obtain ⟨w₀, hw₀⟩ := hW₀c.nonempty
  obtain ⟨e, -, -, hes, het, -, hesymm, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := J)
      (toEuclidean : EM ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ EM))).symm (hWi hw₀.1)
      (hW₀.mem_nhds hw₀)
  have : Nontrivial (EuclideanSpace ℝ (Fin (finrank ℝ EM))) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (finrank ℝ EM)))
  let idx : ι → ℕ := fun i => Finite.equivFin ι i
  have hsymm : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding (by simp [het])
  have hmemW₀ : ∀ v, e.symm v ∈ W₀ := fun v => hes (e.map_target (het.symm ▸ mem_univ v))
  have hyinj : Injective fun i => e.symm ((idx i : ℝ) • v₀) := fun i j h => by
    have h' := smul_left_injective ℝ hv₀ (hsymm.injective h)
    exact (Finite.equivFin ι).injective (Fin.ext (by exact_mod_cast h'))
  obtain ⟨φ, hφ, hφW, -, -⟩ :=
    Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := J) (by omega) hW₀
      hW₀c.isConnected.isPreconnected (fun x hx => hWi hx.1) hyinj hainj (fun i => hmemW₀ _)
      fun i => ⟨hOW i (haO i), haT i⟩
  let ψ : EuclideanSpace ℝ (Fin (finrank ℝ EM)) → M := φ.toHomeomorph ∘ e.symm
  have hψ : IsOpenEmbedding ψ := φ.toHomeomorph.isOpenEmbedding.comp hsymm
  have hψW : ∀ v, ψ v ∈ W₀ := fun v => by
    by_contra h
    have h' := φ.injective (hφW _ h)
    exact h (show φ (e.symm v) ∈ W₀ from h'.symm ▸ hmemW₀ v)
  set B := range ψ
  have hB : IsOpen B := hψ.isOpen_range
  have hBs : IsSimplyConnected B := by
    have : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin (finrank ℝ EM)))) :=
      convex_univ.contractibleSpace univ_nonempty
    show IsSimplyConnected (range ψ)
    rw [← image_univ, hψ.isEmbedding.isSimplyConnected_image]
    exact SimplyConnectedSpace.ofContractible _
  have hBW : B ⊆ W := range_subset_iff.2 fun v => (hψW v).1
  have hBn : ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ B) → c.Homotopic (Path.refl x) :=
    fun x c hc => FundamentalGroup.homotopic_of_subset_isSimplyConnected hBs hBW c _ hc
      fun _ => by simpa using hc 0
  -- the segment
  set seg : ℝ → M := fun t => ψ (t • v₀) with hseg
  have hsegc : Continuous seg := hψ.continuous.comp (continuous_id.smul continuous_const)
  set K₀ := seg '' Icc 0 (Nat.card ι : ℝ)
  have hK₀ : IsCompact K₀ := isCompact_Icc.image hsegc
  have hK₀c : IsPathConnected K₀ :=
    ((convex_Icc _ _).isPathConnected ⟨0, le_rfl, Nat.cast_nonneg _⟩).image hsegc
  have hK₀B : K₀ ⊆ B := image_subset_iff.2 fun t _ => mem_range_self _
  have haK : ∀ i, a i ∈ K₀ := fun i => ⟨idx i, ⟨Nat.cast_nonneg _, by
    exact_mod_cast (Finite.equivFin ι i).2.le⟩, hφ i⟩
  have hK₀sm : ContMDiffOn 𝓘(ℝ, ℂ) J ∞ (fun z : ℂ => seg z.re) univ :=
    (φ.contMDiff.comp (hesymm.comp
      (Complex.reCLM.contDiff.smul contDiff_const).contMDiff)).contMDiffOn
  have hK₀T : K₀ ⊆ ⋃ _ : Unit, (fun z : ℂ => seg z.re) '' univ := by
    rintro _ ⟨t, -, rfl⟩
    exact mem_iUnion.2 ⟨(), (t : ℂ), mem_univ _, by simp⟩
  have hdiff' : ∀ {A : Set M}, IsOpen A → A ⊆ W → IsPathConnected A →
      IsPathConnected (A \ K₀) := fun {A} hA hAW hAc =>
    isPathConnected_diff_surfaces h3 (O := fun _ : Unit => univ) (fun _ => isOpen_univ)
      (fun _ => hK₀sm) hK₀.isClosed hK₀T hA (fun x hx => hWi (hAW hx)) hAc
  -- at each `a i` a short path off the segment, and from its end the connectors
  have hab : ∀ i, a i ∈ B ∩ O i := fun i => ⟨hK₀B (haK i), haO i⟩
  set E : ι → Set M := fun i => pathComponentIn (B ∩ O i) (a i) with hE
  have hEO : ∀ i, E i ⊆ B ∩ O i := fun i => pathComponentIn_subset
  choose b hbE hbK using fun i => (hdiff' (A := E i) ((hB.inter (hO i)).pathComponentIn _)
    ((hEO i).trans (inter_subset_left.trans hBW))
    (isPathConnected_pathComponentIn (hab i))).nonempty
  choose P hP using fun i =>
    (isPathConnected_pathComponentIn (hab i)).joinedIn _ (mem_pathComponentIn_self (hab i)) _
      (hbE i)
  have hR : ∀ i k, ∃ R : Set M, IsCompact R ∧ IsPreconnected R ∧ R ⊆ O i \ K₀ ∧
      ((C i k).Nonempty → b i ∈ R ∧ (C i k ∩ R).Nonempty) := fun i k => by
    rcases (C i k).eq_empty_or_nonempty with h | ⟨c, hc⟩
    · exact ⟨∅, isCompact_empty, isPreconnected_empty, empty_subset _,
        fun hne => absurd h hne.ne_empty⟩
    · have hcQ : c ∈ Q i ∩ W := (hCeq i).symm.subset (mem_iUnion.2 ⟨k, hc⟩)
      obtain ⟨p, hp⟩ := (hdiff' (hO i) (hOW i) (hOc i)).joinedIn _ ⟨(hEO i (hbE i)).2, hbK i⟩ c
        ⟨hQO i hcQ, fun hcK => by
          obtain ⟨v, hv⟩ := hK₀B hcK
          exact (hv ▸ hψW v).2 (mem_iUnion.2 ⟨i, hcQ.1⟩)⟩
      exact ⟨range p, isCompact_range p.continuous, isPreconnected_range p.continuous,
        range_subset_iff.2 hp, fun _ => ⟨⟨0, p.source⟩, c, hc, 1, p.target⟩⟩
  choose R hRc hRp hRO hRmeet using hR
  set K := K₀ ∪ ⋃ i, range (P i)
  have hKB : K ⊆ B := union_subset hK₀B
    (iUnion_subset fun i => range_subset_iff.2 fun t => (hEO i (hP i t)).1)
  obtain ⟨k₀, hk₀⟩ := hK₀c.nonempty
  have := interval_pathConnected.2
  have hKj : ∀ y ∈ K, JoinedIn K k₀ y := fun y hy => by
    rcases hy with hy | hy
    · exact (hK₀c.joinedIn _ hk₀ _ hy).mono subset_union_left
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ((hK₀c.joinedIn _ hk₀ _ (haK i)).mono subset_union_left).trans
        (((isPathConnected_range (P i).continuous).joinedIn _ ⟨0, (P i).source⟩ _ hi).mono
          ((subset_iUnion (fun i => range (P i)) i).trans subset_union_right))
  set Q' : ι → Set M := fun i => Q i ∪ ⋃ k, R i k
  have hQ'O : ∀ i, Q' i ∩ W ⊆ O i := by
    rintro i y ⟨hy | hy, hyW⟩
    · exact hQO i ⟨hy, hyW⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact (hRO i k hk).1
  obtain ⟨N₁, N, V₀, hV₀W, -, hN, hV₀, hKN, hNB, hQN, hNO, hn⟩ :=
    exists_isOpen_union_loops_null (K := K) (b := a) hB hBs.isPathConnected hBW hBn
      (hK₀.union (isCompact_iUnion fun i => isCompact_range (P i).continuous))
      (Q := Q') (fun i => (hQ i).union (isCompact_iUnion (hRc i))) hO hOc hOW hOn hOd hab
      fun i => by
        rintro y ⟨hyQ, hyK⟩
        have hyB := hKB hyK
        have hyO : y ∈ O i := hQ'O i ⟨hyQ, hBW hyB⟩
        rcases hyK with hy | hy
        · rcases hyQ with hyQ | hyQ
          · obtain ⟨v, rfl⟩ := hyB
            exact absurd (mem_iUnion.2 ⟨i, hyQ⟩) (hψW v).2
          · obtain ⟨k, hk⟩ := mem_iUnion.1 hyQ
            exact absurd hy (hRO i k hk).2
        · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
          obtain rfl : j = i :=
            hOd.eq (not_disjoint_iff.2 ⟨_, (hEO j (hP j t)).2, hyO⟩)
          exact hP j t
  -- the component of the segment holds all pieces
  set V := pathComponentIn V₀ k₀
  have hKV₀ : K ⊆ V₀ := fun y hy => hNB ⟨hKN hy, hKB hy⟩
  have hKV : K ⊆ V := fun y hy => (hKj y hy).mono hKV₀
  have hQV : ∀ i, Q' i ∩ W ⊆ V₀ := fun i y hy =>
    hNO i ⟨hQN (mem_iUnion.2 ⟨i, hy.1⟩), hQ'O i hy⟩
  have hgrow : ∀ {A : Set M}, IsPreconnected A → A ⊆ V₀ → (A ∩ V).Nonempty → A ⊆ V :=
    fun {A} hA hAV hne => by
      refine IsPreconnected.subset_left_of_subset_union (hV₀.pathComponentIn k₀)
        (isOpen_biUnion fun z _ => hV₀.pathComponentIn z)
        (v := ⋃ z ∈ V₀ \ V, pathComponentIn V₀ z) (disjoint_left.2 fun y hy hy' => ?_)
        (fun y hy => ?_) hne hA
      · obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.1 hy'
        exact hz.2 (JoinedIn.trans hy (JoinedIn.symm hzy))
      · by_cases h : y ∈ V
        · exact Or.inl h
        · exact Or.inr (mem_iUnion₂.2 ⟨y, ⟨hAV hy, h⟩, mem_pathComponentIn_self (hAV hy)⟩)
  refine ⟨N, V₀, k₀, hN, hV₀, hV₀W, (iUnion_mono fun i => subset_union_left).trans hQN,
    hNO, hKV₀ (Or.inl hk₀), fun y hy => ?_, fun x c hc' => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy.1
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((hCeq i).subset (show y ∈ Q i ∩ W from ⟨hi, hy.2⟩))
    obtain ⟨hbR, hmeet⟩ := hRmeet i k ⟨y, hk⟩
    have hRV : R i k ⊆ V := hgrow (hRp i k)
      (fun z hz => hQV i ⟨Or.inr (mem_iUnion.2 ⟨k, hz⟩), hOW i (hRO i k hz).1⟩)
      ⟨b i, hbR, hKV (Or.inr (mem_iUnion.2 ⟨i, 1, (P i).target⟩))⟩
    refine hgrow (hCpre i k) (fun z hz => ?_) (hmeet.mono fun z hz => ⟨hz.1, hRV hz.2⟩) hk
    have hzQ : z ∈ Q i ∩ W := (hCeq i).symm.subset (mem_iUnion.2 ⟨k, hz⟩)
    exact hQV i ⟨Or.inl hzQ.1, hzQ.2⟩
  · let c' : Path (⟨x, by simpa using hc' 0⟩ : ↥V₀) ⟨x, by simpa using hc' 0⟩ :=
      { toFun := fun t => ⟨c t, hc' t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    exact hn _ c'

end DiscEmbedding

end
