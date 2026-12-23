/-
Cells of the complex of markings which need pieces with two curves, or sides with one curve.
-/
import Canon.Lemmas.BordismPresentation.Markings.HoledSphere
import Canon.Lemmas.BordismPresentation.Markings.PantsCount
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.Surface.InteriorType

/-!
# Witness cells on spheres with five and six holes

A separating curve of a marking splits a sphere with holes into two pieces.  Changing all seams
of one or both between standard and not standard gives a square of markings, told apart by their
numbers of pairs of pants with standard seams.  With five holes a closed path through them is a
cell in the whole interior and in no place of moves; with six holes the square is a cell, lies in
no place of relations and none of its sides lies in one pair of pants.

## Main results

* `BordismPresentation.Markings.exists_loopCell_no_movePiece`
* `BordismPresentation.Markings.exists_squareCell_no_pantsSide`
-/

open scoped Manifold ContDiff
open Metric Set Surface

noncomputable section

namespace BordismPresentation.Markings

open GenusZero (Bracketing IsParam IsTreeMarking nodeRegion nodeCircle nodeCentre nodeRadius
  modelDisc modelRegion)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U U' : Set S}

/-- Splicing markings with the same curves and points changes neither. -/
theorem splice_curves_points {N : Marking X} {D : Set (Set S)} (h : Compatible D U M N)
    (hc : N.curves = M.curves) (hp : N.points = M.points) :
    (splice h).curves = M.curves ∧ (splice h).points = M.points := by
  refine ⟨?_, ?_⟩
  · show {c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U} = M.curves
    ext d
    simp only [hc, mem_union, mem_ofPred_eq]
    tauto
  · show (M.points \ U) ∪ (N.points ∩ U) = M.points
    rw [hp, union_comm, inter_union_sdiff]

/-- An open node of a bracketing has a point. -/
theorem nodeRegion_nonempty {k s : ℕ} {t : Bracketing Unit} {x : ℕ × ℕ × ℕ}
    (hx : x ∈ GenusZero.pieces s t) : (nodeRegion k x).Nonempty := by
  obtain ⟨hp, hq, -, -⟩ := GenusZero.mem_pieces hx
  refine ⟨_, (GenusZero.nodeMap_mem_nodeRegion (z := 0) hp hq).2 ?_⟩
  rw [Planar.mem_openHoledDisc_pants]
  norm_num

/-- Two disjoint pieces which hold all pairs of pants carry a square of changes of seams, from no
pair of pants with standard seams to all. -/
theorem exists_square {g n : ℕ} (hS : IsOfType S g n 0) (hU : M.IsAdapted U)
    (hU' : M.IsAdapted U') (hd : Disjoint U U')
    (hcov : ∀ P, IsPants M P → P ⊆ U ∨ P ⊆ U') :
    ∃ M₀ M₁ M₁₂ M₂ : Marking X,
      (Marking.AgreeOutside U M₀ M₁ ∧ Marking.AgreeOutside U M₂ M₁₂ ∧
        Marking.AgreeOutside U' M₀ M₂ ∧ Marking.AgreeOutside U' M₁ M₁₂) ∧
      standardTotal M₀ = 0 ∧ 0 < standardTotal M₁ ∧ 0 < standardTotal M₂ ∧
      standardTotal M₁₂ = standardTotal M₁ + standardTotal M₂ ∧
      {P | IsPants M P}.ncard ≤ standardTotal M₁₂ := by
  obtain ⟨M₀, hc₀, hp₀, h₀⟩ := exists_forall_not_isStandardPants M
  obtain ⟨N, hc, hp, hN⟩ := exists_forall_isStandardPants M
  have had : ∀ {A : Marking X} {V : Set S}, A.curves = M.curves → M.IsAdapted V →
      A.IsAdapted V := fun {A V} e ⟨D, hD, hV⟩ => ⟨D, e.symm ▸ hD, hV⟩
  have h₁ := compatible_of_eq (N := N) (had hc₀ hU) (hc.trans hc₀.symm) (hp.trans hp₀.symm)
  have h₂ := compatible_of_eq (N := N) (had hc₀ hU') (hc.trans hc₀.symm) (hp.trans hp₀.symm)
  obtain ⟨e₁, e₁'⟩ := splice_curves_points h₁ (hc.trans hc₀.symm) (hp.trans hp₀.symm)
  have h₁₂ := compatible_of_eq (N := N) (had (e₁.trans hc₀) hU')
    (hc.trans (e₁.trans hc₀).symm) (hp.trans (e₁'.trans hp₀).symm)
  have a₁ := agreeOutside_splice h₁
  have a₂ := agreeOutside_splice h₂
  have a₁₂ := agreeOutside_splice h₁₂
  refine ⟨M₀, splice h₁, splice h₁₂, splice h₂,
    ⟨a₁, agreeOutside_splice_splice hd.symm h₂ h₁₂ a₁, a₂, a₁₂⟩, ?_⟩
  have zero : standardTotal M₀ = 0 := by
    rw [standardTotal,
      show {P | IsPants M₀ P ∧ IsStandardPants M₀ P} = ∅ from
        eq_empty_of_forall_notMem fun P h => h₀ P h.1 h.2, ncard_empty]
  have zero' : ∀ W, standardIn W M₀ = 0 := fun W => by
    rw [standardIn,
      show {P | P ⊆ W ∧ IsPants M₀ P ∧ IsStandardPants M₀ P} = ∅ from
        eq_empty_of_forall_notMem fun P h => h₀ P h.2.1 h.2.2, ncard_empty]
  have t₁ := standardTotal_add hS a₁
  have t₂ := standardTotal_add hS a₂
  have t₁₂ := standardTotal_add hS a₁₂
  rw [standardIn_splice, zero', zero] at t₁ t₂
  rw [standardIn_splice, standardIn_eq_of_agreeOutside hd.symm
    (agreeOutside_symm a₁), zero'] at t₁₂
  have pos : ∀ {W : Set S}, M.IsAdapted W → 0 < standardIn W N := fun {W} hW => by
    obtain ⟨P, hP, hPW⟩ := exists_isPants_subset hW
    have hP' : IsPants N P := show IsCutComponent I N.curves P from hc.symm ▸ hP
    exact (ncard_pos ((finite_isPants N hS).subset fun _ h => h.2.1)).2 ⟨P, hPW, hP', hN P hP'⟩
  have hp₁ := pos hU
  have hp₂ := pos hU'
  have hle : {P | IsPants M P}.ncard ≤ standardIn U N + standardIn U' N := by
    refine (ncard_le_ncard (fun P hP => ?_) (((finite_isPants N hS).subset fun _ h => h.2.1).union
      ((finite_isPants N hS).subset fun _ h => h.2.1))).trans (ncard_union_le _ _)
    have hP' : IsPants N P := show IsCutComponent I N.curves P from hc.symm ▸ hP
    exact (hcov P hP).imp (⟨·, hP', hN P hP'⟩) (⟨·, hP', hN P hP'⟩)
  omega

/-! ### The two sides of a curve of a bracketing -/

section Tree

variable [FiniteDimensional ℝ E] [T2Space S] {k : ℕ} {Φ : ℂ → S}

omit [FiniteDimensional ℝ E] in
/-- The marking of a bracketing has a pair of pants at every node. -/
theorem le_ncard_isPants {g n : ℕ} (hS : IsOfType S g n 0) {t : Bracketing Unit}
    (hΦ : IsParam X k Φ) (hM : IsTreeMarking X Φ t M) (ht : GenusZero.size t = k) (hk : 2 ≤ k) :
    (GenusZero.pieces 0 t).toFinset.card ≤ {P | IsPants M P}.ncard := by
  rw [← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn (fun x => Φ '' nodeRegion k x) (fun x hx => ?_) ?_
    (finite_isPants M hS)
  · rw [List.coe_toFinset] at hx
    show IsCutComponent I M.curves _
    rw [hM.curves_eq]
    exact hΦ.isCutComponent_node ht hk hx
  · intro x hx y hy e
    rw [List.coe_toFinset] at hx hy
    obtain ⟨z, hz⟩ := nodeRegion_nonempty hx
    have hsub : ∀ {w}, w ∈ GenusZero.pieces 0 t → nodeRegion k w ⊆ modelDisc k := fun hw =>
      (GenusZero.nodeRegion_subset_modelRegion ht hw).trans GenusZero.modelRegion_subset_modelDisc
    obtain ⟨w, hw, hzw⟩ : Φ z ∈ Φ '' nodeRegion k y :=
      Set.ext_iff.1 e (Φ z) |>.1 (mem_image_of_mem Φ hz)
    exact GenusZero.eq_of_mem_nodeRegion hx hy hz (hΦ.injOn (hsub hy hw) (hsub hx hz) hzw ▸ hw)

omit [FiniteDimensional ℝ E] in
/-- The circle around the first block of a bracketing splits its marking into two pieces, which
hold all pairs of pants; they are places of moves if each block has at most one more curve. -/
theorem exists_movePieces {g n : ℕ} (hS : IsOfType S g n 0) {L R : Bracketing Unit}
    (hΦ : IsParam X k Φ) (hM : IsTreeMarking X Φ (.join L R) M)
    (ht : GenusZero.size (.join L R) = k) (hL : 2 ≤ GenusZero.size L)
    (hl : (GenusZero.pieces 0 L).tail.length ≤ 1)
    (hr : (GenusZero.pieces (GenusZero.size L) R).length ≤ 1) :
    ∃ V V', (M.IsAdapted V ∧ M.IsAdapted V' ∧ Disjoint V V') ∧
      (Marking.IsMovePiece V ∧ Marking.IsMovePiece V') ∧
      ∀ P, IsPants M P → P ⊆ V ∨ P ⊆ V' := by
  set m := GenusZero.size L with hm
  have hR := GenusZero.one_le_size R
  have hsz := GenusZero.size_join L R
  have hk : 2 ≤ k := by omega
  obtain h1 | ⟨y, hy, hy1, hy2⟩ := GenusZero.exists_root L 0
  · omega
  have htail : ∀ x, x ∈ (GenusZero.pieces 0 (.join L R)).tail ↔
      x ∈ GenusZero.pieces 0 L ∨ x ∈ GenusZero.pieces m R := fun x => by
    simp [GenusZero.pieces, hm]
  have hyt := (htail y).2 (Or.inl hy)
  have hsph : nodeCircle k y = sphere (nodeCentre k 0 m) (nodeRadius m) := by
    rw [nodeCircle, hy1, hy2]
  have hdisc : modelRegion k ⊆ modelDisc k := GenusZero.modelRegion_subset_modelDisc
  set c := Φ '' nodeCircle k y with hc_def
  have hc : c ∈ M.curves := hM.curves_eq ▸ mem_image_of_mem _
    (ht.symm ▸ mem_image_of_mem _ hyt)
  set A := ball (nodeCentre k 0 m) (nodeRadius m) ∩ modelRegion k with hA
  set A' := modelRegion k \ closedBall (nodeCentre k 0 m) (nodeRadius m) with hA'
  have hAo : IsOpen (Φ '' A) := hΦ.isOpen_image
    (isOpen_ball.inter GenusZero.isOpen_modelRegion) (inter_subset_right.trans hdisc)
  have hAo' : IsOpen (Φ '' A') := hΦ.isOpen_image
    (GenusZero.isOpen_modelRegion.sdiff isClosed_closedBall) (sdiff_subset.trans hdisc)
  have hAd : Disjoint (Φ '' A) (Φ '' A') := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact hw.2 (ball_subset_closedBall ((hΦ.injOn (hdisc hw.1) (hdisc hz.2) e).symm ▸ hz.1))
  have hcovA : ∀ p ∈ I.interior S, p ∉ c → p ∈ Φ '' A ∪ Φ '' A' := by
    intro p hp hpc
    obtain ⟨z, hz, rfl⟩ : p ∈ Φ '' modelDisc k := hΦ.image_eq.symm ▸ mem_univ p
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, hΦ.apply_mem_boundary_iff hk hz,
      not_not] at hp
    rcases lt_trichotomy (dist z (nodeCentre k 0 m)) (nodeRadius m) with h | h | h
    · exact Or.inl ⟨z, ⟨h, hp⟩, rfl⟩
    · exact absurd (mem_image_of_mem Φ (hsph.symm ▸ (h : z ∈ sphere _ _))) hpc
    · exact Or.inr ⟨z, ⟨hp, fun h' => h.not_ge h'⟩, rfl⟩
  have hint := isConnected_interior X hS
  have hIa := isAdapted_interior hint M
  have hcI := curve_subset_interior M hc
  obtain ⟨s, t, h⟩ := exists_areOpposite hc
  have hsU := pants_subset_of_sideCurve_subset hIa (s := s) (h.left.symm ▸ hcI)
  have htU := pants_subset_of_sideCurve_subset hIa (s := t) (h.right.symm ▸ hcI)
  obtain ⟨V, hV, hsV⟩ := exists_subpiece (I.interior S) hc s.1.2
  obtain ⟨V', hV', htV'⟩ := exists_subpiece (I.interior S) hc t.1.2
  obtain ⟨hVa, hVI, hcV⟩ := h.subpiece_spec hIa hsV hsU s.1.2 hV
  obtain ⟨hVa', hVI', hcV'⟩ := h.subpiece_spec hIa htV' htU t.1.2 hV'
  have hside : ∀ {W : Set S}, M.IsAdapted W → W ⊆ I.interior S → Disjoint c W →
      W ⊆ Φ '' A ∨ W ⊆ Φ '' A' := fun {W} ⟨_, _, hW⟩ hWI hWc =>
    (isConnected_of_isCutComponent hW).isPreconnected.subset_or_subset hAo hAo' hAd
      fun p hp => hcovA p (hWI hp) fun hpc => disjoint_left.1 hWc hpc hp
  have hoff : ∀ {z}, z ∈ modelRegion k → z ∉ nodeCircle k y → Φ z ∈ V ∨ Φ z ∈ V' := by
    intro z hz hzc
    refine h.mem_or_mem hIa hcI hV hsV hV' htV' ?_ ?_
    · rw [← ModelWithCorners.compl_boundary, mem_compl_iff,
        hΦ.apply_mem_boundary_iff hk (hdisc hz), not_not]
      exact hz
    · rintro ⟨w, hw, e⟩
      exact hzc (hΦ.injOn (hdisc (GenusZero.nodeCircle_subset_modelRegion ht hyt hw))
        (hdisc hz) e ▸ hw)
  have hroot : (0, m, GenusZero.size R) ∈ GenusZero.pieces 0 (.join L R) := by
    simp [GenusZero.pieces, hm]
  obtain ⟨z, hz⟩ := nodeRegion_nonempty (k := k) (List.mem_of_mem_tail hyt)
  obtain ⟨w, hw⟩ := nodeRegion_nonempty (k := k) hroot
  have hzr := GenusZero.nodeRegion_subset_modelRegion ht (List.mem_of_mem_tail hyt) hz
  have hwr := GenusZero.nodeRegion_subset_modelRegion ht hroot hw
  have hzA : z ∈ A := ⟨by simpa [hy1, hy2] using GenusZero.nodeRegion_subset_ball hz, hzr⟩
  have hwA : w ∈ A' := ⟨hwr, fun h' => hw.2 (Or.inl h')⟩
  have hz' := hoff hzr (hsph ▸ fun h' => (mem_ball.1 hzA.1).ne h')
  have hw' := hoff hwr (hsph ▸ fun h' => hwA.2 (sphere_subset_closedBall h'))
  -- the curves on either side
  have hcurve : ∀ d ∈ M.curves, ∃ x, (x ∈ GenusZero.pieces 0 L ∨ x ∈ GenusZero.pieces m R) ∧
      Φ '' nodeCircle k x = d ∧ ∀ B ⊆ modelDisc k, d ⊆ Φ '' B → GenusZero.nodePoint k x ∈ B := by
    intro d hd
    rw [hM.curves_eq] at hd
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hd
    rw [ht]
    refine ⟨x, (htail x).1 hx, rfl, fun B hB hsub => ?_⟩
    obtain ⟨hxp, -, -, -⟩ := GenusZero.mem_pieces (List.mem_of_mem_tail hx)
    have hmem := GenusZero.nodePoint_mem_nodeCircle (k := k) (x := x) (by omega)
    obtain ⟨b, hb, e⟩ := hsub (mem_image_of_mem Φ hmem)
    exact hΦ.injOn (hB hb) (hdisc (GenusZero.nodeCircle_subset_modelRegion ht hx hmem)) e ▸ hb
  have bound : ∀ {W : Set S} {l : List (ℕ × ℕ × ℕ)}, M.IsAdapted W → l.length ≤ 1 →
      (∀ d ∈ inner M W, ∃ x ∈ l, Φ '' nodeCircle k x = d) → Marking.IsMovePiece W :=
    fun {W l} hW hlen hin => ((isPieceCount X).movePiece_iff M W hW).2 <| by
      refine (ncard_le_ncard (t := (fun x => Φ '' nodeCircle k x) '' ↑l.toFinset) (fun d hd => ?_)
        (l.toFinset.finite_toSet.image _)).trans ?_
      · obtain ⟨x, hx, e⟩ := hin d hd
        exact ⟨x, List.mem_toFinset.2 hx, e⟩
      · exact (ncard_image_le l.toFinset.finite_toSet).trans
          ((ncard_coe_finset _).le.trans ((List.toFinset_card_le l).trans hlen))
  have left : ∀ {W : Set S}, M.IsAdapted W → W ⊆ Φ '' A → Marking.IsMovePiece W := by
    intro W hW hWA
    refine bound hW hl fun d hd => ?_
    obtain ⟨x, hx, e, hpt⟩ := hcurve d hd.1
    have hball := (hpt A (inter_subset_right.trans hdisc) (hd.2.trans hWA)).1
    rcases hx with hx | hx
    · rcases GenusZero.eq_root_or_mem_tail hx with ⟨e1, e2⟩ | hx'
      · have := GenusZero.nodePoint_mem_nodeCircle (k := k) (x := x) (by omega)
        rw [nodeCircle, e1, e2] at this
        exact absurd this (mem_ball.1 hball).ne
      · exact ⟨x, hx', e⟩
    · obtain ⟨hxp, -, hxs, -⟩ := GenusZero.mem_pieces hx
      exact absurd (ball_subset_closedBall hball) (disjoint_left.1
        (GenusZero.disjoint_closedBall_node (k := k) (s := 0) (m := m) (by omega)
          (show 0 + m ≤ x.1 by omega)).symm (sphere_subset_closedBall
            (GenusZero.nodePoint_mem_nodeCircle (k := k) (x := x) (by omega))))
  have right : ∀ {W : Set S}, M.IsAdapted W → W ⊆ Φ '' A' → Marking.IsMovePiece W := by
    intro W hW hWA
    refine bound hW hr fun d hd => ?_
    obtain ⟨x, hx, e, hpt⟩ := hcurve d hd.1
    have hball := (hpt A' (sdiff_subset.trans hdisc) (hd.2.trans hWA)).2
    rcases hx with hx | hx
    · obtain ⟨hxp, -, -, hxe⟩ := GenusZero.mem_pieces hx
      exact absurd (GenusZero.closedBall_node_subset (by omega) (Nat.zero_le _) (by omega)
        (sphere_subset_closedBall
          (GenusZero.nodePoint_mem_nodeCircle (k := k) (x := x) (by omega)))) hball
    · exact ⟨x, hx, e⟩
  have hpants : ∀ P, IsPants M P → P ⊆ V ∨ P ⊆ V' := fun P hP => by
    obtain ⟨q, hq⟩ := (isConnected_of_isCutComponent hP).nonempty
    have hqr := mem_region.1 (subset_region hP hq)
    have hqI : q ∈ I.interior S := by
      rw [← ModelWithCorners.compl_boundary]
      exact hqr.1
    rcases h.mem_or_mem hIa hcI hV hsV hV' htV' hqI (hqr.2 c hc) with hqV | hqV
    · exact Or.inl ((hP.subset_or_disjoint hVa).resolve_right fun hd =>
        disjoint_left.1 hd hq hqV)
    · exact Or.inr ((hP.subset_or_disjoint hVa').resolve_right fun hd =>
        disjoint_left.1 hd hq hqV)
  rcases hside hVa hVI hcV with hVA | hVA <;> rcases hside hVa' hVI' hcV' with hVA' | hVA'
  · exact absurd (mem_image_of_mem Φ hwA) (disjoint_left.1 hAd
      (hw'.elim (fun h' => hVA h') fun h' => hVA' h'))
  · exact ⟨V, V', ⟨hVa, hVa', hAd.mono hVA hVA'⟩, ⟨left hVa hVA, right hVa' hVA'⟩, hpants⟩
  · exact ⟨V, V', ⟨hVa, hVa', hAd.symm.mono hVA hVA'⟩, ⟨right hVa hVA, left hVa' hVA'⟩, hpants⟩
  · exact absurd (hz'.elim (fun h' => hVA h') fun h' => hVA' h')
      (disjoint_left.1 hAd (mem_image_of_mem Φ hzA))

end Tree

/-! ### The cells -/

/-- Different numbers of pairs of pants with standard seams give an edge between markings which
agree outside a place of moves. -/
theorem moveGraph_adj_of_standardTotal_ne [FiniteDimensional ℝ E] {g n : ℕ}
    (hS : IsOfType S g n 0) {A B : Marking X} (hU : Marking.IsMovePiece U)
    (h : Marking.AgreeOutside U A B) (hne : standardTotal A ≠ standardTotal B) :
    (moveGraph X).Adj A.toClass B.toClass :=
  ⟨fun e => hne (standardTotal_eq_of_toClass_eq hS e), .inl ⟨A, B, U, rfl, rfl, hU, h⟩⟩

/-- On the sphere with five holes some closed path is a cell and lies in no place of moves. -/
theorem exists_loopCell_no_movePiece :
    ∃ (a : MarkingClass (HoledSphere.eSurface 4))
      (p : (moveGraph (HoledSphere.eSurface 4)).Walk a a),
      p ∈ moveCells (HoledSphere.eSurface 4) a ∧ p.length = 6 ∧
      ∀ (U : Set (HoledSphere.Body 4)) (l : List (Marking (HoledSphere.eSurface 4))),
        Marking.IsMovePiece U → p.support = l.map Marking.toClass →
        ¬ ∀ M ∈ l, ∀ M' ∈ l, Marking.AgreeOutside U M M' := by
  have hS := HoledSphere.isOfType 4
  obtain ⟨Φ, M, hΦ, hM⟩ := HoledSphere.exists_isTreeMarking 4 (by norm_num)
    (.join (.join (.join (.leaf ()) (.leaf ())) (.leaf ())) (.leaf ())) rfl
  obtain ⟨V, V', ⟨hV, hV', hd⟩, ⟨hm, hm'⟩, hcov⟩ :=
    exists_movePieces hS hΦ hM rfl (by decide) (by decide) (by decide)
  obtain ⟨M₀, M₁, M₁₂, M₂, ⟨a₁, -, -, a₁₂⟩, e₀, e₁, e₂, e₁₂, hle⟩ :=
    exists_square hS hV hV' hd hcov
  have hthree : 3 ≤ standardTotal M₁₂ :=
    le_trans (le_of_eq (by decide)) ((le_ncard_isPants hS hΦ hM rfl (by norm_num)).trans hle)
  have f := moveGraph_adj_of_standardTotal_ne hS hm a₁ (by omega)
  have f' := moveGraph_adj_of_standardTotal_ne hS hm' a₁₂ (by omega)
  refine ⟨_, .cons f (.cons f' (.cons f'.symm (.cons f' (.cons f'.symm (.cons f.symm .nil))))),
    Or.inr ⟨(𝓡∂ 2).interior (HoledSphere.Body 4), [M₀, M₁, M₁₂, M₁, M₁₂, M₁, M₀], ?_, rfl,
      fun A _ B _ => agreeOutside_interior
        (isConnected_interior (HoledSphere.eSurface 4) hS) A B⟩, rfl, ?_⟩
  · exact .inl ⟨5, le_rfl, hS.interior _ finrank_euclideanSpace_fin⟩
  intro U l hU hl hall
  obtain ⟨A, hA, eA⟩ := List.mem_map.1 (hl ▸ (by simp) : M₁₂.toClass ∈ l.map Marking.toClass)
  obtain ⟨B, hB, eB⟩ := List.mem_map.1 (hl ▸ (by simp) : M₀.toClass ∈ l.map Marking.toClass)
  have := standardTotal_le_of_movePiece hS hU eA eB (hall A hA B hB)
  omega

/-- On the sphere with six holes some square is a cell, lies in no place of relations and has a
side which changes more than one pair of pants. -/
theorem exists_squareCell_no_pantsSide :
    ∃ (a b c d : MarkingClass (HoledSphere.eSurface 5))
      (p : (moveGraph (HoledSphere.eSurface 5)).Walk a a),
      p ∈ moveCells (HoledSphere.eSurface 5) a ∧ p.support = [a, b, c, d, a] ∧
      (∀ (U : Set (HoledSphere.Body 5)) (l : List (Marking (HoledSphere.eSurface 5))),
        Marking.IsRelationPiece U → p.support = l.map Marking.toClass →
        ¬ ∀ M ∈ l, ∀ M' ∈ l, Marking.AgreeOutside U M M') ∧
      ∀ (U : Set (HoledSphere.Body 5)) (M M' : Marking (HoledSphere.eSurface 5)),
        M.toClass = a → M'.toClass = b → IsOfType U 0 0 3 → ¬ Marking.AgreeOutside U M M' := by
  have hS := HoledSphere.isOfType 5
  obtain ⟨Φ, M, hΦ, hM⟩ := HoledSphere.exists_isTreeMarking 5 (by norm_num)
    (.join (.join (.join (.leaf ()) (.leaf ())) (.leaf ())) (.join (.leaf ()) (.leaf ()))) rfl
  obtain ⟨V, V', ⟨hV, hV', hd⟩, ⟨hm, hm'⟩, hcov⟩ :=
    exists_movePieces hS hΦ hM rfl (by decide) (by decide) (by decide)
  obtain ⟨M₀, M₁, M₁₂, M₂, ⟨a₁, a₁', a₂, a₂'⟩, e₀, e₁, e₂, e₁₂, hle⟩ :=
    exists_square hS hV hV' hd hcov
  have hfour : 4 ≤ standardTotal M₁₂ :=
    le_trans (le_of_eq (by decide)) ((le_ncard_isPants hS hΦ hM rfl (by norm_num)).trans hle)
  have two₁ := standardTotal_le_of_movePiece hS hm rfl rfl (agreeOutside_symm a₁)
  have two₂ := standardTotal_le_of_movePiece hS hm' rfl rfl (agreeOutside_symm a₂)
  refine ⟨_, _, _, _, .cons (moveGraph_adj_of_standardTotal_ne hS hm a₁ (by omega))
    (.cons (moveGraph_adj_of_standardTotal_ne hS hm' a₂' (by omega))
      (.cons (moveGraph_adj_of_standardTotal_ne hS hm a₁' (by omega)).symm
        (.cons (moveGraph_adj_of_standardTotal_ne hS hm' a₂ (by omega)).symm .nil))),
    Or.inl ⟨M₀, M₁, M₁₂, M₂, V, V', hm, hm', hd, a₁, a₁', a₂, a₂', rfl⟩, rfl, ?_, ?_⟩
  · intro U l hU hl hall
    obtain ⟨A, hA, eA⟩ := List.mem_map.1 (hl ▸ (by simp) : M₁₂.toClass ∈ l.map Marking.toClass)
    obtain ⟨B, hB, eB⟩ := List.mem_map.1 (hl ▸ (by simp) : M₀.toClass ∈ l.map Marking.toClass)
    have := standardTotal_le_of_relationPiece hS hU eA eB (hall A hA B hB)
    omega
  · intro U A B eA eB hU hAB
    have := standardTotal_le_of_isOfType hS hU eB eA (agreeOutside_symm hAB)
    omega

end BordismPresentation.Markings
