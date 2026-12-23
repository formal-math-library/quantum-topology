import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FreeWalls

/-!
# The stage of small cells

A small change frees a Euclidean family of critical points on periodic walls along every axis,
with phases chosen by coloured weights on the parameters.  Over the product of the supports of one
weight for each axis the walls cut the variables into boxes, as small as wished, whose frontiers
meet no critical point; boxes times such sets of parameters are the cells.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.wallBox`: the open boxes cut out by walls.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_confined`: confining the critical points.
* `CobordismGeneral.FramedFunctions.Euclidean.cellStage`: the stage.
-/

open Set Filter Metric Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ}

/-- Weights and phases along an axis whose walls meet no critical point of a family in a set. -/
def HasFreeWalls (g : Point n l → ℝ) (C : Set (Point n l)) (T : ℝ) (i : Fin n) : Prop :=
  ∃ (N : ℕ) (w : Fin N → C(stdSimplex ℝ (Fin (l + 1)), ℝ)) (φ : Fin N → ℝ),
    (∀ p, ∑ j, w j p = 1) ∧ (∀ j, φ j ∈ Icc (0 : ℝ) 1) ∧
    ∀ j, ∀ q ∈ C, q.2 ∈ tsupport (w j) → ∀ k : ℤ, q.1 i / T = φ j + k → fibreDeriv g q ≠ 0

/-- One of finitely many numbers with sum one is not very small. -/
theorem exists_le_of_sum_eq_one {ι : Type*} [Fintype ι] {v : ι → ℝ} (h : ∑ j, v j = 1) :
    ∃ j, 1 / (Fintype.card ι + 1 : ℝ) ≤ v j := by
  by_contra hno
  push Not at hno
  have : ∑ j, v j ≤ Fintype.card ι * (1 / (Fintype.card ι + 1 : ℝ)) :=
    (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ (hno j).le).trans (by simp)
  rw [h, mul_one_div, le_div_iff₀ (by positivity)] at this
  linarith

set_option maxSynthPendingDepth 3 in
/-- **Free walls along all axes.** A small change supported in a compact set keeps an open
condition on the jets at the points of a compact set and another compact set free of critical
points, and frees walls along every axis. -/
theorem exists_forall_hasFreeWalls {f : Point n l → ℝ} {lab : Label n l} {U : Set (Point n l)}
    {O : Set (stdSimplex ℝ (Fin (l + 1)))} (hs : IsSetting f lab U O) {T : ℝ} (hT : T ≠ 0)
    {Z : Set (Point n l)} (hZ : IsCompact Z) (hZU : Z ⊆ U ∩ Prod.snd ⁻¹' O)
    {C : Set (Point n l)} (hC : IsCompact C) (hCZ : C ⊆ interior Z)
    {W : Set (Point n l × FlagJet n)} (hW : IsOpen W)
    {D : Set (Point n l)} (hD : IsCompact D) (hDU : D ⊆ U)
    (hfW : ∀ q ∈ D, (q, jetAt f lab q) ∈ W)
    {S : Set (Point n l)} (hS : IsCompact S) (hSU : S ⊆ U) (hfS : ∀ q ∈ S, fibreDeriv f q ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Point n l → ℝ, IsSmallChange U O h 0 ε ∧ (∀ q ∉ Z, h q = 0) ∧
      (∀ q ∈ D, (q, jetAt (f + h) lab q) ∈ W) ∧
      (∀ q ∈ S, fibreDeriv (f + h) q ≠ 0) ∧ ∀ i, HasFreeWalls (f + h) C T i := by
  classical
  suffices key : ∀ s : Finset (Fin n), ∃ h : Point n l → ℝ,
      IsSmallChange U O h 0 (s.card * (ε / (n + 1))) ∧ (∀ q ∉ Z, h q = 0) ∧
      (∀ q ∈ D, (q, jetAt (f + h) lab q) ∈ W) ∧
      (∀ q ∈ S, fibreDeriv (f + h) q ≠ 0) ∧ ∀ i ∈ s, HasFreeWalls (f + h) C T i by
    obtain ⟨h, hh, h0, hhW, hhS, hwalls⟩ := key Finset.univ
    refine ⟨h, hh.mono inter_subset_left subset_rfl ?_, h0, hhW, hhS,
      fun i ↦ hwalls i (Finset.mem_univ i)⟩
    rw [Finset.card_univ, Fintype.card_fin, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, by simpa using IsSmallChange.zero (n := n) (l := l) (U := U) (O := O) le_rfl,
      fun _ _ ↦ rfl, by simpa using hfW, by simpa using hfS, by simp⟩
  | insert i s his ih =>
    obtain ⟨h, hh, h0, hhW, hhS, hwalls⟩ := ih
    choose N w φ hw1 hφ hfree using fun j : s ↦ hwalls j.1 j.2
    let S' : Set (Point n l) := S ∪ ⋃ j : s, ⋃ a : Fin (N j),
      C ∩ ({q | q.2 ∈ tsupport (w j a)} ∩ {q | ∃ k : ℤ, q.1 j.1 / T = φ j a + k})
    have hS' : IsCompact S' := hS.union (isCompact_iUnion fun j ↦ isCompact_iUnion fun a ↦
      hC.inter_right (((isClosed_tsupport _).preimage continuous_snd).inter
        (isClosed_setOf_wall j.1 T (φ j a))))
    have hCU : C ⊆ U := fun q hq ↦ (hZU (interior_subset (hCZ hq))).1
    have hS'U : S' ⊆ U := union_subset hSU (iUnion_subset fun j ↦ iUnion_subset fun a q hq ↦
      hCU hq.1)
    have hfS' : ∀ q ∈ S', fibreDeriv (f + h) q ≠ 0 := by
      rintro q (hq | hq)
      · exact hhS q hq
      · obtain ⟨j, hq⟩ := mem_iUnion.1 hq
        obtain ⟨a, hqC, hp, k, hk⟩ := mem_iUnion.1 hq
        exact hfree j a q hqC hp k hk
    have hs' : IsSetting (f + h) lab U O := by simpa using hs.change hh
    obtain ⟨h', hh', h0', hhW', hhS', N', w', φ', hw1', hφ', hfree'⟩ :=
      exists_freeWalls hs' i hT hZ hZU hC hCZ hW hD hDU hhW hS' hS'U hfS'
        (show (0 : ℝ) < ε / (n + 1) by positivity)
    refine ⟨h + h', ?_, fun q hq ↦ by simp [h0 q hq, h0' q hq], ?_, fun q hq ↦ ?_, fun j hj ↦ ?_⟩
    · have := hh.trans hh'
      rw [Finset.card_insert_of_notMem his]
      simpa [add_mul] using this
    · simpa [add_assoc] using hhW'
    · simpa [add_assoc] using hhS' q (.inl hq)
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨N', w', φ', hw1', hφ', by simpa [add_assoc] using hfree'⟩
      · refine ⟨N ⟨j, hj⟩, w ⟨j, hj⟩, φ ⟨j, hj⟩, hw1 _, hφ _, fun a q hq hp k hk ↦ ?_⟩
        rw [← add_assoc]
        exact hhS' q (.inr (mem_iUnion.2 ⟨⟨j, hj⟩, mem_iUnion.2 ⟨a, hq, hp, k, hk⟩⟩))

set_option maxSynthPendingDepth 3 in
/-- **Confining the critical points.** A small change keeps an open condition on the jets and
confines the critical points over a compact neighbourhood of the parameters to a compact set of
which every part of a size lies in one of the given open sets, with free walls of half that size. -/
theorem exists_confined {f : Point n l → ℝ} {lab : Label n l} {U : Set (Point n l)}
    {O : Set (stdSimplex ℝ (Fin (l + 1)))} (hs : IsSetting f lab U O)
    {W : Set (Point n l × FlagJet n)} (hW : IsOpen W) {D : Set (Point n l)} (hD : IsCompact D)
    (hDU : D ⊆ U) (hfW : ∀ q ∈ D, (q, jetAt f lab q) ∈ W)
    {K : Set (stdSimplex ℝ (Fin (l + 1)))} (hK : IsCompact K) (hKO : K ⊆ O)
    {𝒱 : Set (Set (Point n l))} (h𝒱 : ∀ V ∈ 𝒱, IsOpen V)
    (hcov : criticalOn f U ∩ Prod.snd ⁻¹' K ⊆ ⋃₀ 𝒱) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Point n l → ℝ) (L : Set (stdSimplex ℝ (Fin (l + 1)))) (C : Set (Point n l)) (δ : ℝ),
      IsSmallChange U O h 0 ε ∧ (∀ q ∈ D, (q, jetAt (f + h) lab q) ∈ W) ∧ IsCompact L ∧
      K ⊆ interior L ∧ L ⊆ O ∧ IsCompact C ∧ 0 < δ ∧
      (∀ q ∈ criticalOn (f + h) U, q.2 ∈ L → q ∈ C) ∧
      (∀ q ∈ C, ∃ V ∈ 𝒱, ball q δ ⊆ V ∩ U) ∧ ∀ i, HasFreeWalls (f + h) C (δ / 2) i := by
  obtain ⟨L₁, hL₁, hKL₁, hL₁O⟩ := exists_compact_between hK hs.isOpen_params hKO
  have hbad : IsCompact ((criticalOn f U ∩ Prod.snd ⁻¹' L₁) \ ⋃₀ 𝒱) :=
    (hs.proper L₁ hL₁O hL₁).diff (isOpen_sUnion h𝒱)
  obtain ⟨L₂, hL₂, hKL₂, hL₂sub⟩ := exists_compact_between hK
    (isOpen_interior.sdiff (hbad.image continuous_snd).isClosed)
    (show K ⊆ interior L₁ \ Prod.snd '' ((criticalOn f U ∩ Prod.snd ⁻¹' L₁) \ ⋃₀ 𝒱) from
      fun p hp ↦ ⟨hKL₁ hp, by rintro ⟨q, ⟨⟨hq, -⟩, hn⟩, rfl⟩; exact hn (hcov ⟨hq, hp⟩)⟩)
  have hL₂O : L₂ ⊆ O := fun p hp ↦ hL₁O (interior_subset (hL₂sub hp).1)
  obtain ⟨C, hC, hZC, hCG⟩ := exists_compact_between (hs.proper L₂ hL₂O hL₂)
    ((isOpen_sUnion h𝒱).inter (hs.isOpen.inter (hs.isOpen_params.preimage continuous_snd)))
    (show criticalOn f U ∩ Prod.snd ⁻¹' L₂ ⊆ ⋃₀ 𝒱 ∩ (U ∩ Prod.snd ⁻¹' O) from fun q hq ↦
      ⟨by_contra fun hn ↦ (hL₂sub hq.2).2
        ⟨q, ⟨⟨hq.1, (interior_subset (hL₂sub hq.2).1 : q.2 ∈ L₁)⟩, hn⟩, rfl⟩, hq.1.1, hL₂O hq.2⟩)
  obtain ⟨Z, hZ, hCZ, hZU⟩ := exists_compact_between hC
    (hs.isOpen.inter (hs.isOpen_params.preimage continuous_snd)) fun q hq ↦ (hCG hq).2
  let S : Set (Point n l) := (Z ∩ Prod.snd ⁻¹' L₂) \ interior C
  have hS : IsCompact S := (hZ.inter_right (hL₂.isClosed.preimage continuous_snd)).diff
    isOpen_interior
  have hfS : ∀ q ∈ S, fibreDeriv f q ≠ 0 := fun q hq h0 ↦
    hq.2 (hZC ⟨⟨(hZU hq.1.1).1, h0⟩, hq.1.2⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hC
    (c := fun V : 𝒱 ↦ (V : Set (Point n l)) ∩ U) (fun V ↦ (h𝒱 V V.2).inter hs.isOpen)
    fun q hq ↦ by
      obtain ⟨V, hV, hqV⟩ := (hCG hq).1
      exact mem_iUnion.2 ⟨⟨V, hV⟩, hqV, (hCG hq).2.1⟩
  obtain ⟨h, hh, h0, hhW, hhS, hwalls⟩ :=
    exists_forall_hasFreeWalls hs (half_pos hδ).ne' hZ hZU hC hCZ hW hD hDU hfW hS
      (fun q hq ↦ (hZU hq.1.1).1) hfS hε
  refine ⟨h, L₂, C, δ, hh, hhW, hL₂, hKL₂, hL₂O, hC, hδ, fun q hq hp ↦ ?_,
    fun q hq ↦ let ⟨V, hV⟩ := hleb q hq; ⟨V, V.2, hV⟩, hwalls⟩
  by_contra hqC
  have hqi : q ∉ interior C := fun h ↦ hqC (interior_subset h)
  by_cases hqZ : q ∈ Z
  · exact hhS q ⟨⟨hqZ, hp⟩, hqi⟩ hq.2
  · refine hqi (hZC ⟨⟨hq.1, ?_⟩, hp⟩)
    rw [← (fibreDeriv_add_of_eventuallyEq (f := f)
      ((hZ.isClosed.isOpen_compl.eventually_mem hqZ).mono fun p hp ↦ h0 p hp)).eq_of_nhds]
    exact hq.2

/-- The open box cut out by the walls of size `T` in the phases `φ` at the places `k`. -/
def wallBox (T : ℝ) (φ : Fin n → ℝ) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  univ.pi fun i ↦ Ioo (T * (φ i + k i)) (T * (φ i + k i + 1))

/-- The closure of a box of walls is the closed box. -/
theorem closure_wallBox {T : ℝ} (hT : 0 < T) (φ : Fin n → ℝ) (k : Fin n → ℤ) :
    closure (wallBox T φ k) = univ.pi fun i ↦ Icc (T * (φ i + k i)) (T * (φ i + k i + 1)) := by
  rw [wallBox, closure_pi_set]
  exact pi_congr rfl fun i _ ↦ closure_Ioo (ne_of_lt (mul_lt_mul_of_pos_left (lt_add_one _) hT))

/-- A box of walls has the size of the walls. -/
theorem dist_le_of_mem_closure_wallBox {T : ℝ} (hT : 0 < T) {φ : Fin n → ℝ} {k : Fin n → ℤ}
    {x y : Fin n → ℝ} (hx : x ∈ closure (wallBox T φ k)) (hy : y ∈ wallBox T φ k) :
    dist x y ≤ T :=
  (dist_pi_le_iff hT.le).2 fun i ↦ by
    rw [closure_wallBox hT] at hx
    exact (Real.dist_le_of_mem_Icc (hx i trivial) (Ioo_subset_Icc_self (hy i trivial))).trans
      (le_of_eq (by ring))

/-- A point of the frontier of a box of walls lies on a wall. -/
theorem exists_wall_of_mem_frontier {T : ℝ} (hT : 0 < T) {φ : Fin n → ℝ} {k : Fin n → ℤ}
    {x : Fin n → ℝ} (hx : x ∈ closure (wallBox T φ k)) (hxA : x ∉ wallBox T φ k) :
    ∃ (i : Fin n) (k' : ℤ), x i / T = φ i + k' := by
  obtain ⟨i, hi⟩ : ∃ i, x i ∉ Ioo (T * (φ i + k i)) (T * (φ i + k i + 1)) := by
    by_contra hno
    push Not at hno
    exact hxA fun i _ ↦ hno i
  rw [closure_wallBox hT] at hx
  have hxi : x i ∈ Icc (T * (φ i + k i)) (T * (φ i + k i + 1)) := hx i trivial
  rcases eq_or_lt_of_le hxi.1 with he | hlt
  · exact ⟨i, k i, by rw [← he]; field_simp⟩
  · refine ⟨i, k i + 1, ?_⟩
    rw [le_antisymm hxi.2 (not_lt.1 fun h ↦ hi ⟨hlt, h⟩)]
    push_cast
    field_simp
    ring

/-- A bounded point off the walls lies in one of finitely many boxes of walls. -/
theorem exists_mem_wallBox {T : ℝ} (hT : 0 < T) {φ : Fin n → ℝ} (hφ : ∀ i, φ i ∈ Icc (0 : ℝ) 1)
    {M : ℕ} {x : Fin n → ℝ} (hx : ∀ i, |x i| / T + 2 ≤ M)
    (hne : ∀ i, ∀ k : ℤ, x i / T ≠ φ i + k) :
    ∃ k : Fin n → ℤ, (∀ i, k i ∈ Finset.Icc (-(M : ℤ)) M) ∧ x ∈ wallBox T φ k := by
  refine ⟨fun i ↦ ⌊x i / T - φ i⌋, fun i ↦ ?_, fun i _ ↦ ?_⟩
  · obtain ⟨hb₁, hb₂⟩ := abs_le.1 ((abs_div (x i) T).trans_le
      (le_of_eq (by rw [abs_of_pos hT]) : |x i| / |T| ≤ |x i| / T))
    obtain ⟨hφ₁, hφ₂⟩ := hφ i
    have := hx i
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast; linarith),
      Int.floor_le_iff.2 (by push_cast; linarith)⟩
  · have h₁ := Int.floor_le (x i / T - φ i)
    have h₂ := Int.lt_floor_add_one (x i / T - φ i)
    have h₁' : φ i + (⌊x i / T - φ i⌋ : ℝ) < x i / T :=
      lt_of_le_of_ne (by linarith) (Ne.symm (hne i _))
    rw [lt_div_iff₀ hT] at h₁'
    have h₂' : x i / T < φ i + (⌊x i / T - φ i⌋ : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hT] at h₂'
    constructor <;> linarith

/-- **The stage of small cells.** -/
theorem cellStage (n : ℕ) : CellStage n := by
  classical
  intro l f lab U O hs W hW D hD hDU hfW K hK hKO 𝒱 h𝒱 hcov ε hε
  obtain ⟨h, L₂, C, δ, hh, hhW, hL₂, hKL₂, hL₂O, hC, hδ, hcritC, hleb, hwalls⟩ :=
    exists_confined hs hW hD hDU hfW hK hKO h𝒱 hcov hε
  choose N w φ hw1 hφ hfree using hwalls
  set T := δ / 2 with hTdef
  have hT : 0 < T := half_pos hδ
  obtain ⟨ι, _, -, centre, ρ, -, hρ1, hρU, -⟩ :=
    CobordismGeneral.Walls.exists_colouredPartition
      (⟨Subtype.val, continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin (l + 1)), Fin (l + 1) → ℝ))
      Subtype.val_injective (U := fun p ↦ ball p (δ / 4))
      fun p ↦ ball_mem_nhds p (by positivity)
  obtain ⟨R₀, -, hR₀⟩ := (hC.image continuous_fst).isBounded.exists_pos_norm_le
  obtain ⟨M, hM⟩ := exists_nat_ge (R₀ / T + 2)
  -- the cells
  let A : ((∀ i, Fin (N i)) × (Fin n → Finset.Icc (-(M : ℤ)) M)) → Set (Fin n → ℝ) := fun x ↦
    wallBox T (fun i ↦ φ i (x.1 i)) fun i ↦ (x.2 i : ℤ)
  let B : ι → (∀ i, Fin (N i)) → Set (stdSimplex ℝ (Fin (l + 1))) := fun a b ↦
    interior L₂ ∩ ({p | 0 < ρ a p} ∩ ⋂ i, {p | 0 < w i (b i) p})
  let L : ι → (∀ i, Fin (N i)) → Set (stdSimplex ℝ (Fin (l + 1))) := fun a b ↦
    K ∩ ({p | 1 / (Fintype.card ι + 1 : ℝ) ≤ ρ a p} ∩
      ⋂ i, {p | 1 / (Fintype.card (Fin (N i)) + 1 : ℝ) ≤ w i (b i) p})
  let I := {x : ι × ((∀ i, Fin (N i)) × (Fin n → Finset.Icc (-(M : ℤ)) M)) //
    ∃ q ∈ criticalOn (f + h) U, q.1 ∈ A x.2 ∧ q.2 ∈ L x.1 x.2.1}
  let e := Fintype.equivFin I
  have hclB : ∀ a b, ∀ p ∈ closure (B a b),
      p ∈ L₂ ∧ p ∈ tsupport (ρ a) ∧ ∀ i, p ∈ tsupport (w i (b i)) := fun a b p hp ↦
    ⟨closure_minimal (inter_subset_left.trans interior_subset) hL₂.isClosed hp,
      closure_mono (fun _ hp ↦ ne_of_gt hp.2.1) hp,
      fun i ↦ closure_mono (fun x (hx : x ∈ B a b) ↦
        ne_of_gt (show (0 : ℝ) < w i (b i) x from mem_iInter.1 hx.2.2 i)) hp⟩
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ by positivity
  have hLB : ∀ a b, L a b ⊆ B a b := fun a b p hp ↦ ⟨hKL₂ hp.1, (hpos _).trans_le hp.2.1,
    mem_iInter.2 fun i ↦ (hpos _).trans_le (mem_iInter.1 hp.2.2 i)⟩
  refine ⟨h, hh, hhW, Fintype.card I, fun j ↦ A (e.symm j).1.2,
    fun j ↦ B (e.symm j).1.1 (e.symm j).1.2.1, fun j ↦ L (e.symm j).1.1 (e.symm j).1.2.1,
    fun j ↦ ?_, fun q hq ↦ ?_⟩
  · dsimp only
    generalize e.symm j = cell
    obtain ⟨⟨a, b, k⟩, q, hq, hqA, hqL⟩ := cell
    dsimp only at hqA hqL ⊢
    have hqB := hclB a b q.2 (subset_closure (hLB a b hqL))
    have hAopen : IsOpen (A (b, k)) := isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo
    refine ⟨hAopen, ?_, isOpen_interior.inter ((isOpen_lt continuous_const (ρ a).continuous).inter
        (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (w i (b i)).continuous)),
      hK.inter_right ((isClosed_le continuous_const (ρ a).continuous).inter
        (isClosed_iInter fun i ↦ isClosed_le continuous_const (w i (b i)).continuous)),
      hLB a b, fun p hp ↦ hL₂O (hclB a b p hp).1, ?_, ?_⟩
    · rw [closure_wallBox hT]
      exact isCompact_univ_pi fun i ↦ isCompact_Icc
    · obtain ⟨V, hV, hVq⟩ := hleb q (hcritC q hq hqB.1)
      refine ⟨V, hV, ?_⟩
      rintro ⟨x, p⟩ ⟨hx, hp⟩
      refine (hVq (mem_ball.2 ?_)).symm
      have hd₁ := dist_le_of_mem_closure_wallBox hT hx hqA
      have hd₂ : dist p q.2 < δ / 4 + δ / 4 :=
        (dist_triangle_right p q.2 (centre a)).trans_lt (add_lt_add
          (mem_ball.1 (hρU a (hclB a b p hp).2.1)) (mem_ball.1 (hρU a hqB.2.1)))
      rw [Prod.dist_eq, max_lt_iff]
      constructor <;> dsimp only <;> linarith
    · rw [hAopen.frontier_eq, disjoint_left]
      rintro ⟨x, p⟩ hcrit ⟨⟨hx, hxA⟩, hp⟩
      obtain ⟨i, k', hk'⟩ := exists_wall_of_mem_frontier hT hx hxA
      exact hfree i (b i) (x, p) (hcritC _ hcrit (hclB a b p hp).1) ((hclB a b p hp).2.2 i) k' hk'
        hcrit.2
  · obtain ⟨hqc, hqK⟩ := hq
    have hqC := hcritC q hqc (interior_subset (hKL₂ hqK))
    choose b hb using fun i ↦ exists_le_of_sum_eq_one (hw1 i q.2)
    obtain ⟨a, ha⟩ := exists_le_of_sum_eq_one (hρ1 q.2)
    obtain ⟨k, hk, hqA⟩ := exists_mem_wallBox hT (φ := fun i ↦ φ i (b i))
      (fun i ↦ hφ i (b i)) (x := q.1) (M := M)
      (fun i ↦ le_trans (by gcongr; exact (norm_le_pi_norm q.1 i).trans (hR₀ _ ⟨q, hqC, rfl⟩)) hM)
      fun i m he ↦ hfree i (b i) q hqC (subset_tsupport _ (ne_of_gt ((hpos _).trans_le (hb i))))
        m he hqc.2
    have hqL : q.2 ∈ L a b := ⟨hqK, ha, mem_iInter.2 hb⟩
    refine mem_iUnion.2 ⟨e ⟨(a, b, fun i ↦ ⟨k i, hk i⟩), q, hqc, hqA, hqL⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hqA, hqL⟩

end CobordismGeneral.FramedFunctions.Euclidean
