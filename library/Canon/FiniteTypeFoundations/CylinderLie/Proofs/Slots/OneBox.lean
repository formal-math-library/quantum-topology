/-
Congruent tangles in one box, for the forms of surgeries on the product.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.DegreeCommute
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.PlugConjugate

/-!
# One box

A tangle congruent to the straight one modulo box moves of weight `2 * (k + 1)` is, up to weight
`2 * (k + 2)`, a tangle isotopic to the straight one with a single pure braid plugged into one box,
and this braid is a product of conjugates of tree words of degree `k` on distinct strands.  Modulo
that weight the moves multiply the class, and a further braid plugged into the upper half of the
box is the product plugged into the box.

## Main definitions

* `FiniteTypeFoundations.Slots.treeSubgroup`: the products of conjugates of tree words.

## Main results

* `FiniteTypeFoundations.Slots.exists_congr_braid`.
-/

noncomputable section

open Set Function
open Canon.BraidGroup (ofWord toPerm pureBraidGroup)
open Canon.SlabTangle
open Canon (SlabTangle BraidWord)

namespace FiniteTypeFoundations.Slots

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The products of conjugates of tree words with `k` nodes on distinct strands. -/
def treeSubgroup (m k : ℕ) : Subgroup (Canon.BraidGroup m) :=
  Subgroup.closure {x | ∃ (h : k + 2 ≤ m) (v : Canon.BraidGroup m) (t : BraidWord (k + 2)),
    BraidWord.IsTreeWord k t ∧ x = v * Canon.BraidGroup.inclusion h (ofWord t) * v⁻¹}

/-- The braid of the data of a move on distinct strands lies in the tree subgroup. -/
theorem conj_word_mem_treeSubgroup {n k m : ℕ} (d : MoveData n 0 k) (h : k + 2 ≤ m)
    (v : Canon.BraidGroup m) :
    v * Canon.BraidGroup.inclusion h (ofWord d.word) * v⁻¹ ∈ treeSubgroup m k := by
  rcases d.isTreeWord with ht | ht
  · exact Subgroup.subset_closure ⟨h, v, _, ht, rfl⟩
  · have := inv_mem (Subgroup.subset_closure
      (k := {x | ∃ (h : k + 2 ≤ m) (v : Canon.BraidGroup m) (t : BraidWord (k + 2)),
        BraidWord.IsTreeWord k t ∧ x = v * Canon.BraidGroup.inclusion h (ofWord t) * v⁻¹})
      ⟨h, v, _, ht, rfl⟩)
    rw [treeSubgroup]
    simpa [BraidWord.braid_invWord, mul_assoc] using this

variable {n m : ℕ} {e : V → V} {Γ : SlabTangle n 0}

/-- A plugged stack with a straight upper part crosses the upper half of the box straight. -/
theorem crosses_plug_stackOn_straight (hc : Crosses e (∅ : Finset (Fin m)) Γ)
    (b : SlabTangle m 0) :
    Crosses (e ∘ upperHalf) (∅ : Finset (Fin m)) (hc.plug ((straight m 0).stackOn b)) := by
  refine hc.isInserted_plug.crosses_sub
    (isPositiveEmbedding_comp_heightMap hc.isPositiveEmbedding (by norm_num)) mapsTo_upperHalf
    (biUnion_inter_image fun p _ => slot_inter_upperHalf p)
    (biUnion_inter_image fun p _ => ?_)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, hz, rfl⟩, v, hv, hvx⟩
    by_cases hz' : 1 / 2 ≤ z
    · rw [plugArcs_stackOn_of_ge _ _ _ hz', plugArcs_straight]
      exact mem_image_of_mem _ ⟨2 * z - 2, ⟨by linarith, by linarith [hz.2]⟩, rfl⟩
    · rw [not_le] at hz'
      rw [plugArcs_stackOn_of_le _ _ _ hz'.le] at hvx ⊢
      have h2 := congrArg (fun x : V => x 2) hvx
      have hlt := (plugArcs_two_bounds b p (2 * z + 1)).1 (by linarith)
      simp [upperHalf_apply, lowerHalf_apply] at h2
      have := hv.2.2.1
      linarith
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨⟨(z + 2) / 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩,
      mem_image_of_mem _ (slotLine_mem_slotBox p hz)⟩
    rw [plugArcs_stackOn_of_ge _ _ _ (by linarith [hz.1]), plugArcs_straight,
      show 2 * ((z + 2) / 2) - 2 = z by ring]

/-- Plugging into the upper half is plugging the stack. -/
theorem plug_plug_stackOn (hc : Crosses e (∅ : Finset (Fin m)) Γ) (a b : SlabTangle m 0) :
    (crosses_plug_stackOn_straight hc b).plug a = hc.plug (a.stackOn b) := by
  have hsub : e ∘ upperHalf '' slotBox m ⊆ e '' slotBox m := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem e (mapsTo_upperHalf hx)
  refine eq_of_toFun fun i t => ?_
  rw [(crosses_plug_stackOn_straight hc b).plug_toFun, hc.plug_toFun, hc.plug_toFun]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  swap
  · have hb : Γ.toFun i t ∉ e '' slotBox m := by
      rintro ⟨x, hx, hxe⟩
      have h := hc.height x hx
      rw [hxe, Γ.toFun_of_notMem_Ioo i fun h' => ht (Ioo_subset_Icc_self h')] at h
      simp only [mem_Icc, not_and_or, not_le] at ht
      simp at h
      rcases ht with ht | ht <;> linarith [h.1, h.2]
    rw [replaceSlots_of_notMem _ hb, replaceSlots_of_notMem _ hb,
      replaceSlots_of_notMem _ fun h => hb (hsub h)]
  rcases hc.replace_cases (plugArcs ((straight m 0).stackOn b)) (i := i) ht with
    ⟨p, -, z, hz, hΓ, hy⟩ | ⟨hb, hy⟩
  · rw [hy, hΓ, hc.replaceSlots_slot _ _ hz]
    by_cases hz' : 1 / 2 ≤ z
    · rw [plugArcs_stackOn_of_ge _ _ _ hz', plugArcs_stackOn_of_ge _ _ _ hz', plugArcs_straight]
      exact (crosses_plug_stackOn_straight hc b).replaceSlots_slot _ p
        ⟨by linarith, by linarith [hz.2]⟩
    · rw [not_le] at hz'
      rw [plugArcs_stackOn_of_le _ _ _ hz'.le, plugArcs_stackOn_of_le _ _ _ hz'.le]
      refine replaceSlots_of_notMem _ ?_
      rintro ⟨v, hv, hvx⟩
      have h2 := congrArg (fun x : V => x 2) (hc.injective hvx)
      have hlt := (plugArcs_two_bounds b p (2 * z + 1)).1 (by linarith)
      simp [upperHalf_apply, lowerHalf_apply] at h2
      have := hv.2.2.1
      linarith
  · rw [hy, replaceSlots_of_notMem _ hb, replaceSlots_of_notMem _ fun h => hb (hsub h)]

variable {R : ℕ} {q : Fin n → Fin R → Fin m} {τ : Fin n → Fin R → ℝ → ℝ}

/-- The passes through a box are passes through its upper half, crossed straight. -/
theorem isPasses_plug_stackOn_straight (hc : Crosses e (∅ : Finset (Fin m)) Γ)
    (hp : IsPasses Γ e q τ) (b : SlabTangle m 0) :
    IsPasses (hc.plug ((straight m 0).stackOn b)) (e ∘ upperHalf) q
      fun i k z => τ i k ((z + 2) / 2) := by
  have hup : ∀ z ∈ Icc (-1 : ℝ) 2, (z + 2) / 2 ∈ Icc (-1 : ℝ) 2 := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨hp.injective, fun i k z hz => hp.mem i k _ (hup z hz), fun i k z hz => ?_,
    fun i k l hkl z hz z' hz' => hp.lt i k l hkl _ (hup z hz) _ (hup z' hz'),
    fun i k hk z hz z' hz' hlt => hp.up i k hk (hup z hz) (hup z' hz') (by linarith),
    fun i k hk z hz z' hz' hlt => hp.down i k hk (hup z hz) (hup z' hz') (by linarith)⟩
  rw [hc.plug_toFun, hp.apply i k _ (hup z hz), hc.replaceSlots_slot _ _ (hup z hz),
    plugArcs_stackOn_of_ge _ _ _ (by linarith [hz.1]), plugArcs_straight,
    show 2 * ((z + 2) / 2) - 2 = z by ring]
  rfl

/-- The plugged pure braids of a subgroup, as classes, are closed under multiplication by the
class of a move. -/
theorem exists_cls_plug_mul {k : ℕ} (hc : Crosses e (∅ : Finset (Fin m)) Γ)
    (hp : IsPasses Γ e q τ) (hR : 2 * k + 4 ≤ R) {d : MoveData n 0 k} {η : SlabTangle n 0}
    (hd : IsDataMove d (straight n 0) η) {w : BraidWord m} (hw : toPerm (ofWord w) = 1)
    (hmem : ofWord w ∈ treeSubgroup m k) :
    ∃ (w' : BraidWord m) (hw' : toPerm (ofWord w') = 1), ofWord w' ∈ treeSubgroup m k ∧
      cls (2 * (k + 2)) (hc.plug (braidTangle w' hw')) =
        cls (2 * (k + 2)) η * cls (2 * (k + 2)) (hc.plug (braidTangle w hw)) := by
  obtain ⟨a, ha, h, v, hv, η', hη', hiso⟩ := exists_isDataMove_plug_conj
    (crosses_plug_stackOn_straight hc (braidTangle w hw))
    (isPasses_plug_stackOn_straight hc hp _) hR hd
  have haw : toPerm (ofWord (a ++ w)) = 1 := by
    rw [Canon.BraidGroup.ofWord_append, map_mul, ha, hw, one_mul]
  refine ⟨a ++ w, haw, ?_, ?_⟩
  · rw [Canon.BraidGroup.ofWord_append]
    exact mul_mem (hv ▸ conj_word_mem_treeSubgroup d h v) hmem
  obtain ⟨c, hcf⟩ := exists_left_factor d
  have key : ∀ γ γ', IsDataMove d γ γ' →
      cls (2 * (k + 2)) γ' = cls (2 * (k + 2)) c * cls (2 * (k + 2)) γ := fun γ γ' hγ => by
    have h' := hcf γ γ' hγ
    rw [d.weight_eq] at h'
    exact cls_eq_iff.2 h'.succ_of_odd
  have e1 : cls (2 * (k + 2)) η = cls (2 * (k + 2)) c := by
    rw [key _ _ hd, cls_straight, mul_one]
  rw [e1, (hc.plug_isIsotopic (braidTangle_append ha hw haw)).cls_congr, ← plug_plug_stackOn,
    hiso.cls_congr, key _ _ hη',
    (hc.plug_isIsotopic (straight_stackOn _)).cls_congr]

/-- **One box.** A tangle congruent to the straight one modulo weight `2 * (k + 1)` is congruent
modulo `2 * (k + 2)` to a tangle isotopic to the straight one with one pure braid plugged in, a
product of conjugates of tree words with `k` nodes on distinct strands. -/
theorem exists_congr_braid {k : ℕ} {X : SlabTangle n 0}
    (hX : IsCongruent (2 * (k + 1)) X (straight n 0)) :
    ∃ (m : ℕ) (e : V → V) (Γ : SlabTangle n 0)
      (hc : Crosses e (∅ : Finset (Fin m)) Γ) (w : BraidWord m) (hw : toPerm (ofWord w) = 1),
      ofWord w ∈ treeSubgroup m k ∧ Γ.IsIsotopic (straight n 0) ∧
      IsCongruent (2 * (k + 2)) X (hc.plug (braidTangle w hw)) := by
  have hε := isPassWidth_inv (k + 2)
  obtain ⟨g, hg⟩ := exists_isPassCoord (n := n) hε
  have hc := crosses_zigzag (a := 0) hε hg
  obtain ⟨τ, hp⟩ := exists_isPasses_zigzag (a := 0) hε hg
  set N := 2 * (k + 2) with hN
  set a := 2 * (k + 1) with ha
  let P : Classes n 0 N → Prop := fun x =>
    ∃ (w : BraidWord _) (hw : toPerm (ofWord w) = 1), ofWord w ∈ treeSubgroup _ k ∧
      cls N (hc.plug (braidTangle w hw)) = x
  have h1 : P 1 := by
    refine ⟨[], by simp, by simp, ?_⟩
    rw [← cls_straight]
    refine IsIsotopic.cls_congr (.trans _ _ _ (hc.plug_isIsotopic
      (isIsotopic_of_image_eq fun p => image_congr fun t _ => ?_))
      (.trans _ _ _ (by rw [hc.plug_straight]; exact .refl _) (zigzag_isIsotopic hε)))
    simp only [braidTangle]
    rw [trackTangle_toFun, straight_toFun]
    simp [BraidWord.strandX, BraidWord.strandY]
  have hstep : ∀ (d : MoveData n 0 k) η, IsDataMove d (straight n 0) η →
      ∀ x, P x → P (cls N η * x) := fun d η hd x ⟨w, hw, hmem, hx⟩ => by
    obtain ⟨w', hw', hmem', h⟩ := exists_cls_plug_mul hc hp (by omega) hd hw hmem
    exact ⟨w', hw', hmem', h.trans (congrArg _ hx)⟩
  -- the inverse of a move is a move
  have hinv : ∀ (d : MoveData n 0 k) η, IsDataMove d (straight n 0) η →
      ∀ x, P x → P ((cls N η)⁻¹ * x) := fun d η hd x hx => by
    obtain ⟨δ, hδ, hm⟩ := hd.isBoxMove.symm
    obtain ⟨M, d', hwd, hd'⟩ := hm.exists_isDataMove
    have hδ' : cls N δ = 1 := hδ.cls_congr.trans (cls_straight N)
    rw [d.weight_eq, d'.weight_eq] at hwd
    rcases (show k ≤ M by omega).lt_or_eq with hlt | rfl
    · have h : cls N η = 1 := (cls_eq_iff.2 (.rel _ _ (Or.inl (hd'.isBoxMove.of_le
        (by rw [d'.weight_eq]; omega))))).trans hδ'
      rwa [h, inv_one, one_mul]
    obtain ⟨η', hη'⟩ := hd'.transfer (straight n 0)
    obtain ⟨c, hcf⟩ := exists_left_factor d'
    have key : ∀ γ γ', IsDataMove d' γ γ' → cls N γ' = cls N c * cls N γ := fun γ γ' hγ => by
      have h' := hcf γ γ' hγ
      rw [d'.weight_eq] at h'
      exact cls_eq_iff.2 h'.succ_of_odd
    have e : (cls N η)⁻¹ = cls N η' := by
      rw [key _ _ hη', cls_straight, mul_one]
      exact (eq_inv_of_mul_eq_one_left ((key _ _ hd').symm.trans hδ')).symm
    exact e ▸ hstep d' η' hη' x hx
  have hcl : cls N X ∈ Subgroup.closure (cls N '' {η | ∃ (M : ℕ) (d : MoveData n 0 M),
      d.weight = a ∧ IsDataMove d (straight n 0) η}) := by
    have h := level_le_closure_sup N a ((cls_mem_level_iff (show a ≤ N by omega)).2 hX)
    rwa [level_two_mul_succ, level_eq_bot (show N ≤ 2 * (k + 1 + 1) by omega), sup_bot_eq] at h
  have hP : P (cls N X) := by
    generalize cls N X = x at hcl ⊢
    induction hcl using Subgroup.closure_induction_left with
    | one => exact h1
    | mul_left x hx y _ hy =>
      obtain ⟨η, ⟨M, d, hwd, hd⟩, rfl⟩ := hx
      rw [d.weight_eq] at hwd
      obtain rfl : M = k := by omega
      exact hstep d η hd _ hy
    | inv_mul_cancel x hx y _ hy =>
      obtain ⟨η, ⟨M, d, hwd, hd⟩, rfl⟩ := hx
      rw [d.weight_eq] at hwd
      obtain rfl : M = k := by omega
      exact hinv d η hd _ hy
  obtain ⟨w, hw, hmem, hx⟩ := hP
  exact ⟨_, _, _, hc, w, hw, hmem, zigzag_isIsotopic hε, cls_eq_iff.1 hx.symm⟩

end FiniteTypeFoundations.Slots

end
