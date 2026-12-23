/-
The part of the chart of a node near one component of the framed link of a clasper.
-/
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.SurgeryHomology
import Mathlib.Analysis.Convex.Contractible

/-!
# A slot of a node

The chart of a node of a clasper need not be injective, because both ends of an edge may lie at the
node.  It is injective on a star-shaped part of its domain which contains the component of the
framed link at one slot and most of the other two.

## Main definitions and results

* `StatementNotions.NullType.slotRegion`: the part of the domain.
* `StatementNotions.NullType.injOn_slotRegion`: the chart is injective there.
* `StatementNotions.NullType.simplyConnectedSpace_slotRegion`: the image is simply connected.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

/-- The coordinate of a point of the standard model in the direction of the slot `i`. -/
def slotCoord (i : Fin 3) (p : ℝ × ℂ) : ℝ :=
  ((starRingEnd ℂ) (slotDir i) * p.2).re

/-- The direction of one slot seen from another. -/
theorem conj_slotDir_mul_slotDir (i k : Fin 3) :
    (starRingEnd ℂ) (slotDir i) * slotDir k = slotDir (k - i) := by
  have h1 : ‖slotDir i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 : (starRingEnd ℂ) (slotDir i) * slotDir i = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num
  conv_lhs => rw [← add_sub_cancel i k, slotDir_add, ← mul_assoc, h2, one_mul]

/-- The coordinate of a rotated point in the direction of its slot. -/
theorem slotCoord_slotRot_self (i : Fin 3) (q : ℝ × ℂ) : slotCoord i (slotRot i q) = q.2.re := by
  show ((starRingEnd ℂ) (slotDir i) * (slotDir i * q.2)).re = _
  rw [← mul_assoc, conj_slotDir_mul_slotDir, sub_self]
  simp [slotDir]

/-- A bound for the coordinate of a rotated point in the direction of another slot. -/
theorem slotCoord_slotRot_le {i k : Fin 3} (h : i ≠ k) (q : ℝ × ℂ) :
    slotCoord i (slotRot k q) ≤ ‖q.2 - 1‖ - 1 / 2 := by
  show ((starRingEnd ℂ) (slotDir i) * (slotDir k * q.2)).re ≤ _
  rw [← mul_assoc, conj_slotDir_mul_slotDir]
  have h1 : ‖slotDir (k - i)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 := Complex.re_le_norm (slotDir (k - i) * (q.2 - 1))
  rw [norm_mul, h1, one_mul, mul_sub, mul_one, Complex.sub_re,
    slotDir_re_of_ne_zero (sub_ne_zero.2 h.symm)] at h2
  linarith

/-- The part of the domain of the chart of a node near the component at the slot `k`: it reaches up
to `31 / 10` in the direction of this slot and up to `21 / 10` in the directions of the others. -/
def slotRegion (k : Fin 3) : Set (ℝ × ℂ) :=
  {p | p ∈ nodeDomain ∧ ∀ i, slotCoord i p < if i = k then 31 / 10 else 21 / 10}

/-- This part is open. -/
theorem isOpen_slotRegion (k : Fin 3) : IsOpen (slotRegion k) := by
  have h : slotRegion k = nodeDomain ∩
      ⋂ i, {p | slotCoord i p < if i = k then 31 / 10 else 21 / 10} := by
    ext p
    simp [slotRegion]
  rw [h]
  refine (isOpen_chartDomain (Sum.inr (Sum.inr 0) : Fin 0 ⊕ Fin 0 ⊕ Fin 1)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const)
  unfold slotCoord
  fun_prop

/-- A criterion for the points near a slot. -/
theorem slotRot_mem_slotRegion {i k : Fin 3} {q : ℝ × ℂ} (hq : slotRot i q ∈ nodeDomain)
    (h1 : q.2.re < if i = k then 31 / 10 else 21 / 10) (h2 : ‖q.2 - 1‖ < 26 / 10) :
    slotRot i q ∈ slotRegion k := by
  refine ⟨hq, fun j => ?_⟩
  by_cases hj : j = i
  · rw [hj, slotCoord_slotRot_self]
    exact h1
  · refine (slotCoord_slotRot_le hj q).trans_lt ?_
    split_ifs <;> linarith

/-- This part is star-shaped about the origin. -/
theorem smul_mem_slotRegion {k : Fin 3} {p : ℝ × ℂ} (hp : p ∈ slotRegion k) {a : ℝ} (h0 : 0 ≤ a)
    (h1 : a ≤ 1) : a • p ∈ slotRegion k := by
  refine ⟨smul_mem_nodeDomain hp.1 h0 h1, fun i => ?_⟩
  have e : slotCoord i (a • p) = a * slotCoord i p := by
    show ((starRingEnd ℂ) (slotDir i) * (a • p.2)).re = _
    rw [mul_smul_comm, Complex.real_smul, Complex.re_ofReal_mul]
    rfl
  rw [e]
  have hc : (0 : ℝ) < if i = k then 31 / 10 else 21 / 10 := by split_ifs <;> norm_num
  have := hp.2 i
  rcases le_total 0 (slotCoord i p) with h | h <;> nlinarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn) (k : Fin 3)

omit [T2Space M] in
include h in
/-- The chart of a node is injective near the component at a slot. -/
theorem injOn_slotRegion : InjOn (χ (Sum.inr (Sum.inr v))) (slotRegion k) := by
  intro p hp p' hp' e
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp.1 hp'.1).1 e with
    ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, q, -, rfl, rfl⟩
  · exact e
  · exfalso
    have hne : endSlot x ≠ endSlot y := fun hs =>
      hxy (eq_of_endConstituent_eq_of_endSlot_eq (hx.trans hy.symm) hs)
    have h1 := hp.2 (endSlot x)
    have h2 := hp'.2 (endSlot y)
    rw [slotCoord_slotRot_self] at h1 h2
    have h3 : (stdFlip (twist (ends x).1) q).2.re = 26 / 5 - q.2.re := by
      unfold stdFlip
      split_ifs <;> simp [Complex.sub_re]
    rw [h3] at h2
    split_ifs at h1 h2 with i1 i2
    · exact hne (i1.trans i2.symm)
    all_goals linarith

include h in
/-- The image of this part of the chart, seen in the complement of no component of a link, is simply
connected. -/
theorem simplyConnectedSpace_slotRegion {c : ℕ} (L : Knot.Link (𝓡 3) M c) :
    SimplyConnectedSpace
      {x : L.complementOf ∅ | (x : M) ∈ χ (Sum.inr (Sum.inr v)) '' slotRegion k} := by
  have hmem : ∀ p : M, p ∈ L.complementOf ∅ := fun p =>
    (L.mem_complementOf ∅ p).2 fun i hi => absurd hi (Finset.notMem_empty i)
  have hemb := isOpenEmbedding_domRestrict_of_injOn (isOpen_slotRegion k)
    ((h.1 (Sum.inr (Sum.inr v))).continuousOn.mono fun p hp => hp.1) (injOn_slotRegion h v k)
  let f : slotRegion k → L.complementOf ∅ := fun p => ⟨χ (Sum.inr (Sum.inr v)) p, hmem _⟩
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp (hemb.continuous.subtype_mk _) continuous_subtype_val
      hemb.isEmbedding
  have hr : range f =
      {x : L.complementOf ∅ | (x : M) ∈ χ (Sum.inr (Sum.inr v)) '' slotRegion k} := by
    ext x
    exact ⟨fun ⟨p, hp⟩ => ⟨p, p.2, congrArg Subtype.val hp⟩,
      fun ⟨p, hp, e⟩ => ⟨⟨p, hp⟩, Subtype.ext e⟩⟩
  have hz : (0 : ℝ × ℂ) ∈ slotRegion k := by
    refine ⟨Or.inl ⟨by simp, by simp⟩, fun i => ?_⟩
    simp only [slotCoord, Prod.snd_zero, mul_zero, Complex.zero_re]
    split_ifs <;> norm_num
  have : ContractibleSpace (slotRegion k) := StarConvex.contractibleSpace (x := (0 : ℝ × ℂ))
    (starConvex_zero_iff.2 fun p hp a h0 h1 => smul_mem_slotRegion hp h0 h1) ⟨0, hz⟩
  have : ContractibleSpace (range f) := hf.toHomeomorph.symm.contractibleSpace
  rw [← hr]
  infer_instance

end StatementNotions.NullType

end
