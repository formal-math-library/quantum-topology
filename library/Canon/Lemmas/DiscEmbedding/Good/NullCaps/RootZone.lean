/-
No translate of the root surface near its core meets the copies.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyDisjoint
import Canon.Lemmas.DiscEmbedding.Good.CopyPlan

/-!
# The zone of the root surface

All numbers of the layout of depth `k` are at least the offset of the copy of the root, so every
translate of the root surface thickened by less than this offset misses the union of the copies.
What is built near the copies misses the root surface itself, and the curves of the latter reach
the copies along straight segments in its fibres.

## Main results

* `DiscEmbedding.CopyLayout.smul_root_notMem_support`.
-/

open Set Complex
open scoped Pointwise

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}

/-- **A translate of the root surface thickened below all numbers misses the union.** -/
theorem CopyLayout.smul_root_notMem_support {L : CopyLayout A} (hL : L.IsValid)
    (hst : ∀ i, L.a₀ ≤ L.stageVal i) (hp : ∀ m, L.a₀ ≤ L.p m) (g : G) {u' : A.Ω₀ × ℂ}
    (hu' : squareNorm u'.2 < L.a₀) : g • A.φ₀ u' ∉ L.support := by
  have hu'δ : squareNorm u'.2 < A.δ := hu'.trans hL.a₀_mem.2
  have hside : ∀ h : Bool, |(sideFlip h u'.2).re| < L.a₀ := fun h =>
    (abs_sideFlip_re h _).trans_lt ((le_max_left _ _).trans_lt hu')
  have him : |u'.2.im| < L.a₀ := (le_max_right _ _).trans_lt hu'
  intro he
  simp only [support, mem_union, mem_iUnion, mem_image] at he
  rcases he with (⟨g', k, u, hu, he⟩ | ⟨g', c, u, hu, he⟩) | ⟨g', u, hu, he⟩
  · obtain ⟨h₁, h₂⟩ := squareNorm_lt_of_mem_capChartPart hL hu
    exact A.eq_cap_root (g'⁻¹ * g) k u u' h₁ h₂ hu'δ (by rw [mul_smul, ← he, inv_smul_smul])
  · obtain ⟨-, z, hz, -, h₀, -, hx₁, hx₂⟩ := A.eq_child_root (g'⁻¹ * g) c u u'
      (squareNorm_lt_of_mem_childChartPart hL hu) hu'δ (by rw [mul_smul, ← he, inv_smul_smul])
    rcases torus_of_mem_childChartPart (w := u'.2) hL hu hz h₀
        (((le_abs_self _).trans_lt (hside c.2)).trans hL.a₀_mem.2) hx₁ hx₂ with
      ⟨i, -, -, -, -, hle⟩ | ⟨m, -, -, -, -, hle⟩
    · linarith [hst i, le_abs_self (sideFlip c.2 u'.2).re, hside c.2]
    · linarith [hp m, le_abs_self (sideFlip c.2 u'.2).re, hside c.2, (hL.move_mem m).2.2.1]
  · obtain ⟨-, heq⟩ := A.eq_root_root (g'⁻¹ * g) u u' (squareNorm_lt_of_mem_rootChartPart hL hu)
      hu'δ (by rw [mul_smul, ← he, inv_smul_smul])
    rcases hu with ⟨-, hv | ⟨i, z, -, -, -, hv, -⟩⟩ | ⟨m, -, z, -, -, -, hv, -⟩
    · rw [heq] at hv
      rw [hv, squareNorm_diagPoint hL.a₀_mem.1.le] at hu'
      exact lt_irrefl _ hu'
    · rw [heq] at hv
      change u'.2.im = L.a₀ at hv
      linarith [le_abs_self u'.2.im]
    · rw [heq] at hv
      linarith [hp m, (hL.move_mem m).2.2.1, show squareNorm u'.2 = L.q m from hv]

namespace CopyRoutes

variable {P : PlumbingList A} (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

theorem rootOffset_le_copyValue (T : ℕ) (i : Fin (Nat.card (MoveIndex P k) + 1)) (f : Fin 3) :
    rootOffset P k ≤ copyValue (unit P k) (Nat.card (MoveIndex P k) + 1) T i f := by
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (unit_pos k).le
  simp

/-- The offset of the root is the least offset of a copy of a child. -/
theorem a₀_le_stageVal (i : (R.layout k).StageCopy) :
    (R.layout k).a₀ ≤ (R.layout k).stageVal i := by
  rcases i with c | m
  · exact le_rfl
  · exact rootOffset_le_copyValue k _ _ _

/-- The offset of the root is at most the radius of a torus. -/
theorem a₀_le_p (m : (R.layout k).Move) : (R.layout k).a₀ ≤ (R.layout k).p m :=
  rootOffset_le_copyValue k _ _ _

/-- Every translate of the root surface thickened below its offset misses the union. -/
theorem smul_root_notMem_support (g : G) {u' : A.Ω₀ × ℂ}
    (hu' : squareNorm u'.2 < (R.layout k).a₀) : g • A.φ₀ u' ∉ (R.layout k).support :=
  (R.layout k).smul_root_notMem_support (R.isValid_layout k) (R.a₀_le_stageVal k) (R.a₀_le_p k)
    g hu'

/-- The union, with the thin root surface, misses its translates. -/
theorem disjoint_smul_union_rootZone {x : G} (hx : x ≠ 1) :
    Disjoint ((R.layout k).support ∪ A.φ₀ '' {u | squareNorm u.2 < (R.layout k).a₀})
      (x • ((R.layout k).support ∪ A.φ₀ '' {u | squareNorm u.2 < (R.layout k).a₀})) := by
  refine disjoint_left.2 fun e he he' => ?_
  obtain ⟨e', he', hee⟩ := he'
  change x • e' = e at hee
  rcases he with he | ⟨u, hu, rfl⟩ <;> rcases he' with he' | ⟨u', hu', rfl⟩
  · exact disjoint_left.1 (CopyLayout.disjoint_smul_support (R.isValid_layout k) hx) he
      ⟨e', he', hee⟩
  · exact R.smul_root_notMem_support k x hu' (hee.symm ▸ he)
  · exact R.smul_root_notMem_support k x⁻¹ hu (by rwa [← hee, inv_smul_smul])
  · have hδ := (R.isValid_layout k).a₀_mem.2
    exact hx (A.eq_root_root x u u' (lt_trans hu hδ) (lt_trans hu' hδ) hee.symm).1

end CopyRoutes

end DiscEmbedding
