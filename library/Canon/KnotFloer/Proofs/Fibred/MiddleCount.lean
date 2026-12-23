/-
The middle count of states and the weighted determinant without two odd parts.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Vanishing
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SheetPattern
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SlabReading
import Canon.KnotFloer.Proofs.Fibred.DiscCircle
import Canon.KnotFloer.Proofs.Fibred.TwoPartsDescent

/-!
# The middle count of the states of a slab flow

The middle count of a state of a flow over the slab of a sheet is the number of saddles it holds.
A domain of the flow is one of the sheet, whose corners sum to zero, so the count is the same at
both its ends.  So when the piece has no two odd parts and the cut an isolated flow, one count
alone has an odd number of states, and the connection matrix weighted by the middle fibres has a
unit as its determinant.

## Main definitions

* `FarFloer.FibredDetection.saddleCount`, `middleWeight`

## Main results

* `FarFloer.FibredDetection.saddleCount_eq_of_isDomain`
* `FarFloer.FibredDetection.isUnit_det_middleWeight`
-/

noncomputable section

open Set Filter Topology Function
open Canon Canon.Sutured
open scoped Manifold ContDiff LaurentPolynomial

namespace FarFloer.FibredDetection

open SideFlow (mid outer SlabIndex)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}

open Classical in
/-- The number of saddles of a sheet flow in a set. -/
def saddleCount {h s : N → ℝ} {φ : N → ℂ} (G : SheetFlow o h s φ) (x : Set N) : ℤ :=
  ∑ z, if G.saddle z ∈ x then 1 else 0

open Classical in
/-- One on the pairs of middle zeros over one saddle, zero elsewhere. -/
def middleWeight {d m n : ℕ} (lo hi : SlabIndex d m ≃ Fin n) (i j : Fin n) : ℤ :=
  if ∃ z, i = lo (mid z) ∧ j = hi (mid z) then 1 else 0

variable [T2Space N] [CompactSpace N] {Q : Piece N} {φ : N → ℂ} {s : N → ℝ}
  {G : SheetFlow o Q.height s φ} {F : SideFlow o Q.height s} {d : ℕ}
  {lo hi : SlabIndex d G.size ≃ Fin F.size} {c : ℝ}

omit [T2Space N] [CompactSpace N] in
/-- The separatrices out of a saddle are in the disc out of its middle zero of index one, those
into it in the disc into that of index two. -/
theorem separatrices_of_isSlabReading (hR : F.IsSlabReading G lo hi c) (z : Fin G.size) :
    (∀ q, φ q = 1 → q ∈ unstableIn Q.height G.field (G.saddle z) →
      q ∈ unstableIn Q.height F.field (F.low (lo (mid z)))) ∧
    ∀ q, φ q = 1 → q ∈ stableIn Q.height G.field (G.saddle z) →
      q ∈ stableIn Q.height F.field (F.high (hi (mid z))) := by
  refine ⟨fun q hq hq' => ?_, fun q hq hq' => ?_⟩
  · obtain ⟨γ, -, hpos, rfl, -⟩ := id hq'
    exact (hR.mem_unstableIn _ (hpos 0 self_mem_Iic) hq (mid z)).2 ⟨z, rfl, hq'⟩
  · obtain ⟨γ, -, hpos, rfl, -⟩ := id hq'
    exact (hR.mem_stableIn _ (hpos 0 self_mem_Ici) hq (mid z)).2 ⟨z, rfl, hq'⟩

/-- **A domain does not change the middle count.** -/
theorem saddleCount_eq_of_isDomain (hφ : Q.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hR : F.IsSlabReading G lo hi c) {x y : Set N} {D : N → ℤ} (hD : F.IsDomain x y D) :
    saddleCount G x = saddleCount G y := by
  classical
  obtain ⟨hd, hd0, hcor⟩ := G.isDomain_of_sideFlow F (fun z => lo (mid z)) (fun z => hi (mid z))
    (fun z => (separatrices_of_isSlabReading hR z).1)
    (fun z => (separatrices_of_isSlabReading hR z).2)
    hφ.contMDiff (hR.regular_eq.le.trans inter_subset_left)
    (fun z => hR.rise _ (G.saddle_mem z).1 (G.saddle_mem z).2.1) hD
  choose v hv hsum using hcor
  have h := G.sum_corners_eq_zero hφ hs hd hd0 (v := v) fun z => hv z
  simp only [hsum, Finset.sum_sub_distrib] at h
  exact sub_eq_zero.1 h

/-- Linked states have the same middle count. -/
theorem saddleCount_eq_of_isLinked (hφ : Q.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hR : F.IsSlabReading G lo hi c) {x y : Set N} (h : IsLinked F x y) :
    saddleCount G x = saddleCount G y := by
  obtain ⟨D, hD | hD, -⟩ := h
  · exact saddleCount_eq_of_isDomain hφ hs hR hD
  · exact (saddleCount_eq_of_isDomain hφ hs hR hD).symm

/-- The middle count of a state is the sum of the middle weights of its connections. -/
theorem saddleCount_iUnion (hR : F.IsSlabReading G lo hi c)
    (hmid : ∀ z, IsConnected (F.connection (lo (mid z)) (hi (mid z))))
    (σ : Equiv.Perm (Fin F.size)) (p : Fin F.size → N) (hp : ∀ i, p i ∈ F.connection i (σ i)) :
    saddleCount G (⋃ i, connectedComponentIn (F.connection i (σ i)) (p i)) =
      ∑ i, middleWeight lo hi i (σ i) := by
  classical
  obtain ⟨θ, hθ⟩ := exists_isFlowOf F.contMDiff_field
  have hsad : ∀ z, G.saddle z ∈ F.connection (lo (mid z)) (hi (mid z)) :=
    G.saddle_mem_connection F (fun z => lo (mid z)) (fun z => hi (mid z))
      (fun z => (separatrices_of_isSlabReading hR z).1)
      fun z => (separatrices_of_isSlabReading hR z).2
  have hiff : ∀ z, G.saddle z ∈ ⋃ i, connectedComponentIn (F.connection i (σ i)) (p i) ↔
      σ (lo (mid z)) = hi (mid z) := fun z => by
    constructor
    · intro hz
      obtain ⟨i, hi'⟩ := mem_iUnion.1 hz
      obtain ⟨rfl, h2⟩ := eq_of_mem_connection F hθ (connectedComponentIn_subset _ _ hi') (hsad z)
      exact h2
    · intro hz
      refine mem_iUnion.2 ⟨lo (mid z), ?_⟩
      have h := hp (lo (mid z))
      rw [hz] at h ⊢
      exact (hmid z).isPreconnected.subset_connectedComponentIn h subset_rfl (hsad z)
  rw [← lo.sum_comp (fun i => middleWeight lo hi i (σ i)), Fintype.sum_sum_type]
  have hzero : ∀ k : SlabIndex d G.size, (∀ z, k ≠ mid z) →
      middleWeight lo hi (lo k) (σ (lo k)) = 0 := fun k hk => by
    rw [middleWeight, if_neg fun ⟨z, hz, _⟩ => hk z (lo.injective hz)]
  rw [Finset.sum_eq_zero fun a _ => hzero (.inl a) (by simp [mid]), zero_add, Fintype.sum_sum_type,
    Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin G.size)))
      (f := fun z => middleWeight lo hi (lo (.inr (.inr z))) (σ (lo (.inr (.inr z)))))
      fun z _ => hzero _ (by simp [mid]), add_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [middleWeight]
  exact if_congr ((hiff z).trans ⟨fun h => ⟨z, rfl, h⟩, fun ⟨z', h1, h2⟩ => by
    obtain rfl : z = z' := by simpa [mid] using lo.injective h1
    exact h2⟩) rfl rfl

/-- An isolated state of middle count `k₀` in a flow without two odd parts makes that count the
only one of an odd number of states. -/
theorem odd_ncard_saddleCount_iff (hφ : Q.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hh : Chartwise.IsCompactSide Q.height) (hR : F.IsSlabReading G lo hi c)
    (hno : ¬ HasTwoParts o Q.height s) {x : Set N} (hx : F.IsIsolated x) (k : ℤ) :
    Odd {y | F.IsState y ∧ saddleCount G y = k}.ncard ↔ k = saddleCount G x := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf F.contMDiff_field
  have hfin : ∀ k, {y | F.IsState y ∧ saddleCount G y = k}.Finite := fun k =>
    (finite_setOf_isState F fun i j => finite_connectionOrbits F hh hs hθ i j).subset
      fun y hy => hy.1
  constructor
  · intro hodd
    by_contra hk
    exact hno ⟨F, {x}, _, ⟨x, hx⟩, isOddPart_singleton hx,
      isOddPart_fibre (fun y z _ _ h => saddleCount_eq_of_isLinked hφ hs hR h) hodd,
      disjoint_singleton_left.2 fun h => hk h.2.symm⟩
  · rintro rfl
    set L := {y | F.IsState y ∧ saddleCount G y = saddleCount G x}
    have hxL : x ∈ L := ⟨hx.1, rfl⟩
    by_contra hodd
    have heven : Odd (L \ {x}).ncard := by
      have h1 := ncard_sdiff_singleton_add_one hxL (hfin _)
      rw [Nat.not_odd_iff_even, ← h1, Nat.even_add_one, Nat.not_even_iff_odd] at hodd
      exact hodd
    refine hno ⟨F, {x}, L \ {x}, ⟨x, hx⟩, isOddPart_singleton hx,
      ⟨fun y hy => hy.1.1, fun y hy z hz hyz => ⟨⟨hz, ?_⟩, fun hzx => ?_⟩, heven⟩,
      disjoint_sdiff_right⟩
    · exact (saddleCount_eq_of_isLinked hφ hs hR hyz).symm.trans hy.1.2
    · rw [mem_singleton_iff] at hzx
      subst hzx
      obtain ⟨D, hD, hD'⟩ := hyz
      exact not_isLinked_of_isIsolated hx hy.1.1 ⟨D, hD.symm, hD'⟩

omit d lo hi in
/-- **Without two parts the middle weighted determinant is a unit.**  If a flow extends one of a
cut with an isolated state over the slab of a sheet, reading as a middle band about it, and its
side has no two odd parts, the determinant of its connection matrix weighted by the middle fibres
is a unit. -/
theorem isUnit_det_middleWeight {h₀ s₀ : N → ℝ} {F₀ : SideFlow o h₀ s₀}
    {lo hi : SlabIndex F₀.size G.size ≃ Fin F.size} (hφ : Q.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hh₀ : Chartwise.IsCompactSide h₀)
    (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀) (hE : F.IsSlabExtension F₀ (Q.sheet φ) lo hi)
    (hR : F.IsSlabReading G lo hi c) (hno : ¬ HasTwoParts o Q.height s) {x₀ : Set N}
    (hx₀ : F₀.IsIsolated x₀) : IsUnit (connectionMatrix F (middleWeight lo hi)).det := by
  classical
  obtain ⟨θ, hθ⟩ := exists_isFlowOf F.contMDiff_field
  refine isUnit_det_connectionMatrix F hθ
    (fun i j => finite_connectionOrbits F Q.isCompactSide hs hθ i j) _ (saddleCount G)
    (fun σ p hp => saddleCount_iUnion hR hE.middle σ p hp)
    (odd_ncard_saddleCount_iff hφ hs Q.isCompactSide hR hno
      ((isTransfer_extendedState hE Q.isCompactSide hs hh₀ hs₀).isIsolated hx₀))

end FarFloer.FibredDetection
