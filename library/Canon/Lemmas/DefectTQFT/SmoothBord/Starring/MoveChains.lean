/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Embedded
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Circuit

/-!
# Linear Pachner moves of barycentric coordinates

When linear Pachner moves join two embedded complexes, deformations and exchanges join their
barycentric coordinates.

## Main result

* `DefectTQFT.Linear.areJoined_of_moves`: chains of linear Pachner moves.
-/

open Set Filter Topology Module Manifold

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

variable [DecidableEq E]

section

variable {p : Fin N → E} {Q : Finset E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_comp_eq_sum {M : Type*} [AddCommMonoid M] (hp : Function.Injective p)
    (hQ : (Q : Set E) ⊆ range p) {f : E → M} (hf : ∀ q ∉ Q, f q = 0) :
    ∑ i, f (p i) = ∑ q ∈ Q, f q := by
  have h : ∑ q ∈ Q, f q = ∑ q ∈ Finset.univ.image p, f q :=
    Finset.sum_subset (fun q hq => by
      obtain ⟨i, rfl⟩ := hQ hq
      exact Finset.mem_image_of_mem p (Finset.mem_univ i)) fun q _ hq => hf q hq
  rw [h, Finset.sum_image hp.injOn]

/-- Convex weights on `Q`, read through numbers of the points. -/
theorem isWeighted_comp (hp : Function.Injective p) (hQ : (Q : Set E) ⊆ range p) {y : E →₀ ℝ}
    (h₀ : ∀ v, 0 ≤ y v) (h₁ : mass y = 1) (hy : y.support ⊆ Q) :
    IsWeighted p (Finset.univ.filter (p · ∈ Q)) (point y) fun i => y (p i) := by
  have h : ∀ q ∉ Q, y q = 0 := fun q hq => Finsupp.notMem_support_iff.1 fun h => hq (hy h)
  refine ⟨fun i => h₀ _, ?_, fun i hi => h _ (by simpa using hi), ?_⟩
  · rw [sum_comp_eq_sum hp hQ h, ← mass_eq_sum hy, h₁]
  · rw [sum_comp_eq_sum (f := fun q => y q • q) hp hQ fun q hq => by rw [h q hq, zero_smul],
      point_eq_sum hy]

/-- Weights on numbered points are weights on the points. -/
theorem IsWeighted.exists_comp_eq (hp : Function.Injective p) {z : E} {x : Fin N → ℝ}
    (h : IsWeighted p (Finset.univ.filter (p · ∈ Q)) z x) :
    ∃ y : E →₀ ℝ, (∀ v, 0 ≤ y v) ∧ mass y = 1 ∧ y.support ⊆ Q ∧ point y = z ∧
      ∀ i, y (p i) = x i := by
  set y := ∑ i, Finsupp.single (p i) (x i) with hy
  have h₁ (i) : y (p i) = x i := by
    rw [hy, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj =>
      Finsupp.single_eq_of_ne fun e => hj (hp e.symm), Finsupp.single_eq_same]
  have h₂ (v) (hv : v ∉ range p) : y v = 0 := by
    rw [hy, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun e => hv ⟨j, e.symm⟩
  refine ⟨y, fun v => ?_, ?_, fun v hv => ?_, ?_, h₁⟩
  · by_cases hv : v ∈ range p
    · obtain ⟨i, rfl⟩ := hv
      exact (h₁ i).symm ▸ h.nonneg i
    · exact (h₂ v hv).ge
  · rw [hy, map_sum, ← h.sum_eq_one]
    exact Finset.sum_congr rfl fun i _ => by simp [mass]
  · by_contra hvQ
    refine Finsupp.mem_support_iff.1 hv ?_
    by_cases hv' : v ∈ range p
    · obtain ⟨i, rfl⟩ := hv'
      rw [h₁, h.eq_zero i (by simpa using hvQ)]
    · exact h₂ v hv'
  · rw [hy, map_sum, ← h.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by simp [point]

end

/-- One linear Pachner move. -/
theorem IsMove.exists_isCoordinates [FiniteDimensional ℝ E] {T T' : Chain E} {Y : Set (Finset E)}
    (h : IsMove Y T T') (hT : IsEmbedded T) : ∃ W : Finset E, ∀ {N : ℕ} {p : Fin N → E}
      {F : E → Fin N → ℝ} {U : Set E}, Function.Injective p → (W : Set E) ⊆ range p →
      IsCoordinates p F T → point '' weights T ⊆ U →
      ∃ F' : E → Fin N → ℝ, IsCoordinates p F' T' ∧ AreJoined 𝓘(ℝ, E) U F F' ∧
        ∀ z ∉ point '' weights T, F' z = F z := by
  have hT' := h.isEmbedded hT
  have hcar := h.carrier_eq
  obtain ⟨Q, c, hc, hQ, rfl⟩ := h
  have hQT : ∀ q ∈ Q, T (Q.erase q) = if 0 < c q then 1 else 0 := fun q hq => (hQ q hq).2
  refine ⟨Q, fun {N p F U} hp hW hF hU => ?_⟩
  set R : Finset (Fin N) := Finset.univ.filter fun i => p i ∈ Q with hR
  have hRQ : ∀ i, i ∈ R ↔ p i ∈ Q := fun i => by simp [hR]
  have hRim : R.image p = Q := by
    ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact (hRQ i).1 hi
    · obtain ⟨i, rfl⟩ := hW h
      exact Finset.mem_image_of_mem p ((hRQ i).2 h)
  have hRset : p '' (R : Set (Fin N)) = Q := by rw [← Finset.coe_image, hRim]
  let f : E → ℝ := fun q => if q ∈ Q then c q else 0
  have hf : ∀ q ∉ Q, f q = 0 := fun q hq => if_neg hq
  have hf' : ∀ q ∈ Q, f q = c q := fun q hq => if_pos hq
  have hcard : R.card = finrank ℝ E + 2 := by
    rw [← hc.card_eq, ← hRim, Finset.card_image_of_injective _ hp]
  have hne : ∀ i, f (p i) ≠ 0 ↔ i ∈ R := fun i => by
    rw [hRQ]
    exact ⟨fun h => by_contra fun h' => h (hf _ h'), fun h => (hf' _ h).symm ▸ hc.ne_zero _ h⟩
  have hsum : ∑ i, f (p i) = 0 := by
    rw [sum_comp_eq_sum hp hW hf, Finset.sum_congr rfl hf', hc.sum_eq_zero]
  have hsmul : ∑ i, f (p i) • p i = 0 := by
    rw [sum_comp_eq_sum (f := fun q => f q • q) hp hW fun q hq => by rw [hf q hq, zero_smul],
      Finset.sum_congr rfl fun q hq => by rw [hf' q hq], hc.sum_smul_eq_zero]
  have hind : ∀ i ∈ R, AffineIndependent ℝ fun j : R.erase i => p j := fun i hi =>
    (hc.affineIndependent (p i) ((hRQ i).1 hi)).comp_embedding
      ⟨fun j => ⟨p j, Finset.mem_erase.2 ⟨fun e => (Finset.mem_erase.1 j.2).1 (hp e),
        (hRQ j).1 (Finset.mem_of_mem_erase j.2)⟩⟩, fun j j' h =>
        Subtype.ext (hp (congrArg Subtype.val h))⟩
  have hconv : ∀ z ∈ convexHull ℝ (p '' R), ∃ y ∈ weights T, point y = z ∧
      ∃ q ∈ Q, 0 < c q ∧ y.support ⊆ Q.erase q := by
    intro z hz
    rw [hRset, Finset.mem_convexHull'] at hz
    obtain ⟨w, hw₀, hw₁, rfl⟩ := hz
    obtain ⟨t, -, ht, q, hq, hcq, hs⟩ := hc.exists_sub (support_weigh Q w) fun v => by
      by_cases hv : v ∈ Q
      · exact (weigh_apply_of_mem w hv).symm ▸ hw₀ v hv
      · exact (weigh_apply_of_notMem w hv).ge
    refine ⟨_, ⟨ht, ?_, Q.erase q, ?_, hs⟩, ?_, q, hq, hcq, hs⟩
    · rw [hc.mass_sub, mass_weigh, hw₁]
    · rw [Finsupp.mem_support_iff, hQT q hq, if_pos hcq]
      exact one_ne_zero
    · rw [hc.point_sub, point_weigh]
  have hFw : ∀ z ∈ convexHull ℝ (p '' R),
      IsWeighted p R z (F z) ∧ ∃ i, 0 < f (p i) ∧ F z i = 0 := by
    intro z hz
    obtain ⟨y, hy, rfl, q, hq, hcq, hyq⟩ := hconv z hz
    refine ⟨?_, ?_⟩
    · rw [funext (hF.eq y hy)]
      exact isWeighted_comp hp hW hy.1 hy.2.1 (hyq.trans (Finset.erase_subset _ _))
    · obtain ⟨i, rfl⟩ := hW hq
      refine ⟨i, (hf' _ hq).symm ▸ hcq, ?_⟩
      rw [hF.eq y hy]
      exact Finsupp.notMem_support_iff.1 fun h => Finset.notMem_erase _ _ (hyq h)
  obtain ⟨F', h₁, h₂, h₃⟩ := exists_otherSide hcard hne hsum hsmul hind fun z hz => (hFw z hz).1
  have hmem : ∀ z ∈ convexHull ℝ (p '' R), z ∈ point '' weights T := fun z hz => by
    obtain ⟨y, hy, rfl, -⟩ := hconv z hz
    exact ⟨y, hy, rfl⟩
  refine ⟨F', ⟨fun y hy i => ?_, fun y hy => ?_, fun y hy => ?_⟩,
    areJoined_of_circuit hcard hne hsum hsmul hind (fun z hz => ?_) hFw h₁ h₂
      fun z hz => hU (hmem z hz), fun z hz => h₂ z fun h => hz (hmem z h)⟩
  · obtain ⟨hy₀, hy₁, S, hS, hyS⟩ := hy
    rcases (hc.mem_support_iff hQT).1 hS with ⟨hST, hSQ⟩ | ⟨q, hq, hcq, rfl⟩
    · by_cases hz : point y ∈ convexHull ℝ (p '' R)
      · obtain ⟨x, hx₀, hx₁, hxQ, hxz, hxi⟩ := (h₁ _ hz).1.exists_comp_eq hp
        rw [← hxi, hc.eq_of_point_eq hQT hT hx₀ hx₁ hxQ hy₀ hy₁ hST hSQ hyS hxz]
      · rw [h₂ _ hz, hF.eq y ⟨hy₀, hy₁, S, hST, hyS⟩]
    · have hw := isWeighted_comp hp hW hy₀ hy₁ (hyS.trans (Finset.erase_subset _ _))
      have hz := hw.mem_convexHull
      obtain ⟨j, rfl⟩ := hW hq
      exact congrFun (IsWeighted.unique (Finset.card_pos.1 (by omega)) hne hsum hsmul hind
        (h₁ _ hz).1 hw (h₁ _ hz).2 ⟨j, (hf' _ hq).symm ▸ hcq, Finsupp.notMem_support_iff.1 fun h =>
          Finset.notMem_erase _ _ (hyS h)⟩) i
  · obtain ⟨y', hy', e⟩ := hcar.subset ⟨y, hy, rfl⟩
    exact e ▸ (h₃ _ (hF.isLipschitzAt y' hy')).2 (hF.hasVerticesAt y' hy')
  · obtain ⟨y', hy', e⟩ := hcar.subset ⟨y, hy, rfl⟩
    exact e ▸ (h₃ _ (hF.isLipschitzAt y' hy')).1
  · obtain ⟨y, hy, rfl, -⟩ := hconv z hz
    exact ⟨hF.hasVerticesAt y hy, hF.isLipschitzAt y hy⟩

/-- Linear Pachner moves are deformations and exchanges of coordinates, when all vertices `W` of the
complexes between have numbers. -/
theorem areJoined_of_moves [FiniteDimensional ℝ E] {T T' : Chain E} {Y : Set (Finset E)}
    (hT : IsEmbedded T) (h : Moves Y T T') : ∃ W : Finset E, ∀ {N : ℕ} {p : Fin N → E}
      {F : E → Fin N → ℝ} {U : Set E}, Function.Injective p → (W : Set E) ⊆ range p →
      IsCoordinates p F T → point '' weights T ⊆ U →
      ∃ F' : E → Fin N → ℝ, IsCoordinates p F' T' ∧ AreJoined 𝓘(ℝ, E) U F F' ∧
        ∀ z ∉ point '' weights T, F' z = F z := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨∅, fun _ _ hF _ => ⟨_, hF, .refl _, fun _ _ => rfl⟩⟩
  | head h _ ih =>
    obtain ⟨W, hW⟩ := h.exists_isCoordinates hT
    obtain ⟨W', hW'⟩ := ih (h.isEmbedded hT)
    refine ⟨W ∪ W', fun {N p F U} hp hWp hF hU => ?_⟩
    rw [Finset.coe_union, union_subset_iff] at hWp
    obtain ⟨F₁, h₁, h₂, h₃⟩ := hW hp hWp.1 hF hU
    obtain ⟨F₂, h₄, h₅, h₆⟩ := hW' hp hWp.2 h₁ (h.carrier_eq.trans_subset hU)
    exact ⟨F₂, h₄, .trans _ _ _ h₂ h₅, fun z hz => (h₆ z (h.carrier_eq.symm ▸ hz)).trans (h₃ z hz)⟩

end DefectTQFT.Linear

end
