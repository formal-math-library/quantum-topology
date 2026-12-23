/-
Ranks of blocks of a differential on a vector space with a basis.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Blocks of a differential over a field

An endomorphism `D` of the span of a basis has, on each set `P` of basis elements, a block.
When the block squares to zero the dimension of its homology is the size of `P` minus twice its
rank, and the rank inequalities below are the long exact sequences of a splitting of `P` in two,
and the vanishing of the composite of two consecutive connecting maps for a splitting in three.
Nothing here depends on the characteristic.

## Main results

* `FarFloer.LensSpace.blockRank_add_le_union`, `FarFloer.LensSpace.blockRank_union_le_left`,
  `FarFloer.LensSpace.blockRank_union_le_right`: the rank of a triangular block.
* `FarFloer.LensSpace.blockRank_union_add_union_le`: three consecutive parts.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module

variable {k ι : Type*} [Field k]

variable (k) in
/-- The projection to the span of the basis elements in a set along the span of the others. -/
def coordProj (P : Set ι) : (ι →₀ k) →ₗ[k] (ι →₀ k) :=
  by classical exact (supported k k P).subtype ∘ₗ restrictDom k k P

/-- The coordinates of a projection. -/
theorem coordProj_apply (P : Set ι) [DecidablePred (· ∈ P)] (v : ι →₀ k) (i : ι) :
    coordProj k P v i = if i ∈ P then v i else 0 := by
  rw [coordProj, LinearMap.comp_apply, Submodule.subtype_apply, restrictDom_apply,
    filter_apply]
  split_ifs <;> rfl

/-- The range of a projection is the span of its basis elements. -/
theorem range_coordProj (P : Set ι) : LinearMap.range (coordProj k P) = supported k k P := by
  classical
  ext v
  refine ⟨?_, fun hv => ⟨v, Finsupp.ext fun i => ?_⟩⟩
  · rintro ⟨w, rfl⟩
    exact (mem_supported' k _).2 fun i hi => by rw [coordProj_apply, if_neg hi]
  · rw [coordProj_apply]
    split_ifs with hi
    · rfl
    · exact ((mem_supported' k v).1 hv i hi).symm

/-- The span of finitely many basis elements is finite-dimensional. -/
theorem finite_supported (P : Set ι) [Finite P] : Module.Finite k (supported k k P) :=
  Module.Finite.equiv (supportedEquivFinsupp P).symm

/-- The range of a projection to finitely many basis elements has their number as dimension. -/
theorem finrank_range_coordProj (P : Set ι) [Finite P] :
    finrank k (LinearMap.range (coordProj k P)) = Nat.card P := by
  have := Fintype.ofFinite P
  rw [range_coordProj, (supportedEquivFinsupp P).finrank_eq, finrank_finsupp_self,
    Nat.card_eq_fintype_card]

/-- The dimension of an image splits along a further map. -/
theorem finrank_range_eq_add_inf_ker {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {U : Type*} [AddCommGroup U] [Module k U] (f : U →ₗ[k] V) (g : V →ₗ[k] W)
    [Module.Finite k (LinearMap.range f)] :
    finrank k (LinearMap.range f) = finrank k (LinearMap.range (g ∘ₗ f)) +
      finrank k ↥(LinearMap.range f ⊓ LinearMap.ker g) := by
  have h := (g.domRestrict (LinearMap.range f)).finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq (LinearMap.range f)
      (LinearMap.ker (g.domRestrict (LinearMap.range f))),
    show LinearMap.ker (g.domRestrict (LinearMap.range f)) =
      (LinearMap.ker g).comap (LinearMap.range f).subtype from rfl,
    Submodule.map_comap_subtype,
    show LinearMap.range (g.domRestrict (LinearMap.range f)) = LinearMap.range (g ∘ₗ f) by
      rw [LinearMap.range_comp, LinearMap.range_domRestrict]] at h
  exact h.symm

/-- A projection on a basis element. -/
theorem coordProj_single (P : Set ι) [DecidablePred (· ∈ P)] (p : ι) :
    coordProj k P (single p (1 : k)) = if p ∈ P then single p 1 else 0 := by
  classical
  refine Finsupp.ext fun i => ?_
  rw [coordProj_apply]
  by_cases h : i = p
  · subst h
    split_ifs <;> simp
  · split_ifs <;> simp [single_eq_of_ne h]

variable (D : (ι →₀ k) →ₗ[k] (ι →₀ k))

/-- The block of an endomorphism on a set of basis elements, extended by zero. -/
def blockMap (P : Set ι) : (ι →₀ k) →ₗ[k] (ι →₀ k) :=
  coordProj k P ∘ₗ D ∘ₗ coordProj k P

/-- The rank of a block. -/
def blockRank (P : Set ι) : ℕ :=
  finrank k (LinearMap.range (blockMap D P))

variable {D}

/-- A value at a coordinate vanishes when it does on every basis element involved. -/
theorem apply_eq_zero_of_forall {r : ι} {v : ι →₀ k}
    (h : ∀ y, v y ≠ 0 → D (single y 1) r = 0) : D v r = 0 := by
  rw [← sum_single v, map_finsuppSum, sum_apply]
  refine Finset.sum_eq_zero fun y hy => ?_
  show D (single y (v y)) r = 0
  rw [← smul_single_one y (v y), map_smul, Finsupp.smul_apply, h y (mem_support_iff.1 hy),
    smul_zero]

/-- The block on a set through which a differential passes to itself alone squares to zero. -/
theorem blockMap_comp_self (hD : D ∘ₗ D = 0) {P : Set ι}
    (hP : ∀ p ∈ P, ∀ r ∈ P, ∀ y, D (single p 1) y ≠ 0 → D (single y 1) r ≠ 0 → y ∈ P) :
    blockMap D P ∘ₗ blockMap D P = 0 := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun r => ?_)
  simp only [blockMap, LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply,
    Finsupp.zero_apply]
  rw [coordProj_apply]
  split_ifs with hr
  swap
  · rfl
  by_cases hp : p ∈ P
  · rw [coordProj_single, if_pos hp]
    generalize hu : coordProj k P (D (single p 1)) = u
    have huu : coordProj k P u = u := Finsupp.ext fun i => by
      rw [← hu, coordProj_apply, coordProj_apply]
      split_ifs <;> rfl
    rw [huu]
    have h0 : D (D (single p 1) - u) r = 0 := apply_eq_zero_of_forall fun y hy => by
      by_contra hne
      by_cases h1 : D (single p 1) y = 0
      · exact hy (by rw [← hu, Finsupp.sub_apply, coordProj_apply]; simp [h1])
      · exact hy (by
          rw [← hu, Finsupp.sub_apply, coordProj_apply, if_pos (hP p hp r hr y h1 hne), sub_self])
    rw [map_sub, show D (D (single p 1)) = 0 from LinearMap.congr_fun hD (single p 1),
      zero_sub, Finsupp.neg_apply, neg_eq_zero] at h0
    exact h0
  · simp [coordProj_single, hp]

variable {S Q R : Set ι}

/-- The coordinates of a projection onto a union of two disjoint sets add up. -/
theorem coordProj_union (h : Disjoint S Q) (v : ι →₀ k) :
    coordProj k (S ∪ Q) v = coordProj k S v + coordProj k Q v := by
  classical
  refine Finsupp.ext fun i => ?_
  simp only [Finsupp.add_apply, coordProj_apply, Set.mem_union]
  by_cases h1 : i ∈ S
  · simp [h1, Set.disjoint_left.1 h h1]
  · simp [h1]

/-- Projections onto disjoint sets compose to zero, onto nested ones to the smaller. -/
theorem coordProj_coordProj_of_subset (h : S ⊆ Q) (v : ι →₀ k) :
    coordProj k S (coordProj k Q v) = coordProj k S v := by
  classical
  refine Finsupp.ext fun i => ?_
  rw [coordProj_apply, coordProj_apply, coordProj_apply]
  split_ifs with h1 h2
  · rfl
  · exact absurd (h h1) h2
  · rfl

/-- A projection onto a smaller set first. -/
theorem coordProj_coordProj_of_superset (h : S ⊆ Q) (v : ι →₀ k) :
    coordProj k Q (coordProj k S v) = coordProj k S v := by
  classical
  refine Finsupp.ext fun i => ?_
  rw [coordProj_apply, coordProj_apply]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (h h2) h1
  · rfl

/-- Projections onto disjoint sets compose to zero. -/
theorem coordProj_coordProj_of_disjoint (h : Disjoint S Q) (v : ι →₀ k) :
    coordProj k S (coordProj k Q v) = 0 := by
  classical
  refine Finsupp.ext fun i => ?_
  rw [coordProj_apply, coordProj_apply, Finsupp.zero_apply]
  split_ifs with h1 h2
  · exact absurd h2 (Set.disjoint_left.1 h h1)
  · rfl
  · rfl

/-- A differential with no entry from `S` to `Q` maps the span of `S` away from `Q`. -/
theorem coordProj_apply_coordProj_eq_zero (hlow : ∀ s ∈ S, ∀ q ∈ Q, D (single s 1) q = 0)
    (v : ι →₀ k) : coordProj k Q (D (coordProj k S v)) = 0 := by
  classical
  refine Finsupp.ext fun i => ?_
  rw [coordProj_apply, Finsupp.zero_apply]
  split_ifs with hi
  · refine apply_eq_zero_of_forall fun y hy => hlow y ?_ i hi
    by_contra h
    exact hy (by rw [coordProj_apply, if_neg h])
  · rfl

/-- The range of a block lies in the span of its set. -/
theorem range_blockMap_le (P : Set ι) :
    LinearMap.range (blockMap D P) ≤ LinearMap.range (coordProj k P) :=
  LinearMap.range_comp_le_range _ _

/-- The range of a block on a finite set is finite-dimensional. -/
theorem finite_range_blockMap (P : Set ι) [Finite P] :
    Module.Finite k (LinearMap.range (blockMap D P)) :=
  have := finite_supported (k := k) P
  have : Module.Finite k (LinearMap.range (coordProj k P)) := range_coordProj (k := k) P ▸ this
  Submodule.finiteDimensional_of_le (range_blockMap_le P)

/-- The cycles of a block on its set and its boundaries fill the set. -/
theorem blockRank_add_finrank_inf_ker (P : Set ι) [Finite P] :
    blockRank D P + finrank k ↥(LinearMap.range (coordProj k P) ⊓ LinearMap.ker (blockMap D P)) =
      Nat.card P := by
  have := finite_supported (k := k) P
  have : Module.Finite k (LinearMap.range (coordProj k P)) := range_coordProj (k := k) P ▸ this
  have h := finrank_range_eq_add_inf_ker (coordProj k P) (blockMap D P)
  have he : blockMap D P ∘ₗ coordProj k P = blockMap D P := LinearMap.ext fun v => by
    simp only [blockMap, LinearMap.comp_apply, coordProj_coordProj_of_subset subset_rfl]
  rw [finrank_range_coordProj, he] at h
  exact h.symm

/-- Twice the rank of a block of square zero is at most the size of its set. -/
theorem two_mul_blockRank_le {P : Set ι} [Finite P] (h : blockMap D P ∘ₗ blockMap D P = 0) :
    2 * blockRank D P ≤ Nat.card P := by
  have := finite_supported (k := k) P
  have : Module.Finite k (LinearMap.range (coordProj k P)) := range_coordProj (k := k) P ▸ this
  have h1 := blockRank_add_finrank_inf_ker (D := D) P
  have h2 : blockRank D P ≤
      finrank k ↥(LinearMap.range (coordProj k P) ⊓ LinearMap.ker (blockMap D P)) := by
    refine Submodule.finrank_mono (le_inf (range_blockMap_le P) ?_)
    rintro _ ⟨v, rfl⟩
    exact LinearMap.congr_fun h v
  omega

variable (hd : Disjoint S Q) (hlow : ∀ s ∈ S, ∀ q ∈ Q, D (single s 1) q = 0)

include hd hlow

/-- A triangular block restricts to its first diagonal block. -/
theorem blockMap_union_coordProj (v : ι →₀ k) :
    blockMap D (S ∪ Q) (coordProj k S v) = blockMap D S v := by
  simp only [blockMap, LinearMap.comp_apply]
  rw [coordProj_coordProj_of_superset Set.subset_union_left, coordProj_union hd,
    coordProj_apply_coordProj_eq_zero hlow, add_zero]

/-- A triangular block followed by the projection to its second part is that diagonal block. -/
theorem coordProj_blockMap_union (v : ι →₀ k) :
    coordProj k Q (blockMap D (S ∪ Q) v) = blockMap D Q v := by
  simp only [blockMap, LinearMap.comp_apply]
  rw [coordProj_coordProj_of_subset Set.subset_union_right, coordProj_union hd, map_add, map_add,
    coordProj_apply_coordProj_eq_zero hlow, zero_add]

variable [Finite S] [Finite Q]

/-- The rank of a triangular block is at least the sum of those of its diagonal blocks. -/
theorem blockRank_add_le_union : blockRank D S + blockRank D Q ≤ blockRank D (S ∪ Q) := by
  have := finite_range_blockMap (D := D) (S ∪ Q)
  have h := finrank_range_eq_add_inf_ker (blockMap D (S ∪ Q)) (coordProj k Q)
  rw [show coordProj k Q ∘ₗ blockMap D (S ∪ Q) = blockMap D Q from
    LinearMap.ext (coordProj_blockMap_union hd hlow)] at h
  have h' : blockRank D S ≤ finrank k ↥(LinearMap.range (blockMap D (S ∪ Q)) ⊓
      LinearMap.ker (coordProj k Q)) := by
    have : FiniteDimensional k ↥(LinearMap.range (blockMap D (S ∪ Q)) ⊓
        LinearMap.ker (coordProj k Q)) := Submodule.finiteDimensional_of_le inf_le_left
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨coordProj k S v, blockMap_union_coordProj hd hlow v⟩,
      coordProj_coordProj_of_disjoint hd.symm _⟩
  simp only [blockRank] at *
  omega

/-- The connecting map is at most the homology of the first part. -/
theorem blockRank_union_le_left (hU : blockMap D (S ∪ Q) ∘ₗ blockMap D (S ∪ Q) = 0) :
    blockRank D (S ∪ Q) + blockRank D S ≤ blockRank D Q + Nat.card S := by
  have := finite_range_blockMap (D := D) (S ∪ Q)
  have := finite_supported (k := k) S
  have : Module.Finite k (LinearMap.range (coordProj k S)) := range_coordProj (k := k) S ▸ this
  have h := finrank_range_eq_add_inf_ker (blockMap D (S ∪ Q)) (coordProj k Q)
  rw [show coordProj k Q ∘ₗ blockMap D (S ∪ Q) = blockMap D Q from
    LinearMap.ext (coordProj_blockMap_union hd hlow)] at h
  have h1 := blockRank_add_finrank_inf_ker (D := D) S
  have h2 : finrank k ↥(LinearMap.range (blockMap D (S ∪ Q)) ⊓ LinearMap.ker (coordProj k Q)) ≤
      finrank k ↥(LinearMap.range (coordProj k S) ⊓ LinearMap.ker (blockMap D S)) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨v, rfl⟩, hv⟩
    have hx : coordProj k S (blockMap D (S ∪ Q) v) = blockMap D (S ∪ Q) v := by
      have h3 : coordProj k (S ∪ Q) (blockMap D (S ∪ Q) v) = blockMap D (S ∪ Q) v := by
        simp only [blockMap, LinearMap.comp_apply, coordProj_coordProj_of_subset subset_rfl]
      rwa [coordProj_union hd, LinearMap.mem_ker.1 hv, add_zero] at h3
    refine ⟨⟨_, hx⟩, LinearMap.mem_ker.2 ?_⟩
    rw [← blockMap_union_coordProj hd hlow, hx]
    exact LinearMap.congr_fun hU v
  simp only [blockRank] at *
  omega

/-- A subspace of the second part that a triangular block carries into the boundaries of the
first bounds its rank. -/
theorem blockRank_union_add_finrank_le {K : Submodule k (ι →₀ k)}
    (hK : K ≤ LinearMap.range (coordProj k Q))
    (hK' : ∀ x ∈ K, blockMap D (S ∪ Q) x ∈ LinearMap.range (blockMap D S)) :
    blockRank D (S ∪ Q) + finrank k K ≤ blockRank D S + Nat.card Q := by
  have := finite_range_blockMap (D := D) (S ∪ Q)
  have := finite_supported (k := k) Q
  have : Module.Finite k (LinearMap.range (coordProj k Q)) := range_coordProj (k := k) Q ▸ this
  let π := (LinearMap.range (blockMap D S)).mkQ
  have h := finrank_range_eq_add_inf_ker (blockMap D (S ∪ Q)) π
  have hA : LinearMap.range (blockMap D (S ∪ Q)) ⊓ LinearMap.ker π =
      LinearMap.range (blockMap D S) := by
    rw [Submodule.ker_mkQ, inf_eq_right]
    rintro _ ⟨v, rfl⟩
    exact ⟨coordProj k S v, blockMap_union_coordProj hd hlow v⟩
  rw [hA] at h
  have hg : (π ∘ₗ blockMap D (S ∪ Q)) ∘ₗ coordProj k Q = π ∘ₗ blockMap D (S ∪ Q) :=
    LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply]
      have hs : π (blockMap D (S ∪ Q) (coordProj k S v)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨v, (blockMap_union_coordProj hd hlow v).symm⟩
      have hv : blockMap D (S ∪ Q) v = blockMap D (S ∪ Q) (coordProj k S v) +
          blockMap D (S ∪ Q) (coordProj k Q v) := by
        rw [← map_add, ← coordProj_union hd]
        simp only [blockMap, LinearMap.comp_apply, coordProj_coordProj_of_subset subset_rfl]
      rw [hv, map_add, hs, zero_add]
  have h' := finrank_range_eq_add_inf_ker (coordProj k Q) (π ∘ₗ blockMap D (S ∪ Q))
  rw [hg, finrank_range_coordProj] at h'
  have hKle : finrank k K ≤ finrank k ↥(LinearMap.range (coordProj k Q) ⊓
      LinearMap.ker (π ∘ₗ blockMap D (S ∪ Q))) :=
    Submodule.finrank_mono (le_inf hK fun x hx =>
      LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 (hK' x hx)))
  simp only [blockRank] at *
  omega

/-- The connecting map is at most the homology of the second part. -/
theorem blockRank_union_le_right (hU : blockMap D (S ∪ Q) ∘ₗ blockMap D (S ∪ Q) = 0) :
    blockRank D (S ∪ Q) + blockRank D Q ≤ blockRank D S + Nat.card Q := by
  refine blockRank_union_add_finrank_le hd hlow (range_blockMap_le Q) ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨-blockMap D (S ∪ Q) v, ?_⟩
  rw [map_neg, ← blockMap_union_coordProj hd hlow, ← coordProj_blockMap_union hd hlow,
    neg_eq_iff_add_eq_zero, ← map_add, ← coordProj_union hd]
  have h3 : coordProj k (S ∪ Q) (blockMap D (S ∪ Q) v) = blockMap D (S ∪ Q) v := by
    simp only [blockMap, LinearMap.comp_apply, coordProj_coordProj_of_subset subset_rfl]
  rw [h3]
  exact LinearMap.congr_fun hU v

/-- The connecting maps of three consecutive parts compose to zero: the ranks of the two
overlapping triangular blocks are bounded by the middle part and the two outer blocks. -/
theorem blockRank_union_add_union_le [Finite R] (hQR : Disjoint Q R) (hSR : Disjoint S R)
    (hlow' : ∀ q ∈ Q, ∀ r ∈ R, D (single q 1) r = 0)
    (hT : blockMap D (S ∪ Q ∪ R) ∘ₗ blockMap D (S ∪ Q ∪ R) = 0) :
    blockRank D (S ∪ Q) + blockRank D (Q ∪ R) ≤ blockRank D S + Nat.card Q + blockRank D R := by
  have := finite_range_blockMap (D := D) (Q ∪ R)
  have h := finrank_range_eq_add_inf_ker (blockMap D (Q ∪ R)) (coordProj k R)
  rw [show coordProj k R ∘ₗ blockMap D (Q ∪ R) = blockMap D R from
    LinearMap.ext (coordProj_blockMap_union hQR hlow')] at h
  have key := blockRank_union_add_finrank_le hd hlow
    (K := LinearMap.range (blockMap D (Q ∪ R)) ⊓ LinearMap.ker (coordProj k R)) (by
      rintro _ ⟨⟨v, rfl⟩, hv⟩
      refine ⟨blockMap D (Q ∪ R) v, ?_⟩
      have h3 : coordProj k (Q ∪ R) (blockMap D (Q ∪ R) v) = blockMap D (Q ∪ R) v := by
        simp only [blockMap, LinearMap.comp_apply, coordProj_coordProj_of_subset subset_rfl]
      rwa [coordProj_union hQR, LinearMap.mem_ker.1 hv, add_zero] at h3)
    (by
      rintro _ ⟨⟨v, rfl⟩, hv⟩
      have hSQR : Disjoint S (Q ∪ R) := Set.disjoint_union_right.2 ⟨hd, hSR⟩
      have hSQ_R : Disjoint (S ∪ Q) R := Set.disjoint_union_left.2 ⟨hSR, hQR⟩
      set w := coordProj k (Q ∪ R) v with hw
      set x := blockMap D (Q ∪ R) v with hx
      have hxQ : coordProj k (S ∪ Q) x = x := by
        have h3 : coordProj k (Q ∪ R) x = x := by
          simp only [hx, blockMap, LinearMap.comp_apply, coordProj_coordProj_of_subset subset_rfl]
        rw [coordProj_union hQR, LinearMap.mem_ker.1 hv, add_zero] at h3
        rw [← h3, coordProj_coordProj_of_superset Set.subset_union_right]
      have hTw : blockMap D (S ∪ Q ∪ R) w = coordProj k S (D w) + x := by
        simp only [hx, hw, blockMap, LinearMap.comp_apply]
        rw [Set.union_assoc, coordProj_coordProj_of_superset Set.subset_union_right,
          coordProj_union hSQR]
      have h0 : coordProj k (S ∪ Q) (blockMap D (S ∪ Q ∪ R) (coordProj k S (D w) + x)) = 0 := by
        rw [← hTw, show blockMap D (S ∪ Q ∪ R) (blockMap D (S ∪ Q ∪ R) w) = 0 from
          LinearMap.congr_fun hT w, map_zero]
      have hsub : ∀ u, coordProj k (S ∪ Q) u = u →
          coordProj k (S ∪ Q) (blockMap D (S ∪ Q ∪ R) u) = blockMap D (S ∪ Q) u := fun u hu => by
        simp only [blockMap, LinearMap.comp_apply]
        rw [coordProj_coordProj_of_subset Set.subset_union_left, hu]
        congr 2
        conv_lhs => rw [← hu]
        rw [coordProj_coordProj_of_superset Set.subset_union_left, hu]
      have hS' := coordProj_coordProj_of_superset (k := k) (Set.subset_union_left (s := S) (t := Q))
        (D w)
      rw [map_add, map_add, hsub _ hS', hsub _ hxQ, blockMap_union_coordProj hd hlow,
        add_eq_zero_iff_eq_neg'] at h0
      exact ⟨-D w, by rw [map_neg, h0]⟩)
  simp only [blockRank] at *
  omega

omit hd hlow [Finite S] [Finite Q]

/-- A bijection of basis elements that commutes with the endomorphism keeps the rank. -/
theorem blockRank_image (τ : ι ≃ ι) (hτ : ∀ p q, D (single (τ p) 1) (τ q) = D (single p 1) q)
    (P : Set ι) : blockRank D (τ '' P) = blockRank D P := by
  classical
  let e : (ι →₀ k) ≃ₗ[k] (ι →₀ k) := Finsupp.domLCongr τ
  have he : e.toLinearMap ∘ₗ blockMap D P = blockMap D (τ '' P) ∘ₗ e.toLinearMap := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
    obtain ⟨q, rfl⟩ := τ.surjective q
    simp only [e, blockMap, LinearMap.comp_apply, lsingle_apply, LinearEquiv.coe_coe,
      domLCongr_apply, domCongr_apply, equivMapDomain_apply, Equiv.symm_apply_apply,
      coordProj_apply, Function.Injective.mem_set_image τ.injective]
    rw [equivMapDomain_single, coordProj_single, coordProj_single]
    simp only [Function.Injective.mem_set_image τ.injective]
    split_ifs <;> simp [hτ]
  rw [blockRank, blockRank, ← LinearEquiv.finrank_map_eq e (LinearMap.range (blockMap D P)),
    ← LinearMap.range_comp, he, LinearMap.range_comp_of_range_eq_top _ e.range]

end FarFloer.LensSpace

end
