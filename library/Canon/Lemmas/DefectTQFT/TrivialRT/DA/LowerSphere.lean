import Canon.Lemmas.DefectTQFT.Orbifold.Link
import Canon.Lemmas.DefectTQFT.TrivialRT.TetrahedronSphere

/-!
# The transverse spheres in the dual of the boundary of a simplex

For labels of dimension three the sphere transverse to the dual of a simplex with `4 - i`
vertices has one label in each index, so it is read off a table: nothing for a vertex, two points
for an edge, a hexagon for a triangle and the dual of the boundary for a tetrahedron.

## Main results

* `DefectTQFT.TetrahedronModel.mapLabel_lowerModel`: the table is the transverse sphere.
* `DefectTQFT.TetrahedronModel.lowerModel_zero`: for a tetrahedron it is the tetrahedral sphere.
-/

noncomputable section

open Finset

namespace DefectTQFT

universe u

open StratifiedComplex DatumSphere

namespace TetrahedronModel

/-- A number below `16` stands for the face with its digits. -/
theorem equivBitIndices_eq_faceVertices {m : ℕ} (hm : m < 16) :
    Finset.equivBitIndices m = faceVertices m := by
  ext i
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices, faceVertices,
    mem_filter, mem_range]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_contra hi
  have := Nat.testBit_lt_two_pow (show m < 2 ^ i from
    hm.trans_le (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (not_lt.1 hi))))
  rw [this] at h
  exact Bool.false_ne_true h

/-- Larger faces have larger numbers. -/
theorem le_of_faceVertices_subset : ∀ m < 16, ∀ m' < 16,
    faceVertices m ⊆ faceVertices m' → m ≤ m' := by
  decide +kernel

/-- The chains of proper faces of a simplex with `p ≤ 4` vertices are the chains of faces of the
tetrahedron with small numbers. -/
theorem isNatChain_properFaces_iff {p : ℕ} (hp : p ≤ 4) {u : Finset ℕ} :
    IsNatChain (properFaces p) u ↔ IsFaceChain u ∧ ∀ m ∈ u, m + 1 < 2 ^ p := by
  have key : ∀ p < 5, ∀ m < 16, (faceVertices m ⊆ range p ∧ ¬range p ⊆ faceVertices m ∧
      (faceVertices m).Nonempty) ↔ (1 ≤ m ∧ m + 1 < 2 ^ p) := by decide +kernel
  have h16 : (2 : ℕ) ^ p ≤ 16 := le_trans (Nat.pow_le_pow_right two_pos hp) (by norm_num)
  constructor
  · rintro ⟨hne, hmem, hch⟩
    have hlt : ∀ m ∈ u, m < 16 := fun m hm => by
      refine Nat.lt_pow_two_of_testBit m (n := 4) fun i hi => ?_
      by_contra hb
      have hs : Finset.equivBitIndices m ⊂ range p := (hmem _ (mem_image_of_mem _ hm)).1
      have h := hs.subset (show i ∈ Finset.equivBitIndices m by simp [Bool.not_eq_false _ ▸ hb])
      rw [mem_range] at h
      omega
    have hb : ∀ m ∈ u, 1 ≤ m ∧ m + 1 < 2 ^ p := fun m hm => by
      have h := hmem _ (mem_image_of_mem _ hm)
      rw [equivBitIndices_eq_faceVertices (hlt m hm)] at h
      exact (key p (by omega) m (hlt m hm)).1 ⟨h.1.1, h.1.2, h.2⟩
    refine ⟨⟨hne, fun m hm => ⟨(hb m hm).1, by have := hb m hm; omega, fun m' hm' hle => ?_⟩⟩,
      fun m hm => (hb m hm).2⟩
    have h := hch.total (mem_image_of_mem _ hm) (mem_image_of_mem _ hm')
    rw [equivBitIndices_eq_faceVertices (hlt m hm),
      equivBitIndices_eq_faceVertices (hlt m' hm')] at h
    rcases h with h | hs
    · exact h
    · obtain rfl := le_antisymm hle (le_of_faceVertices_subset m' (hlt m' hm') m (hlt m hm) hs)
      exact hs
  · rintro ⟨⟨hne, hu⟩, hb⟩
    have hlt : ∀ m ∈ u, m < 16 := fun m hm => by have := hb m hm; omega
    refine ⟨hne, fun t ht => ?_, fun s hs t ht _ => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 ht
      rw [equivBitIndices_eq_faceVertices (hlt m hm)]
      obtain ⟨h1, h2, h3⟩ := (key p (by omega) m (hlt m hm)).2 ⟨(hu m hm).1, hb m hm⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
      obtain ⟨m', hm', rfl⟩ := mem_image.1 ht
      rw [equivBitIndices_eq_faceVertices (hlt m hm),
        equivBitIndices_eq_faceVertices (hlt m' hm')]
      exact (le_total m m').imp ((hu m hm).2.2 m' hm') ((hu m' hm').2.2 m hm)

/-- The least member of a chain of faces has the least number. -/
theorem dualCell_natChainOf {K : Set (Finset ℕ)} {u : Finset ℕ} (h : IsNatChain K u)
    (hu : IsFaceChain u) :
    dualCell (natChainOf u) = faceVertices (u.min' hu.1) := by
  have hlt : ∀ m ∈ u, m < 16 := fun m hm => by have := (hu.2 m hm).2.1; omega
  obtain ⟨hmem, hle⟩ := dualCell_spec h.2.2 h.nonempty_chain
  obtain ⟨m, hm, e⟩ := mem_image.1 hmem
  rw [equivBitIndices_eq_faceVertices (hlt m hm)] at e
  refine subset_antisymm ?_ (e ▸ (hu.2 _ (u.min'_mem hu.1)).2.2 m hm (u.min'_le m hm))
  have := hle _ (mem_image_of_mem _ (u.min'_mem hu.1))
  rwa [equivBitIndices_eq_faceVertices (hlt _ (u.min'_mem hu.1))] at this

/-- The labels of the transverse sphere of a simplex with `4 - i` vertices. -/
def lowerModelLabel (i : ℕ) (u : Finset ℕ) : Option (Σ j, TetrahedronLabel.{u} j) :=
  if i ≤ 3 ∧ ∀ m ∈ u, m + 1 < 2 ^ (4 - i) then
    tetrahedronLabel (L := TetrahedronLabel.{u}) PUnit.unit PUnit.unit PUnit.unit u
  else none

/-- The signs of the transverse sphere of a simplex with `p` vertices. -/
def lowerSign (p : ℕ) (u : Finset ℕ) : ℤˣ :=
  -(-1) ^ inversions (flagMembers ∅ ((members u).map faceVertices ++ [range p]))

theorem card_table : ∀ i ≤ 3, ∀ u ∈ smallSubsets (Ico 1 15) 3, IsFaceChain u →
    (∀ m ∈ u, m + 1 < 2 ^ (4 - i)) → ∀ h : u.Nonempty,
      u.card + (faceVertices (u.min' h)).card + i ≤ 4 := by
  decide +kernel

theorem mem_smallSubsets_of_isFaceChain {u : Finset ℕ} (hu : IsFaceChain u) :
    u ∈ smallSubsets (Ico 1 15) 3 := by
  have h1 := hu.card_add_card_le
  have h0 : ∀ m < 15, 1 ≤ m → 1 ≤ (faceVertices m).card := by decide +kernel
  obtain ⟨hm, hm', -⟩ := hu.2 _ (u.min'_mem hu.1)
  have := h0 _ (by omega) hm
  refine mem_biUnion.2 ⟨u.card, mem_range.2 (by omega), mem_powersetCard.2 ⟨fun m hm => ?_, rfl⟩⟩
  obtain ⟨h, h', -⟩ := hu.2 m hm
  exact mem_Ico.2 ⟨h, by omega⟩

/-- The transverse sphere of a simplex with `4 - i` vertices, in plain labels. -/
def lowerModel (i : ℕ) : StratifiedComplex TetrahedronLabel.{u} (i + 1) where
  label := lowerModelLabel i
  label_empty := by simp [lowerModelLabel, tetrahedronLabel, IsFaceChain]
  finite_faces := (range 15).powerset.finite_toSet.subset fun u hu => by
    simp only [Set.mem_ofPred_eq, lowerModelLabel] at hu
    split_ifs at hu with h
    · by_cases h' : IsFaceChain u
      · exact mem_powerset.2 fun m hm => mem_range.2 (by have := (h'.2 m hm).2.1; omega)
      · simp [tetrahedronLabel, dif_neg h'] at hu
    · simp at hu
  isSome_of_subset u t hu htu ht := by
    simp only [lowerModelLabel] at hu ⊢
    split_ifs at hu with h
    · rw [if_pos ⟨h.1, fun m hm => h.2 m (htu hm)⟩]
      exact (TetrahedronModel.sphere.{u}).isSome_of_subset hu htu ht
    · simp at hu
  card_le u x hx := by
    simp only [lowerModelLabel] at hx
    split_ifs at hx with h
    by_cases hu : IsFaceChain u
    swap
    · simp [tetrahedronLabel, dif_neg hu] at hx
    have key := card_table i h.1 u (mem_smallSubsets_of_isFaceChain hu) hu h.2 hu.1
    simp only [tetrahedronLabel, dif_pos hu] at hx
    obtain rfl := Option.some_inj.1 hx
    have h1 := hu.card_add_card_le
    have h0 : ∀ m < 15, 1 ≤ m → 1 ≤ (faceVertices m).card := by decide +kernel
    obtain ⟨hm, hm', -⟩ := hu.2 _ (u.min'_mem hu.1)
    have := h0 _ (by omega) hm
    have := hu.1.card_pos
    split_ifs
    · change u.card + (i + 1) ≤ 3 + 1; omega
    · change u.card + (i + 1) ≤ 2 + 1; omega
    · change u.card + (i + 1) ≤ 1 + 1; omega
  orient := topOrient (lowerModelLabel i) (i + 1) (lowerSign (4 - i))
  orient_eq_one := topOrient_eq_one _ _ _

theorem isTabulated_lowerModel {i : ℕ} :
    (lowerModel.{u} i).IsTabulated (Ico 1 (2 ^ (4 - i) - 1)) (lowerSign (4 - i)) := by
  refine ⟨fun v hv => ?_, fun u hu => if_pos hu⟩
  have h : (lowerModelLabel.{u} i {v}).isSome := hv
  simp only [lowerModelLabel] at h
  split_ifs at h with h'
  · by_cases hc : IsFaceChain {v}
    · have h1 := (hc.2 v (mem_singleton_self v)).1
      have h2 := h'.2 v (mem_singleton_self v)
      exact mem_Ico.2 ⟨h1, by omega⟩
    · simp [tetrahedronLabel, dif_neg hc] at h
  · simp at h

variable {D : DefectData.{u + 1} 3} (A : OrbifoldLabels D)

/-- The table is the sphere transverse to the dual of a simplex with `4 - i` vertices. -/
theorem mapLabel_lowerModel {i : ℕ} (hi : i ≤ 3) :
    (lowerModel.{u} i).mapLabel (realise (A.label 2) (A.label 1) (A.label 0)) =
      A.lowerSphere (4 - i) i := by
  set g := realise (A.label 2) (A.label 1) (A.label 0)
  have hl : ∀ u, ((lowerModel.{u} i).mapLabel g).label u = A.lowerLabel (4 - i) i u := fun u => by
    simp only [StratifiedComplex.mapLabel, lowerModel, lowerModelLabel, OrbifoldLabels.lowerLabel]
    by_cases hu : IsFaceChain u ∧ ∀ m ∈ u, m + 1 < 2 ^ (4 - i)
    · have hc := (isNatChain_properFaces_iff (p := 4 - i) (by omega)).2 hu
      rw [if_pos ⟨hi, hu.2⟩, if_pos ⟨hc, by omega⟩, dualCell_natChainOf hc hu.1]
      simp only [tetrahedronLabel, dif_pos hu.1, Option.map_some]
      have hb : 1 ≤ (faceVertices (u.min' hu.1.1)).card ∧
          (faceVertices (u.min' hu.1.1)).card ≤ 3 := by
        have h0 : ∀ m < 15, 1 ≤ m → 1 ≤ (faceVertices m).card ∧ (faceVertices m).card ≤ 3 := by
          decide +kernel
        obtain ⟨h, h', -⟩ := hu.1.2 _ (u.min'_mem hu.1.1)
        exact h0 _ (by omega) h
      refine congrArg some ?_
      generalize (faceVertices (u.min' hu.1.1)).card = c at hb ⊢
      obtain ⟨h1, h3⟩ := hb
      interval_cases c <;> rfl
    · rw [if_neg (show ¬(IsNatChain (properFaces (4 - i)) u ∧ i + (4 - i) ≤ 3 + 1) from
        fun h => hu ((isNatChain_properFaces_iff (by omega)).1 h.1))]
      split_ifs with h
      · simp [tetrahedronLabel, dif_neg fun hc => hu ⟨hc, h.2⟩]
      · rfl
  refine ext_of_isTop hl fun u hu => ?_
  obtain ⟨x, hx, hc⟩ := id hu
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  have hx' : A.lowerLabel (4 - i) i u = some ⟨y.1, g y.1 y.2⟩ := (hl u).symm.trans hx
  refine (if_pos ⟨y, hy, hc⟩).trans ((if_pos ⟨_, hx', hc⟩).trans ?_).symm
  simp only [OrbifoldLabels.lowerLabel] at hx'
  split_ifs at hx' with h
  obtain ⟨hu', hb⟩ := (isNatChain_properFaces_iff (p := 4 - i) (by omega)).1 h.1
  have h16 : u ⊆ range 16 := fun m hm => mem_range.2 (by have := (hu'.2 m hm).2.1; omega)
  have hsub : ∀ s ∈ (members u).map faceVertices ++ [range (4 - i)], s ⊆ range 16 := by
    intro s hs j hj
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hs
      exact mem_range.2 ((mem_range.1 (mem_filter.1 hj).1).trans (by norm_num))
    · rw [List.mem_singleton.1 hs, mem_range] at hj
      exact mem_range.2 (by omega)
  have e4 : ∀ a : ℕ, ((-1 : ℤˣ)) ^ (a * (3 + 1)) = 1 := fun a =>
    (show Even (a * (3 + 1)) from ⟨a * 2, by omega⟩).neg_one_pow
  rw [lowerSign, e4, one_mul, sort_eq_members h16, ← flagList_eq_flagMembers _ _ hsub,
    List.map_congr_left fun m hm => equivBitIndices_eq_faceVertices (by
      have := List.mem_range.1 (List.mem_filter.1 hm).1
      omega)]

set_option maxHeartbeats 400000 in
/-- For a tetrahedron the table is the tetrahedral sphere. -/
theorem lowerModel_zero : lowerModel.{u} 0 = sphere.{u} := by
  have hl : ∀ u, (lowerModel.{u} 0).label u = (sphere.{u}).label u := fun u => by
    simp only [lowerModel, lowerModelLabel, sphere, tetrahedronSphere]
    refine ite_eq_left_iff.2 fun h => ?_
    simp [tetrahedronLabel, dif_neg fun hc : IsFaceChain u => h ⟨by omega, fun m hm => by
      have := (hc.2 m hm).2.1
      omega⟩]
  have key : ∀ u ∈ smallSubsets (Ico 1 15) 3,
      ((lowerModelLabel.{u} 0 u).any fun x => u.card + 1 == x.1 + 1) →
        lowerSign 4 u = topValue u := by decide +kernel
  refine ext_of_isTop hl fun u hu => (if_pos hu).trans ?_
  obtain ⟨x, hx, hc⟩ := id hu
  have hx' : (sphere.{u}).label u = some x := (hl u).symm.trans hx
  rw [(isTabulated_sphere.{u}).2 u ⟨x, hx', hc⟩]
  refine key u ?_ ?_
  · exact (isTabulated_sphere.{u}).mem_smallSubsets (mem_faces.2 (by rw [hx']; rfl))
  · rw [show lowerModelLabel.{u} 0 u = some x from hx]
    simpa using hc

end TetrahedronModel

end DefectTQFT

end
