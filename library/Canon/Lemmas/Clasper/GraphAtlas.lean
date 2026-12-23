/-
First consequences of the atlas of a graph clasper, surgery maps and the boundary, and the
components of a union of two separated sets.
-/
import Canon.Clasper.Graph
import Canon.Clasper.Link
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

/-!
# Graph claspers: first consequences of the atlas

The pieces of a graph clasper are non-empty and lie in the interior of the manifold, a manifold
that contains a graph clasper with a constituent has dimension three, and a map that realises
surgery on a graph clasper fixes the boundary of the manifold, hence the end points of a link.
Surgery on a graph clasper without constituents changes nothing.

The file ends with the connected components of the union of two connected sets separated by
disjoint open sets, applied to the subset `[0, 1] ∪ [2, 5]` of the real line cut into the pieces
`[0, 1/2]`, `[2, 3]`, `[3, 4]` and `[1/2, 1]`, `[4, 5]`: a model of a surface decomposed into
pieces, on which counts component by component can be computed.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

/-- The point `1` of the plane of height `0` lies on the standard disc. -/
theorem zero_one_mem_stdDisc : ((0 : ℝ), (1 : ℂ)) ∈ stdDisc := by
  refine ⟨rfl, ?_, fun k => ?_⟩
  · show ‖(1 : ℂ)‖ ≤ 29 / 10
    rw [norm_one]
    norm_num
  · show ((starRingEnd ℂ) (slotDir k) * (1 : ℂ)).re ≤ 2
    have hk : ‖slotDir k‖ = 1 := by
      unfold slotDir
      exact Complex.norm_exp_ofReal_mul_I _
    have h := Complex.re_le_norm ((starRingEnd ℂ) (slotDir k) * (1 : ℂ))
    rw [mul_one, Complex.norm_conj, hk] at h
    rw [mul_one]
    linarith

/-- The point `1` of the plane of height `0` lies on the standard annulus. -/
theorem zero_one_mem_stdAnnulus : ((0 : ℝ), (1 : ℂ)) ∈ stdAnnulus := by
  refine ⟨zero_one_mem_stdDisc, ?_⟩
  show 1 / 2 ≤ ‖(1 : ℂ)‖
  rw [norm_one]
  norm_num

/-- The point `1` of the plane of height `0` lies in the domain of every star chart. -/
theorem zero_one_mem_chartDomain {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    ((0 : ℝ), (1 : ℂ)) ∈ chartDomain c := by
  have h : ((0 : ℝ), (1 : ℂ)) ∈ {p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3} := by
    refine ⟨?_, ?_⟩
    · show |(0 : ℝ)| < 1
      rw [abs_zero]
      exact one_pos
    · show ‖(1 : ℂ)‖ < 3
      rw [norm_one]
      norm_num
  rcases c with l | d | v
  · refine ⟨Or.inl h, ?_⟩
    show 2 / 5 < ‖(1 : ℂ)‖
    rw [norm_one]
    norm_num
  · exact Or.inl h
  · exact Or.inl h

/-- The tangent spaces of `ℝ × ℂ` have dimension three. -/
theorem finrank_real_prod_complex : Module.finrank ℝ (ℝ × ℂ) = 3 := by
  rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- A manifold with a star chart has dimension three: a star chart preserves orientation, so its
differential is an isomorphism from the tangent space of `ℝ × ℂ`. -/
theorem IsAtlas.finrank_eq {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
    {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
    {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨A, -, -⟩ := (h.2.1 c _ (zero_one_mem_chartDomain c)).2
  have h1 : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E := A.finrank_eq
  rw [← h1]
  exact finrank_real_prod_complex

namespace GraphClasper

variable {o : Manifold.Orientation I M} {γ : Set M}

/-- The leaves of a graph clasper lie on its underlying surface. -/
theorem leaf_subset_carrier (G : GraphClasper o γ) (l : Fin G.numLeaves) :
    G.leaf l ⊆ G.carrier := fun _ hx =>
  Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨l, hx⟩)))

/-- The disk-leaves of a graph clasper lie on its underlying surface. -/
theorem diskLeaf_subset_carrier (G : GraphClasper o γ) (d : Fin G.numDiskLeaves) :
    G.diskLeaf d ⊆ G.carrier := fun _ hx =>
  Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d, hx⟩)))

/-- The nodes of a graph clasper lie on its underlying surface. -/
theorem node_subset_carrier (G : GraphClasper o γ) (v : Fin G.numNodes) :
    G.node v ⊆ G.carrier := fun _ hx =>
  Or.inl (Or.inr (mem_iUnion.2 ⟨v, hx⟩))

/-- The leaves of a graph clasper are not empty. -/
theorem leaf_nonempty (G : GraphClasper o γ) (l : Fin G.numLeaves) : (G.leaf l).Nonempty := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [h.2.2.1 l]
  exact ⟨_, mem_image_of_mem _ zero_one_mem_stdAnnulus⟩

/-- The disk-leaves of a graph clasper are not empty. -/
theorem diskLeaf_nonempty (G : GraphClasper o γ) (d : Fin G.numDiskLeaves) :
    (G.diskLeaf d).Nonempty := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [h.2.2.2.1 d]
  exact ⟨_, mem_image_of_mem _ zero_one_mem_stdDisc⟩

/-- The nodes of a graph clasper are not empty. -/
theorem node_nonempty (G : GraphClasper o γ) (v : Fin G.numNodes) : (G.node v).Nonempty := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [h.2.2.2.2.1 v]
  exact ⟨_, mem_image_of_mem _ zero_one_mem_stdDisc⟩

/-- A graph clasper whose underlying surface is empty has no constituents. -/
theorem isEmpty_of_carrier_eq_empty (G : GraphClasper o γ) (h : G.carrier = ∅) :
    IsEmpty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) := by
  refine ⟨fun c => ?_⟩
  have key : ∀ s : Set M, s.Nonempty → s ⊆ G.carrier → False := fun s hs hsub => by
    obtain ⟨x, hx⟩ := hs
    have := hsub hx
    rw [h] at this
    exact this
  rcases c with l | d | v
  · exact key _ (G.leaf_nonempty l) (G.leaf_subset_carrier l)
  · exact key _ (G.diskLeaf_nonempty d) (G.diskLeaf_subset_carrier d)
  · exact key _ (G.node_nonempty v) (G.node_subset_carrier v)

/-- A manifold that contains a graph clasper with a constituent has dimension three. -/
theorem finrank_eq_three_of_constituent (G : GraphClasper o γ)
    (c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) : Module.finrank ℝ E = 3 := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  exact h.finrank_eq c

/-- In a manifold whose dimension is not three a graph clasper has no constituents. -/
theorem isEmpty_of_finrank_ne (G : GraphClasper o γ) (h : Module.finrank ℝ E ≠ 3) :
    IsEmpty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :=
  ⟨fun c => h (G.finrank_eq_three_of_constituent c)⟩

/-- In a manifold whose dimension is not three the underlying surface of an admissible graph
clasper is empty: every component of an admissible graph clasper contains a disk-leaf. -/
theorem IsAdmissible.carrier_eq_empty_of_finrank_ne {G : GraphClasper o γ} (hadm : G.IsAdmissible)
    (h : Module.finrank ℝ E ≠ 3) : G.carrier = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨d, -⟩ := hadm x hx
  exact (G.isEmpty_of_finrank_ne h).false (Sum.inr (Sum.inl d))

/-- A map that realises surgery on a graph clasper fixes every point of the boundary of the
manifold: it is the identity outside a neighbourhood of the clasper which lies in the
interior. -/
theorem IsSurgeryMap.apply_of_mem_boundary {G : GraphClasper o γ} {f : M → M}
    (hf : G.IsSurgeryMap f) {p : M} (hp : p ∈ I.boundary M) : f p = p := by
  obtain ⟨N, κ, ν, ⟨ends, twist, χ, hχ, hN, -⟩, ⟨K, -, hKN, hout⟩, -⟩ := hf
  refine hout p fun hpK => ?_
  have hpN := hKN hpK
  rw [hN] at hpN
  obtain ⟨_, ⟨c, rfl⟩, q, hq, rfl⟩ := hpN
  have h1 := (hχ.2.1 c q hq).1
  rw [← ModelWithCorners.compl_boundary] at h1
  exact h1 hp

/-- A map that realises surgery on a graph clasper without constituents is the identity. -/
theorem IsSurgeryMap.apply_of_isEmpty {G : GraphClasper o γ} {f : M → M}
    (hf : G.IsSurgeryMap f)
    (hG : IsEmpty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes)) (p : M) :
    f p = p := by
  obtain ⟨N, κ, ν, ⟨ends, twist, χ, hχ, hN, -⟩, ⟨K, -, hKN, hout⟩, -⟩ := hf
  refine hout p fun hpK => ?_
  have hpN := hKN hpK
  rw [hN] at hpN
  obtain ⟨_, ⟨c, rfl⟩, -⟩ := hpN
  exact hG.false c

end GraphClasper

/-! ### Components of a union of two separated sets -/

/-- The connected component of a point of `A` in the union of two sets `A` and `B` that are
separated by disjoint open sets is `A`, when `A` is connected. -/
theorem connectedComponentIn_union_left {X : Type*} [TopologicalSpace X] {A B U V : Set X}
    (hA : IsPreconnected A) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hAU : A ⊆ U)
    (hBV : B ⊆ V) {x : X} (hx : x ∈ A) : connectedComponentIn (A ∪ B) x = A := by
  apply Subset.antisymm
  · have hC : IsPreconnected (connectedComponentIn (A ∪ B) x) :=
      isPreconnected_connectedComponentIn
    have hsub : connectedComponentIn (A ∪ B) x ⊆ A ∪ B := connectedComponentIn_subset _ _
    have hxC : x ∈ connectedComponentIn (A ∪ B) x := mem_connectedComponentIn (Or.inl hx)
    have hCU : connectedComponentIn (A ∪ B) x ⊆ U :=
      hC.subset_left_of_subset_union hU hV hUV
        (hsub.trans (union_subset_union hAU hBV)) ⟨x, hxC, hAU hx⟩
    intro y hy
    rcases hsub hy with h | h
    · exact h
    · exact absurd (hBV h) (disjoint_left.1 hUV (hCU hy))
  · exact hA.subset_connectedComponentIn hx subset_union_left

/-- The connected component of a point of `B` in the union of two sets `A` and `B` that are
separated by disjoint open sets is `B`, when `B` is connected. -/
theorem connectedComponentIn_union_right {X : Type*} [TopologicalSpace X] {A B U V : Set X}
    (hB : IsPreconnected B) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hAU : A ⊆ U)
    (hBV : B ⊆ V) {x : X} (hx : x ∈ B) : connectedComponentIn (A ∪ B) x = B := by
  rw [union_comm]
  exact connectedComponentIn_union_left hB hV hU hUV.symm hBV hAU hx

/-- The connected component of a point of `[0, 1]` in `[0, 1] ∪ [2, 5]` is `[0, 1]`. -/
theorem connectedComponentIn_line_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (Icc (0 : ℝ) 1 ∪ Icc 2 5) x = Icc 0 1 :=
  connectedComponentIn_union_left isPreconnected_Icc (isOpen_Iio (a := (3 / 2 : ℝ)))
    (isOpen_Ioi (a := (3 / 2 : ℝ)))
    (disjoint_left.2 fun y hy hy' => lt_asymm (mem_Iio.1 hy) (mem_Ioi.1 hy'))
    (fun y hy => lt_of_le_of_lt hy.2 (by norm_num)) (fun y hy => lt_of_lt_of_le (by norm_num) hy.1)
    hx

/-- The connected component of a point of `[2, 5]` in `[0, 1] ∪ [2, 5]` is `[2, 5]`. -/
theorem connectedComponentIn_line_right {x : ℝ} (hx : x ∈ Icc (2 : ℝ) 5) :
    connectedComponentIn (Icc (0 : ℝ) 1 ∪ Icc 2 5) x = Icc 2 5 :=
  connectedComponentIn_union_right isPreconnected_Icc (isOpen_Iio (a := (3 / 2 : ℝ)))
    (isOpen_Ioi (a := (3 / 2 : ℝ)))
    (disjoint_left.2 fun y hy hy' => lt_asymm (mem_Iio.1 hy) (mem_Ioi.1 hy'))
    (fun y hy => lt_of_le_of_lt hy.2 (by norm_num)) (fun y hy => lt_of_lt_of_le (by norm_num) hy.1)
    hx

/-- Among the intervals `[0, 1/2]`, `[2, 3]`, `[3, 4]` only the first lies in `[0, 1]`. -/
theorem setOf_first_subset_line_left :
    {d : Fin 3 | ![Icc (0 : ℝ) (1 / 2), Icc 2 3, Icc 3 4] d ⊆ Icc (0 : ℝ) 1} = {0} := by
  ext d
  fin_cases d
  · have h : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := (Icc_subset_Icc_iff (by norm_num)).2 (by norm_num)
    simpa using h
  · have h : ¬ Icc (2 : ℝ) 3 ⊆ Icc 0 1 := by
      rw [Icc_subset_Icc_iff (by norm_num)]
      norm_num
    simpa using h
  · have h : ¬ Icc (3 : ℝ) 4 ⊆ Icc 0 1 := by
      rw [Icc_subset_Icc_iff (by norm_num)]
      norm_num
    simpa using h

/-- Among the intervals `[1/2, 1]`, `[4, 5]` only the first lies in `[0, 1]`. -/
theorem setOf_second_subset_line_left :
    {v : Fin 2 | ![Icc (1 / 2 : ℝ) 1, Icc 4 5] v ⊆ Icc (0 : ℝ) 1} = {0} := by
  ext v
  fin_cases v
  · have h : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := (Icc_subset_Icc_iff (by norm_num)).2 (by norm_num)
    simpa using h
  · have h : ¬ Icc (4 : ℝ) 5 ⊆ Icc 0 1 := by
      rw [Icc_subset_Icc_iff (by norm_num)]
      norm_num
    simpa using h

/-- Among the intervals `[0, 1/2]`, `[2, 3]`, `[3, 4]` the last two lie in `[2, 5]`. -/
theorem setOf_first_subset_line_right :
    {d : Fin 3 | ![Icc (0 : ℝ) (1 / 2), Icc 2 3, Icc 3 4] d ⊆ Icc (2 : ℝ) 5} = {1, 2} := by
  ext d
  fin_cases d
  · have h : ¬ Icc (0 : ℝ) (1 / 2) ⊆ Icc 2 5 := by
      rw [Icc_subset_Icc_iff (by norm_num)]
      norm_num
    simpa using h
  · have h : Icc (2 : ℝ) 3 ⊆ Icc 2 5 := (Icc_subset_Icc_iff (by norm_num)).2 (by norm_num)
    simpa using h
  · have h : Icc (3 : ℝ) 4 ⊆ Icc 2 5 := (Icc_subset_Icc_iff (by norm_num)).2 (by norm_num)
    simpa using h

/-- Among the intervals `[1/2, 1]`, `[4, 5]` only the second lies in `[2, 5]`. -/
theorem setOf_second_subset_line_right :
    {v : Fin 2 | ![Icc (1 / 2 : ℝ) 1, Icc 4 5] v ⊆ Icc (2 : ℝ) 5} = {1} := by
  ext v
  fin_cases v
  · have h : ¬ Icc (1 / 2 : ℝ) 1 ⊆ Icc 2 5 := by
      rw [Icc_subset_Icc_iff (by norm_num)]
      norm_num
    simpa using h
  · have h : Icc (4 : ℝ) 5 ⊆ Icc 2 5 := (Icc_subset_Icc_iff (by norm_num)).2 (by norm_num)
    simpa using h

/-- The image of the union of two non-empty sets under a function that is constant on each of
them is the set of the two values. -/
theorem image_union_eq_pair {α β : Type*} {f : α → β} {s t : Set α} {a b : β}
    (hs : s.Nonempty) (ht : t.Nonempty) (hfs : ∀ x ∈ s, f x = a) (hft : ∀ x ∈ t, f x = b) :
    f '' (s ∪ t) = {a, b} := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (hfs x hx)
    · exact Or.inr (hft x hx)
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hs
      exact ⟨x, Or.inl hx, hfs x hx⟩
    · obtain ⟨x, hx⟩ := ht
      exact ⟨x, Or.inr hx, hft x hx⟩

/-- The least element of a set of two natural numbers. -/
theorem sInf_pair_nat {m n : ℕ} (h : m ≤ n) : sInf ({m, n} : Set ℕ) = m := by
  have hleast : IsLeast ({m, n} : Set ℕ) m := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro k (rfl | rfl)
    · exact le_refl _
    · exact h
  exact hleast.csInf_eq

end Clasper
