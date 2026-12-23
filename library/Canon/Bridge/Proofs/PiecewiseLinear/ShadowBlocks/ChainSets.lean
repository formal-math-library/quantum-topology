/-
Unions of the simplices of chains in a derived subdivision.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DualCells
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension

/-!
# Chain sets

The dual cells, their bases and the full subcomplexes of a complex are all unions of the
simplices of chains whose faces have some property, and such unions meet as the properties do.
A map given at the centres is linear on each chain, and the weights of a chain are known from
the total weight of the faces at each vertex.

## Main results

* `HandleCalculus.dualCell_eq_chainSet`, `HandleCalculus.space_upperLink`,
  `HandleCalculus.fullSet_eq_chainSet_derived`, `HandleCalculus.chainSet_eq_chainSet_derived`,
  `HandleCalculus.chainSet_eq_biUnion`: the sets as chain sets.
* `HandleCalculus.chainSet_inter`, `HandleCalculus.dualCell_inter`: intersections.
* `HandleCalculus.vertexMap_sum_smul`, `HandleCalculus.weights_ext_of_coverage`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet fullSet mem_chainSet_iff mem_fullSet_iff exists_chain_openFace
  chainSet_subset_space)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {c : Finset E → E} {S S' : Set (Finset E)} {s t : Finset E}
  {x : E} {A : Set E}

/-- A combination of centres along a chain of faces in a set lies in its chain set. -/
theorem sum_smul_mem_chainSet {ι : Type*} {I : Finset ι} {h : ι → Finset E}
    (hI : IsFaceChain T (I.image h)) (hS : ∀ i ∈ I, h i ∈ S) {l : ι → ℝ}
    (hl : ∀ i ∈ I, 0 ≤ l i) (hl1 : ∑ i ∈ I, l i = 1) :
    ∑ i ∈ I, l i • c (h i) ∈ chainSet T c S :=
  mem_iUnion₂.2 ⟨I.image h, ⟨hI, fun r hr ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
      exact hS i hi⟩,
    (convex_convexHull ℝ _).sum_mem hl hl1 fun i hi ↦ subset_convexHull ℝ _
      (Finset.mem_coe.2 (Finset.mem_image_of_mem c (Finset.mem_image_of_mem h hi)))⟩

/-- A point of a chain set is a combination of centres along a chain in it. -/
theorem exists_weights_of_mem_chainSet (hc : IsCentreMap T c) (hx : x ∈ chainSet T c S) :
    ∃ (C : Finset (Finset E)) (l : Finset E → ℝ), IsFaceChain T C ∧ ↑C ⊆ S ∧ (∀ r, 0 ≤ l r) ∧
      (∀ r ∉ C, l r = 0) ∧ ∑ r ∈ C, l r = 1 ∧ ∑ r ∈ C, l r • c r = x := by
  obtain ⟨C, ⟨hC, hCS⟩, hxC⟩ := mem_iUnion₂.1 hx
  obtain ⟨l, hl, hl0, hl1, hlx⟩ := hc.exists_weights hC.1 hxC
  exact ⟨C, l, hC, hCS, hl, hl0, hl1, hlx⟩

/-- Chain sets depend only on the faces in the set. -/
theorem chainSet_congr (h : ∀ r ∈ T.faces, r ∈ S ↔ r ∈ S') :
    chainSet T c S = chainSet T c S' := by
  ext x
  simp only [chainSet, mem_iUnion₂]
  exact exists_congr fun C ↦ ⟨fun ⟨⟨hC, hCS⟩, hx⟩ ↦ ⟨⟨hC, fun r hr ↦ (h r (hC.1 r hr)).1 (hCS hr)⟩,
      hx⟩, fun ⟨⟨hC, hCS⟩, hx⟩ ↦ ⟨⟨hC, fun r hr ↦ (h r (hC.1 r hr)).2 (hCS hr)⟩, hx⟩⟩

/-- More faces, a larger chain set. -/
theorem chainSet_mono (h : S ⊆ S') : chainSet T c S ⊆ chainSet T c S' :=
  biUnion_subset_biUnion_left fun _ hC ↦ ⟨hC.1, hC.2.trans h⟩

/-- Chains in a subcomplex are those of the complex with faces in it. -/
theorem chainSet_subcomplex {T₀ : SimplicialComplex ℝ E} (h : T₀.faces ⊆ T.faces) :
    chainSet T₀ c S = chainSet T c (T₀.faces ∩ S) := by
  ext x
  simp only [chainSet, mem_iUnion₂]
  exact ⟨fun ⟨C, ⟨hC, hCS⟩, hx⟩ ↦
      ⟨C, ⟨⟨fun r hr ↦ h (hC.1 r hr), hC.2⟩, fun r hr ↦ ⟨hC.1 r hr, hCS hr⟩⟩, hx⟩,
    fun ⟨C, ⟨hC, hCS⟩, hx⟩ ↦ ⟨C, ⟨⟨fun r hr ↦ (hCS hr).1, hC.2⟩, fun r hr ↦ (hCS hr).2⟩, hx⟩⟩

/-- Chain sets meet in the chain set of the common faces. -/
theorem chainSet_inter (hc : IsCentreMap T c) :
    chainSet T c S ∩ chainSet T c S' = chainSet T c (S ∩ S') := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (subset_inter (chainSet_mono inter_subset_left) (chainSet_mono inter_subset_right))
  obtain ⟨C, hC, hne, hxC⟩ := exists_chain_openFace hc (chainSet_subset_space hc hx.1)
  exact (mem_chainSet_iff hc hC hne hxC).2 (subset_inter
    ((mem_chainSet_iff hc hC hne hxC).1 hx.1) ((mem_chainSet_iff hc hC hne hxC).1 hx.2))

/-- A dual cell as a chain set. -/
theorem dualCell_eq_chainSet : dualCell T c s = chainSet T c {r | s ⊆ r} := by
  ext x
  simp only [mem_dualCell, chainSet, mem_iUnion₂]
  refine ⟨fun ⟨C, hC, _, hs, hx⟩ ↦ ⟨C, ⟨hC, hs⟩, hx⟩,
    fun ⟨C, ⟨hC, hs⟩, hx⟩ ↦ ⟨C, hC, ?_, hs, hx⟩⟩
  exact Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hx

/-- The base of a dual cell as a chain set. -/
theorem space_upperLink (hc : IsCentreMap T c) :
    (upperLink T c hc s).space = chainSet T c {r | s ⊂ r} := by
  ext x
  simp only [mem_space_iff, chainSet, mem_iUnion₂]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨C, hC, _, h, rfl⟩ := mem_upperLink.1 hy
    exact ⟨C, ⟨hC, h⟩, hxy⟩
  · rintro ⟨C, ⟨hC, h⟩, hx⟩
    exact ⟨C.image c, mem_upperLink.2 ⟨C, hC, Finset.nonempty_iff_ne_empty.2 fun h ↦ by
      simp [h] at hx, h, rfl⟩, hx⟩

/-- Dual cells meet in the dual cell of the union of their faces. -/
theorem dualCell_inter (hc : IsCentreMap T c) :
    dualCell T c s ∩ dualCell T c t = dualCell T c (s ∪ t) := by
  simp only [dualCell_eq_chainSet, chainSet_inter hc, inter_def, mem_ofPred_eq,
    Finset.union_subset_iff]

/-- The chains of faces in a set, in a derived subdivision, are the full subcomplex on their
centres. -/
theorem chainSet_eq_fullSet_derived (hc : IsCentreMap T c) :
    chainSet T c S = fullSet (derived T c hc) (c '' {r ∈ T.faces | r ∈ S}) := by
  ext x
  simp only [chainSet, fullSet, mem_iUnion₂]
  constructor
  · rintro ⟨C, ⟨hC, hCS⟩, hx⟩
    refine ⟨C.image c, ⟨mem_derived.2 ⟨C, hC, Finset.nonempty_iff_ne_empty.2 fun h ↦ by
      simp [h] at hx, rfl⟩, ?_⟩, hx⟩
    rw [Finset.coe_image]
    exact image_mono fun r hr ↦ ⟨hC.1 r hr, hCS hr⟩
  · rintro ⟨y, ⟨hy, hyS⟩, hx⟩
    obtain ⟨C, hC, _, rfl⟩ := mem_derived.1 hy
    refine ⟨C, ⟨hC, fun r hr ↦ ?_⟩, hx⟩
    obtain ⟨q, hq, he⟩ := hyS (Finset.mem_coe.2 (Finset.mem_image_of_mem c hr))
    exact hc.injOn hq.1 (hC.1 r hr) he ▸ hq.2

/-- A chain set as a chain set of a second derived subdivision. -/
theorem chainSet_eq_chainSet_derived (hc : IsCentreMap T c) {c₁ : Finset E → E}
    (hc₁ : IsCentreMap (derived T c hc) c₁) :
    chainSet T c S = chainSet (derived T c hc) c₁ {r | ∀ q ∈ T.faces, c q ∈ r → q ∈ S} := by
  rw [chainSet_eq_fullSet_derived hc]
  ext x
  rw [mem_fullSet_iff hc₁]
  refine Iff.of_eq (congrArg (x ∈ ·) (chainSet_congr fun r hr ↦ ?_))
  obtain ⟨C, hC, _, rfl⟩ := mem_derived.1 hr
  constructor
  · intro h q hq hqr
    obtain ⟨q', hq', he⟩ := h (Finset.mem_coe.2 hqr)
    exact hc.injOn hq'.1 hq he ▸ hq'.2
  · intro h z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact ⟨q, ⟨hC.1 q hq, h q (hC.1 q hq) (Finset.mem_image_of_mem c hq)⟩, rfl⟩

/-- A full subcomplex as a chain set of a second derived subdivision. -/
theorem fullSet_eq_chainSet_derived (hc : IsCentreMap T c) {c₁ : Finset E → E}
    (hc₁ : IsCentreMap (derived T c hc) c₁) :
    fullSet T A = chainSet (derived T c hc) c₁ {r | ∀ q ∈ T.faces, c q ∈ r → ↑q ⊆ A} :=
  (Set.ext fun _ ↦ mem_fullSet_iff hc).trans (chainSet_eq_chainSet_derived hc hc₁)

/-- The chains of a set of faces closed downwards fill those faces. -/
theorem chainSet_eq_biUnion (hc : IsCentreMap T c)
    (hS : ∀ r ∈ S, ∀ q ⊆ r, q.Nonempty → q ∈ S) :
    chainSet T c S = ⋃ r ∈ {r ∈ T.faces | r ∈ S}, convexHull ℝ (r : Set E) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun r hr x hx ↦ ?_)
  · obtain ⟨C, ⟨hC, hCS⟩, hxC⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, hle⟩ := hC.exists_top (Finset.nonempty_iff_ne_empty.2 fun h ↦ by
      simp [h] at hxC)
    refine mem_biUnion (x := t) ⟨hC.1 t ht, hCS ht⟩ (convexHull_min ?_ (convex_convexHull ℝ _) hxC)
    rw [Finset.coe_image]
    rintro _ ⟨q, hq, rfl⟩
    exact convexHull_mono (Finset.coe_subset.2 (hle q hq))
      (openFace_subset_convexHull q (hc q (hC.1 q hq)))
  · obtain ⟨u, hur, hu, hxu⟩ := exists_mem_openFace hx
    obtain ⟨C, hC, -, hCu, hxC⟩ :=
      exists_chain_mem_convexHull hc (T.down_closed hr.1 hur hu) hxu
    exact mem_iUnion₂.2 ⟨C, ⟨hC, fun q hq ↦ hS r hr.2 q ((hCu q hq).trans hur)
      (T.nonempty_of_mem_faces (hC.1 q hq))⟩, hxC⟩

/-- Weights on chains with the same total at every vertex are the same. -/
theorem weights_ext_of_coverage {F : Finset (Finset E)} (hF : ∀ r ∈ F, r ∈ T.faces)
    {l m : Finset E → ℝ} (hl : ∀ r ∈ F, 0 ≤ l r) (hm : ∀ r ∈ F, 0 ≤ m r)
    (hlc : ∀ r ∈ F, ∀ q ∈ F, l r ≠ 0 → l q ≠ 0 → r ⊆ q ∨ q ⊆ r)
    (hmc : ∀ r ∈ F, ∀ q ∈ F, m r ≠ 0 → m q ≠ 0 → r ⊆ q ∨ q ⊆ r)
    (h : ∀ z, ∑ r ∈ F, (if z ∈ r then l r else 0) = ∑ r ∈ F, (if z ∈ r then m r else 0)) :
    ∀ r ∈ F, l r = m r := by
  let b : Finset E → E := fun r ↦ ∑ v ∈ r, (r.card : ℝ)⁻¹ • v
  have hcard : ∀ r ∈ T.faces, (0 : ℝ) < r.card := fun r hr ↦
    Nat.cast_pos.2 (T.nonempty_of_mem_faces hr).card_pos
  have hb : IsCentreMap T b := fun r hr ↦ ⟨fun _ ↦ (r.card : ℝ)⁻¹,
    fun _ _ ↦ inv_pos.2 (hcard r hr), by simp [(hcard r hr).ne'], rfl⟩
  have hv : ∀ (f : Finset E → ℝ) (z : E), ∀ r ∈ F,
      r.card * f r * bary T z (b r) = if z ∈ r then f r else 0 := fun f z r hr ↦ by
    have hr0 := hcard r (hF r hr)
    rw [show b r = ∑ v ∈ r, (fun _ ↦ (r.card : ℝ)⁻¹) v • v from rfl,
      bary_eq (hF r hr) (fun _ _ ↦ (inv_pos.2 hr0).le) (by simp [hr0.ne'])]
    split_ifs
    · rw [mul_comm _ (f r), mul_assoc, mul_inv_cancel₀ hr0.ne', mul_one]
    · rw [mul_zero]
  intro r hr
  refine mul_left_cancel₀ (hcard r (hF r hr)).ne' (hb.weights_ext hF
    (l := fun r ↦ r.card * l r) (m := fun r ↦ r.card * m r)
    (fun r hr ↦ mul_nonneg (hcard r (hF r hr)).le (hl r hr))
    (fun r hr ↦ mul_nonneg (hcard r (hF r hr)).le (hm r hr))
    (fun r hr q hq h1 h2 ↦ hlc r hr q hq (right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2))
    (fun r hr q hq h1 h2 ↦ hmc r hr q hq (right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2))
    (fun z ↦ ?_) r hr)
  rw [Finset.sum_congr rfl (hv l z), Finset.sum_congr rfl (hv m z)]
  exact h z

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map given at the centres is linear along each chain. -/
theorem vertexMap_sum_smul (hc : IsCentreMap T c) {ι : Type*} {I : Finset ι} {h : ι → Finset E}
    (hI : IsFaceChain T (I.image h)) {l : ι → ℝ} (hl : ∀ i ∈ I, 0 ≤ l i)
    (hl1 : ∑ i ∈ I, l i = 1) (P : E → F) :
    vertexMap (derived T c hc) P (∑ i ∈ I, l i • c (h i)) = ∑ i ∈ I, l i • P (c (h i)) := by
  have hne : I.Nonempty := Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero)
  have ht : (I.image h).image c ∈ (derived T c hc).faces :=
    mem_derived.2 ⟨_, hI, hne.image h, rfl⟩
  have hmem : ∀ i ∈ I, c (h i) ∈ (I.image h).image c := fun i hi ↦
    Finset.mem_image_of_mem c (Finset.mem_image_of_mem h hi)
  obtain ⟨g, hg⟩ := exists_affine_interpolation ((derived T c hc).indep ht) P
  rw [vertexMap_eq_affine ht ((convex_convexHull ℝ _).sum_mem hl hl1 fun i hi ↦
    subset_convexHull ℝ _ (Finset.mem_coe.2 (hmem i hi))) hg, affine_map_finsetSum g I hl1]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hg _ (hmem i hi)]

end HandleCalculus
