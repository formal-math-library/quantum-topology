/-
Complements of small sets in a cover of a quotient of a Lie group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.Gluing
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Covering.Basic

/-!
# Small sets of values in a cover of a quotient

Let `p : X → Q` be a local homeomorphism and `q : M → Q` an open quotient of a manifold, and let
`S ⊆ Q` have preimage in `M` covered by countably many continuously differentiable images of a
space of dimension at most two less.  Then `X` has no charts, but `p ⁻¹' S` still neither contains
an open set nor disconnects.  For a group `P` over a quotient of a Lie group the tuples with all
entries and closing entry off `p ⁻¹' S` are therefore preconnected.

## Main results

* `Goldman.CompactErgodicity.Orbit.isPreconnected_sdiff_preimage`: no disconnection.
* `Goldman.CompactErgodicity.Orbit.dense_compl_preimage`: dense complement.
* `Goldman.CompactErgodicity.Orbit.isPreconnected_setOf_tuples`: tuples of values.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q] {p : X → Q} {q : M → Q} {S : Set Q}
  {ι : Type*} [Countable ι] {f : ι → R → M} {D : ι → Set R}
  (hp : IsLocalHomeomorph p) (hq : IsOpenQuotientMap q) (hdim : finrank ℝ R + 1 < finrank ℝ E)
  (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) 1 (f i) (D i))
  (hS : q ⁻¹' S ⊆ ⋃ i, f i '' D i)

include hp hq hdim hD hf hS in
/-- Near each point there are arbitrarily small open sets which `p ⁻¹' S` neither disconnects nor
exhausts. -/
theorem exists_nhds_isPreconnected_sdiff_preimage {z : X} {U : Set X} (hU : U ∈ 𝓝 z) :
    ∃ W ∈ 𝓝 z, W ⊆ U ∧ IsPreconnected (W \ p ⁻¹' S) ∧ (W \ p ⁻¹' S).Nonempty := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  obtain ⟨e, hze, rfl⟩ := hp z
  set U₀ := e.source ∩ interior U
  have hU₀ : IsOpen (e '' U₀) :=
    e.isOpen_image_of_subset_source (e.open_source.inter isOpen_interior) inter_subset_left
  obtain ⟨m, hm⟩ := hq.surjective (e z)
  have hmO : m ∈ q ⁻¹' (e '' U₀) := ⟨z, ⟨hze, mem_interior_iff_mem_nhds.2 hU⟩, hm.symm⟩
  set C := connectedComponentIn (q ⁻¹' (e '' U₀)) m
  have hC : IsOpen C := (hU₀.preimage hq.continuous).connectedComponentIn
  have hmC : m ∈ C := mem_connectedComponentIn hmO
  have hCO : q '' C ⊆ e '' U₀ := image_subset_iff.2 (connectedComponentIn_subset _ _)
  have htarget : q '' C ⊆ e.target := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := hCO hy
    exact e.map_source hw.1
  refine ⟨e.symm '' (q '' C), (e.isOpen_image_symm_of_subset_target (hq.isOpenMap _ hC)
    htarget).mem_nhds ⟨e z, ⟨m, hmC, hm⟩, e.left_inv hze⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hCO hy
    rw [e.left_inv hw.1]
    exact interior_subset hw.2
  have himg : e.symm '' (q '' C) \ e ⁻¹' S = e.symm '' (q '' (C \ q ⁻¹' S)) := by
    rw [image_sdiff_preimage]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy, rfl⟩, hyS⟩
      exact ⟨y, ⟨hy, fun h => hyS (by rwa [mem_preimage, e.right_inv (htarget hy)])⟩, rfl⟩
    · rintro _ ⟨y, ⟨hy, hyS⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, fun h => hyS (by rwa [mem_preimage, e.right_inv (htarget hy)] at h)⟩
  rw [himg]
  refine ⟨((isPreconnected_sdiff_of_subset_iUnion_image (I := 𝓘(ℝ, E)) hdim hC
      isPreconnected_connectedComponentIn (fun x _ => BoundarylessManifold.isInteriorPoint)
      hD hf (inter_subset_left.trans hS)).image q hq.continuous.continuousOn).image _
      (e.continuousOn_symm.mono ((image_mono sdiff_subset).trans htarget)), ?_⟩
  obtain ⟨w, hwC, hwS⟩ := mem_closure_iff.1
    (mem_closure_compl_of_subset_iUnion_image (I := 𝓘(ℝ, E)) (Nat.lt_of_succ_lt hdim) hD hf hS
      BoundarylessManifold.isInteriorPoint) C hC hmC
  exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ ⟨hwC, hwS⟩)⟩

include hp hq hdim hD hf hS in
/-- **No disconnection in the cover.** -/
theorem isPreconnected_sdiff_preimage {V : Set X} (hV : IsOpen V) (hVc : IsPreconnected V) :
    IsPreconnected (V \ p ⁻¹' S) :=
  hVc.sdiff_of_forall_exists_nhds fun z hz U hU => by
    obtain ⟨W, hW, hWU, hWc, hWne⟩ := exists_nhds_isPreconnected_sdiff_preimage hp hq hdim hD hf hS
      (inter_mem hU (hV.mem_nhds hz.1))
    refine ⟨W, hW, hWU.trans inter_subset_left, ?_⟩
    rw [inter_eq_left.2 (hWU.trans inter_subset_right)]
    exact ⟨hWc, hWne⟩

include hp hq hdim hD hf hS in
/-- The complement of `p ⁻¹' S` is dense. -/
theorem dense_compl_preimage : Dense (p ⁻¹' S)ᶜ :=
  fun _ => mem_closure_iff_nhds.2 fun _ hU => by
    obtain ⟨W, -, hWU, -, y, hy, hyS⟩ :=
      exists_nhds_isPreconnected_sdiff_preimage hp hq hdim hD hf hS hU
    exact ⟨y, hWU hy, hyS⟩

end Manifold

variable {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {Q : Type*} [Group Q] [TopologicalSpace Q]
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [PreconnectedSpace P]

/-- **Tuples of values off a small set.**  Let `p : P →* Q` be a local homeomorphism and
`q : G →* Q` an open quotient.  If `S` is closed and its preimage in `G` is covered by countably
many continuously differentiable images of dimension at most `dim G - 2`, the tuples with all
entries and closing entry off `p ⁻¹' S` form a preconnected set. -/
theorem isPreconnected_setOf_tuples {p : P →* Q} (hp : IsLocalHomeomorph p) {q : G →* Q}
    (hq : IsOpenQuotientMap q) (hdim : finrank ℝ R + 1 < finrank ℝ E) {S : Set Q}
    (hSc : IsClosed S) {ι : Type*} [Countable ι] {f : ι → R → G} {D : ι → Set R}
    (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) 1 (f i) (D i))
    (hS : q ⁻¹' S ⊆ ⋃ i, f i '' D i) (k : P) (n : ℕ) :
    IsPreconnected {x : Fin n → P | (∀ i, p (x i) ∉ S) ∧ p ((List.ofFn x).prod⁻¹ * k) ∉ S} := by
  have : IsManifold 𝓘(ℝ, E) 1 G := IsManifold.of_le (n := ∞) (by simp)
  refine isPreconnected_setOf_prod (O := (p ⁻¹' S)ᶜ) (hSc.preimage hp.continuous).isOpen_compl
    (compl_eq_univ_sdiff (p ⁻¹' S) ▸ isPreconnected_sdiff_preimage hp hq hdim hD hf hS isOpen_univ
      isPreconnected_univ) (fun a k => ?_) k n
  obtain ⟨h₀, hh₀⟩ := hq.surjective ((p a)⁻¹ * p k)
  let T : Set Q := S ∪ {u | u⁻¹ * q h₀ ∈ S}
  have hTp : (p ⁻¹' S)ᶜ ∩ {y | (a * y)⁻¹ * k ∈ (p ⁻¹' S)ᶜ} = (p ⁻¹' T)ᶜ := by
    ext y
    simp [T, hh₀, mul_assoc]
  have hTq : q ⁻¹' T ⊆ ⋃ j : ι ⊕ ι, Sum.elim f (fun i x => h₀ * (f i x)⁻¹) j '' Sum.elim D D j := by
    rintro y (hy | hy)
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hS hy)
      exact mem_iUnion.2 ⟨Sum.inl i, x, hx, rfl⟩
    · obtain ⟨i, x, hx, hxy⟩ := mem_iUnion.1 (hS (show y⁻¹ * h₀ ∈ q ⁻¹' S by simpa using hy))
      exact mem_iUnion.2 ⟨Sum.inr i, x, hx, by simp [hxy]⟩
  have hfT : ∀ j : ι ⊕ ι, ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) 1
      (Sum.elim f (fun i x => h₀ * (f i x)⁻¹) j) (Sum.elim D D j) := by
    have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (by simp)
    rintro (i | i)
    · exact hf i
    · exact contMDiffOn_const.mul (hf i).inv
  have hDT : ∀ j : ι ⊕ ι, IsOpen (Sum.elim D D j) := by rintro (i | i) <;> exact hD i
  rw [hTp]
  exact ⟨(dense_compl_preimage hp hq hdim hDT hfT hTq).nonempty,
    compl_eq_univ_sdiff (p ⁻¹' T) ▸ isPreconnected_sdiff_preimage hp hq hdim hDT hfT hTq isOpen_univ
      isPreconnected_univ⟩

end Goldman.CompactErgodicity.Orbit
