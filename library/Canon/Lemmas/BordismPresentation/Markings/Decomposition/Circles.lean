/-
The boundary circles of a surface of type (g, n, 0).
-/
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Lemmas.Topology.CircleMaps

/-!
# The boundary circles of a surface of type `(g, n, 0)`

* `BordismPresentation.Markings.exists_boundary_circles`: there are `n` of them.
* `BordismPresentation.Markings.range_eq_of_subset`: an embedded circle inside another is all
  of it.
* `BordismPresentation.Markings.card_eq_of_circles`: disjoint circles which make up the boundary
  are `n` in number.
-/

noncomputable section

open Set Topology Metric Function Surface

namespace BordismPresentation.Markings

variable {X : Type*} [TopologicalSpace X]

/-- A surface of type `(g, n, 0)` has `n` disjoint boundary circles. -/
theorem exists_boundary_circles {g n : ℕ} (hX : IsOfType X g n 0) :
    ∃ γ : Fin n → Circle → X, (∀ i, Continuous (γ i)) ∧ (∀ i, Injective (γ i)) ∧
      (∀ i z, ¬ IsPlanarAt (γ i z)) ∧
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      ∀ x, ¬ IsPlanarAt x → ∃ i z, x = γ i z := by
  obtain ⟨D, P, hD, hDd, hDP, hP, ⟨e⟩⟩ := id hX
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
  have hmem : ∀ i z, D i (circlePlane z) ∈
      ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := fun i z =>
    circles_subset_compl_discs D ((∅ : Finset (standard g)) : Set (standard g))
      (fun j => (hD j).injective) hDd hDP
      (mem_iUnion.2 ⟨i, circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z), rfl⟩)
  refine ⟨fun i z => e.symm ⟨_, hmem i z⟩, fun i => ?_, fun i z w h => ?_, fun i z => ?_,
    fun i j hij => ?_, fun x hx => ?_⟩
  · exact e.symm.continuous.comp (((hD i).continuous.comp continuous_circlePlane).subtype_mk _)
  · exact injective_circlePlane ((hD i).injective (congrArg Subtype.val (e.symm.injective h)))
  · rw [isPlanarAt_homeomorph_iff,
      not_isPlanarAt_compl_discs_iff (M := ↥(standard g)) D _ hM
        (fun j => (hD j).continuous) (Finset.finite_toSet _)]
    exact mem_iUnion.2 ⟨i, circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z), rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, h⟩
    exact disjoint_left.1 (hDd hij)
      ⟨circlePlane z, mem_closedBall_zero_iff.2 (norm_circlePlane z).le, rfl⟩
      ⟨circlePlane w, mem_closedBall_zero_iff.2 (norm_circlePlane w).le,
        congrArg Subtype.val (e.symm.injective h)⟩
  · rw [← isPlanarAt_homeomorph_iff e, not_isPlanarAt_compl_discs_iff D _
      hM (fun j => (hD j).continuous) (Finset.finite_toSet _)] at hx
    obtain ⟨i, v, hv, hvx⟩ := mem_iUnion.1 hx
    rw [← range_circlePlane] at hv
    obtain ⟨z, rfl⟩ := hv
    exact ⟨i, z, ((Homeomorph.symm_apply_eq e).2 (Subtype.ext hvx)).symm⟩

/-- An embedded circle inside an embedded circle is all of it. -/
theorem range_eq_of_subset [T2Space X] {γ δ : Circle → X} (hγ : Continuous γ) (hγi : Injective γ)
    (hδ : Continuous δ) (hδi : Injective δ) (h : range δ ⊆ range γ) : range δ = range γ := by
  have hemb := (hγ.isClosedEmbedding hγi).isEmbedding
  let f : Circle → Circle := fun z => hemb.toHomeomorph.symm ⟨δ z, h (mem_range_self z)⟩
  have hf : ∀ z, γ (f z) = δ z := fun z =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨δ z, h (mem_range_self z)⟩)
  have hfc : Continuous f := hemb.toHomeomorph.symm.continuous.comp (hδ.subtype_mk _)
  have hfs := Circle.surjective_of_continuous_of_injective hfc
    fun z w e => hδi (by rw [← hf z, ← hf w, e])
  refine h.antisymm ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, rfl⟩ := hfs z
  exact ⟨w, (hf w).symm⟩

/-- A circle inside finitely many disjoint circles is one of them. -/
theorem exists_range_eq_of_subset_iUnion [T2Space X] {ι : Type*} [Finite ι]
    {γ : ι → Circle → X} (hγ : ∀ i, Continuous (γ i)) (hγi : ∀ i, Injective (γ i))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {δ : Circle → X}
    (hδ : Continuous δ) (hδi : Injective δ) (h : range δ ⊆ ⋃ i, range (γ i)) :
    ∃ i, range δ = range (γ i) := by
  obtain ⟨i, hi⟩ := TangleB.exists_subset_of_isPreconnected (isPreconnected_range hδ)
    (range_nonempty δ) (fun i => (isCompact_range (hγ i)).isClosed) (fun _ _ hij => hγd hij) h
  exact ⟨i, range_eq_of_subset (hγ i) (hγi i) hδ hδi hi⟩

/-- Disjoint circles which make up the boundary of a surface of type `(g, n, 0)` are `n` in
number. -/
theorem card_eq_of_circles [T2Space X] {g n : ℕ} (hX : IsOfType X g n 0) {ι : Type*} [Finite ι]
    {γ : ι → Circle → X} (hγ : ∀ i, Continuous (γ i)) (hγi : ∀ i, Injective (γ i))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hγb : ∀ i z, ¬ IsPlanarAt (γ i z)) (hcov : ∀ x, ¬ IsPlanarAt x → ∃ i z, x = γ i z) :
    Nat.card ι = n := by
  obtain ⟨δ, hδ, hδi, hδb, hδd, hδcov⟩ := exists_boundary_circles hX
  have h₁ : ∀ j, ∃ i, range (δ j) = range (γ i) := fun j =>
    exists_range_eq_of_subset_iUnion hγ hγi hγd (hδ j) (hδi j) fun _ ⟨z, hz⟩ =>
      let ⟨i, w, hw⟩ := hcov _ (hz ▸ hδb j z)
      mem_iUnion.2 ⟨i, w, hw.symm⟩
  have h₂ : ∀ i, ∃ j, range (γ i) = range (δ j) := fun i =>
    exists_range_eq_of_subset_iUnion hδ hδi hδd (hγ i) (hγi i) fun _ ⟨z, hz⟩ =>
      let ⟨j, w, hw⟩ := hδcov _ (hz ▸ hγb i z)
      mem_iUnion.2 ⟨j, w, hw.symm⟩
  choose f hf using h₁
  choose f' hf' using h₂
  have hne : ∀ {α β : Circle → X}, range α = range β → ¬ Disjoint (range α) (range β) :=
    fun {α β} e hd => disjoint_left.1 hd (mem_range_self 1) (e ▸ mem_range_self 1)
  exact (Nat.card_congr
    { toFun := f'
      invFun := f
      left_inv := fun i => by_contra fun h => hne ((hf _).symm.trans (hf' i).symm) (hγd h)
      right_inv := fun j => by_contra fun h => hne ((hf' _).symm.trans (hf j).symm) (hδd h) }).trans
        (Nat.card_fin n)

end BordismPresentation.Markings
