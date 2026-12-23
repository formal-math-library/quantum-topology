import Canon.AlgebraicTopology.ModelCategory.TopCat.Cofibration
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

open CategoryTheory Limits HomotopicalAlgebra TopCat

namespace WideningCellCofibrations

/-- The real line with the cocountable topology. -/
def Cocount := ℝ

/-- The cocountable topology: the open sets are `∅` and the sets with countable complement. -/
instance : TopologicalSpace Cocount where
  IsOpen s := s = ∅ ∨ sᶜ.Countable
  isOpen_univ := Or.inr (by rw [Set.compl_univ]; exact Set.countable_empty)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    rcases ht with rfl | ht
    · exact Or.inl (Set.inter_empty s)
    exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, s ≠ ∅
    · obtain ⟨s, hsS, hs⟩ := h
      exact Or.inr (((hS s hsS).resolve_left hs).mono
        (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hsS)))
    · exact Or.inl (Set.sUnion_eq_empty.2 fun s hs => by_contra fun hne => h ⟨s, hs, hne⟩)

/-- A countable set of `Cocount` is closed. -/
lemma isClosed_of_countable {s : Set Cocount} (hs : s.Countable) : IsClosed s :=
  isOpen_compl_iff.1 (Or.inr (by rw [compl_compl]; exact hs))

/-- A compact set of `Cocount` is finite: an infinite one contains a sequence `x` of distinct
points, and the open sets `(D ∖ {xₙ})ᶜ`, `D` the set of the `xₙ`, cover it with no finite
subcover. -/
lemma finite_of_isCompact {K : Set Cocount} (hK : IsCompact K) : K.Finite := by
  by_contra hinf
  let x : ℕ ↪ K := Set.Infinite.natEmbedding K hinf
  let D : Set Cocount := Set.range fun n => (x n : Cocount)
  let U : ℕ → Set Cocount := fun n => (D \ {(x n : Cocount)})ᶜ
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    Or.inr (by rw [compl_compl]; exact (Set.countable_range _).mono Set.sdiff_subset)
  have hcov : K ⊆ ⋃ n, U n := by
    intro k _
    rw [Set.mem_iUnion]
    by_cases hkD : k ∈ D
    · obtain ⟨m, rfl⟩ := hkD
      exact ⟨m, fun h => h.2 rfl⟩
    · exact ⟨0, fun h => hkD h.1⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
  have hxn := ht (x n).2
  rw [Set.mem_iUnion₂] at hxn
  obtain ⟨m, hm, hxm⟩ := hxn
  refine hxm ⟨⟨n, rfl⟩, fun h => hn ?_⟩
  have hnm : n = m := x.injective (Subtype.ext h)
  exact hnm ▸ hm

/-- The point `0` of `Cocount`. -/
def zero : Cocount := (0 : ℝ)

/-- The dropped assumption fails: `Cocount` is not compactly generated. In a compactly
generated space a set that meets every compact set in a closed set is closed; here every set
does (compact sets are finite, finite sets are closed), so `{0}` would be open; but its
complement is not countable. -/
theorem not_compactlyGeneratedSpace : ¬ CompactlyGeneratedSpace Cocount := by
  intro _
  have hcl : IsClosed ({zero}ᶜ : Set Cocount) := CompactlyGeneratedSpace.isClosed fun K hK =>
    isClosed_of_countable ((finite_of_isCompact hK).subset Set.inter_subset_right).countable
  have ho : IsOpen ({zero} : Set Cocount) := by
    simpa only [compl_compl] using hcl.isOpen_compl
  rcases ho with h | h
  · exact Set.singleton_ne_empty _ h
  · have hu := h.union (Set.countable_singleton zero)
    rw [Set.compl_union_self] at hu
    exact Cardinal.not_countable_real hu

/-- The boundary `∂D⁰` of the `0`-disk is empty. -/
lemma diskBoundary_zero_elim (p : (∂𝔻 0 : TopCat.{0})) : False := by
  change ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) at p
  obtain ⟨⟨q, hq⟩⟩ := p
  simp [EuclideanSpace.norm_eq] at hq

/-- The empty space `∂D⁰` is initial. -/
noncomputable def isInitialDiskBoundaryZero : IsInitial (∂𝔻 0 : TopCat.{0}) :=
  IsInitial.ofUniqueHom
    (fun _ => TopCat.ofHom ⟨fun p => (diskBoundary_zero_elim p).elim,
      ⟨fun _ _ => by
        convert isOpen_empty
        exact Set.eq_empty_of_forall_notMem fun p => (diskBoundary_zero_elim p).elim⟩⟩)
    (fun _ _ => TopCat.ext fun p => (diskBoundary_zero_elim p).elim)

/-- Attaching a `0`-cell to `X`, `X ⟶ X ⊔ D⁰`, is a pushout of `∂D⁰ ⟶ D⁰`. -/
lemma isPushout_inl (X : TopCat.{0}) :
    IsPushout (isInitialDiskBoundaryZero.to X) (diskBoundaryInclusion.{0} 0)
      (coprod.inl : X ⟶ X ⨿ 𝔻 0) coprod.inr := by
  have sq := IsPushout.of_is_coproduct' (coprodIsCoprod X (𝔻 0)) isInitialDiskBoundaryZero
  rwa [isInitialDiskBoundaryZero.hom_ext (isInitialDiskBoundaryZero.to (𝔻 0))
    (diskBoundaryInclusion.{0} 0)] at sq

/-- Attaching the single cell `g i` along `a` (a pushout square) is a one-step relative cell
complex. -/
noncomputable def oneCell {C : Type*} [Category C] {α : Type*} {A B : α → C}
    (g : (i : α) → A i ⟶ B i) {X Y : C} {f : X ⟶ Y} (i : α) {a : A i ⟶ X} {b : B i ⟶ Y}
    (sq : IsPushout a (g i) f b) : RelativeCellComplex.{0} (fun (_ : Fin 2) => g) f :=
  have hf : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms g)).pushouts f :=
    ⟨_, _, _, _, _, MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk i), sq⟩
  let t := MorphismProperty.TransfiniteCompositionOfShape.ofMem _ hf
  { toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
    attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }

/-- For any space `X`, attaching a `0`-cell, `X ⟶ X ⊔ D⁰`, is a relative cell complex. -/
theorem relativeCellComplexes_inl (X : TopCat.{0}) :
    TopCat.relativeCellComplexes (coprod.inl : X ⟶ X ⨿ 𝔻 0) :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨oneCell (fun n : ℕ => diskBoundaryInclusion.{0} n) 0 (isPushout_inl X)⟩⟩

/-- Fact (1), not degenerate: at the space `Cocount`, attaching a `0`-cell,
`Cocount ⟶ Cocount ⊔ D⁰`, is a relative cell complex. -/
theorem relativeCellComplexes_cocount :
    TopCat.relativeCellComplexes (coprod.inl : TopCat.of Cocount ⟶ TopCat.of Cocount ⨿ 𝔻 0) :=
  relativeCellComplexes_inl _

/-- Fact (1), not degenerate: at the space `Cocount`, attaching a `0`-cell is a cofibration. -/
theorem cellCofibrations_cocount :
    TopCat.cellCofibrations (coprod.inl : TopCat.of Cocount ⟶ TopCat.of Cocount ⨿ 𝔻 0) :=
  MorphismProperty.le_retracts _ _ (relativeCellComplexes_inl _)

/-- Fact (2) beside fact (1): the source of this cofibration is not compactly generated, so
Schwede's standing assumption excludes it. -/
theorem cellCofibrations_cocount_and_not_compactlyGenerated :
    TopCat.relativeCellComplexes (coprod.inl : TopCat.of Cocount ⟶ TopCat.of Cocount ⨿ 𝔻 0) ∧
      TopCat.cellCofibrations (coprod.inl : TopCat.of Cocount ⟶ TopCat.of Cocount ⨿ 𝔻 0) ∧
      ¬ CompactlyGeneratedSpace Cocount :=
  ⟨relativeCellComplexes_cocount, cellCofibrations_cocount, not_compactlyGeneratedSpace⟩

/-- The printed case comes back: at the one-point space, which is compactly generated,
attaching a `0`-cell is a cofibration too. -/
theorem cellCofibrations_punit_and_compactlyGenerated :
    TopCat.cellCofibrations (coprod.inl : TopCat.of PUnit.{1} ⟶ TopCat.of PUnit.{1} ⨿ 𝔻 0) ∧
      CompactlyGeneratedSpace PUnit.{1} :=
  ⟨MorphismProperty.le_retracts _ _ (relativeCellComplexes_inl _), inferInstance⟩

end WideningCellCofibrations
