import Canon.AlgebraicTopology.SimplicialSpace.Bisimplicial
import Mathlib.Analysis.Real.Cardinality

universe u w

open CategoryTheory Opposite Simplicial CompactlyGenerated

namespace CategoryTheory.BisimplicialObject.Widening.Diagonal

/-- Auxiliary: the cocountable topology on `ℝ`, in which a set is open if it is empty or has
countable complement.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
@[instance_reducible]
def cocountableTopology : TopologicalSpace ℝ where
  IsOpen s := s.Nonempty → sᶜ.Countable
  isOpen_univ _ := by
    rw [Set.compl_univ]
    exact Set.countable_empty
  isOpen_inter s t := by
    rintro hs ht ⟨x, hxs, hxt⟩
    rw [Set.compl_inter]
    exact (hs ⟨x, hxs⟩).union (ht ⟨x, hxt⟩)
  isOpen_sUnion := by
    rintro s h ⟨x, t, hts, hzt⟩
    rw [Set.compl_sUnion]
    exact Set.Countable.mono (Set.sInter_subset_of_mem (Set.mem_image_of_mem _ hts))
      (h t hts ⟨x, hzt⟩)

/-- Auxiliary: the open sets of the cocountable topology.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem isOpen_iff {s : Set ℝ} :
    @IsOpen ℝ cocountableTopology s ↔ (s.Nonempty → sᶜ.Countable) :=
  Iff.rfl

/-- Auxiliary: compact subsets of the cocountable line are finite.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem finite_of_isCompact {K : Set ℝ} (hK : @IsCompact ℝ cocountableTopology K) :
    K.Finite := by
  let _ := cocountableTopology
  classical
  have key : ∀ C : Set ℝ, C.Countable → C ⊆ K → C.Finite := by
    intro C hC hCK
    obtain ⟨F, hF⟩ := hK.elim_directed_cover (fun F : Finset ℝ => Cᶜ ∪ ↑F)
      (fun F => isOpen_iff.2 fun _ => hC.mono (by
        intro x
        simp only [Set.compl_union, compl_compl, Set.mem_inter_iff, Set.mem_compl_iff,
          Finset.mem_coe]
        tauto))
      (fun x _ => Set.mem_iUnion.2 ⟨{x}, Or.inr (Finset.mem_singleton_self x)⟩)
      (fun F G => ⟨F ∪ G, by
        intro x
        simp only [Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_union]
        tauto, by
        intro x
        simp only [Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_union]
        tauto⟩)
    refine F.finite_toSet.subset fun x hx => ?_
    rcases hF (hCK hx) with h | h
    · exact absurd hx h
    · exact h
  by_contra h
  let f : ℕ → ℝ := fun n => (Set.Infinite.natEmbedding K h n : ℝ)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding K h).injective
  exact Set.infinite_range_of_injective hf <| key _ (Set.countable_range f)
    (by rintro _ ⟨n, rfl⟩; exact Subtype.prop _)

/-- Auxiliary: the cocountable line is not a k-space, in any universe of test spaces:
`ℝ ∖ {0}` meets the image of every compact Hausdorff space in a finite, hence closed, set, and
is not closed.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem not_uCompactlyGeneratedSpace_cocountable :
    ¬ @UCompactlyGeneratedSpace.{u} ℝ cocountableTopology := by
  let _ := cocountableTopology
  intro h
  have hc : IsClosed ({0}ᶜ : Set ℝ) := by
    refine UCompactlyGeneratedSpace.isClosed fun S f ↦ ?_
    have hfin : (({0}ᶜ : Set ℝ) ∩ Set.range f).Finite :=
      (finite_of_isCompact (isCompact_range f.continuous)).subset Set.inter_subset_right
    have hcl : IsClosed (({0}ᶜ : Set ℝ) ∩ Set.range f) :=
      isOpen_compl_iff.1 (isOpen_iff.2 fun _ ↦ by
        rw [compl_compl]
        exact hfin.countable)
    have heq : f ⁻¹' ({0}ᶜ : Set ℝ) = f ⁻¹' (({0}ᶜ : Set ℝ) ∩ Set.range f) := by
      ext x
      simp
    rw [heq]
    exact hcl.preimage f.continuous
  have hcount : ({0}ᶜ : Set ℝ).Countable := by
    have h0 := isOpen_iff.1 hc.isOpen_compl ⟨0, by simp⟩
    simpa using h0
  apply Cardinal.not_countable_real
  rw [← Set.union_compl_self ({0} : Set ℝ)]
  exact (Set.countable_singleton 0).union hcount

/-- Auxiliary: the cocountable line as an object of `TopCat`.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
def cocountableLine : TopCat.{0} :=
  @TopCat.of ℝ cocountableTopology

/-- The instance: the bisimplicial space `Z_{m,n} = ℝ_cocountable`, constant at the cocountable
line, a bisimplicial object of `TopCat` (all spaces) and not of `K`.
See more: Schwede, Global homotopy theory, §A, unnumbered (p. 723, prose, preceding (A.36)),
pdf p. 740.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
def constCocountable : BisimplicialObject TopCat.{0} :=
  (Functor.const _).obj cocountableLine

/-- The diagonal evaluated at the instance: `(diag Z)_n = Z_{n,n}` is the cocountable line, which
is not a k-space, in every degree `n`; so `diag Z` is a simplicial space outside `K`.
See more: Schwede, Global homotopy theory, §A, unnumbered (p. 723, prose, preceding (A.36)),
pdf p. 740.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem not_uCompactlyGeneratedSpace_diagonal_obj (n : SimplexCategoryᵒᵖ) :
    ¬ UCompactlyGeneratedSpace.{u} (((diagonal TopCat.{0}).obj constCocountable).obj n) :=
  not_uCompactlyGeneratedSpace_cocountable

/-- The dropped assumption fails of the instance: no level `Z_{m,n}` is a k-space, so `Z` is not
a bisimplicial k-space.
See more: Schwede, Global homotopy theory, §A, unnumbered (p. 723, prose, preceding (A.36)),
pdf p. 740.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem not_uCompactlyGeneratedSpace_constCocountable_obj (m n : SimplexCategoryᵒᵖ) :
    ¬ UCompactlyGeneratedSpace.{u} (constCocountable.obj (m, n)) :=
  not_uCompactlyGeneratedSpace_cocountable

/-- The dropped assumption fails of the instance, up to isomorphism: no bisimplicial k-space
`Z'` has `Z' ⋙ compactlyGeneratedToTop` isomorphic to `Z` (an isomorphism of `TopCat` is a
homeomorphism, and a homeomorphic copy of a k-space is a k-space).
See more: Schwede, Global homotopy theory, §A, unnumbered (p. 723, prose, preceding (A.36)),
pdf p. 740.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem not_exists_bisimplicialKSpace_iso :
    ¬ ∃ Z' : BisimplicialKSpace.{u, 0},
      Nonempty (Z' ⋙ compactlyGeneratedToTop ≅ constCocountable) := by
  rintro ⟨Z', ⟨e⟩⟩
  let m : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ := (op ⦋0⦌, op ⦋0⦌)
  let h := TopCat.homeoOfIso (e.app m)
  have : UCompactlyGeneratedSpace.{u} ((Z' ⋙ compactlyGeneratedToTop).obj m) :=
    (Z'.obj m).is_compactly_generated
  exact not_uCompactlyGeneratedSpace_constCocountable_obj m.1 m.2
    (uCompactlyGeneratedSpace_of_coinduced h.continuous h.isQuotientMap.eq_coinduced)

/-- The printed case back: the diagonal of a bisimplicial k-space is a simplicial k-space, every
level `(diag Z)_n = Z_{n,n}` being a k-space.
See more: Schwede, Global homotopy theory, §A, unnumbered (p. 723, prose, preceding (A.36)),
pdf p. 740.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem uCompactlyGeneratedSpace_diagonal_obj (Z : BisimplicialKSpace.{u, w})
    (n : SimplexCategoryᵒᵖ) :
    UCompactlyGeneratedSpace.{u} (((diagonal CompactlyGenerated.{u, w}).obj Z).obj n).toTop :=
  (((diagonal CompactlyGenerated.{u, w}).obj Z).obj n).is_compactly_generated

end CategoryTheory.BisimplicialObject.Widening.Diagonal
