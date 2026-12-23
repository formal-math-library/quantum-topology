import Canon.AlgebraicTopology.SimplicialSpace.Bisimplicial
import Mathlib.Analysis.Real.Cardinality

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplexCategory CompactlyGenerated

namespace CategoryTheory.BisimplicialObject.Widening.Iterated

open _root_.CategoryTheory.SimplicialObject

/-- Auxiliary: the cocountable topology on `ℝ`, a set being open if it is empty or has
countable complement.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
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
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem isOpen_iff {s : Set ℝ} :
    @IsOpen ℝ cocountableTopology s ↔ (s.Nonempty → sᶜ.Countable) :=
  Iff.rfl

/-- Auxiliary: compact subsets of the cocountable line are finite.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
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
`ℝ ∖ {0}` meets the image of every compact Hausdorff space in a finite, hence closed, set,
and is not closed.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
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
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
def cocountableLine : TopCat.{0} :=
  @TopCat.of ℝ cocountableTopology

/-- The point `∗` of the topological `0`-simplex.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
noncomputable def pt : toTop.{0}.obj ⦋0⦌ := default

/-- The point `[x, ∗]` of `|W|` for a `0`-simplex `x`.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
noncomputable def vertex (W : SimplicialObject TopCat.{0}) (x : W _⦋0⦌) :
    geometricRealization.obj W :=
  coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj W) ⦋0⦌
    ((x, pt) : W _⦋0⦌ × toTop.{0}.obj ⦋0⦌)

/-- The map `x ↦ [x, ∗]` is continuous.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem continuous_vertex (W : SimplicialObject TopCat.{0}) : Continuous (vertex W) :=
  (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj W) ⦋0⦌).hom.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- The map `|W| ⟶ A`, `[x, t] ↦ c_n x`, induced by a family `c_n : W_n ⟶ A` compatible with
the simplicial operators.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
noncomputable def desc (W : SimplicialObject TopCat.{0}) (A : TopCat.{0})
    (c : ∀ n, W.obj n ⟶ A)
    (hc : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ n), W.map θ ≫ c n = c m) :
    geometricRealization.obj W ⟶ A :=
  coend.desc (F := (realizationBifunctor (𝟭 SimplexCategory)).obj W)
    (fun j ↦ (fst (W.obj (op j)) (toTop.{0}.obj j) :
      W.obj (op j) ⊗ toTop.{0}.obj j ⟶ W.obj (op j)) ≫ c (op j))
    (fun i j g ↦ by
      ext p
      exact ConcreteCategory.congr_hom (hc g.op) p.1)

/-- The map `desc` sends the vertex `[x, ∗]` to `c_0 x`.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem desc_vertex (W : SimplicialObject TopCat.{0}) (A : TopCat.{0})
    (c : ∀ n, W.obj n ⟶ A)
    (hc : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ n), W.map θ ≫ c n = c m) (x : W _⦋0⦌) :
    desc W A c hc (vertex W x) = c _ x :=
  ConcreteCategory.congr_hom (coend.ι_desc (F := (realizationBifunctor (𝟭 SimplexCategory)).obj W)
    _ _ ⦋0⦌) ((x, pt) : W _⦋0⦌ × toTop.{0}.obj ⦋0⦌)

/-- The instance: the bisimplicial space `Z_{m,n} = ℝ_cocountable`, constant at the cocountable
line, a bisimplicial object of `TopCat` (all spaces) and not of `K`.
See more: Schwede, Global homotopy theory, (A.36), p. 723, pdf p. 740.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
def constCocountable : BisimplicialObject TopCat.{0} :=
  (Functor.const _).obj cocountableLine

/-- The retraction `|∂_m Z| ⟶ ℝ_cocountable`, induced by the identity on each level.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
noncomputable def innerRetraction (m : SimplexCategoryᵒᵖ) :
    geometricRealization.obj ((Functor.curry.obj constCocountable).obj m) ⟶ cocountableLine :=
  desc _ _ (fun _ ↦ 𝟙 cocountableLine) (fun _ _ _ ↦ by simp [constCocountable])

/-- The retraction `|Z|^it ⟶ ℝ_cocountable`, assembled from the inner retractions
`innerRetraction`.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
noncomputable def outerRetraction : iteratedRealization.obj constCocountable ⟶ cocountableLine :=
  desc (Functor.curry.obj constCocountable ⋙ geometricRealization) _ innerRetraction
    (fun _ _ _ ↦ by
      apply coend.hom_ext
      intro j
      dsimp only [innerRetraction, desc]
      erw [coend.ι_map_assoc, coend.ι_desc]
      ext p
      rfl)

/-- The vertex `[[z, ∗], ∗]` of `|Z|^it` for `z ∈ Z_{0,0}`.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
noncomputable def itVertex (z : cocountableLine) : iteratedRealization.obj constCocountable :=
  vertex (Functor.curry.obj constCocountable ⋙ geometricRealization)
    (vertex ((Functor.curry.obj constCocountable).obj (op ⦋0⦌)) z)

/-- The iterated realization evaluated at the instance: the retraction `|Z|^it ⟶ ℝ_cocountable`
sends the vertex `[[z, ∗], ∗]` back to `z`; so `z ↦ [[z, ∗], ∗]` is injective on the
uncountable line.
See more: Schwede, Global homotopy theory, (A.36), p. 723, pdf p. 740.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem outerRetraction_itVertex (z : cocountableLine) : outerRetraction (itVertex z) = z :=
  (desc_vertex _ _ _ _ _).trans (desc_vertex _ _ _ _ _)

/-- The iterated realization of the instance is not a k-space, in any universe of test spaces:
were it one, its retract `ℝ_cocountable` (a retraction is a quotient map) would be one. So the
realization of this bisimplicial space outside `K` leaves `K`.
See more: Schwede, Global homotopy theory, (A.36), p. 723, pdf p. 740.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem not_uCompactlyGeneratedSpace_iteratedRealization :
    ¬ UCompactlyGeneratedSpace.{v} (iteratedRealization.obj constCocountable) := by
  intro h
  have hv : Continuous itVertex :=
    (continuous_vertex _).comp (continuous_vertex _)
  have hq : Topology.IsQuotientMap outerRetraction.hom :=
    Topology.IsQuotientMap.of_inverse hv outerRetraction.hom.continuous outerRetraction_itVertex
  have hk : UCompactlyGeneratedSpace.{v} cocountableLine :=
    uCompactlyGeneratedSpace_of_coinduced outerRetraction.hom.continuous hq.eq_coinduced
  exact not_uCompactlyGeneratedSpace_cocountable hk

/-- The source's assumption fails of the instance: no level `Z_{m,n}` is a k-space, so `Z` is not
a bisimplicial k-space.
See more: Schwede, Global homotopy theory, (A.36), p. 723, pdf p. 740.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem not_uCompactlyGeneratedSpace_constCocountable_obj (m n : SimplexCategoryᵒᵖ) :
    ¬ UCompactlyGeneratedSpace.{v} (constCocountable.obj (m, n)) :=
  not_uCompactlyGeneratedSpace_cocountable

/-- The source's assumption fails of the instance, up to isomorphism: no bisimplicial k-space
`Z'` has `Z' ⋙ compactlyGeneratedToTop` isomorphic to `Z`.
See more: Schwede, Global homotopy theory, (A.36), p. 723, pdf p. 740.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem not_exists_bisimplicialKSpace_iso :
    ¬ ∃ Z' : BisimplicialKSpace.{v, 0},
      Nonempty (Z' ⋙ compactlyGeneratedToTop ≅ constCocountable) := by
  rintro ⟨Z', ⟨e⟩⟩
  let m : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ := (op ⦋0⦌, op ⦋0⦌)
  let h := TopCat.homeoOfIso (e.app m)
  have : UCompactlyGeneratedSpace.{v} ((Z' ⋙ compactlyGeneratedToTop).obj m) :=
    (Z'.obj m).is_compactly_generated
  exact not_uCompactlyGeneratedSpace_constCocountable_obj m.1 m.2
    (uCompactlyGeneratedSpace_of_coinduced h.continuous h.isQuotientMap.eq_coinduced)

end CategoryTheory.BisimplicialObject.Widening.Iterated
