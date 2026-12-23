import Canon.HigherCat.AlgUple
import Canon.InfinityCat.ClassifyingDiagram.Sanity
import Canon.InfinityCat.CompositeAlgebra.Sanity
import Canon.Lemmas.HigherCat.AlgUpleEmpty
import Canon.Lemmas.HigherCat.AlgUpleExists
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.AlgUpleTrivial
import Canon.Lemmas.HigherCat.AlgUpleUnique
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesComposite

/-!
# Tests of the uple space of composite algebras

The predicate `IsAlgUple p Y` determines `Y` up to isomorphism: it is stable under
isomorphisms, any two uple spaces of composite algebras of `p` are isomorphic, and the level
`(I, [m])` is isomorphic to the level `m` of the classifying diagram of the simplicial set of
composite algebras of shape `I`.  The vertices of that level are the chains of `m` maps of
composite algebras of shape `I`.  For the identity of the base the uple space is a point; for
the truth values with disjunction it exists, contains the algebras of the constant predicates
on boxes and omits an algebra that is not composite.  For the nerve of a partial order and no
tensor products it is the nerve with discrete levels: the paths of a level are the equivalences
of chains, so their two ends are equal.
-/

namespace HigherCat

namespace AlgUpleSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

variable {n : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)

/-- Being the uple space of composite algebras is stable under isomorphisms. -/
theorem isAlgUple_of_iso {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (h : IsAlgUple p Y)
    (e : Y ≅ Y') : IsAlgUple p Y' :=
  h.of_iso e

/-- Two embeddings as the uple space of composite algebras of `p` differ by an isomorphism of
the uple spaces: there is an isomorphism compatible with the two embeddings. -/
theorem exists_iso_comp_eq_of_isAlgEmbedding {Y Y' : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ (algAmbient n).obj C} {ι' : Y' ⟶ (algAmbient n).obj C}
    (hι : IsAlgEmbedding p ι) (hι' : IsAlgEmbedding p ι') : ∃ e : Y ≅ Y', e.hom ≫ ι' = ι :=
  hι.exists_iso_comp_eq hι'

/-- Any two uple spaces of composite algebras of `p` are isomorphic: the predicate determines
the uple space up to isomorphism. -/
theorem isAlgUple_nonempty_iso {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (h : IsAlgUple p Y)
    (h' : IsAlgUple p Y') : Nonempty (Y ≅ Y') :=
  h.nonempty_iso h'

/-- The internal hom out of a simplicial set preserves monomorphisms. -/
theorem mono_ihom_map (A : SSet.{u}) {X Z : SSet.{u}} (f : X ⟶ Z) [Mono f] :
    Mono ((ihom A).map f) := by
  have : Limits.PreservesLimitsOfSize.{0, 0} (ihom A) :=
    (ihom.adjunction A).rightAdjoint_preservesLimits
  infer_instance

/-- The level `(I, [m])` of the uple space of composite algebras is the level `m` of the
classifying diagram of the simplicial set of composite algebras of shape `I`. -/
theorem isAlgUple_nonempty_level_iso {Y : NUpleSimplicialSpace.{u} (n + 1)} (h : IsAlgUple p Y)
    (K : Fin (n + 1) → SimplexCategory) :
    Nonempty (Y.obj (op K) ≅
      (classifyingDiagram (compositeAlg p ((initFunctor n).obj K) : SSet.{u})).obj
        (op (K (Fin.last n)))) := by
  obtain ⟨ι, hι⟩ := h
  have hm := (hι K).1
  have hm₂ := mono_ihom_map (stdSimplex.{u}.obj (K (Fin.last n)))
    (compositeAlg p ((initFunctor n).obj K)).ι
  let g : (classifyingDiagram (compositeAlg p ((initFunctor n).obj K) : SSet.{u})).obj
        (op (K (Fin.last n))) ⟶
      (ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        ((ihom (NDelta.over.{u} ((initFunctor n).obj K))).obj C) :=
    (core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (compositeAlg p ((initFunctor n).obj K) : SSet.{u}))).ι ≫
      (ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map (compositeAlg p ((initFunctor n).obj K)).ι
  have hc : Mono (core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (compositeAlg p ((initFunctor n).obj K) : SSet.{u}))).ι :=
    inferInstanceAs (Mono (Subcomplex.ι _))
  have hg : Mono g := @mono_comp _ _ _ _ _ _ hc _ hm₂
  have hr : Subcomplex.range (ι.app (op K)) = Subcomplex.range g := (hι K).2
  exact ⟨asIso (Subcomplex.toRange (ι.app (op K))) ≪≫ Subcomplex.eqToIso hr ≪≫
    (asIso (Subcomplex.toRange g)).symm⟩

/-- The vertices of the level `(I, [m])` of the uple space of composite algebras are the chains
of `m` maps of composite algebras of shape `I`: a map `c` from the `m`-simplex to the
simplicial set of all maps is the image of a vertex exactly when it takes its values in the
composite algebras. -/
theorem exists_app_eq_homVertexEquiv_iff {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ (algAmbient n).obj C} (h : IsAlgEmbedding p ι) (K : Fin (n + 1) → SimplexCategory)
    (c : stdSimplex.{u}.obj (K (Fin.last n)) ⟶
      (ihom (NDelta.over.{u} ((initFunctor n).obj K))).obj C) :
    (∃ y : (Y.obj (op K)) _⦋0⦌, (ι.app (op K)).app _ y = homVertexEquiv _ _ c) ↔
      Subcomplex.range c ≤ compositeAlg p ((initFunctor n).obj K) := by
  constructor
  · rintro ⟨y, hy⟩
    have hmem : (ι.app (op K)).app _ y ∈ (Subcomplex.range (ι.app (op K))).obj _ := ⟨y, rfl⟩
    rw [(h K).2] at hmem
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨c', hc'⟩ := (homVertexEquiv _ _).surjective z.1
    have key : homVertexEquiv _ _ (c' ≫ (compositeAlg p ((initFunctor n).obj K)).ι) =
        homVertexEquiv _ _ c := by
      rw [← hy, ← hz]
      exact congrArg (((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
        (compositeAlg p ((initFunctor n).obj K)).ι).app (op ⦋0⦌)) hc'
    have hc : c = c' ≫ (compositeAlg p _).ι := ((homVertexEquiv _ _).injective key).symm
    rw [hc, Subcomplex.range_comp]
    exact (Subcomplex.image_le_range _ _).trans (le_of_eq (Subfunctor.range_ι _))
  · intro hc
    have hmem : homVertexEquiv _ _ c ∈ (Subcomplex.range (ι.app (op K))).obj _ := by
      rw [(h K).2]
      refine ⟨⟨homVertexEquiv _ _ (Subcomplex.lift c hc), ?_⟩, ?_⟩
      · rw [ClassifyingDiagramSanity.core_obj_zero]
        trivial
      · rfl
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, hy⟩

/-- The structure map of the uple space of composite algebras along a morphism `f : K ⟶ K'` of
multi-indices sends the vertex given by a chain `c` of composite algebras to the vertex given
by the chain obtained from `c` by composing with the map of simplices and restricting the
algebras along the map between the nerves; in particular restriction along a morphism of `Δⁿ`
sends these composite algebras to composite algebras. -/
theorem app_map_eq_homVertexEquiv {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ (algAmbient n).obj C} (h : IsAlgEmbedding p ι)
    {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K') (y : (Y.obj (op K')) _⦋0⦌)
    (c : stdSimplex.{u}.obj (K' (Fin.last n)) ⟶
      (ihom (NDelta.over.{u} ((initFunctor n).obj K'))).obj C)
    (hc : (ι.app (op K')).app _ y = homVertexEquiv _ _ c) :
    (ι.app (op K)).app _ ((Y.map f.op).app _ y) =
        homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last n)) ≫ c ≫
          (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app C) ∧
      Subcomplex.range (stdSimplex.{u}.map (f (Fin.last n)) ≫ c ≫
          (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app C) ≤
        compositeAlg p ((initFunctor n).obj K) := by
  have h1 : (ι.app (op K)).app _ ((Y.map f.op).app _ y) =
      homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last n)) ≫ c ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app C) := by
    have hnat := congrArg (fun φ => φ.app (op ⦋0⦌) y) (ι.naturality f.op)
    refine hnat.trans ?_
    show (((algAmbient n).obj C).map f.op).app _ ((ι.app (op K')).app _ y) = _
    rw [hc]
    rfl
  exact ⟨h1, (exists_app_eq_homVertexEquiv_iff p h K _).1 ⟨_, h1⟩⟩

/-- The vertices of the simplicial set of composite algebras of shape `I` are the composite
algebras of shape `I`. -/
theorem homVertexEquiv_mem_compositeAlg_iff (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ C) :
    homVertexEquiv _ _ M ∈ (compositeAlg p I).obj (op ⦋0⦌) ↔ DeltaAlg.IsComposite p I M :=
  HigherCat.homVertexEquiv_mem_compositeAlg_iff p I M

/-- Every algebra occurring in a chain of the uple space of composite algebras is a composite
algebra: the value at a vertex `j` of the simplex of the chain given by a vertex of the level
`(I, [m])` is a composite algebra of shape `I`. -/
theorem isComposite_of_app_eq_homVertexEquiv {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ (algAmbient n).obj C} (h : IsAlgEmbedding p ι) (K : Fin (n + 1) → SimplexCategory)
    (y : (Y.obj (op K)) _⦋0⦌)
    (c : stdSimplex.{u}.obj (K (Fin.last n)) ⟶
      (ihom (NDelta.over.{u} ((initFunctor n).obj K))).obj C)
    (hc : (ι.app (op K)).app _ y = homVertexEquiv _ _ c)
    (j : (stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌) :
    DeltaAlg.IsComposite p ((initFunctor n).obj K) ((homVertexEquiv _ _).symm (c.app _ j)) := by
  have hr := (exists_app_eq_homVertexEquiv_iff p h K c).1 ⟨y, hc⟩
  have hj : c.app _ j ∈ (compositeAlg p ((initFunctor n).obj K)).obj (op ⦋0⦌) := hr _ ⟨j, rfl⟩
  rw [← homVertexEquiv_mem_compositeAlg_iff, Equiv.apply_symm_apply]
  exact hj

/-- Every composite algebra of shape `I` gives a vertex of each level `(I, [m])` of the uple
space of composite algebras: the constant chain at that algebra. -/
theorem exists_app_eq_const_of_isComposite {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ (algAmbient n).obj C} (h : IsAlgEmbedding p ι) (K : Fin (n + 1) → SimplexCategory)
    (M : NDelta.over.{u} ((initFunctor n).obj K) ⟶ C)
    (hM : DeltaAlg.IsComposite p ((initFunctor n).obj K) M) :
    ∃ y : (Y.obj (op K)) _⦋0⦌,
      (ι.app (op K)).app _ y = homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ M)) := by
  refine (exists_app_eq_homVertexEquiv_iff p h K _).2 ?_
  rintro Δ _ ⟨x, rfl⟩
  exact (Subcomplex.ofSimplex_le_iff _ _).2 ((homVertexEquiv_mem_compositeAlg_iff p _ M).2 hM) _
    ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩)

/-- The points of the uple space of composite algebras are the chains of composite algebras:
it has a levelwise injective map to the uple space of all maps under which every algebra
occurring in the chain of a vertex of the level `(I, [m])` is a composite algebra of shape `I`,
and every composite algebra of shape `I` is the constant chain of a vertex of that level. -/
theorem exists_embedding_of_isAlgUple {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgUple p Y) :
    ∃ ι : Y ⟶ (algAmbient n).obj C, (∀ K : Fin (n + 1) → SimplexCategory, Mono (ι.app (op K))) ∧
      (∀ (K : Fin (n + 1) → SimplexCategory) (y : (Y.obj (op K)) _⦋0⦌)
        (c : stdSimplex.{u}.obj (K (Fin.last n)) ⟶
          (ihom (NDelta.over.{u} ((initFunctor n).obj K))).obj C),
        (ι.app (op K)).app _ y = homVertexEquiv _ _ c →
          ∀ j : (stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌,
            DeltaAlg.IsComposite p ((initFunctor n).obj K)
              ((homVertexEquiv _ _).symm (c.app _ j))) ∧
      ∀ (K : Fin (n + 1) → SimplexCategory)
        (M : NDelta.over.{u} ((initFunctor n).obj K) ⟶ C),
        DeltaAlg.IsComposite p ((initFunctor n).obj K) M →
          ∃ y : (Y.obj (op K)) _⦋0⦌,
            (ι.app (op K)).app _ y = homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ M)) := by
  obtain ⟨ι, hι⟩ := h
  exact ⟨ι, fun K => (hι K).1,
    fun K y c hc j => isComposite_of_app_eq_homVertexEquiv p hι K y c hc j,
    fun K M hM => exists_app_eq_const_of_isComposite p hι K M hM⟩

/-- A vertex of the simplicial set of maps from a simplex to the simplicial set of maps from
the nerve of the opposite of `Δⁿ_{/I}` to `C` gives a vertex of `C`: the value, at the identity
of `I`, of the first map of the chain. -/
noncomputable def firstValue (I : Fin n → SimplexCategory) (m : SimplexCategory)
    (x : ((ihom (stdSimplex.{u}.obj m)).obj ((ihom (NDelta.over.{u} I)).obj C)) _⦋0⦌) :
    C _⦋0⦌ :=
  HigherCat.firstValue I m x

/-- If `C` has no vertex there is no algebra, and no level of an uple space of composite
algebras of `p` has a vertex. -/
theorem isEmpty_obj_of_isEmpty [IsEmpty (C _⦋0⦌)] {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgUple p Y) (K : Fin (n + 1) → SimplexCategory) : IsEmpty ((Y.obj (op K)) _⦋0⦌) := by
  obtain ⟨ι, -⟩ := h
  exact ⟨fun y => isEmptyElim (firstValue _ _ ((ι.app (op K)).app _ y))⟩

/-- The default outside the source's hypotheses: an uple space of composite algebras of `p`
has a vertex at some level only if `p` is a `Δⁿ`-monoidal infinity-category each of whose
underlying monoidal infinity-categories has good relative tensor products.  Otherwise there
is no composite algebra and every level is empty. -/
theorem isDeltaMonoidal_and_good_of_isAlgUple {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgUple p Y) (K : Fin (n + 1) → SimplexCategory) (y : (Y.obj (op K)) _⦋0⦌) :
    IsDeltaMonoidal n p ∧ ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r := by
  obtain ⟨ι, hι⟩ := h
  obtain ⟨c, hc⟩ := (homVertexEquiv _ _).surjective ((ι.app (op K)).app _ y)
  have h1 := isComposite_of_app_eq_homVertexEquiv p hι K y c hc.symm
    (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
  exact ⟨h1.1, h1.2.1⟩

/-- If `C` has no vertex, the constant uple space at the point is not the uple space of
composite algebras of `p`: it has an object, and there is no algebra. -/
theorem not_isAlgUple_const_point [IsEmpty (C _⦋0⦌)] :
    ¬ IsAlgUple p (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) := fun h =>
  (isEmpty_obj_of_isEmpty p h (zeroIndex _)).false (stdSimplex.objEquiv.symm (𝟙 _))

/-- If `C` has no vertex, the constant uple space at the empty simplicial set is the uple
space of composite algebras of `p`: there is no algebra of any shape. -/
theorem isAlgUple_const_bot [IsEmpty (C _⦋0⦌)] :
    IsAlgUple p (NUpleSimplicialSpace.const (n + 1) ((⊥ : C.Subcomplex) : SSet.{u})) :=
  HigherCat.isAlgUple_const_bot p

/-! ### The trivial model: the identity of the base -/

/-- For the identity of the base, any two maps into the simplicial set of composite algebras
of shape `I` are equal: there is only one algebra, and it has only identity maps. -/
theorem compositeAlg_id_hom_ext (I : Fin n → SimplexCategory) (X : SSet.{u})
    (f g : X ⟶ (compositeAlg (𝟙 (NDelta.{u} n)) I : SSet.{u})) : f = g :=
  HigherCat.compositeAlg_id_hom_ext I X f g

/-- The structure maps of the uple space of all maps to the base send the constant chains at
the projections to each other. -/
theorem map_projVertex {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K') :
    (((algAmbient n).obj (NDelta.{u} n)).map f.op).app _ (projVertex K') = projVertex K :=
  HigherCat.map_projVertex f

/-- For the identity of the base, the space of chains of composite algebras at the level `K`
is the point at the constant chain at the projection. -/
theorem algLevel_id_eq (K : Fin (n + 1) → SimplexCategory) :
    algLevel (𝟙 (NDelta.{u} n)) ((initFunctor n).obj K) (K (Fin.last n)) =
      Subcomplex.ofSimplex (projVertex K) :=
  HigherCat.algLevel_id_eq K

/-- A real example: for the identity of the base, the trivial infinity-category with `n`
compatible tensor products, the uple space of composite algebras is the constant uple space at
the point: there is exactly one algebra of each shape, it is composite, and it has only the
identity map. -/
theorem isAlgUple_id_const_point :
    IsAlgUple (𝟙 (NDelta.{u} n)) (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) :=
  HigherCat.isAlgUple_id_const_point

/-- For the identity of the base, an uple space is the uple space of composite algebras exactly
when each of its spaces is a point: there is one algebra of each shape, it is composite, and it
has no maps to itself besides the identity. -/
theorem isAlgUple_id_iff (Y : NUpleSimplicialSpace.{u} (n + 1)) :
    IsAlgUple (𝟙 (NDelta.{u} n)) Y ↔
      ∀ K : Fin (n + 1) → SimplexCategory, Nonempty (Y.obj (op K) ≅ (Δ[0] : SSet.{u})) := by
  constructor
  · intro h K
    obtain ⟨e⟩ := isAlgUple_nonempty_iso _ h isAlgUple_id_const_point
    exact ⟨e.app (op K)⟩
  · intro h
    have key : ∀ K : (Fin (n + 1) → SimplexCategory)ᵒᵖ, IsIso
        (stdSimplex.isTerminalObj₀.from (Y.obj K) : Y.obj K ⟶ (Δ[0] : SSet.{u})) := by
      intro K
      obtain ⟨e⟩ := h K.unop
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from (Y.obj K)) e.hom]
      infer_instance
    exact isAlgUple_of_iso _ isAlgUple_id_const_point
      (NatIso.ofComponents (fun K => asIso (stdSimplex.isTerminalObj₀.from (Y.obj K)))
        (fun _ => stdSimplex.isTerminalObj₀.hom_ext _ _)).symm

/-- For the identity of the base, the constant uple space at the `1`-simplex is not the uple
space of composite algebras: the `1`-simplex has two vertices. -/
theorem not_isAlgUple_id_const_interval :
    ¬ IsAlgUple (𝟙 (NDelta.{u} n)) (NUpleSimplicialSpace.const (n + 1) (Δ[1] : SSet.{u})) := by
  intro h
  obtain ⟨e⟩ := (isAlgUple_id_iff _).1 h (zeroIndex _)
  have h01 : e.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      e.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have h2 := congrArg (e.inv.app (op ⦋0⦌)) h01
  simp only [← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id,
    NatTrans.id_app] at h2
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h2) (by decide)

/-- For the identity of the base, the constant uple space at the empty simplicial set is not
the uple space of composite algebras: there is an algebra of each shape. -/
theorem not_isAlgUple_id_const_bot :
    ¬ IsAlgUple (𝟙 (NDelta.{u} n))
      (NUpleSimplicialSpace.const (n + 1) ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})) := by
  intro h
  obtain ⟨e⟩ := (isAlgUple_id_iff _).1 h (zeroIndex _)
  exact (e.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2.elim

/-! ### The truth values: not every algebra is composite -/

/-- A real example in which not every algebra is composite: the truth values with `n`
compatible tensor products, all of them disjunction, have an uple space of composite algebras.
Restricting a composite algebra of truth values along a morphism of shapes gives a composite
algebra, so the spaces of chains of composite algebras are stable under the structure maps. -/
theorem exists_isAlgUple_truthValues (n : ℕ) :
    ∃ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple (PropFam.deltaProj.{u} n) Y :=
  exists_isAlgUple_of_isPullback (PropFam.isPullback_deltaProj n)

/-- Under an embedding of the uple space of composite algebras of the truth values with `n`
compatible tensor products, each level `(I, [m])` has a vertex at the algebra of every
constant predicate on the boxes of `I`: these algebras are composite. -/
theorem exists_embedding_truthValues_of_isAlgUple {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgUple (PropFam.deltaProj.{u} n) Y) :
    ∃ ι : Y ⟶ (algAmbient n).obj _, IsAlgEmbedding (PropFam.deltaProj.{u} n) ι ∧
      ∀ (K : Fin (n + 1) → SimplexCategory) (P : Prop), ∃ y : (Y.obj (op K)) _⦋0⦌,
        (ι.app (op K)).app _ y = homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _
          (PropFam.boxAlg (PropFam.isPullback_deltaProj n) ((initFunctor n).obj K)
            (fun _ => P) fun _ _ _ hP => hP))) := by
  obtain ⟨ι, hι⟩ := h
  exact ⟨ι, hι, fun K P => exists_app_eq_const_of_isComposite _ hι K _
    ((PropFam.isComposite_boxAlg_iff _ _).2
      fun ξ hP => ⟨DeltaN.ActCell.padded ξ, fun k => ⟨0, Nat.succ_pos _⟩, hP⟩)⟩

/-- The truth values with `n` compatible tensor products have more algebras than composite
algebras.  Under an embedding of their uple space of composite algebras, a level `(I, [m])`
where `I` has a coordinate of length at least two has no vertex at the algebra of the boxes
with a side of length at least two, which is not composite. -/
theorem app_ne_boxAlg_long_of_isAlgEmbedding {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ (algAmbient n).obj _} (h : IsAlgEmbedding (PropFam.deltaProj.{u} n) ι)
    (K : Fin (n + 1) → SimplexCategory) (hK : ∃ k, 2 ≤ ((initFunctor n).obj K k).len)
    (y : (Y.obj (op K)) _⦋0⦌) :
    (ι.app (op K)).app _ y ≠ homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _
      (PropFam.boxAlg (PropFam.isPullback_deltaProj n) ((initFunctor n).obj K)
        (fun ξ => ∃ k, ((ξ k).toOrderHom (0 : Fin 2) : ℕ) + 2 ≤ (ξ k).toOrderHom (1 : Fin 2))
        DeltaN.exists_long_of_boxLE))) := by
  intro hy
  have h1 := isComposite_of_app_eq_homVertexEquiv _ h K y _ hy (stdSimplex.obj₀Equiv.symm 0)
  rw [const_app_vertex, Equiv.symm_apply_apply] at h1
  exact CompositeAlgebraSanity.not_isComposite_boxAlg_long hK h1

/-- The algebra of truth values of shape `I` whose value at a box holds when the box has a side
of length at least two.  It is an algebra, and it is not composite when `I` has a coordinate of
length at least two: its value at the whole of `I` is not the disjunction of its values at the
cells. -/
noncomputable def longBoxAlg (n : ℕ) (I : Fin n → SimplexCategory) :
    NDelta.over.{u} I ⟶ Limits.pullback PropFam.proj.{u} (NDelta.cut.{u} n) :=
  PropFam.boxAlg (PropFam.isPullback_deltaProj n) I
    (fun ξ => ∃ k, ((ξ k).toOrderHom (0 : Fin 2) : ℕ) + 2 ≤ (ξ k).toOrderHom (1 : Fin 2))
    DeltaN.exists_long_of_boxLE

/-- The uple space of composite algebras of the truth values with `n` compatible tensor
products is smaller than the uple space of all algebras: it has an embedding under which a
level `(I, [m])` where `I` has a coordinate of length at least two has no vertex at the
constant chain of the algebra of the boxes with a side of length at least two, which is an
algebra and is not composite. -/
theorem exists_embedding_ne_longBoxAlg_of_isAlgUple {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgUple (PropFam.deltaProj.{u} n) Y) :
    ∃ ι : Y ⟶ (algAmbient n).obj _, IsAlgEmbedding (PropFam.deltaProj.{u} n) ι ∧
      ∀ K : Fin (n + 1) → SimplexCategory, (∃ k, 2 ≤ ((initFunctor n).obj K k).len) →
        ∀ y : (Y.obj (op K)) _⦋0⦌, (ι.app (op K)).app _ y ≠
          homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _
            (longBoxAlg n ((initFunctor n).obj K)))) := by
  obtain ⟨ι, hι⟩ := h
  exact ⟨ι, hι, fun K hK y => app_ne_boxAlg_long_of_isAlgEmbedding hι K hK y⟩

/-! ### A model with several objects: a partial order and no tensor products -/

/-- A real example with several objects: with no tensor products, the nerve of a partial order
with discrete levels is the uple space of composite algebras of the nerve.  An algebra with no
multiplication is an element of the order, a chain of `m` maps of algebras is a chain of `m`
inequalities, and an equivalence of chains is an identity. -/
theorem isAlgUple_nerve_partialOrder {P : Type u} [PartialOrder P]
    (p : nerve P ⟶ NDelta.{u} 0) : IsAlgUple p (discreteSpace.obj (nerve P)) :=
  isAlgUple_discreteSpace_nerve p

/-- With no tensor products, an uple space is the uple space of composite algebras of the nerve
of a partial order exactly when it is isomorphic to the nerve with discrete levels. -/
theorem isAlgUple_nerve_partialOrder_iff {P : Type u} [PartialOrder P]
    (p : nerve P ⟶ NDelta.{u} 0) (Y : NUpleSimplicialSpace.{u} (0 + 1)) :
    IsAlgUple p Y ↔ Nonempty (Y ≅ discreteSpace.obj (nerve P)) :=
  ⟨fun h => isAlgUple_nonempty_iso p h (isAlgUple_nerve_partialOrder p),
    fun ⟨e⟩ => isAlgUple_of_iso p (isAlgUple_nerve_partialOrder p) e.symm⟩

/-- The paths of a level are the equivalences of chains, not all maps of chains: in the uple
space of composite algebras of the nerve of a partial order, with no tensor products, the two
ends of every path of every level are equal, since an equivalence between chains of
inequalities is an identity. -/
theorem δ_one_eq_δ_zero_of_isAlgUple_nerve {P : Type u} [PartialOrder P]
    (p : nerve P ⟶ NDelta.{u} 0) {Y : NUpleSimplicialSpace.{u} (0 + 1)} (h : IsAlgUple p Y)
    (K : Fin (0 + 1) → SimplexCategory) (e : (Y.obj (op K)) _⦋1⦌) :
    (Y.obj (op K)).δ 1 e = (Y.obj (op K)).δ 0 e := by
  obtain ⟨φ⟩ := (isAlgUple_nerve_partialOrder_iff p Y).1 h
  let ψ : Y.obj (op K) ⟶ discrete.obj ((nerve P).obj (op (K 0))) := φ.hom.app (op K)
  have hinj : Function.Injective (ψ.app (op ⦋0⦌)) := by
    have : IsIso ψ := inferInstanceAs (IsIso (φ.hom.app (op K)))
    exact ((isIso_iff_bijective (ψ.app (op ⦋0⦌))).1 inferInstance).1
  exact hinj ((discrete_app_map ψ (SimplexCategory.δ (1 : Fin 2)).op e).trans
    (discrete_app_map ψ (SimplexCategory.δ (0 : Fin 2)).op e).symm)

end AlgUpleSanity

end HigherCat
