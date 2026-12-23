import Canon.CategoryTheory.Sites.SGA4

namespace CategoryTheory

open Limits

/-- AUXILIARY: a family `(U_i → U)_{i ∈ I}` of morphisms with target `U`, the index set `I`
being part of the data: an index type `ι` in the universe `w`, the members `obj i` and the
arrows `map i : obj i ⟶ U`. Two indices may carry the same arrow. -/
structure CoveringFamily.{w, v, u} {C : Type u} [Category.{v} C] (U : C) where
  /-- The index set `I` of the family. -/
  ι : Type w
  /-- The member `U_i` of the family at the index `i`. -/
  obj : ι → C
  /-- The arrow `U_i → U` of the family at the index `i`. -/
  map : ∀ i, obj i ⟶ U

/-- A Grothendieck topology in the sense of covering families on a category `C`, the coverings
of each object `U` being a set `T U` of indexed families `(U_i → U)_{i ∈ I}`:
(a) for every covering `(U_i → U)_{i ∈ I}` and every `g : V → U` the fibre products
`U_i ×_U V` exist, and every family `(W_i → V)_{i ∈ I}`, with the same index set, in which each
`W_i → V` is a base change of `U_i → U` along `g` is a covering of `V`: every choice of fibre
products; (b) if `(U_i → U)_{i ∈ I}` is a covering and `(V_ij → U_i)_{j ∈ J_i}` is a covering
of `U_i` for each `i ∈ I`, the composite family `(V_ij → U)`, indexed by the pairs `(i, j)`, is
a covering; (c) the identity of `U`, indexed by any one-element type, is a covering of `U`.
The category need
not have all pullbacks. Membership in `T` may depend on the index set, so a system of finite
families (Milne's finite surjective families) is one. A precoverage satisfying
`Precoverage.IsPretopology` is the arrow-set case.
Original citation: Milne, Lectures on Étale Cohomology, §5.
See more: Stacks Project, Tag 00VH; Vistoli, Notes on Grothendieck topologies, fibered categories and
descent theory, arXiv:math/0412512, Definition 2.24.
Original citation: Poonen, Rational Points on Varieties, §6.2.
See more: Stacks Project, Tag 00VH; Ducros, Étale cohomology of schemes and analytic spaces,
arXiv:1101.0683.
Original citation: Schommer-Pries, The classification of two-dimensional extended topological field theories.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Appendix B,
Definition B.1.
Catalogue: nt-def-grothendieck-topology. -/
structure IsFamilyPretopology.{w, v, u} {C : Type u} [Category.{v} C]
    (T : ∀ U : C, Set (CoveringFamily.{w} U)) : Prop where
  /-- Axiom (a), existence: a covering family has fibre products along every morphism. -/
  hasPullback : ∀ ⦃U V : C⦄ (𝒰 : CoveringFamily.{w} U), 𝒰 ∈ T U → ∀ (g : V ⟶ U) (i : 𝒰.ι),
    HasPullback (𝒰.map i) g
  /-- Axiom (a), stability: a base change of a covering along any morphism, with the same index
  set and any choice of fibre products, is a covering. -/
  pullback_mem : ∀ ⦃U V : C⦄ (𝒰 : CoveringFamily.{w} U), 𝒰 ∈ T U → ∀ (g : V ⟶ U)
    (W : 𝒰.ι → C) (p : ∀ i, W i ⟶ V),
    (∀ i, ∃ q : W i ⟶ 𝒰.obj i, IsPullback (p i) q g (𝒰.map i)) →
      (⟨𝒰.ι, W, p⟩ : CoveringFamily.{w} V) ∈ T V
  /-- Axiom (b): the composite of a covering and a covering of each of its members, indexed by
  the pairs of indices, is a covering. -/
  comp_mem : ∀ ⦃U : C⦄ (𝒰 : CoveringFamily.{w} U), 𝒰 ∈ T U →
    ∀ 𝒱 : ∀ i, CoveringFamily.{w} (𝒰.obj i), (∀ i, 𝒱 i ∈ T (𝒰.obj i)) →
      (⟨Σ i, (𝒱 i).ι, fun p => (𝒱 p.1).obj p.2, fun p => (𝒱 p.1).map p.2 ≫ 𝒰.map p.1⟩ :
        CoveringFamily.{w} U) ∈ T U
  /-- Axiom (c): the identity of each object, indexed by any one-element type, is a covering of
  it. -/
  id_mem : ∀ U (ι : Type w) [Unique ι],
    (⟨ι, fun _ => U, fun _ => 𝟙 U⟩ : CoveringFamily.{w} U) ∈ T U

namespace Precoverage

/-- A precoverage `K` satisfies Milne's axioms (a)–(c) on presieves iff the system of the indexed
families whose presieve of arrows lies in `K` satisfies them on indexed families, the index sets
lying in the universe `max u v` of Mathlib's axioms for precoverages. -/
theorem isPretopology_iff_isFamilyPretopology.{v, u} {C : Type u} [Category.{v} C]
    (K : Precoverage C) :
    K.IsPretopology ↔ IsFamilyPretopology
      (fun U => {𝒰 : CoveringFamily.{max u v} U | Presieve.ofArrows 𝒰.obj 𝒰.map ∈ K U}) := by
  constructor
  · intro hK
    have := hK.hasPullbacks
    have := hK.isStableUnderBaseChange
    have := hK.isStableUnderComposition
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro U V 𝒰 h𝒰 g i
      have := K.hasPullbacks_of_mem g h𝒰
      exact Presieve.hasPullback g (Presieve.ofArrows.mk i)
    · intro U V 𝒰 h𝒰 g W p hp
      choose q hq using hp
      exact mem_coverings_of_isPullback 𝒰.map h𝒰 g p q hq
    · intro U 𝒰 h𝒰 𝒱 h𝒱
      exact comp_mem_coverings (σ := fun i => (𝒱 i).ι) (Y := fun i j => (𝒱 i).obj j) 𝒰.map h𝒰
        (fun i j => (𝒱 i).map j) h𝒱
    · intro U ι _
      change Presieve.ofArrows (fun _ : ι => U) (fun _ => 𝟙 U) ∈ K U
      rw [Presieve.ofArrows_of_unique]
      exact hK.singleton_mem_of_isIso (𝟙 U)
  · intro hT
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ?_⟩
    · intro X Y R f hR
      obtain ⟨ι, Z, g, rfl⟩ := R.exists_eq_ofArrows
      refine ⟨?_⟩
      rintro _ _ ⟨i⟩
      exact hT.hasPullback ⟨ι, Z, g⟩ hR f i
    · intro ι S X f hR Y g P p₁ p₂ h
      exact hT.pullback_mem ⟨ι, X, f⟩ hR g P p₁ fun i => ⟨p₂ i, h i⟩
    · intro ι S X f hf σ Y g hg
      exact hT.comp_mem ⟨ι, X, f⟩ hf (fun i => ⟨σ i, Y i, g i⟩) hg
    · intro X Y f _
      have h := hT.pullback_mem ⟨PUnit, fun _ => X, fun _ => 𝟙 X⟩ (hT.id_mem X PUnit) (𝟙 X)
        (fun _ => Y) (fun _ => f) fun _ => ⟨f, IsPullback.of_horiz_isIso ⟨rfl⟩⟩
      change Presieve.ofArrows (fun _ : PUnit => Y) (fun _ => f) ∈ K X at h
      rwa [Presieve.ofArrows_pUnit] at h

end Precoverage

end CategoryTheory
