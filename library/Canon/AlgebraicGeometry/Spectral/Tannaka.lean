import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace CoordinateFree.LSmashStructure.SAlgebra.ModInfinityCategory

open SSet

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} (𝓜 : R.ModInfinityCategory) (μ : 𝓜.carrier ⊗ 𝓜.carrier ⟶ 𝓜.carrier)

/-- A *stable `R`-linear ∞-category*: a presentable stable quasi-category `C` with an action
`⊗ : Mod_R × C → C` (`μ` the tensor product of `Mod_R`), unital and associative up to natural
equivalence — `R ⊗ - ≃ id` in `Fun(C, C)` and `(M ⊗_R N) ⊗ x ≃ M ⊗ (N ⊗ x)` in
`Fun(Mod_R × Mod_R × C, C)`, each functor the vertex `diagramVertex` of its map — and preserving
small colimits separately in each variable. Small means `max u v`-small, the universe of the
hom-sets of `R`-modules, strictly below the universe `max u (v + 1)` of the carrier when `u ≤ v`.
See more: Lurie, Elliptic Cohomology I, Notation 4.3.1.
Catalogue: ht-def-stable-r-linear-category. -/
structure StableLinearCategory where
  carrier : SSet
  isPresentable : SSet.IsPresentable.{max u v} carrier
  isStable : IsStableCategory carrier
  act : 𝓜.carrier ⊗ carrier ⟶ carrier
  act_unit : AreEquivalent (diagramVertex (lift (const 𝓜.unit) (𝟙 carrier) ≫ act))
    (diagramVertex (𝟙 carrier))
  act_assoc : AreEquivalent (diagramVertex ((μ ▷ carrier) ≫ act))
    (diagramVertex ((α_ _ _ carrier).hom ≫ (𝓜.carrier ◁ act) ≫ act))
  preservesSmallColimits_left (x : carrier _⦋0⦌) :
    PreservesSmallColimits.{max u v} (lift (𝟙 𝓜.carrier) (const x) ≫ act)
  preservesSmallColimits_right (M : 𝓜.carrier _⦋0⦌) :
    PreservesSmallColimits.{max u v} (lift (const M) (𝟙 carrier) ≫ act)

/-- A morphism of `LinCat^St_R`: a functor `F : C → D` preserving small colimits and `R`-linear,
`F ∘ ⊗ ≃ ⊗ ∘ (id × F)` naturally, in `Fun(Mod_R × C, D)` (higher coherences not recorded).
See more: Lurie, Elliptic Cohomology I, Notation 4.3.1.
Catalogue: ht-not-lincat-st-r-the-category-of-stable-r-linear-categories. -/
@[ext]
structure LinearFunctor (C D : StableLinearCategory 𝓜 μ) where
  toFun : C.carrier ⟶ D.carrier
  preservesSmallColimits : PreservesSmallColimits.{max u v} toFun
  linear : AreEquivalent (diagramVertex (C.act ≫ toFun))
    (diagramVertex ((𝓜.carrier ◁ toFun) ≫ D.act))

/-- `LinCat^St_R = Mod_{Mod_R}(Pr^L)`: stable `R`-linear ∞-categories and colimit-preserving
`R`-linear functors, composed as maps of simplicial sets (the linearity of `F ≫ G` is that of `F`
whiskered by `G`, then that of `G` whiskered by `Mod_R × F`).
See more: Lurie, Elliptic Cohomology I, Notation 4.3.1.
Catalogue: ht-not-lincat-st-r-the-category-of-stable-r-linear-categories. -/
instance StableLinearCategory.category : Category (StableLinearCategory 𝓜 μ) where
  Hom := LinearFunctor 𝓜 μ
  id C := ⟨𝟙 _, PrL.morphisms.{max u v}.id_mem ⟨C.carrier, C.isPresentable⟩, by
    rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact ⟨Iso.refl _⟩⟩
  comp {C D E} F G := ⟨F.toFun ≫ G.toFun, PrL.morphisms.{max u v}.comp_mem
      (X := ⟨C.carrier, C.isPresentable⟩) (Y := ⟨D.carrier, D.isPresentable⟩)
      (Z := ⟨E.carrier, E.isPresentable⟩) (ObjectProperty.homMk F.toFun)
      (ObjectProperty.homMk G.toFun) F.preservesSmallColimits G.preservesSmallColimits, by
    have h₁ := (Truncated.mapHomotopyCategory ((truncation 2).map
      ((ihom (𝓜.carrier ⊗ C.carrier)).map G.toFun))).mapIso F.linear.some
    have h₂ := (Truncated.mapHomotopyCategory ((truncation 2).map
      ((pre (𝓜.carrier ◁ F.toFun)).app E.carrier))).mapIso G.linear.some
    have hm (p : 𝓜.carrier ⊗ C.carrier ⟶ D.carrier) :
        ((ihom (𝓜.carrier ⊗ C.carrier)).map G.toFun).app _ (diagramVertex p) =
          diagramVertex (p ≫ G.toFun) := by
      simp only [diagramVertex, ← yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
    have hp (p : 𝓜.carrier ⊗ D.carrier ⟶ E.carrier) :
        ((pre (𝓜.carrier ◁ F.toFun)).app E.carrier).app _ (diagramVertex p) =
          diagramVertex ((𝓜.carrier ◁ F.toFun) ≫ p) := by
      simp only [diagramVertex]
      rw [← yonedaEquiv_comp, curry_pre_app, whiskerRight_fst_assoc]
    have hk {x y : ((ihom (𝓜.carrier ⊗ C.carrier)).obj E.carrier) _⦋0⦌} (h : x = y) :
        Truncated.HomotopyCategory.mk
          (V := (truncation 2).obj ((ihom (𝓜.carrier ⊗ C.carrier)).obj E.carrier)) x =
          Truncated.HomotopyCategory.mk y := h ▸ rfl
    refine ⟨eqToIso ?_ ≪≫ h₁ ≪≫ eqToIso ?_ ≪≫ h₂ ≪≫ eqToIso ?_⟩
    · exact hk ((congrArg diagramVertex (Category.assoc _ _ _).symm).trans
        (hm (C.act ≫ F.toFun)).symm)
    · exact hk ((hm ((𝓜.carrier ◁ F.toFun) ≫ D.act)).trans
        ((congrArg diagramVertex (Category.assoc _ _ _)).trans (hp (D.act ≫ G.toFun)).symm))
    · exact hk ((hp ((𝓜.carrier ◁ G.toFun) ≫ E.act)).trans (congrArg diagramVertex
        (by rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp])))⟩
  id_comp F := LinearFunctor.ext (Category.id_comp F.toFun)
  comp_id F := LinearFunctor.ext (Category.comp_id F.toFun)
  assoc F G H := LinearFunctor.ext (Category.assoc F.toFun G.toFun H.toFun)

/-- `C` is *compactly generated*: a small set of compact (`ℵ₀`-compact) objects of which every
object is the colimit of a small `ℵ₀`-filtered diagram.
See more: Lurie, Elliptic Cohomology I, Warning 4.3.2.
Catalogue: ht-con-locally-small-replacement-e-for-lincat-st-r. -/
def StableLinearCategory.IsCompactlyGenerated (C : StableLinearCategory 𝓜 μ) : Prop :=
  ∃ S : Set (C.carrier _⦋0⦌), Small.{max u v} S ∧
    (∀ s ∈ S, IsCardinalCompact.{max u v} Cardinal.aleph0 s) ∧
    ∀ x : C.carrier _⦋0⦌, ∃ (K : SSet) (_ : ∀ n, Small.{max u v} (K.obj n)) (p : K ⟶ C.carrier)
      (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{max u v} Cardinal.aleph0 K ∧
        (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ IsColimitCocone c ∧ coconeApex c = x

/-- The morphisms of `E`: `R`-linear functors of compactly generated categories preserving
compact objects.
See more: Lurie, Elliptic Cohomology I, Warning 4.3.2.
Catalogue: ht-con-locally-small-replacement-e-for-lincat-st-r. -/
def compactPreserving : MorphismProperty (ObjectProperty.FullSubcategory
    (StableLinearCategory.IsCompactlyGenerated 𝓜 μ)) := fun _ _ F =>
  ∀ x, IsCardinalCompact.{max u v} Cardinal.aleph0 x →
    IsCardinalCompact.{max u v} Cardinal.aleph0 (F.hom.toFun.app _ x)

section Plumbing

/-- Identities and composites preserve compact objects, so `compactPreserving` is multiplicative.
See more: Lurie, Elliptic Cohomology I, Warning 4.3.2.
Catalogue: ht-con-locally-small-replacement-e-for-lincat-st-r. -/
instance compactPreserving.isMultiplicative : (compactPreserving 𝓜 μ).IsMultiplicative where
  id_mem _ _ h := h
  comp_mem _ _ hF hG x h := hG _ (hF x h)

end Plumbing

/-- `E ⊆ LinCat^St_R`, the locally small replacement: compactly generated stable `R`-linear
∞-categories and `R`-linear functors preserving compact objects.
See more: Lurie, Elliptic Cohomology I, Warning 4.3.2.
Catalogue: ht-con-locally-small-replacement-e-for-lincat-st-r. -/
abbrev CompactlyGeneratedLinCat := WideSubcategory (compactPreserving 𝓜 μ)

end CoordinateFree.LSmashStructure.SAlgebra.ModInfinityCategory

namespace SSet

/-- `Ŝ`, the ∞-category of not necessarily small spaces (with `u` the universe of small sets):
the Kan complexes of the enlarged universe `u + 1`.
See more: Lurie, Elliptic Cohomology I, §4.3, unnumbered (introduced within Construction 4.3.9).
Catalogue: ht-not-the-category-of-not-necessarily-small-spaces. -/
abbrev LargeSpaces : Type (u + 2) := ObjectProperty.FullSubcategory (KanComplex : SSet.{u + 1} → _)

/-- A functor `Q → Ŝ`, unstraightened as `π : T ⟶ Q`, takes values in `S ⊆ Ŝ`: each fibre is
weakly equivalent to a simplicial set with `u`-small levels.
See more: Lurie, Elliptic Cohomology I, §4.3, unnumbered (introduced within Construction 4.3.9).
Catalogue: ht-not-the-category-of-not-necessarily-small-spaces. -/
def IsSmallValued {Q T : SSet.{u + 1}} (π : T ⟶ Q) : Prop :=
  ∀ q : Q _⦋0⦌, ∃ (Y : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Y.obj n)) (f : Y ⟶ fiber π q),
    IsWeakEquivalence f

variable {E : SSet.{u + 1}}
  (r : E ⟶ nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⊗ nerve (AsSmall.{u + 1} FinBasedSet.Skel)ᵒᵖ)
  (e : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a})

/-- Cartier duality without smallness: for `C` in the enlarged universe and `X ∈ Fun(CAlg(C), CMon)`
— `CMon`-valued (a Segal left fibration) with essentially small values — the Cartier dual
`D(X) : CAlg(C) → CMon(Ŝ)`, universal among `CMon(Ŝ)`-valued tests.
See more: Lurie, Elliptic Cohomology I, Variant 3.7.2.
Catalogue: ht-con-cartier-duality-without-an-essential-smallness-assumption. -/
structure LargeCartierDual {T : SSet.{u + 1}}
    (X : T ⟶ commAlgebras r ⊗ nerve (AsSmall FinBasedSet.Skel)) extends CartierDual r e X where
  isCMonValued_source : IsCMonValued X
  isSmallValued_source : IsSmallValued X

/-- `Spec*(A) : CAlg(LinCat^St_R) → Ŝ`, `B ↦ Map(A, B)`: `Spec_C(A)` for `C = LinCat^St_R` presented
by `r` in the enlarged universe (for a bialgebra `A`, `CMon(Ŝ)`-valued: `BialgebraObject.SpecLift`).
See more: Lurie, Elliptic Cohomology I, Construction 4.3.9.
Catalogue: ht-con-spectrum-of-a-symmetric-monoidal-category-spec. -/
abbrev specStar (A : (commAlgebras r) _⦋0⦌) : underSpace (commAlgebras r) A ⟶ commAlgebras r :=
  spec r A

/-- `GL*₁ : CAlg(LinCat^St_R) → CMon(Ŝ)`: Construction 3.9.4 for `C = LinCat^St_R` (unit algebra
`e = Mod_R`), `A ↦` the invertible objects of `A`.
See more: Lurie, Elliptic Cohomology I, Construction 4.3.11.
Catalogue: ht-con-the-functor-of-invertible-objects-gl-1. -/
abbrev linearUnits :
    (unitsTotal r e : SSet.{u + 1}) ⟶ commAlgebras r ⊗ nerve (AsSmall.{u + 1} FinBasedSet.Skel) :=
  units r e

end SSet
