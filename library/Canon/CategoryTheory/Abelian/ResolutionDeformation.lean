import Canon.CategoryTheory.Localization.Deformation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

universe v v' u u'

open CategoryTheory Limits HomotopicalAlgebra

namespace HomologicalComplex.quasiIsoHomotopical

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {ι : Type*} (c : ComplexShape ι)

/-- Complexes of shape `c` form a homotopical category whose weak equivalences are the
quasi-isomorphisms `HomologicalComplex.quasiIso C c` (every homology map is an isomorphism); the
2-of-6 property is inherited from isomorphisms degree by degree.

Original citation: Riehl, Categorical Homotopy Theory, §2.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.1.
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
scoped instance homotopicalCategory : HomotopicalCategory (HomologicalComplex C c) where
  weakEquivalences := quasiIso C c
  isMultiplicative := inferInstanceAs (quasiIso C c).IsMultiplicative
  twoOutOfSix := ⟨fun {_ _ _ _} f g h hfg hgh => by
    simp only [mem_quasiIso_iff, quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
      homologyMap_comp] at hfg hgh ⊢
    have key (i : ι) : IsIso (homologyMap f i) ∧ IsIso (homologyMap g i) ∧
        IsIso (homologyMap h i) := by
      have := hfg i
      have := hgh i
      have : IsSplitEpi (homologyMap g i) := IsSplitEpi.mk'
        ⟨inv (homologyMap f i ≫ homologyMap g i) ≫ homologyMap f i, by
          rw [Category.assoc, IsIso.inv_hom_id]⟩
      have : IsSplitMono (homologyMap g i) := IsSplitMono.mk'
        ⟨homologyMap h i ≫ inv (homologyMap g i ≫ homologyMap h i), by
          rw [← Category.assoc, IsIso.hom_inv_id]⟩
      have := isIso_of_mono_of_isSplitEpi (homologyMap g i)
      exact ⟨IsIso.of_isIso_comp_right _ (homologyMap g i),
        inferInstance, IsIso.of_isIso_comp_left (homologyMap g i) _⟩
    exact ⟨fun i => (key i).1, fun i => (key i).2.1, fun i => (key i).2.2,
      fun i => have := (key i).1; have := (key i).2.1; have := (key i).2.2; inferInstance⟩⟩

end HomologicalComplex.quasiIsoHomotopical

open scoped HomologicalComplex.quasiIsoHomotopical

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- A *functorial choice of projective resolutions* on `Ch_{≥0}(C)`: a left deformation
`(Q, q : Q ⟹ 1)` of the homotopical category of nonnegatively graded chain complexes whose weak
equivalences are the quasi-isomorphisms, every `Q K` being a complex of projectives, i.e. the
complexes of projectives form a subcategory of cofibrant objects `M_Q`
(`LeftDeformation.IsCofibrantObjects`).

Original citation: Riehl, Categorical Homotopy Theory, §2.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.1.
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
structure ProjectiveResolutionDeformation extends LeftDeformation (ChainComplex C ℕ) where
  /-- Each `Q K` is degreewise projective. -/
  projective (K : ChainComplex C ℕ) (n : ℕ) : Projective ((functor.obj K).X n)

/-- A *functorial choice of injective resolutions* on `Ch^{≥0}(C)`: a right deformation
`(R, r : 1 ⟹ R)` of the homotopical category of non-negatively graded cochain complexes with the
quasi-isomorphisms, every `R K` being a complex of injectives (the subcategory of fibrant
objects `M_R`, `RightDeformation.IsFibrantObjects`).

Original citation: Riehl, Categorical Homotopy Theory, §2.3.
See more: Stacks Project, Tag 014W; Shulman, Homotopy limits and colimits and enriched homotopy
theory, arXiv:math/0610194 (dual of the projective-resolution left deformation).
Catalogue: ht-con-taking-injective-resolutions-as-a-right-deformation-on-cocha. -/
structure InjectiveResolutionDeformation extends RightDeformation (CochainComplex C ℕ) where
  /-- Each `R K` is degreewise injective. -/
  injective (K : CochainComplex C ℕ) (n : ℕ) : Injective ((functor.obj K).X n)

end HomotopicalAlgebra

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The *classical left derived functor* `L_n F` of an additive functor `F : C ⥤ D`, computed
with a functorial choice of projective resolutions `P = (Q, q)`: the composite
`C --deg 0--> Ch_{≥0}(C) --Q--> Ch_{≥0}(C) --F_•--> Ch_{≥0}(D) --H_n--> D`, i.e. `A ↦ H_n(F(Q A))`
where `Q A` is the projective resolution of `A` placed in degree `0`. Riehl's functor is `n = 0`.

Original citation: Riehl, Categorical Homotopy Theory, §2.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.1.
Catalogue: ht-con-left-derived-functor-classical-homological-algebra-sense. -/
noncomputable def classicalLeftDerived (F : C ⥤ D) [F.Additive]
    (P : ProjectiveResolutionDeformation C) (n : ℕ) : C ⥤ D :=
  ChainComplex.single₀ C ⋙ P.functor ⋙ F.mapHomologicalComplex _ ⋙
    HomologicalComplex.homologyFunctor D _ n

end CategoryTheory.Functor

namespace ComplexShape

/-- The embedding of shapes `down ℕ ⟶ down ℤ`, `k ↦ p + k`: the degrees `≥ p` of a ℤ-graded
chain complex. Its image is closed under the source of the differential (`IsTruncLE`).

See more: Dugger, A Primer on Homotopy Colimits, Proposition 19.12.
See more: Lurie, Higher Algebra, Remark 1.2.3.4.
See more: Dugger, A Primer on Homotopy Colimits, §19.8, unnumbered.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
@[simps]
def embeddingDownIntGE (p : ℤ) : Embedding (down ℕ) (down ℤ) where
  f k := p + k
  injective_f _ _ h := by dsimp at h; omega
  rel {_ _} h := by simp only [down_Rel] at h ⊢; omega

/-- `embeddingDownIntGE p` reflects the differential relation, and its image is stable under
`prev`, so Mathlib's `truncLE` along it is defined.

See more: Dugger, A Primer on Homotopy Colimits, Proposition 19.12.
See more: Lurie, Higher Algebra, Remark 1.2.3.4.
See more: Dugger, A Primer on Homotopy Colimits, §19.8, unnumbered.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
instance isTruncLE_embeddingDownIntGE (p : ℤ) : (embeddingDownIntGE p).IsTruncLE where
  rel' _ _ h := by simp only [embeddingDownIntGE_f, down_Rel] at h ⊢; omega
  mem_prev {_ j} h := ⟨j + 1, by simp only [embeddingDownIntGE_f, down_Rel] at h ⊢; omega⟩

/-- The embedding of shapes `up ℕ ⟶ down ℤ`, `k ↦ p - k`: the degrees `≤ p` of a ℤ-graded
chain complex, read as a cochain complex. Its image is closed under the target of the
differential (`IsTruncGE`).

See more: Dugger, A Primer on Homotopy Colimits, Proposition 19.12.
See more: Lurie, Higher Algebra, Remark 1.2.3.4.
See more: Dugger, A Primer on Homotopy Colimits, §19.8, unnumbered.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
@[simps]
def embeddingDownIntLE (p : ℤ) : Embedding (up ℕ) (down ℤ) where
  f k := p - k
  injective_f _ _ h := by dsimp at h; omega
  rel {_ _} h := by simp only [up_Rel, down_Rel] at h ⊢; omega

/-- `embeddingDownIntLE p` reflects the differential relation, and its image is stable under
`next`, so Mathlib's `truncGE` along it is defined.

See more: Dugger, A Primer on Homotopy Colimits, Proposition 19.12.
See more: Lurie, Higher Algebra, Remark 1.2.3.4.
See more: Dugger, A Primer on Homotopy Colimits, §19.8, unnumbered.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
instance isTruncGE_embeddingDownIntLE (p : ℤ) : (embeddingDownIntLE p).IsTruncGE where
  rel' _ _ h := by simp only [embeddingDownIntLE_f, up_Rel, down_Rel] at h ⊢; omega
  mem_next {j _} h := ⟨j + 1, by simp only [embeddingDownIntLE_f, down_Rel] at h ⊢; omega⟩

end ComplexShape

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℤ) (n : ℤ)

/-- The *good truncation* `τ_{≥n} K` of a ℤ-graded chain complex: `⋯ → K_{n+1} → Z_n → 0 → ⋯`,
with the cycles `Z_n = ker(d : K_n → K_{n-1})` in degree `n` and zero below. It comes with the
monomorphism `HomologicalComplex.ιTruncLE` to `K` and is functorial through
`Embedding.truncLEFunctor`; `τ_{≥0}` is `n = 0`.

See more: Dugger, A Primer on Homotopy Colimits, Proposition 19.12.
See more: Lurie, Higher Algebra, Remark 1.2.3.4.
See more: Dugger, A Primer on Homotopy Colimits, §19.8, unnumbered.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
noncomputable abbrev truncGE : ChainComplex C ℤ :=
  HomologicalComplex.truncLE K (ComplexShape.embeddingDownIntGE n)

/-- The *good truncation* `τ_{≤n} K` of a ℤ-graded chain complex: `0 → K_n / B_n → K_{n-1} → ⋯`,
with `B_n = im(d : K_{n+1} → K_n)` in degree `n` and zero above. It comes with the epimorphism
`HomologicalComplex.πTruncGE` from `K` and is functorial through `Embedding.truncGEFunctor`;
`τ_{≤0}` is `n = 0`.

See more: Dugger, A Primer on Homotopy Colimits, Proposition 19.12.
See more: Lurie, Higher Algebra, Remark 1.2.3.4.
See more: Dugger, A Primer on Homotopy Colimits, §19.8, unnumbered.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
noncomputable abbrev truncLE : ChainComplex C ℤ :=
  HomologicalComplex.truncGE K (ComplexShape.embeddingDownIntLE n)

end ChainComplex
