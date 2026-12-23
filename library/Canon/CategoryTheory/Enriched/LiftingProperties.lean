import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.MorphismProperty.Factorization

universe w u u₁ v₁ u₂

open CategoryTheory Category Limits MonoidalCategory Opposite

namespace CategoryTheory

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [HasPullbacks V]
  {K : Type u₁} [Category.{v₁} K] [EnrichedOrdinaryCategory V K]

/-- The hom-object `Sq(j, f)` of commutative squares from `j : j₀ ⟶ j₁` to `f : f₀ ⟶ f₁`: the
pullback of `f_* : K(j₀, f₀) ⟶ K(j₀, f₁)` and `j^* : K(j₁, f₁) ⟶ K(j₀, f₁)` (`.pt`, with
projections `.fst`, `.snd`), together with the pullback-corner map
`(.π) : K(j₁, f₀) ⟶ Sq(j, f)` induced by `j^*` and `f_*`.
Original citation: Riehl, Categorical Homotopy Theory, §13.1.
See more: Jurka, An enriched small object argument over a cofibrantly generated base (v2),
arXiv:2401.05974, Definition 4.1.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Guillou–May, Enriched model categories and presheaf categories, arXiv:1110.3567, Definition
4.19, target of (4.20); Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-con-pullback-corner-map-m-i-p-on-hom-objects. -/
noncomputable abbrev eHomSq {j₀ j₁ f₀ f₁ : K} (j : j₀ ⟶ j₁) (f : f₀ ⟶ f₁) :
    (eHomFunctor V K).PullbackObjObj j f :=
  Functor.PullbackObjObj.ofHasPullback (eHomFunctor V K) j f

/-- The `V`-enriched lifting property `j ⧄_V f`: the pullback-corner map
`K(j₁, f₀) ⟶ Sq(j, f)` has a section in `V`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 13.3.1.
See more: Jurka, An enriched small object argument over a cofibrantly generated base (v2),
arXiv:2401.05974, Definitions 4.7, 5.1; Examples 5.2(7).
Catalogue: ht-def-enriched-lifting-property. -/
def HasEnrichedLiftingProperty {j₀ j₁ f₀ f₁ : K} (j : j₀ ⟶ j₁) (f : f₀ ⟶ f₁) : Prop :=
  IsSplitEpi (eHomSq V j f).π

namespace MorphismProperty

/-- The enriched left lifting class `⧄_V T`: maps with the `V`-enriched left lifting property
against every map of `T`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 13.3.1.
See more: Jurka, An enriched small object argument over a cofibrantly generated base (v2),
arXiv:2401.05974, Definitions 4.7, 5.1; Examples 5.2(7).
Catalogue: ht-def-enriched-lifting-property. -/
def enrichedLlp (T : MorphismProperty K) : MorphismProperty K := fun _ _ j ↦
  ∀ ⦃X Y : K⦄ (f : X ⟶ Y), T f → HasEnrichedLiftingProperty V j f

/-- The enriched right lifting class `T^{⧄_V}`: maps with the `V`-enriched right lifting
property against every map of `T`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 13.3.1.
See more: Jurka, An enriched small object argument over a cofibrantly generated base (v2),
arXiv:2401.05974, Definitions 4.7, 5.1; Examples 5.2(7).
Catalogue: ht-def-enriched-lifting-property. -/
def enrichedRlp (T : MorphismProperty K) : MorphismProperty K := fun _ _ f ↦
  ∀ ⦃A B : K⦄ (j : A ⟶ B), T j → HasEnrichedLiftingProperty V j f

/-- A `V`-enriched functorial factorization into `W₁` followed by `W₂`: a functorial
factorization `j = p_j ∘ i_j` through `Z j`, with `Z : K² → K` made a `V`-functor by maps
`Sq(j, f) ⟶ K(Z j, Z f)` that extend `Z` on points, respect composition, and make `i` and `p`
`V`-natural (a `V`-functor `K² → K³` that is a section of composition).
Original citation: Riehl, Categorical Homotopy Theory, Definition 13.4.1.
See more: Blumberg–Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Section 6.
Catalogue: ht-def-enriched-weak-factorization-system. -/
structure EnrichedFunctorialFactorizationData (W₁ W₂ : MorphismProperty K) extends
    FunctorialFactorizationData W₁ W₂ where
  /-- The action of `Z` on hom-objects. -/
  zMap (j f : Arrow K) : (eHomSq V j.hom f.hom).pt ⟶ (Z.obj j ⟶[V] Z.obj f)
  /-- On points, `zMap` is the underlying functor `Z`. -/
  zMap_point (j f : Arrow K) (φ : j ⟶ f) (s : 𝟙_ V ⟶ (eHomSq V j.hom f.hom).pt)
    (h₀ : s ≫ (eHomSq V j.hom f.hom).fst = eHomEquiv V φ.left)
    (h₁ : s ≫ (eHomSq V j.hom f.hom).snd = eHomEquiv V φ.right) :
    s ≫ zMap j f = eHomEquiv V (Z.map φ)
  /-- `zMap` respects the composition of `Sq`. -/
  zMap_comp (j f g : Arrow K)
    (c : (eHomSq V j.hom f.hom).pt ⊗ (eHomSq V f.hom g.hom).pt ⟶ (eHomSq V j.hom g.hom).pt)
    (hc₀ : c ≫ (eHomSq V j.hom g.hom).fst =
      ((eHomSq V j.hom f.hom).fst ⊗ₘ (eHomSq V f.hom g.hom).fst) ≫ eComp V _ _ _)
    (hc₁ : c ≫ (eHomSq V j.hom g.hom).snd =
      ((eHomSq V j.hom f.hom).snd ⊗ₘ (eHomSq V f.hom g.hom).snd) ≫ eComp V _ _ _) :
    (zMap j f ⊗ₘ zMap f g) ≫ eComp V _ _ _ = c ≫ zMap j g
  /-- `i : dom ⟹ Z` is `V`-natural. -/
  i_natural (j f : Arrow K) : zMap j f ≫ eHomWhiskerRight V (i.app j) (Z.obj f) =
    (eHomSq V j.hom f.hom).fst ≫ eHomWhiskerLeft V j.left (i.app f)
  /-- `p : Z ⟹ cod` is `V`-natural. -/
  p_natural (j f : Arrow K) : zMap j f ≫ eHomWhiskerLeft V (Z.obj j) (p.app f) =
    (eHomSq V j.hom f.hom).snd ≫ eHomWhiskerRight V (p.app j) f.right

/-- A `V`-enriched weak factorization system `(W₁, W₂)`: an enriched functorial factorization
into `W₁` followed by `W₂`, with `W₁ = ⧄_V W₂` and `W₂ = W₁^{⧄_V}`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 13.4.1.
See more: Blumberg–Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Section 6.
Catalogue: ht-def-enriched-weak-factorization-system. -/
structure EnrichedWeakFactorizationSystem (W₁ W₂ : MorphismProperty K) extends
    EnrichedFunctorialFactorizationData V W₁ W₂ where
  /-- The left class is the enriched left lifting class of the right class. -/
  llp_eq : W₂.enrichedLlp V = W₁
  /-- The right class is the enriched right lifting class of the left class. -/
  rlp_eq : W₁.enrichedRlp V = W₂

end MorphismProperty

end CategoryTheory

namespace ChainComplex

variable (R : Type u₂) [Ring R]

/-- The sphere chain complex `Sⁿ` of `R`-modules: `R` in degree `n`, zero elsewhere.
Original citation: Riehl, Categorical Homotopy Theory, p. 140.
See more: Barthel, May, Riehl, Six model structures for DG-modules over DGAs: model category theory in
homological action, arXiv:1310.1159, §1.1.
Original citation: May, Ponto, More Concise Algebraic Topology, §18.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159, §1.1.
Catalogue: ht-con-sphere-and-disk-chain-complexes. -/
noncomputable def sphere (n : ℤ) : ChainComplex (ModuleCat.{u₂} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u₂} R) (ComplexShape.down ℤ) n).obj (ModuleCat.of R R)

/-- The disk chain complex `Dⁿ` of `R`-modules: `R` in degrees `n` and `n - 1`, the
differential `Dⁿₙ ⟶ Dⁿₙ₋₁` the identity, zero elsewhere.
Original citation: Riehl, Categorical Homotopy Theory, p. 140.
See more: Barthel, May, Riehl, Six model structures for DG-modules over DGAs: model category theory in
homological action, arXiv:1310.1159, §1.1.
Original citation: May, Ponto, More Concise Algebraic Topology, §18.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159, §1.1.
Catalogue: ht-con-sphere-and-disk-chain-complexes. -/
noncomputable def disk (n : ℤ) : ChainComplex (ModuleCat.{u₂} R) ℤ :=
  HomologicalComplex.double (𝟙 (ModuleCat.of R R)) (c := ComplexShape.down ℤ)
    (i₀ := n) (i₁ := n - 1) (by simp)

end ChainComplex
