import Canon.AlgebraicGeometry.Perverse.Adic.FilteredImage
import Canon.AlgebraicGeometry.Perverse.Adic.Sheaf
import Canon.CategoryTheory.Triangulated.TStructure.Realization
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

universe w w₁ v₁ u₁ u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory

variable {C : ℕ → Type u₁} [∀ n, Category.{v₁} (C n)] (F : ∀ n, C (n + 1) ⥤ C n)

/-- An object of the 2-limit of the tower `F n : C (n + 1) ⥤ C n`: `Kₙ` with `F(K_{n+1}) ≅ Kₙ`.
See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
structure TowerPseudoLimit where
  /-- The level `Kₙ`. -/
  obj (n : ℕ) : C n
  /-- The transition isomorphism `F(K_{n+1}) ≅ Kₙ`. -/
  iso (n : ℕ) : (F n).obj (obj (n + 1)) ≅ obj n

namespace TowerPseudoLimit

variable {F}

/-- A morphism of the 2-limit: maps `Kₙ ⟶ Lₙ` compatible with the transition isomorphisms.
See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
@[ext]
structure Hom (K L : TowerPseudoLimit F) where
  /-- The component at level `n`. -/
  app (n : ℕ) : K.obj n ⟶ L.obj n
  /-- Compatibility with the transition isomorphisms. -/
  comm (n : ℕ) : (F n).map (app (n + 1)) ≫ (L.iso n).hom = (K.iso n).hom ≫ app n

attribute [reassoc] Hom.comm

/-- The 2-limit is a category (levelwise composition).
See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : Category (TowerPseudoLimit F) where
  Hom := Hom
  id K := Hom.mk (fun _ => 𝟙 _) fun _ => by
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  comp f g := Hom.mk (fun n => f.app n ≫ g.app n) fun n => by
    rw [Functor.map_comp, Category.assoc, g.comm, f.comm_assoc]
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- Components of the identity. See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
@[simp] lemma id_app (K : TowerPseudoLimit F) (n : ℕ) : (𝟙 K : K ⟶ K).app n = 𝟙 (K.obj n) := rfl

/-- Components of a composite. See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
@[simp] lemma comp_app {K L M : TowerPseudoLimit F} (f : K ⟶ L) (g : L ⟶ M) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl

section Preadditive

variable [∀ n, Preadditive (C n)] [∀ n, (F n).Additive] {K L : TowerPseudoLimit F}

/-- Levelwise zero. See more: Deligne, Weil II, §1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : Zero (K ⟶ L) :=
  ⟨Hom.mk (fun _ => 0) fun _ => by simp only [Functor.map_zero, zero_comp, comp_zero]⟩

/-- Levelwise sum. See more: Deligne, Weil II, §1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : Add (K ⟶ L) :=
  ⟨fun f g => Hom.mk (fun n => f.app n + g.app n) fun n => by
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, f.comm, g.comm]⟩

/-- Levelwise negation. See more: Deligne, Weil II, §1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : Neg (K ⟶ L) :=
  ⟨fun f => Hom.mk (fun n => -f.app n) fun n => by
    rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, f.comm]⟩

/-- Levelwise difference. See more: Deligne, Weil II, §1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : Sub (K ⟶ L) :=
  ⟨fun f g => Hom.mk (fun n => f.app n - g.app n) fun n => by
    rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, f.comm, g.comm]⟩

/-- Levelwise multiples. See more: Deligne, Weil II, §1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : SMul ℕ (K ⟶ L) :=
  ⟨fun k f => Hom.mk (fun n => k • f.app n) fun n => by
    rw [Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul, f.comm]⟩

/-- Levelwise integer multiples. See more: Deligne, Weil II, §1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : SMul ℤ (K ⟶ L) :=
  ⟨fun k f => Hom.mk (fun n => k • f.app n) fun n => by
    rw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, f.comm]⟩

/-- For additive transitions the 2-limit is preadditive, with the levelwise group structure
on `Hom(K, L) ⊆ ∏ₙ Hom(Kₙ, Lₙ)`. See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : Preadditive (TowerPseudoLimit F) where
  homGroup K L := Function.Injective.addCommGroup (fun f : K ⟶ L => f.app)
    (fun _ _ h => Hom.ext h) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := Hom.ext (funext fun _ => Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (funext fun _ => Preadditive.comp_add _ _ _ _ _ _)

variable (R : Type w₁) [Semiring R] [∀ n, Linear R (C n)] [∀ n, (F n).Linear R]

/-- Levelwise scalar multiplication. See more: Deligne, Weil II, §1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : SMul R (K ⟶ L) :=
  ⟨fun r f => Hom.mk (fun n => r • f.app n) fun n => by
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, f.comm]⟩

/-- For `R`-linear levels and transitions the 2-limit is `R`-linear (levelwise).
See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
instance : Linear R (TowerPseudoLimit F) where
  homModule K L := Function.Injective.module R
    (⟨⟨fun f : K ⟶ L => f.app, rfl⟩, fun _ _ => rfl⟩ : (K ⟶ L) →+ ∀ n, K.obj n ⟶ L.obj n)
    (fun _ _ h => Hom.ext h) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Hom.ext (funext fun _ => Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (funext fun _ => Linear.comp_smul _ _ _ _ _ _)

end Preadditive

end TowerPseudoLimit

end CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- `K ∈ D(X_et, Λ)` is bounded with étale constructible cohomology sheaves `Hⁱ(K)`.
See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
def etaleBoundedConstructible {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))] :
    ObjectProperty (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :=
  fun K => DerivedCategory.TStructure.t.bounded K ∧
    ∀ i : ℤ, IsEtaleConstructible ((DerivedCategory.homologyFunctor _ i).obj K)

variable {R : Type u} [CommRing R]

/-- The coefficient ring `R/I^{n+1}` of level `n`. See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
abbrev adicCoeff (I : Ideal R) (n : ℕ) : Type u := R ⧸ I ^ (n + 1)

/-- The reduction `R/I^{n+2} → R/I^{n+1}`. See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
def adicTransition (I : Ideal R) (n : ℕ) : adicCoeff I (n + 1) →+* adicCoeff I n :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ _))

variable (X : Scheme.{u}) (I : Ideal R)
  [∀ n, HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))]

/-- The reductions `- ⊗^L R/I^{n+1} : D(X, R/I^{n+2}) ⥤ D(X, R/I^{n+1})`, additive left derived
functors of extension of scalars along `adicTransition I n`.
See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
structure AdicDerivedReduction where
  /-- The functor `- ⊗^L R/I^{n+1}`. -/
  functor (n : ℕ) : DerivedCategory (Sheaf X.smallEtaleTopology
    (ModuleCat.{u} (adicCoeff I (n + 1)))) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))
  /-- Its comparison with the underived extension of scalars. -/
  counit (n : ℕ) : DerivedCategory.Q ⋙ functor n ⟶ (Sheaf.composeAndSheafify _
    (ModuleCat.extendScalars.{u, u, u} (adicTransition I n))).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  /-- The law: `functor n` is the left derived functor. -/
  isLeftDerivedFunctor (n : ℕ) :
    (functor n).IsLeftDerivedFunctor (counit n) (HomologicalComplex.quasiIso _ _)
  /-- The law: `functor n` is additive (the derived functor of an additive functor). -/
  additive (n : ℕ) : (functor n).Additive

namespace AdicDerivedReduction

attribute [instance] AdicDerivedReduction.additive

variable {X I} (ρ : AdicDerivedReduction X I)

/-- The 2-limit of the `D(X, R/I^{n+1})` along the reductions (`D⁻(X, R)` once levels are `D⁻`).
See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
abbrev Limit := TowerPseudoLimit
  (C := fun n => DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n))))
  ρ.functor

/-- `D^b_c(X, R)`: all levels in `D⁻`, and `K ⊗^L R/I` bounded with constructible cohomology.
See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
def boundedConstructibleObjects : ObjectProperty ρ.Limit := fun K =>
  (∀ n, DerivedCategory.TStructure.t.minus (K.obj n)) ∧ etaleBoundedConstructible (K.obj 0)

/-- `D^b_c(X, R)`, a full subcategory of the 2-limit. See more: Deligne, Weil II, §1.1.2, p. 148.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.
Catalogue: rt-con-bounded-constructible-derived-category. -/
abbrev BoundedConstructibleDerivedCategory := ρ.boundedConstructibleObjects.FullSubcategory

/-- `D^b_c(X, E)` (`R = 𝒪_E`): the preadditive `D^b_c(X, R)` localised at its `ℓ`-isogenies
(`MorphismProperty.isogenies`: `f ≫ g = ℓ^k • 𝟙`, `g ≫ f = ℓ^k • 𝟙`), i.e. `Hom ⊗_R E`.
See more: Deligne, Weil II, Variante (1.1.3), p. 150.
Catalogue: rt-con-category-d-b-c. -/
abbrev EBoundedConstructibleDerivedCategory (ℓ : ℕ) :=
  (MorphismProperty.isogenies ρ.BoundedConstructibleDerivedCategory ℓ).Localization

/-- The aisle `{K | K ⊗^L R/I ∈ D^{≤n}}` (for `R` a DVR: `Hⁱ(K) = 0` for `i > n`).
See more: Deligne, Weil II, §1.1.2 e), p. 149.
Catalogue: rt-con-truncation-functor. -/
def aisleLE (n : ℤ) : ObjectProperty ρ.BoundedConstructibleDerivedCategory :=
  fun K => DerivedCategory.TStructure.t.IsLE (K.obj.obj 0) n

/-- `τ≤n` (Deligne's `τ'≤n`): the coreflector onto `aisleLE n`, given that it exists.
See more: Deligne, Weil II, §1.1.2 e), p. 149.
Catalogue: rt-con-truncation-functor. -/
def truncLE (n : ℤ) [Coreflective (ρ.aisleLE n).ι] :
    ρ.BoundedConstructibleDerivedCategory ⥤ ρ.BoundedConstructibleDerivedCategory :=
  coreflector (ρ.aisleLE n).ι ⋙ (ρ.aisleLE n).ι

end AdicDerivedReduction

/-- An object of `D^b_c(X, Q̄_ℓ)`: a finite `E ⊂ Q̄_ℓ` and an object of `D^b_c(X, E)` (over
`𝒪_E`, ideal `ℓ𝒪_E`).
See more: Deligne, Weil II, Variante (1.1.3), p. 150.
Catalogue: rt-con-bounded-constructible-derived-category-adic-sheaves. -/
structure QlbarBoundedConstructibleComplex (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime]
    [∀ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) n, HasDerivedCategory.{w}
      (Sheaf X.smallEtaleTopology
        (ModuleCat.{0} (adicCoeff (Ideal.span {(ℓ : integralClosure ℤ_[ℓ] E)}) n)))]
    (ρ : ∀ E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]),
      AdicDerivedReduction X (Ideal.span {(ℓ : integralClosure ℤ_[ℓ] E)})) where
  /-- The field of definition `E ⊂ Q̄_ℓ`. -/
  field : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
  /-- `E` is a finite extension of `Q_ℓ`. -/
  finiteDimensional : FiniteDimensional ℚ_[ℓ] field
  /-- The object of `D^b_c(X, E)`. -/
  obj : AdicDerivedReduction.EBoundedConstructibleDerivedCategory (ρ field) ℓ

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.AdicDerivedReduction

variable {R : Type u} [CommRing R] (X : Scheme.{u}) (I : Ideal R)

/-- The filtered reductions `- ⊗^L R/I^{n+1} : DF(X, R/I^{n+2}) ⥤ DF(X, R/I^{n+1})`, left derived
functors of extension of scalars along `adicTransition I n`: the complex `K ⊗ R/I^{n+1}` is filtered
by the images of the `F^i K ⊗ R/I^{n+1}`.
See more: Deligne, Weil II, §1.1.2 d), p. 149.
Catalogue: rt-con-derived-category-filtered-complexes. -/
structure FilteredReduction where
  /-- The filtered reduction. -/
  functor (n : ℕ) : FilteredDerivedCategory (Sheaf X.smallEtaleTopology
    (ModuleCat.{u} (adicCoeff I (n + 1)))) ⥤
      FilteredDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))
  /-- Its comparison with the underived extension of scalars. -/
  counit (n : ℕ) : (CochainComplex.Filtered.quasiIso _).Q ⋙ functor n ⟶
    ComplementaryLemmas.filteredImage (Sheaf.composeAndSheafify _
      (ModuleCat.extendScalars.{u, u, u} (adicTransition I n))) ⋙
        (CochainComplex.Filtered.quasiIso _).Q
  /-- The law: `functor n` is the left derived functor. -/
  isLeftDerivedFunctor (n : ℕ) :
    (functor n).IsLeftDerivedFunctor (counit n) (CochainComplex.Filtered.quasiIso _)

variable {X I} [∀ n, HasDerivedCategory.{w}
  (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))] (φ : FilteredReduction X I)

/-- `DF^b_c(X, R)`: every `Gr^p` of every level in `D⁻`, every `Gr^p` of `K ⊗^L R/I` bounded
with constructible cohomology. See more: Deligne, Weil II, §1.1.2 d), p. 149.
Catalogue: rt-con-derived-category-filtered-complexes. -/
def FilteredReduction.boundedConstructibleObjects : ObjectProperty (TowerPseudoLimit
    (C := fun n => FilteredDerivedCategory
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))) φ.functor) := fun K =>
  (∀ n (p : ℤ), DerivedCategory.TStructure.t.minus ((FilteredDerivedCategory.gr p).obj (K.obj n)))
    ∧ ∀ p : ℤ, etaleBoundedConstructible ((FilteredDerivedCategory.gr p).obj (K.obj 0))

/-- `DF^b_c(X, R)`, a full subcategory of the 2-limit of the `DF(X, R/I^{n+1})`.
See more: Deligne, Weil II, §1.1.2 d), p. 149.
Catalogue: rt-con-derived-category-filtered-complexes. -/
abbrev FilteredReduction.BoundedConstructibleDerivedCategory :=
  φ.boundedConstructibleObjects.FullSubcategory

end AlgebraicGeometry.Scheme.AdicDerivedReduction
