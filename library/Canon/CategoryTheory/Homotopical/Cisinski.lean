import Canon.Lemmas.ComplementaryLemmas.CylinderEnds
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

universe v u

open CategoryTheory

namespace ComplementaryLemmas

open Limits

variable {C : Type u} [Category.{v} C] [HasColimits C] {I : C ⥤ C}

/-- The map `I ⊗ K ∪ {ε} ⊗ L ⟶ I ⊗ L` of a map `j : K ⟶ L`, for a functor `X ↦ I ⊗ X` with an end
`∂ : X ⟶ I ⊗ X`. Its source is the pushout of `I ⊗ K` and `L` along `K`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.69; Cisinski (2019), Higher Categories and Homotopical Algebra, p.70.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
4.4.6(i); Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879 -/
noncomputable def endUnion (i : 𝟭 C ⟶ I) {K L : C} (j : K ⟶ L) :
    pushout (i.app K) j ⟶ I.obj L :=
  pushout.desc (I.map j) (i.app L) (i.naturality j).symm

/-- The map `I ⊗ K ∪ ∂I ⊗ L ⟶ I ⊗ L` of a map `j : K ⟶ L`, for a functor `X ↦ I ⊗ X` with two ends
`∂₀, ∂₁ : X ⟶ I ⊗ X`. Here `∂I ⊗ L` is the coproduct of two copies of `L`, and the source of the map
is the pushout of `I ⊗ K` and `∂I ⊗ L` along `∂I ⊗ K`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.69; Cisinski (2019), Higher Categories and Homotopical Algebra, p.70.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
4.4.6(i); Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879 -/
noncomputable def boundaryUnion (i₀ i₁ : 𝟭 C ⟶ I) {K L : C} (j : K ⟶ L) :
    pushout (coprod.desc (i₀.app K) (i₁.app K) : K ⨿ K ⟶ I.obj K) (coprod.map j j) ⟶ I.obj L :=
  pushout.desc (I.map j) (coprod.desc (i₀.app L) (i₁.app L)) (by
    rw [coprod.desc_comp, coprod.map_desc]
    exact congrArg₂ coprod.desc (i₀.naturality j).symm (i₁.naturality j).symm)

/-- `An` is a *class of `I`-anodyne extensions*, for a functor `X ↦ I ⊗ X` with ends `∂₀, ∂₁`: it is
the class `l(r(Λ))` of a small set `Λ` of monomorphisms (An0), for each monomorphism `K ⟶ L` it
contains the maps `I ⊗ K ∪ {ε} ⊗ L ⟶ I ⊗ L` (An1), and for each `K ⟶ L` in `An` it contains the map
`I ⊗ K ∪ ∂I ⊗ L ⟶ I ⊗ L` (An2).

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.69; Cisinski (2019), Higher Categories and Homotopical Algebra, p.70.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
4.4.6(i); Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879 -/
class IsAnodyneClass (i₀ i₁ : 𝟭 C ⟶ I) (An : MorphismProperty C) : Prop where
  /-- An0: a small set of monomorphisms generates `An`. -/
  exists_generators (i₀ i₁) : ∃ Λ : MorphismProperty C, MorphismProperty.IsSmall.{v} Λ ∧
    Λ ≤ MorphismProperty.monomorphisms C ∧ Λ.rlp.llp = An
  /-- An1 at the end `∂₀`. -/
  endUnion₀ {K L : C} (j : K ⟶ L) : Mono j → An (endUnion i₀ j)
  /-- An1 at the end `∂₁`. -/
  endUnion₁ {K L : C} (j : K ⟶ L) : Mono j → An (endUnion i₁ j)
  /-- An2. -/
  boundaryUnion {K L : C} (j : K ⟶ L) : An j → An (boundaryUnion i₀ i₁ j)

end ComplementaryLemmas

namespace CategoryTheory

open Limits ComplementaryLemmas

/-- A *homotopical structure* `(I, An)` on `C`: an exact cylinder `I` with a class `An` of
`I`-anodyne extensions.

An exact cylinder is a functor `X ↦ I ⊗ X` with ends `∂₀, ∂₁ : X ⟶ I ⊗ X`, which are together a
monomorphism `X ⨿ X ⟶ I ⊗ X`, and a projection `σ : I ⊗ X ⟶ X` that both ends split. It preserves
small colimits and monomorphisms (DH1), and for a monomorphism `K ⟶ L` the part of `I ⊗ K` in an end
of `I ⊗ L` is the end of `I ⊗ K` (DH2).

A standard treatment takes for `C` the presheaves of sets on a small category. Here `C` is any category with
small colimits. For presheaves the fields `disjoint`, `anodyne_le` and `llp_rlp` follow from the
others.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.70; Cisinski (2019), Higher Categories and Homotopical Algebra, p.68.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), Definitions 4.4.3(iii),
4.4.6(ii); Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definition 2.7
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), Definitions 4.4.6(ii),
4.5.1, 4.5.4(iv); Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definition
2.9.
Catalogue: ht-def-weak-equivalence. -/
structure HomotopicalStructure (C : Type u) [Category.{v} C] where
  /-- `C` has small colimits. -/
  [hasColimits : HasColimits C]
  /-- The cylinder functor `X ↦ I ⊗ X`. -/
  cyl : C ⥤ C
  /-- The end `∂₀ : X ⟶ I ⊗ X`. -/
  ι₀ : 𝟭 C ⟶ cyl
  /-- The end `∂₁ : X ⟶ I ⊗ X`. -/
  ι₁ : 𝟭 C ⟶ cyl
  /-- The projection `σ : I ⊗ X ⟶ X`. -/
  σ : cyl ⟶ 𝟭 C
  /-- `σ ∂₀ = 1`. -/
  ι₀_σ : ι₀ ≫ σ = 𝟙 _
  /-- `σ ∂₁ = 1`. -/
  ι₁_σ : ι₁ ≫ σ = 𝟙 _
  /-- DH1: `I ⊗ −` preserves small colimits. -/
  preservesColimits : PreservesColimits cyl := by infer_instance
  /-- DH1: `I ⊗ −` preserves monomorphisms. -/
  map_mono : ∀ {K L : C} (j : K ⟶ L), Mono j → Mono (cyl.map j)
  /-- DH2 for `∂₀`. -/
  isPullback₀ : ∀ {K L : C} (j : K ⟶ L), Mono j →
    IsPullback j (ι₀.app K) (ι₀.app L) (cyl.map j) :=
      fun j hj => isPullback_of_section ι₀_σ j hj (map_mono j hj)
  /-- DH2 for `∂₁`. -/
  isPullback₁ : ∀ {K L : C} (j : K ⟶ L), Mono j →
    IsPullback j (ι₁.app K) (ι₁.app L) (cyl.map j) :=
      fun j hj => isPullback_of_section ι₁_σ j hj (map_mono j hj)
  /-- The ends are together a monomorphism `X ⨿ X ⟶ I ⊗ X`. -/
  mono_ends : ∀ X : C, Mono (coprod.desc (ι₀.app X) (ι₁.app X)) := by infer_instance
  /-- The ends are disjoint: an object that maps to both has at most one map to each object. -/
  disjoint : ∀ {X Z : C} (a b : Z ⟶ X), a ≫ ι₀.app X = b ≫ ι₁.app X →
    ∀ {W : C} (g g' : Z ⟶ W), g = g'
  /-- The class `An` of anodyne extensions. -/
  anodyne : MorphismProperty C
  /-- Anodyne extensions are monomorphisms. -/
  anodyne_le : anodyne ≤ MorphismProperty.monomorphisms C
  /-- `An` is saturated: `An = l(r(An))`. -/
  llp_rlp : anodyne.rlp.llp = anodyne
  /-- `An` is a class of `I`-anodyne extensions. -/
  isAnodyneClass : IsAnodyneClass ι₀ ι₁ anodyne := by infer_instance

namespace HomotopicalStructure

variable {C : Type u} [Category.{v} C] (H : HomotopicalStructure C)

/-- An elementary `I`-homotopy from `f` to `g`: `h : I ⊗ K ⟶ X` with `h ∂₀ = f`, `h ∂₁ = g`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.4.6(ii), 4.5.1, 4.5.4(iv); Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 2.7.
Catalogue: ht-def-weak-equivalence. -/
def ElementaryHomotopic {K X : C} (f g : K ⟶ X) : Prop :=
  ∃ h : H.cyl.obj K ⟶ X, H.ι₀.app K ≫ h = f ∧ H.ι₁.app K ≫ h = g

/-- `[K, X]`: `K ⟶ X` modulo the equivalence relation generated by elementary `I`-homotopy.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.4.6(ii), 4.5.1, 4.5.4(iv); Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 2.7.
Catalogue: ht-def-weak-equivalence. -/
def HomotopyClasses (K X : C) : Type v := Quot (H.ElementaryHomotopic (K := K) (X := X))

/-- `f^* : [Y, W] → [X, W]`, `[g] ↦ [g ∘ f]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.4.6(ii), 4.5.1, 4.5.4(iv); Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 2.7.
Catalogue: ht-def-weak-equivalence. -/
def precomp {X Y : C} (f : X ⟶ Y) (W : C) : H.HomotopyClasses Y W → H.HomotopyClasses X W :=
  Quot.lift (fun g => Quot.mk _ (f ≫ g)) fun _ _ ⟨h, h₀, h₁⟩ => Quot.sound
    ⟨H.cyl.map f ≫ h, (H.ι₀.naturality_assoc f h).symm.trans (by rw [h₀]; rfl),
      (H.ι₁.naturality_assoc f h).symm.trans (by rw [h₁]; rfl)⟩

/-- `W` is fibrant: `W → 1` has the right lifting property against `An` (every map from the source
of an anodyne extension extends along it).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.4.6(ii), 4.5.1, 4.5.4(iv); Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 2.7.
Catalogue: ht-def-weak-equivalence. -/
def IsFibrant (W : C) : Prop :=
  ∀ ⦃K L : C⦄ (j : K ⟶ L), H.anodyne j → ∀ x : K ⟶ W, ∃ y : L ⟶ W, j ≫ y = x

/-- `f` is a weak equivalence: `f^* : [Y, W] → [X, W]` is bijective for every fibrant `W`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.4.6(ii), 4.5.1, 4.5.4(iv); Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 2.7.
Catalogue: ht-def-weak-equivalence. -/
def IsWeakEquivalence {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ W : C, H.IsFibrant W → Function.Bijective (H.precomp f W)

end HomotopicalStructure

namespace HomotopicalStructure

variable {C : Type u} [Category.{v} C] (H : HomotopicalStructure C)

/-- `f^* [g] = [f ≫ g]`: precomposition on homotopy classes computed on a representative.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.4.6(ii), 4.5.1, 4.5.4(iv); Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 2.7.
Catalogue: ht-def-weak-equivalence. -/
@[simp]
lemma precomp_mk {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    H.precomp f W (Quot.mk _ g) = Quot.mk _ (f ≫ g) :=
  rfl

end HomotopicalStructure

end CategoryTheory
