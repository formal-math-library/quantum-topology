import Canon.AlgebraicTopology.Quasicategory.InnerFibration
import Canon.CategoryTheory.Comma.Final
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Monoidal.PushoutProduct

/-!
# The Joyal model structure

Inverting the edge of the standard `1`-simplex freely gives an interval `J`.  The inner horn
inclusions and the cylinders on `J` generate the categorical anodyne extensions, homotopy by way of
`J` gives the weak categorical equivalences, and these with the monomorphisms are the classes of
the Joyal model structure.

## Main definitions

* `SSet.freeInversion f`: a simplicial set with an edge `f` freely inverted.
* `SSet.categoricalAnodyneExtensions`: the categorical anodyne extensions.
* `SSet.functorCore A X`: functors and their objectwise invertible transformations.
* `SSet.invertingFunctors B X`: the maps that send every edge to an invertible edge.
* `SSet.modelCategoryJoyal.weakCategoricalEquivalences`: the weak equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial MonoidalClosed

namespace SSet

/-- A *left inverse* of `f : x ⟶ y`: an edge `g : y ⟶ x` and a 2-simplex `(f, g, 1_x)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.3.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
2.5.4(iii); §2.5.13.
Catalogue: ht-def-left-inverse-of-a-morphism. -/
structure Edge.LeftInvStruct {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) where
  /-- The left inverse `g : y ⟶ x`. -/
  inv : Edge y x
  /-- The 2-simplex with edges `f`, `g` and `1_x`. -/
  homInvId : Edge.CompStruct f inv (Edge.id x)

/-- `Δ²` with its edge `02` collapsed to a point, `Δ¹[gf = 1]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.3.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
2.5.4(iii); §2.5.13.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
noncomputable def collapsedTriangle : SSet.{u} :=
  pushout (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) (stdSimplex.isTerminalObj₀.from Δ[1])

/-- The generating 2-simplex of `collapsedTriangle`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.3.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
2.5.4(iii); §2.5.13.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
noncomputable def collapsedTriangle.σ : Δ[2] ⟶ collapsedTriangle.{u} := pushout.inl _ _

/-- The interval `J = Δ¹[f⁻¹]`: two collapsed triangles `G` (boundary `(f, g, 1₀)`) and `H`
(boundary `(h, f, 1₁)`) glued along `f`, edge `01` of `G` and edge `12` of `H`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.3.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.1(i); §4.4.8.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
noncomputable def freeInversionInterval : SSet.{u} :=
  pushout (stdSimplex.δ 2 ≫ collapsedTriangle.σ : Δ[1] ⟶ _) (stdSimplex.δ 0 ≫ collapsedTriangle.σ)

/-- The edge `f : 0 ⟶ 1` of `J = Δ¹[f⁻¹]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.3.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.1(i); §4.4.8.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
noncomputable def freeInversionInterval.edge : Δ[1] ⟶ freeInversionInterval.{u} :=
  stdSimplex.δ 2 ≫ collapsedTriangle.σ ≫ pushout.inl _ _

/-- `X[f⁻¹]`: `X` with a left inverse `g`, `G` and a right inverse `h`, `H` of `f` freely adjoined,
`X ⊔_{Δ¹} Δ¹[f⁻¹]`; `pushout.inl` is the inclusion `X ⟶ X[f⁻¹]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.3.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
2.5.4(iii); §2.5.13.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
noncomputable def freeInversion {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) : SSet.{u} :=
  pushout (yonedaEquiv.symm f.edge) freeInversionInterval.edge

/-- The inclusion `X ⟶ X[f⁻¹]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.3.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
2.5.4(iii); §2.5.13.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
noncomputable def freeInversion.ι {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    X ⟶ freeInversion f :=
  pushout.inl _ _

/-- The 2-simplex `G` of `X[f⁻¹]` with boundary `(f, g, 1_x)`: `g` is a left inverse of `f`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.3.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
2.5.4(iii); §2.5.13.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
noncomputable def freeInversion.leftInvSimplex {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    Δ[2] ⟶ freeInversion f :=
  collapsedTriangle.σ.{u} ≫ (pushout.inl _ _ : _ ⟶ freeInversionInterval.{u}) ≫ pushout.inr _ _

/-- The 2-simplex `H` of `X[f⁻¹]` with boundary `(h, f, 1_y)`: `h` is a right inverse of `f`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.3.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
2.5.4(iii); §2.5.13.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
noncomputable def freeInversion.rightInvSimplex {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    Δ[2] ⟶ freeInversion f :=
  collapsedTriangle.σ.{u} ≫ (pushout.inr _ _ : _ ⟶ freeInversionInterval.{u}) ≫ pushout.inr _ _

/-- The generators `Λ_I(S)` of the `I`-anodyne extensions for an interval `I` with ends
`i₀, i₁`: `S`, `I × ∂Δⁿ ∪ {ε} × Δⁿ ⟶ I × Δⁿ`, and `I × K ∪ ∂I × L ⟶ I × L` for generators `K ⟶ L`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.3.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.1(i); §4.4.8.
Catalogue: ht-def-categorical-anodyne-extension. -/
inductive anodyneGenerators {I : SSet.{u}} (i₀ i₁ : Δ[0] ⟶ I) (S : MorphismProperty SSet.{u}) :
    MorphismProperty SSet.{u}
  | of {A B : SSet.{u}} (s : A ⟶ B) (hs : S s) : anodyneGenerators i₀ i₁ S s
  | end₀ (n : ℕ) : anodyneGenerators i₀ i₁ S (Arrow.mk i₀ □ Arrow.mk (boundary.{u} n).ι).hom
  | end₁ (n : ℕ) : anodyneGenerators i₀ i₁ S (Arrow.mk i₁ □ Arrow.mk (boundary.{u} n).ι).hom
  | cylinder {A B : SSet.{u}} (s : A ⟶ B) (hs : anodyneGenerators i₀ i₁ S s) :
      anodyneGenerators i₀ i₁ S (Arrow.mk (coprod.desc i₀ i₁) □ Arrow.mk s).hom

/-- The `I`-anodyne extensions generated by `S`, for the interval `I` with ends `i₀, i₁`: the
saturation of `anodyneGenerators i₀ i₁ S`, taken as the maps with the left lifting property against
all maps that have the right lifting property against these generators.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.3.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.1(i); §4.4.8.
Catalogue: ht-def-categorical-anodyne-extension. -/
def intervalAnodyneExtensions {I : SSet.{u}} (i₀ i₁ : Δ[0] ⟶ I)
    (S : MorphismProperty SSet.{u}) : MorphismProperty SSet.{u} :=
  (anodyneGenerators i₀ i₁ S).rlp.llp

/-- *Categorical anodyne extensions*: the least `J`-anodyne class containing the inner horns.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.3.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.1(i); §4.4.8.
Catalogue: ht-def-categorical-anodyne-extension. -/
noncomputable def categoricalAnodyneExtensions : MorphismProperty SSet.{u} :=
  intervalAnodyneExtensions (stdSimplex.δ 1 ≫ freeInversionInterval.edge)
    (stdSimplex.δ 0 ≫ freeInversionInterval.edge) innerHornInclusions

/-- `An^right_{J'}`: the least `J'`-anodyne class (`J' = coherentIso`) containing the right horns
`Λⁿₖ ⟶ Δⁿ`, `0 < k ≤ n` (`SSet.rightHornInclusions`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §4.1.6.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Remark 4.8; Joyal,
Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Definition 1.3; Lurie, Higher Topos
Theory, arXiv:math/0608040.
Catalogue: ht-con-the-class-an-right-j-of-j-anodyne-extensions. -/
noncomputable def coherentIsoRightAnodyneExtensions : MorphismProperty SSet.{u} :=
  intervalAnodyneExtensions (yonedaEquiv.symm coherentIso.x₀) (yonedaEquiv.symm coherentIso.x₁)
    rightHornInclusions

/-- `Ob(A)`, the constant simplicial set on the vertices of `A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.5.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.4.2,
Remark 6.4.3, §6.4.7.
Catalogue: ht-con-functor-infinity-category-k-a-x-with-objectwise-invertible-n. -/
noncomputable def objects (A : SSet.{u}) : SSet.{u} := ∐ fun _ : A _⦋0⦌ ↦ (Δ[0] : SSet.{u})

/-- The canonical map `Ob(A) ⟶ A`, the identity on vertices.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.5.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.4.2,
Remark 6.4.3, §6.4.7.
Catalogue: ht-con-functor-infinity-category-k-a-x-with-objectwise-invertible-n. -/
noncomputable def objects.ι (A : SSet.{u}) : objects A ⟶ A := Sigma.desc fun a ↦ yonedaEquiv.symm a

/-- `k(A, X) = X^A ×_{X^{Ob A}} k(X^{Ob A})`: functors with objectwise invertible transformations.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.5.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.4.2,
Remark 6.4.3, §6.4.7.
Catalogue: ht-con-functor-infinity-category-k-a-x-with-objectwise-invertible-n. -/
noncomputable def functorCore (A X : SSet.{u}) : SSet.{u} :=
  pullback ((pre (objects.ι A)).app X) (isoCore ((ihom (objects A)).obj X)).ι

/-- `h(B, X)`, the full subcomplex of `X^B` on the maps `B ⟶ X` inverting all edges
(through `k(X)`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.5.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.4.2,
Remark 6.4.3, §6.4.7.
Catalogue: ht-con-simplicial-set-h-b-x-of-maps-sending-every-edge-of-b-to-an-i. -/
noncomputable def invertingFunctors (B X : SSet.{u}) : ((ihom B).obj X).Subcomplex where
  obj n := {x | ∀ v : ⦋0⦌ ⟶ n.unop, ∃ φ : B ⟶ isoCore X, φ ≫ (isoCore X).ι =
    lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
      uncurry (yonedaEquiv.symm (((ihom B).obj X).map v.op x))}
  map θ x hx := fun v ↦ by
    simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using hx (v ≫ θ.unop)

/-- `h(B, p) : h(B, X) ⟶ h(B, Y)`, composition with `p : X ⟶ Y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.5.8.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.4.7;
Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, 2.1.6.
Catalogue: ht-con-evaluation-at-1-map-ev-1-for-an-inner-fibration. -/
noncomputable def invertingFunctors.map (B : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) :
    (invertingFunctors B X : SSet.{u}) ⟶ invertingFunctors B Y :=
  Subcomplex.lift ((invertingFunctors B X).ι ≫ (ihom B).map p) (by
    rintro n _ ⟨x, rfl⟩ v
    obtain ⟨φ, hφ⟩ := x.2 v
    refine ⟨φ ≫ coreFunctor.map p, ?_⟩
    have hy : yonedaEquiv.symm (((ihom B).obj Y).map v.op (((ihom B).map p).app n x.1)) =
        yonedaEquiv.symm (((ihom B).obj X).map v.op x.1) ≫ (ihom B).map p :=
      yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, NatTrans.naturality_apply])
    rw [show ((invertingFunctors B X).ι ≫ (ihom B).map p).app n x = ((ihom B).map p).app n x.1
      from rfl, hy, uncurry_natural_right, ← Category.assoc (lift (𝟙 B) _), ← hφ, Category.assoc]
    rfl)

/-- `ev₁ : h(Δ¹, X) ⟶ X ×_Y h(Δ¹, Y)` for `p : X ⟶ Y`, induced by `{1} ⊆ Δ¹` (evaluation at the
vertex `1`) and by `h(Δ¹, p)`; the usual definition takes `p` an inner fibration between ∞-categories.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.5.8.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-evaluation-at-1-map-ev-1-for-an-inner-fibration. -/
noncomputable def invertingFunctors.ev₁ {X Y : SSet.{u}} (p : X ⟶ Y) :
    (invertingFunctors Δ[1] X : SSet.{u}) ⟶ pullback p ((invertingFunctors Δ[1] Y).ι ≫
      lift (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0) (𝟙 _) ≫ (ihom.ev Δ[1]).app Y) :=
  pullback.lift ((invertingFunctors Δ[1] X).ι ≫
      lift (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
    (invertingFunctors.map Δ[1] p) (by
      have key : (ihom Δ[1]).map p ≫
          lift (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0) (𝟙 _) ≫
          (ihom.ev Δ[1]).app Y = (lift (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0) (𝟙 _) ≫
          (ihom.ev Δ[1]).app X) ≫ p := by
        rw [Category.assoc, ← ihom.ev_naturality, ← Category.assoc, ← Category.assoc (lift _ _),
          lift_whiskerLeft, comp_lift, Category.comp_id, Category.id_comp,
          ← Category.assoc ((ihom Δ[1]).map p), stdSimplex.isTerminalObj₀.hom_ext
            ((ihom Δ[1]).map p ≫ stdSimplex.isTerminalObj₀.from _)
            (stdSimplex.isTerminalObj₀.from _)]
      rw [← Category.assoc (invertingFunctors.map Δ[1] p)]
      change _ = ((invertingFunctors Δ[1] X).ι ≫ (ihom Δ[1]).map p) ≫ _
      simp only [Category.assoc, key])

/-- *`J`-homotopy* for Cisinski's interval `J = Δ¹[f⁻¹]` (not the nerve `coherentIso`, his `J'`):
`f g : A ⟶ X` are `J`-homotopic if some `h : J × A ⟶ X` restricts to `f` at the end `0` and to
`g` at the end `1`, the ends of `categoricalAnodyneExtensions`. Homotopy for the exact cylinder
`J × -` of Definition 3.3.7.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.7.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definitions 2.7 and
2.14.
Catalogue: ht-def-joyal-model-structure. -/
def freeInversionInterval.Homotopic {A X : SSet.{u}} (f g : A ⟶ X) : Prop :=
  ∃ h : freeInversionInterval.{u} ⊗ A ⟶ X,
    lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ 1 ≫ freeInversionInterval.edge)
      (𝟙 A) ≫ h = f ∧
    lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ 0 ≫ freeInversionInterval.edge)
      (𝟙 A) ≫ h = g

namespace modelCategoryJoyal

/-- *Weak categorical equivalences*: `[B, X] ⟶ [A, X]` on `J`-homotopy classes
(`J = Δ¹[f⁻¹]`, `freeInversionInterval.Homotopic`) is bijective for every `X` such that
`X ⟶ Δ⁰` has the right lifting property against categorical anodyne maps.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.5.1, 4.5.4(iv), 6.2.1(iv); Theorem 6.2.5; Dugger, Spivak, Mapping spaces in quasi-categories,
arXiv:0911.0469, Definition 1.35; Riehl, Verity, The 2-category theory of quasi-categories,
arXiv:1306.5144, 3.2.9.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1 (before Definition
1.6); Definition 1.8; Theorem 1.9; Groth, A short course on ∞-categories, arXiv:1007.2925,
Definition 1.35; Riehl, Verity, Infinity category theory from scratch.
Catalogue: ht-def-joyal-model-structure. -/
def weakCategoricalEquivalences : MorphismProperty SSet.{u} := fun A B f ↦
  ∀ X : SSet.{u}, categoricalAnodyneExtensions.rlp (terminal.from X) →
    (∀ a : A ⟶ X, ∃ b : B ⟶ X, Relation.EqvGen freeInversionInterval.Homotopic (f ≫ b) a) ∧
    ∀ b b' : B ⟶ X, Relation.EqvGen freeInversionInterval.Homotopic (f ≫ b) (f ≫ b') →
      Relation.EqvGen freeInversionInterval.Homotopic b b'

/-- The cofibrations of the Joyal model structure: the monomorphisms.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.5.1, 4.5.4(iv), 6.2.1(iv); Theorem 6.2.5; Dugger, Spivak, Mapping spaces in quasi-categories,
arXiv:0911.0469, Definition 1.35; Riehl, Verity, The 2-category theory of quasi-categories,
arXiv:1306.5144, 3.2.9.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1 (before Definition
1.6); Definition 1.8; Theorem 1.9; Groth, A short course on ∞-categories, arXiv:1007.2925,
Definition 1.35; Riehl, Verity, Infinity category theory from scratch.
Catalogue: ht-def-joyal-model-structure. -/
scoped instance : HomotopicalAlgebra.CategoryWithCofibrations SSet.{u} where
  cofibrations := MorphismProperty.monomorphisms _

/-- The weak equivalences of the Joyal model structure: the weak categorical equivalences.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.5.1, 4.5.4(iv), 6.2.1(iv); Theorem 6.2.5; Dugger, Spivak, Mapping spaces in quasi-categories,
arXiv:0911.0469, Definition 1.35; Riehl, Verity, The 2-category theory of quasi-categories,
arXiv:1306.5144, 3.2.9.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1 (before Definition
1.6); Definition 1.8; Theorem 1.9; Groth, A short course on ∞-categories, arXiv:1007.2925,
Definition 1.35; Riehl, Verity, Infinity category theory from scratch.
Catalogue: ht-def-joyal-model-structure. -/
scoped instance : HomotopicalAlgebra.CategoryWithWeakEquivalences SSet.{u} where
  weakEquivalences := weakCategoricalEquivalences

/-- The Joyal fibrations: right lifting property against monic weak categorical equivalences.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.5.1, 4.5.4(iv), 6.2.1(iv); Theorem 6.2.5; Dugger, Spivak, Mapping spaces in quasi-categories,
arXiv:0911.0469, Definition 1.35; Riehl, Verity, The 2-category theory of quasi-categories,
arXiv:1306.5144, 3.2.9.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1 (before Definition
1.6); Definition 1.8; Theorem 1.9; Groth, A short course on ∞-categories, arXiv:1007.2925,
Definition 1.35; Riehl, Verity, Infinity category theory from scratch.
Catalogue: ht-def-joyal-model-structure. -/
scoped instance : HomotopicalAlgebra.CategoryWithFibrations SSet.{u} where
  fibrations := (MorphismProperty.monomorphisms _ ⊓ weakCategoricalEquivalences).rlp

end modelCategoryJoyal

end SSet
