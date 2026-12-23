import Mathlib.AlgebraicTopology.ModelCategory.Cylinder
import Mathlib.CategoryTheory.MorphismProperty.Factorization

universe v u

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [M : ModelCategory C]

/-- The *comparison map* `ξ(f) : W(f) ⟶ Z(f)` between the two factorizations of `f : X ⟶ Y`:
`f = p(f) ∘ i(f)` with `i(f)` an acyclic cofibration and `p(f)` a fibration, and
`f = q(f) ∘ j(f)` with `j(f)` a cofibration and `q(f)` an acyclic fibration. It is a chosen lift
in the square with left side `i(f)`, right side `q(f)`, top `j(f)` and bottom `p(f)`, so
`ξ(f) ∘ i(f) = j(f)` and `q(f) ∘ ξ(f) = p(f)`.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 14.2.6.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-comparison-map-f-between-the-two-functorial-factorizations-o. -/
noncomputable def factorizationComparison {X Y : C} {f : X ⟶ Y}
    (h₁ : MapFactorizationData (trivialCofibrations C) (fibrations C) f)
    (h₂ : MapFactorizationData (cofibrations C) (trivialFibrations C) f) : h₁.Z ⟶ h₂.Z :=
  (CommSq.mk (f := h₂.i) (g := h₁.i) (h := h₂.p) (i := h₁.p) (by rw [h₁.fac, h₂.fac])).lift

/-- The map `Qf : QX ⟶ QY` induced by `f : X ⟶ Y` on cofibrant replacements `q : QX ⟶ X` and
`q' : QY ⟶ Y`: a chosen lift in the square with left side `∅ ⟶ QX`, right side the acyclic
fibration `q'`, top `∅ ⟶ QY` and bottom `f ∘ q`, so `q' ∘ Qf = f ∘ q`.
Original citation: May, Ponto, More Concise Algebraic Topology, 14.4.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §12, Lemma L and Lemma R;
Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537, Corollary 2.12.
Catalogue: ht-con-induced-maps-qf-qx-qy-and-rf-rx-ry-on-cofibrant-fibrant-repl. -/
noncomputable def cofibrantReplacementMap {X Y QX QY : C} (f : X ⟶ Y) (q : QX ⟶ X)
    (q' : QY ⟶ Y) [IsCofibrant QX] [Fibration q'] [WeakEquivalence q'] : QX ⟶ QY :=
  (CommSq.mk (f := initial.to QY) (g := initial.to QX) (h := q') (i := q ≫ f)
    (initial.hom_ext _ _)).lift

/-- The map `Rf : RX ⟶ RY` induced by `f : X ⟶ Y` on fibrant replacements `r : X ⟶ RX` and
`r' : Y ⟶ RY`: a chosen lift in the square with left side the acyclic cofibration `r`, right side
`RY ⟶ ∗`, top `r' ∘ f` and bottom `RX ⟶ ∗`, so `Rf ∘ r = r' ∘ f`.
Original citation: May, Ponto, More Concise Algebraic Topology, 14.4.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §12, Lemma L and Lemma R;
Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537, Corollary 2.12.
Catalogue: ht-con-induced-maps-qf-qx-qy-and-rf-rx-ry-on-cofibrant-fibrant-repl. -/
noncomputable def fibrantReplacementMap {X Y RX RY : C} (f : X ⟶ Y) (r : X ⟶ RX)
    (r' : Y ⟶ RY) [Cofibration r] [WeakEquivalence r] [IsFibrant RY] : RX ⟶ RY :=
  (CommSq.mk (f := f ≫ r') (g := r) (h := terminal.from RY) (i := terminal.from RX)
    (terminal.hom_ext _ _)).lift

/-- The *comparison weak equivalence* `ξ : RQX ⟶ QRX` between the two bifibrant replacements of
`X`. Here `q : QX ⟶ X` is a cofibrant and `r : X ⟶ RX` a fibrant replacement of `X`,
`r₁ : QX ⟶ RQX` a fibrant replacement of `QX` and `q₁ : QRX ⟶ RX` a cofibrant replacement of
`RX`. The maps `Qr : QX ⟶ QRX` and `Rq : RQX ⟶ RX` satisfy `q₁ ∘ Qr = r ∘ q = Rq ∘ r₁`. They are
given by functorial replacements, or else by lifting (`cofibrantReplacementMap`,
`fibrantReplacementMap`). `ξ` is a chosen lift in the square with left side `r₁`, right side
`q₁`, top `Qr` and bottom `Rq`. So `ξ ∘ r₁ = Qr` and `q₁ ∘ ξ = Rq`.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 14.2.8.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §3.1, proof of Lemma 3.4; Riehl,
Homotopical categories, arXiv:1904.00886, Exercise 3.3.2; Malkiewich, Spectra and stable homotopy
theory, Definition 5.2.17.
Catalogue: ht-con-comparison-weak-equivalence-between-qrx-and-rqx. -/
noncomputable def bifibrantReplacementComparison {X QX RX RQX QRX : C} (q : QX ⟶ X)
    (r : X ⟶ RX) (r₁ : QX ⟶ RQX) (q₁ : QRX ⟶ RX) (Qr : QX ⟶ QRX) (Rq : RQX ⟶ RX)
    (hQ : Qr ≫ q₁ = q ≫ r) (hR : r₁ ≫ Rq = q ≫ r) [Cofibration r₁] [Fibration q₁]
    [WeakEquivalence q₁] : RQX ⟶ QRX :=
  (CommSq.mk (f := Qr) (g := r₁) (h := q₁) (i := Rq) (hQ.trans hR.symm)).lift

variable (C) in
/-- A *good cylinder functor* on a model category: a functor `Cyl` with natural maps
`i₀, i₁ : A ⟶ Cyl A` and `π : Cyl A ⟶ A` with `π ∘ i₀ = id = π ∘ i₁`, such that for every
cofibrant `A` the map `π` is a weak equivalence and `i₀ + i₁ : A ⊔ A ⟶ Cyl A` is a cofibration.
The model is `A ↦ A ⊙ I` for a good cylinder `I` of the unit in a `V`-model category.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 15.5.10.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656; Riehl, Homotopical
categories, arXiv:1904.00886, Definition 3.3.4.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
structure GoodCylinderFunctor where
  /-- the cylinder functor `A ↦ Cyl A` -/
  I : C ⥤ C
  /-- the bottom inclusion `i₀ : A ⟶ Cyl A` -/
  i₀ : 𝟭 C ⟶ I
  /-- the top inclusion `i₁ : A ⟶ Cyl A` -/
  i₁ : 𝟭 C ⟶ I
  /-- the projection `π : Cyl A ⟶ A` -/
  π : I ⟶ 𝟭 C
  i₀_π (A : C) : i₀.app A ≫ π.app A = 𝟙 A
  i₁_π (A : C) : i₁.app A ≫ π.app A = 𝟙 A
  weakEquivalence_π (A : C) [IsCofibrant A] : WeakEquivalence (π.app A)
  cofibration_i (A : C) [IsCofibrant A] : Cofibration (coprod.desc (i₀.app A) (i₁.app A))

namespace GoodCylinderFunctor

variable (G : GoodCylinderFunctor C)

/-- The cylinder object `Cyl A` of a cofibrant object `A` given by a good cylinder functor.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 15.5.10.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656; Riehl, Homotopical
categories, arXiv:1904.00886, Definition 3.3.4.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
noncomputable def cylinder (A : C) [IsCofibrant A] : Cylinder A where
  I := G.I.obj A
  i₀ := G.i₀.app A
  i₁ := G.i₁.app A
  π := G.π.app A
  i₀_π := G.i₀_π A
  i₁_π := G.i₁_π A
  weakEquivalence_π := by have := G.weakEquivalence_π A; infer_instance

/-- For cofibrant `A`, the cylinder object `Cyl A` of a good cylinder functor is good.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 15.5.10.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656; Riehl, Homotopical
categories, arXiv:1904.00886, Definition 3.3.4.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
instance (A : C) [IsCofibrant A] : (G.cylinder A).IsGood where
  cofibration_i := G.cofibration_i A

/-- The *comparison map* `Cyl i : Cyl A ⟶ Cyl X` of `i : A ⟶ X` given by a good cylinder functor:
the functor applied to `i`. Naturality makes diagram (15.5.9) commute:
`Cyl i ∘ (i₀ + i₁) = (i₀ + i₁) ∘ (i ⊔ i)` and `π ∘ Cyl i = i ∘ π`.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 15.5.10.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656; Riehl, Homotopical
categories, arXiv:1904.00886, Definition 3.3.4.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
def cylMap {A X : C} (i : A ⟶ X) : G.I.obj A ⟶ G.I.obj X :=
  G.I.map i

end GoodCylinderFunctor

/-- A *cofibrant approximation* of `f : X ⟶ Y`: a commutative square `qY ∘ f' = f ∘ qX` with
`f' : QX ⟶ QY` a cofibration, `QX` cofibrant, and `qX : QX ⟶ X`, `qY : QY ⟶ Y` weak
equivalences. `QY` is then cofibrant as well.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.5.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, 6.1; Guillou–May,
Enriched model categories and presheaf categories, arXiv:1110.3567, Remark 4.24.
Catalogue: ht-def-cofibrant-approximation. -/
structure CofibrantApproximation {X Y : C} (f : X ⟶ Y) where
  /-- the cofibrant object over `X` -/
  QX : C
  /-- the cofibrant object over `Y` -/
  QY : C
  /-- the cofibration `f' : QX ⟶ QY` -/
  map : QX ⟶ QY
  /-- the weak equivalence `qX : QX ⟶ X` -/
  qX : QX ⟶ X
  /-- the weak equivalence `qY : QY ⟶ Y` -/
  qY : QY ⟶ Y
  comm : map ≫ qY = qX ≫ f
  isCofibrant_QX : IsCofibrant QX
  cofibration_map : Cofibration map
  weakEquivalence_qX : WeakEquivalence qX
  weakEquivalence_qY : WeakEquivalence qY

/-- The class `C_W` of *W-cofibrations*: the maps with the left lifting property with respect
to `F ∩ W`, for a class `W` of maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.2.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-w-cofibration-and-w-cofibrant-object. -/
def wCofibrations (W : MorphismProperty C) : MorphismProperty C :=
  (fibrations C ⊓ W).llp

/-- An object `X` is *W-cofibrant* if `∅ ⟶ X` is a W-cofibration.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.2.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-w-cofibration-and-w-cofibrant-object. -/
def IsWCofibrant (W : MorphismProperty C) (X : C) : Prop :=
  wCofibrations W (initial.to X)

/-- The *W-resolution* (*colocalization*) model structure: a model structure on `C` whose weak
equivalences are `W`, whose cofibrations are the W-cofibrations `C_W` and whose fibrations are
the fibrations `F` of the given model structure. It exists if this type is nonempty.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.4.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159;
Barnes–Roitzheim, Stable left and right Bousfield localisations, arXiv:1204.5384, Theorem 4.1;
Balchin–Garner, Bousfield localisation and colocalisation of one-dimensional model structures,
arXiv:1801.02775, Theorem 38.
Catalogue: ht-def-colocalization-model-structure. -/
structure ResolutionModelStructure (W : MorphismProperty C) where
  /-- the model structure `(W, C_W, F)` -/
  modelCategory : ModelCategory C
  weakEquivalences_eq : @weakEquivalences C _ modelCategory.categoryWithWeakEquivalences = W
  cofibrations_eq :
    @cofibrations C _ modelCategory.categoryWithCofibrations = @wCofibrations C _ M W
  fibrations_eq :
    @fibrations C _ modelCategory.categoryWithFibrations = @fibrations C _ M.categoryWithFibrations

end HomotopicalAlgebra
