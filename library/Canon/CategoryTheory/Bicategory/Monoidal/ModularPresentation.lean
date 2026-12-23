/-
The ribbon, modular and anomaly-free modular presentations of Bartlett, Douglas,
Schommer-Pries and Vicary, as presentations of symmetric monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# The ribbon, modular and anomaly-free modular presentations

The three presentations `R`, `M` and `O` of Bartlett, Douglas, Schommer-Pries and Vicary have
the same generators: one object `A` (the circle), four 1-morphisms (pants, copants, cup, cap)
and eighteen 2-morphisms.  They differ in their relations: `M` adds the two Modularity
relations to `R`, and `O` adds the Anomaly-freeness relation to `M`.

The generators are written in the syntax of symmetric monoidal 2-computads
(`SymmetricMonoidalComputad`).  The thirty relations of `R` are pairs of paragraphs, listed in
`RibbonGen₂.relations`: whiskered and tensored generating 2-morphisms, joined by structure
symbols.  So are the two sides of the Modularity relations (`RibbonGen₂.Modularity`) and of
Anomaly-freeness (`RibbonGen₂.AnomalyFreeness`).

The relations of `R` and `M` contain one hexagon equation for the braiding.  The second one does not
follow from them: without it the generating object need not be a braided monoidal object.  By
default `O` contains it as well; `anomalyFreeModularPresentation false` does not.

Values for the generators in a symmetric monoidal bicategory `N` form a `ModularObjectData N`.
The equations of the three presentations, with both hexagon equations, are stated for such data as
well, in the language of `N`.

## Main definitions

* `CategoryTheory.Bicategory.RibbonGen₁`, `CategoryTheory.Bicategory.RibbonGen₂`: the generating
  1-morphisms and 2-morphisms.
* `CategoryTheory.Bicategory.ModularObjectData N`: an object, four 1-cells, five invertible
  2-cells and eight further 2-cells of `N`, the values of the generators.
* `ModularObjectData.IsRibbon`, `ModularObjectData.IsModular`,
  `ModularObjectData.IsAnomalyFree`: the relations of `R`, of `M` and of `O` for such data, each
  with both hexagon equations; data with the second property are a modular object in `N`.
* `RibbonGen₂.relations`: the generating relations of the ribbon presentation.
* `RibbonGen₂.bubble`, `RibbonGen₂.anomaly`: the bubble paragraph and the anomaly paragraph on
  the sphere, of which the relations added by `M` and `O` are made.
* `CategoryTheory.Bicategory.ribbonPresentation`,
  `CategoryTheory.Bicategory.modularPresentation`,
  `CategoryTheory.Bicategory.anomalyFreeModularPresentation`: the presentations `R`, `M`, `O`.

## Implementation notes

Composition of 1-cells and of 2-cells of `N` is written in diagrammatic order.  The source
works with quasistrict symmetric monoidal bicategories, where the associativity and unit
equivalences are identities; here they are written: the associator `α` of the pants runs from
`(m ⊗ 1) ≫ m` to `a ≫ (1 ⊗ m) ≫ m`, the unitors end at the unit constraints `l_A : 1 ⊗ A → A`
and `r_A : A ⊗ 1 → A`, and the braiding `β` runs from `m` to `b ≫ m` with `b` the symmetry of
`N` on `A ⊗ A`.  The Monoidal and Balanced equations are those of pseudomonoids
(`Pseudomonoid.PentagonLaw`, `Pseudomonoid.TriangleLaw`, `BalancedPseudomonoid.HexagonLaw`,
`BalancedPseudomonoid.HexagonLaw'`, `BalancedPseudomonoid.BalanceLaw`).  An invertible generator and
its formal inverse take as values the two directions of an isomorphism, which is the content of the
Inverses relations.

In a quasistrict symmetric monoidal bicategory the two sides of a relation of `R` are composites
of whiskered generators.  In the syntax used here consecutive steps are joined by structure
symbols, each of which is written: reassociations, unit and tensor cells, naturality cells, an
interchange, the pentagonator, the middle 2-unitor, the hexagonators `R`, `S`, the syllepsis.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

/-- The generating 1-morphisms of the ribbon presentation, between binary words in its one
generating object `A`, the circle: the pants `m : A ⊗ A → A`, the copants `Δ : A → A ⊗ A`, the
cup `u : 1 → A` and the cap `e : A → 1`. Values for them and for `RibbonGen₂` satisfy the relations
of the ribbon presentation and the second hexagon equation exactly when they form a ribbon object:
`BordismPresentation.forall_ribbonRel_iff`.

See more: bdsv-extended-3d-bordism-modular-objects p.3
See more: bdsv-extended-3d-bordism-modular-objects p.6 -/
inductive RibbonGen₁ :
    FreeMonoidalCategory PUnit.{u + 1} → FreeMonoidalCategory PUnit.{u + 1} → Type u
  /-- The pants `m : A ⊗ A → A`. -/
  | pants : RibbonGen₁ ((FreeMonoidalCategory.of PUnit.unit).tensor (.of PUnit.unit))
      (.of PUnit.unit)
  /-- The copants `Δ : A → A ⊗ A`. -/
  | copants : RibbonGen₁ (.of PUnit.unit)
      ((FreeMonoidalCategory.of PUnit.unit).tensor (.of PUnit.unit))
  /-- The cup `u : 1 → A`. -/
  | cup : RibbonGen₁ .unit (.of PUnit.unit)
  /-- The cap `e : A → 1`. -/
  | cap : RibbonGen₁ (.of PUnit.unit) .unit

namespace RibbonGen₁

/-- The binary word `A`: the generating object. -/
abbrev A : FreeMonoidalCategory PUnit.{u + 1} := .of PUnit.unit

/-- The pants `m : A ⊗ A → A`, as a binary sentence. -/
abbrev m : BinarySentence RibbonGen₁.{u} (A.tensor A) A := .word (.gen pants)

/-- The copants `Δ : A → A ⊗ A`, as a binary sentence. -/
abbrev Δ : BinarySentence RibbonGen₁.{u} A (A.tensor A) := .word (.gen copants)

/-- The cup `u : 1 → A`, as a binary sentence. -/
abbrev u : BinarySentence RibbonGen₁.{u} .unit A := .word (.gen cup)

/-- The cap `e : A → 1`, as a binary sentence. -/
abbrev e : BinarySentence RibbonGen₁.{u} A .unit := .word (.gen cap)

/-- The identity sentence `I_w` of a binary word `w`. -/
abbrev one (w : FreeMonoidalCategory PUnit.{u + 1}) : BinarySentence RibbonGen₁.{u} w w :=
  .word (.sym (.id w))

/-- The associativity equivalence `a : (A ⊗ A) ⊗ A → A ⊗ (A ⊗ A)`, as a binary sentence. -/
abbrev a : BinarySentence RibbonGen₁.{u} ((A.tensor A).tensor A) (A.tensor (A.tensor A)) :=
  .word (.sym (.assoc A A A))

/-- The left unit constraint `ℓ_A : 1 ⊗ A → A`, as a binary sentence. -/
abbrev l : BinarySentence RibbonGen₁.{u} (FreeMonoidalCategory.unit.tensor A) A :=
  .word (.sym (.leftUnitor A))

/-- The right unit constraint `A ⊗ 1 → A`, as a binary sentence: the formal inverse `r_A*` of
the structure symbol `r_A : A → A ⊗ 1`. -/
abbrev rInv : BinarySentence RibbonGen₁.{u} (A.tensor .unit) A :=
  .word (.symInv (.rightUnitor A))

/-- The symmetry `σ_{A,A} : A ⊗ A → A ⊗ A`, as a binary sentence. -/
abbrev σ : BinarySentence RibbonGen₁.{u} (A.tensor A) (A.tensor A) :=
  .word (.sym (.braid A A))

end RibbonGen₁

open RibbonGen₁ in
/-- The generating 2-morphisms of the ribbon presentation, between binary sentences in the pants
`m`, the copants `Δ`, the cup `u` and the cap `e`.  The invertible ones, each with a formal
inverse: the associator `α : m ∘ (m ⊗ 1) ⇒ m ∘ (1 ⊗ m) ∘ a`, the unitors
`λ : m ∘ (u ⊗ 1) ⇒ ℓ_A` and `ρ : m ∘ (1 ⊗ u) ⇒ r_A*`, the braiding `β : m ⇒ m ∘ σ_{A,A}` and
the twist `θ : 1_A ⇒ 1_A`.  The others: `η : 1_{A ⊗ A} ⇒ Δ ∘ m` and `ε : m ∘ Δ ⇒ 1_A` with
their daggers `η† : Δ ∘ m ⇒ 1_{A ⊗ A}` and `ε† : 1_A ⇒ m ∘ Δ`, and `ν : 1_1 ⇒ e ∘ u` and
`μ : u ∘ e ⇒ 1_A` with their daggers `ν† : e ∘ u ⇒ 1_1` and `μ† : 1_A ⇒ u ∘ e`.  With the formal
inverses they are eighteen (`ModularPresentationSanity.card_ribbonGen₂`), and values for them, with
inverse values for the formal inverses, are exactly one `ModularObjectData`
(`BordismPresentation.existsUnique_modularObjectData`).  They satisfy the relations of the ribbon
presentation and the second hexagon equation exactly when they form a ribbon object:
`BordismPresentation.forall_ribbonRel_iff`.

See more: bdsv-extended-3d-bordism-modular-objects p.3
See more: bdsv-extended-3d-bordism-modular-objects p.4
Convention: sentences are written `f ∘ g`; the structure 1-cells which the quasistrict syntax of the source leaves out are written: `a` is the associativity equivalence of `A, A, A`, `ℓ_A : 1 ⊗ A → A` the left unit constraint and `r_A* : A ⊗ 1 → A` the formal inverse of `r_A : A → A ⊗ 1`. -/
inductive RibbonGen₂ : {v w : FreeMonoidalCategory PUnit.{u + 1}} →
    BinarySentence RibbonGen₁.{u} v w → BinarySentence RibbonGen₁.{u} v w → Type u
  /-- The associator `α`. -/
  | alpha : RibbonGen₂ (m.comp (m.tensor (one A))) ((m.comp ((one A).tensor m)).comp a)
  /-- The formal inverse `α⁻¹` of the associator. -/
  | alphaInv : RibbonGen₂ ((m.comp ((one A).tensor m)).comp a) (m.comp (m.tensor (one A)))
  /-- The left unitor `λ`. -/
  | lam : RibbonGen₂ (m.comp (u.tensor (one A))) l
  /-- The formal inverse `λ⁻¹` of the left unitor. -/
  | lamInv : RibbonGen₂ l (m.comp (u.tensor (one A)))
  /-- The right unitor `ρ`. -/
  | rho : RibbonGen₂ (m.comp ((one A).tensor u)) rInv
  /-- The formal inverse `ρ⁻¹` of the right unitor. -/
  | rhoInv : RibbonGen₂ rInv (m.comp ((one A).tensor u))
  /-- The braiding `β`. -/
  | beta : RibbonGen₂ m (m.comp σ)
  /-- The formal inverse `β⁻¹` of the braiding. -/
  | betaInv : RibbonGen₂ (m.comp σ) m
  /-- The twist `θ`. -/
  | theta : RibbonGen₂ (one A) (one A)
  /-- The formal inverse `θ⁻¹` of the twist. -/
  | thetaInv : RibbonGen₂ (one A) (one A)
  /-- The unit `η` of the adjunction of the pants with the copants. -/
  | eta : RibbonGen₂ (one (A.tensor A)) (Δ.comp m)
  /-- The counit `ε` of the adjunction of the pants with the copants. -/
  | epsilon : RibbonGen₂ (m.comp Δ) (one A)
  /-- The dagger `η†` of `η`. -/
  | etaDagger : RibbonGen₂ (Δ.comp m) (one (A.tensor A))
  /-- The dagger `ε†` of `ε`. -/
  | epsilonDagger : RibbonGen₂ (one A) (m.comp Δ)
  /-- The unit `ν` of the adjunction of the cup with the cap. -/
  | nu : RibbonGen₂ (one .unit) (e.comp u)
  /-- The counit `μ` of the adjunction of the cup with the cap. -/
  | mu : RibbonGen₂ (u.comp e) (one A)
  /-- The dagger `ν†` of `ν`. -/
  | nuDagger : RibbonGen₂ (e.comp u) (one .unit)
  /-- The dagger `μ†` of `μ`. -/
  | muDagger : RibbonGen₂ (one A) (u.comp e)

/-- The symmetric monoidal 2-computad of the ribbon presentation: one generating object, the
four generating 1-morphisms `RibbonGen₁` and the eighteen generating 2-morphisms
`RibbonGen₂`. -/
def ribbonComputad : SymmetricMonoidalComputad.{u} where
  gen₀ := PUnit
  gen₁ := RibbonGen₁
  gen₂ := RibbonGen₂

namespace TensorAssociator

variable {B : Type*} [Bicategory B] (S : TensorAssociator B)

/-- For a 2-cell `x : 1_Y ⟶ f ≫ g`, the 2-cell `1_{X ⊗ Y} ⟶ (1_X ⊗ f) ≫ (1_X ⊗ g)` made of
`1_{X ⊗ Y} ≅ 1_X ⊗ 1_Y`, the tensor product `1 ⊗ x` and `1_X ⊗ (f ≫ g) ≅ (1_X ⊗ f) ≫ (1_X ⊗ g)`. -/
def leftTensorUnit (X : B) {Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (x : 𝟙 Y ⟶ f ≫ g) :
    𝟙 (S.tensorObj X Y) ⟶ S.tensorHom (𝟙 X) f ≫ S.tensorHom (𝟙 X) g :=
  (S.tensorIdIso X Y).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) x ≫ (S.tensorCompLeft X f g).hom

/-- For a 2-cell `x : f ≫ g ⟶ 1_Y`, the 2-cell `(1_X ⊗ f) ≫ (1_X ⊗ g) ⟶ 1_{X ⊗ Y}` made of
`(1_X ⊗ f) ≫ (1_X ⊗ g) ≅ 1_X ⊗ (f ≫ g)`, the tensor product `1 ⊗ x` and `1_X ⊗ 1_Y ≅ 1_{X ⊗ Y}`. -/
def leftTensorCounit (X : B) {Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (x : f ≫ g ⟶ 𝟙 Y) :
    S.tensorHom (𝟙 X) f ≫ S.tensorHom (𝟙 X) g ⟶ 𝟙 (S.tensorObj X Y) :=
  (S.tensorCompLeft X f g).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) x ≫ (S.tensorIdIso X Y).hom

/-- For a 2-cell `x : 1_Y ⟶ f ≫ g`, the 2-cell `1_{Y ⊗ Z} ⟶ (f ⊗ 1_Z) ≫ (g ⊗ 1_Z)` made of
`1_{Y ⊗ Z} ≅ 1_Y ⊗ 1_Z`, the tensor product `x ⊗ 1` and `(f ≫ g) ⊗ 1_Z ≅ (f ⊗ 1_Z) ≫ (g ⊗ 1_Z)`. -/
def rightTensorUnit {Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (x : 𝟙 Y ⟶ f ≫ g) (Z : B) :
    𝟙 (S.tensorObj Y Z) ⟶ S.tensorHom f (𝟙 Z) ≫ S.tensorHom g (𝟙 Z) :=
  (S.tensorIdIso Y Z).inv ≫ tensorMap₂ S.tensor x (𝟙 (𝟙 Z)) ≫ (S.tensorCompRight f g Z).hom

/-- For a 2-cell `x : f ≫ g ⟶ 1_Y`, the 2-cell `(f ⊗ 1_Z) ≫ (g ⊗ 1_Z) ⟶ 1_{Y ⊗ Z}` made of
`(f ⊗ 1_Z) ≫ (g ⊗ 1_Z) ≅ (f ≫ g) ⊗ 1_Z`, the tensor product `x ⊗ 1` and `1_Y ⊗ 1_Z ≅ 1_{Y ⊗ Z}`. -/
def rightTensorCounit {Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (x : f ≫ g ⟶ 𝟙 Y) (Z : B) :
    S.tensorHom f (𝟙 Z) ≫ S.tensorHom g (𝟙 Z) ⟶ 𝟙 (S.tensorObj Y Z) :=
  (S.tensorCompRight f g Z).inv ≫ tensorMap₂ S.tensor x (𝟙 (𝟙 Z)) ≫ (S.tensorIdIso Y Z).hom

end TensorAssociator

/-- The data of a modular object in a symmetric monoidal bicategory `N`, without its equations:
an object `A`; 1-cells `m : A ⊗ A → A`, `Δ : A → A ⊗ A`, `u : 1 → A`, `e : A → 1`; invertible
2-cells, the associator `α : (m ⊗ 1) ≫ m ≅ a ≫ (1 ⊗ m) ≫ m`, the unitors
`λ : (u ⊗ 1) ≫ m ≅ l_A` and `ρ : (1 ⊗ u) ≫ m ≅ r_A`, the braiding `β : m ≅ b ≫ m` and the twist
`θ : 1_A ≅ 1_A`; and 2-cells `η : 1_{A ⊗ A} ⟶ m ≫ Δ`, `ε : Δ ≫ m ⟶ 1_A`, `ν : 1_1 ⟶ u ≫ e`,
`μ : e ≫ u ⟶ 1_A` with daggers `η†`, `ε†`, `ν†`, `μ†` in the opposite directions.  These are
values in `N` for the generators of the ribbon presentation.

See more: bdsv-extended-3d-bordism-modular-objects p.3
See more: bdsv-extended-3d-bordism-modular-objects p.4
Convention: the part defined here is values in `N` for the generators; relations are the separate predicates `IsRibbon`, `IsModular`, `IsAnomalyFree`; diagrammatic order; `a`, `l_A`, `r_A`, `b` are constraints of `N`; an invertible generator and its inverse are the two directions of an isomorphism. -/
structure ModularObjectData (N : SymMonBicat.{w, v, u₁}) where
  /-- The object `A`, the value of the circle. -/
  obj : N.carrier
  /-- The multiplication `m : A ⊗ A → A`, the value of the pants. -/
  mul : N.monoidal.tensorObj obj obj ⟶ obj
  /-- The comultiplication `Δ : A → A ⊗ A`, the value of the copants. -/
  comul : obj ⟶ N.monoidal.tensorObj obj obj
  /-- The unit `u : 1 → A`, the value of the cup. -/
  unit : N.monoidal.tensorUnit.unit ⟶ obj
  /-- The counit `e : A → 1`, the value of the cap. -/
  counit : obj ⟶ N.monoidal.tensorUnit.unit
  /-- The associator `α`, from `(m ⊗ 1) ≫ m` to `a ≫ (1 ⊗ m) ≫ m`. -/
  assoc : N.monoidal.tensorHom mul (𝟙 obj) ≫ mul ≅
    N.monoidal.assocApp obj obj obj ≫ N.monoidal.tensorHom (𝟙 obj) mul ≫ mul
  /-- The left unitor `λ`, from `(u ⊗ 1) ≫ m` to the left unit constraint of `A`. -/
  leftUnit : N.monoidal.tensorHom unit (𝟙 obj) ≫ mul ≅ N.monoidal.tensorUnit.lApp obj
  /-- The right unitor `ρ`, from `(1 ⊗ u) ≫ m` to the right unit constraint of `A`. -/
  rightUnit : N.monoidal.tensorHom (𝟙 obj) unit ≫ mul ≅ N.monoidal.tensorUnit.rApp obj
  /-- The braiding `β`, from `m` to `b ≫ m`. -/
  braid : mul ≅ N.symmetric.braiding.bApp obj obj ≫ mul
  /-- The twist `θ`, an invertible 2-cell on the identity of `A`. -/
  twist : 𝟙 obj ≅ 𝟙 obj
  /-- The 2-cell `η`, from the identity of `A ⊗ A` to `m ≫ Δ`. -/
  eta : 𝟙 (N.monoidal.tensorObj obj obj) ⟶ mul ≫ comul
  /-- The 2-cell `ε`, from `Δ ≫ m` to the identity of `A`. -/
  epsilon : comul ≫ mul ⟶ 𝟙 obj
  /-- The dagger `η†`, from `m ≫ Δ` to the identity of `A ⊗ A`. -/
  etaDagger : mul ≫ comul ⟶ 𝟙 (N.monoidal.tensorObj obj obj)
  /-- The dagger `ε†`, from the identity of `A` to `Δ ≫ m`. -/
  epsilonDagger : 𝟙 obj ⟶ comul ≫ mul
  /-- The 2-cell `ν`, from the identity of the unit object to `u ≫ e`. -/
  nu : 𝟙 N.monoidal.tensorUnit.unit ⟶ unit ≫ counit
  /-- The 2-cell `μ`, from `e ≫ u` to the identity of `A`. -/
  mu : counit ≫ unit ⟶ 𝟙 obj
  /-- The dagger `ν†`, from `u ≫ e` to the identity of the unit object. -/
  nuDagger : unit ≫ counit ⟶ 𝟙 N.monoidal.tensorUnit.unit
  /-- The dagger `μ†`, from the identity of `A` to `e ≫ u`. -/
  muDagger : 𝟙 obj ⟶ counit ≫ unit

namespace ModularObjectData

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The left Frobeniusator `φ_l`, from `(1 ⊗ Δ) ≫ a⁻¹ ≫ (m ⊗ 1)` to `m ≫ Δ`: append `m ≫ Δ` by
`η`, apply `α` to `(m ⊗ 1) ≫ m`, cancel `a⁻¹ ≫ a`, and remove `(1 ⊗ Δ) ≫ (1 ⊗ m)` by
`1 ⊗ ε`. -/
def frobeniusatorLeft :
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
      N.monoidal.tensorHom D.mul (𝟙 D.obj) ⟶ D.mul ≫ D.comul :=
  𝟙 _ ⊗≫ (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ D.eta ⊗≫
    (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj) ◁
      D.assoc.hom ▷ D.comul ⊗≫
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom ▷
      (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul ≫ D.comul) ⊗≫
    N.monoidal.leftTensorCounit D.obj D.epsilon ▷ (D.mul ≫ D.comul) ⊗≫ 𝟙 _

/-- The composite of `ε†`, `α⁻¹` and `η†` which the left rigidity relation makes inverse to the
left Frobeniusator, from `m ≫ Δ` to `(1 ⊗ Δ) ≫ a⁻¹ ≫ (m ⊗ 1)`: insert `(1 ⊗ Δ) ≫ (1 ⊗ m)` by
`1 ⊗ ε†`, insert `a⁻¹ ≫ a`, apply `α⁻¹` to `a ≫ (1 ⊗ m) ≫ m`, and remove `m ≫ Δ` by `η†`. -/
def frobeniusatorLeftInv :
    D.mul ≫ D.comul ⟶ N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
      N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) :=
  𝟙 _ ⊗≫ N.monoidal.leftTensorUnit D.obj D.epsilonDagger ▷ (D.mul ≫ D.comul) ⊗≫
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ (N.monoidal.assocCounitIso D.obj D.obj D.obj).inv ▷
      (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul ≫ D.comul) ⊗≫
    (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj) ◁
      D.assoc.inv ▷ D.comul ⊗≫
    (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ D.etaDagger ⊗≫ 𝟙 _

/-- The right Frobeniusator `φ_r`, from `(Δ ⊗ 1) ≫ a ≫ (1 ⊗ m)` to `m ≫ Δ`: append `m ≫ Δ` by
`η`, apply `α⁻¹` to `a ≫ (1 ⊗ m) ≫ m`, and remove `(Δ ⊗ 1) ≫ (m ⊗ 1)` by `ε ⊗ 1`. -/
def frobeniusatorRight :
    N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.assocApp D.obj D.obj D.obj ≫
      N.monoidal.tensorHom (𝟙 D.obj) D.mul ⟶ D.mul ≫ D.comul :=
  𝟙 _ ⊗≫ (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.assocApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul) ◁ D.eta ⊗≫
    N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.inv ▷ D.comul ⊗≫
    N.monoidal.rightTensorCounit D.epsilon D.obj ▷ (D.mul ≫ D.comul) ⊗≫ 𝟙 _

/-- The composite of `ε†`, `α` and `η†` which the right rigidity relation makes inverse to the
right Frobeniusator, from `m ≫ Δ` to `(Δ ⊗ 1) ≫ a ≫ (1 ⊗ m)`: insert `(Δ ⊗ 1) ≫ (m ⊗ 1)` by
`ε† ⊗ 1`, apply `α` to `(m ⊗ 1) ≫ m`, and remove `m ≫ Δ` by `η†`. -/
def frobeniusatorRightInv :
    D.mul ≫ D.comul ⟶ N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫
      N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul :=
  𝟙 _ ⊗≫ N.monoidal.rightTensorUnit D.epsilonDagger D.obj ▷ (D.mul ≫ D.comul) ⊗≫
    N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.hom ▷ D.comul ⊗≫
    (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.assocApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul) ◁ D.etaDagger ⊗≫ 𝟙 _

/-- The Rigidity relations: each Frobeniusator and the composite named as its inverse compose
to identities, in both orders.

See more: bdsv-extended-3d-bordism-modular-objects p.5 -/
def RigidityLaw : Prop :=
  (D.frobeniusatorLeft ≫ D.frobeniusatorLeftInv = 𝟙 _ ∧
      D.frobeniusatorLeftInv ≫ D.frobeniusatorLeft = 𝟙 _) ∧
    D.frobeniusatorRight ≫ D.frobeniusatorRightInv = 𝟙 _ ∧
    D.frobeniusatorRightInv ≫ D.frobeniusatorRight = 𝟙 _

/-- The Ribbon relation (14): on `(1 ⊗ 1) ≫ m ≫ e`, the twist on the first factor and the twist
on the second factor give the same 2-cell. -/
def RibbonLaw : Prop :=
  tensorMap₂ N.monoidal.tensor D.twist.hom (𝟙 (𝟙 D.obj)) ▷ (D.mul ≫ D.counit) =
    tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.twist.hom ▷ (D.mul ≫ D.counit)

/-- The Biadjoint relations, eight zig-zag equations: `η`, `ε` are the unit and the counit of an
adjunction between `m` and `Δ`, and `ν`, `μ` those of an adjunction between `u` and `e`; the
daggers `ε†`, `η†` are the unit and the counit of an adjunction between `Δ` and `m`, and `μ†`,
`ν†` those of an adjunction between `e` and `u`.

See more: bdsv-extended-3d-bordism-modular-objects p.5 -/
def BiadjointLaw : Prop :=
  (leftZigzag D.eta D.epsilon = (λ_ _).hom ≫ (ρ_ _).inv ∧
      rightZigzag D.eta D.epsilon = (ρ_ _).hom ≫ (λ_ _).inv) ∧
    (leftZigzag D.nu D.mu = (λ_ _).hom ≫ (ρ_ _).inv ∧
      rightZigzag D.nu D.mu = (ρ_ _).hom ≫ (λ_ _).inv) ∧
    (leftZigzag D.epsilonDagger D.etaDagger = (λ_ _).hom ≫ (ρ_ _).inv ∧
      rightZigzag D.epsilonDagger D.etaDagger = (ρ_ _).hom ≫ (λ_ _).inv) ∧
    leftZigzag D.muDagger D.nuDagger = (λ_ _).hom ≫ (ρ_ _).inv ∧
    rightZigzag D.muDagger D.nuDagger = (ρ_ _).hom ≫ (λ_ _).inv

/-- The 2-cell on the identity of `A` which opens `Δ ≫ m` by `ε†`, acts by `x` on the first
factor and by `y` on the second factor of `A ⊗ A` between `Δ` and `m`, and closes by `ε`. -/
def bubble (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) : 𝟙 D.obj ⟶ 𝟙 D.obj :=
  D.epsilonDagger ⊗≫ D.comul ◁ (N.monoidal.tensorIdIso D.obj D.obj).inv ▷ D.mul ⊗≫
    D.comul ◁ tensorMap₂ N.monoidal.tensor x y ▷ D.mul ⊗≫
    D.comul ◁ (N.monoidal.tensorIdIso D.obj D.obj).hom ▷ D.mul ⊗≫ D.epsilon

/-- The Pivotality relations (17) and (17)z: the bubble with `μ†` followed by `μ` on the first
factor is the identity, and so is the bubble with `μ†` followed by `μ` on the second factor. -/
def PivotalityLaw : Prop :=
  D.bubble (D.muDagger ≫ D.mu) (𝟙 _) = 𝟙 _ ∧ D.bubble (𝟙 _) (D.muDagger ≫ D.mu) = 𝟙 _

/-- The Modularity relations (20) and (20)z: the bubble with the twist on one factor and the
inverse twist on the other is `μ†` followed by `μ`, for either choice of the factor carrying the
twist. -/
def ModularityLaw : Prop :=
  D.bubble D.twist.hom D.twist.inv = D.muDagger ≫ D.mu ∧
    D.bubble D.twist.inv D.twist.hom = D.muDagger ≫ D.mu

/-- The anomaly on the sphere `x₀`, a 2-cell on the sphere `u ≫ e`: the bubble with the twist on
the first factor, between the cup and the cap. -/
def anomaly : D.unit ≫ D.counit ⟶ D.unit ≫ D.counit :=
  𝟙 _ ⊗≫ D.unit ◁ D.bubble D.twist.hom (𝟙 _) ▷ D.counit ⊗≫ 𝟙 _

/-- The data `D` satisfy the relations of the ribbon presentation: Monoidal (pentagon and
triangle); Balanced (the hexagon (7), the second hexagon, the balance equation (8) and the unit
equation (9) of the twist); Rigidity; Ribbon; Biadjoint; Pivotality.

See more: bdsv-extended-3d-bordism-modular-objects p.4
See more: bdsv-extended-3d-bordism-modular-objects p.6
Convention: both hexagons are imposed (p.5 drops the second, which the others do not imply); the Inverses relations are carried by the isomorphisms of the data; the coherence cells left implicit by the source are those of `N`: pentagonator, 2-unitor, `R`, `S`, syllepsis, tensor structure cells. -/
def IsRibbon : Prop :=
  Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc ∧
    Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit D.rightUnit ∧
    BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid ∧
    BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid ∧
    BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist ∧
    D.unit ◁ D.twist.hom = 𝟙 _ ∧
    D.RigidityLaw ∧ D.RibbonLaw ∧ D.BiadjointLaw ∧ D.PivotalityLaw

/-- The data `D` form a *modular object* in `N`: they satisfy the relations of the ribbon
presentation, the second hexagon equation and the two Modularity relations.

See more: bdsv-extended-3d-bordism-modular-objects p.1
See more: bdsv-extended-3d-bordism-modular-objects p.7 -/
def IsModular : Prop :=
  D.IsRibbon ∧ D.ModularityLaw

/-- The data `D` form an *anomaly-free modular object* in `N`: a modular object whose anomaly on
the sphere is the identity.  The anomaly is the same with the twist on the first or on the second
factor of the torus: `ModularPresentationSanity.anomaly_eq_of_ribbonLaw`.

See more: bdsv-extended-3d-bordism-modular-objects p.1
See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.25
Convention: the twist of the anomaly is put on the first factor; by the Ribbon relation the second factor gives the same 2-cell on the sphere. -/
def IsAnomalyFree : Prop :=
  D.IsModular ∧ D.anomaly = 𝟙 _

end ModularObjectData

namespace RibbonGen₂

open RibbonGen₁

/-- The parallel pairs of paragraphs in the generators of the ribbon presentation: two binary
words, two sentences between them and two paragraphs between the sentences. -/
abbrev ParallelPair : Type u :=
  Σ (v w : FreeMonoidalCategory PUnit.{u + 1}) (f g : BinarySentence RibbonGen₁.{u} v w),
    Paragraph RibbonGen₂.{u} f g × Paragraph RibbonGen₂.{u} f g

/-- The paragraph on the identity sentence of `A ⊗ A` which acts by the paragraph `x` on the
first factor and by `y` on the second: the tensor product `x ⊗ y`, between the structure symbol
comparing the identity of `A ⊗ A` with the tensor product of the identities and its formal
inverse. -/
def tensorLoop (x y : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u} (one (A.tensor A)) (one (A.tensor A)) :=
  .cons (.word (.symInv (.tensorUnit A A)))
    (.cons (.tensor x y) (.single (.word (.sym (.tensorUnit A A)))))

/-- The bubble paragraph on the identity sentence of `A`: open `m ∘ Δ` by `ε†`, act by `x` on
the first factor and by `y` on the second factor of `A ⊗ A` between `Δ` and `m`, and close by
`ε`.  The unit symbols between the steps insert and remove the identity sentence of `A ⊗ A`. -/
def bubble (x y : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u} (one A) (one A) :=
  .cons (.word (.gen epsilon))
    (.cons (.hcomp (.ofSym (.rightUnitComp m)) (.idCell Δ))
      (.cons (.hcomp (.hcomp (.idCell m) (tensorLoop x y)) (.idCell Δ))
        (.cons (.hcomp (.ofSymInv (.rightUnitComp m)) (.idCell Δ))
          (.ofGen epsilonDagger))))

/-- The paragraph `μ†` followed by `μ`, on the identity sentence of `A`. -/
def muLoop : Paragraph RibbonGen₂.{u} (one A) (one A) :=
  .cons (.word (.gen mu)) (.ofGen muDagger)

/-- The Monoidal and Balanced relations of the ribbon presentation: the pentagon equation (5) of the
associator, the unit equation (6) of the associator and the two unitors, the hexagon equation (7),
the balance equation (8) and the unit equation (9) of `θ ∗ 1_u`.  If `secondHexagon` holds, the
second hexagon equation is listed after the first.  The reassociations, unit and tensor cells,
naturality cells, the interchange, the pentagonator, the middle 2-unitor, the hexagonators `R`, `S`
and the syllepsis are written out. -/
def balancedRelations (secondHexagon : Bool := true) : List ParallelPair.{u} :=
  let aMid : BinarySentence RibbonGen₁.{u} ((A.tensor (A.tensor A)).tensor A)
      (A.tensor ((A.tensor A).tensor A)) :=
    .word (.sym (.assoc A (A.tensor A) A))
  let aLeft : BinarySentence RibbonGen₁.{u} (((A.tensor A).tensor A).tensor A)
      ((A.tensor A).tensor (A.tensor A)) :=
    .word (.sym (.assoc (A.tensor A) A A))
  let aRight : BinarySentence RibbonGen₁.{u} ((A.tensor A).tensor (A.tensor A))
      (A.tensor (A.tensor (A.tensor A))) :=
    .word (.sym (.assoc A A (A.tensor A)))
  let aUnit : BinarySentence RibbonGen₁.{u} ((A.tensor .unit).tensor A)
      (A.tensor (FreeMonoidalCategory.unit.tensor A)) :=
    .word (.sym (.assoc A .unit A))
  let rUnit : BinarySentence RibbonGen₁.{u} A
      (A.tensor .unit) :=
    .word (.sym (.rightUnitor A))
  let σBig : BinarySentence RibbonGen₁.{u} (A.tensor (A.tensor A))
      ((A.tensor A).tensor A) :=
    .word (.sym (.braid A (A.tensor A)))
  let seq := fun {v w : FreeMonoidalCategory PUnit.{u + 1}}
      {f g h : BinarySentence RibbonGen₁.{u} v w}
      (p : Paragraph RibbonGen₂.{u} f g) (q : Paragraph RibbonGen₂.{u} g h) => q.append p
  let tensorCompLeftHom := fun {b c d : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinarySentence RibbonGen₁.{u} b c) (y : BinarySentence RibbonGen₁.{u} c d) =>
    (seq ((Paragraph.ofSymInv (.rightUnitComp (one A))).tensor (.idCell (y.comp x)))
        (.ofSymInv (.tensorator (one A) y (one A) x)) :
      Paragraph RibbonGen₂.{u} ((one A).tensor (y.comp x))
        (((one A).tensor y).comp ((one A).tensor x)))
  let tensorCompLeftInv := fun {b c d : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinarySentence RibbonGen₁.{u} b c) (y : BinarySentence RibbonGen₁.{u} c d) =>
    (seq (.ofSym (.tensorator (one A) y (one A) x))
        ((Paragraph.ofSym (.rightUnitComp (one A))).tensor (.idCell (y.comp x))) :
      Paragraph RibbonGen₂.{u} (((one A).tensor y).comp ((one A).tensor x))
        ((one A).tensor (y.comp x)))
  let tensorCompRightHom := fun {b c d : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinarySentence RibbonGen₁.{u} b c) (y : BinarySentence RibbonGen₁.{u} c d) =>
    (seq ((Paragraph.idCell (y.comp x)).tensor (.ofSymInv (.rightUnitComp (one A))))
        (.ofSymInv (.tensorator y (one A) x (one A))) :
      Paragraph RibbonGen₂.{u} ((y.comp x).tensor (one A))
        ((y.tensor (one A)).comp (x.tensor (one A))))
  let tensorCompRightInv := fun {b c d : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinarySentence RibbonGen₁.{u} b c) (y : BinarySentence RibbonGen₁.{u} c d) =>
    (seq (.ofSym (.tensorator y (one A) x (one A)))
        ((Paragraph.idCell (y.comp x)).tensor (.ofSym (.rightUnitComp (one A)))) :
      Paragraph RibbonGen₂.{u} ((y.tensor (one A)).comp (x.tensor (one A)))
        ((y.comp x).tensor (one A)))
  let interchange : Paragraph RibbonGen₂.{u}
        (((one A).tensor m).comp (m.tensor ((one A).tensor (one A))))
        ((m.tensor (one A)).comp (((one A).tensor (one A)).tensor m)) :=
    seq (Paragraph.whiskerLeft ((one A).tensor m)
        ((Paragraph.idCell m).tensor (.ofSymInv (.tensorUnit A A)))) <|
    seq (.ofSym (.tensorator (one A) m m (one (A.tensor A)))) <|
    seq ((seq (Paragraph.ofSym (.leftUnitComp m)) (.ofSymInv (.rightUnitComp m))).tensor
        (seq (Paragraph.ofSym (.rightUnitComp m)) (.ofSymInv (.leftUnitComp m)))) <|
    seq (.ofSymInv (.tensorator m (one A) (one (A.tensor A)) m)) <|
    Paragraph.whiskerLeft (m.tensor (one A))
      ((Paragraph.ofSym (.tensorUnit A A)).tensor (.idCell m))
  let pentagonLeft : Paragraph RibbonGen₂.{u}
        ((m.comp (m.tensor (one A))).comp ((m.tensor (one A)).tensor (one A)))
        ((((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m))).comp aRight).comp
          aLeft) :=
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft m (tensorCompRightInv (m.tensor (one A)) m)) <|
    seq (Paragraph.whiskerLeft m ((Paragraph.ofGen .alpha).tensor (.idCell (one A)))) <|
    seq (Paragraph.whiskerLeft m (tensorCompRightHom a (m.comp ((one A).tensor m)))) <|
    seq (Paragraph.whiskerLeft m (.whiskerRight (tensorCompRightHom ((one A).tensor m) m)
        (a.tensor (one A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (a.tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.ofGen .alpha) ((((one A).tensor m).tensor (one A)).comp
        (a.tensor (one A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (a.tensor (one A))) <|
    seq (Paragraph.whiskerRight (.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv
        (.assocNat (one A) m (one A)))) (a.tensor (one A))) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (a.tensor (one A))) <|
    seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) aMid) (a.tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftInv (m.tensor (one A)) m))
        (aMid.comp (a.tensor (one A)))) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.idCell (one A)).tensor (.ofGen
        .alpha))) (aMid.comp (a.tensor (one A)))) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftHom a (m.comp
        ((one A).tensor m)))) (aMid.comp (a.tensor (one A)))) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m (.whiskerRight (tensorCompLeftHom
        ((one A).tensor m) m) ((one A).tensor a))) (aMid.comp (a.tensor (one A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aMid) (a.tensor
        (one A))) <|
    seq (.whiskerRight (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _))
        ((one A).tensor a)) aMid) (a.tensor (one A))) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (a.tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft ((m.comp ((one A).tensor m)).comp ((one A).tensor
        ((one A).tensor m))) (.ofSym (.pentagonator A A A A))) <|
    .ofSymInv (.assocComp _ _ _)
  let pentagonRight : Paragraph RibbonGen₂.{u}
        ((m.comp (m.tensor (one A))).comp ((m.tensor (one A)).tensor (one A)))
        ((((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m))).comp aRight).comp
          aLeft) :=
    seq (Paragraph.whiskerRight (.ofGen .alpha) ((m.tensor (one A)).tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.assocNat m (one A)
        (one A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) aLeft) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m interchange) aLeft) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aLeft) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.ofGen .alpha) ((((one A).tensor
        (one A)).tensor m).comp aLeft)) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) aLeft) <|
    seq (Paragraph.whiskerRight (.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv
        (.assocNat (one A) (one A) m))) aLeft) <|
    .whiskerRight (.ofSymInv (.assocComp _ _ _)) aLeft
  let middleUnitor : Paragraph RibbonGen₂.{u} (((one A).tensor l).comp aUnit)
        (rInv.tensor (one A)) :=
    seq (.ofSymInv (.rightUnitComp _)) <|
    seq (Paragraph.whiskerLeft (((one A).tensor l).comp aUnit)
      (seq (.ofSym (.tensorUnit (A.tensor .unit) A)) <|
        seq ((Paragraph.ofSymInv (.counit (.rightUnitor A))).tensor
          (.ofSymInv (.rightUnitComp (one A)))) <|
        .ofSymInv (.tensorator rUnit (one A) rInv (one A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight
      (seq (Paragraph.ofSym (.middleUnitor A A)) <|
        seq (.ofSym (.tensorUnit A A)) <|
        seq ((Paragraph.ofSym (.unit (.rightUnitor A))).tensor
          (.ofSymInv (.rightUnitComp (one A)))) <|
        .ofSymInv (.tensorator rInv (one A) rUnit (one A)))
      (rInv.tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft (rInv.tensor (one A))
      (seq (.ofSym (.tensorator rUnit (one A) rInv (one A))) <|
        seq ((Paragraph.ofSym (.counit (.rightUnitor A))).tensor
          (.ofSym (.rightUnitComp (one A)))) <|
        .ofSymInv (.tensorUnit (A.tensor .unit) A))) <|
    .ofSym (.rightUnitComp _)
  let triangleLeft : Paragraph RibbonGen₂.{u}
        ((m.comp (m.tensor (one A))).comp (((one A).tensor RibbonGen₁.u).tensor (one A)))
        (m.comp (rInv.tensor (one A))) :=
    seq (Paragraph.whiskerRight (.ofGen .alpha) (((one A).tensor RibbonGen₁.u).tensor
        (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.assocNat
        (one A) RibbonGen₁.u (one A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) aUnit) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftInv (RibbonGen₁.u.tensor
        (one A)) m)) aUnit) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.idCell (one A)).tensor (.ofGen
        .lam))) aUnit) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    Paragraph.whiskerLeft m middleUnitor
  let triangleRight : Paragraph RibbonGen₂.{u}
        ((m.comp (m.tensor (one A))).comp (((one A).tensor RibbonGen₁.u).tensor (one A)))
        (m.comp (rInv.tensor (one A))) :=
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft m (tensorCompRightInv ((one A).tensor RibbonGen₁.u) m)) <|
    Paragraph.whiskerLeft m ((Paragraph.ofGen .rho).tensor (.idCell (one A)))
  let hexagonLeft : Paragraph RibbonGen₂.{u}
        (m.comp (m.tensor (one A)))
        ((((m.comp ((one A).tensor m)).comp a).comp σBig).comp a) :=
    seq (Paragraph.ofGen .alpha) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.ofGen .beta) (((one A).tensor m).comp a)) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) a) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m (.ofSymInv (.braidNat (one A) m))) a) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) a) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.ofGen .alpha) (σBig.comp a)) <|
    .ofSymInv (.assocComp _ _ _)
  let hexagonRight : Paragraph RibbonGen₂.{u}
        (m.comp (m.tensor (one A)))
        ((((m.comp ((one A).tensor m)).comp a).comp σBig).comp a) :=
    seq (Paragraph.whiskerLeft m ((Paragraph.ofGen .beta).tensor (.idCell (one A)))) <|
    seq (Paragraph.whiskerLeft m (tensorCompRightHom σ m)) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.ofGen .alpha) (σ.tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.idCell (one A)).tensor (.ofGen
        .beta))) (a.comp (σ.tensor (one A)))) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftHom σ m)) (a.comp (σ.tensor
        (one A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) a) (σ.tensor (one A))) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (σ.tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.hexR A A A))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    .whiskerRight (.ofSymInv (.assocComp _ _ _)) a
  let aInv : BinarySentence RibbonGen₁.{u} (A.tensor (A.tensor A))
      ((A.tensor A).tensor A) :=
    .word (.symInv (.assoc A A A))
  let σPair : BinarySentence RibbonGen₁.{u} ((A.tensor A).tensor A)
      (A.tensor (A.tensor A)) :=
    .word (.sym (.braid (A.tensor A) A))
  let alphaAcross : Paragraph RibbonGen₂.{u} (m.comp ((one A).tensor m))
        ((m.comp (m.tensor (one A))).comp aInv) :=
    seq (.ofSymInv (.rightUnitComp _)) <|
    seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv
        (.counit (.assoc A A A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    .whiskerRight (.ofGen .alphaInv) aInv
  let hexagonLeft' : Paragraph RibbonGen₂.{u}
        (m.comp ((one A).tensor m))
        ((((m.comp (m.tensor (one A))).comp aInv).comp σPair).comp aInv) :=
    seq alphaAcross <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.ofGen .beta) ((m.tensor (one A)).comp aInv)) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) aInv) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m (.ofSymInv (.braidNat m (one A)))) aInv) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight alphaAcross (σPair.comp aInv)) <|
    .ofSymInv (.assocComp _ _ _)
  let hexagonRight' : Paragraph RibbonGen₂.{u}
        (m.comp ((one A).tensor m))
        ((((m.comp (m.tensor (one A))).comp aInv).comp σPair).comp aInv) :=
    seq (Paragraph.whiskerLeft m ((Paragraph.idCell (one A)).tensor (.ofGen .beta))) <|
    seq (Paragraph.whiskerLeft m (tensorCompLeftHom σ m)) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight alphaAcross ((one A).tensor σ)) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.ofGen .beta).tensor (.idCell
        (one A)))) (aInv.comp ((one A).tensor σ))) <|
    seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompRightHom σ m))
        (aInv.comp ((one A).tensor σ))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv)
        ((one A).tensor σ)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) ((one A).tensor σ)) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft (m.comp (m.tensor (one A))) (.ofSymInv (.hexS A A A))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    .whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv
  let balanceLeft : Paragraph RibbonGen₂.{u}
        m m :=
    seq (Paragraph.ofSymInv (.leftUnitComp m)) <|
    seq (Paragraph.whiskerRight (.ofGen .theta) m) <|
    Paragraph.ofSym (.leftUnitComp m)
  let balanceRight : Paragraph RibbonGen₂.{u}
        m m :=
    seq (Paragraph.ofSymInv (.rightUnitComp m)) <|
    seq (Paragraph.whiskerLeft m (.ofSym (.tensorUnit A A))) <|
    seq (Paragraph.whiskerLeft m ((Paragraph.ofGen .theta).tensor (.ofGen .theta))) <|
    seq (Paragraph.whiskerLeft m (.ofSymInv (.tensorUnit A A))) <|
    seq (Paragraph.ofSym (.rightUnitComp m)) <|
    seq (Paragraph.ofGen .beta) <|
    seq (Paragraph.whiskerRight (.ofGen .beta) σ) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft m (.ofSymInv (.syllepsis A A))) <|
    Paragraph.ofSym (.rightUnitComp m)
  [⟨_, _, _, _, pentagonLeft, pentagonRight⟩, ⟨_, _, _, _, triangleLeft, triangleRight⟩,
    ⟨_, _, _, _, hexagonLeft, hexagonRight⟩] ++
    (if secondHexagon then [⟨_, _, _, _, hexagonLeft', hexagonRight'⟩] else []) ++
    [⟨_, _, _, _, balanceLeft, balanceRight⟩,
      ⟨_, _, _, _, Paragraph.whiskerRight (.ofGen theta) RibbonGen₁.u, .idCell _⟩]

/-- The thirty relations of the ribbon presentation, each a pair of paragraphs between the same
two sentences, and, if `secondHexagon` holds, the second hexagon equation.

* Inverses: `ω` followed by `ω⁻¹`, and `ω⁻¹` followed by `ω`, for `ω` among `α`, `λ`, `ρ`, `β`,
  `θ`.
* Monoidal: the pentagon equation and the triangle equation.
* Balanced: the hexagon (7), the balance equation (8) and the unit equation (9) of `θ ∗ 1_u`.
* Rigidity: each Frobeniusator and the composite named as its inverse compose to identities, in
  both orders.
* Ribbon (14): the twist on the first factor and the twist on the second factor, before `e ∘ m`.
* Biadjoint: the zig-zag relations of `(η, ε)`, `(ν, μ)`, `(ε†, η†)` and `(μ†, ν†)`.
* Pivotality (17) and (17)z: the bubble with `μ†` followed by `μ` on the first factor, and the
  one with them on the second factor, are related to the identity. -/
def relations (secondHexagon : Bool := true) : List ParallelPair.{u} :=
  let aInv : BinarySentence RibbonGen₁.{u} (A.tensor (A.tensor A))
      ((A.tensor A).tensor A) :=
    .word (.symInv (.assoc A A A))
  let seq := fun {v w : FreeMonoidalCategory PUnit.{u + 1}}
      {f g h : BinarySentence RibbonGen₁.{u} v w}
      (p : Paragraph RibbonGen₂.{u} f g) (q : Paragraph RibbonGen₂.{u} g h) => q.append p
  let tensorCompLeftHom := fun {b c d : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinarySentence RibbonGen₁.{u} b c) (y : BinarySentence RibbonGen₁.{u} c d) =>
    (seq ((Paragraph.ofSymInv (.rightUnitComp (one A))).tensor (.idCell (y.comp x)))
        (.ofSymInv (.tensorator (one A) y (one A) x)) :
      Paragraph RibbonGen₂.{u} ((one A).tensor (y.comp x))
        (((one A).tensor y).comp ((one A).tensor x)))
  let tensorCompLeftInv := fun {b c d : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinarySentence RibbonGen₁.{u} b c) (y : BinarySentence RibbonGen₁.{u} c d) =>
    (seq (.ofSym (.tensorator (one A) y (one A) x))
        ((Paragraph.ofSym (.rightUnitComp (one A))).tensor (.idCell (y.comp x))) :
      Paragraph RibbonGen₂.{u} (((one A).tensor y).comp ((one A).tensor x))
        ((one A).tensor (y.comp x)))
  let tensorCompRightHom := fun {b c d : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinarySentence RibbonGen₁.{u} b c) (y : BinarySentence RibbonGen₁.{u} c d) =>
    (seq ((Paragraph.idCell (y.comp x)).tensor (.ofSymInv (.rightUnitComp (one A))))
        (.ofSymInv (.tensorator y (one A) x (one A))) :
      Paragraph RibbonGen₂.{u} ((y.comp x).tensor (one A))
        ((y.tensor (one A)).comp (x.tensor (one A))))
  let tensorCompRightInv := fun {b c d : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinarySentence RibbonGen₁.{u} b c) (y : BinarySentence RibbonGen₁.{u} c d) =>
    (seq (.ofSym (.tensorator y (one A) x (one A)))
        ((Paragraph.idCell (y.comp x)).tensor (.ofSym (.rightUnitComp (one A)))) :
      Paragraph RibbonGen₂.{u} ((y.tensor (one A)).comp (x.tensor (one A)))
        ((y.comp x).tensor (one A)))
  let frobeniusatorLeft : Paragraph RibbonGen₂.{u}
        (((m.tensor (one A)).comp aInv).comp ((one A).tensor Δ)) (Δ.comp m) :=
    seq (Paragraph.ofSymInv (.leftUnitComp _)) <|
    seq (Paragraph.whiskerRight (.ofGen .eta) (((m.tensor (one A)).comp aInv).comp
        ((one A).tensor Δ))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) ((one A).tensor Δ)) <|
    seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) aInv) ((one A).tensor Δ)) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.whiskerLeft Δ (.ofGen .alpha)) (aInv.comp
        ((one A).tensor Δ))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv)
        ((one A).tensor Δ)) <|
    seq (.whiskerRight (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) a) aInv)
        ((one A).tensor Δ)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) ((one A).tensor Δ)) <|
    seq (Paragraph.whiskerRight (.whiskerLeft ((Δ.comp m).comp ((one A).tensor m)) (.ofSym
        (.counit (.assoc A A A)))) ((one A).tensor Δ)) <|
    seq (.whiskerRight (.ofSym (.rightUnitComp _)) ((one A).tensor Δ)) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) (tensorCompLeftInv Δ m)) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) ((Paragraph.idCell (one A)).tensor (.ofGen
        .epsilon))) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) (.ofSymInv (.tensorUnit A A))) <|
    Paragraph.ofSym (.rightUnitComp _)
  let frobeniusatorLeftInv : Paragraph RibbonGen₂.{u}
        (Δ.comp m) (((m.tensor (one A)).comp aInv).comp ((one A).tensor Δ)) :=
    seq (Paragraph.ofSymInv (.rightUnitComp _)) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) (.ofSym (.tensorUnit A A))) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) ((Paragraph.idCell (one A)).tensor (.ofGen
        .epsilonDagger))) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) (tensorCompLeftHom Δ m)) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSymInv (.rightUnitComp _)) ((one A).tensor Δ)) <|
    seq (Paragraph.whiskerRight (.whiskerLeft ((Δ.comp m).comp ((one A).tensor m)) (.ofSymInv
        (.counit (.assoc A A A)))) ((one A).tensor Δ)) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) ((one A).tensor Δ)) <|
    seq (.whiskerRight (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) a) aInv)
        ((one A).tensor Δ)) <|
    seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) aInv) ((one A).tensor Δ)) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.whiskerLeft Δ (.ofGen .alphaInv)) (aInv.comp
        ((one A).tensor Δ))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv)
        ((one A).tensor Δ)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) ((one A).tensor Δ)) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.ofGen .etaDagger) (((m.tensor (one A)).comp aInv).comp
        ((one A).tensor Δ))) <|
    Paragraph.ofSym (.leftUnitComp _)
  let frobeniusatorRight : Paragraph RibbonGen₂.{u}
        ((((one A).tensor m).comp a).comp (Δ.tensor (one A))) (Δ.comp m) :=
    seq (Paragraph.ofSymInv (.leftUnitComp _)) <|
    seq (Paragraph.whiskerRight (.ofGen .eta) ((((one A).tensor m).comp a).comp (Δ.tensor
        (one A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (Δ.tensor (one A))) <|
    seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) a) (Δ.tensor (one A))) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (Δ.tensor (one A))) <|
    seq (Paragraph.whiskerRight (.whiskerLeft Δ (.ofGen .alphaInv)) (Δ.tensor (one A))) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (Δ.tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) (tensorCompRightInv Δ m)) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) ((Paragraph.ofGen .epsilon).tensor (.idCell
        (one A)))) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) (.ofSymInv (.tensorUnit A A))) <|
    Paragraph.ofSym (.rightUnitComp _)
  let frobeniusatorRightInv : Paragraph RibbonGen₂.{u}
        (Δ.comp m) ((((one A).tensor m).comp a).comp (Δ.tensor (one A))) :=
    seq (Paragraph.ofSymInv (.rightUnitComp _)) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) (.ofSym (.tensorUnit A A))) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) ((Paragraph.ofGen .epsilonDagger).tensor (.idCell
        (one A)))) <|
    seq (Paragraph.whiskerLeft (Δ.comp m) (tensorCompRightHom Δ m)) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (Δ.tensor (one A))) <|
    seq (Paragraph.whiskerRight (.whiskerLeft Δ (.ofGen .alpha)) (Δ.tensor (one A))) <|
    seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (Δ.tensor (one A))) <|
    seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) a) (Δ.tensor (one A))) <|
    seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (Δ.tensor (one A))) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerRight (.ofGen .etaDagger) ((((one A).tensor m).comp a).comp
        (Δ.tensor (one A)))) <|
    Paragraph.ofSym (.leftUnitComp _)
  let inversePair := fun {v w : FreeMonoidalCategory PUnit.{u + 1}}
      {f g : BinarySentence RibbonGen₁.{u} v w} (x : RibbonGen₂ f g) (y : RibbonGen₂ g f) =>
    ([⟨v, w, f, f, .cons (.word (.gen y)) (.ofGen x), .idCell f⟩,
      ⟨v, w, g, g, .cons (.word (.gen x)) (.ofGen y), .idCell g⟩] : List ParallelPair.{u})
  let zigzags := fun {v w : FreeMonoidalCategory PUnit.{u + 1}}
      (f : BinarySentence RibbonGen₁.{u} v w) (g : BinarySentence RibbonGen₁.{u} w v)
      (unit : RibbonGen₂ (one v) (g.comp f)) (counit : RibbonGen₂ (f.comp g) (one w)) =>
    ([⟨_, _, _, _, .cons (.hcomp (.ofGen counit) (.idCell f))
          (.cons (.word (.symInv (.assocComp f g f))) (.hcomp (.idCell f) (.ofGen unit))),
        .cons (.word (.symInv (.leftUnitComp f))) (.ofSym (.rightUnitComp f))⟩,
      ⟨_, _, _, _, .cons (.hcomp (.idCell g) (.ofGen counit))
          (.cons (.word (.sym (.assocComp g f g))) (.hcomp (.ofGen unit) (.idCell g))),
        .cons (.word (.symInv (.rightUnitComp g))) (.ofSym (.leftUnitComp g))⟩] :
      List ParallelPair.{u})
  inversePair alpha alphaInv ++ inversePair lam lamInv ++ inversePair rho rhoInv ++
    inversePair beta betaInv ++ inversePair theta thetaInv ++
    balancedRelations secondHexagon ++
    [⟨_, _, _, _, seq frobeniusatorLeft frobeniusatorLeftInv, Paragraph.idCell _⟩,
      ⟨_, _, _, _, seq frobeniusatorLeftInv frobeniusatorLeft, Paragraph.idCell _⟩,
      ⟨_, _, _, _, seq frobeniusatorRight frobeniusatorRightInv, Paragraph.idCell _⟩,
      ⟨_, _, _, _, seq frobeniusatorRightInv frobeniusatorRight, Paragraph.idCell _⟩,
      ⟨_, _, _, _,
        Paragraph.whiskerLeft (e.comp m) (Paragraph.tensor (.ofGen theta) (.idCell (one A))),
        Paragraph.whiskerLeft (e.comp m) (Paragraph.tensor (.idCell (one A)) (.ofGen theta))⟩] ++
    zigzags m Δ eta epsilon ++ zigzags RibbonGen₁.u e nu mu ++
    zigzags Δ m epsilonDagger etaDagger ++ zigzags e RibbonGen₁.u muDagger nuDagger ++
    [⟨A, A, one A, one A, bubble muLoop (.idCell (one A)), .idCell (one A)⟩,
      ⟨A, A, one A, one A, bubble (.idCell (one A)) muLoop, .idCell (one A)⟩]

end RibbonGen₂

/-- The *ribbon presentation* `R`: the generators are one object `A`, the pants, the copants,
the cup and the cap, and the eighteen 2-morphisms `α`, `λ`, `ρ`, `β`, `θ` with their formal
inverses and `η`, `ε`, `ν`, `μ` with their daggers; the relations are the pairs of paragraphs of
`RibbonGen₂.relations`: Inverses, Monoidal, Balanced, Rigidity, Ribbon, Biadjoint and Pivotality.
Balanced has one hexagon equation; the second one is not imposed, and it does not follow
(`Supplements.exists_oneHexagon_model_secondHexagon_ne`).

See more: standard textbooks
See more: bdsv-extended-3d-bordism-modular-objects p.3
See more: bdsv-extended-3d-bordism-modular-objects p.4
Convention: weak syntax, not quasistrict: coherence cells are written out. The one hexagon of the source; the second one does not follow (`exists_oneHexagon_model_not_balanced`). -/
def ribbonPresentation : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := ribbonComputad
  rel {v w f g} p q := (⟨v, w, f, g, p, q⟩ : RibbonGen₂.ParallelPair) ∈ RibbonGen₂.relations false

namespace RibbonGen₂

open RibbonGen₁

/-- The paragraph `x` between sentences from `A` to `A`, as an atom on the sphere: whiskered by
the cap `e` after it and by the cup `u` before it. -/
abbrev inSphere {f g : BinarySentence RibbonGen₁.{u} A A} (x : Paragraph RibbonGen₂.{u} f g) :
    Paragraph.Atom RibbonGen₂.{u} ((e.comp f).comp u) ((e.comp g).comp u) :=
  .hcomp (.single (.hcomp (.single (.word (.sym (.id e)))) x)) (.single (.word (.sym (.id u))))

/-- The twist `θ` on the first factor of `A ⊗ A`, between the copants and the pants: a paragraph
on the handle `m ∘ Δ`.  The unit symbols insert and remove the identity sentence of `A ⊗ A`. -/
def handleTwist : Paragraph RibbonGen₂.{u} (m.comp Δ) (m.comp Δ) :=
  .cons (.hcomp (.single (.word (.sym (.rightUnitComp m)))) (.single (.word (.sym (.id Δ)))))
    (.cons (.hcomp
        (.single (.hcomp (.single (.word (.sym (.id m))))
          (tensorLoop (.single (.word (.gen theta))) (.single (.word (.sym (.id (one A))))))))
        (.single (.word (.sym (.id Δ)))))
      (.single
        (.hcomp (.single (.word (.symInv (.rightUnitComp m)))) (.single (.word (.sym (.id Δ)))))))

/-- The anomaly paragraph `x₀`, on the sphere `e ∘ u`: first `ε†` between the cup and the cap,
which opens the sphere to the torus `e ∘ (m ∘ Δ) ∘ u`, then the twist `θ` on the handle, then `ε`
between the cup and the cap, which closes the torus to the sphere.  The unit symbols before and
after these three steps insert and remove the identity sentence of `A`.  As in every paragraph,
the step written last is applied first. -/
def anomaly : Paragraph RibbonGen₂.{u} (e.comp u) (e.comp u) :=
  .cons (.hcomp (.single (.word (.sym (.rightUnitComp e)))) (.single (.word (.sym (.id u)))))
    (.cons (inSphere (.single (.word (.gen epsilon))))
      (.cons (inSphere handleTwist)
        (.cons (inSphere (.single (.word (.gen epsilonDagger))))
          (.single
            (.hcomp (.single (.word (.symInv (.rightUnitComp e))))
              (.single (.word (.sym (.id u)))))))))

/-- The two Modularity relations, as a relation on paragraphs: `p` and `q` are the two sides of
the Modularity relation (20), the bubble paragraph with `θ` on the first factor and `θ⁻¹` on the
second and the paragraph `μ†` followed by `μ`; or they are the two sides of its rotation about
the `z`-axis, the bubble paragraph with `θ⁻¹` on the first factor and `θ` on the second and the
paragraph `μ†` followed by `μ`. -/
def Modularity {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} (p q : Paragraph RibbonGen₂.{u} f g) : Prop :=
  (⟨v, w, f, g, p, q⟩ : ParallelPair) =
      ⟨A, A, one A, one A, bubble (.ofGen theta) (.ofGen thetaInv), muLoop⟩ ∨
    (⟨v, w, f, g, p, q⟩ : ParallelPair) =
      ⟨A, A, one A, one A, bubble (.ofGen thetaInv) (.ofGen theta), muLoop⟩

/-- The Anomaly-freeness relation, as a relation on paragraphs: `p` and `q` are the anomaly
paragraph and the identity paragraph of the sphere `e ∘ u`. -/
def AnomalyFreeness {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} (p q : Paragraph RibbonGen₂.{u} f g) : Prop :=
  (⟨v, w, f, g, p, q⟩ : ParallelPair) =
    ⟨.unit, .unit, e.comp u, e.comp u, anomaly, .single (.word (.sym (.id (e.comp u))))⟩

end RibbonGen₂

/-- The *modular presentation* `M`: the generators and the relations of the ribbon presentation `R`,
together with two more relations, the Modularity relation and its rotation about the `z`-axis: the
bubble of `ε†` and `ε` with the twist `θ` on one factor and `θ⁻¹` on the other is related to `μ†`
followed by `μ`. Values for the generators satisfy these relations and the second hexagon equation
exactly when they form a modular object: `BordismPresentation.forall_modularRel_iff`.

See more: standard textbooks
See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-modular-categories-bordism p.19
Convention: weak syntax, not quasistrict: coherence cells are written out. -/
def modularPresentation : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := ribbonComputad
  rel p q := ribbonPresentation.rel p q ∨ RibbonGen₂.Modularity p q

/-- The *anomaly-free modular presentation* `O`: the generators and the relations of the modular
presentation `M`, together with one more relation, Anomaly-freeness: the anomaly on the sphere `x₀`,
built from `ε†`, the twist `θ` and `ε` between the cup and the cap, is related to the identity of
the sphere `e ∘ u`.  If `secondHexagon` holds, which is the default, the second hexagon equation for
the braiding, the fourth of the balanced relations, is a relation as well, though `M` does not have
it.  It does not follow from the others (`Supplements.exists_oneHexagon_model_secondHexagon_ne`),
and without it the bordisms which the generators stand for do not present the oriented bordism
bicategory (`Supplements.not_isBiequivalence_of_secondHexagon`).  Data in a symmetric monoidal
bicategory satisfy these relations exactly when they satisfy the equations of the source,
`ModularObjectData.IsAnomalyFree`, in the language of that bicategory:
`BordismPresentation.forall_rel_iff`.

See more: standard textbooks
See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.25
Convention: By default the second hexagon is a relation too (entries p.12083), though `M` lacks it: as we read the source, it is left out as redundant, but as we formalise it, without it bordisms do not present `Bord`. `false`: the source's list. Weak syntax, not quasistrict. `x₀` has `θ` on the first factor; by Ribbon, the second gives the same. -/
def anomalyFreeModularPresentation (secondHexagon : Bool := true) :
    SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := ribbonComputad
  rel {v w f g} p q :=
    ribbonPresentation.rel p q ∨
      (secondHexagon ∧
        (⟨v, w, f, g, p, q⟩ : RibbonGen₂.ParallelPair) = RibbonGen₂.balancedRelations[3]) ∨
      RibbonGen₂.Modularity p q ∨ RibbonGen₂.AnomalyFreeness p q

end CategoryTheory.Bicategory
