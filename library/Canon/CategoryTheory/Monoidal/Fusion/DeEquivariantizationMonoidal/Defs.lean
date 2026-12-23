import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ModEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits
  CategoryTheory.Idempotents

namespace CategoryTheory.CentralCommAlgebra

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (𝔸 : CentralCommAlgebra D)

/-- The right action `M ⊗ A → A ⊗ M → M` of `A` on an `A`-module `M` (inverse half-braiding of
`A ∈ Z(D)`, then `smul`). See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered.
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
def rightAct (M : Mod D 𝔸.obj.1) : M.X ⊗ 𝔸.obj.1 ⟶ M.X :=
  (𝔸.obj.2.β M.X).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)

/-- The first map `ma ⊗ n` of the pair `(M₁ ⊗ A) ⊗ M₂ ⇉ M₁ ⊗ M₂` of (68).
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
abbrev pairL (M₁ M₂ : Mod D 𝔸.obj.1) : (M₁.X ⊗ 𝔸.obj.1) ⊗ M₂.X ⟶ M₁.X ⊗ M₂.X :=
  𝔸.rightAct M₁ ▷ M₂.X

/-- The second map `m ⊗ an` of the pair of (68).
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
abbrev pairR (M₁ M₂ : Mod D 𝔸.obj.1) : (M₁.X ⊗ 𝔸.obj.1) ⊗ M₂.X ⟶ M₁.X ⊗ M₂.X :=
  (α_ M₁.X 𝔸.obj.1 M₂.X).hom ≫ M₁.X ◁ ModObj.smul (M := 𝔸.obj.1) (X := M₂.X)

/-- The right action of `A ⊗ A` on `M₁ ⊗ M₂` in the printed (68): `(m₁ ⊗ m₂)(a ⊗ b) = m₁a ⊗ m₂b`,
`a` moved past `m₂` by the half-braiding of `A ∈ Z(D)` (its laws as an action are not proved; the
page prints no action).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
def printedAction (M₁ M₂ : Mod D 𝔸.obj.1) :
    (M₁.X ⊗ M₂.X) ⊗ (𝔸.obj.1 ⊗ 𝔸.obj.1) ⟶ M₁.X ⊗ M₂.X :=
  (α_ _ _ _).hom ≫ M₁.X ◁ (α_ _ _ _).inv ≫ M₁.X ◁ ((𝔸.obj.2.β M₂.X).inv ▷ 𝔸.obj.1) ≫
    M₁.X ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (𝔸.rightAct M₁ ⊗ₘ 𝔸.rightAct M₂)

/-- The first map of the printed pair of `(M₁ ⊗ M₂) ⊗_{A⊗A} A`: `A ⊗ A` acting on `M₁ ⊗ M₂`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
def printedPairL (M₁ M₂ : Mod D 𝔸.obj.1) :
    ((M₁.X ⊗ M₂.X) ⊗ (𝔸.obj.1 ⊗ 𝔸.obj.1)) ⊗ 𝔸.obj.1 ⟶ (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 :=
  𝔸.printedAction M₁ M₂ ▷ 𝔸.obj.1

/-- The second map of the printed pair: `A ⊗ A` acting on `A` by `(a ⊗ b) c = abc`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
def printedPairR (M₁ M₂ : Mod D 𝔸.obj.1) :
    ((M₁.X ⊗ M₂.X) ⊗ (𝔸.obj.1 ⊗ 𝔸.obj.1)) ⊗ 𝔸.obj.1 ⟶ (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 :=
  (α_ _ _ _).hom ≫ (M₁.X ⊗ M₂.X) ◁ (μ[𝔸.obj.1] ▷ 𝔸.obj.1 ≫ μ[𝔸.obj.1])

/-- The printed projection `(M₁ ⊗ M₂) ⊗ A ⟶ P`, `x ⊗ a ↦ p(x) a`.
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
def printedπ {M₁ M₂ P : Mod D 𝔸.obj.1} (p : M₁.X ⊗ M₂.X ⟶ P.X) :
    (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 ⟶ P.X :=
  p ▷ 𝔸.obj.1 ≫ 𝔸.rightAct P

/-- TARGET: for a monoidal structure `m` on `Mod D A`, the forgetful functor is lax
monoidal (`μ`, `ε` and the five laws of `Functor.LaxMonoidal`), `ε` is `η` up to the module
isomorphism `unitIso : A ≅ 𝟙`, each `μ M₁ M₂` is a coequalizer of the pair of (68), and `A` acts on
the tensor product through the first factor (`smul_μ`).
The definition is the standard `⊗_A` coequalizer; the printed pair of (68) has the same colimit by
`deEquivPrintedAgreement`; the splitting idempotent of Proposition 2.53 only explains why the
right-hand side of (68) makes sense and is not the definition. What the fields fix: `mu` with
`isColimit`: the coequalizer map `M₁ ⊗ M₂ → M₁ ⊗_A M₂`; `smul_μ`: the `A`-action; `unitIso` and
`one_unitIso`: the unit as the regular module; the lax axioms, `mu` being epi: the associator and
the unitors.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
structure TargetData (m : MonoidalCategory (Mod D 𝔸.obj.1)) where
  /-- The projection `M₁ ⊗ M₂ ⟶ M₁ ⊗_A M₂`. -/
  mu : ∀ M₁ M₂ : Mod D 𝔸.obj.1, M₁.X ⊗ M₂.X ⟶ (M₁ ⊗ M₂).X
  /-- The unit `𝟙 ⟶ 𝟙_A`. -/
  eps : 𝟙_ D ⟶ (𝟙_ (Mod D 𝔸.obj.1)).X
  /-- Naturality of `μ` on the left (`Functor.LaxMonoidal.μ_natural_left`). -/
  μ_natural_left : ∀ {M N : Mod D 𝔸.obj.1} (f : M ⟶ N) (P : Mod D 𝔸.obj.1),
    f.hom ▷ P.X ≫ mu N P = mu M P ≫ (f ▷ P).hom
  /-- Naturality of `μ` on the right (`Functor.LaxMonoidal.μ_natural_right`). -/
  μ_natural_right : ∀ {M N : Mod D 𝔸.obj.1} (P : Mod D 𝔸.obj.1) (f : M ⟶ N),
    P.X ◁ f.hom ≫ mu P N = mu P M ≫ (P ◁ f).hom
  /-- Lax associativity (`Functor.LaxMonoidal.associativity`). -/
  associativity : ∀ M₁ M₂ M₃ : Mod D 𝔸.obj.1,
    mu M₁ M₂ ▷ M₃.X ≫ mu (M₁ ⊗ M₂) M₃ ≫ (α_ M₁ M₂ M₃).hom.hom =
      (α_ M₁.X M₂.X M₃.X).hom ≫ M₁.X ◁ mu M₂ M₃ ≫ mu M₁ (M₂ ⊗ M₃)
  /-- Left unitality (`Functor.LaxMonoidal.left_unitality`). -/
  left_unitality : ∀ M : Mod D 𝔸.obj.1,
    (λ_ M.X).hom = eps ▷ M.X ≫ mu (𝟙_ _) M ≫ (λ_ M).hom.hom
  /-- Right unitality (`Functor.LaxMonoidal.right_unitality`). -/
  right_unitality : ∀ M : Mod D 𝔸.obj.1,
    (ρ_ M.X).hom = M.X ◁ eps ≫ mu M (𝟙_ _) ≫ (ρ_ M).hom.hom
  /-- The unit object is `A` as a module over itself. -/
  unitIso : Mod.regular 𝔸.obj.1 ≅ 𝟙_ (Mod D 𝔸.obj.1)
  /-- `ε = η`, up to `unitIso`. -/
  one_unitIso : η[𝔸.obj.1] ≫ unitIso.hom.hom = eps
  /-- `mu M₁ M₂` coequalizes the pair of (68). -/
  condition : ∀ M₁ M₂ : Mod D 𝔸.obj.1, 𝔸.pairL M₁ M₂ ≫ mu M₁ M₂ = 𝔸.pairR M₁ M₂ ≫ mu M₁ M₂
  /-- `mu M₁ M₂` is a coequalizer of the pair of (68). -/
  isColimit : ∀ M₁ M₂ : Mod D 𝔸.obj.1, IsColimit (Cofork.ofπ (mu M₁ M₂) (condition M₁ M₂))
  /-- `A` acts on `M₁ ⊗ M₂` through `M₁`. -/
  smul_μ : ∀ M₁ M₂ : Mod D 𝔸.obj.1,
    𝔸.obj.1 ◁ mu M₁ M₂ ≫ ModObj.smul (M := 𝔸.obj.1) (X := (M₁ ⊗ M₂).X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M₁.X) ▷ M₂.X ≫ mu M₁ M₂

/-- The encoding: for `t : TargetData 𝔸 m`, the code's `M₁ ⊗_A M₂` (a coequalizer of
`(M₁ ⊗ A) ⊗ M₂ ⇉ M₁ ⊗ M₂`, with `μ`) is also the printed `(M₁ ⊗ M₂) ⊗_{A⊗A} A`: the map
`(M₁ ⊗ M₂) ⊗ A ⟶ M₁ ⊗_A M₂`, `x ⊗ a ↦ μ(x) a`, coequalizes the printed pair and is a coequalizer
of it. We read the printed `⊗_{A⊗A}` as the coequalizer of the `A ⊗ A` pair, since the source
defines no `⊗_R`. Proved for every `t`: `TargetData.printedAgreement`.
The definition is the standard `⊗_A` coequalizer; the printed pair of (68) has the same colimit by
`deEquivPrintedAgreement`; the splitting idempotent of Proposition 2.53 only explains why the
right-hand side of (68) makes sense and is not the definition.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68), the tensor product on the
de-equivariantization. Here, for all `M₁ M₂`, the map `μ ▷ A ≫ rightAct` coequalizes the printed
pair and the resulting cofork is a colimit.
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
def PrintedAgreement {m : MonoidalCategory (Mod D 𝔸.obj.1)} (t : 𝔸.TargetData m) : Prop :=
  ∀ M₁ M₂ : Mod D 𝔸.obj.1,
    ∃ w : 𝔸.printedPairL M₁ M₂ ≫ (t.mu M₁ M₂ ▷ 𝔸.obj.1 ≫ 𝔸.rightAct (M₁ ⊗ M₂)) =
        𝔸.printedPairR M₁ M₂ ≫ (t.mu M₁ M₂ ▷ 𝔸.obj.1 ≫ 𝔸.rightAct (M₁ ⊗ M₂)),
      Nonempty (IsColimit (Cofork.ofπ _ w))

end CategoryTheory.CentralCommAlgebra

namespace CategoryTheory.CentralFunctor

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The monoidal structure on `Mod D A` (data), transported from `D_G` along the chosen
equivalence `fiberEquiv` using `Monoidal.transport`. Its comparison with the printed (68)
(`roadB_comparison` in the module docstring) is not made here.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
@[instance_reducible]
def deEquivMonoidal [IsIdempotentComplete D] : MonoidalCategory T.DeEquivariantization :=
  Monoidal.transport (fiberEquiv T)

/-- The unit of `deEquivMonoidal` is `A`: `e(𝟙) ≅ toMod 𝟙 = A ⊗ 𝟙 ≅ A`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-tensor-structure-on-the-de-equivariantization-68. -/
def deEquivMonoidalTensorUnitIso [IsIdempotentComplete D] :
    (deEquivMonoidal T).tensorUnit.X ≅ T.algebra :=
  (Mod.forget (D := D) T.algebra).mapIso ((fiberEquivIso T).app ⟨𝟙_ D⟩) ≪≫ ρ_ _

end CategoryTheory.CentralFunctor
