import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Simple
import Mathlib.Algebra.DirectSum.Module
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

open CategoryTheory CategoryTheory.MonoidalCategory Opposite TensorProduct

universe u v w u₁ u₂ u₃

namespace Bordism

variable (k : Type v) [Field k]

section Bimodule

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]

/-- The action `Z̃(κ) : Z̃(Σ) ⟶ Z̃(T)` of a 2-morphism `κ : Z(Σ) ⟶ Z(T)` between linear functors:
the bimodule map `κ_*` conjugated by the comparison isomorphisms `ζ_Σ : Z̃(Σ) ≅ Z(Σ)_*` and
`ζ_T : Z̃(T) ≅ Z(T)_*` (diagram (57)).
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§4.3, unnumbered (57)-(58).
Catalogue: qt-con-action-of-a-2-morphism-on-internal-string-diagrams. -/
def actionOnDiagrams {F G : C ⥤ D} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    {MS MT : LinearProfunctor k C D} (ζS : MS ≅ F.toLinearProfunctor k)
    (ζT : MT ≅ G.toLinearProfunctor k) (κ : F ⟶ G) : MS ⟶ MT :=
  ζS.hom ≫ Functor.toLinearProfunctorMap k κ ≫ ζT.inv

end Bimodule

section Generators

variable (S : Type w) [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]

/-- `Z(cup) : Vect_k → S`, the linear functor out of the one-object category of `k` picking out
the unit `𝟙_ S` (a scalar `a` goes to `a • 𝟙`).
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
Definition 4.1 (auxiliary; the printed notion is `internalStringDiagram`).
Catalogue: qt-def-internal-string-diagram-construction. -/
def tensorUnitFunctor : SingleObj k ⥤ S :=
  SingleObj.functor (algebraMap k (End (𝟙_ S))).toMonoidHom

/-- `Z(cup)` is additive.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
Definition 4.1 (auxiliary; the printed notion is `internalStringDiagram`).
Catalogue: qt-def-internal-string-diagram-construction. -/
instance tensorUnitFunctor_additive : (tensorUnitFunctor k S).Additive where
  map_add {_ _ f g} :=
    map_add (algebraMap k (End ((tensorUnitFunctor k S).obj (SingleObj.star k)))) f g

/-- `Z(cup)` is `k`-linear.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
Definition 4.1 (auxiliary; the printed notion is `internalStringDiagram`).
Catalogue: qt-def-internal-string-diagram-construction. -/
instance tensorUnitFunctor_linear : (tensorUnitFunctor k S).Linear k where
  map_smul {_ _} f r :=
    map_smul (Algebra.linearMap k (End ((tensorUnitFunctor k S).obj (SingleObj.star k)))) r f

/-- The shape of the values of `Z̃` on the generating 1-morphisms pants, reverse pants, cup and
cap of `P^L`, as bimodules (`LinearProfunctor`s) over `S = Z(circle)`; the point side of cup and
cap is `SingleObj k`. Pants `S ⊠ S ⇸ S` is curried in its second lower label `C`, reverse pants
`S ⇸ S ⊠ S` in its second upper label `B`; both are additive and `k`-linear in the curried label,
so that each is linear in every label, as a bimodule on `S ⊠ S` is.
This record holds the 1-morphism values
only: no `Z`, no `ζ`, no 2-cells. The printed values (46)-(49) are `internalStringDiagram`.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
Definition 4.1 (auxiliary; the printed notion is `internalStringDiagram`).
Catalogue: qt-def-internal-string-diagram-construction. -/
structure GeneratorBimodules where
  /-- `C ↦ Z̃(pants)^{−}_{−,C}`. -/
  pants : S ⥤ LinearProfunctor k S S
  /-- `B ↦ Z̃(reverse pants)^{−,B}_{−}`. -/
  copants : Sᵒᵖ ⥤ LinearProfunctor k S S
  /-- `Z̃(cup)`, a bimodule `Vect_k ⇸ S`. -/
  cup : LinearProfunctor k (SingleObj k) S
  /-- `Z̃(cap)`, a bimodule `S ⇸ Vect_k`. -/
  cap : LinearProfunctor k S (SingleObj k)
  /-- Pants is additive in the curried label `C`. -/
  pants_map_add {C C' : S} (g g' : C ⟶ C') (A B : S)
    (x : ((pants.obj C).functor.obj (op A)).obj B) :
    (((pants.map (g + g')).hom.app (op A)).app B).hom x =
      (((pants.map g).hom.app (op A)).app B).hom x + (((pants.map g').hom.app (op A)).app B).hom x
  /-- Pants is `k`-linear in the curried label `C`. -/
  pants_map_smul {C C' : S} (r : k) (g : C ⟶ C') (A B : S)
    (x : ((pants.obj C).functor.obj (op A)).obj B) :
    (((pants.map (r • g)).hom.app (op A)).app B).hom x =
      r • (((pants.map g).hom.app (op A)).app B).hom x
  /-- Reverse pants is additive in the curried label `B`. -/
  copants_map_add {B B' : S} (b b' : B ⟶ B') (A C : S)
    (x : ((copants.obj (op B')).functor.obj (op A)).obj C) :
    (((copants.map (b + b').op).hom.app (op A)).app C).hom x =
      (((copants.map b.op).hom.app (op A)).app C).hom x +
        (((copants.map b'.op).hom.app (op A)).app C).hom x
  /-- Reverse pants is `k`-linear in the curried label `B`. -/
  copants_map_smul {B B' : S} (r : k) (b : B ⟶ B') (A C : S)
    (x : ((copants.obj (op B')).functor.obj (op A)).obj C) :
    (((copants.map (r • b).op).hom.app (op A)).app C).hom x =
      r • (((copants.map b.op).hom.app (op A)).app C).hom x

variable [MonoidalPreadditive S] [MonoidalLinear k S]

/-- The internal string diagram construction `Z̃` on generators, for `Z` with `Z(circle) = S`,
`Z(pants) = ⊗`, `Z(cup) = 𝟙_ S`: pants ↦ `⊗_*` (`Hom_S(A, B ⊗ C)`), reverse pants ↦ `⊗^*`
(`Hom_S(A ⊗ B, C)`, the adjoint in `Bimod_k`), cup ↦ `Z(cup)_*` (`Hom_S(A, 𝟙)`), cap ↦
`Z(cup)^*` (`Hom_S(𝟙, A)`) (equations (46)-(49)). Pants and reverse pants are additive and
`k`-linear in the curried label (`⊗` is bilinear). Only `S = Z(circle)` with its monoidal
structure enters, as in (46)-(49). Not claimed: `Z` on `F(Q)`, the isomorphisms `ζ`, the
transport of Lemma 2.4, the values on 2-morphisms.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
Definition 4.1.
Catalogue: qt-def-internal-string-diagram-construction. -/
def internalStringDiagram : GeneratorBimodules k S where
  pants :=
    { obj C := (tensorRight C).toLinearProfunctor k
      map g := Functor.toLinearProfunctorMap k ((tensoringRight S).map g)
      map_id C := by
        refine InducedCategory.Hom.ext (NatTrans.ext (funext fun A => NatTrans.ext
          (funext fun B => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))))
        exact (congrArg (x ≫ ·) (MonoidalCategory.whiskerLeft_id B C)).trans (Category.comp_id x)
      map_comp g g' := by
        refine InducedCategory.Hom.ext (NatTrans.ext (funext fun A => NatTrans.ext
          (funext fun B => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))))
        exact (congrArg (x ≫ ·) (MonoidalCategory.whiskerLeft_comp B g g')).trans
          (Category.assoc _ _ _).symm }
  copants :=
    { obj B := (tensorRight B.unop).toLinearProfunctorRev k
      map b := ⟨Functor.whiskerRight (NatTrans.op ((tensoringRight S).map b.unop))
        (linearCoyoneda k S)⟩
      map_id B := by
        refine InducedCategory.Hom.ext (NatTrans.ext (funext fun A => NatTrans.ext
          (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))))
        exact (congrArg (· ≫ x) (MonoidalCategory.whiskerLeft_id A.unop B.unop)).trans
          (Category.id_comp x)
      map_comp b b' := by
        refine InducedCategory.Hom.ext (NatTrans.ext (funext fun A => NatTrans.ext
          (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))))
        exact (congrArg (· ≫ x) (MonoidalCategory.whiskerLeft_comp A.unop b'.unop b.unop)).trans
          (Category.assoc _ _ _) }
  cup := (tensorUnitFunctor k S).toLinearProfunctor k
  cap := (tensorUnitFunctor k S).toLinearProfunctorRev k
  pants_map_add {C _} g g' A B x :=
    (congrArg ((x : A ⟶ B ⊗ C) ≫ ·) (MonoidalPreadditive.whiskerLeft_add g g')).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  pants_map_smul {C _} r g A B x :=
    (congrArg ((x : A ⟶ B ⊗ C) ≫ ·) (MonoidalLinear.whiskerLeft_smul B r g)).trans
      (Linear.comp_smul _ _ _ _ _ _)
  copants_map_add {_ B'} b b' A C x :=
    (congrArg (· ≫ (x : A ⊗ B' ⟶ C)) (MonoidalPreadditive.whiskerLeft_add b b')).trans
      (Preadditive.add_comp _ _ _ _ _ _)
  copants_map_smul {_ B'} r b A C x :=
    (congrArg (· ≫ (x : A ⊗ B' ⟶ C)) (MonoidalLinear.whiskerLeft_smul A r b)).trans
      (Linear.smul_comp _ _ _ _ _ _)

end Generators

section Composite

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [DecidableEq D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  (M : LinearProfunctor k D C) (N : LinearProfunctor k E D) (c : C) (e : E)

omit [DecidableEq D] in
/-- The summand `M^c_L ⊗ N^L_e` of internal string diagrams with internal label `L`, for
bimodules `M : D ⇸ C` and `N : E ⇸ D`.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§4.2, unnumbered (46)-(51).
Catalogue: qt-def-internal-string-diagram-vector-space. -/
abbrev compositeSummand (L : D) : Type v :=
  (M.functor.obj (op c)).obj L ⊗[k] (N.functor.obj (op L)).obj e

/-- The congruence (52): moving a morphism `f : L ⟶ L'` through the internal boundary circle,
`(f · m) ⊗ n ∼ m ⊗ (n · f)`.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§4.2, unnumbered (46)-(51).
Catalogue: qt-def-internal-string-diagram-vector-space. -/
def compositeRel : Submodule k (DirectSum D (compositeSummand k M N c e)) :=
  Submodule.span k {x | ∃ (L L' : D) (f : L ⟶ L') (m : (M.functor.obj (op c)).obj L)
      (n : (N.functor.obj (op L')).obj e),
    x = DirectSum.lof k D (compositeSummand k M N c e) L'
        (((M.functor.obj (op c)).map f).hom m ⊗ₜ n) -
      DirectSum.lof k D (compositeSummand k M N c e) L
        (m ⊗ₜ ((N.functor.map f.op).app e).hom n)}

/-- The internal string diagram space `Z̃(Σ)^c_e` of a composite `Σ = σ ∘ τ` glued along one
internal circle: `⊕_L Z̃(σ)^c_L ⊗ Z̃(τ)^L_e` modulo the congruence (52), the value at `(c, e)` of
the composite bimodule `LinearProfunctor.comp N M` (a coend).
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§4.2, unnumbered (46)-(51).
Catalogue: qt-def-internal-string-diagram-vector-space. -/
abbrev internalStringDiagramSpace : Type (max u₂ v) :=
  DirectSum D (compositeSummand k M N c e) ⧸ compositeRel k M N c e

/-- An element `x` of the internal string diagram space is elementary if it is the class of an
elementary tensor `m ⊗ n` in a single labelled summand.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§4.2, unnumbered, p. 23.
Catalogue: qt-def-elementary-form-internal-string-diagram. -/
def IsElementary (x : internalStringDiagramSpace k M N c e) : Prop :=
  ∃ (L : D) (m : (M.functor.obj (op c)).obj L) (n : (N.functor.obj (op L)).obj e),
    x = Submodule.Quotient.mk (DirectSum.lof k D (compositeSummand k M N c e) L (m ⊗ₜ n))

end Composite

end Bordism

namespace CategoryTheory

open MonoidalCategory

/-- The counit of a Frobenius object `(R, u, m, λ, Δ)` is normalized if `λ ∘ u = id_𝟙`.
See more: DSPS, Dualizable tensor categories, §2.6.3, unnumbered (p. 53, prose).
Catalogue: qt-def-normalized-counit. -/
def IsNormalizedCounit {C : Type w} [Category.{v} C] [MonoidalCategory C] (R : C) [MonObj R]
    [ComonObj R] : Prop :=
  MonObj.one (X := R) ≫ ComonObj.counit (X := R) = 𝟙 (𝟙_ C)

/-- The basis data of a fusion category `C` over an algebraically closed field `k` describing
`A = Hom_{C⊠C^mp}(1_C, 1_C) ≅ ⊕ L_i ⊠ ᘁL_i`: simples `L_i`, the representative of the unit
being the unit object `𝟙_ C` itself (`unit_eq`), bases `e^r` of `Hom(L_i ⊗ L_j, L_l)`, and the
dual bases `ê^s` of `Hom(L_l, L_i ⊗ L_j)` with `e^r ∘ ê^s = δ_rs`. The index set is finite
(`FusionBasisData.finite_ι`). The duals `ᘁL_i` with their evaluation and
coevaluation are those of the `RigidCategory` instance. Not claimed: `A`, `A ≅ ⊕ L_i ⊠ ᘁL_i`,
the unit `u : 1 ⊠ 1 → A` (`⊠` is not imported here; no enriched Hom here).
See more: DSPS, Dualizable tensor categories, §2.6.2-2.6.3, unnumbered (p. 53, prose).
Catalogue: qt-con-explicit-basis-description-of-the-algebra-a-hom-c-c-mp-1-c-1. -/
structure FusionBasisData (k : Type u) [Field k] [IsAlgClosed k] (C : Type w) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsFusionCategory k C] where
  ι : Type
  L : ι → C
  simple (i : ι) : Simple (L i)
  unitIndex : ι
  unit_eq : L unitIndex = 𝟙_ C
  exhaustive (X : C) [Simple X] : ∃ i, Nonempty (X ≅ L i)
  distinct (i j : ι) : Nonempty (L i ≅ L j) → i = j
  R (i j l : ι) : Type
  [fintypeR (i j l : ι) : Fintype (R i j l)]
  [decEqR (i j l : ι) : DecidableEq (R i j l)]
  e (i j l : ι) : Module.Basis (R i j l) k (L i ⊗ L j ⟶ L l)
  eHat (i j l : ι) : Module.Basis (R i j l) k (L l ⟶ L i ⊗ L j)
  eHat_comp_e (i j l : ι) (r s : R i j l) : eHat i j l s ≫ e i j l r = if r = s then 𝟙 _ else 0

attribute [instance] FusionBasisData.fintypeR FusionBasisData.decEqR

/-- The identification `L_1 = 𝟙_ C` of the unit's representative, as an isomorphism.
See more: DSPS, Dualizable tensor categories, §2.6.2-2.6.3, unnumbered (p. 53, prose) (auxiliary;
the printed notion is `FusionBasisData`).
Catalogue: qt-con-explicit-basis-description-of-the-algebra-a-hom-c-c-mp-1-c-1. -/
def FusionBasisData.unitIso {k : Type u} [Field k] [IsAlgClosed k] {C : Type w} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsFusionCategory k C] (B : FusionBasisData k C) :
    B.L B.unitIndex ≅ 𝟙_ C :=
  eqToIso B.unit_eq

/-- The `(i, j; l)` component `Σ_r e^r ⊠ ᘁê^r` of the multiplication `m : A ⊗ A → A`, an element of
`Hom(L_i ⊗ L_j, L_l) ⊗ Hom(ᘁ(L_i ⊗ L_j), ᘁL_l)` (`ᘁ(L_i ⊗ L_j) ≅ ᘁL_j ⊗ ᘁL_i`).
See more: DSPS, Dualizable tensor categories, §2.6.2-2.6.3, unnumbered (p. 53, prose).
Catalogue: qt-con-explicit-basis-description-of-the-algebra-a-hom-c-c-mp-1-c-1. -/
noncomputable def FusionBasisData.mulComponent {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type w} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
    (B : FusionBasisData k C) (i j l : B.ι) :
    (B.L i ⊗ B.L j ⟶ B.L l) ⊗[k]
      (HasLeftDual.leftDual (B.L i ⊗ B.L j) ⟶ HasLeftDual.leftDual (B.L l)) :=
  ∑ r, B.e i j l r ⊗ₜ leftAdjointMate (B.eHat i j l r)

end CategoryTheory
