import Canon.AlgebraicTopology.TQFT.Extended.Family
import Canon.AlgebraicTopology.TQFT.Extended.Family.Sum
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.AlgebraicTopology.TQFT.Equivariant.Basic
import Canon.AlgebraicTopology.TQFT.PushPull
import Canon.AlgebraicTopology.TQFT.FiniteGauge.MetrizedLine
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Basic
import Canon.AlgebraicTopology.TQFT.Morse
import Canon.AlgebraicTopology.TQFT.FiniteGauge.ModularFunctor
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted
import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Opposite


open CategoryTheory MonoidalCategory Bicategory TensorProduct Bundle Limits

universe v u

noncomputable section

namespace CategoryTheory.Groupoid

structure IsEssentiallyFinite (G : Type u) [Groupoid.{v} G] : Prop where
  finite_isoClasses : Finite (_root_.Quotient (isIsomorphicSetoid G))
  finite_aut : ∀ x : G, Finite (x ⟶ x)

/-- A groupoid with a functor to `B`. When `B` is `Discrete PUnit` it is just a groupoid, and
when `B` is the comma category of two groupoids over a common base it is a correspondence between
them, `X ← C → Y` with the square over the base filled by a natural isomorphism.

See more: fhlt-tqft-compact-lie-groups p.10
Convention: a single piece of data, the pair of a groupoid and a functor to an arbitrary category that the source takes as an object of correspondences with values in `C`; no finiteness is asked, a generalisation, as `Fam` imposes `IsEssentiallyFinite` on the groupoids it uses; composition, identities, products and equivalence are separate declarations. -/
structure FamCell.{v₁, u₁, w₁, w₂} (B : Type w₁) [Category.{w₂} B] where
  apex : Type u₁
  [groupoid : Groupoid.{v₁} apex]
  toBase : apex ⥤ B

attribute [instance] FamCell.groupoid

namespace FamCell

variable {B : Type u} [Category.{v} B]

def Equivalent (a b : FamCell B) : Prop :=
  ∃ e : a.apex ≌ b.apex, Nonempty (e.functor ⋙ b.toBase ≅ a.toBase)

end FamCell

namespace FamCell

universe w₁ w₂ w₃ w₄ v₁ u₁ v₂ u₂

def comp {B : Type w₁} [Groupoid.{w₂} B] {a b c : FamCell.{v₁, u₁} B}
    (f : FamCell.{v₂, u₂} (Comma a.toBase b.toBase))
    (g : FamCell.{v₂, u₂} (Comma b.toBase c.toBase)) :
    FamCell.{v₂, max u₂ v₁} (Comma a.toBase c.toBase) where
  apex := Comma (f.toBase ⋙ Comma.snd _ _) (g.toBase ⋙ Comma.fst _ _)
  toBase :=
    { obj x := ⟨(f.toBase.obj x.left).left, (g.toBase.obj x.right).right,
        (f.toBase.obj x.left).hom ≫ b.toBase.map x.hom ≫ (g.toBase.obj x.right).hom⟩
      map {x y} m := ⟨(f.toBase.map m.left).left, (g.toBase.map m.right).right, by
        have h := congrArg b.toBase.map m.w
        simp only [Functor.comp_obj, Functor.comp_map, Comma.snd_map, Comma.fst_map,
          Functor.map_comp] at h
        simp only [Category.assoc]
        rw [reassoc_of% (f.toBase.map m.left).w, reassoc_of% h, (g.toBase.map m.right).w]⟩ }

def id {B : Type w₁} [Groupoid.{w₂} B] (a : FamCell.{v₁, u₁} B) :
    FamCell.{v₁, u₁} (Comma a.toBase a.toBase) where
  apex := a.apex
  toBase :=
    { obj x := ⟨x, x, 𝟙 _⟩
      map f := ⟨f, f, (Category.comp_id _).trans (Category.id_comp _).symm⟩ }

def prod {B : Type w₁} [Groupoid.{w₂} B] {B' : Type w₃} [Groupoid.{w₄} B']
    (a : FamCell.{v₁, u₁} B) (b : FamCell.{v₂, u₂} B') :
    FamCell.{max v₁ v₂, max u₁ u₂} (B × B') where
  apex := a.apex × b.apex
  toBase := a.toBase.prod b.toBase

def tensorObj (a : FamCell.{v₁, u₁} (Discrete PUnit.{w₁ + 1}))
    (b : FamCell.{v₂, u₂} (Discrete PUnit.{w₂ + 1})) :
    FamCell.{max v₁ v₂, max u₁ u₂} (Discrete PUnit.{w₃ + 1}) where
  apex := (a.prod b).apex
  toBase := (a.prod b).toBase ⋙ Functor.star _

def unit : FamCell.{u₁, u₁} (Discrete PUnit.{u₁ + 1}) where
  apex := Discrete PUnit.{u₁ + 1}
  toBase := 𝟭 _

end FamCell

def FamCells.{v₁, u₁} : ℕ → (B : Type (max u₁ v₁)) → [Category.{v₁} B] →
    Type (max (u₁ + 1) (v₁ + 1))
  | 0, B, _ => Quot fun a b : {a : FamCell.{v₁, max u₁ v₁} B // IsEssentiallyFinite a.apex} =>
      a.1.Equivalent b.1
  | m + 1, B, _ => Σ a b : {a : FamCell.{v₁, max u₁ v₁} B // IsEssentiallyFinite a.apex},
      FamCells m (Comma a.1.toBase b.1.toBase)

/-- The cells of `Fam_n`, the symmetric monoidal `n`-category of finite groupoids and
correspondences: an element of `Fam n` is an `n`-morphism with its sources and targets at every
level. For `n = 1` this is a pair of finite groupoids `X`, `Y` (finite groupoids over a point)
and a correspondence between them, up to equivalence; in general it is a pair of objects, a
pair of correspondences between them, a pair of correspondences between these, and so on, and
at level `n` one correspondence between the last pair, up to equivalence.

See more: fhlt-tqft-compact-lie-groups p.10
See more: fhlt-tqft-compact-lie-groups p.10
Convention: the cells only, that is the type of `n`-morphisms with all their sources and targets; composition is `FamCell.comp`, identities are `FamCell.id`, the monoidal product is `FamCell.tensorObj` with unit `FamCell.unit`; `n = 0`, outside the source's range, gives finite groupoids up to equivalence. -/
def Fam.{v₁, u₁} : ℕ → Type (max (u₁ + 1) (v₁ + 1))
  | 0 => Quot fun X Y : {X : FamCell.{v₁, u₁} (Discrete PUnit.{v₁ + 1}) //
      IsEssentiallyFinite X.apex} => X.1.Equivalent Y.1
  | n + 1 => Σ X Y : {X : FamCell.{v₁, u₁} (Discrete PUnit.{v₁ + 1}) //
      IsEssentiallyFinite X.apex}, FamCells.{v₁, u₁} n (Comma X.1.toBase Y.1.toBase)

end CategoryTheory.Groupoid

namespace PrincipalBundle

variable {G : Type v} [Group G] [TopologicalSpace G]

def restrictEmbedding {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsEmbedding f) : PrincipalBundle.{u} G Y ⥤ PrincipalBundle.{u} G X :=
  restrictFunctor (Set.range f) ⋙ mapBaseFunctor hf.toHomeomorph.symm

end PrincipalBundle

namespace ClosedOrientedManifold

variable (G : Type v) [Group G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}

def bunG (Y : ClosedOrientedManifold.{u} n) : Groupoid.FamCell (Discrete PUnit.{u + 1}) :=
  ⟨PrincipalBundle.Bun G Y, (Functor.const _).obj ⟨⟨⟩⟩⟩

def Cobordism.bunG {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁) :
    Groupoid.FamCell (Comma (Y₀.bunG G).toBase (Y₁.bunG G).toBase) :=
  ⟨PrincipalBundle.Bun G W.W,
    { obj P :=
        ⟨(PrincipalBundle.restrictEmbedding W.isSmoothEmbedding_inclIn.isEmbedding).core.obj P,
          (PrincipalBundle.restrictEmbedding W.isSmoothEmbedding_inclOut.isEmbedding).core.obj P,
          𝟙 _⟩
      map φ := ⟨(PrincipalBundle.restrictEmbedding _).core.map φ,
        (PrincipalBundle.restrictEmbedding _).core.map φ, rfl⟩ }⟩

end ClosedOrientedManifold

namespace CategoryTheory.MoritaAlg

attribute [local instance] Bimod.monBicategory

abbrev scalarMon : Mon (ModuleCat.{0} ℂ) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of ℂ ℂ)

def bimodHomOfLinear {P Q : Bimod scalarMon scalarMon} (φ : P.X ⟶ Q.X) : P ⟶ Q :=
  have actLeft_apply (P : Bimod scalarMon scalarMon) (c : ℂ) (p : P.X) :
      P.actLeft.hom (c ⊗ₜ p) = c • p :=
    congrArg (fun φ => ModuleCat.Hom.hom φ (c ⊗ₜ[ℂ] p)) P.one_actLeft
  have actRight_apply (P : Bimod scalarMon scalarMon) (c : ℂ) (p : P.X) :
      P.actRight.hom (p ⊗ₜ c) = c • p :=
    congrArg (fun φ => ModuleCat.Hom.hom φ (p ⊗ₜ[ℂ] c)) P.actRight_one
  { hom := φ
    left_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun c p =>
      (congrArg φ.hom (actLeft_apply P c p)).trans
        ((φ.hom.map_smul c p).trans (actLeft_apply Q c (φ.hom p)).symm)
    right_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun p c =>
      (congrArg φ.hom (actRight_apply P c p)).trans
        ((φ.hom.map_smul c p).trans (actRight_apply Q c (φ.hom p)).symm) }

def bimodIsoOfLinear {P Q : Bimod scalarMon scalarMon} (φ : P.X ≅ Q.X) : P ≅ Q where
  hom := bimodHomOfLinear φ.hom
  inv := bimodHomOfLinear φ.inv
  hom_inv_id := Bimod.hom_ext _ _ φ.hom_inv_id
  inv_hom_id := Bimod.hom_ext _ _ φ.inv_hom_id

def scalarBimod (M : ModuleCat.{0} ℂ) : Bimod scalarMon scalarMon where
  X := M
  actLeft := (λ_ M).hom
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : ℂ) (m : M) =>
    (mul_smul a b m : _)
  actRight := (ρ_ M).hom
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun (a : M) (b m : ℂ) =>
    ((by rw [mul_comm b m, mul_smul]) : (b * m) • a = m • b • a)
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : ℂ) (b : M) (m : ℂ) =>
    (smul_comm m a b : _)

def tensorIso (P Q : Bimod scalarMon scalarMon) : P.X ⊗ Q.X ≅ (P.tensorBimod Q).X :=
  have actRight_whiskerRight_eq :
      P.actRight ▷ Q.X = (MonoidalCategory.associator _ _ _).hom ≫ P.X ◁ Q.actLeft :=
    ModuleCat.MonoidalCategory.tensor_ext₃' fun (p : P.X) (c : ℂ) (q : Q.X) =>
      (congrArg (· ⊗ₜ[ℂ] q)
        (congrArg (fun φ => ModuleCat.Hom.hom φ (p ⊗ₜ[ℂ] c)) P.actRight_one)).trans
        ((smul_tmul c p q).trans (congrArg (p ⊗ₜ[ℂ] ·)
          (congrArg (fun φ => ModuleCat.Hom.hom φ (c ⊗ₜ[ℂ] q)) Q.one_actLeft)).symm)
  @asIso _ _ _ _ (coequalizer.π _ _) (coequalizer.π_of_eq actRight_whiskerRight_eq)

end CategoryTheory.MoritaAlg

namespace HomotopyGaugeTheory

open ClosedOrientedManifold

local instance homCategoryQCat (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C : SSet.QCat.{u}}

/-- A classical theory with values in families over `C`, on the objects and 1-morphisms of
oriented bordism: closed `n`-manifolds get spaces with local systems, bordisms get correspondences
with labels, compatibly with diffeomorphisms, gluing, cylinders and disjoint union. -/
structure ClassicalTheory (M : SSet.TensorTarget C) (n : ℕ) where
  obj : ClosedOrientedManifold.{u} n → SSet.Family C
  map : ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} n}, Cobordism Y₀ Y₁ → (obj Y₀).Hom (obj Y₁)
  map_diffeomorphic : ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} n} {W W' : Cobordism Y₀ Y₁},
    W.Diffeomorphic W' → (map W).toCell.Equivalent (map W').toCell
  map_gluing : ∀ {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
    {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}, W₁.IsGluing W₂ W →
      (map W).toCell.Equivalent ((map W₁).toCell.comp (map W₂).toCell)
  map_cylinder : ∀ {Y : ClosedOrientedManifold.{u} n} {W : Cobordism Y Y},
    W.IsMappingCylinderFun id → (map W).toCell.Equivalent (SSet.Family.Cell.id (obj Y))
  obj_empty : ∀ Y : ClosedOrientedManifold.{u} n, IsEmpty Y →
    Nonempty (SSet.Family.Equiv (obj Y) (SSet.Family.unit M.one))
  prodEquiv : ∀ {Y Y' Z : ClosedOrientedManifold.{u} n} (i : Y → Z) (i' : Y' → Z),
    IsDisjointUnion i i' →
      SSet.Family.Equiv (obj Z) (SSet.Family.tensor M.tensor (obj Y) (obj Y'))
  map_disjointUnion : ∀ {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : ClosedOrientedManifold.{u} n}
    (W : Cobordism Y₀ Y₁) (W' : Cobordism Y₀' Y₁') (V : Cobordism Z₀ Z₁) (a : Y₀ → Z₀)
    (a' : Y₀' → Z₀) (b : Y₁ → Z₁) (b' : Y₁' → Z₁) (ha : IsDisjointUnion a a')
    (hb : IsDisjointUnion b b'), V.IsDisjointUnion W W' a a' b b' →
      ((map V).toCell.map (prodEquiv a a' ha) (prodEquiv b b' hb)).Equivalent
        (SSet.Family.Hom.tensor M.tensor (map W) (map W')).toCell

variable {M : SSet.TensorTarget C} {n : ℕ} (I : ClassicalTheory M n)

/-- The quantum theory `F = Sum ∘ I` on an object: the colimit in `C` of the local system of
`I(N)` over its space, for the colimit functor `H`.

See more: fhlt-tqft-compact-lie-groups p.12
See more: fhlt-tqft-compact-lie-groups p.11
Convention: `C` is an ∞-category with product and unit, the theory is taken on objects (here) and 1-morphisms (`quantumTheoryHom`) only, the colimit is a hypothesis, unique up to isomorphism, and spaces need not be finite groupoids, a generalisation; higher morphisms are not given. -/
def quantumTheory (N : ClosedOrientedManifold.{u} n)
    (H : SSet.LocalSystemHomology (TopCat.toSSet.obj (I.obj N).space) C) :
    SSet.QCat.discretePoint.{u} ⟶ C :=
  (I.obj N).sumObj H

/-- The quantum theory on a bordism `W`: pull-push along the correspondence `I(W)`, the source
read through its norm equivalence and the apex summed by the inverse of its own.

See more: fhlt-tqft-compact-lie-groups p.12
See more: fhlt-tqft-compact-lie-groups p.11
Convention: additivity of `C` is asked only at the two spaces used, as invertible ambidexterity transformations, whose inverse on the source is the norm map. -/
def quantumTheoryHom {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁)
    (H₀ : SSet.LocalSystemHomology (TopCat.toSSet.obj (I.obj Y₀).space) C)
    (H₁ : SSet.LocalSystemHomology (TopCat.toSSet.obj (I.obj Y₁).space) C)
    (HW : SSet.LocalSystemHomology (TopCat.toSSet.obj (I.map W).apex) C)
    (μ₀ : H₀.cohomology ≅ H₀.homology) (μW : HW.cohomology ≅ HW.homology)
    (_h₀ : SSet.IsAmbidexterityTransformation C _ H₀ μ₀.hom)
    (_hW : SSet.IsAmbidexterityTransformation C _ HW μW.hom) :
    quantumTheory I Y₀ H₀ ⟶ quantumTheory I Y₁ H₁ :=
  (I.map W).sum H₀ H₁ HW μ₀.inv μW.hom

end HomotopyGaugeTheory
