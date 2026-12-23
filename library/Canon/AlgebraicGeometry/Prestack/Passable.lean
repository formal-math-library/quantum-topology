import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal.Duality
import Canon.CategoryTheory.Presentable.DGCategory.Rigid
import Mathlib.AlgebraicGeometry.QuasiAffine

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet

noncomputable section

namespace SSet

/-- A unital symmetric monoidal DG category, a commutative algebra in `DGCat` to first
order: a DG category with a symmetric monoidal structure continuous in each variable whose
`V`-action is `v · a ≃ (v · 𝟙) ⊗ a`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §C.1.1, p. 280.
Catalogue: rt-def-semi-rigid-symmetric-monoidal-category. -/
structure SymmetricMonoidalDGCat (V : SSet.{u}) (μ : MonoidalData V) extends DGCat.{w} V μ where
  /-- The tensor product `⊗` and unit `𝟙` of `A`. -/
  monoidal : MonoidalData carrier
  symmetric : monoidal.SymmetricData
  continuous_tensorLeft (a : carrier _⦋0⦌) : PreservesSmallColimits.{w} (monoidal.tensorLeft a)
  continuous_tensorRight (a : carrier _⦋0⦌) : PreservesSmallColimits.{w} (monoidal.tensorRight a)
  act_tensor : ∃ H : Homotopy action.act
    (lift (fst V carrier ≫ action.actOn monoidal.unit) (snd V carrier) ≫ monoidal.tensor),
    H.ComponentwiseInvertible

namespace SymmetricMonoidalDGCat

variable {V : SSet.{u}} {μ : MonoidalData V} (A : SymmetricMonoidalDGCat.{w} V μ)

/-- A semi-rigidity structure on `A`: the tensor square `A ⊗ A` (a presentable stable
∞-category with a universal `V`-bilinear `pair : A × A → A ⊗ A`), `mult : A ⊗ A → A` with
`mult(a ⊠ b) ≃ a ⊗ b`, the left and right `A`-actions on `A ⊗ A` (continuous in the `A ⊗ A`
variable), a continuous right adjoint
`comult` of `mult` with invertible bimodule structure `a · comult(b) ≃ comult(a ⊗ b) ≃
comult(a) · b`, and a duality datum for `A`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §C.1.1, p. 280.
Catalogue: rt-def-semi-rigid-symmetric-monoidal-category. -/
structure SemiRigidStructure where
  duality : A.DualityDatum
  square : SSet.{u}
  pair : A.carrier ⊗ A.carrier ⟶ square
  isTensorProduct : DGCat.IsTensorProduct duality.symmetric A.toDGCat A.toDGCat pair
  mult : square ⟶ A.carrier
  continuous_mult : PreservesSmallColimits.{w} mult
  pair_mult : ∃ H : Homotopy (pair ≫ mult) A.monoidal.tensor, H.ComponentwiseInvertible
  /-- The left `A`-action `c · (a ⊠ b) = (c ⊗ a) ⊠ b`. -/
  leftAct : A.carrier ⊗ square ⟶ square
  /-- The right `A`-action `(a ⊠ b) · c = a ⊠ (b ⊗ c)`. -/
  rightAct : square ⊗ A.carrier ⟶ square
  continuous_leftAct (c : A.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (const c) (𝟙 _) ≫ leftAct)
  continuous_rightAct (c : A.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 _) (const c) ≫ rightAct)
  leftAct_pair : ∃ H : Homotopy (A.carrier ◁ pair ≫ leftAct)
    ((α_ _ _ _).inv ≫ A.monoidal.tensor ▷ A.carrier ≫ pair), H.ComponentwiseInvertible
  rightAct_pair : ∃ H : Homotopy (pair ▷ A.carrier ≫ rightAct)
    ((α_ _ _ _).hom ≫ A.carrier ◁ A.monoidal.tensor ≫ pair), H.ComponentwiseInvertible
  comult : A.carrier ⟶ square
  adjunction : Bicategory.Adjunction
    (ObjectProperty.homMk mult : (⟨square, isTensorProduct.1.2.1⟩ : QCat) ⟶
      ⟨A.carrier, A.isStable.1⟩) (ObjectProperty.homMk comult)
  continuous_comult : PreservesSmallColimits.{w} comult
  comult_left : ∃ H : Homotopy (A.carrier ◁ comult ≫ leftAct) (A.monoidal.tensor ≫ comult),
    H.ComponentwiseInvertible
  comult_right : ∃ H : Homotopy (comult ▷ A.carrier ≫ rightAct) (A.monoidal.tensor ≫ comult),
    H.ComponentwiseInvertible

/-- A unital symmetric monoidal DG category `A` is *semi-rigid*: `mult_A` has a continuous right
adjoint `comult_A` with some invertible equivalence
`a · comult(b) ≃ comult(a ⊗ b) ≃ comult(a) · b`, wider than the source, which asks that the
canonical right-lax structure (the mate under `adjunction`) be strict, and `A` is dualizable.
Deviation: the Lean asks only for some invertible equivalence
`a · comult(b) ≃ comult(a ⊗ b) ≃ comult(a) · b`, wider than the source, which asks that the
canonical right-lax structure (the mate) be strict.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §C.1.1, p. 280.
Catalogue: rt-def-semi-rigid-symmetric-monoidal-category. -/
def IsSemiRigid : Prop :=
  Nonempty A.SemiRigidStructure

end SymmetricMonoidalDGCat

end SSet

namespace AlgebraicGeometry

/-- The diagonal of a prestack `Y` has fibres of type `P`: for every affine `T` and
`y₁, y₂ ∈ Y(T)`, the fibre `T ×_{Y × Y} Y` (the maps `g : T' → T` with `g^* y₁ = g^* y₂`) is
represented on affine schemes by a scheme `X → T` with `P X`.
Narrower than the sources: `Y` is a classical, set-valued presheaf on affine schemes with no ground
field, not a functor from connective commutative DG algebras to spaces; its diagonal is mono, so the
fibre is a subfunctor of `T` (`X → T` is mono on affine tests). Groupoid-valued prestacks such as
`BG` and perfect stacks are not covered. `IsPassable`, `IsSemiPassable` and
`QCohCo.Comparison` inherit this narrowing.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.5.1, unnumbered.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, Definition 5.1.2.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.4.3.
Catalogue: ht-def-passable-prestack. -/
def HasRepresentableDiagonal (P : Scheme.{u} → Prop) (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (T : AffineScheme.{u}) (y₁ y₂ : Y.obj (op T)), ∃ (X : Scheme.{u}) (p : X ⟶ T.obj), P X ∧
    ∀ T' : AffineScheme.{u}, (∀ h h' : T'.obj ⟶ X, h ≫ p = h' ≫ p → h = h') ∧
      ∀ g : T' ⟶ T, (∃ h : T'.obj ⟶ X, h ≫ p = AffineScheme.forgetToScheme.map g) ↔
        Y.map g.op y₁ = Y.map g.op y₂

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)
  (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- A symmetric monoidal DG structure on `QCoh(Y)`: a symmetric monoidal DG category
whose underlying ∞-category is `QCoh(Y)`, whose tensor product and unit are those of `QCoh(Y)`,
and for which every pullback `y^* : QCoh(Y) → QCoh(S)` is `V`-linear,
`y^*(v · F) ≃ v · y^*(F)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.5.1, unnumbered.
Catalogue: ht-def-passable-prestack. -/
structure DGStructure where
  cat : SymmetricMonoidalDGCat.{w} V μ
  carrier_eq : cat.carrier = Q.qcoh Y
  tensor_eq : cat.monoidal.tensor ≫ eqToHom carrier_eq =
    lift (fst _ _ ≫ eqToHom carrier_eq) (snd _ _ ≫ eqToHom carrier_eq) ≫ Q.tensor Y
  unit_eq : (eqToHom carrier_eq).app _ cat.monoidal.unit = Q.unit Y
  linear_restrict (i : Y.Elements) : ∃ H : Homotopy
    (cat.action.act ≫ eqToHom carrier_eq ≫ Q.restrict Y i)
    (V ◁ (eqToHom carrier_eq ≫ Q.restrict Y i) ≫ (Q.modules i.1.unop).cat.action.act),
    H.ComponentwiseInvertible

variable {Q Y}

/-- `Y` is *passable* (for the DG structure `D` on `QCoh(Y)`): its diagonal is quasi-affine,
`O_Y ∈ QCoh(Y)` is compact, and `QCoh(Y)` is dualizable.
Narrower than the source: `Y` is a classical, set-valued presheaf on affine schemes with no ground
field (the source's prestacks are functors from connective commutative DG algebras to spaces;
perfect stacks are lost), and passability is relative to the chosen DG structure `D` on `QCoh(Y)`. Not
claimed: that it depends on `Y` alone.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.5.1, unnumbered.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, Definition 5.1.2.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.5.1.
Catalogue: ht-def-passable-prestack. -/
def IsPassable (D : Q.DGStructure Y) : Prop :=
  HasRepresentableDiagonal Scheme.IsQuasiAffine Y ∧ IsCompactObject.{w} (Q.unit Y) ∧
    Nonempty D.cat.DualityDatum

/-- `Y` is *semi-passable* (for the DG structure `D` on `QCoh(Y)`): its diagonal is schematic and
`QCoh(Y)` is dualizable. ⸢Schematic⸣ is read following the source's footnote 20: each diagonal
fibre is represented by a quasi-compact, quasi-separated scheme.
Narrower than the source: `Y` is a classical, set-valued presheaf on affine schemes, with no ground
field (the source's prestacks are functors from connective commutative DG algebras to spaces), and
semi-passability is relative to the chosen DG structure `D` on `QCoh(Y)`. Not claimed: that it
depends on `Y` alone.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.4.3.
Catalogue: rt-def-semi-passable-prestack. -/
def IsSemiPassable (D : Q.DGStructure Y) : Prop :=
  HasRepresentableDiagonal (fun X => CompactSpace X ∧ QuasiSeparatedSpace X) Y ∧
    Nonempty D.cat.DualityDatum

variable (Q Y)

/-- `(S, y) ↦ QCoh(S)`, `g ↦ g^*`, as a diagram of quasi-categories.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §5.4.1, unnumbered.
Catalogue: rt-def-category-qcoh-co-comparison-functor-w. -/
abbrev diagramQCat : Y.Elements ⥤ QCat.{u + 1} :=
  ObjectProperty.lift _ (Q.diagram Y) fun i => (Q.modules i.1.unop).cat.isStable.1

/-- `QCoh^co(W) = colim_{(S, y) ∈ Aff/W} QCoh(S)` in `DGCat`, along the continuous direct images
`g_*` (`R`): a DG category with continuous `V`-linear `ins_y : QCoh(S) → QCoh^co(W)`,
`ins_y ∘ g_* ≃ ins_{y g}`, universal among such cocones into cocomplete ∞-categories (first
order).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §5.4.1, unnumbered.
Catalogue: rt-def-category-qcoh-co-comparison-functor-w. -/
structure QCohCo (R : RightAdjointDiagram (Q.diagramQCat Y)) where
  /-- Each transition functor `g_*` of the colimit is continuous, a morphism of `DGCat`. -/
  continuous_right {i j : Y.Elements} (g : i ⟶ j) : PreservesSmallColimits.{w} (R.right g).hom
  cat : DGCat.{w} V μ
  /-- The insertion `ins_y : QCoh(S) → QCoh^co(W)`. -/
  ins (i : Y.Elements) : (Q.diagram Y).obj i ⟶ cat.carrier
  continuous_ins (i : Y.Elements) : PreservesSmallColimits.{w} (ins i)
  linear_ins (i : Y.Elements) : ∃ H : Homotopy ((Q.modules i.1.unop).cat.action.act ≫ ins i)
    (V ◁ ins i ≫ cat.action.act), H.ComponentwiseInvertible
  right_ins {i j : Y.Elements} (g : i ⟶ j) :
    ∃ H : Homotopy ((R.right g).hom ≫ ins i) (ins j), H.ComponentwiseInvertible
  desc {E : SSet.{u + 1}} (F : ∀ i, (Q.diagram Y).obj i ⟶ E) : E.Quasicategory →
    IsCocomplete.{w} E → (∀ i, PreservesSmallColimits.{w} (F i)) →
    (∀ {i j} (g : i ⟶ j), ∃ H : Homotopy ((R.right g).hom ≫ F i) (F j),
      H.ComponentwiseInvertible) → ∃ G : cat.carrier ⟶ E, PreservesSmallColimits.{w} G ∧
        ∀ i, ∃ H : Homotopy (ins i ≫ G) (F i), H.ComponentwiseInvertible
  uniq {E : SSet.{u + 1}} (G₁ G₂ : cat.carrier ⟶ E) : E.Quasicategory → IsCocomplete.{w} E →
    PreservesSmallColimits.{w} G₁ → PreservesSmallColimits.{w} G₂ →
    (∀ i, ∃ H : Homotopy (ins i ≫ G₁) (ins i ≫ G₂), H.ComponentwiseInvertible) →
      ∃ H : Homotopy G₁ G₂, H.ComponentwiseInvertible

variable {Q Y}

/-- The comparison functor `Ω_W : QCoh^co(W) → QCoh(W)` of a prestack `W` with affine diagonal:
the continuous `V`-linear functor restricting along each `ins_y` to the direct image `y_*`, the
right adjoint of `y^*` (continuous, as `y : S → W` is affine).
Narrower than the source: `W` is a classical, set-valued presheaf on affine schemes with no ground
field, so algebraic stacks and `LS_Ǧ` are not covered. The source's ⸢compatible family⸣ is rendered
objectwise only: no coherence is asked between the homotopies of `ins_functor` and those of
`C.right_ins`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §5.4.2, unnumbered.
Catalogue: rt-def-category-qcoh-co-comparison-functor-w. -/
structure QCohCo.Comparison {R : RightAdjointDiagram (Q.diagramQCat Y)} (C : Q.QCohCo Y R)
    (D : Q.DGStructure Y) (_ : HasRepresentableDiagonal (fun X => IsAffine X) Y) where
  /-- The direct image `y_* : QCoh(S) → QCoh(W)`. -/
  push (i : Y.Elements) : (Q.diagram Y).obj i ⟶ Q.qcoh Y
  adj (i : Y.Elements) : Bicategory.Adjunction
    (ObjectProperty.homMk (Q.restrict Y i) : (⟨Q.qcoh Y, D.carrier_eq ▸ D.cat.isStable.1⟩ : QCat) ⟶
      (Q.diagramQCat Y).obj i) (ObjectProperty.homMk (push i))
  functor : C.cat.carrier ⟶ Q.qcoh Y
  continuous : PreservesSmallColimits.{w} functor
  linear_functor : ∃ H : Homotopy (C.cat.action.act ≫ functor)
    (V ◁ (functor ≫ eqToHom D.carrier_eq.symm) ≫ D.cat.action.act ≫ eqToHom D.carrier_eq),
    H.ComponentwiseInvertible
  ins_functor (i : Y.Elements) :
    ∃ H : Homotopy (C.ins i ≫ functor) (push i), H.ComponentwiseInvertible

end AffineQCoh

end AlgebraicGeometry

end
