import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra
import Canon.InfinityCat.Equivalence

universe w' u' v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open InfinityCat (AreNaturallyEquivalent IsInvertibleEdge)

set_option linter.checkUnivs false

namespace SSet.MonoidalDGCat.UnitEndAlgebra

variable {V : SSet.{u'}} {μ : V.MonoidalData} {σ : μ.SymmetricData} {O O' : MonoidalDGCat.{w'} V μ}

/-- `φ : A_O → A_{O'}` is induced by `Φ : O → O'`, `V`-linear through `lin`, with
`Φ(1_O) = 1_{O'}`: `Φ(act) ≃ act' ∘ (φ · 1_{O'}) ∘ lin_{(A_O, 1_O)}`, `act : A_O · 1_O → 1_O`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §F.4.8, unnumbered.
Catalogue: rt-con-natural-maps-g-hc-indcoh-g-hc-indcoh. -/
def IsInducedBy (U : O.UnitEndAlgebra σ) (U' : O'.UnitEndAlgebra σ)
    (Φ : O.cat.carrier ⟶ O'.cat.carrier)
    (lin : Homotopy (O.cat.action.act ≫ Φ) (V ◁ Φ ≫ O'.cat.action.act))
    (φ : Edge U.endo.alg.X U'.endo.alg.X) : Prop :=
  ∃ k : Edge (O'.cat.action.act.app _ (U.endo.alg.X, O'.monoidal.unit)) O'.monoidal.unit,
    IsComposite ((O'.cat.action.actOn O'.monoidal.unit).app _ φ.edge) U'.endo.act.edge k.edge ∧
      IsComposite (lin.component (U.endo.alg.X, O.monoidal.unit)).edge k.edge
        (Φ.app _ U.endo.act.edge)

end SSet.MonoidalDGCat.UnitEndAlgebra

namespace ComplementaryLemmas

open AlgebraicGeometry

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}

/-- Tensor products and direct images of quasi-coherent sheaves on the spaces of `C`.

The tensor product on `QC(X)` is bilinear and agrees with inverse images, its unit is the structure
sheaf `O_X`, and the direct image `f_*` is right adjoint to `f^*`. -/
structure SheafOperations (S : SheafCategories.{w'} C V μ) where
  /-- The tensor product on `QC(X)`, with the structure sheaf as unit. -/
  monoidal (X : C) : SSet.MonoidalData (S.qc (op X)).carrier
  bilinear (X : C) : (S.qc (op X)).IsBilinear (S.qc (op X)) (monoidal X).tensor
  pullback_tensor {X Y : C} (f : X ⟶ Y) :
    AreNaturallyEquivalent ((monoidal Y).tensor ≫ S.pullback f.op)
      ((S.pullback f.op ⊗ₘ S.pullback f.op) ≫ (monoidal X).tensor)
  pullback_unit {X Y : C} (f : X ⟶ Y) :
    ∃ e : SSet.Edge ((S.pullback f.op).app _ (monoidal Y).unit) (monoidal X).unit,
      IsInvertibleEdge e
  /-- The direct image `f_*`. -/
  push {X Y : C} (f : X ⟶ Y) : (S.qc (op X)).carrier ⟶ (S.qc (op Y)).carrier
  adj {X Y : C} (f : X ⟶ Y) : Bicategory.Adjunction (ObjectProperty.homMk (S.pullback f.op) :
    (⟨(S.qc (op Y)).carrier, (S.qc (op Y)).isStable.1⟩ : SSet.QCat) ⟶
      ⟨(S.qc (op X)).carrier, (S.qc (op X)).isStable.1⟩) (ObjectProperty.homMk (push f))

namespace SheafOperations

variable {S : SheafCategories.{w'} C V μ} (T : SheafOperations S)

/-- A commutative square of spaces satisfies base change: the map `g^* f_* ⟶ f'_* g'^*` is
invertible.  For affine DG schemes this says that `X'` is the derived fibre product of `X` and `Y'`
over `Y`. -/
def HasBaseChange {X Y X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (w : g' ≫ f = f' ≫ g) : Prop :=
  @IsIso _ (Bicategory.homCategory _ _) _ _ <| Bicategory.mateEquiv (T.adj f) (T.adj f')
    (g := ObjectProperty.homMk (S.pullback g.op)) (h := ObjectProperty.homMk (S.pullback g'.op)) <|
      eqToHom <| congrArg ObjectProperty.homMk <| (S.pullback_comp g.op f'.op).symm.trans <|
        (congrArg (fun h => S.pullback h.op) w.symm).trans <| S.pullback_comp f.op g'.op

end SheafOperations

/-- The nerve of a category whose objects form the space `Z` and whose arrows form the space `G`: a
simplicial object with these spaces of vertices and edges.  It holds the source and target of an
arrow, the identity arrows, and the composition. -/
structure SpaceNerve (Z G : C) where
  /-- The spaces of chains of composable arrows. -/
  nerve : SimplicialObject C
  objects : nerve _⦋0⦌ ≅ Z
  arrows : nerve _⦋1⦌ ≅ G

namespace SpaceNerve

variable {Z G : C} (Γ : SpaceNerve Z G)

/-- The source of an arrow. -/
def src : G ⟶ Z :=
  Γ.arrows.inv ≫ Γ.nerve.δ 1 ≫ Γ.objects.hom

/-- The target of an arrow. -/
def tgt : G ⟶ Z :=
  Γ.arrows.inv ≫ Γ.nerve.δ 0 ≫ Γ.objects.hom

/-- The identity arrows. -/
def unit : Z ⟶ G :=
  Γ.objects.inv ≫ Γ.nerve.σ 0 ≫ Γ.arrows.hom

/-- The space of pairs of composable arrows. -/
abbrev pairs : C :=
  Γ.nerve _⦋2⦌

/-- The first arrow of a composable pair. -/
def fst : Γ.pairs ⟶ G :=
  Γ.nerve.δ 2 ≫ Γ.arrows.hom

/-- The second arrow of a composable pair. -/
def snd : Γ.pairs ⟶ G :=
  Γ.nerve.δ 0 ≫ Γ.arrows.hom

/-- The composite of a composable pair. -/
def comp : Γ.pairs ⟶ G :=
  Γ.nerve.δ 1 ≫ Γ.arrows.hom

variable {S : SheafCategories.{w'} C V μ} (T : SheafOperations S)

/-- The nerve is that of a groupoid.  Whenever `{0, …, p + q}` is the union of a subset with `p + 1`
elements and one with `q + 1` elements that share a single element, the space of `(p + q)`-simplices
is the fibre product over `Z` of the spaces of `p`-simplices and of `q`-simplices; fibre products
are recognised by base change. -/
def IsGroupoid : Prop :=
  ∀ {p q : ℕ} (α : ⦋p⦌ ⟶ ⦋p + q⦌) (β : ⦋q⦌ ⟶ ⦋p + q⦌) (i : ⦋0⦌ ⟶ ⦋p⦌) (j : ⦋0⦌ ⟶ ⦋q⦌)
    (w : i ≫ α = j ≫ β), Set.range α.toOrderHom ∪ Set.range β.toOrderHom = Set.univ →
      T.HasBaseChange (g' := Γ.nerve.map α.op) (f' := Γ.nerve.map β.op) (f := Γ.nerve.map i.op)
        (g := Γ.nerve.map j.op)
        (by rw [← Γ.nerve.map_comp, ← Γ.nerve.map_comp, ← op_comp, w, op_comp])

/-- The convolution `(F, F') ↦ comp_* (fst^* F ⊗ snd^* F')` on `QC(G)`. -/
def convolution : (S.qc (op G)).carrier ⊗ (S.qc (op G)).carrier ⟶ (S.qc (op G)).carrier :=
  (S.pullback Γ.fst.op ⊗ₘ S.pullback Γ.snd.op) ≫ (T.monoidal Γ.pairs).tensor ≫ T.push Γ.comp

/-- The action `(F, M) ↦ src_* (F ⊗ tgt^* M)` of `QC(G)` on `QC(Z)`. -/
def action : (S.qc (op G)).carrier ⊗ (S.qc (op Z)).carrier ⟶ (S.qc (op Z)).carrier :=
  (_ ◁ S.pullback Γ.tgt.op) ≫ (T.monoidal G).tensor ≫ T.push Γ.src

end SpaceNerve

section IndCoh

variable {S : SheafCategories.{w'} C V μ} (T : SheafOperations S)

variable (S) in
/-- `Ψ` is bijective on the maps into the ind-coherent sheaf `N`, up to homotopy; so `N` is
determined by `Ψ N`.  Sheaves that are bounded below have this property. -/
def IsDeterminedByPsi {X : C} (N : (S.indCoh (op X)).carrier _⦋0⦌) : Prop :=
  ∀ M : (S.indCoh (op X)).carrier _⦋0⦌, Function.Bijective fun g :
    SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _) M ⟶
      SSet.Truncated.HomotopyCategory.mk N =>
    (SSet.hoFunctor.map (S.psi (op X))).toFunctor.map g

/-- `p` is the direct image `f_*` of ind-coherent sheaves along `f`: it preserves colimits, it is
the direct image of quasi-coherent sheaves after `Ψ`, and the direct image of a coherent sheaf is
determined by `Ψ`. -/
structure SheafOperations.IsIndCohPush {X Y : C} (f : X ⟶ Y)
    (p : (S.indCoh (op X)).carrier ⟶ (S.indCoh (op Y)).carrier) : Prop where
  isContinuousExact : SSet.IsContinuousExact.{w'} p
  comp_psi : AreNaturallyEquivalent (p ≫ S.psi (op Y)) (S.psi (op X) ≫ T.push f)
  isDeterminedByPsi {F : (S.indCoh (op X)).carrier _⦋0⦌} :
    S.isCoh F → IsDeterminedByPsi S (p.app _ F)

/-- The exterior product `⊠` of two ind-coherent sheaves on `X`, a sheaf on `X × X`: it is bilinear,
it is the exterior product of quasi-coherent sheaves after `Ψ`, and the exterior product of coherent
sheaves is determined by `Ψ`. -/
structure ExteriorProduct (X : C) where
  /-- The product `X × X`. -/
  square : Limits.BinaryFan X X
  isLimit : Limits.IsLimit square
  /-- The exterior product. -/
  box : (S.indCoh (op X)).carrier ⊗ (S.indCoh (op X)).carrier ⟶ (S.indCoh (op square.pt)).carrier
  bilinear : (S.indCoh (op X)).IsBilinear (S.indCoh (op X)) box
  comp_psi : AreNaturallyEquivalent (box ≫ S.psi (op square.pt)) ((S.psi (op X) ⊗ₘ S.psi (op X)) ≫
    (S.pullback square.fst.op ⊗ₘ S.pullback square.snd.op) ≫ (T.monoidal square.pt).tensor)
  isDeterminedByPsi {F F' : (S.indCoh (op X)).carrier _⦋0⦌} :
    S.isCoh F → S.isCoh F' → IsDeterminedByPsi S (box.app _ (F, F'))

/-- The tensor product `F ⊗^! F' = Δ^! (F ⊠ F')` of ind-coherent sheaves on `X`, where `Δ` is the
diagonal of `X`. -/
def ExteriorProduct.tensor {T : SheafOperations S} {X : C} (P : ExteriorProduct T X) :
    (S.indCoh (op X)).carrier ⊗ (S.indCoh (op X)).carrier ⟶ (S.indCoh (op X)).carrier :=
  P.box ≫ S.shriek (P.isLimit.lift (Limits.BinaryFan.mk (𝟙 X) (𝟙 X))).op

end IndCoh

end ComplementaryLemmas

namespace AlgebraicGeometry.SheafCategories

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  (S : SheafCategories.{w'} C V μ) (σ : μ.SymmetricData)

variable {S σ}

variable (S) in
/-- The structure sheaf `O_Z = p^* O_B` of `p : Z → B` (source: `B = Spec k`, `O_B = k`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §F.4.1, unnumbered.
Catalogue: rt-def-e2-algebra-g-groupoid. -/
def structureSheaf {Z B : C} (p : Z ⟶ B) (OB : (S.qc (op B)).carrier _⦋0⦌) :
    (S.qc (op Z)).carrier _⦋0⦌ :=
  (S.pullback p.op).app _ OB

variable (S) in
/-- The monoidal structure on `QC(G)` given by convolution, for a groupoid `G ⇉ Z`, and its action
on `QC(Z)`.

* The product of `F` and `F'` is `comp_* (fst^* F ⊗ snd^* F')`, where `fst` and `snd` are the two
  arrows of a composable pair and `comp` is their composite.
* The unit is the direct image of the structure sheaf `O_Z` along the identity arrows.
* `F` acts on `M` by `src_* (F ⊗ tgt^* M)`.

See more: arinkin-gaitsgory-singular-support, §F.4.1, p. 142. -/
structure GroupoidConvolution (Z G : C) where
  /-- Tensor products and direct images of quasi-coherent sheaves. -/
  operations : ComplementaryLemmas.SheafOperations S
  groupoid : ComplementaryLemmas.SpaceNerve Z G
  isGroupoid : groupoid.IsGroupoid operations
  /-- The convolution. -/
  conv : SSet.MonoidalData (S.qc (op G)).carrier
  conv_bilinear : (S.qc (op G)).IsBilinear (S.qc (op G)) conv.tensor
  conv_tensor : AreNaturallyEquivalent conv.tensor (groupoid.convolution operations)
  conv_unit : ∃ e : SSet.Edge conv.unit ((operations.push groupoid.unit).app _
    (operations.monoidal Z).unit), IsInvertibleEdge e
  /-- The action on `QC(Z)`. -/
  act : conv.LeftAction (S.qc (op Z)).carrier
  act_bilinear : (S.qc (op G)).IsBilinear (S.qc (op Z)) act.act
  act_act : AreNaturallyEquivalent act.act (groupoid.action operations)

variable (σ) in
/-- `A_G := A_{QC(G)}`, the E2-algebra `Maps_{QC(G)}(e_*(O_Z), e_*(O_Z))` of the unit.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §F.4.1, unnumbered.
Catalogue: rt-def-e2-algebra-g-groupoid. -/
abbrev GroupoidConvolution.CochainAlgebra {Z G : C} (Γ : S.GroupoidConvolution Z G) : Type _ :=
  (⟨S.qc (op G), Γ.conv, Γ.conv_bilinear⟩ : SSet.MonoidalDGCat.{w'} V μ).UnitEndAlgebra σ

variable (S) in
/-- The dualizing complex `ω_Z = p^! ω_B` of `p : Z → B` (source: `B = Spec k`, `ω_B = k`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §F.4.2, unnumbered.
Catalogue: rt-def-e2-algebra-indcoh-g-groupoid. -/
def dualizing {Z B : C} (p : Z ⟶ B) (ωB : (S.indCoh (op B)).carrier _⦋0⦌) :
    (S.indCoh (op Z)).carrier _⦋0⦌ :=
  (S.shriek p.op).app _ ωB

variable (S) in
/-- The monoidal structure on `IndCoh(G)` given by convolution, for a groupoid `G ⇉ Z`, and its
action on `IndCoh(Z)`.  Inverse images are `f^!`, direct images are those of ind-coherent sheaves,
and tensor products are `⊗^!`.

* The product of `F` and `F'` is `comp_* (fst^! F ⊗^! snd^! F')`, where `fst` and `snd` are the two
  arrows of a composable pair and `comp` is their composite.
* The unit is the direct image of the dualizing complex `ω_Z` along the identity arrows.  This
  direct image is left adjoint to the inverse image, as for every closed embedding, and `ω_Z` is the
  inverse image of the structure sheaf of a point.
* `F` acts on `M` by `src_* (F ⊗^! tgt^! M)`.

See more: arinkin-gaitsgory-singular-support, §F.4.2, p. 143. -/
structure IndCohGroupoidConvolution (Z G : C) where
  /-- Tensor products and direct images of quasi-coherent sheaves. -/
  operations : ComplementaryLemmas.SheafOperations S
  groupoid : ComplementaryLemmas.SpaceNerve Z G
  isGroupoid : groupoid.IsGroupoid operations
  /-- Exterior products of ind-coherent sheaves on composable pairs. -/
  boxPairs : ComplementaryLemmas.ExteriorProduct operations groupoid.pairs
  /-- Exterior products of ind-coherent sheaves on `G`. -/
  boxArrows : ComplementaryLemmas.ExteriorProduct operations G
  /-- The direct image along the composition. -/
  compPush : (S.indCoh (op groupoid.pairs)).carrier ⟶ (S.indCoh (op G)).carrier
  isIndCohPush_compPush : operations.IsIndCohPush groupoid.comp compPush
  /-- The convolution. -/
  conv : SSet.MonoidalData (S.indCoh (op G)).carrier
  conv_bilinear : (S.indCoh (op G)).IsBilinear (S.indCoh (op G)) conv.tensor
  conv_tensor : AreNaturallyEquivalent conv.tensor
    ((S.shriek groupoid.fst.op ⊗ₘ S.shriek groupoid.snd.op) ≫ boxPairs.tensor ≫ compPush)
  /-- The direct image along the identity arrows. -/
  unitPush : (S.indCoh (op Z)).carrier ⟶ (S.indCoh (op G)).carrier
  isIndCohPush_unitPush : operations.IsIndCohPush groupoid.unit unitPush
  adj : Bicategory.Adjunction (ObjectProperty.homMk unitPush :
    (⟨(S.indCoh (op Z)).carrier, (S.indCoh (op Z)).isStable.1⟩ : SSet.QCat) ⟶
      ⟨(S.indCoh (op G)).carrier, (S.indCoh (op G)).isStable.1⟩)
    (ObjectProperty.homMk (S.shriek groupoid.unit.op))
  /-- The point. -/
  base : C
  isTerminalBase : Limits.IsTerminal base
  conv_unit : ∃ e : SSet.Edge conv.unit (unitPush.app _ (S.dualizing (isTerminalBase.from Z)
    ((S.xi (op base)).app _ (operations.monoidal base).unit))), IsInvertibleEdge e
  /-- The direct image along the source. -/
  srcPush : (S.indCoh (op G)).carrier ⟶ (S.indCoh (op Z)).carrier
  isIndCohPush_srcPush : operations.IsIndCohPush groupoid.src srcPush
  /-- The action on `IndCoh(Z)`. -/
  act : conv.LeftAction (S.indCoh (op Z)).carrier
  act_bilinear : (S.indCoh (op G)).IsBilinear (S.indCoh (op Z)) act.act
  act_act : AreNaturallyEquivalent act.act
    ((_ ◁ S.shriek groupoid.tgt.op) ≫ boxArrows.tensor ≫ srcPush)

section

variable {Z G : C} (Γ : S.IndCohGroupoidConvolution Z G)

/-- The source of an arrow. -/
abbrev IndCohGroupoidConvolution.src : G ⟶ Z :=
  Γ.groupoid.src

/-- The target of an arrow. -/
abbrev IndCohGroupoidConvolution.tgt : G ⟶ Z :=
  Γ.groupoid.tgt

/-- The identity arrows. -/
abbrev IndCohGroupoidConvolution.unit : Z ⟶ G :=
  Γ.groupoid.unit

end

variable (σ) in
/-- `A^IndCoh_G := A_{IndCoh(G)}`, the E2-algebra `Maps(e_*^IndCoh(ω_Z), e_*^IndCoh(ω_Z))`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §F.4.2, unnumbered.
Catalogue: rt-def-e2-algebra-indcoh-g-groupoid. -/
abbrev IndCohGroupoidConvolution.CochainAlgebra {Z G : C} (Γ : S.IndCohGroupoidConvolution Z G) :
    Type _ :=
  (⟨S.indCoh (op G), Γ.conv, Γ.conv_bilinear⟩ : SSet.MonoidalDGCat.{w'} V μ).UnitEndAlgebra σ

end AlgebraicGeometry.SheafCategories
