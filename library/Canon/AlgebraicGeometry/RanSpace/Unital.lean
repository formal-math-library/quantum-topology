import Canon.AlgebraicGeometry.RanSpace.Crystal
import Canon.AlgebraicGeometry.RanSpace.Monoidal
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe v w u

open CategoryTheory Simplicial

attribute [local instance] SSet.QCat.instCategoryHom

namespace AlgebraicGeometry

variable (P : Type u)

/-- A point `S ⊆ T` (`S ≠ ∅`) of `Ran⊆`, equivalently of `Ran ×_{Ran^untl} Ran^{⊆,untl}`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
structure RanSubsetPair where
  /-- The small point `S`. -/
  small : Finset P
  /-- The big point `T`. -/
  big : Finset P
  nonempty : small.Nonempty
  le : small ⊆ big

/-- The category `Ran ×_{Ran^untl} Ran^{⊆,untl}`: an arrow `(S ⊆ T) → (S ⊆ T')` for `T ⊆ T'`
(the small point is fixed by the fibre product over `Ran`).
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
instance : Preorder (RanSubsetPair P) where
  le q q' := q.small = q'.small ∧ q.big ⊆ q'.big
  le_refl _ := ⟨rfl, Finset.Subset.refl _⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

variable (V : Cat.{v, w})

/-- `D-mod(Ran ×_{Ran^untl} Ran^{⊆,untl})`, for a curve given by a bare set `P` of points and
D-modules with values in one category `V`. An object assigns to each pair `S ⊆ T` an object
`c_{S⊆T}` of `V` and to each inclusion `T ⊆ T'` a map `c_{S⊆T} → c_{S⊆T'}`, identities and
composites going to identities and composites (§C.1.9). The maps need not be invertible; the
objects for which they are form the smaller category `D-mod(−)^strict` of §C.1.10.
Left out: points that move in families over test schemes, and `!`-pullback between these.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9, with §C.1.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
abbrev RanSubsetPair.FibreDMod : Type _ :=
  LaxSection ((Functor.const (RanSubsetPair P)).obj V)

/-- `D-mod(Ran⊆)`, fibre `V`: sections over the discrete `Ran⊆`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
abbrev RanSubsetPair.DMod : Type _ :=
  (LaxSection.isStrict
    (Discrete.functor id ⋙ (Functor.const (RanSubsetPair P)).obj V)).FullSubcategory

/-- `t^! : D-mod(Ran ×_{Ran^untl} Ran^{⊆,untl}) → D-mod(Ran⊆)`, the pullback along the
identity-on-points `t : Ran⊆ → Ran ×_{Ran^untl} Ran^{⊆,untl}`: it keeps the objects `c_{S⊆T}` and
forgets the maps `c_{S⊆T} → c_{S⊆T'}`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
def RanSubsetPair.restriction : RanSubsetPair.FibreDMod P V ⥤ RanSubsetPair.DMod P V :=
  ObjectProperty.lift _ (LaxSection.pullback _ (Discrete.functor id)) fun s i j φ => by
    obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom φ)
    obtain rfl : φ = 𝟙 i := Subsingleton.elim _ _
    rw [LaxSection.map_id]
    infer_instance

/-- `Vect_{Ran^untl,indep}`: the independent category of `D-mod(Ran^untl)` (fibre `V = Vect`),
the sections `c_S` over `Ran^untl` (the nonempty finite `S ⊆ P`, GLC II §C.5.1) whose maps
`c_S → ins.unit^R(c_T) = c_T` (`S ⊆ T`) are all invertible.
See more: GLC II (Kac–Moody localization and the FLE), §H.2.1.
Catalogue: rt-not-vect-ran-untl-indep-independent-category-vacuum-case. -/
abbrev VectRanUntlIndep : Type _ :=
  (LaxSection.isStrict ((Functor.const {S : Finset P // S.Nonempty}).obj V)).FullSubcategory

end AlgebraicGeometry

namespace SSet

open AlgebraicGeometry

/-- The product `∏ᵢ X i` of simplicial sets, levelwise.
See more: GLC II (Kac–Moody localization and the FLE), §H.5, unnumbered.
Catalogue: rt-con-restriction-sheaf-unital-monoidal-categories-non-unital-ran-. -/
def pi {ι : Type u} (X : ι → SSet.{u}) : SSet.{u} where
  obj n := ∀ i, (X i).obj n
  map f := ↾fun x i => (X i).map f (x i)
  map_id n := ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    ConcreteCategory.congr_hom ((X i).map_id n) (x i)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    ConcreteCategory.congr_hom ((X i).map_comp f g) (x i)

/-- The projection `∏ᵢ X i → X i`.
See more: GLC II (Kac–Moody localization and the FLE), §H.5, unnumbered.
Catalogue: rt-con-restriction-sheaf-unital-monoidal-categories-non-unital-ran-. -/
def pi.π {ι : Type u} (X : ι → SSet.{u}) (i : ι) : pi X ⟶ X i where
  app _ := ↾fun x => x i

/-- The map `Y → ∏ᵢ X i` with components `f i`.
See more: GLC II (Kac–Moody localization and the FLE), §H.5, unnumbered.
Catalogue: rt-con-restriction-sheaf-unital-monoidal-categories-non-unital-ran-. -/
def pi.lift {ι : Type u} {X : ι → SSet.{u}} {Y : SSet.{u}} (f : ∀ i, Y ⟶ X i) : Y ⟶ pi X where
  app _ := ↾fun y i => (f i).app _ y
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun y => funext fun i =>
    NatTrans.naturality_apply (f i) g y

/-- The *pointwise monoidal structure* `A⊗!_{Ran^untl}` on sections over `Ran^untl`: a unital
monoidal structure whose tensor product is `x ⊗! y = Δ^!(x ⊠ y)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.4.6.
Catalogue: rt-con-pointwise-monoidal-structure-sections-unital-ran-space. -/
structure DiagonalPullPush.PointwiseMonoidal (D : DiagonalPullPush.{u})
    extends MonoidalData D.sections.obj where
  tensor_eq : tensor = D.pointwise

variable {P : Type u}

/-- A sheaf of categories `C^{loc,untl}` over the discrete `Ran^untl`: `C_S`, insertions
`ins_{S⊆T} : C_S → C_T` with `ins_{S⊆S} ≃ id`, `ins_{S⊆W} ≃ ins_{T⊆W} ∘ ins_{S⊆T}`, subject to
the associativity and unit coherences of a pseudofunctor `Ran^untl → SSet.QCat` (the fields and
equations of `LocallyDiscrete.mkPseudofunctor`).
See more: GLC II (Kac–Moody localization and the FLE), §11.2.4–11.2.5, unnumbered (eq. 11.4).
Catalogue: rt-con-insertion-unit-functor-ins-unit. -/
structure UnitalRanSheaf (P : Type u) where
  /-- `S ↦ C_S`. -/
  obj : Finset P → QCat.{u}
  /-- The insertion of the unit `ins_{S⊆T}`. -/
  ins {S T : Finset P} : S ⊆ T → (obj S ⟶ obj T)
  /-- The invertible 2-cell `ins_{S⊆S} ≅ id`. -/
  insId (S : Finset P) : ins (Finset.Subset.refl S) ≅ 𝟙 (obj S)
  /-- The invertible 2-cell `ins_{S⊆W} ≅ ins_{S⊆T} ≫ ins_{T⊆W}`. -/
  insComp {S T W : Finset P} (h : S ⊆ T) (h' : T ⊆ W) : ins (h.trans h') ≅ ins h ≫ ins h'
  map₂_associator {S T W Z : Finset P} (h : S ⊆ T) (h' : T ⊆ W) (h'' : W ⊆ Z) :
      (insComp (h.trans h') h'').hom ≫ Bicategory.whiskerRight (insComp h h').hom (ins h'') ≫
        (Bicategory.associator (ins h) (ins h') (ins h'')).hom ≫
        Bicategory.whiskerLeft (ins h) (insComp h' h'').inv ≫ (insComp h (h'.trans h'')).inv =
      𝟙 _ := by
    cat_disch
  map₂_left_unitor {S T : Finset P} (h : S ⊆ T) :
      (insComp (Finset.Subset.refl S) h).hom ≫ Bicategory.whiskerRight (insId S).hom (ins h) ≫
        (Bicategory.leftUnitor (ins h)).hom = 𝟙 _ := by
    cat_disch
  map₂_right_unitor {S T : Finset P} (h : S ⊆ T) :
      (insComp h (Finset.Subset.refl T)).hom ≫ Bicategory.whiskerLeft (ins h) (insId T).hom ≫
        (Bicategory.rightUnitor (ins h)).hom = 𝟙 _ := by
    cat_disch

namespace UnitalRanSheaf

variable (A : UnitalRanSheaf P)

/-- `A^loc`, the restriction of `A^{loc,untl}` along `t : Ran → Ran^untl`.
See more: GLC II (Kac–Moody localization and the FLE), §H.5, unnumbered.
Catalogue: rt-con-restriction-sheaf-unital-monoidal-categories-non-unital-ran-. -/
def restrict (S : {S : Finset P // S.Nonempty}) : QCat.{u} := A.obj S.1

/-- `A_Ran := Γ(Ran, A^loc) = ∏_{S ∈ Ran} A_S`.
See more: GLC II (Kac–Moody localization and the FLE), §H.5, unnumbered.
Catalogue: rt-con-restriction-sheaf-unital-monoidal-categories-non-unital-ran-. -/
def ranSections : SSet.{u} := pi fun S : {S : Finset P // S.Nonempty} => (A.restrict S).obj

/-- `ins.unit`, from the pullback along `pr_small` to that along `pr_big` (11.4), at `S ∈ Ran`:
`c ↦ (ins_{S⊆T}(c))_{T ⊇ S}`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.4–11.2.5, unnumbered (eq. 11.4).
Catalogue: rt-con-insertion-unit-functor-ins-unit. -/
def insUnit (S : {S : Finset P // S.Nonempty}) :
    (A.obj S.1).obj ⟶ pi fun T : {T : Finset P // S.1 ⊆ T} => (A.obj T.1).obj :=
  pi.lift fun T => (A.ins T.2).hom

/-- `ins.unit` of GLC IV: `!`-pullback along `pr_small`, then the unital-structure functor,
`A_Ran ∋ (c_S)_S ↦ (ins_{S⊆T}(c_S))_{(S⊆T) ∈ Ran⊆}`.
See more: GLC IV (ambidexterity), §B.3.4–B.3.5, unnumbered.
Catalogue: rt-con-projection-functors-indcoh-indcoh-insertion-unit-functor. -/
def insUnitPair : (pi fun S : {S : Finset P // S.Nonempty} => (A.obj S.1).obj) ⟶
    pi fun q : RanSubsetPair P => (A.obj q.big).obj :=
  pi.lift fun q => pi.π (fun S : {S : Finset P // S.Nonempty} => (A.obj S.1).obj)
    ⟨q.small, q.nonempty⟩ ≫ (A.ins q.le).hom

/-- The pushforwards `(p_{Ran})_*`, `(p_{Ran⊆,big})_*` to `IndCoh`: fibrewise `push_S : A_S → V`
over the points `i ↦ f i` (`f = val`, resp. `f = big`).
See more: GLC IV (ambidexterity), §B.3.4–B.3.5, unnumbered.
Catalogue: rt-con-projection-functors-indcoh-indcoh-insertion-unit-functor. -/
def pushforward {ι : Type u} (f : ι → Finset P) {V : SSet.{u}} (push : ∀ S, (A.obj S).obj ⟶ V) :
    (pi fun i => (A.obj (f i)).obj) ⟶ pi fun _ : ι => V :=
  pi.lift fun i => pi.π _ i ≫ push (f i)

/-- A *right-lax unital local-to-global functor* `C^loc → C^glob` (GLC II's lax unital one):
fibre functors `F_S` (`S ∈ Ran`) with 2-cells `F_S(c) → F_T(ins_{S⊆T} c)`, trivial for `S ⊆ S`,
multiplicative.
See more: GLC III: Compatibility with parabolic induction, §13.1.11, equation (13.10);
GLC II (Kac–Moody localization and the FLE), §§11.3.1–11.3.3.
Catalogue: rt-con-upgrade-natural-transformation-right-lax-unital-functors. -/
structure RightLaxUnitalFunctor (G : QCat.{u}) where
  /-- The fibre functor `F_S`. -/
  app (S : Finset P) : S.Nonempty → (A.obj S ⟶ G)
  /-- `F_S(c) → F_T(ins_{S⊆T} c)`. -/
  laxUnit {S T : Finset P} (hS : S.Nonempty) (h : S ⊆ T) : app S hS ⟶ A.ins h ≫ app T (hS.mono h)
  laxUnit_refl {S : Finset P} (hS : S.Nonempty) : laxUnit hS (Finset.Subset.refl S) =
    (Bicategory.leftUnitor _).inv ≫ Bicategory.whiskerRight (A.insId S).inv _
  laxUnit_trans {S T W : Finset P} (hS : S.Nonempty) (h : S ⊆ T) (h' : T ⊆ W) :
    laxUnit hS (h.trans h') = laxUnit hS h ≫ Bicategory.whiskerLeft _ (laxUnit (hS.mono h) h') ≫
      (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight (A.insComp h h').inv _

/-- A natural transformation of right-lax unital functors: `α_S : F_S → F'_S` commuting with
the 2-cells. Both (13.1) `Poinc ∘ J → CT ∘ Poinc` and (13.10)
`(Poinc ∘ J)^{∫ins.unit} → CT ∘ Poinc` are morphisms of this kind.
See more: GLC III: Compatibility with parabolic induction, §13.1.11, equation (13.10);
GLC II (Kac–Moody localization and the FLE), §§11.3.1–11.3.3.
Catalogue: rt-con-upgrade-natural-transformation-right-lax-unital-functors. -/
@[ext]
structure RightLaxUnitalFunctor.Hom {A : UnitalRanSheaf P} {G : QCat.{u}}
    (F F' : A.RightLaxUnitalFunctor G) where
  /-- `α_S : F_S → F'_S`. -/
  app (S : Finset P) (hS : S.Nonempty) : F.app S hS ⟶ F'.app S hS
  comm {S T : Finset P} (hS : S.Nonempty) (h : S ⊆ T) :
    F.laxUnit hS h ≫ Bicategory.whiskerLeft _ (app T (hS.mono h)) = app S hS ≫ F'.laxUnit hS h

/-- A right-lax unital functor is *strictly unital*, so that it comes from the inclusion `ι`, when
every 2-cell `F_S → ins_{S⊆T} ≫ F_T` is invertible.
See more: GLC II (Kac–Moody localization and the FLE), §11.3.5.
Catalogue: rt-con-upgrade-natural-transformation-right-lax-unital-functors. -/
def RightLaxUnitalFunctor.IsStrict {A : UnitalRanSheaf P} {G : QCat.{u}}
    (F : A.RightLaxUnitalFunctor G) : Prop :=
  ∀ {S T : Finset P} (hS : S.Nonempty) (h : S ⊆ T), IsIso (F.laxUnit hS h)

/-- The identity morphism of a right-lax unital functor, `(𝟙_F)_S = 𝟙_{F_S}`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.3.1–11.3.3.
Catalogue: rt-con-upgrade-natural-transformation-right-lax-unital-functors. -/
def RightLaxUnitalFunctor.Hom.id {A : UnitalRanSheaf P} {G : QCat.{u}}
    (F : A.RightLaxUnitalFunctor G) : F.Hom F where
  app _ _ := 𝟙 _
  comm hS h := (congrArg (fun x => F.laxUnit hS h ≫ x) (Bicategory.whiskerLeft_id _ _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The composite of morphisms of right-lax unital functors, `(α ≫ β)_S = α_S ≫ β_S`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.3.1–11.3.3.
Catalogue: rt-con-upgrade-natural-transformation-right-lax-unital-functors. -/
def RightLaxUnitalFunctor.Hom.comp {A : UnitalRanSheaf P} {G : QCat.{u}}
    {F F' F'' : A.RightLaxUnitalFunctor G} (α : F.Hom F') (β : F'.Hom F'') : F.Hom F'' where
  app S hS := α.app S hS ≫ β.app S hS
  comm {S T} hS h := (congrArg (fun x => F.laxUnit hS h ≫ x)
    (Bicategory.whiskerLeft_comp (A.ins h) (α.app T (hS.mono h)) (β.app T (hS.mono h)))).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (fun x => x ≫ _) (α.comm hS h)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (fun x => α.app S hS ≫ x) (β.comm hS h)).trans
      (Category.assoc _ _ _).symm

/-- The integration datum of `F` for `∫ins.unit ⊣ ι` (GLC II §11.4.8): a strictly unital
`∫ins.unit(F)` with the unit `η : F → ι(∫ins.unit(F))`, through which every morphism from `F` to
a strictly unital functor factors uniquely. A parameter, as `InsUnitIntegration` is.
See more: GLC II (Kac–Moody localization and the FLE), §11.4.8.
Catalogue: rt-con-upgrade-natural-transformation-right-lax-unital-functors. -/
structure RightLaxUnitalFunctor.Integration {A : UnitalRanSheaf P} {G : QCat.{u}}
    (F : A.RightLaxUnitalFunctor G) where
  /-- `∫ins.unit(F)`. -/
  integral : A.RightLaxUnitalFunctor G
  isStrict : integral.IsStrict
  /-- The unit `η_F : F → ι(∫ins.unit(F))` of `∫ins.unit ⊣ ι`. -/
  eta : F.Hom integral
  existsUnique {F' : A.RightLaxUnitalFunctor G} (hF' : F'.IsStrict) (α : F.Hom F') :
    ∃! β : integral.Hom F', eta.comp β = α

/-- The upgrade of `α : F → F'` (`F'` strictly unital) to `∫ins.unit(F) → F'`, the transpose of
`α` along `∫ins.unit ⊣ ι`. (13.10) is the upgrade of (13.1), for `F = Poinc ∘ J` and
`F' = CT ∘ Poinc` (parameters), and (13.1) = (13.10) ∘ `η`.
See more: GLC III: Compatibility with parabolic induction, §13.1.11, equation (13.10).
Catalogue: rt-con-upgrade-natural-transformation-right-lax-unital-functors. -/
noncomputable def RightLaxUnitalFunctor.Integration.upgrade {A : UnitalRanSheaf P}
    {G : QCat.{u}} {F : A.RightLaxUnitalFunctor G} (I : F.Integration)
    {F' : A.RightLaxUnitalFunctor G} (hF' : F'.IsStrict) (α : F.Hom F') : I.integral.Hom F' :=
  (I.existsUnique hF' α).exists.choose

end UnitalRanSheaf

/-- `∫ins.unit : Funct^{loc→glob,lax-untl} → Funct^{loc→glob,untl}`, the left adjoint of the
inclusion `ι` (11.2).
See more: GLC II (Kac–Moody localization and the FLE), §11.0.4, unnumbered.
Catalogue: rt-con-integrated-insertion-unit. -/
noncomputable def integratedInsUnit {U L : QCat.{u}} (ι : U ⟶ L) [Bicategory.IsRightAdjoint ι] :
    L ⟶ U :=
  Bicategory.leftAdjoint ι

/-- The data of `∫_Z ins.unit` for `Z → Ran` pseudo-proper: `ins.unit_Z : C_Z → C_{Z⊆}`
and `(pr_big)_! ⊣ (pr_big)^! : C_Ran → C_{Z⊆}`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.2.11–11.2.12.
Catalogue: rt-con-functor-z-ins-unit-endofunctor-ran-ins-unit. -/
structure InsUnitIntegration (locZ locRan : QCat.{u}) where
  /-- `C^loc_{Z⊆}`. -/
  locZSub : QCat.{u}
  /-- `ins.unit_Z`. -/
  insUnit : locZ ⟶ locZSub
  /-- `(pr_big)^!`. -/
  bigPull : locRan ⟶ locZSub
  /-- `(pr_big)_!`. -/
  bigPush : locZSub ⟶ locRan
  /-- The adjunction `(pr_big)_! ⊣ (pr_big)^!`. -/
  bigAdj : Bicategory.Adjunction bigPush bigPull

namespace InsUnitIntegration

variable {locZ locRan L : QCat.{u}}

/-- `∫_Z ins.unit = (pr_big)_! ∘ ins.unit_Z : C_Z → C_Ran` (for `Z = Ran`, (11.8)).
See more: GLC II (Kac–Moody localization and the FLE), §§11.2.11–11.2.12.
Catalogue: rt-con-functor-z-ins-unit-endofunctor-ran-ins-unit. -/
def integral (I : InsUnitIntegration locZ locRan) : locZ ⟶ locRan := I.insUnit ≫ I.bigPush

/-- For `Z = Ran`, `(diag)_! ⊣ (diag)^!`, `(pr_big)_! (diag)_! ≃ id`,
`(diag)^! ∘ ins.unit ≃ id`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.2.11–11.2.12.
Catalogue: rt-con-functor-z-ins-unit-endofunctor-ran-ins-unit. -/
structure Diagonal (I : InsUnitIntegration L L) where
  /-- `(diag)^!`. -/
  diagPull : I.locZSub ⟶ L
  /-- `(diag)_!`. -/
  diagPush : L ⟶ I.locZSub
  /-- The adjunction `(diag)_! ⊣ (diag)^!`. -/
  diagAdj : Bicategory.Adjunction diagPush diagPull
  /-- `(pr_big)_! ∘ (diag)_! ≃ id`, from `pr_big ∘ diag = id`. -/
  bigDiag : diagPush ≫ I.bigPush ≅ 𝟙 L
  /-- `(diag)^! ∘ ins.unit ≃ id`, the `T = S` component of `ins.unit`. -/
  diagIns : I.insUnit ≫ diagPull ≅ 𝟙 L

/-- (11.9) `Id ≃ (pr_big)_!(diag)_! ≃ (pr_big)_!(diag)_!(diag)^! ins.unit → ∫_Ran ins.unit`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.2.11–11.2.12.
Catalogue: rt-con-functor-z-ins-unit-endofunctor-ran-ins-unit. -/
def Diagonal.unitMap {I : InsUnitIntegration L L} (d : I.Diagonal) : 𝟙 L ⟶ I.integral :=
  d.bigDiag.inv ≫ (Bicategory.leftUnitor _).inv ≫ Bicategory.whiskerRight d.diagIns.inv _ ≫
    (Bicategory.associator _ _ _).hom ≫
    Bicategory.whiskerLeft _ (Bicategory.associator _ _ _).inv ≫
    Bicategory.whiskerLeft _ (Bicategory.whiskerRight d.diagAdj.counit _) ≫
    Bicategory.whiskerLeft _ (Bicategory.leftUnitor _).hom

end InsUnitIntegration

end SSet

namespace AlgebraicGeometry

namespace RanSubsetPair

variable (P : Type u) (V : Cat.{u, u})

/-- The fibre `{T ⊇ S}` over `S` of the small projection `Ran^{⊆,untl} → Ran^untl`,
ordered by inclusion of the big point.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
abbrev Fibre (S : Finset P) : Type u := {T : Finset P // S ⊆ T}

variable {P} in
/-- For `S ⊆ S'`, the inclusion `{T ⊇ S'} ⊆ {T ⊇ S}` of fibres.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
def fibreIncl {S S' : Finset P} (h : S ⊆ S') : Fibre P S' ⥤ Fibre P S :=
  Monotone.functor (f := fun T => ⟨T.1, h.trans T.2⟩) fun _ _ hT => hT

/-- The fibre at `S` of `D-mod(Ran ×_{Ran^untl} Ran^{⊆,untl})` as a crystal over `Ran` (values in
`V`): objects `c_T` of `V` for `T ⊇ S`, with maps `c_T → c_{T'}` for `T ⊆ T'` that need not be
invertible.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9, with §C.1.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
abbrev FibreDModLoc (S : Finset P) : Type u :=
  LaxSection ((Functor.const (Fibre P S)).obj V)

/-- The fibre at `S` of `D-mod(Ran⊆)` as a crystal over `Ran` along `pr_small` (fibre `V`): the
sections of the constant `V` over the discrete `{T ⊇ S}`, i.e. the product `∏_{T ⊇ S} V`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
abbrev DModLoc (S : Finset P) : Type u := ∀ _ : Fibre P S, V

variable {P} in
/-- The insertion `ins_{S⊆S'}` of the local unital structure on
`D-mod(Ran ×_{Ran^untl} Ran^{⊆,untl})`: restriction along `{T ⊇ S'} ⊆ {T ⊇ S}`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
def FibreDModLoc.ins {S S' : Finset P} (h : S ⊆ S') : FibreDModLoc P V S ⥤ FibreDModLoc P V S' :=
  LaxSection.pullback _ (fibreIncl h)

variable {P} in
/-- The insertion `ins_{S⊆S'}` of the local unital structure on `D-mod(Ran⊆)`: restriction along
the discrete `{T ⊇ S'} ⊆ {T ⊇ S}`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
def DModLoc.ins {S S' : Finset P} (h : S ⊆ S') : DModLoc P V S ⥤ DModLoc P V S' :=
  Pi.comap (fun _ => V) (fibreIncl h).obj

/-- The local unital structure on `D-mod(Ran ×_{Ran^untl} Ran^{⊆,untl})` over `Ran`:
`S ↦ N(FibreDModLoc S)`, insertions the restrictions `FibreDModLoc.ins`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
def fibreDModSheaf : SSet.UnitalRanSheaf P where
  obj S := ⟨nerve (FibreDModLoc P V S), inferInstance⟩
  ins h := ObjectProperty.homMk (nerveMap (FibreDModLoc.ins V h))
  insId _ := Iso.refl _
  insComp _ _ := Iso.refl _

/-- The local unital structure on `D-mod(Ran⊆)` over `Ran` (along `pr_small`):
`S ↦ N(DModLoc S)`, insertions the restrictions `DModLoc.ins`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
def dModSheaf : SSet.UnitalRanSheaf P where
  obj S := ⟨nerve (DModLoc P V S), inferInstance⟩
  ins h := ObjectProperty.homMk (nerveMap (DModLoc.ins V h))
  insId _ := Iso.refl _
  insComp _ _ := Iso.refl _

/-- `t^!` fibrewise over `S ∈ Ran`: `FibreDModLoc S → DModLoc S`, pullback along the
identity-on-points `{T ⊇ S}_discrete → {T ⊇ S}`: `(c_T)_T ↦ (c_T)_T`.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
def restrictionLoc (S : Finset P) : FibreDModLoc P V S ⥤ DModLoc P V S where
  obj s T := s.obj T
  map τ T := τ.app T

/-- `t^!` fibrewise, as 1-morphisms `(fibreDModSheaf P V).obj S ⟶ (dModSheaf P V).obj S` of
`SSet.QCat`; `t^!` is unital when these commute with the insertions up to invertible 2-cells.
See more: GLC II (Kac–Moody localization and the FLE), §I.6.3, §I.6.9.
Catalogue: rt-con-restriction-functor-t-used-compare-unital-structures-ran-ran. -/
def restrictionLocHom (S : Finset P) : (fibreDModSheaf P V).obj S ⟶ (dModSheaf P V).obj S :=
  ObjectProperty.homMk (nerveMap (restrictionLoc P V S))

end RanSubsetPair

end AlgebraicGeometry
