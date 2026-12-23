import Canon.AlgebraicGeometry.Prestack.Passable

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

noncomputable section

namespace SSet

/-- An exact functor `F : X ⟶ Y` between cocomplete stable ∞-categories is *continuous* if it
preserves small filtered (`ℵ₀`-filtered) colimits; equivalently, all small colimits, or direct sums.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §5.1.6.
Catalogue: rt-def-continuous-functor. -/
def IsContinuous.{w', u'} {X Y : SSet.{u'}} (F : X ⟶ Y) : Prop :=
  IsExact F ∧ ∀ (K : SSet.{u'}) (_ : ∀ n, Small.{w'} (K.obj n)) (p : K ⟶ X)
    (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{w'} Cardinal.aleph0 K → IsColimitCocone c →
      MapsToColimit F c

/-- The morphisms of `1-Cat^{St,cocmpl}_cont`, the 1-full subcategory of `1-Cat^{St,cocmpl}`
(cocomplete stable ∞-categories) whose morphisms are the continuous functors. Cocomplete
categories are taken presentable, as the source assumes throughout (Chapter 1, §5.1.5,
footnote 8); so the objects are the stable presentable ∞-categories. Only the morphism class is
given: its multiplicativity, the wide subcategory that it cuts out and the (∞,1)-categorical
structure of `1-Cat^{St,cocmpl}_cont` are not rendered.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §5.1.6.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §5.1.5,
footnote 8.
Catalogue: rt-def-continuous-functor. -/
def StCocmplCont.morphisms.{w', u'} : MorphismProperty
    (ObjectProperty.FullSubcategory fun X : SSet.{u'} => IsStable X ∧ IsPresentable.{w'} X) :=
  fun _ _ f => IsContinuous.{w'} f.hom

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- A self-duality of a DG category `C` with counit `ev : C × C → V`: a duality datum with
dual `C` on a tensor product `pair : C × C → T`: a unit `u ∈ C ⊗ C`, `id ⊗ ev` and `ev ⊗ id`
(`(c ⊠ ξ, c') ↦ ev(ξ, c') · c`, `(ξ', c ⊠ ξ) ↦ ev(ξ', c) · ξ`) and the zig-zag equivalences.
See more: Arinkin et al., The stack of local systems with restricted variation, Definition E.4.2.
Catalogue: rt-def-duality-adapted. -/
structure DGCat.SelfDuality (C : DGCat.{w} V μ) {T : SSet.{u}} (pair : C.carrier ⊗ C.carrier ⟶ T)
    (ev : C.carrier ⊗ C.carrier ⟶ V) where
  /-- The symmetry of the tensor product of `V`. -/
  symmetric : μ.SymmetricData
  isTensorProduct : DGCat.IsTensorProduct symmetric C C pair
  isBilinear_ev : C.IsBilinear C ev
  unit : T _⦋0⦌
  contract : T ⊗ C.carrier ⟶ C.carrier
  continuous_contract (c : C.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 T) (const c) ≫ contract)
  pair_contract : IsNatEquiv (pair ▷ C.carrier ≫ contract)
    (lift (lift (fst (C.carrier ⊗ C.carrier) C.carrier ≫ snd C.carrier C.carrier)
      (snd (C.carrier ⊗ C.carrier) C.carrier) ≫ ev)
      (fst (C.carrier ⊗ C.carrier) C.carrier ≫ fst C.carrier C.carrier) ≫ C.action.act)
  zigzag : IsNatEquiv (lift (const unit) (𝟙 C.carrier) ≫ contract) (𝟙 C.carrier)
  contractDual : C.carrier ⊗ T ⟶ C.carrier
  continuous_contractDual (ξ : C.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (const ξ) (𝟙 T) ≫ contractDual)
  pair_contractDual : IsNatEquiv (C.carrier ◁ pair ≫ contractDual)
    (lift (lift (fst C.carrier (C.carrier ⊗ C.carrier))
      (snd C.carrier (C.carrier ⊗ C.carrier) ≫ fst C.carrier C.carrier) ≫ ev)
      (snd C.carrier (C.carrier ⊗ C.carrier) ≫ snd C.carrier C.carrier) ≫ C.action.act)
  zigzagDual : IsNatEquiv (lift (𝟙 C.carrier) (const unit) ≫ contractDual) (𝟙 C.carrier)

/-- A DG category `C` with a pairing `P : C × C → V` is *duality-adapted* if `P` is the counit of
a self-duality of `C`; for `C = QLisse(Y)`, `Y` smooth, `P(E₁, E₂) = C·(Y, E₁ ⊗^! E₂)` (E.8).
See more: Arinkin et al., The stack of local systems with restricted variation, Definition E.4.2.
Catalogue: rt-def-duality-adapted. -/
def DGCat.IsDualityAdapted (C : DGCat.{w} V μ) (P : C.carrier ⊗ C.carrier ⟶ V) : Prop :=
  ∃ (T : SSet.{u}) (pair : C.carrier ⊗ C.carrier ⟶ T), Nonempty (C.SelfDuality pair P)

namespace SymmetricMonoidalDGCat

/-- An `A`-module category, for `A` a symmetric monoidal DG category: a DG category `M`
with an action `A × M → M` that is `V`-bilinear (continuous in each variable and balanced).
See more: Arinkin et al., The stack of local systems with restricted variation, §C.2.5, unnumbered.
Catalogue: rt-def-dual-module-category-m. -/
structure ModuleCategory (A : SymmetricMonoidalDGCat.{w} V μ) where
  cat : DGCat.{w} V μ
  act : A.monoidal.LeftAction cat.carrier
  bilinear : A.IsBilinear cat act.act

/-- The `A`-module structure on the dual `M^∨` of an `A`-module category `M` that is dualizable as
a plain DG category (duality datum `D`, `M^∨ = D.dual`, identified in the source with a category
of functors from `M` to `Vect_e`), via the action on the source: a `V`-bilinear action of `A` on
`M^∨` with an invertible natural transformation `ev(a · ξ, m) → ev(ξ, a · m)` that carries the
associator of `M^∨` to that of `M` composed with the braiding
(`ev((a ⊗ b) · ξ, m) → ev(ξ, b · (a · m))` both ways) and the unitor of `M^∨` to that of `M`, to
first order (composites of edges; higher coherences not recorded).
See more: Arinkin et al., The stack of local systems with restricted variation, §C.2.5, unnumbered.
Catalogue: rt-def-dual-module-category-m. -/
structure ModuleCategory.DualModule {A : SymmetricMonoidalDGCat.{w} V μ} (M : A.ModuleCategory)
    (D : M.cat.DualityDatum) where
  act : A.monoidal.LeftAction D.dual.carrier
  bilinear : A.IsBilinear D.dual act.act
  /-- The natural transformation `ev(a · ξ, m) → ev(ξ, a · m)`. -/
  evAct : Homotopy ((α_ A.carrier D.dual.carrier M.cat.carrier).inv ≫
      act.act ▷ M.cat.carrier ≫ D.ev)
    (lift (snd A.carrier _ ≫ fst D.dual.carrier M.cat.carrier)
      (lift (fst A.carrier _) (snd A.carrier _ ≫ snd D.dual.carrier M.cat.carrier) ≫ M.act.act) ≫
        D.ev)
  evAct_invertible : evAct.ComponentwiseInvertible
  evAct_associator (a b : A.carrier _⦋0⦌) (ξ : D.dual.carrier _⦋0⦌) (m : M.cat.carrier _⦋0⦌) :
    ∃ h k c : V _⦋1⦌,
      IsComposite ((lift (𝟙 D.dual.carrier) (const m) ≫ D.ev).app _
          (act.associator.component (a, b, ξ)).edge)
        (evAct.component (a, act.act.app _ (b, ξ), m)).edge h ∧
      IsComposite h (evAct.component (b, ξ, M.act.act.app _ (a, m))).edge c ∧
      IsComposite (evAct.component (A.monoidal.tensor.app _ (a, b), ξ, m)).edge
        ((lift (const ξ) (𝟙 M.cat.carrier) ≫ D.ev).app _
          ((lift (𝟙 A.carrier) (const m) ≫ M.act.act).app _
            (A.symmetric.braiding.component (b, a)).edge)) k ∧
      IsComposite k ((lift (const ξ) (𝟙 M.cat.carrier) ≫ D.ev).app _
        (M.act.associator.component (b, a, m)).edge) c
  evAct_unitor (ξ : D.dual.carrier _⦋0⦌) (m : M.cat.carrier _⦋0⦌) :
    IsComposite (evAct.component (A.monoidal.unit, ξ, m)).edge
      ((lift (const ξ) (𝟙 M.cat.carrier) ≫ D.ev).app _ (M.act.unitor.component m).edge)
      ((lift (𝟙 D.dual.carrier) (const m) ≫ D.ev).app _ (act.unitor.component ξ).edge)

/-- The action on `M^∨` is through the source: `ev(a · ξ, m) ≃ ev(ξ, a · m)` naturally.
See more: Arinkin et al., The stack of local systems with restricted variation, §C.2.5, unnumbered.
Catalogue: rt-def-dual-module-category-m. -/
theorem ModuleCategory.DualModule.ev_act {A : SymmetricMonoidalDGCat.{w} V μ}
    {M : A.ModuleCategory} {D : M.cat.DualityDatum} (N : M.DualModule D) :
    IsNatEquiv ((α_ A.carrier D.dual.carrier M.cat.carrier).inv ≫
      N.act.act ▷ M.cat.carrier ≫ D.ev)
    (lift (snd A.carrier _ ≫ fst D.dual.carrier M.cat.carrier)
      (lift (fst A.carrier _) (snd A.carrier _ ≫ snd D.dual.carrier M.cat.carrier) ≫ M.act.act) ≫
        D.ev) :=
  ⟨N.evAct, N.evAct_invertible⟩

/-- The dual `A`-module category `M^∨`.
See more: Arinkin et al., The stack of local systems with restricted variation, §C.2.5, unnumbered.
Catalogue: rt-def-dual-module-category-m. -/
def ModuleCategory.DualModule.toModuleCategory {A : SymmetricMonoidalDGCat.{w} V μ}
    {M : A.ModuleCategory} {D : M.cat.DualityDatum} (N : M.DualModule D) : A.ModuleCategory :=
  ⟨D.dual, N.act, N.bilinear⟩

variable {A : SymmetricMonoidalDGCat.{w} V μ}

/-- The self-duality `(C.3)` of a semi-rigid `A`: a self-duality of `A` on the tensor
square of `S` whose unit is `R_A = comult_A(𝟙_A)` (Lemma C.3.3), with its counit `ε`.
See more: Arinkin et al., The stack of local systems with restricted variation, §C.3.6, unnumbered.
Catalogue: rt-def-functor. -/
structure SemiRigidStructure.SelfDuality (S : A.SemiRigidStructure) where
  counit : A.carrier ⊗ A.carrier ⟶ V
  duality : A.toDGCat.SelfDuality S.pair counit
  unit_eq : duality.unit = S.comult.app _ A.monoidal.unit

/-- `Γ_{!,A} : A → Vect_e`, the functor dual, under the self-duality `(C.3)`, to the unit functor
`Vect_e → A`, `v ↦ v · 𝟙_A`: `Γ_{!,A}(a) = ε(a, 𝟙_V · 𝟙_A)`.
See more: Arinkin et al., The stack of local systems with restricted variation, §C.3.6, unnumbered.
Catalogue: rt-def-functor. -/
def SemiRigidStructure.SelfDuality.gammaShriek {S : A.SemiRigidStructure} (σ : S.SelfDuality) :
    A.carrier ⟶ V :=
  lift (𝟙 A.carrier) (const (A.action.act.app _ (μ.unit, A.monoidal.unit))) ≫ σ.counit

/-- The data of `coact_M`: the tensor product `pair : A × M → A ⊗ M` and
`Id_A ⊗ act_M` restricted along `(u, m) ↦ u ⊠ m`, `(A ⊗ A) × M → A ⊗ M`, continuous in each
variable with `(a ⊠ b, m) ↦ a ⊠ (b · m)` (which determines it, `A ⊗ A` being a tensor product).
See more: Arinkin et al., The stack of local systems with restricted variation, §C.5.1, unnumbered.
Catalogue: rt-con-coaction-functor-coact-m. -/
structure ModuleCategory.CoactionData (S : A.SemiRigidStructure) (M : A.ModuleCategory) where
  tensor : SSet.{u}
  pair : A.carrier ⊗ M.cat.carrier ⟶ tensor
  isTensorProduct : DGCat.IsTensorProduct S.duality.symmetric A.toDGCat M.cat pair
  idAct : S.square ⊗ M.cat.carrier ⟶ tensor
  continuous_idAct_left (m : M.cat.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 _) (const m) ≫ idAct)
  continuous_idAct_right (x : S.square _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (const x) (𝟙 _) ≫ idAct)
  pair_idAct : IsNatEquiv (S.pair ▷ M.cat.carrier ≫ idAct)
    ((α_ A.carrier A.carrier M.cat.carrier).hom ≫ A.carrier ◁ M.act.act ≫ pair)

/-- `coact_M : M → A ⊗ M`, the `A`-dual of `act_M` under the self-duality of `A`: the composite
`M → A ⊗ A ⊗ M → A ⊗ M` of `R_A ⊗ Id_M` and `Id_A ⊗ act_M`, `m ↦ (Id_A ⊗ act_M)(R_A ⊠ m)`.
See more: Arinkin et al., The stack of local systems with restricted variation, §C.5.1, unnumbered.
Catalogue: rt-con-coaction-functor-coact-m. -/
def ModuleCategory.CoactionData.coact {S : A.SemiRigidStructure} {M : A.ModuleCategory}
    (K : M.CoactionData S) : M.cat.carrier ⟶ K.tensor :=
  lift (const (S.comult.app _ A.monoidal.unit)) (𝟙 _) ≫ K.idAct

end SymmetricMonoidalDGCat

end SSet
