import Canon.AlgebraicGeometry.RanSpace.DScheme
import Canon.AlgebraicGeometry.RanSpace.HorizontalDisk.Functor
import Canon.InfinityCat.FamilyColimit
import Canon.LanglandsStatement.RestrictionFamily
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

namespace SSet

/-- The vertex of the codiscrete simplex `E[0]` (upstream `codiscreteSimplex`).
See more: Gaitsgory, The contractibility of the space of rational maps, §2.3.1, unnumbered.
Catalogue: rt-def-independent-category-d-modules-d. -/
def codiscreteVertex : (codiscreteSimplex.{w}.obj ⦋0⦌) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨⟨0⟩⟩

/-- The limit `lim_{Δs} X` of a semi-cosimplicial ∞-category `X : Δs → SSet`, as the end
`∫_{[n]} Fun(E[n], X^n)` (`E[n]` the codiscrete simplex): a `k`-simplex is a family
`Δ[k] × E[n] → X^n` with `X(f) ∘ φ_m = φ_n ∘ E(f)` for every face map `f : [m] → [n]`.
See more: Gaitsgory, The contractibility of the space of rational maps, §2.3.1, unnumbered.
Catalogue: rt-def-independent-category-d-modules-d. -/
def semiTot (X : SemiSimplexCategory ⥤ SSet.{w}) : SSet.{w} where
  obj k := {φ : ∀ n : SemiSimplexCategory, stdSimplex.obj k.unop ⊗
      codiscreteSimplex.{w}.obj (SemiSimplexCategory.toSimplexCategory.obj n) ⟶ X.obj n //
    ∀ ⦃m n⦄ (f : m ⟶ n), φ m ≫ X.map f =
      (_ ◁ codiscreteSimplex.map (SemiSimplexCategory.toSimplexCategory.map f)) ≫ φ n}
  map g := ↾fun φ => ⟨fun n => (SSet.stdSimplex.map g.unop ▷ _) ≫ φ.1 n, fun m n f => by
    rw [Category.assoc, φ.2 f, ← whisker_exchange_assoc]⟩
  map_id k := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext <| funext fun n => by
    change (SSet.stdSimplex.map (𝟙 k.unop) ▷ _) ≫ (φ : Subtype _).1 n = (φ : Subtype _).1 n
    erw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]
  map_comp g h := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext <| funext fun n => by
    change (SSet.stdSimplex.map (h.unop ≫ g.unop) ▷ _) ≫ _ =
      (SSet.stdSimplex.map h.unop ▷ _) ≫ (SSet.stdSimplex.map g.unop ▷ _) ≫ _
    erw [CategoryTheory.Functor.map_comp, comp_whiskerRight, Category.assoc]

/-- The forgetful functor `lim_{Δs} X → X^0`: evaluation at `[0]` and at the vertex of `E[0]`.
See more: Gaitsgory, The contractibility of the space of rational maps, §2.3.1, unnumbered.
Catalogue: rt-def-independent-category-d-modules-d. -/
def semiTot.forget (X : SemiSimplexCategory ⥤ SSet.{w}) : semiTot X ⟶ X.obj ⦋0⦌ₛ where
  app k := ↾fun φ => ((φ : Subtype _).1 ⦋0⦌ₛ).app k (stdSimplex.objEquiv.symm (𝟙 _),
    (codiscreteSimplex.obj ⦋0⦌).map (SimplexCategory.const k.unop ⦋0⦌ 0).op codiscreteVertex)
  naturality k k' g := ConcreteCategory.hom_ext _ _ fun φ => by
    change ((φ : Subtype _).1 _).app k' _ = (X.obj _).map g (((φ : Subtype _).1 _).app k _)
    erw [← NatTrans.naturality_apply ((φ : Subtype _).1 ⦋0⦌ₛ) g]
    all_goals
      refine congrArg (fun p => ((φ : Subtype _).1 ⦋0⦌ₛ).app k' p) (Prod.ext rfl ?_)
      change _ = (codiscreteSimplex.obj ⦋0⦌).map g ((codiscreteSimplex.obj ⦋0⦌).map _ _)
      erw [← CategoryTheory.Functor.map_comp_apply]
      exact congrArg (fun f => (codiscreteSimplex.obj ⦋0⦌).map f codiscreteVertex)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end SSet

namespace AlgebraicGeometry.DModuleTheory

variable (T : DModuleTheory.{u})

/-- `D^!(Y_{Δs}) : Δs → DGCat`, `[n] ↦ D(Y_n)`, with the `!`-pullbacks along the face maps.
See more: Gaitsgory, The contractibility of the space of rational maps, §2.3.1, unnumbered.
Catalogue: rt-def-independent-category-d-modules-d. -/
noncomputable def shriekDiagram (Y : SemiSimplexCategoryᵒᵖ ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)) :
    SemiSimplexCategory ⥤ SSet.{u + 1} where
  obj n := T.D (Y.obj (op n))
  map f := T.upperShriek (Y.map f.op)
  map_id n := by rw [op_id, Y.map_id, T.upperShriek_id]
  map_comp f g := by rw [op_comp, Y.map_comp, T.upperShriek_comp]

/-- The independent category `D(Y_indep) := lim_{Δs} D^!(Y_{Δs})` of a semi-simplicial prestack.
See more: Gaitsgory, The contractibility of the space of rational maps, §2.3.1, unnumbered.
Catalogue: rt-def-independent-category-d-modules-d. -/
noncomputable abbrev indep (Y : SemiSimplexCategoryᵒᵖ ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)) :
    SSet.{u + 1} :=
  SSet.semiTot (T.shriekDiagram Y)

/-- The forgetful functor (2.4) `D(Y_indep) → D(Y)`, `Y = Y_{Δs}([0])`.
See more: Gaitsgory, The contractibility of the space of rational maps, §2.3.1, unnumbered.
Catalogue: rt-def-independent-category-d-modules-d. -/
noncomputable def indepForget (Y : SemiSimplexCategoryᵒᵖ ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)) :
    T.indep Y ⟶ T.D (Y.obj (op ⦋0⦌ₛ)) :=
  SSet.semiTot.forget _

/-- `D(Y)` as an object of the homotopy 2-category `QCat`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.3.
Catalogue: rt-con-forgetful-functor-e-left-adjoint-e. -/
abbrev qcat (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : SSet.QCat.{u + 1} := ⟨T.D Y, T.quasicategory Y⟩

variable {S : Type v} [Category.{v} S] {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)}

/-- The tautological functor `e(I)^! : D(Y) → D(Z(I))` for `Y = colim_{I ∈ S} Z(I)` (the leg of
`D(Y) = lim_{S^op} D^!(Z)`): `!`-pullback along `Z(I) → Y`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.3.
Catalogue: rt-con-forgetful-functor-e-left-adjoint-e. -/
noncomputable def restrictLeg (c : Cocone Z) (I : S) : T.D c.pt ⟶ T.D (Z.obj I) :=
  T.upperShriek (c.ι.app I)

/-- The left adjoints `e(I)_! ⊣ e(I)^!`, with the adjunctions in the homotopy 2-category.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.3.
Catalogue: rt-con-forgetful-functor-e-left-adjoint-e. -/
structure PushforwardData (c : Cocone Z) where
  /-- `e(I)_! : D(Z(I)) → D(Y)`. -/
  left (I : S) : T.qcat (Z.obj I) ⟶ T.qcat c.pt
  /-- `e(I)_! ⊣ e(I)^!`. -/
  adj (I : S) : Bicategory.Adjunction (left I) (ObjectProperty.homMk (T.restrictLeg c I))

end AlgebraicGeometry.DModuleTheory

namespace ComplementaryLemmas.DModuleTheory

open AlgebraicGeometry LanglandsStatement

variable (T : DModuleTheory.{u}) {S : Type u} [SmallCategory S]
  (Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u))

/-- The functor `D^!(Z) : Sᵒᵖ → DGCat`, `I ↦ D(Z(I))`, with the `!`-pullbacks as transitions.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.2.
Catalogue: rt-con-explicit-description-two-functors-realizing-d-limit-colimit. -/
noncomputable def pullbackDiagram : AsSmall.{u + 1} Sᵒᵖ ⥤ SSet.{u + 1} where
  obj I := T.D (Z.obj (AsSmall.down.obj I).unop)
  map f := T.upperShriek (Z.map (AsSmall.down.map f).unop)
  map_id I := by
    rw [CategoryTheory.Functor.map_id, unop_id, CategoryTheory.Functor.map_id, T.upperShriek_id]
  map_comp f g := by rw [Functor.map_comp, unop_comp, Functor.map_comp, T.upperShriek_comp]

/-- The total space of the family of the `D(Z(I))` over `S`: its Cartesian edges are the
`!`-pullbacks `(Z f)^!`, its coCartesian edges, where they exist, the `!`-pushforwards `(Z f)_!`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.1, §1.4.2.
Catalogue: rt-con-explicit-description-two-functors-realizing-d-limit-colimit. -/
noncomputable abbrev pullbackFamily : SSet.{u + 1} := restrictionFamily (pullbackDiagram T Z)

/-- The part `D(Z(I))` of the family.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.1, §1.4.2.
Catalogue: rt-con-explicit-description-two-functors-realizing-d-limit-colimit. -/
noncomputable def member (I : S) : T.D (Z.obj I) ⟶ pullbackFamily T Z :=
  SSet.opFunctorCompOpFunctorIso.inv.app (T.D (Z.obj I)) ≫ SSet.opFunctor.map
    (InfinityCat.Monadicity.valueIncl (pullbackDiagram T Z ⋙ SSet.opFunctor)
      (AsSmall.up.obj (op I)))

variable {Z}

/-- The functors `e(I)^! : D(Y) → D(Z(I))`, all at once: `(F, I) ↦ e(I)^! F`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.3.
Catalogue: rt-con-explicit-description-two-functors-realizing-d-limit-colimit. -/
noncomputable def restriction (c : Cocone Z) :
    T.D c.pt ⊗ (nerve (AsSmall.{u + 1} Sᵒᵖ)).op ⟶ pullbackFamily T Z :=
  restrictionFamilyCone
    { app := fun I => T.restrictLeg c (AsSmall.down.obj I).unop
      naturality := fun I J f => by
        change 𝟙 _ ≫ T.upperShriek _ = T.upperShriek _ ≫ T.upperShriek _
        rw [Category.id_comp, ← T.upperShriek_comp, c.w] }

end ComplementaryLemmas.DModuleTheory

namespace AlgebraicGeometry.DModuleTheory

open ComplementaryLemmas.DModuleTheory InfinityCat CartesianMonoidalCategory

variable (T : DModuleTheory.{u}) {S : Type u} [SmallCategory S]
  {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)}

section

/-- The hom-categories of the homotopy 2-category `QCat`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.4, Equation (1.7).
Catalogue: rt-con-explicit-description-two-functors-realizing-d-limit-colimit. -/
local instance homCategoryQCat (a b : SSet.QCat.{u + 1}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The two mutually inverse functors of (1.5), described in (1.7), for `Y = colim_{I ∈ S} Z(I)`:
`Φ : colim_S D(Z(I)) → D(Y)`, given by the functors `e(I)_!`, and
`Ψ : D(Y) → colim_S D(Z(I))`, `F ↦ colim_I ins_I(e(I)^! F)`. Here `colim_S D(Z(I))` is the colimit
along the `!`-pushforwards `(Z f)_!`, the left adjoints of the `(Z f)^!`, which have to exist; it is
taken in presentable ∞-categories and functors that preserve colimits, since the categories
`D(Y)` of a `D`-module theory carry no linear structure (forgetting it preserves colimits).
The source's prestacks have values in ∞-groupoids, those here, and their colimit, in sets.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.4, Equation (1.7).
Catalogue: rt-con-explicit-description-two-functors-realizing-d-limit-colimit. -/
structure ColimitPresentation (c : Cocone Z) extends T.PushforwardData c where
  /-- `Y = colim_{I ∈ S} Z(I)`: the cocone `c` is a colimit of prestacks. -/
  isColimit : IsColimit c
  /-- `colim_S D(Z(I))`. -/
  colim : SSet.QCat.{u + 1}
  /-- The insertions `ins_I : D(Z(I)) → colim_S D(Z(I))`, all at once. -/
  cocone : pullbackFamily T Z ⟶ colim.obj
  /-- `colim_S D(Z(I))` is the colimit of the `D(Z(I))` along the `!`-pushforwards. -/
  isFamilyColimit : IsFamilyColimit.{u} (LanglandsStatement.restrictionFamily.proj _) cocone
  /-- `Φ`. -/
  fromColim : colim ⟶ T.qcat c.pt
  /-- `Φ ∘ ins_I ≃ e(I)_!`. -/
  fromColimIns (I : S) : ObjectProperty.homMk (member T Z I ≫ cocone) ≫ fromColim ≅ left I
  /-- `Ψ`. -/
  toColim : T.qcat c.pt ⟶ colim
  /-- `Ψ(F) = colim_I ins_I(e(I)^! F)`, naturally in `F`: there is a transformation from
  `(F, I) ↦ ins_I(e(I)^! F)` to `(F, I) ↦ Ψ(F)` which for every `F` is a colimit cocone. -/
  toColim_isColimit : ∃ h : (T.D c.pt ⊗ (nerve (AsSmall.{u + 1} Sᵒᵖ)).op) ⊗ Δ[1] ⟶ colim.obj,
    SSet.ι₀ ≫ h = restriction T c ≫ cocone ∧ SSet.ι₁ ≫ h = fst _ _ ≫ toColim.hom ∧
    ∀ F : (T.D c.pt) _⦋0⦌,
      IsColimitCocone (lift (SSet.const F) (𝟙 _) ▷ Δ[1] ≫ h) (toColim.hom.app _ F)
  /-- `Φ ⊣ Ψ`. -/
  adjColim : Bicategory.Adjunction fromColim toColim
  /-- The unit `id → Ψ ∘ Φ` is invertible. -/
  isIso_unit : IsIso adjColim.unit
  /-- The counit `Φ ∘ Ψ → id` is invertible. -/
  isIso_counit : IsIso adjColim.counit

end

variable {T} in
/-- The insertion `ins_I : D(Z(I)) → colim_S D(Z(I))`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.4.4, Equation (1.7).
Catalogue: rt-con-explicit-description-two-functors-realizing-d-limit-colimit. -/
noncomputable def ColimitPresentation.ins {c : Cocone Z} (P : T.ColimitPresentation c) (I : S) :
    T.qcat (Z.obj I) ⟶ P.colim :=
  ObjectProperty.homMk (member T Z I ≫ P.cocone)

end AlgebraicGeometry.DModuleTheory

namespace AlgebraicGeometry

open scoped TensorProduct

/-- A commutative algebra in `D-mod(X)`, `X = Spec R`: a commutative `R`-algebra with a
flat connection along `X`.
See more: GLC II (Kac–Moody localization and the FLE), §C.8.4.
Catalogue: rt-con-factorization-algebra-functor-commutative-algebra-objects. -/
structure CommDAlgebra (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] where
  /-- The underlying ring. -/
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra R carrier]
  [algebraBase : Algebra k carrier]
  [scalarTower : IsScalarTower k R carrier]
  /-- The flat connection. -/
  conn : FlatConnection k R carrier

attribute [instance] CommDAlgebra.commRing CommDAlgebra.algebra CommDAlgebra.algebraBase
  CommDAlgebra.scalarTower

namespace CommDAlgebra
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- `ComAlg(D-mod(X))`, with the horizontal `R`-algebra maps as morphisms.
See more: GLC II (Kac–Moody localization and the FLE), §C.8.4.
Catalogue: rt-con-factorization-algebra-functor-commutative-algebra-objects. -/
instance : Category.{u} (CommDAlgebra k R) where
  Hom A B := {ψ : A.carrier →ₐ[R] B.carrier // ∀ θ a, ψ (A.conn θ a) = B.conn θ (ψ a)}
  id A := ⟨AlgHom.id R _, fun _ _ => rfl⟩
  comp f g := ⟨g.1.comp f.1, fun θ a => by simp only [AlgHom.comp_apply, f.2, g.2]⟩

/-- The derivation `θ ⊗ id` of `R ⊗_k R'`.
See more: GLC II (Kac–Moody localization and the FLE), §C.9.1.
Catalogue: rt-con-constant-algebra-functor-r-r-o-x. -/
noncomputable def constDerivation (B : Type u) [CommRing B] [Algebra k B] (θ : Derivation k R R) :
    Derivation k (R ⊗[k] B) (R ⊗[k] B) :=
  Derivation.mk' (TensorProduct.map θ.toLinearMap LinearMap.id) fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, smul_eq_mul, mul_zero, add_zero]
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', add_smul, smul_add]; abel
    | tmul r b =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [mul_zero, map_zero, smul_eq_mul, TensorProduct.map_tmul,
          Derivation.coeFn_coe, LinearMap.id_coe, id_eq, zero_mul, add_zero]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_smul, smul_add]; abel
      | tmul r' b' => simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_comm b b',
          TensorProduct.map_tmul, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
          LinearMap.id_coe, id_eq, TensorProduct.add_tmul]

/-- The constant-algebra functor `ComAlg(Vect) → ComAlg(D-mod(X))`, `R' ↦ R' ⊗ O_X = R ⊗_k R'`
with `∇_θ = θ ⊗ id`.
See more: GLC II (Kac–Moody localization and the FLE), §C.9.1.
Catalogue: rt-con-constant-algebra-functor-r-r-o-x. -/
noncomputable def constant : CommAlgCat.{u} k ⥤ CommDAlgebra k R where
  obj B :=
    { carrier := R ⊗[k] B
      conn :=
        { toFun := constDerivation B
          map_add' _ _ := Derivation.ext fun x => by
            induction x using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | add x y hx hy => simp only [map_add, hx, hy]
            | tmul r b => simp only [constDerivation, Derivation.coe_add_linearMap,
                Derivation.coe_mk', TensorProduct.map_tmul, LinearMap.add_apply,
                Derivation.coeFn_coe, LinearMap.id_coe, id_eq, TensorProduct.add_tmul,
                Derivation.coe_add, Pi.add_apply]
          map_smul' _ _ := Derivation.ext fun x => by
            induction x using TensorProduct.induction_on with
            | zero => simp only [map_zero, RingHom.id_apply]
            | add x y hx hy => simp only [map_add, hx, hy]
            | tmul r b => simp only [constDerivation, Derivation.coe_smul_linearMap,
                Derivation.coe_mk', TensorProduct.map_tmul, LinearMap.smul_apply,
                Derivation.coeFn_coe, LinearMap.id_coe, id_eq, RingHom.id_apply,
                Derivation.coe_smul, Pi.smul_apply, TensorProduct.smul_tmul']
          map_lie' := @fun θ η => Derivation.ext fun x => by
            induction x using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | add x y hx hy => simp only [map_add, hx, hy]
            | tmul r b => simp only [constDerivation, Derivation.commutator_coe_linear_map,
                LieRing.of_associative_ring_bracket, Derivation.coe_mk', TensorProduct.map_tmul,
                LinearMap.sub_apply, Module.End.mul_apply, Derivation.coeFn_coe,
                LinearMap.id_coe, id_eq, TensorProduct.sub_tmul, Derivation.commutator_apply]
          map_smul_apply' _ _ := Derivation.ext fun x => by
            induction x using TensorProduct.induction_on with
            | zero => simp only [LieHom.coe_mk, map_zero, IsScalarTower.coe_toAlgHom',
                Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
                RingHom.id_apply]
            | add x y hx hy => simp only [map_add, hx, hy]
            | tmul r b => simp only [LieHom.coe_mk, constDerivation,
                Derivation.coe_smul_linearMap, Derivation.coe_mk', TensorProduct.map_tmul,
                LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul, LinearMap.id_coe,
                id_eq, IsScalarTower.coe_toAlgHom', Algebra.TensorProduct.algebraMap_apply,
                Algebra.algebraMap_self, RingHom.id_apply, Derivation.coe_smul, Pi.smul_apply,
                Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          apply_lie' _ _ := by
            simp only [Derivation.bracket_eq_fun, IsScalarTower.coe_toAlgHom',
              Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
              LieHom.coe_mk, constDerivation, Derivation.coe_mk', TensorProduct.map_tmul,
              Derivation.coeFn_coe, LinearMap.id_coe, id_eq] } }
  map f := ⟨Algebra.TensorProduct.map (AlgHom.id R R) f.hom, fun θ a => by
    induction a using TensorProduct.induction_on with
    | zero => simp only [LieHom.coe_mk, map_zero]
    | add a a' ha ha' => simp only [map_add, ha, ha']
    | tmul r b => simp only [LieHom.coe_mk, constDerivation, Derivation.coe_mk',
        TensorProduct.map_tmul, Derivation.coeFn_coe, LinearMap.id_coe, id_eq,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id]⟩
  map_id _ := Subtype.ext <| Algebra.TensorProduct.ext' fun _ _ => rfl
  map_comp _ _ := Subtype.ext <| Algebra.TensorProduct.ext' fun _ _ => rfl

/-- The functor `Fact : ComAlg(D-mod(X)) → ComAlg(FactAlg(X))`, given by the factorization spaces
`Spec Fact(A)`: a horizontal map `A → B` gives a map `Spec Fact(B) → Spec Fact(A)`.
See more: GLC II (Kac–Moody localization and the FLE), §C.8.4.
Catalogue: rt-con-factorization-algebra-functor-commutative-algebra-objects. -/
noncomputable def fact : (CommDAlgebra k R)ᵒᵖ ⥤ Prestack.FactorizationSpace
    (ComplementaryLemmas.structureMap k R) where
  obj A := A.unop.conn.fact
  map ψ := ComplementaryLemmas.factMap ψ.unop.1 ψ.unop.2

end CommDAlgebra

end AlgebraicGeometry
