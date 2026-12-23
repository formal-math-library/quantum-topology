import Canon.AlgebraicGeometry.HodgeStructure.DeligneTorus
import Canon.AlgebraicGeometry.Shimura.ConnectedDatum
import Mathlib.NumberTheory.NumberField.CMField


universe u

noncomputable section

open CategoryTheory IsDedekindDomain TensorProduct

local notation "𝔸f" => CommAlgCat.of ℚ (FiniteAdeleRing ℤ ℚ)

namespace AlgebraicGroup

def conjReal (G : CommAlgCat.{0} ℝ ⥤ GrpCat.{0}) (g : G.obj (.of ℝ ℝ)) : G ⟶ G where
  app A := GrpCat.ofHom
    (MulAut.conj ((G.map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom g)).toMonoidHom
  naturality A B f := by
    have e : CommAlgCat.ofHom (Algebra.ofId ℝ A) ≫ f = CommAlgCat.ofHom (Algebra.ofId ℝ B) :=
      CommAlgCat.hom_ext (AlgHom.ext fun r => f.hom.commutes r)
    ext x
    rw [← e, Functor.map_comp]
    simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.toMonoidHom_eq_coe, ConcreteCategory.hom_ofHom, MonoidHom.coe_coe,
      MulAut.conj_apply, map_mul, map_inv]

structure IsQuotientByImage {H G G' : CommAlgCat.{0} ℝ ⥤ GrpCat.{0}} (μ : H ⟶ G) (q : G ⟶ G') :
    Prop where
  corepresentable : (G' ⋙ forget GrpCat).IsCorepresentable
  ker_iff : ∀ R g, (q.app R).hom g = 1 ↔ ∃ (S : CommAlgCat.{0} ℝ) (f : R ⟶ S),
    f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
      ∃ t, (μ.app S).hom t = (G.map f).hom g
  locally_surjective : ∀ R (g' : G'.obj R), ∃ (S : CommAlgCat.{0} ℝ) (f : R ⟶ S),
    f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
      ∃ g, (q.app S).hom g = (G'.map f).hom g'

def CenterTorusSplitsOver (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (L : Type) [Field L] [Algebra ℚ L] :
    Prop :=
  ∀ (T : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) [(T ⋙ forget GrpCat).IsCorepresentable] (ι : T ⟶ G),
    AlgebraicGeometry.AffineGroupScheme.IsTorus T → (∀ R, Function.Injective (ι.app R).hom) →
    (∀ R, (ι.app R).hom.range ≤ center G R) →
    AlgebraicGeometry.AffineGroupScheme.IsSplitTorus (CommAlgCat.restrictScalarsAlgebraMap ℚ L ⋙ T)

def IsCompactOpen (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (K : Subgroup (G.obj 𝔸f)) : Prop :=
  letI : TopologicalSpace (G.obj 𝔸f) := .induced (coordinates G 𝔸f) inferInstance
  IsCompact (K : Set (G.obj 𝔸f)) ∧ IsOpen (K : Set (G.obj 𝔸f))

end AlgebraicGroup

namespace ShimuraDatum

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}

instance DeligneHom.instMulActionReal : MulAction (G.obj (.of ℚ ℝ)) (DeligneHom G) where
  smul g h := ⟨h.hom ≫ AlgebraicGroup.conjReal (restrictScalarsReal ⋙ G) g⟩
  one_smul h := congrArg DeligneHom.mk (by
    conv_rhs => rw [← Category.comp_id h.hom]
    congr 1; ext A x
    simp only [AlgebraicGroup.conjReal, ConcreteCategory.hom_ofHom, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, MulAut.conj_apply, NatTrans.id_app, GrpCat.hom_id, MonoidHom.id_apply]
    erw [map_one]; group)
  mul_smul g g' h := congrArg DeligneHom.mk (by
    change h.hom ≫ _ = (h.hom ≫ _) ≫ _
    rw [Category.assoc]; congr 1; ext A x
    simp only [AlgebraicGroup.conjReal, NatTrans.comp_app, GrpCat.hom_comp, MonoidHom.coe_comp,
      Function.comp_apply, ConcreteCategory.hom_ofHom, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, MulAut.conj_apply]
    erw [map_mul]; group)

def DeligneHom.weight (h : DeligneHom G) : AlgebraicTorus.weilRestrictionGm (F := ℝ) ℝ ⋙
    forget₂ CommGrpCat GrpCat ⟶ restrictScalarsReal ⋙ G :=
  Functor.whiskerRight AlgebraicTorus.deligneTorusWeight (forget₂ CommGrpCat GrpCat) ≫ h.hom

def weightSpace (μ : AlgebraicTorus.weilRestrictionGm (F := ℝ) ℝ ⋙ forget₂ CommGrpCat GrpCat ⟶
    restrictScalarsReal ⋙ G) {V : Type} [AddCommGroup V] [Module ℝ V]
    (ρ : AlgebraicGeometry.AffineGroupScheme.Representation (restrictScalarsReal ⋙ G) V) (n : ℤ) :
    Submodule ℝ V :=
  ⨅ r : ℝˣ, LinearMap.ker ((Units.val (α := Module.End ℝ (ℝ ⊗[ℝ] V)) ((ρ.app (.of ℝ ℝ)).hom
    ((μ.app (.of ℝ ℝ)).hom (Units.map (Algebra.TensorProduct.rid ℝ ℝ ℝ).symm.toMonoidHom r))) -
      (r : ℝ) ^ n • 1) ∘ₗ TensorProduct.mk ℝ ℝ V 1)

def levelSystem (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (X : Type u) [MulAction (G.obj (.of ℚ ℚ)) X] :
    {K : Subgroup (G.obj 𝔸f) // AlgebraicGroup.IsCompactOpen G K} ⥤ Type u where
  obj K := ComplexPoints G X K.1
  map f := TypeCat.ofHom (heckeMap 1 fun k hk => by
    simpa only [inv_one, one_mul, mul_one] using leOfHom f hk)
  map_id _ := by
    ext x
    induction x using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Prod.ext rfl (mul_one p.2))
  map_comp _ _ := by
    ext x
    induction x using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Prod.ext rfl (by simp only [mul_one]))

end ShimuraDatum

namespace AlgebraicTorus

variable (T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0})

def integralPoints (v : HeightOneSpectrum ℤ) : Set (T.obj (.of ℚ (v.adicCompletion ℚ))) :=
  {a | ∀ (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] (ψ : T ⟶ weilRestrictionGm L),
    ((Algebra.TensorProduct.includeRight : v.adicCompletion ℚ →ₐ[ℚ] L ⊗[ℚ] v.adicCompletion ℚ
      ).toRingHom.comp (v.adicCompletionIntegers ℚ).toSubring.subtype).IsIntegralElem
        (Units.val (α := L ⊗[ℚ] v.adicCompletion ℚ) ((ψ.app (.of ℚ (v.adicCompletion ℚ))).hom a))}

def profiniteIntegralPoints : Set (T.obj 𝔸f) :=
  {a | ∀ v, (T.map (CommAlgCat.ofHom (RingHom.toRatAlgHom (R := FiniteAdeleRing ℤ ℚ)
    (S := v.adicCompletion ℚ) (RestrictedProduct.evalRingHom _ v)))).hom a ∈ integralPoints T v}

abbrev ClassGroup : Type :=
  (T.obj (.of ℚ ℝ) × T.obj 𝔸f) ⧸ Subgroup.closure
    (Set.range ((T.map (CommAlgCat.ofHom (Algebra.ofId ℚ ℝ))).hom.prod
      (T.map (CommAlgCat.ofHom (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ)))).hom) ∪
      Set.univ ×ˢ profiniteIntegralPoints T)

end AlgebraicTorus

structure ZeroDimensionalShimuraDatum where
  T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}
  isTorus : AlgebraicTorus.IsTorus T
  Y : Type
  [mulAction : MulAction ((T ⋙ forget₂ CommGrpCat GrpCat).obj (.of ℚ ℝ)) Y]
  [finite : Finite Y]
  [nonempty : Nonempty Y]
  [isPretransitive : MulAction.IsPretransitive ((T ⋙ forget₂ CommGrpCat GrpCat).obj (.of ℚ ℝ)) Y]
  smul_eq_self : ∀ g ∈ AlgebraicGroup.realIdentityComponent (T ⋙ forget₂ CommGrpCat GrpCat),
    ∀ y : Y, g • y = y

namespace ZeroDimensionalShimuraDatum

attribute [instance] mulAction finite nonempty isPretransitive

variable (Z : ZeroDimensionalShimuraDatum)

instance : MulAction ((Z.T ⋙ forget₂ CommGrpCat GrpCat).obj (.of ℚ ℚ)) Z.Y :=
  MulAction.compHom _
    ((Z.T ⋙ forget₂ CommGrpCat GrpCat).map (CommAlgCat.ofHom (Algebra.ofId ℚ ℝ))).hom

def shimuraVariety : {K : Subgroup ((Z.T ⋙ forget₂ CommGrpCat GrpCat).obj 𝔸f) //
    AlgebraicGroup.IsCompactOpen (Z.T ⋙ forget₂ CommGrpCat GrpCat) K} ⥤ Type :=
  ShimuraDatum.levelSystem (Z.T ⋙ forget₂ CommGrpCat GrpCat) Z.Y

end ZeroDimensionalShimuraDatum
