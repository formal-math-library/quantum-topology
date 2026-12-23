import Canon.Lemmas.Algebra.Homology.InternalHomExact
import Canon.Lemmas.CategoryTheory.Monoidal.InternalDual
import Canon.Lemmas.CategoryTheory.Triangulated.OpExact
import Canon.Lemmas.Homology.DerivedTensor
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Tensor products and duals in derived categories

The tensor product in the derived category of an abelian category is additive, and it adds upper and
lower bounds for the degrees. So bounded below complexes form a monoidal subcategory. Internal Homs
to a fixed object are exact contravariant functors, and they subtract upper bounds for the degrees
from lower ones.

## Main results

* `DerivedTensor.isLE_tensor`, `DerivedTensor.isGE_tensor`, `DerivedTensor.isGE_ihom`: bounds for
  the degrees.
* `DerivedTensor.isOpExact_internalHom`: internal Homs are exact.
-/

universe t w v u

open CategoryTheory Limits Opposite Pretriangulated MonoidalCategory MonoidalClosed DerivedCategory

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A functor on the derived category is additive if it is so on complexes. -/
theorem additive_of_comp {E : Type*} [Category* E] [Preadditive E] (G : DerivedCategory C ⥤ E)
    [(Q ⋙ G).Additive] : G.Additive := by
  have : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ Qh ⋙ G).Additive :=
    inferInstanceAs (Q ⋙ G).Additive
  have := Functor.additive_of_full_essSurj_comp (HomotopyCategory.quotient C (ComplexShape.up ℤ))
    (Qh ⋙ G)
  exact (Localization.functor_additive_iff Qh (HomotopyCategory.subcategoryAcyclic C).trW G).2 this

/-- A contravariant functor of derived categories is exact if it comes from a functor of complexes
which takes degreewise split sequences to short exact ones. -/
theorem isOpExact_of_iso {C' : Type*} [Category* C'] [Abelian C'] [HasDerivedCategory C']
    {H : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C' ℤ} [H.PreservesZeroMorphisms]
    (hH : ∀ S : ShortComplex (CochainComplex C ℤ),
      (∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) → (S.op.map H).ShortExact)
    (D : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C') [D.Additive] (e : Q.op ⋙ D ≅ H ⋙ Q) :
    D.IsOpExact where
  exists_distinguished T hT := by
    obtain ⟨K, L, φ, ⟨ι⟩⟩ := (mem_distTriang_iff _).1 (inv_rot_of_distTriang T hT)
    let ε : T ≅ Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ).rotate :=
      ((invRotCompRot (C := DerivedCategory C)).app T).symm ≪≫
        (rotate (DerivedCategory C)).mapIso ι ≪≫ Q.mapTriangleRotateIso.app _
    let S := CochainComplex.mappingCone.triangleRotateShortComplex φ
    have hS := hH S (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ)
    let a {X : DerivedCategory C} {K : CochainComplex C ℤ} (u : X ≅ Q.obj K) :
        D.obj (op X) ≅ Q.obj (H.obj (op K)) := D.mapIso u.op.symm ≪≫ e.app (op K)
    have ha {X Y : DerivedCategory C} {K L : CochainComplex C ℤ} (u : X ≅ Q.obj K)
        (v : Y ≅ Q.obj L) (f : X ⟶ Y) (g : K ⟶ L) (h : f ≫ v.hom = u.hom ≫ Q.map g) :
        D.map f.op ≫ (a u).hom = (a v).hom ≫ Q.map (H.map g.op) := by
      have h' : f.op ≫ u.inv.op = v.inv.op ≫ (Q.map g).op := by
        rw [← op_comp, ← op_comp]
        exact congrArg Quiver.Hom.op ((Iso.inv_comp_eq u).2
          (by rw [← Category.assoc, ← h, Category.assoc, v.hom_inv_id, Category.comp_id]))
      change D.map f.op ≫ D.map u.inv.op ≫ e.hom.app (op K) =
        (D.map v.inv.op ≫ e.hom.app (op L)) ≫ Q.map (H.map g.op)
      rw [← D.map_comp_assoc, h', D.map_comp, Category.assoc, Category.assoc]
      exact congrArg _ (e.hom.naturality g.op)
    let a₁ := a (K := S.X₁) (Triangle.π₁.mapIso ε)
    let a₂ := a (K := S.X₂) (Triangle.π₂.mapIso ε)
    let a₃ := a (K := S.X₃) (Triangle.π₃.mapIso ε)
    exact ⟨a₁.hom ≫ triangleOfSESδ hS ≫ (shiftFunctor _ (1 : ℤ)).map a₃.inv,
      isomorphic_distinguished _ (triangleOfSES_distinguished hS) _ (Triangle.isoMk _ _ a₃ a₂ a₁
        (ha _ _ _ S.g ε.hom.comm₂) (ha _ _ _ S.f ε.hom.comm₁) ((Category.assoc _ _ _).trans
          (congrArg _ ((Category.assoc _ _ _).trans ((congrArg _
            ((shiftFunctor _ (1 : ℤ)).mapIso a₃).inv_hom_id).trans (Category.comp_id _))))))⟩

end DerivedCategory

namespace DerivedTensor

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [HasColimitsOfSize.{0, 0} C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  [(HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsMonoidal] [HasDerivedCategory.{w} C]

attribute [local instance] complexMonoidal complexSymmetric monoidalCategory symmetricCategory
  braidedQ

variable (C) in
/-- The unit of the derived tensor product. -/
noncomputable def unitIso : 𝟙_ (DerivedCategory C) ≅ (singleFunctor C 0).obj (𝟙_ C) :=
  (singleFunctorIsoCompQ C 0).symm.app _

/-- Tensor products in the derived category are additive. -/
theorem monoidalPreadditive : MonoidalPreadditive (DerivedCategory C) := by
  have h₁ (A : DerivedCategory C) : (tensorLeft A).Additive := by
    have : (Q ⋙ tensorLeft (Q.obj (Q.objPreimage A))).Additive :=
      Functor.additive_of_iso (Functor.Monoidal.commTensorLeft Q (Q.objPreimage A)).symm
    have := additive_of_comp (tensorLeft (Q.obj (Q.objPreimage A)))
    exact Functor.additive_of_iso ((tensoringLeft _).mapIso (Q.objObjPreimageIso A))
  have h₂ (A : DerivedCategory C) : (tensorRight A).Additive := by
    have : (Q ⋙ tensorRight (Q.obj (Q.objPreimage A))).Additive :=
      Functor.additive_of_iso (Functor.Monoidal.commTensorRight Q (Q.objPreimage A)).symm
    have := additive_of_comp (tensorRight (Q.obj (Q.objPreimage A)))
    exact Functor.additive_of_iso ((tensoringRight _).mapIso (Q.objObjPreimageIso A))
  exact
    { whiskerLeft_zero {X _ _} := (tensorLeft X).map_zero _ _
      zero_whiskerRight {X _ _} := (tensorRight X).map_zero _ _
      whiskerLeft_add {X _ _} _ _ := (tensorLeft X).map_add
      add_whiskerRight {X _ _} _ _ := (tensorRight X).map_add }

/-- Tensor products in the derived category add upper bounds for the degrees. -/
theorem isLE_tensor (K L : DerivedCategory C) (a b : ℤ) [K.IsLE a] [L.IsLE b] :
    (K ⊗ L).IsLE (a + b) := by
  obtain ⟨K', hK, ⟨i⟩⟩ := K.exists_iso_Q_obj_of_isLE a
  obtain ⟨L', hL, ⟨j⟩⟩ := L.exists_iso_Q_obj_of_isLE b
  have : (K' ⊗ L').IsStrictlyLE (a + b) := (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn ↦ by
    refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦
      IsZero.eq_of_src ?_ _ _)
    have hpq : p + q = n := hpq
    rcases lt_or_ge a p with h | h
    · exact (tensorRight (L'.X q)).map_isZero (K'.isZero_of_isStrictlyLE a p h)
    · exact (tensorLeft (K'.X p)).map_isZero (L'.isZero_of_isStrictlyLE b q (by lia))
  exact TStructure.t.isLE_of_iso ((i ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso Q K' L').symm (a + b)

/-- Tensor products in the derived category add lower bounds for the degrees. -/
theorem isGE_tensor (K L : DerivedCategory C) (a b : ℤ) [K.IsGE a] [L.IsGE b] :
    (K ⊗ L).IsGE (a + b) := by
  obtain ⟨K', hK, ⟨i⟩⟩ := K.exists_iso_Q_obj_of_isGE a
  obtain ⟨L', hL, ⟨j⟩⟩ := L.exists_iso_Q_obj_of_isGE b
  have : (K' ⊗ L').IsStrictlyGE (a + b) := (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn ↦ by
    refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦
      IsZero.eq_of_src ?_ _ _)
    have hpq : p + q = n := hpq
    rcases lt_or_ge p a with h | h
    · exact (tensorRight (L'.X q)).map_isZero (K'.isZero_of_isStrictlyGE a p h)
    · exact (tensorLeft (K'.X p)).map_isZero (L'.isZero_of_isStrictlyGE b q (by lia))
  exact TStructure.t.isGE_of_iso ((i ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso Q K' L').symm (a + b)

/-- Tensor products of bounded below complexes are bounded below. -/
instance : (TStructure.t (C := C)).plus.IsMonoidal where
  prop_unit := ⟨0, TStructure.t.isGE_of_iso (unitIso C).symm 0⟩
  prop_tensor K L := fun ⟨a, _⟩ ⟨b, _⟩ ↦ ⟨a + b, isGE_tensor K L a b⟩

variable [IsGrothendieckAbelian.{t} C] [∀ X : C, PreservesColimitsOfSize.{t, t} (tensorRight X)]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms]

attribute [local instance] complexClosed monoidalClosed

/-- Internal Homs in the derived category subtract upper bounds for the degrees from lower ones. -/
theorem isGE_ihom (K L : DerivedCategory C) (a b : ℤ) [K.IsLE a] [L.IsGE b] :
    ((ihom K).obj L).IsGE (b - a) := by
  refine (TStructure.t.isGE_iff_orthogonal (b - a - 1) (b - a) (by lia) _).2 fun N f _ ↦
    uncurry_injective ?_
  have : (K ⊗ N).IsLE (a + (b - a - 1)) := isLE_tensor K N _ _
  have h (g : K ⊗ N ⟶ L) : g = 0 :=
    TStructure.t.zero_of_isLE_of_isGE g (a + (b - a - 1)) b (by lia) inferInstance inferInstance
  exact (h _).trans (h _).symm

/-- Internal Homs in the derived category are exact contravariant functors. -/
theorem isOpExact_internalHom (L : DerivedCategory C) :
    (internalHom.flip.obj L).IsOpExact := by
  obtain ⟨R, η, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{t} C
  obtain ⟨_, _, _, hI⟩ := hR (Q.objPreimage L)
  let I := R.obj (Q.objPreimage L)
  have (K : (CochainComplex C ℤ)ᵒᵖ) : IsIso ((internalHomComparison Q I).app K) :=
    isIso_of_yoneda_map_bijective _ fun N ↦
      (congrArg Function.Bijective (funext fun f ↦ curry_natural_left f _)).mp
        (((ihom.adjunction _).homEquiv _ _).bijective.comp (bijective_comp_ev K.unop hI N))
  have := NatIso.isIso_of_isIso_app (internalHomComparison Q I)
  have (X : C) : PreservesColimitsOfSize.{0, 0} ((curriedTensor C).flip.obj X) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  have := monoidalPreadditive (C := C)
  exact isOpExact_of_iso (fun _ σ ↦ CochainComplex.shortExact_internalHom σ I hI) _
    (Functor.isoWhiskerLeft Q.op (internalHom.flip.mapIso
      ((Q.objObjPreimageIso L).symm ≪≫ asIso (Q.map (η.app (Q.objPreimage L))))) ≪≫
        (asIso (internalHomComparison Q I)).symm)

end DerivedTensor
