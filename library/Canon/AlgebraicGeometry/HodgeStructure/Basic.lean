import Canon.AlgebraicGeometry.HodgeStructure.DeligneTorus
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Topology.LocallyConstant.Basic


noncomputable section

universe u

open CategoryTheory TensorProduct TopologicalSpace Opposite
open scoped Manifold Topology DirectSum

namespace HodgeStructure

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V W P : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup P] [Module R P]

@[ext]
structure Hom (h : HodgeStructure R V) (h' : HodgeStructure R W) where
  toLinearMap : V →ₗ[R] W
  map_component : ∀ pq x, x ∈ h.component pq → toLinearMap.baseChange ℂ x ∈ h'.component pq

def Hom.id (h : HodgeStructure R V) : Hom h h :=
  ⟨LinearMap.id, fun pq x hx => by rwa [LinearMap.baseChange_id, LinearMap.id_apply]⟩

def Hom.comp {h : HodgeStructure R V} {h' : HodgeStructure R W} {h'' : HodgeStructure R P}
    (g : Hom h' h'') (f : Hom h h') : Hom h h'' :=
  ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun pq x hx => by
    rw [LinearMap.baseChange_comp]; exact g.map_component pq _ (f.map_component pq x hx)⟩

namespace Hom

variable {h : HodgeStructure R V} {h' : HodgeStructure R W}

instance : Zero (Hom h h') :=
  ⟨⟨0, fun _ _ _ => by rw [LinearMap.baseChange_zero]; exact zero_mem _⟩⟩

instance : Add (Hom h h') :=
  ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap, fun pq x hx => by
    rw [LinearMap.baseChange_add, LinearMap.add_apply]
    exact add_mem (f.map_component pq x hx) (g.map_component pq x hx)⟩⟩

instance : Neg (Hom h h') :=
  ⟨fun f => ⟨-f.toLinearMap, fun pq x hx => by
    rw [LinearMap.baseChange_neg, LinearMap.neg_apply]
    exact neg_mem (f.map_component pq x hx)⟩⟩

instance : Sub (Hom h h') :=
  ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap, fun pq x hx => by
    rw [LinearMap.baseChange_sub, LinearMap.sub_apply]
    exact sub_mem (f.map_component pq x hx) (g.map_component pq x hx)⟩⟩

instance : SMul R (Hom h h') :=
  ⟨fun c f => ⟨c • f.toLinearMap, fun pq x hx => by
    rw [LinearMap.baseChange_smul, LinearMap.smul_apply]
    exact Submodule.smul_of_tower_mem _ c (f.map_component pq x hx)⟩⟩

instance : AddCommGroup (Hom h h') where
  add_assoc _ _ _ := Hom.ext (add_assoc _ _ _)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  add_comm _ _ := Hom.ext (add_comm _ _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg _ _)
  nsmul n f := ⟨n • f.toLinearMap, fun pq x hx => by
    rw [← Nat.cast_smul_eq_nsmul R, LinearMap.baseChange_smul, LinearMap.smul_apply]
    exact Submodule.smul_of_tower_mem _ _ (f.map_component pq x hx)⟩
  nsmul_zero _ := Hom.ext (zero_nsmul _)
  nsmul_succ _ _ := Hom.ext (succ_nsmul _ _)
  zsmul n f := ⟨n • f.toLinearMap, fun pq x hx => by
    rw [← Int.cast_smul_eq_zsmul R, LinearMap.baseChange_smul, LinearMap.smul_apply]
    exact Submodule.smul_of_tower_mem _ _ (f.map_component pq x hx)⟩
  zsmul_zero' _ := Hom.ext (zero_zsmul _)
  zsmul_succ' _ _ := Hom.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Hom.ext (SubNegMonoid.zsmul_neg' _ _)

instance : Module R (Hom h h') where
  one_smul _ := Hom.ext (one_smul _ _)
  mul_smul _ _ _ := Hom.ext (mul_smul _ _ _)
  smul_zero _ := Hom.ext (smul_zero _)
  smul_add _ _ _ := Hom.ext (smul_add _ _ _)
  add_smul _ _ _ := Hom.ext (add_smul _ _ _)
  zero_smul _ := Hom.ext (zero_smul _ _)

end Hom

def twist (h : HodgeStructure R V) (m : ℤ) : HodgeStructure R V where
  component pq := h.component (pq + (m, m))
  isInternal := by
    have hi := h.isInternal
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hi ⊢
    exact ⟨hi.1.comp (add_left_injective (m, m)),
      ((Equiv.addRight (m, m)).iSup_comp (g := h.component)).trans hi.2⟩
  conj_mem p q x hx := h.conj_mem (p + m) (q + m) x hx

def filtration (h : HodgeStructure R V) (p : ℤ) : Submodule ℂ (ℂ ⊗[R] V) :=
  ⨆ (pq : ℤ × ℤ) (_ : p ≤ pq.1), h.component pq

end HodgeStructure

structure RationalHodgeStructure where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℚ carrier]
  [finiteDimensional : FiniteDimensional ℚ carrier]
  hodge : HodgeStructure ℚ carrier
  isInternal_weight : DirectSum.IsInternal hodge.weightComponent

namespace RationalHodgeStructure

attribute [instance] addCommGroup module finiteDimensional

instance : CoeSort RationalHodgeStructure.{u} (Type u) := ⟨carrier⟩

instance category : Category.{u} RationalHodgeStructure.{u} where
  Hom X Y := HodgeStructure.Hom X.hodge Y.hodge
  id X := HodgeStructure.Hom.id X.hodge
  comp f g := g.comp f
  id_comp _ := HodgeStructure.Hom.ext (LinearMap.comp_id _)
  comp_id _ := HodgeStructure.Hom.ext (LinearMap.id_comp _)
  assoc _ _ _ := HodgeStructure.Hom.ext (LinearMap.comp_assoc _ _ _)

instance preadditive : Preadditive RationalHodgeStructure.{u} where
  homGroup X Y := inferInstanceAs (AddCommGroup (HodgeStructure.Hom X.hodge Y.hodge))
  add_comp _ _ _ _ _ _ := HodgeStructure.Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := HodgeStructure.Hom.ext (LinearMap.add_comp _ _ _)

instance linear : Linear ℚ RationalHodgeStructure.{u} where
  homModule X Y := inferInstanceAs (Module ℚ (HodgeStructure.Hom X.hodge Y.hodge))
  smul_comp _ _ _ _ _ _ := HodgeStructure.Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := HodgeStructure.Hom.ext (LinearMap.smul_comp _ _ _)

end RationalHodgeStructure

abbrev PolarizableRationalHodgeStructure : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : RationalHodgeStructure.{u} => X.hodge.IsPolarizable

namespace HodgeStructure

structure AbelianVarietyCohomology (ι : Type u) [Fintype ι] [DecidableEq ι] where
  cohomologyOne : ι → PolarizableRationalHodgeStructure.{u}
  type_subset : ∀ i, (cohomologyOne i).obj.hodge.type ⊆ {(1, 0), (0, 1)}
  hodge : HodgeStructure ℚ (⨁ i, ExteriorAlgebra ℚ (cohomologyOne i).obj)
  component_eq : ∀ pq, hodge.component pq = Submodule.span ℂ {x | ∃ (i : ι)
    (l : List ((ℤ × ℤ) × (ℂ ⊗[ℚ] (cohomologyOne i).obj))),
    (∀ a ∈ l, a.2 ∈ (cohomologyOne i).obj.hodge.component a.1) ∧ (l.map Prod.fst).sum = pq ∧
    x = (DirectSum.lof ℚ ι (fun i => ExteriorAlgebra ℚ (cohomologyOne i).obj) i).baseChange ℂ
      (l.map fun a => (ExteriorAlgebra.ι ℚ).baseChange ℂ a.2).prod}

end HodgeStructure

def RationalHodgeStructure.IsAbelian (X : RationalHodgeStructure.{u}) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (c : HodgeStructure.AbelianVarietyCohomology ι)
    (m : ℤ) (i : HodgeStructure.Hom X.hodge (c.hodge.twist m))
    (r : HodgeStructure.Hom (c.hodge.twist m) X.hodge),
    r.toLinearMap ∘ₗ i.toLinearMap = LinearMap.id

abbrev AbelianHodgeStructure : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : PolarizableRationalHodgeStructure.{u} => X.obj.IsAbelian

structure VariationOfIntegralHodgeStructure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
    [I.Boundaryless] (S : TopCat.{0}) [ChartedSpace H S] [IsManifold I ⊤ S] where
  sheaf : S.Sheaf (ModuleCat.{0} ℤ)
  isLocallyConstant : sheaf.IsLocallyConstant
  free_stalk : ∀ s, Module.Free ℤ (sheaf.presheaf.stalk s)
  finite_stalk : ∀ s, Module.Finite ℤ (sheaf.presheaf.stalk s)
  hodge : ∀ s, HodgeStructure ℤ (sheaf.presheaf.stalk s)
  weight : S → ℤ
  isLocallyConstant_weight : IsLocallyConstant weight
  isOfWeight : ∀ s, (hodge s).IsOfWeight (weight s)
  isVariation : ∀ U : Opens S,
    (∀ s (hs : s ∈ U), Function.Bijective (sheaf.presheaf.germ U s hs).hom) →
    ∀ p : ℤ, ∃ d : ℕ, ∀ s₀ ∈ U, ∃ e : Fin d → S → ℂ ⊗[ℤ] sheaf.presheaf.obj (op U),
      ∀ᶠ s in 𝓝 s₀, ∃ hs : s ∈ U,
        LinearIndependent ℂ (fun j => (sheaf.presheaf.germ U s hs).hom.baseChange ℂ (e j s)) ∧
        Submodule.span ℂ (Set.range fun j =>
          (sheaf.presheaf.germ U s hs).hom.baseChange ℂ (e j s)) = (hodge s).filtration p ∧
        ∀ (φ : ℂ ⊗[ℤ] sheaf.presheaf.obj (op U) →ₗ[ℂ] ℂ) (j : Fin d),
          MDifferentiableAt I 𝓘(ℂ) (fun t => φ (e j t)) s ∧
          ((∀ x, (sheaf.presheaf.germ U s hs).hom.baseChange ℂ x ∈ (hodge s).filtration (p - 1) →
            φ x = 0) → mfderiv I 𝓘(ℂ) (fun t => φ (e j t)) s = 0)
