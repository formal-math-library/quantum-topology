/-
An orbifold of a Reshetikhin–Turaev theory as a symmetric monoidal functor.
-/
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev
import Canon.Lemmas.FurtherTheory.PlainRepresentatives

/-!
# The symmetry of an orbifold theory

An isomorphism from an orbifold theory to the restriction of a theory of graphs is asked to be
natural and to respect unions and the empty surface.  It then respects the exchange of the two
parts of a union as well, so the orbifold theory is a symmetric monoidal functor.

## Main results

* `DefectTQFT.OrbifoldRTTheory.IsMonoidallyIsomorphic.μ_map_sumComm`: the exchange of two surfaces
  goes to the exchange of the factors of the tensor product.
* `DefectTQFT.OrbifoldRTTheory.IsMonoidallyIsomorphic.exists_extendedTQFT`: over the complex
  numbers the spaces and maps form a topological quantum field theory on extended surfaces.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory DGGPR
open DGGPR.DecoratedSurface (ofExtended)
open DGGPR.DecoratedCobordism (plain)
open FurtherTheory FurtherTheory.GraphRestriction

noncomputable section

universe v u u'

namespace DefectTQFT.OrbifoldRTTheory

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type*} [Category* V] {obj : DecoratedSurface C → V}

/-- The maps of cobordisms without ribbons commute with the identifications of surfaces without
marked points with those of their extended surfaces. -/
theorem map_plain_comp_eqToHom
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    {A B : DecoratedSurface C} (hA : A.marks = ∅) (hB : B.marks = ∅)
    (W : BordismB A.surface B.surface) (n : ℤ) :
    map (plain hA hB W n) ≫ eqToHom (congrArg obj (eq_ofExtended hB)) =
      eqToHom (congrArg obj (eq_ofExtended hA)) ≫
        map (plain (marks_ofExtended A.toExtendedSurface) (marks_ofExtended B.toExtendedSurface)
          W n) := by
  obtain ⟨E, m, hm, hi⟩ := A
  obtain ⟨E', m', hm', hi'⟩ := B
  replace hA : m = (∅ : Set (MarkedPoint C E.surface)) := hA
  replace hB : m' = (∅ : Set (MarkedPoint C E'.surface)) := hB
  subst hA hB
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Plain

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r}
  {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}
  {Z' : RTTheory k θ' r'} {O : OrbifoldRTTheory D Z}

/-- An orbifold theory isomorphic to a theory of graphs takes the exchange of the two parts of a
disjoint union to the exchange of the factors of the tensor product. -/
theorem IsMonoidallyIsomorphic.μ_map_sumComm (h : O.IsMonoidallyIsomorphic Z')
    (S S' : ExtendedSurface) :
    (O.μ S S').hom ≫ O.map (ExtendedBordismB.mappingCylinder
        (ClosedOrientedManifold.sumComm S.surface S'.surface)
        (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface) :
          ExtendedBordismB (S.sum S') (S'.sum S)) =
      (β_ (O.obj S) (O.obj S')).hom ≫ (O.μ S' S).hom := by
  obtain ⟨e, hn, hμ, -⟩ := h
  obtain ⟨h₁, e₁⟩ := hμ S S'
  obtain ⟨h₂, e₂⟩ := hμ S' S
  have hA := marks_sum_eq_empty (marks_ofExtended (C := C') S) (marks_ofExtended S')
  have hB := marks_sum_eq_empty (marks_ofExtended (C := C') S') (marks_ofExtended S)
  have hf := ClosedOrientedManifold.preserves_sumComm S.surface S'.surface
  have hM := map_plain_comp_eqToHom Z'.map hA hB
    ((BordismB.cylinder (S'.sum S).surface).relabelIn _ hf) 0
  have hβ := Z'.isGraphTQFT.1.braided (ofExtended S) (ofExtended S') _
    (DecoratedCobordism.isMappingCylinder_plainRelabel hA hB _ hf)
  rw [← cancel_mono (e (S'.sum S)).hom, Category.assoc, hn, reassoc_of% e₁, Category.assoc, e₂]
  refine (congrArg (fun f => ((e S).hom ⊗ₘ (e S').hom) ≫ (Z'.μ _ _).hom ≫ f) hM.symm).trans ?_
  refine (congrArg (fun f => ((e S).hom ⊗ₘ (e S').hom) ≫ f ≫ eqToHom (congrArg Z'.obj h₂))
    hβ).trans ?_
  simp only [Category.assoc]
  exact BraidedCategory.braiding_naturality_assoc _ _ _

end DefectTQFT.OrbifoldRTTheory

namespace BordismB.ExtendedTQFTB

variable {V V' : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  [∀ S, AddCommGroup (V' S)] [∀ S, Module ℂ (V' S)]

/-- A theory on extended surfaces carried along isomorphisms of the state spaces. -/
def transport (Z : ExtendedTQFTB V) (e : ∀ S, V' S ≃ₗ[ℂ] V S) : ExtendedTQFTB V' where
  map {S S'} W := (e S').symm.toLinearMap ∘ₗ Z.map W ∘ₗ (e S).toLinearMap
  tensor S S' := TensorProduct.congr (e S) (e S') ≪≫ₗ Z.tensor S S' ≪≫ₗ (e (S.sum S')).symm
  unit := e ExtendedSurface.empty ≪≫ₗ Z.unit
  map_congr W W' ψ ho hi hout hw := by rw [Z.map_congr W W' ψ ho hi hout hw]
  map_gluing W₁ W₂ X j₁ j₂ h := by
    rw [Z.map_gluing W₁ W₂ X j₁ j₂ h]
    ext x
    simp
  map_cylinder S := by
    rw [Z.map_cylinder]
    ext x
    simp
  map_sum W W' x y := by simp [Z.map_sum]
  map_associator S S' S'' x y z := by simp [Z.map_associator]
  map_leftUnitor S v x := by simp [Z.map_leftUnitor]
  map_rightUnitor S x v := by simp [Z.map_rightUnitor]
  map_braiding S S' x y := by simp [Z.map_braiding]

end BordismB.ExtendedTQFTB

namespace DefectTQFT.OrbifoldRTTheory

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  {D : SpecialOrbifoldDatum ℂ θ} {Z : RTTheory ℂ θ r}
  {C' : Type u'} [Category.{0} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear ℂ C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : ℂ}
  {Z' : RTTheory ℂ θ' r'} {O : OrbifoldRTTheory D Z}

/-- **An orbifold theory is a symmetric monoidal functor**: isomorphic to a theory of graphs, its
spaces and maps form, over the complex numbers, a topological quantum field theory on extended
surfaces. -/
theorem IsMonoidallyIsomorphic.exists_extendedTQFT (h : O.IsMonoidallyIsomorphic Z') :
    ∃ Y : ExtendedTQFTB fun S => O.obj S,
      (∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'), Y.map W = (O.map W).hom) ∧
      (∀ S S', (Y.tensor S S').toLinearMap = (O.μ S S').hom.hom) ∧
      Y.unit.symm.toLinearMap = O.unit.hom.hom := by
  obtain ⟨e, hn, hμ, hu⟩ := h
  obtain ⟨T, hT, hm, ht⟩ := exists_restriction Z'.isGraphTQFT.1
  refine ⟨T.transport fun S => (e S).toLinearEquiv, fun {S S'} W => ?_, fun S S' => ?_, ?_⟩
  · refine LinearMap.ext fun x => (e S').toLinearEquiv.symm_apply_eq.2 ?_
    rw [hm]
    exact (ConcreteCategory.congr_hom (hn W) x).symm
  · refine TensorProduct.ext' fun x y => (e (S.sum S')).toLinearEquiv.symm_apply_eq.2 ?_
    obtain ⟨h, he⟩ := hμ S S'
    refine Eq.trans ?_ (ConcreteCategory.congr_hom he (x ⊗ₜ[ℂ] y)).symm
    have hA := marks_sum_eq_empty (marks_ofExtended (C := C') S) (marks_ofExtended S')
    have hM := isMappingCylinder_plain_sum S S' hA
    refine (ht S S' _ hM _ _).trans ?_
    exact congrArg (fun f : Z'.obj ((ofExtended S).sum (ofExtended S')) ⟶
        Z'.obj (ofExtended (S.sum S')) => f.hom ((Z'.μ _ _).hom.hom ((e S).hom.hom x ⊗ₜ[ℂ]
          (e S').hom.hom y)))
      (map_eq_plainIso_hom Z'.isGraphTQFT.1 (A := (ofExtended S).sum (ofExtended S')) hA _ hM)
  · refine LinearMap.ext_ring ((LinearEquiv.symm_apply_eq _).2 ?_)
    exact ((congrArg T.unit (ConcreteCategory.congr_hom hu (1 : ℂ))).trans
      ((congrArg T.unit hT.symm).trans (T.unit.apply_symm_apply 1))).symm

end DefectTQFT.OrbifoldRTTheory

end
