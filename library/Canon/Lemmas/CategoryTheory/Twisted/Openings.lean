/-
Morphisms from twisted complexes that are boundaries after an opening.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ComplexesInclusion
import Canon.Lemmas.CategoryTheory.Twisted.HomotopyEquivalence
import Canon.Lemmas.CategoryTheory.Twisted.Projections

/-!
# Morphisms from twisted complexes that are boundaries after an opening

## Main results

* `CategoryTheory.TwistedComplexes.mem_range_of_opening`
-/

universe t w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization ChainFactorization.DerivedExtension
  DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- A projection of a complex of morphisms is one after formal shifts. -/
@[simps]
def Shifted.projection {X Y : Shifted C} (P : (GComplex.hom (R := R) X.obj Y.obj).Projection) :
    (GComplex.hom (R := R) X Y).Projection where
  proj := P.proj
  proj_proj := P.proj_proj
  proj_mem := P.proj_mem
  d_proj x := (congrArg (((Y.shift.negOnePow : ℤ) : R) • ·) (P.d_proj x)).trans
    (map_smul P.proj _ _).symm

theorem ChainDGCategory.comp_mem_range {X Y Z : C} {f : X ⟶ Y} (hf : f ∈ LinearMap.range (d X Y))
    {g : Y ⟶ Z} (hg : d Y Z g = 0) : f ≫ g ∈ LinearMap.range (d X Z) := by
  obtain ⟨h, rfl⟩ := hf
  exact exists_d_eq_comp h hg

theorem ChainDGCategory.comp_mem_range_of_left {X Y Z : C} {f : X ⟶ Y} (hf : closedDegZero C f)
    {g : Y ⟶ Z} (hg : g ∈ LinearMap.range (d Y Z)) : f ≫ g ∈ LinearMap.range (d X Z) := by
  obtain ⟨h, rfl⟩ := hg
  exact ⟨f ≫ h, d_comp_of_left hf h⟩

variable [DGSymmetricMonoidalCategory R C]

namespace Shifted

theorem tensorHom_id_right {X X' : Shifted C} {f : X ⟶ X'} (hf : f ∈ homDeg X X' 0)
    (Y : Shifted C) : tensorHom f (𝟙 Y) = tensorHom (C := C) f (𝟙 Y.obj) :=
  (tensor_apply (C := C) hf
    (mem_homDeg (id_mem Y.obj) (n := 0 + (Y.shift - Y.shift)) (by ring))).trans (by simp)

theorem tensorHom_id_left {Y Y' : Shifted C} {g : Y ⟶ Y'} {n : ℤ} (hg : g ∈ homDeg Y Y' n)
    (X : Shifted C) : tensorHom (𝟙 X) g =
      (X.shift * (n + (Y.shift - Y'.shift))).negOnePow • tensorHom (C := C) (𝟙 X.obj) g :=
  (tensor_apply (C := C)
    (mem_homDeg (id_mem X.obj) (n := 0 + (X.shift - X.shift)) (by ring)) hg).trans (by simp)

end Shifted

namespace TwistedComplexes

/-- **Morphisms that are boundaries after an opening**, for twisted complexes.  The morphisms `f`
and `g` may have any degree. -/
theorem mem_range_of_opening {X : TwistedComplexes.{t} R C} {r : X.obj.ι → ℕ} (hX : X.HasRank r)
    {W W' Y Y' : C} {f : W' ⟶ W} {p : ℤ} (hf : f ∈ homDeg W' W p) (hdf : d W' W f = 0)
    {g : Y ⟶ Y'} {q : ℤ} (hg : g ∈ homDeg Y Y' q) (hdg : d Y Y' g = 0)
    (P : ∀ i, (GComplex.hom (R := R) (tensorObj W' (X.obj.obj i).obj) Y').Projection)
    (hP : ∀ i j a, (P i).proj (tensorHom (𝟙 W') (X.twist.1 i j) ≫ a) =
      tensorHom (𝟙 W') (X.twist.1 i j) ≫ (P j).proj a)
    (φ : ∀ i, (tensorObj W (X.obj.obj i).obj ⟶ Y) →ₗ[R] (P i).image.carrier)
    (hφ : ∀ i a, (φ i a).1 = tensorHom f (𝟙 _) ≫ a ≫ g)
    (h : ∀ i, IsHomologyIso (d _ _) (((q.negOnePow : ℤ) : R) • (P i).image.d) (φ i))
    {F : tensorObj ((inclusion R C).obj W) X ⟶ (inclusion R C).obj Y} (hF : d _ _ F = 0)
    (hFg : F ≫ (inclusion R C).map g ∈ LinearMap.range (d _ _)) :
    F ∈ LinearMap.range (d _ _) := by
  let f' : (⟨W', p⟩ : Shifted C) ⟶ ⟨W, 0⟩ := f
  let g' : (⟨Y, 0⟩ : Shifted C) ⟶ ⟨Y', -q⟩ := g
  have hf' : closedDegZero _ f' := ⟨Shifted.mem_homDeg (C := C) hf (by simp),
    (congrArg _ hdf).trans (smul_zero _)⟩
  have hg' : closedDegZero _ g' := ⟨Shifted.mem_homDeg (C := C) hg (by simp),
    (congrArg _ hdg).trans (smul_zero _)⟩
  refine Twisted.mem_range_of_opening hX hf' hg' (fun i => Shifted.projection (P i))
    (fun i j a => ?_) φ (fun i a => ?_) (fun i => ?_) hF ?_
  · have h₁ (b : tensorObj W' (X.obj.obj j).obj ⟶ Y') :=
      congrArg (· ≫ b) (Shifted.tensorHom_id_left (X.twist_mem i j) (⟨W', p⟩ : Shifted C))
    refine (congrArg (P i).proj (h₁ a)).trans (Eq.trans ?_ (h₁ _).symm)
    simp only [Linear.units_smul_comp, map_negOnePow_smul]
    exact congrArg _ (hP i j a)
  · exact (hφ i a).trans (congrArg (fun b : tensorObj W' (X.obj.obj i).obj ⟶ _ => b ≫
      (show tensorObj W (X.obj.obj i).obj ⟶ Y from a) ≫ g)
        (Shifted.tensorHom_id_right hf'.1 (X.obj.obj i))).symm
  · have e₁ : d (tensorObj (⟨W, 0⟩ : Shifted C) (X.obj.obj i)) ⟨Y, 0⟩ =
        d (R := R) (tensorObj W (X.obj.obj i).obj) Y := LinearMap.ext fun x =>
          Shifted.d_zero (X := tensorObj W (X.obj.obj i).obj) (Y := Y) x
    have e₂ : (Shifted.projection (X := tensorObj (⟨W', p⟩ : Shifted C) (X.obj.obj i))
        (Y := ⟨Y', -q⟩) (P i)).image.d = ((q.negOnePow : ℤ) : R) • (P i).image.d :=
      LinearMap.ext fun x => Subtype.ext (by rw [← Int.negOnePow_neg]; rfl)
    rw [e₂]
    exact e₁ ▸ h i
  · let G := (Sums.inclusion.{t} R (Shifted C)).comp (Twisted.inclusion R _)
    let σ : (⟨Y', 0⟩ : Shifted C) ⟶ ⟨Y', -q⟩ := 𝟙 Y'
    have hσ : d _ _ (G.map σ) = 0 := by
      rw [← G.map_d, show d _ _ σ = 0 from (congrArg _ (d_id Y')).trans (smul_zero _)]
      exact G.toFunctor.map_zero _ _
    have e₀ : G.map g' = (inclusion R C).map g ≫ G.map σ :=
      (congrArg G.map (Category.comp_id g).symm).trans
        (G.map_comp (X := ⟨Y, 0⟩) (Y := ⟨Y', 0⟩) g σ)
    have e := (congrArg (F ≫ ·) e₀).trans (Category.assoc F _ _).symm
    refine comp_mem_range_of_left
      (closedDegZero_tensorHom (G.closedDegZero_map hf') ((closedDegZero _).id_mem X)) ?_
    exact e ▸ comp_mem_range hFg hσ

end TwistedComplexes

end CategoryTheory
