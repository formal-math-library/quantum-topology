/-
The closed theory of a triangulation family.
-/
import Canon.Bordism.TQFT
import Canon.Lemmas.DefectTQFT.TriangulationFamily
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The closed theory of a triangulation family

An invariant braided functor on the objects and morphisms of a triangulation family over the closed
oriented manifolds and their bordisms gives a closed theory with maps into its values on all states.

## Main results

* `DefectTQFT.TriangulationFamily.TensorData.exists_closedTheory`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ u₁ w w'

noncomputable section

namespace DefectTQFT

/-- In a category of modules the inclusion into a state is injective, and its image is that of the
idempotent of the state. -/
theorem StateResolution.injective_range_inclusion {C : Type*} [Category C] {k : Type w} [Field k]
    (R : StateResolution C (ModuleCat.{w} k)) {X : C} (t : R.State X) :
    Function.Injective (R.inclusion t).hom ∧
      LinearMap.range (R.inclusion t).hom = LinearMap.range (R.proj t).hom := by
  refine ⟨fun x y h => ?_, le_antisymm ?_ ?_⟩
  · have e : ∀ z, (R.retraction t).hom ((R.inclusion t).hom z) = z := fun z =>
      congrArg (fun f : R.toFunctor.obj X ⟶ R.toFunctor.obj X => f.hom z)
        (R.inclusion_retraction t)
    rw [← e x, ← e y, h]
  · rw [← R.inclusion_proj t, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  · rw [← R.retraction_inclusion t, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

/-- An endomorphism conjugated by an isomorphism, computed through two maps out of its object. -/
theorem conj_eq_of_sections {E : Type*} [Category E] {I U V V' : E} (e : I ⟶ U) [IsIso e]
    {f : U ⟶ U} {i : U ⟶ V} {j : U ⟶ V'} {φ : V ⟶ V'} {z : I ⟶ V} {z' : I ⟶ V'} {η : V' ⟶ I}
    (hi : e ≫ i = z) (hj : e ≫ j = z') (hη : z' ≫ η = 𝟙 I) (hf : f ≫ j = i ≫ φ) :
    e ≫ f ≫ inv e = z ≫ φ ≫ η := by
  have he : inv e = j ≫ η := IsIso.inv_eq_of_hom_inv_id (by rw [← Category.assoc, hj, hη])
  rw [he, ← Category.assoc f, hf, Category.assoc, ← Category.assoc e, hi]

namespace TriangulationFamily.TensorData

variable {m : ℕ} {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {S : TriangulationFamily.{_, _, v₁, u₁, w'} (BordismB.ClosedOrientedManifold m) B}
  {k : Type w} [Field k] {Z : B ⥤ ModuleCat.{w} k} [Z.Braided]

/-- **The closed theory of a triangulation family.** -/
theorem exists_closedTheory (T : S.TensorData) (hZ : S.IsInvariant Z)
    (hβ : ∀ {X Y : BordismB.ClosedOrientedManifold m} (t : S.State X) (u : S.State Y), ∃ c d,
      S.Triangulates (𝟙 X) t t c ∧ S.Triangulates (𝟙 Y) u u d ∧
      S.Triangulates (β_ X Y).hom (T.tensor t u) (T.tensor u t)
        ((T.μIso t u).inv ≫ (β_ (S.obj t) (S.obj u)).hom ≫ (d ⊗ₘ c) ≫ (T.μIso u t).hom)) :
    ∃ (F : BordismB.TQFT m (ModuleCat.{w} k))
      (ι : ∀ {X : BordismB.ClosedOrientedManifold m} (t : S.State X), F.obj X ⟶ Z.obj (S.obj t)),
      letI := F.laxBraided
      (∀ {X : BordismB.ClosedOrientedManifold m} {t : S.State X} {φ : S.obj t ⟶ S.obj t},
        S.Triangulates (𝟙 X) t t φ → Z.map φ ≫ Z.map φ = Z.map φ ∧
          Function.Injective (ι t).hom ∧
            LinearMap.range (ι t).hom = LinearMap.range (Z.map φ).hom) ∧
      (∀ {X Y : BordismB.ClosedOrientedManifold m} {f : X ⟶ Y} {t : S.State X} {u : S.State Y}
        {φ : S.obj t ⟶ S.obj u}, S.Triangulates f t u φ → F.map f ≫ ι u = ι t ≫ Z.map φ) ∧
      ε F.toFunctor ≫ ι T.unit = ε Z ≫ Z.map T.εIso.hom ∧
      ∀ {X Y : BordismB.ClosedOrientedManifold m} (t : S.State X) (u : S.State Y),
        μ F.toFunctor X Y ≫ ι (T.tensor t u) =
          (ι t ⊗ₘ ι u) ≫ μ Z _ _ ≫ Z.map (T.μIso t u).hom := by
  let R := TriangulationFamily.resolution hZ
  let hb : R.toFunctor.Braided := T.braided hZ hβ
  refine ⟨BordismB.TQFT.ofBraided R.toFunctor hb, fun t => R.inclusion t, ?_, ?_, ?_, ?_⟩
  · intro X t φ hφ
    have e : R.proj t = Z.map φ := TriangulationFamily.resolution_map hZ hφ
    obtain ⟨h₁, h₂⟩ := R.injective_range_inclusion t
    refine ⟨?_, h₁, h₂.trans (congrArg (fun f => LinearMap.range (ModuleCat.Hom.hom f)) e)⟩
    rw [← e]
    exact (R.map_comp _ _ _ _ _).trans (by rw [Category.id_comp]; rfl)
  · intro X Y f t u φ hφ
    exact (R.map_inclusion _ _ _).trans
      (congrArg (R.inclusion _ ≫ ·) (TriangulationFamily.resolution_map hZ hφ))
  · exact StateResolution.TensorData.unitIso_hom_inclusion (T.tensorData hZ)
  · intro X Y t u
    exact StateResolution.TensorData.tensorIso_hom_inclusion (T.tensorData hZ) t u

end TriangulationFamily.TensorData

end DefectTQFT

end
