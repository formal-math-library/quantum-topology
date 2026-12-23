import Canon.CategoryTheory.Enriched.DifferentialGraded
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# The differential graded category of complexes

The cochain complexes in a category `A` that is linear over a commutative ring `k` are the
objects of a differential graded category over `k`: the morphisms of degree `p` from `K` to `L`
are the families of morphisms `K.X i ⟶ L.X (i - p)` of `A`, with the differential and the
composition of Mathlib's complex of morphisms `CochainComplex.HomComplex`.

## Main definitions

* `CategoryTheory.EnrichedDGCategory.cochainComplexDG`: the differential graded category of the
  cochain complexes of a linear category.
-/

universe w v u

namespace CategoryTheory.EnrichedDGCategory

open CochainComplex.HomComplex

variable (k : Type w) [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]

/-- The complex of morphisms from `K` to `L`: its term of degree `p` is the module of the
cochains of degree `-p`. -/
noncomputable def cochainHom (K L : CochainComplex A ℤ) : ChainComplex (ModuleCat.{v} k) ℤ where
  X p := ModuleCat.of k (Cochain K L (-p))
  d p q := ModuleCat.ofHom (δ_hom k K L (-p) (-q))
  shape p q h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    exact δ_shape _ _ (fun h' => h (by simp only [ComplexShape.down_Rel]; omega)) z
  d_comp_d' p q r _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    exact δ_δ _ _ _ z

/-- The composition `(g, f) ↦ g ∘ f` of cochains of degrees `-p` and `-q`. -/
noncomputable def cochainComp {K L M : CochainComplex A ℤ} (p q n : ℤ) (h : p + q = n) :
    (cochainHom k L M).X p →ₗ[k] (cochainHom k K L).X q →ₗ[k] (cochainHom k K M).X n :=
  LinearMap.mk₂ k
    (fun (g : Cochain L M (-p)) (f : Cochain K L (-q)) => f.comp g (by omega))
    (fun _ _ _ => Cochain.comp_add _ _ _ _) (fun _ _ _ => Cochain.comp_smul _ _ _ _)
    (fun _ _ _ => Cochain.add_comp _ _ _ _) (fun _ _ _ => Cochain.smul_comp _ _ _ _)

/-- The differential graded category of the cochain complexes of a linear category. -/
noncomputable instance cochainComplexDG : EnrichedDGCategory.{v} k (CochainComplex A ℤ) where
  hom := cochainHom k
  comp p q n h := cochainComp k p q n h
  id K := (Cochain.ofHom (𝟙 K) : Cochain K K 0)
  leibniz p q n p' q' n' h hp hq hn g f := by
    show δ (-n) (-n') (Cochain.comp (f : Cochain _ _ (-q)) (g : Cochain _ _ (-p)) (by omega)) = _
    rw [δ_comp (f : Cochain _ _ (-q)) (g : Cochain _ _ (-p)) _ (-q') (-p') (-n') (by omega)
      (by omega) (by omega), Int.negOnePow_neg]
    rfl
  id_comp q f := Cochain.comp_id (f : Cochain _ _ (-q))
  comp_id p g := Cochain.id_comp (g : Cochain _ _ (-p))
  assoc p q r pq qr n h₁ h₂ h₃ h₄ h g f :=
    (Cochain.comp_assoc (f : Cochain _ _ (-r)) (g : Cochain _ _ (-q)) (h : Cochain _ _ (-p))
      (by omega) (by omega) (by omega)).symm

end CategoryTheory.EnrichedDGCategory
