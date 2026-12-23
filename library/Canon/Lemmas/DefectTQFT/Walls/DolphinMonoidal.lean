/-
The dolphin functor is monoidal.
-/
import Canon.Lemmas.DefectTQFT.Walls.DolphinFunctor

/-!
# The monoidal structure of the dolphin functor

* `DefectTQFT.Walls.dolFunctorMonoidal`: the dolphin functor to the centre of the bimodules over
  a pair is monoidal, with comparisons `DefectTQFT.Walls.dolTensorHom` and
  `DefectTQFT.Walls.dolUnitHom`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B) [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The monoidal structure of the dolphin functor. -/
def dolFunctorCore : (dolFunctor hA hB).CoreMonoidal where
  εIso := (asIso (dolUnitHom hA hB) :)
  μIso p q := (asIso (dolTensorHom hA hB p q) :)
  μIso_hom_natural_left {p q} f r := by
    refine DrinfeldCenter.hom_ext ?_
    change preMap hA hB f ▷ dolPre hA hB r.1 r.2 ≫ preMul hA hB q r =
      preMul hA hB p r ≫ preMap hA hB (f ▷ r)
    refine hom_ext_tensor ?_
    rw [(under hA hB).map_comp, (under hA hB).map_comp, proj_preMul_assoc,
      ← Functor.LaxMonoidal.μ_natural_left_assoc, proj_preMul]
    exact congrArg Center.Hom.f (Functor.LaxMonoidal.μ_natural_left (dolLax A B) f r)
  μIso_hom_natural_right {p q} r f := by
    refine DrinfeldCenter.hom_ext ?_
    change dolPre hA hB r.1 r.2 ◁ preMap hA hB f ≫ preMul hA hB r q =
      preMul hA hB r p ≫ preMap hA hB (r ◁ f)
    refine hom_ext_tensor ?_
    rw [(under hA hB).map_comp, (under hA hB).map_comp, proj_preMul_assoc,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, proj_preMul]
    exact congrArg Center.Hom.f (Functor.LaxMonoidal.μ_natural_right (dolLax A B) r f)
  associativity p q r := by
    refine DrinfeldCenter.hom_ext ?_
    change preMul hA hB p q ▷ dolPre hA hB r.1 r.2 ≫ preMul hA hB (p ⊗ q) r ≫
        preMap hA hB (α_ p q r).hom =
      (α_ (dolPre hA hB p.1 p.2) (dolPre hA hB q.1 q.2) (dolPre hA hB r.1 r.2)).hom ≫
        dolPre hA hB p.1 p.2 ◁ preMul hA hB q r ≫ preMul hA hB p (q ⊗ r)
    refine hom_ext_tensor₃ ?_
    simp only [(under hA hB).map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, proj_preMul,
      proj_preMul_assoc, proj_assoc', ← Functor.LaxMonoidal.μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, proj_preMul, proj_preMul]
    exact congrArg Center.Hom.f (Functor.LaxMonoidal.associativity (dolLax A B) p q r)
  left_unitality p := by
    refine DrinfeldCenter.hom_ext ?_
    change (λ_ (dolPre hA hB p.1 p.2)).hom =
      preUnit hA hB ▷ dolPre hA hB p.1 p.2 ≫ preMul hA hB (𝟙_ _) p ≫ preMap hA hB (λ_ p).hom
    rw [← cancel_epi (λ_ (dolPre hA hB p.1 p.2)).inv]
    refine hom_ext_underlying ?_
    simp only [(under hA hB).map_comp]
    rw [← Functor.LaxMonoidal.left_unitality_inv_assoc,
      ← Functor.LaxMonoidal.left_unitality_inv_assoc,
      ← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, ε_preUnit,
      ← Functor.LaxMonoidal.left_unitality]
    refine congrArg ((λ_ ((under hA hB).obj (dolPre hA hB p.1 p.2))).inv ≫ ·) ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (proj_preMul_assoc hA hB (𝟙_ _) p _).symm)
    exact congrArg Center.Hom.f (Functor.LaxMonoidal.left_unitality (dolLax A B) p)
  right_unitality p := by
    refine DrinfeldCenter.hom_ext ?_
    change (ρ_ (dolPre hA hB p.1 p.2)).hom =
      dolPre hA hB p.1 p.2 ◁ preUnit hA hB ≫ preMul hA hB p (𝟙_ _) ≫ preMap hA hB (ρ_ p).hom
    rw [← cancel_epi (ρ_ (dolPre hA hB p.1 p.2)).inv]
    refine hom_ext_underlying ?_
    simp only [(under hA hB).map_comp]
    rw [← Functor.LaxMonoidal.right_unitality_inv_assoc,
      ← Functor.LaxMonoidal.right_unitality_inv_assoc,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ε_preUnit, ← Functor.LaxMonoidal.right_unitality]
    refine congrArg ((ρ_ ((under hA hB).obj (dolPre hA hB p.1 p.2))).inv ≫ ·) ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (proj_preMul_assoc hA hB p (𝟙_ _) _).symm)
    exact congrArg Center.Hom.f (Functor.LaxMonoidal.right_unitality (dolLax A B) p)

/-- The dolphin functor is monoidal. -/
instance dolFunctorMonoidal : (dolFunctor hA hB).Monoidal :=
  (dolFunctorCore hA hB).toMonoidal

end DefectTQFT.Walls
