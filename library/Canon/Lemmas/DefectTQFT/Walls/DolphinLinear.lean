/-
The dolphin functor is linear in each variable.
-/
import Canon.Lemmas.DefectTQFT.Walls.DolphinMonoidal
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear

/-!
# The dolphin functor is linear in each variable

The two variables of the dolphin functor are additive and linear functors.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B) [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [Preadditive E]
  [MonoidalPreadditive E]

/-- The first variable of the dolphin functor is additive. -/
instance additive_fst_dolFunctor : (fstFunctor (dolFunctor hA hB)).Additive where
  map_add {N N' f g} := by
    refine DrinfeldCenter.hom_ext ?_
    refine hom_ext_underlying ?_
    change (f + g).1 ⊗ₘ 𝟙 B = (f.1 ⊗ₘ 𝟙 B) + (g.1 ⊗ₘ 𝟙 B)
    rw [tensorHom_id, tensorHom_id, tensorHom_id]
    exact MonoidalPreadditive.add_whiskerRight f.1 g.1

/-- The second variable of the dolphin functor is additive. -/
instance additive_snd_dolFunctor : (sndFunctor (dolFunctor hA hB)).Additive where
  map_add {K K' f g} := by
    refine DrinfeldCenter.hom_ext ?_
    refine hom_ext_underlying ?_
    change 𝟙 A ⊗ₘ (f + g).1 = (𝟙 A ⊗ₘ f.1) + (𝟙 A ⊗ₘ g.1)
    rw [id_tensorHom, id_tensorHom, id_tensorHom]
    exact MonoidalPreadditive.whiskerLeft_add f.1 g.1

variable (k : Type w) [Field k] [Linear k E] [MonoidalLinear k E]

/-- The first variable of the dolphin functor is linear. -/
instance linear_fst_dolFunctor : (fstFunctor (dolFunctor hA hB)).Linear k where
  map_smul {N N'} f r := by
    refine DrinfeldCenter.hom_ext ?_
    refine hom_ext_underlying ?_
    change (r • f).1 ⊗ₘ 𝟙 B = r • (f.1 ⊗ₘ 𝟙 B)
    rw [tensorHom_id, tensorHom_id]
    exact MonoidalLinear.smul_whiskerRight r f.1 B

/-- The second variable of the dolphin functor is linear. -/
instance linear_snd_dolFunctor : (sndFunctor (dolFunctor hA hB)).Linear k where
  map_smul {K K'} f r := by
    refine DrinfeldCenter.hom_ext ?_
    refine hom_ext_underlying ?_
    change 𝟙 A ⊗ₘ (r • f).1 = r • (𝟙 A ⊗ₘ f.1)
    rw [id_tensorHom, id_tensorHom]
    exact MonoidalLinear.whiskerLeft_smul A r f.1

end DefectTQFT.Walls
