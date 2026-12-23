import Canon.AlgebraicTopology.Spectrum.Symmetric.Postnikov
import Canon.AlgebraicTopology.Spectrum.Symmetric.Postnikov.Sanity
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Postnikov

attribute [local instance] HasDerivedCategory.standard

/-- The first map of `ℤ/2 --2--> ℤ/4 → ℤ/2` sends `1` to `2`. -/
theorem modTwo_f_one :
    ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).f (1 : ZMod 2) =
      (2 : ZMod (2 ^ 2)) := by
  have h := AddCommGrpCat.modBocksteinExtension_f_one 2
  simp only [Int.cast_one, Nat.cast_ofNat] at h
  exact h

/-- The mod-`2` coefficient sequence `0 → ℤ/2 --2--> ℤ/4 → ℤ/2 → 0` is short exact. -/
theorem modTwo_shortExact : (AddCommGrpCat.modBocksteinExtension 2).ShortExact := by
  let f : ZMod 2 → ZMod 4 := fun x =>
    ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).f x
  let g : ZMod 4 → ZMod 2 := fun y =>
    ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).g y
  have hf1 : f 1 = 2 := modTwo_f_one
  have hf0 : f 0 = 0 :=
    map_zero (ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).f)
  have hg : ∀ y, g y = ZMod.castHom (dvd_pow_self 2 two_ne_zero) (ZMod 2) y := fun _ => rfl
  refine
    { exact := ?_
      mono_f := ?_
      epi_g := ?_ }
  · rw [ShortComplex.ab_exact_iff]
    have key : ∀ y : ZMod 4, g y = 0 → ∃ x, f x = y := by
      intro y hy
      rw [hg] at hy
      fin_cases y
      · exact ⟨0, hf0⟩
      · exact absurd hy (by decide)
      · exact ⟨1, hf1⟩
      · exact absurd hy (by decide)
    exact key
  · rw [AddCommGrpCat.mono_iff_injective]
    have key : Function.Injective f := by
      intro a b hab
      have h02 : (0 : ZMod 4) ≠ 2 := by decide
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (hf0.symm.trans (hab.trans hf1)) h02
      · exact absurd (hf0.symm.trans (hab.symm.trans hf1)) h02
      · rfl
    exact key
  · rw [AddCommGrpCat.epi_iff_surjective]
    exact ZMod.castHom_surjective (dvd_pow_self 2 two_ne_zero)

/-- The mod-`2` Bockstein morphism `δ : H(ℤ/2) → H(ℤ/2)[1]` in `D(Ab)`, for the
Eilenberg–MacLane functor `A ↦ A[0]` and the sequence `ℤ/2 --2--> ℤ/4 → ℤ/2`: the connecting
morphism of the distinguished triangle of a short exact sequence (Hatcher, §3.E, p. 303).
Catalogue: ht-def-bockstein-homomorphism. -/
def modTwoBockstein :
    BocksteinMorphism (DerivedCategory.singleFunctor AddCommGrpCat.{0} 0)
      (AddCommGrpCat.modBocksteinExtension 2) where
  δ := modTwo_shortExact.singleδ
  distinguished := modTwo_shortExact.singleTriangle_distinguished

/-- Non-degeneracy: `δ ≠ 0`. Otherwise the triangle splits, `H(ℤ/4) ≅ H(ℤ/2) ⊞ H(ℤ/2)`, and
`H⁰` gives `ℤ/4 ≅ ℤ/2 ⊕ ℤ/2`, on which `2` would act by `0`. -/
theorem modTwoBockstein_δ_ne_zero : modTwoBockstein.δ ≠ 0 := by
  intro h0
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ modTwoBockstein.distinguished h0
  let F := DerivedCategory.singleFunctor AddCommGrpCat.{0} 0 ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{0} 0
  let E : F ≅ 𝟭 _ := DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0
  let S := AddCommGrpCat.modBocksteinExtension 2
  let G := DerivedCategory.homologyFunctor AddCommGrpCat.{0} 0
  have := preservesBinaryBiproducts_of_preservesBiproducts G
  have e' : S.X₂ ≅ S.X₁ ⊞ S.X₃ :=
    E.symm.app S.X₂ ≪≫ G.mapIso e ≪≫ G.mapBiprod _ _ ≪≫
      biprod.mapIso (E.app S.X₁) (E.app S.X₃)
  have h2 : ∀ X : AddCommGrpCat.{0}, X = S.X₁ ∨ X = S.X₃ → (2 : ℤ) • 𝟙 X = 0 := by
    rintro X (rfl | rfl) <;>
    · ext (x : ZMod 2)
      fin_cases x <;> rfl
  have hB : (2 : ℤ) • 𝟙 (S.X₁ ⊞ S.X₃) = 0 := by
    apply biprod.hom_ext
    · rw [Preadditive.zsmul_comp, Category.id_comp, zero_comp,
        ← Category.comp_id (biprod.fst : S.X₁ ⊞ S.X₃ ⟶ S.X₁), ← Preadditive.comp_zsmul,
        h2 S.X₁ (Or.inl rfl), comp_zero]
    · rw [Preadditive.zsmul_comp, Category.id_comp, zero_comp,
        ← Category.comp_id (biprod.snd : S.X₁ ⊞ S.X₃ ⟶ S.X₃), ← Preadditive.comp_zsmul,
        h2 S.X₃ (Or.inr rfl), comp_zero]
  have h4 : (2 : ℤ) • 𝟙 S.X₂ = 0 := by
    have : (2 : ℤ) • 𝟙 S.X₂ = e'.hom ≫ ((2 : ℤ) • 𝟙 (S.X₁ ⊞ S.X₃)) ≫ e'.inv := by
      simp
    rw [this, hB]; simp
  have h := congrArg (fun φ : S.X₂ ⟶ S.X₂ => ConcreteCategory.hom φ (1 : ZMod 4)) h4
  change (2 : ℤ) • (1 : ZMod 4) = 0 at h
  exact absurd h (by decide)

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Postnikov
