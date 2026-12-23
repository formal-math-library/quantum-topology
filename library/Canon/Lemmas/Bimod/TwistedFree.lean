/-
The free bimodule on the unit object as a direct sum of twisted regular bimodules.
-/
import Canon.Lemmas.Bimod.Twisted
import Canon.Lemmas.Bimod.Free
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The free bimodule on the unit object is a sum of twisted regular bimodules

Let `A` be an algebra of a preadditive monoidal category with a central normalised copairing
`b = ∑ b' ⊗ b''` (`a b' ⊗ b'' = b' ⊗ b'' a` and `b' b'' = 1`), and let `σ j`, `j : J`, be
finitely many automorphisms of `A`, with inverses `σ' j`, that are orthogonal
(`σ_i(σ'_j(b')) b'' = 0` for `i ≠ j`) and complete (`∑_j σ'_j(b') ⊗ b'' = 1 ⊗ 1`) for the
copairing. Then the free bimodule `A ⊗ (𝟙 ⊗ A)` on the unit object is the direct sum of the
regular bimodules twisted by the `σ j`.

* `TensorCat.BimodCatB.freeToTwisted σ`: the projection `a ⊗ 1 ⊗ c ↦ σ(a) c`.
* `TensorCat.BimodCatB.twistedToFree b hc σ σ' h`: the inclusion `y ↦ σ'(b') ⊗ 1 ⊗ b'' y`.
* `TensorCat.BimodCatB.exists_bicone_twisted_free_unit`: the bicone of these morphisms is a
  bilimit bicone.

The sum of the composites `projection ≫ inclusion` is the identity because it fixes the
generator `1 ⊗ 1 ⊗ 1` of the free bimodule (`Bimod.free_hom_ext`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

section Free

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A : Mon C}

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Right multiplication: `w' ⊗ w'' (y c) = w' ⊗ (w'' y) c`. -/
@[reassoc]
theorem BimodCatB.mul_comp_copairingMul (w : 𝟙_ C ⟶ A.X ⊗ A.X) :
    μ[A.X] ≫ (λ_ A.X).inv ≫ w ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      ((λ_ A.X).inv ≫ w ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ▷ A.X ≫
        (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp, MonObj.mul_assoc_flip]
  monoidal

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Twisted centrality: `σ'(b') ⊗ b'' σ(x) = x σ'(b') ⊗ b''` for a central copairing `b` and
`σ ≫ σ' = 𝟙`. -/
theorem BimodCatB.comp_copairingMul_of_central (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (σ σ' : A.X ⟶ A.X) [IsMonHom σ'] (h1 : σ ≫ σ' = 𝟙 A.X) :
    σ ≫ (λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ (b ≫ σ' ▷ A.X) ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X := by
  have hσ : σ ▷ A.X ≫ (σ' ⊗ₘ σ') = A.X ◁ σ' := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, h1, Category.id_comp, id_tensorHom]
  calc σ ≫ (λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]
      = σ ≫ ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫ σ' ▷ A.X := by
        rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
          ← whisker_exchange]
        simp only [Category.assoc]
    _ = σ ≫ ((ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫ σ' ▷ A.X := by
        rw [hc]
    _ = (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫
          (σ ▷ A.X ≫ (σ' ⊗ₘ σ')) ▷ A.X ≫ μ[A.X] ▷ A.X := by
        simp only [Category.assoc, comp_whiskerRight]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc, ← comp_whiskerRight μ[A.X] σ',
          IsMonHom.mul_hom, comp_whiskerRight]
    _ = (ρ_ A.X).inv ≫ A.X ◁ (b ≫ σ' ▷ A.X) ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X := by
        rw [hσ, whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Multiplying the unit: `w' ⊗ w'' 1 = w`. -/
theorem BimodCatB.one_comp_copairingMul (w : 𝟙_ C ⟶ A.X ⊗ A.X) :
    η[A.X] ≫ (λ_ A.X).inv ≫ w ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] = w := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp, MonObj.mul_one]
  monoidal

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Applying `σ` to the first factor and multiplying: `σ(w') (w'' y) = (σ(w') w'') y`. -/
theorem BimodCatB.copairingMul_comp_mul (w : 𝟙_ C ⟶ A.X ⊗ A.X) (σ : A.X ⟶ A.X) :
    ((λ_ A.X).inv ≫ w ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫ σ ▷ A.X ≫ μ[A.X] =
      (λ_ A.X).inv ≫ (w ≫ σ ▷ A.X ≫ μ[A.X]) ▷ A.X ≫ μ[A.X] := by
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, MonObj.mul_assoc_flip]
  monoidal

/-- The morphism of bimodules `a ⊗ 1 ⊗ c ↦ σ(a) c` from the free bimodule on the unit object to
the regular bimodule twisted by `σ`. -/
noncomputable def BimodCatB.freeToTwisted (σ : A.X ⟶ A.X) [IsMonHom σ] :
    (Bimod.free A A (𝟙_ C) : BimodCatB A) ⟶ BimodCatB.twisted σ (𝟙_ (BimodCatB A)) :=
  Bimod.freeLift (M := BimodCatB.twisted σ (𝟙_ (BimodCatB A))) (η[A.X] : 𝟙_ C ⟶ A.X)

/-- The projection onto a twisted regular bimodule sends the generator `1 ⊗ 1 ⊗ 1` of the free
bimodule to the unit. -/
theorem BimodCatB.freeUnit_freeToTwisted_hom (σ : A.X ⟶ A.X) [IsMonHom σ] :
    Bimod.freeUnit A A (𝟙_ C) ≫ (BimodCatB.freeToTwisted (A := A) σ).hom = η[A.X] :=
  Bimod.freeUnit_freeLift_hom (M := BimodCatB.twisted σ (𝟙_ (BimodCatB A))) _

/-- The morphism of bimodules `y ↦ σ'(b') ⊗ 1 ⊗ b'' y` from the regular bimodule twisted by `σ`
to the free bimodule on the unit object, for a central copairing `b = ∑ b' ⊗ b''` and an
endomorphism `σ'` of the algebra with `σ ≫ σ' = 𝟙`. -/
noncomputable def BimodCatB.twistedToFree (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (σ σ' : A.X ⟶ A.X) [IsMonHom σ] [IsMonHom σ'] (h1 : σ ≫ σ' = 𝟙 A.X) :
    BimodCatB.twisted σ (𝟙_ (BimodCatB A)) ⟶ (Bimod.free A A (𝟙_ C) : BimodCatB A) :=
  ({ hom := ((λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
       A.X ◁ (λ_ A.X).inv
     left_act_hom := by
       change (σ ▷ A.X ≫ μ[A.X]) ≫
           ((λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
             A.X ◁ (λ_ A.X).inv =
         A.X ◁ (((λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
             A.X ◁ (λ_ A.X).inv) ≫
           (α_ A.X A.X (𝟙_ C ⊗ A.X)).inv ≫ μ[A.X] ▷ (𝟙_ C ⊗ A.X)
       calc (σ ▷ A.X ≫ μ[A.X]) ≫
             ((λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
               A.X ◁ (λ_ A.X).inv
           = (σ ≫ (λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫
               A.X ◁ μ[A.X]) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫
                 A.X ◁ (λ_ A.X).inv := by
             simp only [Category.assoc]
             rw [BimodCatB.mul_comp_copairingMul_assoc]
             simp only [comp_whiskerRight, Category.assoc]
         _ = ((ρ_ A.X).inv ≫ A.X ◁ (b ≫ σ' ▷ A.X) ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ▷ A.X ≫
               (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ A.X ◁ (λ_ A.X).inv := by
             rw [BimodCatB.comp_copairingMul_of_central b hc σ σ' h1]
         _ = A.X ◁ ((λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom) ≫
               (α_ A.X A.X (A.X ⊗ A.X)).inv ≫ μ[A.X] ▷ (A.X ⊗ A.X) ≫ A.X ◁ μ[A.X] ≫
                 A.X ◁ (λ_ A.X).inv := by
             monoidal
         _ = A.X ◁ (((λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫
               A.X ◁ μ[A.X]) ≫ A.X ◁ (λ_ A.X).inv) ≫
                 (α_ A.X A.X (𝟙_ C ⊗ A.X)).inv ≫ μ[A.X] ▷ (𝟙_ C ⊗ A.X) := by
             rw [← whisker_exchange_assoc]
             monoidal
     right_act_hom := by
       change μ[A.X] ≫
           ((λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
             A.X ◁ (λ_ A.X).inv =
         (((λ_ A.X).inv ≫ (b ≫ σ' ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
             A.X ◁ (λ_ A.X).inv) ▷ A.X ≫
           (α_ A.X (𝟙_ C ⊗ A.X) A.X).hom ≫ A.X ◁ ((α_ (𝟙_ C) A.X A.X).hom ≫ 𝟙_ C ◁ μ[A.X])
       simp only [Category.assoc]
       rw [BimodCatB.mul_comp_copairingMul_assoc]
       monoidal } :
    Bimod.Hom (BimodCatB.twisted σ (𝟙_ (BimodCatB A))) (Bimod.free A A (𝟙_ C)))

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [Linear k C] [MonoidalLinear k C] in
/-- The free bimodule on the unit object is the sum of the twisted regular bimodules,
for a family of automorphisms of the algebra that is orthogonal and complete for the
copairing. -/
theorem BimodCatB.exists_bicone_twisted_free_unit {J : Type} [Fintype J] [DecidableEq J]
    (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hd : b ≫ μ[A.X] = η[A.X]) (σ σ' : J → (A.X ⟶ A.X)) [∀ j, IsMonHom (σ j)]
    [∀ j, IsMonHom (σ' j)] (h1 : ∀ j, σ j ≫ σ' j = 𝟙 A.X) (h2 : ∀ j, σ' j ≫ σ j = 𝟙 A.X)
    (ho : ∀ i j, i ≠ j → b ≫ (σ' j ≫ σ i) ▷ A.X ≫ μ[A.X] = 0)
    (hsum : ∑ j, b ≫ σ' j ▷ A.X = (λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])) :
    ∃ c : Bicone fun j : J => BimodCatB.twisted (σ j) (𝟙_ (BimodCatB A)),
      c.pt = (Bimod.free A A (𝟙_ C) : BimodCatB A) ∧ Nonempty c.IsBilimit := by
  -- the composite `y ↦ σ'_j(b') ⊗ 1 ⊗ b'' y ↦ σ_i(σ'_j(b')) b'' y`
  have hcomp : ∀ i j, (BimodCatB.twistedToFree b hc (σ j) (σ' j) (h1 j) ≫
      BimodCatB.freeToTwisted (σ i)).hom =
        (λ_ A.X).inv ≫ (b ≫ (σ' j ≫ σ i) ▷ A.X ≫ μ[A.X]) ▷ A.X ≫ μ[A.X] := by
    intro i j
    change (((λ_ A.X).inv ≫ (b ≫ σ' j ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
      A.X ◁ (λ_ A.X).inv) ≫ A.X ◁ (η[A.X] ▷ A.X ≫ μ[A.X]) ≫ σ i ▷ A.X ≫ μ[A.X] = _
    rw [Category.assoc, ← whiskerLeft_comp_assoc, MonObj.one_mul, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp, BimodCatB.copairingMul_comp_mul, Category.assoc,
      ← comp_whiskerRight_assoc]
  -- the generator goes to `∑ σ'_j(b') ⊗ 1 ⊗ b''`
  have hterm : ∀ j, Bimod.freeUnit A A (𝟙_ C) ≫ (BimodCatB.freeToTwisted (σ j)).hom ≫
      (BimodCatB.twistedToFree b hc (σ j) (σ' j) (h1 j)).hom =
        (b ≫ σ' j ▷ A.X) ≫ A.X ◁ (λ_ A.X).inv := by
    intro j
    rw [← Category.assoc, BimodCatB.freeUnit_freeToTwisted_hom]
    change η[A.X] ≫ ((λ_ A.X).inv ≫ (b ≫ σ' j ▷ A.X) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫
      A.X ◁ μ[A.X]) ≫ A.X ◁ (λ_ A.X).inv = _
    rw [← Category.assoc, BimodCatB.one_comp_copairingMul]
  have hfinal : ∑ j : J, (b ≫ σ' j ▷ A.X) ≫ A.X ◁ (λ_ A.X).inv =
      (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[A.X] ≫ (λ_ (𝟙_ C ⊗ A.X)).inv ≫ η[A.X] ▷ (𝟙_ C ⊗ A.X) := by
    rw [← Preadditive.sum_comp, hsum, tensorHom_def']
    monoidal
  refine ⟨{ pt := (Bimod.free A A (𝟙_ C) : BimodCatB A)
            π := fun j => BimodCatB.freeToTwisted (σ j)
            ι := fun j => BimodCatB.twistedToFree b hc (σ j) (σ' j) (h1 j)
            ι_π := fun j i => ?_ }, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
  · refine Bimod.hom_ext _ _ ?_
    rw [hcomp]
    split_ifs with h
    · subst h
      rw [h2, id_whiskerRight, Category.id_comp, hd, MonObj.one_mul, Iso.inv_hom_id]
      rfl
    · rw [ho i j (Ne.symm h), MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
      rfl
  · have hsumhom := (Bimod.forget (A := A) (B := A)).map_sum (fun j : J =>
      BimodCatB.freeToTwisted (σ j) ≫ BimodCatB.twistedToFree b hc (σ j) (σ' j) (h1 j))
      Finset.univ
    refine Bimod.free_hom_ext ?_
    refine (congrArg (fun t => Bimod.freeUnit A A (𝟙_ C) ≫ t) hsumhom).trans ?_
    have key : Bimod.freeUnit A A (𝟙_ C) ≫ ∑ j : J, (BimodCatB.freeToTwisted (σ j)).hom ≫
        (BimodCatB.twistedToFree b hc (σ j) (σ' j) (h1 j)).hom = Bimod.freeUnit A A (𝟙_ C) := by
      rw [Preadditive.comp_sum]
      simp only [hterm]
      exact hfinal
    exact key.trans (Category.comp_id _).symm

end Free

end TensorCat
