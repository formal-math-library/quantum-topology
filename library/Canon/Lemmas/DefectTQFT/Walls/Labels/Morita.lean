/-
Equivalence of walls is Morita equivalence of their algebras of bimodules.
-/
import Canon.DefectTQFT.Walls.LabelAlgebra
import Canon.Lemmas.DefectTQFT.Walls.AlgebraIso
import Canon.Lemmas.DefectTQFT.Walls.Labels.LabelPseudofunctor
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Classification

/-!
# Isomorphic walls and Morita equivalent algebras

* `DefectTQFT.Walls.nonempty_monIso_of_eq_underlyingAlgebra`: a label that is the algebra under an
  algebra of bimodules gives that algebra.
* `DefectTQFT.Walls.nonempty_equivalence_wallLabel_iff`: two walls are isomorphic exactly when
  their algebras of bimodules are Morita equivalent.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

open BimodulesOverPair
open CategoryTheory.Bicategory (nonempty_equivalence_trans)

variable {E : Type u} [Category.{v} E] [MonoidalCategory.{v} E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}

omit [BraidedCategory E] [RightRigidCategory E] [PivotalCategoryB E] [IsIdempotentComplete E]
  [IsCommMonObj A] [IsCommMonObj B] in
/-- A map of bimodules out of `A ⊗ B` is determined by its value on the product of the units. -/
theorem pairUnit_hom_eq {P : Bimod (Mon.mk A) (Mon.mk B)} (f : pairUnit A B ⟶ P) :
    f.hom = A ◁ ((λ_ B).inv ≫ (pairUnitElement A B ≫ f.hom) ▷ B ≫ P.actRight) ≫ P.actLeft := by
  have hid : A ◁ ((λ_ B).inv ≫ pairUnitElement A B ▷ B ≫ (pairUnit A B).actRight) ≫
      (pairUnit A B).actLeft = 𝟙 (A ⊗ B) := by
    change A ◁ ((λ_ B).inv ≫ pairUnitElement A B ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B]) ≫
      (α_ A A B).inv ≫ μ[A] ▷ B = _
    simp only [pairUnitElement, MonoidalCategory.tensorHom_def, comp_whiskerRight,
      Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
    trans (ρ_ A).inv ▷ B ≫ (A ◁ η[A] ≫ μ[A]) ▷ B
    · monoidal
    · simp
  have hu : ((λ_ B).inv ≫ pairUnitElement A B ▷ B ≫ (pairUnit A B).actRight) ≫ f.hom =
      (λ_ B).inv ≫ (pairUnitElement A B ≫ f.hom) ▷ B ≫ P.actRight :=
    (Category.assoc _ _ _).trans (congrArg ((λ_ B).inv ≫ ·)
      (((Category.assoc _ _ _).trans
        (congrArg (pairUnitElement A B ▷ B ≫ ·) f.right_act_hom)).trans
          (comp_whiskerRight_assoc _ _ _ _).symm))
  refine ((Category.id_comp _).symm.trans (congrArg (· ≫ f.hom) hid.symm)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f.left_act_hom).trans ?_)
  exact (whiskerLeft_comp_assoc A _ _ _).symm.trans (congrArg (fun t => A ◁ t ≫ P.actLeft) hu)

/-- The algebra of bimodules of a label that is the algebra under `Ψ` is isomorphic to `Ψ`. -/
theorem nonempty_monIso_of_eq_underlyingAlgebra {F : WallLabel A B} {Ψ : BimodulesOverPair hA hB}
    [FrobeniusObj Ψ] (h : F.algebra = underlyingAlgebra hA hB Ψ) :
    Nonempty (labelMon hA hB F ≅ Mon.mk Ψ) := by
  obtain ⟨F, hF⟩ := F
  dsimp only at h
  subst h
  let := labelMonObj hA hB (underlyingAlgebra hA hB Ψ)
  let P : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj Ψ
  have hu : labelUnit (underlyingAlgebra hA hB Ψ) = (η[Ψ] : pairUnit A B ⟶ P) := by
    apply Bimod.hom_ext
    refine (pairUnit_hom_eq (labelUnit (underlyingAlgebra hA hB Ψ))).trans
      (Eq.trans ?_ (pairUnit_hom_eq (P := P) η[Ψ]).symm)
    refine congrArg (fun t : 𝟙_ E ⟶ P.X =>
      A ◁ ((λ_ B).inv ≫ t ▷ B ≫ P.actRight) ≫ P.actLeft) ?_
    exact pairUnitElement_labelUnit (underlyingAlgebra hA hB Ψ)
  have hm : labelMul hA hB (underlyingAlgebra hA hB Ψ) =
      (μ[Ψ] : tensor hA hB P P ⟶ P) := by
    apply Bimod.hom_ext
    exact (cancel_epi (proj hA hB P P)).1
      (proj_labelMul (hA := hA) (hB := hB) (underlyingAlgebra hA hB Ψ))
  exact ⟨Mon.mkIso (M := labelMon hA hB ⟨underlyingAlgebra hA hB Ψ, hF⟩) (N := Mon.mk Ψ)
    (Iso.refl Ψ) ((Category.comp_id _).trans hu) (by
      refine (Category.comp_id _).trans (hm.trans ?_)
      exact ((congrArg (· ≫ μ[Ψ]) (id_tensorHom_id Ψ Ψ)).trans (Category.id_comp _)).symm)⟩

variable [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers (BimodulesOverPair hA hB)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Two walls are isomorphic exactly when their algebras of bimodules are Morita equivalent. -/
theorem nonempty_equivalence_wallLabel_iff {F G : WallLabel A B} {Ψ Ψ' : BimodulesOverPair hA hB}
    [FrobeniusObj Ψ] [FrobeniusObj Ψ'] (hF : F.algebra = underlyingAlgebra hA hB Ψ)
    (hG : G.algebra = underlyingAlgebra hA hB Ψ') :
    Nonempty (Bicategory.Equivalence F G) ↔
      Nonempty (Bicategory.Equivalence (AlgebraBicat.of Ψ) (AlgebraBicat.of Ψ')) := by
  obtain ⟨i⟩ := nonempty_monIso_of_eq_underlyingAlgebra hF
  obtain ⟨j⟩ := nonempty_monIso_of_eq_underlyingAlgebra hG
  refine (nonempty_equivalence_map_iff (labelAlgebras hA hB)
    (labelAlgebras_mapFunctor_isEquivalence hA hB F F)
    (labelAlgebras_mapFunctor_isEquivalence hA hB F G)
    (labelAlgebras_mapFunctor_isEquivalence hA hB G F)
    (labelAlgebras_mapFunctor_isEquivalence hA hB G G)).symm.trans ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · obtain ⟨a⟩ := nonempty_equivalence_of_monIso i.symm
    obtain ⟨b⟩ := nonempty_equivalence_of_monIso j
    exact nonempty_equivalence_trans (nonempty_equivalence_trans ⟨a⟩ ⟨e⟩) ⟨b⟩
  · obtain ⟨a⟩ := nonempty_equivalence_of_monIso i
    obtain ⟨b⟩ := nonempty_equivalence_of_monIso j.symm
    exact nonempty_equivalence_trans (nonempty_equivalence_trans ⟨a⟩ ⟨e⟩) ⟨b⟩

end DefectTQFT.Walls
