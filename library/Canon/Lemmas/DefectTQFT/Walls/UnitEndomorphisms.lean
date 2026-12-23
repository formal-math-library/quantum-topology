/-
Central endomorphisms of the unit of the bimodules over a pair.
-/
import Canon.Lemmas.CategoryTheory.PostcompTrace
import Canon.Lemmas.DefectTQFT.Walls.FreeBimodule
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare

/-!
# Central endomorphisms of the unit of the bimodules over a pair

* `DefectTQFT.Walls.centralUnit`: `A ⊗ B` in the centre of the ambient category, `A` with the
  braiding and `B` with the inverse braiding.
* `DefectTQFT.Walls.finrank_unit_hom_centralUnit`: for haploid algebras in a non-degenerate
  category it has a one-dimensional space of invariants.
* `DefectTQFT.Walls.eq_zero_or_eq_id_of_central`: an idempotent of the unit of the bimodules that
  acts on the free bimodules in the same way from both sides is trivial.
-/

universe w v u

open CategoryTheory MonoidalCategory Module
open scoped MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- `A ⊗ B` in the centre, with the braiding on `A` and the inverse braiding on `B`. -/
def centralUnit (A B : E) : DrinfeldCenter E :=
  (((DrinfeldCenter.ofBraided E).prod (DrinfeldCenter.ofReverseBraided E)) ⋙
    tensor (DrinfeldCenter E)).obj (A, B)

section Dimension

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Preadditive E] [Linear k E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [IsFusion k E]

/-- Its invariants are the products of those of `A` and of `B`. -/
theorem finrank_unit_hom_centralUnit (hM : HasTrivialMugerCenter E) (A B : E) :
    finrank k (𝟙_ (DrinfeldCenter E) ⟶ centralUnit A B) =
      finrank k (𝟙_ E ⟶ A) * finrank k (𝟙_ E ⟶ B) := by
  have hT := DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
    (k := k) hM
  rw [← hT.finrank_hom_obj (𝟙_ E) A (𝟙_ E) B]
  refine LinearEquiv.finrank_eq (Linear.homCongr k (?_ : 𝟙_ (DrinfeldCenter E) ≅ _) (Iso.refl _))
  exact (λ_ (𝟙_ (DrinfeldCenter E))).symm ≪≫
    (Functor.Monoidal.εIso (DrinfeldCenter.ofBraided E) ⊗ᵢ
      Functor.Monoidal.εIso (DrinfeldCenter.ofReverseBraided E))

end Dimension

variable [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}

/-- Two maps out of the unit bimodule agreeing on the product of the units are equal. -/
theorem unit_hom_ext {N : BimodulesOverPair hA hB} {f g : 𝟙_ (BimodulesOverPair hA hB) ⟶ N}
    (h : Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map f =
      Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map g) :
    f = g := by
  have key (u : pairUnit A B ⟶ (BimodulesOverPair.bimod hA hB).obj N) :
      u.hom = (λ_ (A ⊗ B)).inv ≫ (pairUnitElement A B ≫ u.hom) ▷ (A ⊗ B) ≫
        actPairUnit ((BimodulesOverPair.bimod hA hB).obj N) := by
    rw [comp_whiskerRight_assoc, actPairUnit_natural]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.hom) ((Category.assoc _ _ _).trans
      (pairUnitElement_actPairUnit A B))).trans (Category.id_comp _))).symm.trans
        (by simp only [Category.assoc])
  refine Bimod.hom_ext _ _ ?_
  exact (key f).trans ((congrArg (fun t => _ ≫ t ▷ _ ≫ _) h).trans (key g).symm)

/-- An endomorphism of the unit that acts on a free bimodule in the same way from both sides
gives, on the product of the units, a map commuting with the half-braiding of `A ⊗ B`. -/
theorem comm_of_central (f : 𝟙_ (BimodulesOverPair hA hB) ⟶ 𝟙_ _) (X : E)
    (hf : (λ_ (free hA hB X)).inv ≫ f ▷ free hA hB X ≫ (λ_ (free hA hB X)).hom =
      (ρ_ (free hA hB X)).inv ≫ free hA hB X ◁ f ≫ (ρ_ (free hA hB X)).hom) :
    (Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map f) ▷ X ≫
        (DrinfeldCenter.halfBraiding (centralUnit A B) X).hom =
      ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ (Functor.LaxMonoidal.ε (under hA hB) ≫
          (under hA hB).map f) := by
  have hl : gen hA hB X ≫ (under hA hB).map ((λ_ (free hA hB X)).inv ≫ f ▷ free hA hB X ≫
      (λ_ (free hA hB X)).hom) =
      gen hA hB X ≫ (λ_ ((under hA hB).obj (free hA hB X))).inv ≫
          (Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map f) ▷ ((under hA hB).obj
              (free hA hB X)) ≫
        proj hA hB (𝟙_ _) (free hA hB X) ≫ (under hA hB).map (λ_ (free hA hB X)).hom := by
    rw [Functor.map_comp, Functor.map_comp,
      ← Functor.LaxMonoidal.left_unitality_inv (F := under hA hB) (free hA hB X)]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, comp_whiskerRight_assoc]
  have hr : gen hA hB X ≫ (under hA hB).map ((ρ_ (free hA hB X)).inv ≫ free hA hB X ◁ f ≫
      (ρ_ (free hA hB X)).hom) =
      gen hA hB X ≫ (ρ_ ((under hA hB).obj (free hA hB X))).inv ≫
          ((under hA hB).obj (free hA hB X)) ◁ (Functor.LaxMonoidal.ε (under hA hB) ≫
              (under hA hB).map f) ≫
        proj hA hB (free hA hB X) (𝟙_ _) ≫ (under hA hB).map (ρ_ (free hA hB X)).hom := by
    rw [Functor.map_comp, Functor.map_comp,
      ← Functor.LaxMonoidal.right_unitality_inv (F := under hA hB) (free hA hB X)]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc, whiskerLeft_comp_assoc]
  have h := (hl.symm.trans (congrArg (fun t => gen hA hB X ≫ (under hA hB).map t) hf)).trans hr
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc (Functor.LaxMonoidal.ε _ ≫ _)
      (gen hA hB X), rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc (gen hA hB X) (Functor.LaxMonoidal.ε _ ≫ _), gen_rightUnitor] at h
  have hb : (A ⊗ B) ◁ gen hA hB X ≫
      pairUnitAct ((BimodulesOverPair.bimod hA hB).obj (free hA hB X)) =
      (DrinfeldCenter.halfBraiding (centralUnit A B) X).hom := by
    change (A ⊗ B) ◁ ((ρ_ X).inv ≫ X ◁ pairUnitElement A B) ≫
        (α_ A B (X ⊗ (A ⊗ B))).hom ≫ A ◁ ((β_ (X ⊗ (A ⊗ B)) B).inv ≫
          (α_ X (A ⊗ B) B).hom ≫ X ◁ ((α_ A B B).hom ≫ A ◁ μ[B])) ≫
            (α_ A X (A ⊗ B)).inv ≫ (β_ A X).hom ▷ (A ⊗ B) ≫ (α_ X A (A ⊗ B)).hom ≫
              X ◁ ((α_ A A B).inv ≫ μ[A] ▷ B) =
      (α_ A B X).hom ≫ A ◁ (β_ X B).inv ≫ (α_ A X B).inv ≫ (β_ A X).hom ▷ B ≫ (α_ X A B).hom
    have h1 : (λ_ B).inv ≫ pairUnitElement A B ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] =
        (λ_ B).inv ≫ η[A] ▷ B := by
      simp only [pairUnitElement, MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
      monoidal
    have h2 : (ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A] = 𝟙 A := by
      rw [MonObj.mul_one, Iso.inv_hom_id]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc A (B ◁ _),
      BraidedCategory.braiding_inv_naturality_right_assoc]
    trans (α_ A B X).hom ≫ A ◁ (β_ X B).inv ≫ A ◁ (X ◁ ((λ_ B).inv ≫
        pairUnitElement A B ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B])) ≫
      (α_ A X (A ⊗ B)).inv ≫ (β_ A X).hom ▷ (A ⊗ B) ≫ (α_ X A (A ⊗ B)).hom ≫
        X ◁ ((α_ A A B).inv ≫ μ[A] ▷ B)
    · monoidal
    · rw [h1, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp X]
      trans (α_ A B X).hom ≫ A ◁ (β_ X B).inv ≫ (α_ A X B).inv ≫ (β_ A X).hom ▷ B ≫
        (α_ X A B).hom ≫ X ◁ (((ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A]) ▷ B)
      · monoidal
      · rw [h2]
        simp
  refine (cancel_epi (λ_ X).inv).1 ?_
  refine (congrArg (fun t => (λ_ X).inv ≫ _ ≫ t) (hb.symm.trans (congrArg (_ ≫ ·)
    (BimodulesOverPair.proj_leftUnitIso hA hB _).symm))).trans ?_
  refine h.trans ?_
  exact (congrArg ((ρ_ X).inv ≫ ·) (Category.comp_id _)).trans
    ((congrArg ((λ_ X).inv ≫ ·) (Category.assoc _ _ _)).trans (Iso.inv_hom_id_assoc _ _)).symm

variable [Preadditive E] [MonoidalPreadditive E] {k : Type w} [Field k] [IsAlgClosed k]
  [CharZero k] [Linear k E] [MonoidalLinear k E] [IsFusion k E]

/-- For haploid algebras in a non-degenerate category, an idempotent of the unit of the bimodules
that acts on all free bimodules in the same way from both sides is trivial. -/
theorem eq_zero_or_eq_id_of_central (hM : HasTrivialMugerCenter E)
    (h1A : finrank k (𝟙_ E ⟶ A) = 1) (h1B : finrank k (𝟙_ E ⟶ B) = 1)
    (f : 𝟙_ (BimodulesOverPair hA hB) ⟶ 𝟙_ _) (hff : f ≫ f = f)
    (hf : ∀ X : E, (λ_ (free hA hB X)).inv ≫ f ▷ free hA hB X ≫ (λ_ (free hA hB X)).hom =
      (ρ_ (free hA hB X)).inv ≫ free hA hB X ◁ f ≫ (ρ_ (free hA hB X)).hom) :
    f = 0 ∨ f = 𝟙 _ := by
  let mk' (u : 𝟙_ (BimodulesOverPair hA hB) ⟶ 𝟙_ _)
      (hu : ∀ X : E, (λ_ (free hA hB X)).inv ≫ u ▷ free hA hB X ≫ (λ_ (free hA hB X)).hom =
        (ρ_ (free hA hB X)).inv ≫ free hA hB X ◁ u ≫ (ρ_ (free hA hB X)).hom) :
      𝟙_ (DrinfeldCenter E) ⟶ centralUnit A B :=
    DrinfeldCenter.homMk (X := 𝟙_ (DrinfeldCenter E)) (Functor.LaxMonoidal.ε (under hA hB) ≫
        (under hA hB).map u)
      fun X => comm_of_central u X (hu X)
  let one := mk' (𝟙 _) fun X => by
    rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
      Iso.inv_hom_id, Iso.inv_hom_id]
  have hone : one ≠ 0 := fun h => by
    have h0 : pairUnitElement A B = 0 := by
      have := congrArg (DrinfeldCenter.forget E).map h
      rw [Functor.map_zero] at this
      exact ((congrArg (pairUnitElement A B ≫ ·) ((under hA hB).map_id _)).trans
        (Category.comp_id _)).symm.trans this
    have h1 : 𝟙 (A ⊗ B) = 0 := by
      rw [← pairUnitElement_actPairUnit A B, h0]
      simp
    have : Subsingleton (𝟙_ (DrinfeldCenter E) ⟶ centralUnit A B) := ⟨fun u v => by
      refine DrinfeldCenter.hom_ext ?_
      rw [← Category.comp_id ((DrinfeldCenter.forget E).map u),
        ← Category.comp_id ((DrinfeldCenter.forget E).map v)]
      exact (congrArg (_ ≫ ·) h1).trans ((Limits.comp_zero).trans
        ((Limits.comp_zero).symm.trans (congrArg (_ ≫ ·) h1).symm))⟩
    have hd := finrank_unit_hom_centralUnit (k := k) hM A B
    rw [finrank_zero_of_subsingleton, h1A, h1B] at hd
    exact absurd hd (by norm_num)
  have hd : finrank k (𝟙_ (DrinfeldCenter E) ⟶ centralUnit A B) = 1 := by
    rw [finrank_unit_hom_centralUnit hM, h1A, h1B, one_mul]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' one hone).1 hd (mk' f hf)
  have hfc : f = c • 𝟙 _ := by
    refine unit_hom_ext ?_
    have h2 := congrArg (DrinfeldCenter.forget E).map hc
    rw [Functor.map_smul] at h2
    refine h2.symm.trans ?_
    exact (Linear.comp_smul _ _ _ (Functor.LaxMonoidal.ε (under hA hB)) c _).symm
  rcases eq_or_ne (c * c) c with hcc | hcc
  · rcases eq_or_ne c 0 with h0 | h0
    · exact Or.inl (by rw [hfc, h0, zero_smul])
    · exact Or.inr (by rw [hfc, (mul_eq_left₀ h0).1 hcc, one_smul])
  · left
    rw [hfc, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at hff
    have h0 : (c * c - c) • 𝟙 (𝟙_ (BimodulesOverPair hA hB)) = 0 := by
      rw [sub_smul, hff, sub_self]
    have h3 := (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hcc)
    rw [hfc, h3, smul_zero]

end DefectTQFT.Walls
