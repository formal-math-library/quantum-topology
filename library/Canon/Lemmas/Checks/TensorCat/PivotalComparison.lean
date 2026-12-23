import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Pivotal
import Canon.Lemmas.TensorCat.ComponentPivotalModels
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Canon.TensorCat.ComponentPivotal
import Canon.TensorCat.SurfaceDefects.BimodulesOverPairPivotal

/-!
# Pivotal structures compared with those of an ambient category

The components of a pivotal category and the bimodules over a pair of algebras get their pivotal
structures from the ambient category by two equations between evaluations.  Two such structures,
with any choice of duals, agree: the isomorphism of duals that respects the first evaluations
carries the second evaluation of the one to that of the other.  For bimodules this rests on the
fact that a map of bimodules to `A ⊗ B` is determined by its composite with the counits.
-/

universe v u

namespace Checks.PivotalComparison

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT BimodulesOverPair

section Component

open TensorCat ComponentPivotalModels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {U : C} (R : Retract U (𝟙_ C))

/-- Two restricted pivotal structures on a component agree up to the isomorphism of their
duals. -/
theorem pivotalEvaluation_eq_of_isRestricted (r r' : RightRigidCategory (Component R))
    (p : @PivotalCategoryB (Component R) _ _ r) (p' : @PivotalCategoryB (Component R) _ _ r')
    (h : @IsRestrictedPivotal C _ _ _ _ U R r p) (h' : @IsRestrictedPivotal C _ _ _ _ U R r' p')
    (X : Component R) :
    X ◁ (rightDualIso (r.rightDual X).exact (r'.rightDual X).exact).hom ≫
      @pivotalEvaluation _ _ _ r' p' X = @pivotalEvaluation _ _ _ r p X := by
  obtain ⟨φ, h₁, h₂⟩ := h X
  obtain ⟨φ', h₁', h₂'⟩ := h' X
  let θ := (rightDualIso (r.rightDual X).exact (r'.rightDual X).exact).hom
  have hθ := PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation (r.rightDual X).exact
    (r'.rightDual X).exact
  have e : θ.hom ≫ φ'.hom = φ.hom := by
    refine eq_of_whiskerRight_evaluation (B := X.obj) ?_
    rw [comp_whiskerRight, Category.assoc, h₁', h₁]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun t => InducedCategory.Hom.hom t ≫ R.i) hθ)
  have : IsSplitMono R.i := ⟨⟨⟨R.r, R.retract⟩⟩⟩
  refine InducedCategory.Hom.ext ((cancel_mono R.i).1 (Eq.trans ?_ h₂))
  rw [← e, MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂']
  exact Category.assoc _ _ _

end Component

section Pair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

/-- Copying the unit of a Frobenius algebra, multiplying and applying the counit is the
identity. -/
theorem unit_comul_mul_counit (A : E) [FrobeniusObj A] :
    (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom = 𝟙 A := by
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
    ← Category.assoc (α_ A A A).hom, ← Category.assoc (Δ[A] ▷ A), ← FrobeniusObj.mul_comul]
  simp

/-- Copying the unit on the right, multiplying and applying the counit is the identity. -/
theorem unit_comul_mul_counit' (A : E) [FrobeniusObj A] :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom = 𝟙 A := by
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
    ← Category.assoc (α_ A A A).inv, ← Category.assoc (A ◁ Δ[A]), ← FrobeniusObj.mul_comul']
  simp

/-- A map to `A ⊗ W` that respects actions of `A` from the left is determined by its composite
with the counit. -/
theorem ext_counit_whiskerRight {A W X : E} [FrobeniusObj A] (a : A ⊗ X ⟶ X) {f g : X ⟶ A ⊗ W}
    (hf : a ≫ f = A ◁ f ≫ (α_ A A W).inv ≫ μ[A] ▷ W)
    (hg : a ≫ g = A ◁ g ≫ (α_ A A W).inv ≫ μ[A] ▷ W) (h : f ≫ ε[A] ▷ W = g ≫ ε[A] ▷ W) :
    f = g := by
  have key : ∀ f : X ⟶ A ⊗ W, a ≫ f = A ◁ f ≫ (α_ A A W).inv ≫ μ[A] ▷ W →
      (λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫
        A ◁ (a ≫ f ≫ ε[A] ▷ W ≫ (λ_ W).hom) = f := by
    intro f hf
    calc _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ X ≫ (A ⊗ A) ◁ f) ⊗≫ A ◁ (μ[A] ≫ ε[A]) ▷ W ⊗≫ 𝟙 _ := by
          rw [reassoc_of% hf]; monoidal
      _ = f ≫ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
            (ρ_ A).hom) ▷ W := by
          rw [← whisker_exchange]; monoidal
      _ = f := by rw [unit_comul_mul_counit, id_whiskerRight, Category.comp_id]
  rw [← key f hf, ← key g hg, reassoc_of% h]

/-- A map to `W ⊗ B` that respects actions of `B` from the right is determined by its composite
with the counit. -/
theorem ext_whiskerLeft_counit {B W X : E} [FrobeniusObj B] (b : X ⊗ B ⟶ X) {f g : X ⟶ W ⊗ B}
    (hf : b ≫ f = f ▷ B ≫ (α_ W B B).hom ≫ W ◁ μ[B])
    (hg : b ≫ g = g ▷ B ≫ (α_ W B B).hom ≫ W ◁ μ[B]) (h : f ≫ W ◁ ε[B] = g ≫ W ◁ ε[B]) :
    f = g := by
  have key : ∀ f : X ⟶ W ⊗ B, b ≫ f = f ▷ B ≫ (α_ W B B).hom ≫ W ◁ μ[B] →
      (ρ_ X).inv ≫ X ◁ (η[B] ≫ Δ[B]) ≫ (α_ X B B).inv ≫
        (b ≫ f ≫ W ◁ ε[B] ≫ (ρ_ W).hom) ▷ B = f := by
    intro f hf
    calc _ = 𝟙 _ ⊗≫ (X ◁ (η[B] ≫ Δ[B]) ≫ f ▷ (B ⊗ B)) ⊗≫ W ◁ (μ[B] ≫ ε[B]) ▷ B ⊗≫ 𝟙 _ := by
          rw [reassoc_of% hf]; monoidal
      _ = f ≫ W ◁ ((ρ_ B).inv ≫ B ◁ (η[B] ≫ Δ[B]) ≫ (α_ B B B).inv ≫ (μ[B] ≫ ε[B]) ▷ B ≫
            (λ_ B).hom) := by
          rw [whisker_exchange]; monoidal
      _ = f := by rw [unit_comul_mul_counit', MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [← key f hf, ← key g hg, reassoc_of% h]

variable [BraidedCategory E] [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B]
  [IsCommMonObj A] [IsCommMonObj B] {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}

/-- A map from a bimodule over a pair to `A ⊗ B` is determined by its composite with the
counits. -/
theorem ext_underlying_counit {P : BimodulesOverPair hA hB} {f g : P ⟶ 𝟙_ _}
    (h : (underlying hA hB).map f ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom =
      (underlying hA hB).map g ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom) : f = g := by
  let X : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj P
  let f' : X ⟶ pairUnit A B := (bimod hA hB).map f
  let g' : X ⟶ pairUnit A B := (bimod hA hB).map g
  have hc : (f'.hom ≫ ε[A] ▷ B) ≫ 𝟙_ E ◁ ε[B] = (g'.hom ≫ ε[A] ▷ B) ≫ 𝟙_ E ◁ ε[B] := by
    have h' : f'.hom ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom =
      g'.hom ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom := h
    rw [← cancel_mono (λ_ (𝟙_ E)).hom]
    simpa only [MonoidalCategory.tensorHom_def, Category.assoc] using h'
  have hr : ∀ f : X ⟶ pairUnit A B, X.actRight ≫ f.hom ≫ ε[A] ▷ B =
      (f.hom ≫ ε[A] ▷ B) ▷ B ≫ (α_ (𝟙_ E) B B).hom ≫ 𝟙_ E ◁ μ[B] := by
    intro f
    have h : X.actRight ≫ f.hom = f.hom ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] := f.right_act_hom
    rw [reassoc_of% h, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      whisker_exchange]
  exact Bimod.hom_ext _ _ (ext_counit_whiskerRight X.actLeft f'.left_act_hom g'.left_act_hom
    (ext_whiskerLeft_counit X.actRight (hr f') (hr g') hc))

variable [RightRigidCategory E] [PivotalCategoryB E]

/-- Two pivotal structures on bimodules over a pair that are those of the underlying category agree
up to the isomorphism of their duals. -/
theorem pivotalEvaluation_eq_of_isUnderlying {r r' : RightRigidCategory (BimodulesOverPair hA hB)}
    {p : @PivotalCategoryB _ _ _ r} {p' : @PivotalCategoryB _ _ _ r'} (h : IsUnderlyingPivotal p)
    (h' : IsUnderlyingPivotal p') (P : BimodulesOverPair hA hB) :
    P ◁ (rightDualIso (r.rightDual P).exact (r'.rightDual P).exact).hom ≫
      @pivotalEvaluation _ _ _ r' p' P = @pivotalEvaluation _ _ _ r p P := by
  obtain ⟨φ, h₁, h₂⟩ := h P
  obtain ⟨φ', h₁', h₂'⟩ := h' P
  let θ := (rightDualIso (r.rightDual P).exact (r'.rightDual P).exact).hom
  have hθ := PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation (r.rightDual P).exact
    (r'.rightDual P).exact
  have e : (underlying hA hB).map θ ≫ φ'.hom = φ.hom := by
    refine PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
      (B := (underlying hA hB).obj P) ?_
    rw [comp_whiskerRight, Category.assoc, h₁', h₁, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.map_comp_assoc]
    exact congrArg (fun t => _ ≫ (underlying hA hB).map t ≫ _) hθ
  have : Epi (Functor.LaxMonoidal.μ (underlying hA hB) P (r.rightDual P).rightDual) :=
    (⟨⟨⟨_, incl_proj hA hB _ _⟩⟩⟩ : IsSplitEpi (proj hA hB _ _)).epi
  refine ext_underlying_counit ((cancel_epi (Functor.LaxMonoidal.μ (underlying hA hB) P _)).1 ?_)
  refine Eq.trans ?_ h₂
  rw [← e, MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂',
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc]

end Pair

end Checks.PivotalComparison
