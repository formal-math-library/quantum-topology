/-
Categories of endomorphisms of a 1-morphism and the homotopy bicategory.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.Checks.Proofs.LoopCategory.Endomorphisms
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# Categories of endomorphisms in the homotopy bicategory

The category of endomorphisms of a 1-morphism `f` of the fully dualizable part is, up to linear
monoidal equivalence, the monoidal category of endomorphisms of `f` in the homotopy bicategory.

* `HigherFusion.isEndCategory_iff_homotopyBicategory`
-/

universe u v w

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

noncomputable section

namespace HigherFusion

variable {A : Type*} [Category A] {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B]

/-- Being linear for a relation depends on a functor only up to isomorphism. -/
theorem IsLinearFor.of_iso {R : ℂ → ∀ {g h : A}, (g ⟶ h) → (g ⟶ h) → Prop} {G G' : A ⥤ B}
    (h : IsLinearFor R G) (e : G ≅ G') : IsLinearFor R G' := by
  intro z g g' η θ H
  rw [← NatIso.naturality_1 e θ, h z η θ H, ← NatIso.naturality_1 e η]
  simp

/-- A functor is linear for a relation if it is on the classes of the homotopy bicategory. -/
theorem IsLinearFor.of_arrowClasses {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    {hX : IsNFoldSegal X} {a b : HomotopyBicategory X hX}
    {R : ℂ → ∀ {g h : hoCat (X.homSpace a.obj b.obj)}, (g ⟶ h) → (g ⟶ h) → Prop}
    {G : hoCat (X.homSpace a.obj b.obj) ⥤ B}
    (H : IsLinearFor (fun z {_ _} η θ => R z ((arrowClasses a b).map η) ((arrowClasses a b).map θ))
      (arrowClasses a b ⋙ G)) : IsLinearFor R G := by
  intro z g h η θ k
  obtain ⟨p, rfl⟩ := hoCat.mk_bijective.2 g
  obtain ⟨q, rfl⟩ := hoCat.mk_bijective.2 h
  obtain ⟨η, rfl⟩ := exists_arrowClasses_map_eq (a := a) (b := b) η
  obtain ⟨θ, rfl⟩ := exists_arrowClasses_map_eq (a := a) (b := b) θ
  exact H z η θ k

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}

/-- **The category of endomorphisms** of a 1-morphism `f : a → b` of the fully dualizable part is,
up to linear monoidal equivalence, the monoidal category of endomorphisms of `f` in the homotopy
bicategory of the 1-morphisms from `a` to `b`, with `g ⊗ h = g ∘ h`. -/
theorem isEndCategory_iff_homotopyBicategory :
    E.IsEndCategory B f ↔
      ∃ (F : (EndMonoidal (⟨f⟩ : HomotopyBicategory ((E.part.obj (1 : ℕ)).homSpace a b)
          (isCompleteNFoldSegal_homSpace (E.isPart.2.1.2.1.2 (1 : ℕ)) a b).1))ᴹᵒᵖ ⥤ B)
        (_ : F.Monoidal), F.IsEquivalence ∧
          IsLinearFor (fun z {_ _} η θ => E.IsScalarMultiple z ((arrowClasses _ _).map η)
            ((arrowClasses _ _).map θ)) (mopFunctor _ ⋙ F) := by
  have hY := isCompleteNFoldSegal_homSpace (E.isPart.2.1.2.1.2 (1 : ℕ)) a b
  rw [FurtherNotions.EndAlgebra.isEndCategory_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨F, hF, hF', ⟨e⟩⟩ := exists_functor_of_endComparisons (n := 0) hY f c
    exact ⟨F, hF, hF', IsLinearFor.of_iso (fun z _ _ η θ H => hc z _ _ H) e⟩
  · rintro ⟨F, hF, hF', hl⟩
    obtain ⟨c, ⟨e⟩⟩ := exists_endComparisons_of_functor (n := 0) hY f F
    exact ⟨c, IsLinearFor.of_arrowClasses (n := 0) (hl.of_iso e.symm)⟩

end HigherFusion
