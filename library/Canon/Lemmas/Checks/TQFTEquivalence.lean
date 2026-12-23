import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Equivalences of topological quantum field theories

Carqueville and Runkel, *Introductory lectures on topological quantum field theory*, Section 2.5,
compare two theories in a second form: a family of isomorphisms `χ_E` between their state spaces,
multiplicative under disjoint union, that takes the vector `Z(M) ∈ Z(E)` of every manifold `M` with
boundary `E` to the vector `Z'(M)`. This is the same as an isomorphism in the category
`BordismB.TQFT.category`: naturality for the bordisms out of the empty manifold gives naturality for
all bordisms.

## Main results

* `Checks.TQFTEquivalence.naturality_of_forall_unit`: the statement for functors out of a category
  with duals.
* `Checks.TQFTEquivalence.exists_iso_iff`: the two forms of an equivalence of theories.
-/

open BordismB CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

namespace Checks.TQFTEquivalence

/-- Let the objects of `C` have duals. A family of isomorphisms between the values of two monoidal
functors out of `C` which is compatible with tensor products is natural as soon as it is natural for
the morphisms out of the unit object. -/
theorem naturality_of_forall_unit {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RightRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F G : C ⥤ D}
    [F.Monoidal] [G.Monoidal] (χ : ∀ X, F.obj X ≅ G.obj X)
    (hμ : ∀ X Y, μ F X Y ≫ (χ (X ⊗ Y)).hom = ((χ X).hom ⊗ₘ (χ Y).hom) ≫ μ G X Y)
    (h : ∀ X (f : 𝟙_ C ⟶ X), ε F ≫ F.map f ≫ (χ X).hom = ε G ≫ G.map f) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ (χ Y).hom = (χ X).hom ≫ G.map f := by
  let _ := Functor.Monoidal.mapExactPairing F X Xᘁ
  have hδ (A B : C) : (χ (A ⊗ B)).hom ≫ δ G A B = δ F A B ≫ ((χ A).hom ⊗ₘ (χ B).hom) := by
    rw [← Functor.Monoidal.δ_μ_assoc F A B ((χ (A ⊗ B)).hom ≫ δ G A B), reassoc_of% hμ A B,
      Functor.Monoidal.μ_δ, Category.comp_id]
  have key (a b : F.obj X ⟶ G.obj Y)
      (hab : η_ (F.obj X) (F.obj Xᘁ) ≫ (a ⊗ₘ (χ Xᘁ).hom) = η_ _ _ ≫ (b ⊗ₘ (χ Xᘁ).hom)) :
      a = b := by
    rw [tensorHom_def, tensorHom_def, ← Category.assoc, ← Category.assoc, cancel_mono] at hab
    have h := congrArg (tensorRightHomEquiv _ (F.obj X) (F.obj Xᘁ) _).symm hab
    rwa [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
      tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, cancel_epi] at h
  have coev : η_ (F.obj X) (F.obj Xᘁ) ≫ ((χ X).hom ⊗ₘ (χ Xᘁ).hom) =
      ε G ≫ G.map (η_ X Xᘁ) ≫ δ G X Xᘁ := by
    show (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← hδ, reassoc_of% h _ (η_ X Xᘁ)]
  apply key
  have h₁ : (F.map f ≫ (χ Y).hom) ⊗ₘ (χ Xᘁ).hom =
      F.map f ▷ F.obj Xᘁ ≫ ((χ Y).hom ⊗ₘ (χ Xᘁ).hom) := by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc, ← tensorHom_def]
  have h₂ : ((χ X).hom ≫ G.map f) ⊗ₘ (χ Xᘁ).hom =
      ((χ X).hom ⊗ₘ (χ Xᘁ).hom) ≫ G.map f ▷ G.obj Xᘁ := by
    rw [tensorHom_def', tensorHom_def', comp_whiskerRight, Category.assoc]
  rw [h₁, h₂, reassoc_of% coev, δ_natural_left, ← Functor.map_comp_assoc,
    ← reassoc_of% h _ (η_ X Xᘁ ≫ f ▷ Xᘁ), hδ, Functor.map_comp_assoc, ← δ_natural_left_assoc]
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

/-- **The two forms of an equivalence.** Let `χ_M` be isomorphisms between the values of two
theories which are multiplicative under disjoint union. They are the components of an isomorphism
of theories exactly when they take the value of the first theory on every bordism from the empty
manifold, a vector in the value on its boundary, to that of the second. -/
theorem exists_iso_iff {m : ℕ} {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [SymmetricCategory D] {Z Z' : TQFT m D} (χ : ∀ M, Z.obj M ≅ Z'.obj M)
    (hμ : ∀ M N, μ Z.toFunctor M N ≫ (χ (M.sum N)).hom =
      ((χ M).hom ⊗ₘ (χ N).hom) ≫ μ Z'.toFunctor M N) :
    (∃ e : Z ≅ Z', ∀ M, e.hom.hom.hom.app M = (χ M).hom) ↔
      ∀ M (W : BordismB (ClosedOrientedManifold.empty m) M),
        ε Z.toFunctor ≫ Z.map (BordismB.Hom.mk W) ≫ (χ M).hom =
          ε Z'.toFunctor ≫ Z'.map (BordismB.Hom.mk W) := by
  constructor
  · rintro ⟨e, he⟩ M W
    have hn : Z.map (Hom.mk W) ≫ (χ M).hom = (χ _).hom ≫ Z'.map (Hom.mk W) := by
      rw [← he, ← he]
      exact e.hom.hom.hom.naturality _
    have hu : ε Z.toFunctor ≫ (χ (.empty m)).hom = ε Z'.toFunctor := by
      rw [← he]
      exact e.hom.hom.isMonoidal.unit
    rw [hn, ← Category.assoc, hu]
  · intro h
    have h' (M) (f : ClosedOrientedManifold.empty m ⟶ M) :
        ε Z.toFunctor ≫ Z.map f ≫ (χ M).hom = ε Z'.toFunctor ≫ Z'.map f := by
      obtain ⟨W, rfl⟩ := Hom.exists_rep f
      exact h M W
    let τ : Z.toFunctor ⟶ Z'.toFunctor :=
      { app := fun M => (χ M).hom
        naturality := fun M N f => naturality_of_forall_unit χ hμ h' f }
    have hτ : NatTrans.IsMonoidal τ := by
      refine ⟨?_, hμ⟩
      have h₁ : Z.map (𝟙 (ClosedOrientedManifold.empty m)) ≫ (χ _).hom = (χ _).hom :=
        (congrArg (· ≫ _) (Z.map_id _)).trans (Category.id_comp _)
      have h₂ : ε Z'.toFunctor ≫ Z'.map (𝟙 (ClosedOrientedManifold.empty m)) = ε Z'.toFunctor :=
        (congrArg _ (Z'.map_id _)).trans (Category.comp_id _)
      exact (congrArg _ h₁).symm.trans ((h' _ (𝟙 _)).trans h₂)
    let f : Z ⟶ Z' := InducedCategory.homMk ⟨τ, hτ⟩
    have := LaxMonoidalFunctor.isIso_of_rightRigid f.hom
    exact ⟨⟨f, InducedCategory.homMk (inv f.hom), InducedCategory.hom_ext (IsIso.hom_inv_id f.hom),
      InducedCategory.hom_ext (IsIso.inv_hom_id f.hom)⟩, fun M => rfl⟩

end Checks.TQFTEquivalence
