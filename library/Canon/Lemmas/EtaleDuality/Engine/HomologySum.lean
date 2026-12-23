import Canon.Lemmas.GeometricCanonicalBasis.Duality.DirectSum
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Complexes with cohomology in degrees zero and one

A complex with cohomology in degrees zero and one is the direct sum of its two cohomology objects if
it has an endomorphism of degree one that is an isomorphism from the cohomology of degree zero to
the cohomology of degree one.
-/

open CategoryTheory Limits DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

namespace EtaleDuality

section Additive

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] (F : C ⥤ D) [F.Additive] {A B X : C} {u : A ⟶ X} {v : B ⟶ X}

/-- The image of a morphism from a biproduct under an additive functor that is zero on the second
summand. -/
theorem isIso_map_desc_of_isZero_right (hB : IsZero (F.obj B)) [IsIso (F.map u)] :
    IsIso (F.map (biprod.desc u v)) := by
  have h₁ : F.map (biprod.inl : A ⟶ A ⊞ B) ≫ F.map biprod.fst = 𝟙 _ := by
    rw [← F.map_comp, biprod.inl_fst, F.map_id]
  have h₂ : F.map (biprod.fst : A ⊞ B ⟶ A) ≫ F.map biprod.inl = 𝟙 _ := by
    rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
      hB.eq_of_tgt (F.map biprod.snd) 0, zero_comp, add_zero]
  have : IsIso (F.map (biprod.inl : A ⟶ A ⊞ B)) := ⟨_, h₁, h₂⟩
  rw [← isIso_comp_left_iff (F.map biprod.inl), ← F.map_comp, biprod.inl_desc]
  infer_instance

/-- The image of a morphism from a biproduct under an additive functor that is zero on the first
summand. -/
theorem isIso_map_desc_of_isZero_left (hA : IsZero (F.obj A)) [IsIso (F.map v)] :
    IsIso (F.map (biprod.desc u v)) := by
  have : IsIso (F.map (biprod.desc v u)) := isIso_map_desc_of_isZero_right F hA
  have h : biprod.desc u v = (biprod.braiding A B).hom ≫ biprod.desc v u := by
    ext <;> simp
  rw [h, F.map_comp]
  infer_instance

end Additive

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {N X : Plus C} (η : N ⟶ X)
  (δ : X ⟶ X⟦(1 : ℤ)⟧)

/-- Let `η` be a morphism from a complex in degree zero to a complex `X` with cohomology in degrees
zero and one, and `δ : X ⟶ X⟦1⟧`. If `η` is an isomorphism on the cohomology in degree zero and `δ`
is one from the cohomology in degree zero to the cohomology in degree one, then `X` is the direct
sum of `N` and `N⟦-1⟧`. -/
theorem isDirectSum_of_isIso_homology [N.IsGE 0] [N.IsLE 0]
    (hX : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero ((Plus.homologyFunctor C n).obj X))
    (hη : IsIso ((Plus.homologyFunctor C 0).map η))
    (hδ : IsIso ((Plus.homologyFunctor C 0).map δ)) :
    IsDirectSum (η⟦(1 : ℤ)⟧' ) (η ≫ δ) := by
  let F := Plus.homologyFunctor C 0
  have hN (n : ℤ) (hn : n ≠ 0) : IsZero ((Plus.homologyFunctor C n).obj N) :=
    hn.lt_or_gt.elim (Plus.isZero_homology_of_isGE N 0 n) (Plus.isZero_homology_of_isLE N 0 n)
  have hs (K : Plus C) (n : ℤ) (h : IsZero ((Plus.homologyFunctor C (n + 1)).obj K)) :
      IsZero ((Plus.homologyFunctor C n).obj (K⟦(1 : ℤ)⟧)) :=
    h.of_iso ((F.shiftIso 1 n (n + 1) (add_comm 1 n)).app K)
  refine (Plus.isIso_iff _).2 fun n ↦ ?_
  by_cases h₁ : n = -1
  · subst h₁
    have hη' : IsIso ((F.shift (0 : ℤ)).map η) := hη
    have : IsIso ((Plus.homologyFunctor C (-1)).map (η⟦(1 : ℤ)⟧' )) :=
      (NatIso.isIso_map_iff (F.shiftIso (1 : ℤ) (-1) 0 rfl) η).2 hη'
    exact isIso_map_desc_of_isZero_right _ (hN _ (by decide))
  by_cases h₂ : n = 0
  · subst h₂
    have : IsIso ((Plus.homologyFunctor C 0).map (η ≫ δ)) := by
      rw [Functor.map_comp]
      infer_instance
    exact isIso_map_desc_of_isZero_left _ (hs _ _ (hN _ (by decide)))
  have : IsIso ((Plus.homologyFunctor C n).map (η⟦(1 : ℤ)⟧' )) :=
    isIso_of_source_target_iso_zero _ (hs _ _ (hN _ (by omega))).isoZero
      (hs _ _ (hX _ (by omega) (by omega))).isoZero
  exact isIso_map_desc_of_isZero_right _ (hN _ h₂)

end EtaleDuality
