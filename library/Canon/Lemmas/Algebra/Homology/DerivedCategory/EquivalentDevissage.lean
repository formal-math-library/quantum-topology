import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopCohomology

/-!
# Dévissage through equivalences with a derived category

Let a triangulated category be equivalent, as a category, to the derived category of an abelian
category, such that the equivalence commutes with shifts on objects and cohomology is homological.
Then a property that is closed under triangles holds for an object with bounded cohomology if it
holds for single objects with cohomology of the same kind.

## Main results

* `DerivedCategory.prop_of_homology_comp`
-/

universe w v u

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {C : Type*}
  [Category* C] [HasShift C ℤ] {G : C ⥤ DerivedCategory A}
  (hG : ∀ X (n : ℤ), Nonempty (G.obj (X⟦n⟧) ≅ (G.obj X)⟦n⟧))

include hG in
/-- The cohomology of shifts. -/
theorem nonempty_homology_comp_shift (X : C) {n i j : ℤ} (hj : n + i = j) :
    Nonempty ((G ⋙ homologyFunctor A i).obj (X⟦n⟧) ≅ (G ⋙ homologyFunctor A j).obj X) := by
  obtain ⟨e⟩ := hG X n
  exact ⟨(homologyFunctor A i).mapIso e ≪≫
    ((homologyFunctor A 0).shiftIso n i j hj).app (G.obj X)⟩

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [G.IsEquivalence] [∀ i, (G ⋙ homologyFunctor A i).IsHomological]
  {P : ObjectProperty C} (h₀ : ∀ X, IsZero X → P X)
  (h : ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₃ → P T.obj₂) {S : ObjectProperty A}
  [S.IsClosedUnderIsomorphisms]
  (hS : ∀ X N n, S N → (G.obj X ≅ (singleFunctor A n).obj N) → P X)

include hG h₀ h hS in
/-- **Dévissage** in a triangulated category that is equivalent, as a category, to the derived
category. -/
theorem prop_of_homology_comp {X : C} {a b : ℤ}
    (ha : ∀ i < a, IsZero ((G ⋙ homologyFunctor A i).obj X))
    (hb : ∀ i > b, IsZero ((G ⋙ homologyFunctor A i).obj X))
    (hX : ∀ i, S ((G ⋙ homologyFunctor A i).obj X)) : P X := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < a + n := ⟨(b + 1 - a).toNat, by lia⟩
  induction n generalizing b X with
  | zero =>
    have hz : IsZero (G.obj X) := by
      have : (G.obj X).IsLE b := (isLE_iff _ _).2 fun i hi => hb i hi
      have : (G.obj X).IsGE a := (isGE_iff _ _).2 fun i hi => ha i hi
      exact TStructure.t.isZero _ b a (by lia)
    exact h₀ X (IsZero.of_full_of_faithful_of_isZero G _ hz)
  | succ n ih =>
    have : (G.obj X).IsLE b := (isLE_iff _ _).2 fun i hi => hb i hi
    obtain ⟨N, f, hf⟩ := exists_isIso_homology_single (G.obj X) b
    let Y := G.objPreimage ((singleFunctor A b).obj N)
    let e : G.obj Y ≅ (singleFunctor A b).obj N := G.objObjPreimageIso _
    obtain ⟨g, hg⟩ := G.map_surjective (f ≫ e.inv)
    obtain ⟨Z, f', h', hT⟩ := distinguished_cocone_triangle₁ g
    let H (i : ℤ) := G ⋙ homologyFunctor A i
    have hY (i : ℤ) (hi : i ≠ b) : IsZero ((H i).obj Y) := by
      refine IsZero.of_iso ?_ ((homologyFunctor A i).mapIso e)
      obtain hi | hi := lt_or_gt_of_ne hi
      · exact isZero_of_isGE _ b i hi
      · exact isZero_of_isLE _ b i hi
    have hg' : IsIso ((H b).map g) := by
      have h : (H b).map g = (homologyFunctor A b).map f ≫ (homologyFunctor A b).map e.inv :=
        (congrArg (homologyFunctor A b).map hg).trans (Functor.map_comp _ _ _)
      rw [h]
      infer_instance
    -- below the top degree the first map is injective on cohomology
    have h₁ (i : ℤ) (hi : i ≤ b) : Mono ((H i).map f') := by
      obtain ⟨s⟩ := nonempty_homology_comp_shift hG Y (n := -1) (i := i) (j := -1 + i) rfl
      exact ((H i).map_distinguished_exact _ (inv_rot_of_distTriang _ hT)).mono_g
        (((hY _ (by lia)).of_iso s).eq_of_src _ _)
    -- in the other degrees there is no cohomology
    have h₂ (i : ℤ) (hi : b ≤ i) : IsZero ((H i).obj (Z⟦(1 : ℤ)⟧)) := by
      obtain ⟨s⟩ := nonempty_homology_comp_shift hG X (n := 1) (i := i) (j := 1 + i) rfl
      have hT' := rot_of_distTriang _ hT
      have : Epi ((H i).map g) := by
        obtain rfl | hi := hi.eq_or_lt
        · infer_instance
        · exact (hY i hi.ne').epi _
      have hz : (H i).map h' = 0 := (cancel_epi ((H i).map g)).1 <| by
        rw [← Functor.map_comp, comp_zero]
        exact (congrArg (H i).map (comp_distTriang_mor_zero₂₃ _ hT)).trans ((H i).map_zero _ _)
      exact ((H i).map_distinguished_exact _ (rot_of_distTriang _ hT')).isZero_of_both_zeros hz
        (((hb _ (by lia)).of_iso s).eq_of_tgt _ _)
    have h₃ (i : ℤ) (hi : b ≤ i) : IsZero ((H i).obj Z) := by
      obtain rfl | hi := hi.eq_or_lt
      · have := h₁ b le_rfl
        have hz : (H b).map f' = 0 := (cancel_mono ((H b).map g)).1 <| by
          rw [← Functor.map_comp, zero_comp]
          exact (congrArg (H b).map (comp_distTriang_mor_zero₁₂ _ hT)).trans ((H b).map_zero _ _)
        exact IsZero.of_mono_eq_zero _ hz
      · obtain ⟨s⟩ := nonempty_homology_comp_shift hG Z (n := 1) (i := i - 1) (j := i) (by lia)
        exact (h₂ (i - 1) (by lia)).of_iso s.symm
    have h₄ (i : ℤ) (hi : i < b) : Nonempty ((H i).obj Z ≅ (H i).obj X) := by
      have := h₁ i hi.le
      have : Epi ((H i).map f') := ((H i).map_distinguished_exact _ hT).epi_f
        ((hY i hi.ne).eq_of_tgt _ _)
      have := isIso_of_mono_of_epi ((H i).map f')
      exact ⟨asIso ((H i).map f')⟩
    refine h _ hT (ih (b := b - 1) (fun i hi => ?_) (fun i hi => h₃ i (by lia)) (fun i => ?_)
      (by lia)) (hS Y N b ?_ e)
    · obtain hi' | hi' := lt_or_ge i b
      · exact (ha i hi).of_iso (h₄ i hi').some
      · exact h₃ i hi'
    · obtain hi' | hi' := lt_or_ge i b
      · exact S.prop_of_iso (h₄ i hi').some.symm (hX i)
      · exact S.prop_of_iso ((hb _ (lt_add_one b)).iso (h₃ i hi')) (hX (b + 1))
    · exact S.prop_of_iso (asIso ((homologyFunctor A b).map f) ≪≫
        (singleFunctorCompHomologyFunctorIso A b).app N) (hX b)

end DerivedCategory

end
