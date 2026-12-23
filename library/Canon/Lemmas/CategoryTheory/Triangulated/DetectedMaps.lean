import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Maps from connective to coconnective objects are detected by homology

If homological functors detect a t-structure, a map from a connective to a coconnective object is
zero as soon as they all kill it: its source is then exhausted, on degree zero, by a connective
object over the fibre, and the remainder is connected.

## Main results

* `CategoryTheory.Triangulated.eq_zero_of_forall_map_eq_zero`.
-/

namespace CategoryTheory.Triangulated

open Limits Pretriangulated

variable {C A : Type*} [Category* C] [Category* A] [Abelian A] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {β : Type*} (h : β → C ⥤ A) [∀ b, (h b).IsHomological] (t : TStructure C)

/-- A map from a connective to a coconnective object that detecting functors kill is zero. -/
theorem eq_zero_of_forall_map_eq_zero
    (hle : ∀ Y, t.le 0 Y ↔ ∀ b (n : ℤ), 0 < n → IsZero ((h b).obj (Y⟦n⟧)))
    (hge : ∀ Y, t.ge 0 Y ↔ ∀ b (n : ℤ), n < 0 → IsZero ((h b).obj (Y⟦n⟧)))
    {X Y : C} (hX : t.le 0 X) (hY : t.ge 0 Y) (f : X ⟶ Y) (hf : ∀ b, (h b).map f = 0) :
    f = 0 := by
  obtain ⟨F, u, c, hT⟩ := distinguished_cocone_triangle₁ f
  obtain ⟨P, Q, hP, hQ, a, q, δ, hT'⟩ := t.exists_triangle_zero_one F
  obtain ⟨K, w, e, hT''⟩ := distinguished_cocone_triangle (a ≫ u)
  have hQ₀ : ∀ b, IsZero ((h b).obj Q) := fun b => by
    have := (hge (Q⟦(1 : ℤ)⟧)).1 (t.ge_shift 1 1 0 (add_zero 1) Q hQ) b (-1) (by omega)
    exact this.of_iso ((h b).mapIso ((shiftEquiv C (1 : ℤ)).unitIso.app Q))
  have hu : ∀ b, Epi ((h b).map (a ≫ u)) := fun b => by
    have h₁ : Epi ((h b).map a) :=
      ((h b).map_distinguished_exact _ hT').epi_f ((hQ₀ b).eq_of_tgt _ _)
    have h₂ : Epi ((h b).map u) := ((h b).map_distinguished_exact _ hT).epi_f (hf b)
    rw [Functor.map_comp]
    exact @epi_comp _ _ _ _ _ _ h₁ _ h₂
  have hK : t.le 0 (K⟦(-1 : ℤ)⟧) := (hle _).2 fun b n hn => by
    refine IsZero.of_iso ?_
      ((h b).mapIso ((shiftFunctorAdd' C (-1 : ℤ) n (n - 1) (by omega)).app K).symm)
    have hT₂ := Triangle.shift_distinguished _ (rot_of_distTriang _ hT'') (n - 1)
    refine ((h b).map_distinguished_exact _ hT₂).isZero_of_both_zeros ?_ ?_
    · rcases (show 0 ≤ n - 1 by omega).eq_or_lt with h0 | h0
      · have hw : (h b).map w = 0 := by
          have := hu b
          rw [← cancel_epi ((h b).map (a ≫ u)), ← Functor.map_comp,
            show (a ≫ u) ≫ w = 0 from comp_distTriang_mor_zero₁₂ _ hT'', comp_zero,
            Functor.map_zero]
        have : (shiftFunctor C (n - 1)).map w = (shiftFunctorZero' C (n - 1) h0.symm).hom.app X ≫
            w ≫ (shiftFunctorZero' C (n - 1) h0.symm).inv.app K := by
          rw [← reassoc_of% ((shiftFunctorZero' C (n - 1) h0.symm).hom.naturality w)]
          simp
        change (h b).map (_ • (shiftFunctor C (n - 1)).map w) = 0
        have hz : (h b).map ((shiftFunctor C (n - 1)).map w) = 0 := by
          rw [this]
          simp [hw]
        have hs : (n - 1).negOnePow • (shiftFunctor C (n - 1)).map w =
            (shiftFunctor C (n - 1)).map w := by rw [← h0, Int.negOnePow_zero, one_smul]
        exact (congrArg (h b).map hs).trans hz
      · exact ((hle X).1 hX b _ h0).eq_of_src _ _
    · have hP₁ : IsZero ((h b).obj (P⟦(1 : ℤ)⟧⟦n - 1⟧)) :=
        ((hle P).1 hP b n (by omega)).of_iso ((h b).mapIso
          ((shiftFunctorAdd' C 1 (n - 1) n (by omega)).app P).symm)
      exact hP₁.eq_of_tgt _ _
  have hzero : (a ≫ u) ≫ f = 0 := by
    rw [Category.assoc, show u ≫ f = 0 from comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
  obtain ⟨f', rfl⟩ := Triangle.yoneda_exact₂ _ hT'' f hzero
  have : t.IsLE (K⟦(-1 : ℤ)⟧) 0 := ⟨hK⟩
  rw [t.zero_of_isLE_of_isGE f' (-1) 0 (by omega) (t.isLE_of_shift K (-1) (-1) 0) ⟨hY⟩]
  exact comp_zero

end CategoryTheory.Triangulated
