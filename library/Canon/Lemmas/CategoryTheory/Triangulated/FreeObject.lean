import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection

/-!
# Sums of copies of a generator

Let `O` be a compact object of a triangulated category with coproducts that detects zero objects and
has no maps of other degrees to itself. An object `X` that sees no maps of other degrees from `O` is
a coproduct of copies of `O` if the maps from `O` to `X` are free over the endomorphisms of `O`.

## Main result

* `CategoryTheory.Triangulated.nonempty_isColimit_cofan`
-/

universe w v u

namespace CategoryTheory.Triangulated

open Limits Pretriangulated CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] {O X : C} {J : Type w}

/-- A compact object without maps to the summands has no maps to their coproduct. -/
private theorem eq_zero_of_sigma {Y : J → C} (hO : factorsFiniteSums.{w} C O)
    (h : ∀ j, Subsingleton (O ⟶ Y j)) (f : O ⟶ ∐ Y) : f = 0 := by
  obtain ⟨s, hs⟩ := hO Y f
  rw [← hs, sigmaRestrict, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Category.assoc, Subsingleton.elim (f ≫ sigmaProj Y j) 0, zero_comp]

/-- Maps from a compact object to the coproduct of its copies. -/
private theorem bijective_comp_desc (hO : factorsFiniteSums.{w} C O) (u : J → (O ⟶ X))
    (hu : ∀ a : O ⟶ X, ∃! r : J →₀ End O, a = r.sum fun j s => s ≫ u j) :
    Function.Bijective fun f : O ⟶ ∐ fun _ : J => O => f ≫ Sigma.desc u := by
  refine ⟨(injective_iff_map_eq_zero (Preadditive.rightComp O (Sigma.desc u))).2 fun f hf => ?_,
    fun a => ?_⟩
  · obtain ⟨s, hs⟩ := hO _ f
    rw [sigmaRestrict, Preadditive.comp_sum] at hs
    have h : f ≫ Sigma.desc u = ∑ j ∈ s, (f ≫ sigmaProj _ j) ≫ u j := by
      conv_lhs => rw [← hs]
      simp [Preadditive.sum_comp]
    have hr : (Finsupp.indicator s fun j _ => f ≫ sigmaProj _ j : J →₀ End O) = 0 :=
      (hu 0).unique (by
        rw [Finsupp.sum_indicator_index _ fun _ _ => zero_comp]
        exact hf.symm.trans h) (by simp)
    rw [← hs]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h := DFunLike.congr_fun hr j
    rw [Finsupp.indicator_of_mem hj] at h
    rw [← Category.assoc, h]
    exact zero_comp
  · obtain ⟨r, rfl, -⟩ := hu a
    refine ⟨r.sum fun j s => s ≫ Sigma.ι (fun _ : J => O) j, ?_⟩
    simp [Finsupp.sum, Preadditive.sum_comp]

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Sums of copies of a generator.** -/
theorem nonempty_isColimit_cofan (hO : factorsFiniteSums.{w} C O)
    (hdet : ∀ Z : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    (h₀ : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ O))
    (hX : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ X)) (u : J → (O ⟶ X))
    (hu : ∀ a : O ⟶ X, ∃! r : J →₀ End O, a = r.sum fun j s => s ≫ u j) :
    Nonempty (IsColimit (Cofan.mk X u)) := by
  have : IsIso (Sigma.desc (Cofan.mk X u).inj) := by
    refine isIso_of_bijective_of_detects (fun n : ℤ => O⟦n⟧)
      (fun i n => ⟨i + n, ⟨(shiftFunctorAdd C i n).app O⟩⟩) hdet _ fun n => ?_
    by_cases hn : n = 0
    · subst hn
      let e := (shiftFunctorZero C ℤ).app O
      have h := bijective_comp_desc hO u hu
      refine ⟨fun f g hfg => (cancel_epi e.inv).1 (h.1 ?_), fun a => ?_⟩
      · exact (Category.assoc _ _ _).trans
          ((congrArg (e.inv ≫ ·) hfg).trans (Category.assoc _ _ _).symm)
      · obtain ⟨f, hf⟩ := h.2 (e.inv ≫ a)
        exact ⟨e.hom ≫ f, (Category.assoc _ _ _).trans
          ((congrArg (e.hom ≫ ·) hf).trans (e.hom_inv_id_assoc a))⟩
    · have h := eq_zero_of_sigma ((factorsFiniteSums.{w} C).le_shift n _ hO) fun _ : J => h₀ n hn
      exact ⟨fun f g _ => (h f).trans (h g).symm, fun a => ⟨0, (hX n hn).elim _ _⟩⟩
  exact ⟨Cofan.isColimitOfIsIsoSigmaDesc _⟩

end CategoryTheory.Triangulated
