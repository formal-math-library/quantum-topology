import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.InfinityCat.TerminalColimit

/-!
# Cocones on a shape that contracts to a vertex

A simplicial set `W` with a contraction to a vertex `t` has the constant map at `t` as a final part,
so that a diagram `F` on `W` has the value `F t` as colimit, and this cocone is initial among the
cocones under `F`.  Hence restriction of cocones along a map `j : K ⟶ W` is an equivalence exactly
when the restriction of that cocone to `K` is a colimit cocone.  For the cone on `K` this is the
description of colimit cocones by slices (Lurie, *Higher topos theory*, Definition 1.2.13.4 and
Proposition 4.2.1.5).

## Main results

* `ComparisonTheorems.CompositeAlgebra.isColimitCocone_contraction`
* `ComparisonTheorems.CompositeAlgebra.isEquivalence_restrict_iff_of_contraction`
* `ComparisonTheorems.CompositeAlgebra.isEquivalence_restrict_iff_of_isPushout`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

variable {K W D : SSet.{u}} [Quasicategory D] {t : W _⦋0⦌} {c : W ⊗ Δ[1] ⟶ W}

/-- A contraction to a vertex, followed by a diagram, is a colimit cocone. -/
theorem isColimitCocone_contraction (h₀ : ι₀ ≫ c = 𝟙 W) (h₁ : ι₁ ≫ c = const t)
    (ht : (const t : Δ[0] ⟶ W) ▷ Δ[1] ≫ c = const t) (F : W ⟶ D) :
    IsColimitCocone (c ≫ F) (F.app _ t) := by
  have hc : IsCofinal (const t : Δ[0] ⟶ W) :=
    isCofinal_of_retraction _ (stdSimplex.isTerminalObj₀.from W)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) c h₀ (by rw [h₁, comp_const]) (by rw [ht, comp_const])
  refine (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal hc
    (by rw [← Category.assoc, h₁, const_comp])).1 ?_
  rw [← Category.assoc, ht, const_comp]
  exact isColimitCocone_const_of_isTerminal stdSimplex.isTerminalObj₀ _

/-- **Colimit cocones by slices.**  Let `W` contract to the vertex `t` and let `F` be a diagram on
`W`.  Restriction of the cocones under `F` along `j : K ⟶ W` is an equivalence if and only if the
legs of the contraction at `K` form a colimit cocone. -/
theorem isEquivalence_restrict_iff_of_contraction (h₀ : ι₀ ≫ c = 𝟙 W) (h₁ : ι₁ ≫ c = const t)
    (ht : (const t : Δ[0] ⟶ W) ▷ Δ[1] ≫ c = const t) (j : K ⟶ W) (F : W ⟶ D) :
    IsEquivalence (altSlice.restrict j F) ↔ IsColimitCocone (j ▷ Δ[1] ≫ c ≫ F) (F.app _ t) := by
  have e₀ : ι₀ ≫ c ≫ F = F := by rw [← Category.assoc, h₀, Category.id_comp]
  have e₁ : ι₁ ≫ c ≫ F = const (F.app _ t) := by rw [← Category.assoc, h₁, const_comp]
  have e₀' : ι₀ ≫ j ▷ Δ[1] ≫ c ≫ F = j ≫ F := by rw [ι₀_comp_assoc, e₀]
  have e₁' : ι₁ ≫ j ▷ Δ[1] ≫ c ≫ F = const (F.app _ t) := by rw [ι₁_comp_assoc, e₁, comp_const]
  have hb := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := F) _ _ e₀ e₁).1
    (isColimitCocone_contraction h₀ h₁ ht F)
  have key : altSlice.coconeVertexOf (j ▷ Δ[1] ≫ c ≫ F) (F.app _ t) e₀' e₁' =
      (altSlice.restrict j F).app _ (altSlice.coconeVertexOf (c ≫ F) (F.app _ t) e₀ e₁) :=
    Subtype.ext (Prod.ext (by
      change fst K Δ[0] ▷ Δ[1] ≫ j ▷ Δ[1] ≫ c ≫ F = (j ▷ _) ▷ Δ[1] ≫ fst W Δ[0] ▷ Δ[1] ≫ c ≫ F
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]) rfl)
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := j ≫ F) _ _ e₀' e₁', key]
  exact ⟨fun h => h.isStronglyInitial_app hb, leftFibrations.isEquivalence_of_isStronglyInitial
    (altSlice.leftFibrations_forget F) (altSlice.leftFibrations_forget (j ≫ F)) _
    (altSlice.restrict_forget j F) hb⟩

/-- **Colimit cocones by slices of the cone.**  Let `W` be the cone on `K`, with cone point `r`.
Restriction of the cocones under a diagram on `W` to the base is an equivalence if and only if the
diagram is a colimit cocone. -/
theorem isEquivalence_restrict_iff_of_isPushout {q : K ⊗ Δ[1] ⟶ W} {r : Δ[0] ⟶ W}
    (sq : IsPushout ι₁ (stdSimplex.isTerminalObj₀.from K) q r) (F : W ⟶ D) :
    IsEquivalence (altSlice.restrict (ι₀ ≫ q) F) ↔
      IsColimitCocone (q ≫ F) (F.app _ (r.app _ (stdSimplex.obj₀Equiv.symm 0))) := by
  let t : W _⦋0⦌ := r.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hr : r = const t := by
    rw [← const_comp, stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 Δ[0]), Category.id_comp]
  let m : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (snd K Δ[1] ▷ Δ[1] ≫ supSquare)
  have m₀ : ι₀ ≫ m = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (by simp [m]) (by
    rw [Category.assoc, lift_snd, ι₀_comp_assoc, ι₀_supSquare, Category.comp_id, Category.id_comp])
  have m₁ : ι₁ ≫ m = fst _ _ ≫ ι₁ := CartesianMonoidalCategory.hom_ext _ _ (by simp [m]) (by
    rw [Category.assoc, lift_snd, ι₁_comp_assoc, ι₁_supSquare, Category.assoc, ι₁_snd, comp_const,
      comp_const])
  have m₂ : ι₀ ▷ Δ[1] ≫ m = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (by simp [m])
    (lift_zero_const_supSquare (snd K Δ[1]))
  have m₃ : ι₁ ▷ Δ[1] ≫ m = fst _ _ ≫ ι₁ := CartesianMonoidalCategory.hom_ext _ _ (by simp [m])
    (lift_one_const_supSquare (snd K Δ[1]))
  have hq : ι₁ ≫ q = const t := by rw [sq.w, hr, comp_const]
  obtain ⟨c, hc, hc'⟩ := (sq.map (tensorRight Δ[1])).exists_desc (m ≫ q) (const t) (by
    change ι₁ ▷ Δ[1] ≫ m ≫ q = _
    rw [reassoc_of% m₃, hq, comp_const, comp_const])
  change q ▷ Δ[1] ≫ c = m ≫ q at hc
  change r ▷ Δ[1] ≫ c = const t at hc'
  have h₀ : ι₀ ≫ c = 𝟙 W := by
    refine sq.hom_ext ?_ ?_
    · rw [← ι₀_comp_assoc, hc, reassoc_of% m₀, Category.comp_id]
    · rw [← ι₀_comp_assoc, hc', comp_const, Category.comp_id, hr]
  have h₁ : ι₁ ≫ c = const t := by
    refine sq.hom_ext ?_ ?_
    · rw [← ι₁_comp_assoc, hc, reassoc_of% m₁, hq, comp_const, comp_const]
    · rw [← ι₁_comp_assoc, hc', comp_const, comp_const]
  have h := isEquivalence_restrict_iff_of_contraction h₀ h₁ (hr ▸ hc') (ι₀ ≫ q) F
  rwa [comp_whiskerRight_assoc, reassoc_of% hc, reassoc_of% m₂] at h

end ComparisonTheorems.CompositeAlgebra
