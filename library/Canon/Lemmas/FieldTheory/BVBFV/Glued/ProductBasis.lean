/-
Berezinians of changes between bases made of bases of two factors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis

/-!
# Bases of a product made of bases of the factors

Two graded bases of the factors give one of the product, and between two such bases of the
product the absolute Berezinian is the product of those of the factors.

## Main results

* `BVBFV.exists_productBasis`: such bases exist.
* `BVBFV.abs_berezinian_of_productBasis`: their Berezinians.
-/

open Module Set

noncomputable section

namespace BVBFV

variable {V₁ V₂ : ℤ → Type} [∀ g, AddCommGroup (V₁ g)] [∀ g, Module ℝ (V₁ g)]
  [∀ g, AddCommGroup (V₂ g)] [∀ g, Module ℝ (V₂ g)]

/-- **Bases of the factors give a basis of the product** consisting of their members. -/
theorem exists_productBasis (e₁ : GradedBasis V₁) (e₂ : GradedBasis V₂) :
    ∃ e : GradedBasis fun g => V₁ g × V₂ g, ∀ g, range (e g) =
      range (fun i => ((e₁ g i, 0) : V₁ g × V₂ g)) ∪
        range (fun i => ((0, e₂ g i) : V₁ g × V₂ g)) := by
  have : ∀ g, FiniteDimensional ℝ (V₁ g) := fun g => Module.Finite.of_basis (e₁ g)
  have : ∀ g, FiniteDimensional ℝ (V₂ g) := fun g => Module.Finite.of_basis (e₂ g)
  refine ⟨fun g => ((e₁ g).prod (e₂ g)).reindex (finSumFinEquiv.trans
    (finCongr (Module.finrank_prod (R := ℝ) (M := V₁ g) (M' := V₂ g)).symm)), fun g => ?_⟩
  rw [Basis.range_reindex]
  ext v
  simp [Sum.exists, eq_comm]

/-- **The Berezinian between two such bases** is, up to sign, the product of the Berezinians in
the factors. -/
theorem abs_berezinian_of_productBasis (hfin₁ : {g | Nontrivial (V₁ g)}.Finite)
    (hfin₂ : {g | Nontrivial (V₂ g)}.Finite) {e₁ e₁' : GradedBasis V₁} {e₂ e₂' : GradedBasis V₂}
    {e e' : GradedBasis fun g => V₁ g × V₂ g}
    (he : ∀ g, range (e g) = range (fun i => ((e₁ g i, 0) : V₁ g × V₂ g)) ∪
      range (fun i => ((0, e₂ g i) : V₁ g × V₂ g)))
    (he' : ∀ g, range (e' g) = range (fun i => ((e₁' g i, 0) : V₁ g × V₂ g)) ∪
      range (fun i => ((0, e₂' g i) : V₁ g × V₂ g))) :
    |berezinian e e'| = |berezinian e₁ e₁'| * |berezinian e₂ e₂'| := by
  have hdet : ∀ g, |(e g).det (e' g)| =
      |(e₁ g).det (e₁' g)| * |(e₂ g).det (e₂' g)| := fun g => by
    have : FiniteDimensional ℝ (V₁ g) := Module.Finite.of_basis (e₁ g)
    have : FiniteDimensional ℝ (V₂ g) := Module.Finite.of_basis (e₂ g)
    set f₁ := ((e₁ g).equiv (e₁' g) (Equiv.refl _)) with hf₁
    set f₂ := ((e₂ g).equiv (e₂' g) (Equiv.refl _)) with hf₂
    rw [abs_det_eq_of_mem_range (e g) (e' g) (f₁.toLinearMap.prodMap f₂.toLinearMap)
        (f₁.injective.prodMap f₂.injective) fun i => ?_,
      abs_det_eq_of_mem_range (e₁ g) (e₁' g) f₁.toLinearMap f₁.injective fun i => ⟨i, by simp [hf₁]⟩,
      abs_det_eq_of_mem_range (e₂ g) (e₂' g) f₂.toLinearMap f₂.injective fun i => ⟨i, by simp [hf₂]⟩,
      LinearMap.det_prodMap, abs_mul]
    rw [he']
    rcases (he g).subset ⟨i, rfl⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j, by rw [← hj]; simp [hf₁]⟩
    · exact Or.inr ⟨j, by rw [← hj]; simp [hf₂]⟩
  have hs₁ : ∀ g, Nontrivial (V₁ g) → g ∈ hfin₁.toFinset ∪ hfin₂.toFinset := fun g h =>
    Finset.mem_union_left _ (hfin₁.mem_toFinset.2 h)
  have hs₂ : ∀ g, Nontrivial (V₂ g) → g ∈ hfin₁.toFinset ∪ hfin₂.toFinset := fun g h =>
    Finset.mem_union_right _ (hfin₂.mem_toFinset.2 h)
  have hs : ∀ g, Nontrivial (V₁ g × V₂ g) → g ∈ hfin₁.toFinset ∪ hfin₂.toFinset := fun g h => by
    by_contra hg
    have : Subsingleton (V₁ g) := not_nontrivial_iff_subsingleton.1 fun h' => hg (hs₁ g h')
    have : Subsingleton (V₂ g) := not_nontrivial_iff_subsingleton.1 fun h' => hg (hs₂ g h')
    exact not_nontrivial (V₁ g × V₂ g) h
  rw [berezinian_eq_prod e e' hs, berezinian_eq_prod e₁ e₁' hs₁, berezinian_eq_prod e₂ e₂' hs₂]
  simp only [Finset.abs_prod, abs_zpow, ← Finset.prod_mul_distrib, hdet, mul_zpow]

end BVBFV
