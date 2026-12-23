/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.SplitExists

/-!
# Splittings with a colour that holds every colour of a slit

The sum of the colours of slits of a degree `a` is a colour of degree `a`, split by its own
projections.  Splittings of all colours can be chosen so that it keeps this one.

## Main results

* `FurtherProofs.HQFTComparison.exists_colourSplit_total`: the splittings.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open TensorCat.Grading.GCentre HQFT.StateSum CenterInduction

universe w w' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- **The sum of all colours of slits**: in every degree a colour with a splitting in which each
pair of labels occurs once and the maps are those of a direct sum. -/
theorem exists_colour_total (hγ : γ.IsGFusion k) (a : G) :
    ∃ (A : γ.GCentre) (D : ColourSplit R a A), γ.component a A.1 ∧
      (∀ hi lo : R.Label, hi.1 = a⁻¹ → lo.1 = 1 → ∃! l, D.hi l = hi ∧ D.lo l = lo) ∧
      (∀ l, D.q l ≫ D.p l = 𝟙 _) ∧ ∀ l l', l ≠ l' → D.q l ≫ D.p l' = 0 := by
  classical
  have := hγ.hasFiniteBiproducts
  have := hγ.isIdempotentComplete
  have := Grading.GCentre.hasFiniteBiproducts (γ := γ)
  let hi : Fin (R.n a⁻¹ * R.n 1) → R.Label := fun l => ⟨a⁻¹, (finProdFinEquiv.symm l).1⟩
  let lo : Fin (R.n a⁻¹ * R.n 1) → R.Label := fun l => ⟨1, (finProdFinEquiv.symm l).2⟩
  let Y : Fin (R.n a⁻¹ * R.n 1) → γ.GCentre := fun l =>
    induced (R.isRepresentative 1) (R.obj (lo l) ⊗ ((R.obj (hi l))ᘁ : C))
  have hY : ∀ l, γ.component a (Y l).1 := fun l =>
    Grading.GCentre.component_induced (R.isRepresentative 1) (by
      have h := γ.tensor_mem ((R.isRepresentative 1).mem (finProdFinEquiv.symm l).2)
        (γ.of_exactPairing_right (R.obj (hi l)) ((R.obj (hi l))ᘁ : C)
          ((R.isRepresentative a⁻¹).mem (finProdFinEquiv.symm l).1))
      rw [inv_inv, one_mul] at h
      exact h)
  refine ⟨⨁ Y, {
    ι := Fin (R.n a⁻¹ * R.n 1)
    hi := hi
    lo := lo
    deg_hi := fun _ => rfl
    deg_lo := fun _ => rfl
    p := fun l => biproduct.π Y l
    q := fun l => biproduct.ι Y l
    sum_p_q := biproduct.total
    p_q_p := fun l => (congrArg (biproduct.π Y l ≫ ·) (biproduct.ι_π_self Y l)).trans
      (Category.comp_id _)
    q_p_q := fun l => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ biproduct.ι Y l) (biproduct.ι_π_self Y l)).trans (Category.id_comp _)) },
    ?_, fun h e hh he => ?_, fun l => biproduct.ι_π_self Y l,
    fun l l' hl => biproduct.ι_π_ne Y hl⟩
  · exact (Grading.GCentre.grading γ).biproduct_mem a (biproduct.bicone Y)
      (biproduct.isBilimit Y) hY
  · obtain ⟨g, i⟩ := h
    obtain ⟨g', j⟩ := e
    obtain rfl : g = a⁻¹ := hh
    obtain rfl : g' = 1 := he
    refine ⟨finProdFinEquiv (i, j), ⟨by simp only [hi, Equiv.symm_apply_apply],
      by simp only [lo, Equiv.symm_apply_apply]⟩, fun l hl => ?_⟩
    obtain ⟨h₁, h₂⟩ := hl
    simp only [hi, lo, Sigma.mk.injEq, heq_eq_eq, true_and] at h₁ h₂
    rw [← h₁, ← h₂, Prod.mk.eta, Equiv.apply_symm_apply]

variable [IsAlgClosed k]

/-- **Splittings of all colours that keep the sums of all colours of slits**: there are colours
`A a` of degree `a` and splittings of every homogeneous colour, so that the splitting of `A a`
has every pair of labels once and the maps of a direct sum. -/
theorem exists_colourSplit_total (hγ : γ.IsGFusion k)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) :
    ∃ (A : G → γ.GCentre) (dec : ∀ (a : G) (B : γ.GCentre), γ.component a B.1 → ColourSplit R a B),
      (∀ a, γ.component a (A a).1) ∧ ∀ a (h : γ.component a (A a).1),
        (∀ hi lo : R.Label, hi.1 = a⁻¹ → lo.1 = 1 →
          ∃! l, (dec a (A a) h).hi l = hi ∧ (dec a (A a) h).lo l = lo) ∧
        (∀ l, (dec a (A a) h).q l ≫ (dec a (A a) h).p l = 𝟙 _) ∧
        ∀ l l', l ≠ l' → (dec a (A a) h).q l ≫ (dec a (A a) h).p l' = 0 := by
  classical
  choose A D hA hD using exists_colour_total R hγ
  refine ⟨A, fun a B hB => if h : B = A a then h ▸ D a
    else (nonempty_colourSplit R hγ hdim a B hB).some, hA, fun a h => ?_⟩
  beta_reduce
  rw [dif_pos rfl]
  exact hD a

end FurtherProofs.HQFTComparison

end
