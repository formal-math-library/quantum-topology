/-
Counts refined by labels that add up in convolutions.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.CompositionLaw
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Counts refined by labels

Counts of triangles refined by `Spin^c` structures are counts with values in the algebra of a
monoid of labels, the labels of discs being zero.  The coefficient of a label passes through the
convolution with unlabelled differentials, and through that of two refined counts it is one
convolution when only one pair of labels has that sum.  So the composition law holds for each
label: on homology one composite and the refined map of the third triple add up to zero.

## Main definitions

* `FloerAnalysis.FlavourLevels.labelCoeff`: the coefficients of one label.
* `FloerAnalysis.FlavourLevels.constLabel`: unlabelled coefficients, at the label zero.

## Main results

* `FloerAnalysis.FlavourLevels.labelCoeff_convolve`: one pair of labels.
* `FloerAnalysis.FlavourLevels.labelCoeff_contract`: contraction with an unlabelled chain.
* `FloerAnalysis.FlavourLevels.levelMap_labelCoeff_comp_mem_range`: the law for each label.
-/

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {Γ : Type*} [AddCommMonoid Γ] {A P V G G' G'' : Type*}

/-- The coefficients of the label `τ`. -/
def labelCoeff (τ : Γ) (f : G → G' → ℤ → AddMonoidAlgebra R Γ) (x : G) (y : G') (n : ℤ) : R :=
  (f x y n).coeff τ

/-- Unlabelled coefficients, at the label zero. -/
def constLabel (c : G → G' → ℤ → R) (x : G) (y : G') (n : ℤ) : AddMonoidAlgebra R Γ :=
  AddMonoidAlgebra.single 0 (c x y n)

/-- The coefficients of a label of counts with finite support have finite support. -/
theorem HasFiniteSupport.labelCoeff {f : G → G' → ℤ → AddMonoidAlgebra R Γ}
    (hf : HasFiniteSupport f) (τ : Γ) : HasFiniteSupport (FlavourLevels.labelCoeff τ f) where
  neg x y n hn := by simp [FlavourLevels.labelCoeff, hf.neg x y n hn]
  finite x y := (hf.finite x y).subset fun n hn h0 => hn (by simp [FlavourLevels.labelCoeff, h0])

/-- The coefficient of a label of a convolution is the sum of those of the terms. -/
theorem labelCoeff_convolve_apply [Fintype G'] (τ : Γ) (f : G → G' → ℤ → AddMonoidAlgebra R Γ)
    (g : G' → G'' → ℤ → AddMonoidAlgebra R Γ) (x : G) (z : G'') (n : ℤ) :
    labelCoeff τ (convolve f g) x z n =
      ∑ y, ∑ k ∈ Finset.Icc 0 n, (f x y k * g y z (n - k)).coeff τ := by
  simp only [labelCoeff, convolve, finsum_eq_sum_of_fintype]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

/-- An unlabelled factor on the left. -/
theorem labelCoeff_convolve_constLabel_left [Finite G'] (τ : Γ) (c : G → G' → ℤ → R)
    (g : G' → G'' → ℤ → AddMonoidAlgebra R Γ) :
    labelCoeff τ (convolve (constLabel c) g) = convolve c (labelCoeff τ g) := by
  have := Fintype.ofFinite G'
  refine funext₃ fun x z n => ?_
  rw [labelCoeff_convolve_apply]
  simp only [convolve, finsum_eq_sum_of_fintype, constLabel, labelCoeff,
    AddMonoidAlgebra.coeff_single_zero_mul]

/-- An unlabelled factor on the right. -/
theorem labelCoeff_convolve_constLabel_right [Finite G'] (τ : Γ)
    (f : G → G' → ℤ → AddMonoidAlgebra R Γ) (c : G' → G'' → ℤ → R) :
    labelCoeff τ (convolve f (constLabel c)) = convolve (labelCoeff τ f) c := by
  have := Fintype.ofFinite G'
  refine funext₃ fun x z n => ?_
  rw [labelCoeff_convolve_apply]
  simp only [convolve, finsum_eq_sum_of_fintype, constLabel, labelCoeff,
    AddMonoidAlgebra.coeff_mul_single_zero]

/-- **One pair of labels**: if only `σ + σ'` gives `τ` among the labels that occur, the
coefficient of `τ` in a convolution is the convolution of those of `σ` and `σ'`. -/
theorem labelCoeff_convolve [Finite G'] {τ σ σ' : Γ} (hτ : σ + σ' = τ)
    {f : G → G' → ℤ → AddMonoidAlgebra R Γ} {g : G' → G'' → ℤ → AddMonoidAlgebra R Γ}
    (huniq : ∀ x y z k m a b, (f x y k).coeff a ≠ 0 → (g y z m).coeff b ≠ 0 → a + b = τ →
      a = σ ∧ b = σ') :
    labelCoeff τ (convolve f g) = convolve (labelCoeff σ f) (labelCoeff σ' g) := by
  classical
  have := Fintype.ofFinite G'
  refine funext₃ fun x z n => ?_
  rw [labelCoeff_convolve_apply]
  simp only [convolve, finsum_eq_sum_of_fintype, labelCoeff]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single σ]
  · rw [Finsupp.sum, Finset.sum_eq_single σ']
    · rw [if_pos hτ]
    · exact fun b hb hne => by
        by_cases ha : (f x y k).coeff σ = 0
        · simp [ha]
        · exact if_neg fun e =>
            hne (huniq x y z k _ σ b ha (Finsupp.mem_support_iff.1 hb) e).2
    · intro hn
      simp [Finsupp.notMem_support_iff.1 hn]
  · refine fun a ha hne => Finset.sum_eq_zero fun b hb => if_neg fun e => hne ?_
    exact (huniq x y z k _ a b (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) e).1
  · intro hn
    simp [Finsupp.notMem_support_iff.1 hn]

/-- **The contraction with an unlabelled chain**, such as the top generator, is label by label. -/
theorem labelCoeff_contract {B : Type*} (τ : Γ) (N : A → B → V → ℤ → AddMonoidAlgebra R Γ)
    (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) :
    labelCoeff τ (contract N (θ.mapRange (AddMonoidAlgebra.single 0)
        (AddMonoidAlgebra.single_zero 0))) =
      contract (fun x y v n => (N x y v n).coeff τ) θ := by
  refine funext₃ fun x v n => ?_
  simp only [labelCoeff, contract]
  rw [Finsupp.sum_mapRange_index fun _ => zero_mul _, Finsupp.sum, Finsupp.sum,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single_zero_mul]

/-- **The composition law for each label.**  From the identity of refined coefficients, for a
cycle the composite of the maps of `σ` and `σ'` and the map of `τ` add up to a boundary. -/
theorem levelMap_labelCoeff_comp_mem_range [Finite A] [Finite P] [Finite V] (f : Flavour)
    {F : A → P → ℤ → AddMonoidAlgebra R Γ} {F' : P → V → ℤ → AddMonoidAlgebra R Γ}
    {F'' K W : A → V → ℤ → AddMonoidAlgebra R Γ} {cA : A → A → ℤ → R} {cV : V → V → ℤ → R}
    (hF : HasFiniteSupport F) (hF' : HasFiniteSupport F') (hF'' : HasFiniteSupport F'')
    (hK : HasFiniteSupport K) (hW : HasFiniteSupport W) (hA : HasFiniteSupport cA)
    (hV : HasFiniteSupport cV)
    (hident : convolve F F' + F'' + convolve W (constLabel cV) =
      convolve (constLabel cA) K + convolve K (constLabel cV) + convolve (constLabel cA) W)
    {τ σ σ' : Γ} (hτ : σ + σ' = τ)
    (huniq : ∀ x y z k m a b, (F x y k).coeff a ≠ 0 → (F' y z m).coeff b ≠ 0 → a + b = τ →
      a = σ ∧ b = σ')
    {v : A × f.levels →₀ R} (hv : levelDifferential cA f.levels v = 0) :
    levelMap (labelCoeff σ' F') f.levels (levelMap (labelCoeff σ F) f.levels v) +
        levelMap (labelCoeff τ F'') f.levels v ∈
      LinearMap.range (levelDifferential cV f.levels) := by
  have hlin : ∀ a b : A → V → ℤ → AddMonoidAlgebra R Γ,
      labelCoeff τ (a + b) = labelCoeff τ a + labelCoeff τ b := fun a b =>
    funext₃ fun x y n => by simp [labelCoeff]
  have e := congrArg (fun a => levelMap (labelCoeff τ a) f.levels v) hident
  have hσ := hF.labelCoeff σ
  have hσ' := hF'.labelCoeff σ'
  have hτ'' := hF''.labelCoeff τ
  have hk := hK.labelCoeff τ
  have hw := hW.labelCoeff τ
  simp only [hlin, labelCoeff_convolve hτ huniq, labelCoeff_convolve_constLabel_left,
    labelCoeff_convolve_constLabel_right] at e
  rw [levelMap_add (((hσ.convolve hσ').add hτ'').isSummable _) ((hw.convolve hV).isSummable _),
    levelMap_add ((hσ.convolve hσ').isSummable _) (hτ''.isSummable _),
    levelMap_add (((hA.convolve hk).add (hk.convolve hV)).isSummable _)
      ((hA.convolve hw).isSummable _),
    levelMap_add ((hA.convolve hk).isSummable _) ((hk.convolve hV).isSummable _),
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    ← levelMap_levelMap hA hk f, ← levelMap_levelMap hA hw f, ← levelMap_levelMap hσ hσ' f,
    ← levelMap_levelMap hk hV f, ← levelMap_levelMap hw hV f,
    show levelMap cA f.levels v = 0 from hv, map_zero, zero_add, map_zero, add_zero] at e
  refine ⟨levelMap (labelCoeff τ K) f.levels v - levelMap (labelCoeff τ W) f.levels v, ?_⟩
  rw [map_sub, sub_eq_iff_eq_add]
  exact e.symm

end FloerAnalysis.FlavourLevels

end
