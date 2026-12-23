import Canon.Lemmas.Algebra.SimplicialModules.DifferentialGroup
import Canon.Lemmas.Algebra.SimplicialModules.Total
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Order.WellFounded

/-!
# K-flat modules with a differential

Tensoring with a module that has a basis by generators of decreasing rank keeps differential
modules exact.

## Main results

* `SimplicialDifferential.isKFlat_of_basis`: a module with a filtered basis is K-flat.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace SimplicialDifferential

variable {R : Type u} [CommRing R]

variable {C M : ModuleCat.{u} R}

/-- The differential of a tensor product on a pure tensor. -/
theorem tensorDifferential_tmul (d ε : C ⟶ C) (t : M ⟶ M) (c : C) (x : M) :
    (d ▷ M + ε ⊗ₘ t : C ⊗ M ⟶ C ⊗ M) (c ⊗ₜ[R] x) = d c ⊗ₜ[R] x + ε c ⊗ₜ[R] t x :=
  rfl

/-- A tensor product differential has square zero. -/
theorem tensorDifferential_comp_self (d ε : C ⟶ C) (t : M ⟶ M) (hd : d ≫ d = 0)
    (hεd : ε ≫ d = -(d ≫ ε)) (ht : ∀ x, t (t x) = 0) (z : (C ⊗ M : ModuleCat.{u} R)) :
    (d ▷ M + ε ⊗ₘ t : C ⊗ M ⟶ C ⊗ M) ((d ▷ M + ε ⊗ₘ t : C ⊗ M ⟶ C ⊗ M) z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
  | add x y hx hy =>
    exact ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
  | tmul c x =>
    have h₁ : d (d c) = 0 := ConcreteCategory.congr_hom hd c
    have h₂ : d (ε c) = -ε (d c) := ConcreteCategory.congr_hom hεd c
    refine ((congrArg _ (tensorDifferential_tmul d ε t c x)).trans (map_add _ _ _)).trans ?_
    rw [tensorDifferential_tmul, tensorDifferential_tmul, h₁, h₂, ht]
    simp [TensorProduct.neg_tmul]

/-- A module with a basis by generators whose differentials have lower rank is K-flat. -/
theorem isKFlat_of_basis (d ε : C ⟶ C) {ι : Type u} (b : Module.Basis ι R C) {L : Type*}
    [LinearOrder L] [WellFoundedLT L] (rank : ι → L) (hd₂ : d ≫ d = 0)
    (hεd : ε ≫ d = -(d ≫ ε))
    (hd : ∀ i, d (b i) ∈ Submodule.span R (b '' {j | rank j < rank i}))
    (hε : ∀ i, ε (b i) = b i ∨ ε (b i) = -b i) : IsKFlat d ε := by
  classical
  intro M t ht
  let D : (C ⊗[R] M) →ₗ[R] (C ⊗[R] M) := (d ▷ M + ε ⊗ₘ t : C ⊗ M ⟶ C ⊗ M).hom
  have hD2 : ∀ z, D (D z) = 0 := tensorDifferential_comp_self d ε t hd₂ hεd ht.apply_apply_eq_zero
  let φ : (C ⊗[R] M) ≃ₗ[R] (ι →₀ M) := TensorProduct.equivFinsuppOfBasisLeft b
  have hrepr : ∀ i j, ¬ rank i < rank j → b.repr (d (b j)) i = 0 := fun i j hij => by
    by_contra hne
    exact hij (b.repr_support_subset_of_mem_span _ (hd j) (Finsupp.mem_support_iff.2 hne))
  have hsign : ∀ i, ∃ s : R, s * s = 1 ∧ ε (b i) = s • b i := fun i => by
    rcases hε i with h | h
    · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
    · exact ⟨-1, by simp, by rw [h, neg_one_smul]⟩
  choose s hs hεb using hsign
  have hφ : ∀ (f : ι →₀ M) i, φ (D (φ.symm f)) i =
      f.sum (fun j v => b.repr (d (b j)) i • v) + s i • t (f i) := by
    intro f i
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, map_add, map_add, Finsupp.add_apply, hf, hg, Finsupp.sum_add_index'
        (fun j => smul_zero _) (fun j v w => smul_add _ v w), Finsupp.add_apply, map_add,
        smul_add]
      abel
    | single j v =>
      have h : φ.symm (Finsupp.single j v) = b j ⊗ₜ[R] v :=
        TensorProduct.equivFinsuppOfBasisLeft_symm_apply b _ |>.trans (by simp)
      rw [h, show D (b j ⊗ₜ[R] v) = d (b j) ⊗ₜ[R] v + ε (b j) ⊗ₜ[R] t v from rfl, map_add,
        Finsupp.add_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Finsupp.sum_single_index
        (by simp), hεb]
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [Finsupp.single_eq_of_ne hne.symm]
  refine exact_of_forall_cycle D.toAddMonoidHom hD2 fun z hz => ?_
  suffices key : ∀ (l : L) (z : C ⊗[R] M), D z = 0 → (∀ i, φ z i ≠ 0 → rank i ≤ l) →
      ∃ y, D y = z by
    rcases (φ z).support.eq_empty_or_nonempty with he | hne
    · exact ⟨0, by rw [φ.map_eq_zero_iff.1 (Finsupp.support_eq_empty.1 he), map_zero]⟩
    · exact key (((φ z).support.image rank).max' (hne.image rank)) z hz fun i hi =>
        Finset.le_max' _ _ (Finset.mem_image_of_mem rank (Finsupp.mem_support_iff.2 hi))
  intro l
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  intro z hz hl
  have htop : ∀ i, rank i = l → s i • t (φ z i) = 0 := fun i hi => by
    have h := hφ (φ z) i
    rw [φ.symm_apply_apply, hz, map_zero, Finsupp.zero_apply] at h
    rw [Finsupp.sum, Finset.sum_eq_zero fun j hj => by
      rw [hrepr i j (by rw [hi]; exact not_lt.2 (hl j (Finsupp.mem_support_iff.1 hj))), zero_smul],
      zero_add] at h
    exact h.symm
  have hw : ∀ i, ∃ w, rank i = l → t w = φ z i := fun i => by
    by_cases hi : rank i = l
    · obtain ⟨w, hw⟩ := (ht (φ z i)).1 (by
        have := congrArg (s i • ·) (htop i hi)
        simpa [smul_smul, hs i] using this)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose w hw using hw
  let U := (φ z).support.filter fun i => rank i = l
  let g : ι →₀ M := ∑ i ∈ U, Finsupp.single i (s i • w i)
  have hg : ∀ i, g i = if i ∈ U then s i • w i else 0 := fun i => by
    simp [g, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hgl : ∀ j, g j ≠ 0 → rank j = l := fun j hj => by
    rw [hg] at hj
    by_contra hne
    exact hj (if_neg fun hU : j ∈ U => hne (Finset.mem_filter.1 hU).2)
  have hz' : ∀ i, ¬ rank i < l → φ (z - D (φ.symm g)) i = 0 := fun i hi => by
    rw [map_sub, Finsupp.sub_apply, hφ, Finsupp.sum, Finset.sum_eq_zero fun j hj => by
      rw [hrepr i j (by rw [hgl j (Finsupp.mem_support_iff.1 hj)]; exact hi), zero_smul],
      zero_add, hg]
    split_ifs with hU
    · rw [map_smul, smul_smul, hs, one_smul, hw i (Finset.mem_filter.1 hU).2, sub_self]
    · rw [map_zero, smul_zero, sub_zero]
      by_contra hne
      exact hU (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne,
        le_antisymm (hl i hne) (not_lt.1 hi)⟩)
  have hlt : ∀ i, φ (z - D (φ.symm g)) i ≠ 0 → rank i < l :=
    fun i hi => by_contra fun h => hi (hz' i h)
  have hDz' : D (z - D (φ.symm g)) = 0 := by rw [map_sub, hz, hD2, sub_zero]
  rcases (φ (z - D (φ.symm g))).support.eq_empty_or_nonempty with he | hne
  · exact ⟨φ.symm g, (sub_eq_zero.1 (φ.map_eq_zero_iff.1 (Finsupp.support_eq_empty.1 he))).symm⟩
  · have hne' := hne.image rank
    obtain ⟨y, hy⟩ := ih _ (by
      obtain ⟨i, hi, hmax⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne')
      exact hmax ▸ hlt i (Finsupp.mem_support_iff.1 hi)) _ hDz' fun i hi =>
        Finset.le_max' _ _ (Finset.mem_image_of_mem rank (Finsupp.mem_support_iff.2 hi))
    exact ⟨φ.symm g + y, by rw [map_add, hy, add_sub_cancel]⟩

end SimplicialDifferential
