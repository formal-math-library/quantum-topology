/-
Odd invariant pieces of an endomorphism of square zero give homology.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parity of homology

An endomorphism of square zero of a space of dimension `n` has image of dimension at most `n / 2`.
So if its matrix has no entry across the edge of two disjoint sets of an odd number of basis
vectors, each of them gives a class of homology.

## Main results

* `FarFloer.two_mul_finrank_map_le`: the bound on the image.
* `FarFloer.two_le_finrank_cyclesModBoundaries`: two odd pieces.
-/

open Module

noncomputable section

namespace FarFloer

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The image of an invariant subspace has at most half its dimension. -/
theorem two_mul_finrank_map_le (δ : V →ₗ[K] V) (hd : ∀ v, δ (δ v) = 0) {W : Submodule K V}
    (hW : W.map δ ≤ W) : 2 * finrank K (W.map δ) ≤ finrank K W := by
  have h₁ := (δ.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h₁
  have h₂ : (W.map δ).submoduleOf W ≤ LinearMap.ker (δ.domRestrict W) := fun v ⟨w, _, hw⟩ =>
    LinearMap.mem_ker.2 ((congrArg δ hw).symm.trans (hd w))
  have h₃ := Submodule.finrank_mono h₂
  rw [(Submodule.submoduleOfEquivOfLe hW).finrank_eq] at h₃
  omega

/-- The homology loses twice the dimension of the image. -/
theorem finrank_cyclesModBoundaries_add (δ : V →ₗ[K] V) (hd : ∀ v, δ (δ v) = 0) :
    finrank K (CyclesModBoundaries δ) + 2 * finrank K (LinearMap.range δ) = finrank K V := by
  have hsub : LinearMap.range δ ≤ LinearMap.ker δ := by
    rintro _ ⟨w, rfl⟩
    exact LinearMap.mem_ker.2 (hd w)
  have h₁ := δ.finrank_range_add_finrank_ker
  have h₂ := (Submodule.submoduleOfEquivOfLe hsub).finrank_eq
  have h₃ : finrank K (CyclesModBoundaries δ) +
      finrank K ↥((LinearMap.range δ).submoduleOf (LinearMap.ker δ)) =
        finrank K ↥(LinearMap.ker δ) :=
    Submodule.finrank_quotient_add_finrank (R := K) (M := ↥(LinearMap.ker δ)) _
  omega

variable {G : Type*} [Finite G]

/-- **Two disjoint odd pieces give two classes.** -/
theorem two_le_finrank_cyclesModBoundaries (δ : (G →₀ K) →ₗ[K] (G →₀ K))
    (hd : ∀ v, δ (δ v) = 0) {C₁ C₂ : Set G} (hdisj : Disjoint C₁ C₂) (h₁ : Odd C₁.ncard)
    (h₂ : Odd C₂.ncard)
    (hcross₁ : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → (x ∈ C₁ ↔ y ∈ C₁))
    (hcross₂ : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → (x ∈ C₂ ↔ y ∈ C₂)) :
    2 ≤ finrank K (CyclesModBoundaries δ) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let W := fun C : Set G => Finsupp.supported K K C
  have hinv : ∀ C : Set G, (∀ x y, δ (Finsupp.single x 1) y ≠ 0 → (x ∈ C ↔ y ∈ C)) →
      (W C).map δ ≤ W C := fun C h => by
    simp only [W, Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [← Finsupp.supported_eq_span_single, SetLike.mem_coe, Finsupp.mem_supported']
    exact fun y hy => not_not.1 fun hne => hy ((h x y hne).1 hx)
  have hdim : ∀ C : Set G, finrank K (W C) = C.ncard := fun C => by
    rw [(Finsupp.supportedEquivFinsupp C).finrank_eq, Module.finrank_finsupp_self,
      Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let C₃ := (C₁ ∪ C₂)ᶜ
  have hcross₃ : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → (x ∈ C₃ ↔ y ∈ C₃) := fun x y h => by
    simp only [C₃, Set.mem_compl_iff, Set.mem_union, hcross₁ x y h, hcross₂ x y h]
  have hW : ∀ C, (∀ x y, δ (Finsupp.single x 1) y ≠ 0 → (x ∈ C ↔ y ∈ C)) →
      2 * finrank K ((W C).map δ) ≤ C.ncard := fun C h =>
    (two_mul_finrank_map_le δ hd (hinv C h)).trans (hdim C).le
  have hrange : LinearMap.range δ = ((W C₁).map δ ⊔ (W C₂).map δ) ⊔ (W C₃).map δ := by
    rw [← Submodule.map_sup, ← Submodule.map_sup, LinearMap.range_eq_map]
    congr 1
    simp only [W, C₃]
    rw [← Finsupp.supported_union, ← Finsupp.supported_union, Set.union_compl_self,
      Finsupp.supported_univ]
  have hle : finrank K (LinearMap.range δ) ≤
      finrank K ((W C₁).map δ) + finrank K ((W C₂).map δ) + finrank K ((W C₃).map δ) := by
    rw [hrange]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_right (Submodule.finrank_add_le_finrank_add_finrank _ _) _)
  have hn : C₁.ncard + C₂.ncard + C₃.ncard = finrank K (G →₀ K) := by
    rw [← Set.ncard_union_eq hdisj, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card,
      Module.finrank_finsupp_self]
  have hq := finrank_cyclesModBoundaries_add δ hd
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  have := hW C₁ hcross₁
  have := hW C₂ hcross₂
  have := hW C₃ hcross₃
  omega

end FarFloer
